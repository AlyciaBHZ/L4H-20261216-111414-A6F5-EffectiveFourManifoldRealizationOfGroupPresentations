import RealizationTarget
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith

namespace Stars
open Set
abbrev Coord := ℕ → ℝ

def meet (K : Facets37161) (s : Finset ℕ) : Set Coord :=
  {x | x ∈ space37161 K ∧ ∀ i ∈ s, 0 < x i}

noncomputable def center (s : Finset ℕ) : Coord :=
  fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0

variable {K : Facets37161} {s t : Finset ℕ}

theorem carrier {x : Coord} (hx : x ∈ meet K s) :
    ∃ t ∈ K, s ⊆ t ∧ (∀ i ∉ t, x i = 0) ∧ (∑ i ∈ t, x i) = 1 := by
  obtain ⟨t,ht,van,total⟩ := hx.1.2
  exact ⟨t,ht,fun i hi => by
    by_contra no
    exact (hx.2 i hi).ne' (van i no),van,total⟩

theorem pos (hs : s.Nonempty) {i : ℕ} (hi : i ∈ s) : 0 < center s i := by
  simp only [center,ite_eq_left hi]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))

theorem nonneg (s : Finset ℕ) (i : ℕ) : 0 ≤ center s i := by
  unfold center
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem total (hs : s.Nonempty) (st : s ⊆ t) : ∑ i ∈ t, center s i = 1 := by
  rw [← Finset.sum_subset st (f := center s) (by intro i _ h; simp [center,h])]
  have ne : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)).ne'
  rw [Finset.sum_congr rfl (g := fun _ => (s.card : ℝ)⁻¹)
    (fun i hi => by simp [center,hi])]
  simp [ne]

theorem nerve (hs : s.Nonempty) :
    (meet K s).Nonempty ↔ ∃ t ∈ K, s ⊆ t := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht,st,_⟩ := carrier hx
    exact ⟨t,ht,st⟩
  · rintro ⟨t,ht,st⟩
    refine ⟨center s,⟨nonneg s,t,ht,?_,total hs st⟩,fun _ hi => pos hs hi⟩
    intro i hi
    simp [center,mt (@st i) hi]

end Stars
#print axioms Stars.nerve
