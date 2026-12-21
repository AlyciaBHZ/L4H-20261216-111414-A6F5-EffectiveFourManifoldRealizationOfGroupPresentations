import Mathlib.GroupTheory.PresentedGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Computability.RE
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

abbrev Facets37161 := Finset (Finset ℕ)
abbrev Code37161 := List (List ℕ)

def read37161 (w : Code37161) : Facets37161 :=
  (w.map List.toFinset).toFinset

def move37161 (d : ℕ) (K L : Facets37161) : Prop :=
  ∃ (A B : Finset ℕ) (C : Facets37161),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A.card + B.card = d + 2 ∧
    (∀ t ∈ C, ¬ A ⊆ t ∧ ¬ B ⊆ t) ∧
    K = C ∪ B.image (fun b => (A ∪ B).erase b) ∧
    L = C ∪ A.image (fun a => (A ∪ B).erase a)

def sphere37161 (d : ℕ) (K : Facets37161) : Prop :=
  ∃ s : Finset ℕ, s.card = d + 2 ∧
    Relation.ReflTransGen (move37161 d) K (s.image fun v => s.erase v)

def closed37161 (d : ℕ) (K : Facets37161) : Prop :=
  K.Nonempty ∧ (∀ t ∈ K, t.card = d + 1) ∧
    ∀ v ∈ K.biUnion id, sphere37161 (d - 1)
      ((K.filter fun t => v ∈ t).image fun t => t.erase v)

abbrev Pres37161 := ℕ × List (List (ℕ × Bool))

def letter37161 (n : ℕ) (a : ℕ × Bool) : FreeGroup (Fin n) :=
  if h : a.1 < n then
    let x := FreeGroup.of (⟨a.1, h⟩ : Fin n)
    if a.2 then x else x⁻¹
  else 1

def rels37161 (P : Pres37161) : Set (FreeGroup (Fin P.1)) :=
  {r | ∃ w ∈ P.2, r = (w.map (letter37161 P.1)).prod}

def space37161 (K : Facets37161) : Set (ℕ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ t ∈ K, (∀ i ∉ t, x i = 0) ∧ (∑ i ∈ t, x i) = 1}

def realizes37161 (P : Pres37161) (K : Facets37161) : Prop :=
  closed37161 4 K ∧ PathConnectedSpace (space37161 K) ∧
    ∃ x : space37161 K,
      Nonempty (FundamentalGroup (space37161 K) x ≃* PresentedGroup (rels37161 P))

def wishpool_target_prop : Prop :=
  ∃ f : Pres37161 → Code37161, Computable f ∧
    ∀ P, realizes37161 P (read37161 (f P))
