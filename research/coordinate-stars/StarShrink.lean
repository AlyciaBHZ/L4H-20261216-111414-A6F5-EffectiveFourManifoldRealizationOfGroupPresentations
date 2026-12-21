import OpenStars
namespace Stars
open Set
variable {K : Facets37161} {s : Finset ℕ}

theorem shrink (hs : s.Nonempty) : StarConvex ℝ (center s) (meet K s) := by
  intro x hx a b ha hb ab
  obtain ⟨t,ht,st,van,tx⟩ := carrier hx
  refine ⟨⟨?_,t,ht,?_,?_⟩,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (nonneg s i)) (mul_nonneg hb (hx.1.1 i))
  · intro i hi
    simp [center, mt (@st i) hi,van i hi]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, total hs st,tx,mul_one,ab]
  · intro i hi
    change 0 < a * center s i + b * x i
    rcases ha.eq_or_lt with h|h
    · have e : b = 1 := by linarith
      simpa [← h,e] using hx.2 i hi
    exact add_pos_of_pos_of_nonneg (mul_pos h (pos hs hi)) (mul_nonneg hb (hx.2 i hi).le)

theorem contract (hs : s.Nonempty) (h : (meet K s).Nonempty) :
    ContractibleSpace (meet K s) :=
  (shrink hs).contractibleSpace h

def star (K : Facets37161) (i : ℕ) : Set (space37161 K) := {x | 0 < x.val i}

theorem open_star (i : ℕ) : IsOpen (star K i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem cover (x : space37161 K) : ∃ i ∈ K.biUnion id, x ∈ star K i := by
  obtain ⟨t,ht,_,totalx⟩ := x.property.2
  by_contra h
  have empty : ∀ i ∈ t, x.val i = 0 := by
    intro i hi
    exact le_antisymm (le_of_not_gt fun hpos =>
      h ⟨i,Finset.mem_biUnion.mpr ⟨t,ht,hi⟩,hpos⟩) (x.property.1 i)
  rw [Finset.sum_eq_zero empty] at totalx
  exact zero_ne_one totalx

end Stars
#print axioms Stars.contract
#print axioms Stars.cover
