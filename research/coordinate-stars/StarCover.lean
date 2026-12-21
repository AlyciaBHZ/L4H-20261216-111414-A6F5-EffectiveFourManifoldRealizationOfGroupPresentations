import StarShrink
namespace Stars
open Set
variable {K : Facets37161} {s : Finset ℕ}

def overlap (K : Facets37161) (s : Finset ℕ) : Set (space37161 K) :=
  ⋂ i ∈ s, star K i

theorem mem_overlap {x : space37161 K} :
    x ∈ overlap K s ↔ ∀ i ∈ s, 0 < x.val i := by
  simp [overlap,star]

noncomputable def ambient (K : Facets37161) (s : Finset ℕ) :
    overlap K s ≃ₜ meet K s where
  toFun x := ⟨x.val.val,x.val.property,mem_overlap.mp x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,mem_overlap.mpr x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem overlap_iff (hs : s.Nonempty) :
    (overlap K s).Nonempty ↔ ∃ t ∈ K, s ⊆ t := by
  rw [← nerve hs, ← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (ambient K s).toEquiv.nonempty_congr

theorem good (hs : s.Nonempty) (h : (overlap K s).Nonempty) :
    ContractibleSpace (overlap K s) :=
  (ambient K s).contractibleSpace_iff.mpr
    (contract hs ((nerve hs).mpr ((overlap_iff hs).mp h)))

end Stars
#print axioms Stars.good
#print axioms Stars.overlap_iff
