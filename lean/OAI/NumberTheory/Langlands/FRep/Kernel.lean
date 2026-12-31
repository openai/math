module

public import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Kernel of induction
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
variable (X : FRep k H) {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f)
include hf

theorem ker_ind_le (h : X.dim ≠ 0) : (X.ind f).ρ.ker ≤ X.ρ.ker.map f := by
  have := X.dim_pos_iff.mp (Nat.pos_of_ne_zero h)
  intro g hg
  have hu (x : X) : X.indEval f g (X.indUnit hf x) = x := by
    rw [← one_mul g, ← indEval_ρ, (show (X.ind f).ρ g = 1 from hg),
      Module.End.one_apply, indEval_unit_one]
  have : g ∈ f.range := by
    by_contra hn
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    exact hx ((hu x).symm.trans (X.indEval_unit_of_notMem hf hn x))
  obtain ⟨a,rfl⟩ := this
  exact ⟨a, LinearMap.ext fun x => (X.indEval_unit_apply hf a x).symm.trans (hu x), rfl⟩

theorem le_ker_ind_iff (N : Subgroup G) [hN : N.Normal] :
    N ≤ (X.ind f).ρ.ker ↔
    (X.dim = 0 ∨ N ≤ f.range) ∧ N.comap f ≤ X.ρ.ker := by
  by_cases h : X.dim = 0
  · have := X.dim_eq_zero_iff.mp h
    exact ⟨fun _ => ⟨Or.inl h, fun _ _ => Subsingleton.elim ..⟩,
      fun _ g _ => LinearMap.ext fun _ => ind_ext fun _ => Subsingleton.elim ..⟩
  constructor
  · intro hi
    have h' := hi.trans (X.ker_ind_le hf h)
    refine ⟨Or.inr (fun g hg => ?_), fun a ha => ?_⟩
    · obtain ⟨a, -, rfl⟩ := h' hg
      exact ⟨_,rfl⟩
    · obtain ⟨b,hb,he⟩ := h' (show f a ∈ N from ha)
      rwa [← hf he]
  · rintro ⟨hr,hk⟩ g hg
    refine LinearMap.ext fun x => ind_ext fun z => ?_
    have hz := hN.conj_mem g hg z
    obtain ⟨a,ha⟩ := (hr.resolve_left h) hz
    have ha' : X.ρ a = 1 := hk (show f a ∈ N from ha.symm ▸ hz)
    rw [Module.End.one_apply, indEval_ρ, ← inv_mul_cancel_right (z * g) z, ← ha,
      indEval_mul, ha', Module.End.one_apply]

end OAI.NumberTheory.Langlands.FRep
