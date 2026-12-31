module

public import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# The left adjunction with unrestricted target
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands


variable {k : Type} [Field k] {H G : Type*} [Group H] [Group G]
  {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f)
  {V : Type*} [AddCommGroup V] [Module k V]
  (X : FRep k H) (ρ : Representation k G V)

/-- Frobenius reciprocity with an unrestricted target. -/
def indHomEquiv (hf : Function.Injective f) :
    (X.ind f).ρ.IntertwiningMap ρ ≃ₗ[k] X.ρ.IntertwiningMap (ρ.comp f) :=
  .ofBijective
    { toFun := fun m => Representation.IntertwiningMap.comp
        ⟨m.toLinearMap, fun h => m.isIntertwining' (f h)⟩ (X.indUnit hf)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      intro m n he
      apply Representation.IntertwiningMap.ext
      apply X.indIn_ext hf
      intro g x
      change m _ = n _
      rw [indIn_apply, m.isIntertwining (X.ind f).ρ ρ, n.isIntertwining (X.ind f).ρ ρ]
      exact congrArg _ (DFunLike.congr_fun he x), by
      intro m
      let L := indLift f (fun g => ρ g ∘ₗ m.toLinearMap)
      have h (g x) : L (X.indIn hf g x) = ρ g (m x) := by
        apply indLift_in
        intro g a x
        change ρ _ (m x) = ρ _ (m _)
        rw [map_mul, Module.End.mul_apply, m.isIntertwining X.ρ (ρ.comp f)]
        rfl
      refine ⟨⟨L, fun z => X.indIn_ext hf fun g x => ?_⟩, ?_⟩
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← indIn_mul, h, h, map_mul]
        rfl
      · ext x
        change L (X.indUnit hf x) = m x
        rw [← indIn_one, h, map_one]
        rfl⟩

@[simp]
theorem indHomEquiv_apply (m) (x : X) : X.indHomEquiv ρ hf m x = m (X.indUnit hf x) :=
  rfl

variable {G' : Type*} [Group G'] {g : G →* G'} [g.range.FiniteIndex]
  [(g.comp f).range.FiniteIndex] (hg : Function.Injective g)

theorem indTrans_unit (x : X) :
    X.indTrans f g ((X.ind f).indUnit hg (X.indUnit hf x)) =
      X.indUnit (f := g.comp f) (hg.comp hf) x := by
  apply ind_ext
  intro c
  rw [indEval_trans]
  by_cases hc : c ∈ g.range
  · obtain ⟨b,rfl⟩ := hc
    rw [indEval_unit_apply, indEval_ρ, one_mul]
    by_cases hb : b ∈ f.range
    · obtain ⟨a,rfl⟩ := hb
      rw [indEval_unit_apply]
      exact (X.indEval_unit_apply _ a x).symm
    · have : g b ∉ (g.comp f).range := by
        rintro ⟨a,ha⟩
        exact hb ⟨a,hg ha⟩
      rw [indEval_unit_of_notMem _ _ hb, indEval_unit_of_notMem _ _ this]
  · have : c ∉ (g.comp f).range := by
      rintro ⟨a,ha⟩
      exact hc ⟨_,ha⟩
    rw [indEval_unit_of_notMem _ _ hc, map_zero, indEval_unit_of_notMem _ _ this]

end OAI.NumberTheory.Langlands.FRep
