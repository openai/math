module

public import OAI.NumberTheory.Langlands.FRep.Frobenius
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Induction and extension of scalars
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {G H : Type*} [Group G] [Group H]
variable (X : FRep k H) {f : H →* G} [f.range.FiniteIndex] (σ : k →+* l)

private def forward (f : H →* G) [f.range.FiniteIndex] (σ : k →+* l) :
    ((X.ind f).map σ).Hom ((X.map σ).ind f) :=
  (X.map σ).indAdj _ _ ((X.indCounit f).map σ)

private theorem eval_forward (x : X.ind f) (g : G) :
    (X.map σ).indEval f g (forward X f σ ((X.ind f).toMap σ x)) =
      X.toMap σ (X.indEval f g x) := by
  rw [forward, indEval_adj, ρ_toMap]
  change (X.indCounit f).map σ (((X.ind f).comp f).toMap σ _) = _
  rw [Hom.map_toMap, indCounit_apply, indEval_ρ, one_mul]

private theorem forward_unit (hf : Function.Injective f) (x : X) :
    forward X f σ ((X.ind f).toMap σ (X.indUnit hf x)) =
      (X.map σ).indUnit hf (X.toMap σ x) := by
  apply ind_ext
  intro g
  rw [eval_forward]
  by_cases h : g ∈ f.range
  · obtain ⟨a, rfl⟩ := h
    rw [indEval_unit_apply, indEval_unit_apply, ρ_toMap]
  · rw [indEval_unit_of_notMem _ hf h, indEval_unit_of_notMem _ hf h, map_zero]

private theorem forward_bijective (hf : Function.Injective f) :
    Function.Bijective (forward X f σ) := by
  have d : ((X.ind f).map σ).dim = ((X.map σ).ind f).dim := by simp [dim_ind _ hf]
  suffices h : Function.Surjective (forward X f σ).toLinearMap from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mpr h, h⟩
  let back := (X.map σ).indLeftAdj ((X.ind f).map σ) hf ((X.indUnit hf).map σ)
  have h : (forward X f σ).comp back = .id _ := by
    apply indUnit_ext hf
    suffices h : ((forward X f σ).comp back).toLinearMap ∘ₗ
        ((X.map σ).indUnit hf).toLinearMap = ((X.map σ).indUnit hf).toLinearMap from
      LinearMap.congr_fun h
    apply (X.isBC_toMap σ).ext
    intro x
    change forward X f σ (back ((X.map σ).indUnit hf (X.toMap σ x))) = _
    rw [show back = (X.map σ).indLeftAdj _ hf _ from rfl, indLeftAdj_unit, Hom.map_toMap]
    exact forward_unit X σ hf x
  exact fun y => ⟨back y, DFunLike.congr_fun h y⟩

def mapIndEquiv (hf : Function.Injective f) :
    ((X.ind f).map σ).Equiv ((X.map σ).ind f) :=
  (forward X f σ).ofBijective (forward_bijective X σ hf)

theorem map_ind (hf : Function.Injective f) :
    ((X.ind f).map σ).Iso ((X.map σ).ind f) :=
  ⟨X.mapIndEquiv σ hf⟩

@[simp]
theorem indEval_toMap (hf : Function.Injective f) (x : X.ind f) (g : G) :
    (X.map σ).indEval f g (X.mapIndEquiv σ hf ((X.ind f).toMap σ x)) =
      X.toMap σ (X.indEval f g x) :=
  eval_forward X σ x g

variable (l)

theorem baseChange_ind [Algebra k l] (hf : Function.Injective f) :
    ((X.ind f).baseChange l).Iso ((X.baseChange l).ind f) := by
  rw [← map_algebraMap, ← map_algebraMap]
  exact X.map_ind _ hf

end OAI.NumberTheory.Langlands.FRep
