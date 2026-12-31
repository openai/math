module

public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.Combinatorics.Langlands.RankUltra

/-!
# Source for repeated inputs
-/

noncomputable section
set_option autoImplicit false

open Filter hiding map_top map_bot map_sup map_inf

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Combinatorics.Langlands

public theorem exists_source {I : Type} {U : UFrame I} {L : Type} {X : I → Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [∀ i, CompleteLattice (X i)] [∀ i, Ranked (X i)] [∀ i, CutOK (X i)]
    (u : ∀ i, RankHom L (X i)) (hu : ∀ᶠ i in U.f, 0 < (u i).scale)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (O : Type) (_ : CompleteLattice O) (_ : Ranked O) (_ : CutOK O) (s : I → ℝ)
      (orig : RankLimit U X s O) (l : RankHom L O), l.scale = r ∧
        ∀ f, orig.score (fun i => (u i).mapScore f) = l.mapScore f := by
  let s i := r / (u i).scale
  have ae (v : L) : ∀ᶠ i in U.f, s i * rk (u i v) = r * rk v := by
    filter_upwards [hu] with i hi
    rw [RankHom.rk_apply, ← mul_assoc, div_mul_cancel₀ _ hi.ne']
  have : RankUltraBound U X s := by
    apply RankUltraBound.of_top
    · exact .of_forall fun i => div_nonneg hr (u i).scale_nonneg
    · exact ⟨r * rk (⊤ : L), (ae ⊤).mono fun _ hi => by rw [map_top] at hi; exact hi.le⟩
  let orig := RankUltra.lim U X s
  let l : RankHom L (RankUltra U X s) := {
    toFun := fun v => orig (fun i => u i v)
    map_sup' := by intros; rw [← map_sup]; exact congrArg orig (funext fun i => map_sup ..)
    map_inf' := by intros; rw [← map_inf]; exact congrArg orig (funext fun i => map_inf ..)
    map_top' := by rw [← map_top orig]; exact congrArg orig (funext fun i => map_top ..)
    map_bot' := by rw [← map_bot orig]; exact congrArg orig (funext fun i => map_bot ..)
    scale := r
    scale_nonneg := hr
    rk_apply' := fun v => tendsto_nhds_unique (orig.tendsto_rk _)
      (tendsto_const_nhds.congr' ((ae v).mono fun _ h => h.symm))
  }
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, orig, l, rfl, fun f => ?_⟩
  exact RankLimit.HasScore.score_eq ⟨fun t => (l.mapScore f).gt_le_ge t, fun _ => le_rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
