module

public import OAI.NumberTheory.Langlands.BlochKato.MirrorCore
public import OAI.NumberTheory.Langlands.BlochKato.Energy
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Check inversion on spectra -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}

namespace Surface

lemma norm_check (h : B.score.Sound) (f) :
    ‖B.score.vec (Age.check f)‖ = ‖B.score.vec f‖ := by
  have e := h.Q_check f
  unfold Age.Score.Q at e
  nlinarith [norm_nonneg (B.score.vec f), norm_nonneg (B.score.vec f.check)]

lemma turn_vec (h : B.score.Sound) : ∀ f, B.turnScore (B.score.vec f) = B.score.vec f.check := by
  let g := B.score.vec.comp Age.checkLinear
  have n (x) : ‖g x‖ = ‖B.score.vec x‖ := norm_check h x
  let T := g.extendOfNorm B.score.vec
  have e (x) : T (B.score.vec x) = g x :=
    LinearMap.extendOfNorm_eq h.dense ⟨1, fun y => by rw [n, one_mul]⟩ x
  have iso (x) : ‖T x‖ = ‖x‖ := by
    refine h.dense.induction_on x (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro y; rw [e,n]
  unfold turnScore
  exact Classical.epsilon_spec (show ∃ L : B.score.Space →ₗᵢ[ℝ] B.score.Space,
    ∀ f, L (B.score.vec f) = B.score.vec f.check from ⟨⟨T.toLinearMap,iso⟩,e⟩)

lemma turn_inner (h : B.score.Sound) (v f) :
    ⟪B.turnScore v,B.score.vec f⟫ = ⟪v,B.score.vec f.check⟫ := by
  rw [← B.turnScore.inner_map_map v, turn_vec h, Age.check_check]

lemma turn_kernel (h : B.score.Sound) {f} (hf : B.score.Test f) :
    B.score.Test f.check ∧ ∀ z, B.score.K f.check z = B.score.K f z⁻¹ := by
  have k : B.score.Kernel f (B.score.K f) := by rw [Age.Score.K, dite_eq_left hf]; exact hf.choose_spec
  have k' : B.score.Kernel f.check (fun z => B.score.K f z⁻¹) := by
    refine ⟨k.continuous.comp continuous_inv,
      k.bounded.imp (fun _ h z => h z⁻¹), fun g => ?_⟩
    rw [← turn_inner h, turn_vec h, k.inner, ← integral_inv_eq_self]
    simp only [Age.sig_check, inv_inv]
  have t : B.score.Test f.check := ⟨_,k'⟩
  refine ⟨t,fun z => ?_⟩
  rw [Age.Score.K, dite_eq_left t]
  exact congrFun (h.Kernel_unique t.choose_spec k') z

end Surface

lemma Engine.flip_spectral (h : B.score.Sound) (s : Script B.D A) {f}
    (hf : B.score.Test f) (x) :
    E.flip.spectral s f x = E.spectral s.flip f.check x := by
  rw [spectral, spectral, ← integral_inv_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [E.flip_Jrel, inv_inv, Age.rt_inv, (Surface.turn_kernel h hf).2, ← Age.rt_mul_rt]
  have := Age.rt_pos z
  field_simp

end OAI.NumberTheory.Langlands.BlochKato
