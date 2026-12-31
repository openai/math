module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Repeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Heads
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.Base.Coherent

/-! Scalar kernel identities. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

open ArithmeticIntersections Tower
open scoped Ac
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J}

variable [LevelSourceAPI]
  (A : T.Atlas) [A.Valid]
  (j : J) {w u : NNReal} {P Q : Scalar}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal

lemma wall_axis (w : NNReal) (P : Scalar) :
    ∃ x : T.unary.pred (A.tapeWire w),
      T.D.sub.incl x = (A.label.post 1).kernel w P ∧ T.axis j x = wall A j w P := by
  rw [wall, A.kernel_axis]
  refine ⟨_, ?_, rfl⟩
  exact (A.isTape.label.kernel_post A.isTape.tape _ onto₁ _ _).symm

lemma wall_congr (e : τ P =ᵐ[volume] τ Q) : wall A j w P = wall A j w Q :=
  A.kernel_congr_ae _ _ (mp_repeat.quasiMeasurePreserving.ae e)

lemma wall_rad (h : w ≤ u) (p) :
    (T.prod J).pre (A.rad p w.property u.property) (wall A j u P) = wall A j w P := by
  rw [wall, wall, A.kernel_axis, A.kernel_axis, ← RawPP.Hom.app_pre]
  congr 1
  apply T.D.sub.incl.injective
  rw [RawPP.Hom.app_pre]
  exact A.isTape.label.kernel_rad_pull A.isTape.tape
    (show p ∈ A.tape.uses by rw [A.uses]; trivial) w.property h _

lemma wall_anti (h : P ≤ Q) : wall A j w Q ≤ wall A j w P :=
  A.kernel_antitone _ _ (fun _ => h _)

lemma wall_const [T.ProductLaws] (hi : i ≠ y) : (T.const y).mem (wall A i w P) :=
  A.kernel_const hi _ _

lemma wall_mask (hp : P.mass ≤ w) {s : Set ℝ} (hs : MeasurableSet s) :
    wall A j w (mask P hs) ⊔ wall A j w (mask P hs.compl) = ⊤ := by
  rw [wall, wall, ← A.kernel_inf]
  · change A.kernel _ _ ((mask P hs ⊓ mask P hs.compl).pull 1) = ⊤
    rw [mask_inf]
    exact A.kernel_zero _ _
  · change ((mask P hs ⊔ mask P hs.compl).pull (1 : T.K →ₜ* Unit)).mass ≤ _
    rw [mask_sup, mass_repeat]
    exact hp

lemma wall_act [T.ProductLaws] (v : J → T.Z) :
    T.act v (wall A j w P) = wall A j w (P.right (atTime (v j).1.toAdd)) := by
  rw [wall, A.act_kernel]
  rfl

lemma wall_reindex {I : Type} [Finite I] (g : J ↪ I) :
    T.reindex g (wall A j w P) = wall A (g j) w P :=
  A.reindex_kernel ..

variable [A.Unit]

lemma col_wall (hp : P.mass ≤ w) : col (wall A j w P) = P.mass := by
  rw [wall, col, ← A.kernel_zero j w.property, A.rk_kernel, A.rk_kernel,
    Profile.mass_zero, mass_repeat, sub_zero, max_eq_left w.property,
    max_eq_left (sub_nonneg.mpr (show P.mass ≤ w.val from hp)), Atlas.Unit.mult, one_mul, one_mul]
  exact sub_sub_cancel ..

lemma dist_wall : dist (wall A j w P) (wall A j w Q) ≤ dist P Q := by
  apply (A.dist_kernel_le ..).trans
  rw [dist_repeat, Atlas.Unit.mult, one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
