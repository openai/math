module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Listen

/-!
# Changing label coordinates in the frozen shear equations

The displacement equations at the final level are tested in label coordinates
adapted to its shear. In the zero-wavelength-ratio equations the basis changes
only depend on the slower coordinates. We can change basis treating these as
parameters. We only use changes constant with respect to time. They let us use
two phase coordinates as two of our label coordinates. The metric, matrix
of material curl etc. are covariant under this coordinate change.

Note that in the packed frozen residual the mean term transforms as a vector
and the oscillatory part as a covector. We'll transport the linearized equation
when the mean is zero (`lin_frame`); the result is algebraic
and we'll invoke it over dual numbers.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.DifferentialLayer.Cell
open Matrix FirstVariation

variable {A : Type} [CommRing A] {c : DifferentialLayer.Cell A} {r s : DifferentialLayer.Mat3 A}

/-- Derivations in the new coordinates, with the columns of r written in the
old coordinates. -/
def basis (r : DifferentialLayer.Mat3 A) (D : DifferentialLayer.Vec (DifferentialLayer.Der A)) :
    DifferentialLayer.Vec (DifferentialLayer.Der A) :=
  fun j => ∑ i, (r i j) • D i

/-- Change just the frozen derivative. -/
def frame (c : DifferentialLayer.Cell A) (r : DifferentialLayer.Mat3 A) : DifferentialLayer.Cell A :=
  { c with b := basis r c.b }

/-- Change label frame (physical vectors unchanged). -/
def frameDefo (r : DifferentialLayer.Mat3 A)
    (F : DifferentialLayer.Defo A) : DifferentialLayer.Defo A :=
  (F.1 * r, F.2 * r)

lemma grad_basis (r : DifferentialLayer.Mat3 A)
    (D : DifferentialLayer.Vec (DifferentialLayer.Der A)) (a : A) :
    DifferentialLayer.grad (basis r D) a = rᵀ *ᵥ DifferentialLayer.grad D a := by
  funext j
  simp [DifferentialLayer.grad, basis, mulVec, dotProduct, Fin.sum_univ_three]

lemma jac_basis (r : DifferentialLayer.Mat3 A)
    (D : DifferentialLayer.Vec (DifferentialLayer.Der A)) (v : DifferentialLayer.Vec A) :
    DifferentialLayer.jacobian (basis r D) v = DifferentialLayer.jacobian D v * r := by
  ext i j
  change DifferentialLayer.grad (basis r D) (v i) j = _
  rw [grad_basis]
  exact dotProduct_comm _ _

lemma frame_b_apply (c : DifferentialLayer.Cell A) (r : DifferentialLayer.Mat3 A) (i) (x) :
    (Cell.frame c r).b i x = ∑ k, r k i * c.b k x :=
  congrFun (grad_basis r c.b x) i

/-- Pair of mutually inverse frame changes r (new→old), s (old→new),
fixed through time and fast variation. -/
structure FramePair (c : DifferentialLayer.Cell A) (r s : DifferentialLayer.Mat3 A) : Prop where
  laws : c.Laws
  sr : s * r = 1
  slowR : c.SlowM r
  dtR (i j) : c.dt (r i j) = 0
  slowS : c.SlowM s
  dtS (i j) : c.dt (s i j) = 0

lemma Laws.frame_of_fixed (l : c.Laws) (hr : c.SlowM r)
    (ht : ∀ i j, c.dt (r i j) = 0) : (Cell.frame c r).Laws where
  bb i j x := by
    simp only [frame_b_apply]
    simp only [map_sum, DifferentialLayer.der_mul, l.b_zero _ (hr _ _), zero_mul, zero_add,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [l.bb, mul_left_comm]
  b_avg i x := by
    change (Cell.frame c r).b i (c.avg x) = 0
    simp [frame_b_apply, l.b_avg]
  avg_b i x := by
    change c.avg _ = _
    simp [frame_b_apply, l.avg_mul_left (hr _ _), l.avg_b]
  dt_b i x := by
    change c.dt _ = (Cell.frame c r).b i (c.dt x)
    simp [frame_b_apply, ht, l.dt_b _ _]
  prim_b i x := by
    change c.prim _ = (Cell.frame c r).b i (c.prim x)
    simp [frame_b_apply, l.prim_mul (ht _ _), l.prim_b _ _]
  -- Remaining fields unchanged
  __ := l

lemma Laws.avg_mulVec (l : c.Laws) (hr : c.SlowM r) (v : DifferentialLayer.Vec A) :
    c.avg ∘ (r *ᵥ v) = r *ᵥ (c.avg ∘ v) := by
  funext i; simp [mulVec, dotProduct, l.avg_mul_left (hr _ _)]

lemma Laws.osc_mulVec (l : c.Laws) (hr : c.SlowM r) (v : DifferentialLayer.Vec A) :
    c.osc ∘ (r *ᵥ v) = r *ᵥ (c.osc ∘ v) := by
  change r *ᵥ v - c.avg ∘ (r *ᵥ v) = r *ᵥ (v - c.avg ∘ v)
  rw [Laws.avg_mulVec l hr, mulVec_sub]

lemma gram_frame (r : DifferentialLayer.Mat3 A) (F : DifferentialLayer.Defo A) :
    DifferentialLayer.gram (frameDefo r F) = rᵀ * DifferentialLayer.gram F * r := by
  simp [frameDefo, DifferentialLayer.gram, _root_.mul_assoc]

lemma beta_frame (r : DifferentialLayer.Mat3 A) (F : DifferentialLayer.Defo A) :
    DifferentialLayer.beta (frameDefo r F) = rᵀ * DifferentialLayer.beta F * r := by
  simp [frameDefo, DifferentialLayer.beta, mul_sub, sub_mul, _root_.mul_assoc]

/-! ## Passing to dual numbers -/

lemma dual_frame (c : DifferentialLayer.Cell A) (r : DifferentialLayer.Mat3 A) :
    (Cell.frame c.dual) (FirstVariation.both r 0) = (Cell.frame c r).dual := by
  have h : basis (FirstVariation.both r 0) c.dual.b = (Cell.frame c r).dual.b := by
    funext i
    ext x
    change (Cell.frame c.dual (FirstVariation.both r 0)).b i x = _
    rw [frame_b_apply]
    apply FirstVariation.stereo_ext <;> simp [frame_b_apply]
  rw [frame, h]
  rfl

lemma frameDefo_both (r : DifferentialLayer.Mat3 A) (F : DifferentialLayer.Defo A) :
    frameDefo (FirstVariation.both r 0) (FirstVariation.both F 0) =
      (FirstVariation.both (frameDefo r F) 0 : DifferentialLayer.Defo (FirstVariation.Tgt A)) := by
  apply FirstVariation.stereo_ext <;> simp [frameDefo]

lemma mulVec_both (r : DifferentialLayer.Mat3 A) (x y : DifferentialLayer.Vec A) :
    both r 0 *ᵥ FirstVariation.both x y = (FirstVariation.both (r *ᵥ x)
      (r *ᵥ y) : DifferentialLayer.Vec (FirstVariation.Tgt A)) :=
  FirstVariation.stereo_ext (by simp) (by simp)

lemma transpose_both (r : DifferentialLayer.Mat3 A) :
    (FirstVariation.both r 0 : DifferentialLayer.Mat3 (FirstVariation.Tgt A))ᵀ =
      FirstVariation.both rᵀ 0 := rfl

lemma rotate_both (r : DifferentialLayer.Mat3 A) (X Y : DifferentialLayer.State A) :
    DifferentialLayer.rotate (FirstVariation.both r 0)
      (FirstVariation.both X Y) = (FirstVariation.both (DifferentialLayer.rotate r X)
      (DifferentialLayer.rotate r Y) : DifferentialLayer.State (FirstVariation.Tgt A)) :=
  Prod.ext (mulVec_both _ X.1 Y.1) rfl

lemma var_rotate (r : DifferentialLayer.Mat3 A) (X : DifferentialLayer.State (FirstVariation.Tgt A)) :
    var (DifferentialLayer.rotate (FirstVariation.both r 0) X) = DifferentialLayer.rotate r
      (FirstVariation.var X) := by simp [DifferentialLayer.rotate]

namespace FramePair
variable (H : (Cell.FramePair c) r s)
include H

/-- Same frame after introducing dual numbers (no variation of the frame). -/
lemma dual : (Cell.FramePair c.dual) (FirstVariation.both r 0) (FirstVariation.both s 0) where
  laws := H.laws.dual
  sr := FirstVariation.stereo_ext (by simp [H.sr]) (by simp)
  slowR i j := FirstVariation.stereo_ext (H.slowR i j) (by simp)
  dtR i j := FirstVariation.stereo_ext (H.dtR i j) (by simp)
  slowS i j := FirstVariation.stereo_ext (H.slowS i j) (by simp)
  dtS i j := FirstVariation.stereo_ext (H.dtS i j) (by simp)

/-! ## Change of basis -/

lemma valid : (Cell.frame c r).Laws := Laws.frame_of_fixed H.laws H.slowR H.dtR

lemma rs : r * s = 1 := mul_eq_one_comm.mp H.sr

lemma parent (F : DifferentialLayer.Defo A) :
    (Cell.frame c r).parent (frameDefo r F) = frameDefo r (c.parent F) := by
  ext <;> simp [DifferentialLayer.Cell.parent, frameDefo,
    frame, mul_apply, H.laws.avg_mul _ (H.slowR ..)]

lemma displacement (v) : (Cell.frame c r).h (s *ᵥ v) = s *ᵥ c.h v := by
  funext i; simp [DifferentialLayer.Cell.h, frame, mulVec, dotProduct, H.laws.prim_mul (H.dtS ..)]

lemma jacobian (v) : DifferentialLayer.jacobian (Cell.frame c r).b
    (s *ᵥ v) = s * DifferentialLayer.jacobian c.b v * r := by
  rw [frame, jac_basis, DifferentialLayer.jacobian_const_matrix
    (fun i j k => H.laws.b_zero k (H.slowS i j))]

lemma km_frame (v) :
    (Cell.frame c r).frozen.km (s *ᵥ v) = s * c.frozen.km v * r := by
  change 1 + DifferentialLayer.jacobian (Cell.frame c r).b
    ((Cell.frame c r).h (s *ᵥ v)) = s * (1 + DifferentialLayer.jacobian c.b (c.h v)) * r
  rw [H.displacement, H.jacobian, mul_add, mul_one, add_mul, H.sr]

lemma det_frame (v) :
    ((Cell.frame c r).frozen.km (s *ᵥ v)).det = (c.frozen.km v).det := by
  rw [H.km_frame, det_mul, det_mul, mul_comm _ (det r),
    ← mul_assoc, ← det_mul, H.rs, det_one, one_mul]

/-- Determinant invariance also gives invariance of the trace expression
for its derivative. -/
lemma detRate_frame (v) :
    (Cell.frame c r).frozen.detRate (s *ᵥ v) = c.frozen.detRate v := by
  rw [← H.valid.frozen.dt_det, H.det_frame, ← H.laws.frozen.dt_det]; rfl

/-- And hence the same for its differential (take variations). -/
lemma linDet_frame (v w) :
    (Cell.frame c r).frozen.linDetRate (s *ᵥ v) (s *ᵥ w) = c.frozen.linDetRate v w := by
  have e := congrArg FirstVariation.var (H.dual.detRate_frame (FirstVariation.both v w))
  simpa only [dual_frame, mulVec_both, DifferentialLayer.Cell.frozen_dual,
    DifferentialLayer.Cell.var_detRate, base_both, FirstVariation.var_both] using e

/-- The slip pushed through the deformation to space is invariant;
hence likewise the linearized stress. -/
lemma stress_frame (F v w) :
    c.linStress F v 0 0 w =
    (Cell.frame c r).linStress (frameDefo r F) (s *ᵥ v) 0 0 (s *ᵥ w) := by
  simp only [DifferentialLayer.Cell.linStress, DifferentialLayer.Cell.fSlip,
    DifferentialLayer.Cell.parent_zero, Prod.fst_zero, zero_mulVec, H.parent]
  simp only [frameDefo, mulVec_mulVec, mul_assoc, H.rs, mul_one]
  rfl

private lemma covector (M : DifferentialLayer.Mat3 A)
    (v) : (rᵀ * M * r) *ᵥ s *ᵥ v = rᵀ *ᵥ M *ᵥ v := by
  simp only [mulVec_mulVec, mul_assoc, H.rs, mul_one]

variable [Algebra ℚ A]

lemma lagGradient_frame (F v u) :
    (Cell.lagGradient (Cell.frame c r)) (frameDefo r F)
      (s *ᵥ v) (s *ᵥ u) = (Cell.lagGradient c) F v u := by
  rw [lagGradient, lagGradient, H.parent, gram_frame, beta_frame, H.displacement,
    H.covector, H.covector]
  rw [← mulVec_smul, ← mulVec_add, dotProduct_transpose_mulVec, mulVec_mulVec, H.rs,
    one_mulVec, dotProduct_comm]

/-- The recording (displacement change of variables) respects the
change of frame including for the pressure potential. -/
lemma fromLag_frame (F v z) :
    (Cell.fromLag (Cell.frame c r)) (frameDefo r F) (s *ᵥ v) (DifferentialLayer.rotate s z) =
      DifferentialLayer.rotate s (Cell.fromLag c F v z) := by
  simp only [DifferentialLayer.rotate, fromLag, H.km_frame, H.jacobian, H.displacement,
    ← mulVec_mulVec, mulVec_mulVec _ r s, H.rs, one_mulVec, H.lagGradient_frame, mulVec_add]

lemma quad_frame (G B v w) :
    (Cell.frame c r).fcQuad (rᵀ * G * r) (rᵀ * B * r) (s *ᵥ v) (s *ᵥ w) =
      rᵀ *ᵥ c.fcQuad G B v w := by
  rw [DifferentialLayer.Cell.fcQuad, DifferentialLayer.Cell.fcQuad,
    H.displacement, H.displacement, H.jacobian,
    H.covector, H.covector, ← mulVec_smul, ← mulVec_add, mulVec_mulVec,
    ← transpose_mul, ← mul_assoc, ← mul_assoc, H.rs, one_mul,
    transpose_mul, ← mulVec_mulVec]

lemma linFc_frame (G B v w) :
    (Cell.frame c r).linFc (rᵀ * G * r) (rᵀ * B * r) (s *ᵥ v)
      0 0 (s *ᵥ w) = rᵀ *ᵥ c.linFc G B v 0 0 w := by
  simp only [DifferentialLayer.Cell.linFc, DifferentialLayer.Cell.fc_zero, zero_add,
    H.quad_frame, DifferentialLayer.Cell.fcLin, H.displacement, H.covector, mulVec_add]

/-- Frozen linearized equation in the frame and back. The mean inside
the packed momentum transforms differently, so we ask it to vanish. -/
lemma lin_frame (F v m Z) (hv : c.avg ∘ (DifferentialLayer.rotate s Z).1 = 0) :
    c.lin F v 0 0 m Z =
      DifferentialLayer.rotate sᵀ ((Cell.frame c r).lin (frameDefo r F)
        (s *ᵥ v) 0 0 (rᵀ *ᵥ m) (DifferentialLayer.rotate s Z)) := by
  have hz : c.avg ∘ Z.1 = 0 := by
    have t := Laws.avg_mulVec H.laws H.slowR (DifferentialLayer.rotate s Z).1
    rw [hv, mulVec_zero, DifferentialLayer.rotate, mulVec_mulVec, H.rs, one_mulVec] at t
    exact t
  rw [lin_inner, lin_inner, hz, show (Cell.frame c r).avg ∘ _ = 0 from hv,
    H.parent, gram_frame, beta_frame,
    show DifferentialLayer.rotate s Z = (s *ᵥ Z.1, Z.2) from rfl,
    H.linFc_frame, ← mulVec_sub, H.linDet_frame]
  refine Prod.ext ?_ rfl
  let n := c.linFc (DifferentialLayer.gram (c.parent F))
    (DifferentialLayer.beta (c.parent F)) v 0 0 Z.1 - m
  change 0 + c.osc ∘ (n - DifferentialLayer.grad c.b Z.2) =
    sᵀ *ᵥ (0 + c.osc ∘ (rᵀ *ᵥ n - DifferentialLayer.grad (basis r c.b) Z.2))
  rw [zero_add, zero_add, grad_basis, ← mulVec_sub,
    Laws.osc_mulVec H.laws (r := rᵀ) (fun i j => H.slowR j i),
    mulVec_mulVec, ← transpose_mul, H.rs, transpose_one, one_mulVec]

end FramePair
end PressureFeedback.DifferentialLayer.Cell

/-!
## A label frame dual to the final carrier covectors

Changing to this frame makes the frozen derivatives just phase
derivatives. The two wave vectors have bounded duals by assumption;
complete them by the cross of those duals. Then complete the duals
by the cross of the two vectors and we have the reciprocal basis.
Thus neither basis has troublesome variable denominators.
-/

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

namespace Reel

variable (d : Reel w J) [Params]

/-- A controlled, static dual vector to a final-slot wave. -/
structure IsDual (k : I) (v : DifferentialLayer.Vec w.Sym) : Prop where
  label (i) : Label (v i)
  cost (i) : ‖v i‖ ≤ Real.exp Flight.entry
  pair (j) : d.s.slot j = Fin.last J → d.s.wave j ⬝ᵥ v = if j = k then 1 else 0

def axis (k : I) : DifferentialLayer.Vec w.Sym := Classical.epsilon (d.IsDual k)

def complete {A : Type} [CommRing A] (x y u v : DifferentialLayer.Vec A) : DifferentialLayer.Mat3 A :=
  of ![x, y, crossProduct u v]

def R := (complete (d.axis d.X) (d.axis d.Y) (d.s.wave d.X) (d.s.wave d.Y))ᵀ

def S := complete (d.s.wave d.X) (d.s.wave d.Y) (d.axis d.X) (d.axis d.Y)

omit [Scale] [Params] in
/-- Convenience: componentwise closure, also used for estimates. -/
theorem complete_pred {A : Type} [CommRing A] {P Q : A → Prop} {x y u v : DifferentialLayer.Vec A}
    (le : ∀ {a}, P a → Q a)
    (h : ∀ {a b c d}, P a → P b → P c → P d → Q (a * b - c * d))
    (hx : DifferentialLayer.VPred P x) (hy : DifferentialLayer.VPred P y)
      (hu : DifferentialLayer.VPred P u) (hv : DifferentialLayer.VPred P v) :
    DifferentialLayer.MPred Q (complete x y u v) := by
  intro i j
  fin_cases i
  · exact le (hx j)
  · exact le (hy j)
  · fin_cases j
    · exact h (hu 1) (hv 2) (hu 2) (hv 1)
    · exact h (hu 2) (hv 0) (hu 0) (hv 2)
    · exact h (hu 0) (hv 1) (hu 1) (hv 0)

namespace Valid

variable {d} (h : d.Valid)
include h

theorem slotX : d.s.slot d.X = Fin.last J := (h.slots _).mpr (.inl rfl)

theorem axis {k} (e : d.s.slot k = Fin.last J) : d.IsDual k (d.axis k) := by
  -- Take the given dual at the initial time.
  obtain ⟨v, r, c, p⟩ := h.ready.solo.dual _ k e
  apply Classical.epsilon_spec
  refine ⟨A.start ∘ v, fun i => ⟨A.static_start _, fun j => (r i j).start⟩,
    fun i => (A.norm_start _).trans (c i), ?_⟩
  intro j ej
  have l : A.start ∘ d.s.wave j = _ := funext fun i => (h.ok.label_wave j i).static
  rw [← l, ← RingHom.map_dotProduct, dotProduct_comm, p _ ej]; split <;> simp

theorem sr : d.S * d.R = 1 := by
  have x := h.axis h.slotX
  have y := h.axis h.slotY
  ext i j : 1
  change d.S i ⬝ᵥ d.Rᵀ j = _
  fin_cases i <;> fin_cases j
  · exact (x.pair _ h.slotX).trans (ite_eq_left rfl)
  · exact (y.pair _ h.slotX).trans (ite_eq_right h.distinct)
  · exact dot_self_cross ..
  · exact (x.pair _ h.slotY).trans (ite_eq_right h.distinct.symm)
  · exact (y.pair _ h.slotY).trans (ite_eq_left rfl)
  · exact dot_cross_self ..
  · rw [dotProduct_comm]; exact dot_self_cross ..
  · rw [dotProduct_comm]; exact dot_cross_self ..
  · rw [dotProduct_comm]
    change crossProduct (d.s.wave d.X) (d.s.wave d.Y) ⬝ᵥ
      crossProduct (d.axis d.X) (d.axis d.Y) = 1
    rw [cross_dot_cross, x.pair _ h.slotX, y.pair _ h.slotY, y.pair _ h.slotX]
    simp [h.distinct]

omit h [Params] in
private theorem diff {x y : w.Sym} (a : Label x) (b : Label y) : Label (x - y) :=
  ⟨a.static.sub b.static, fun i => (a.indep i).sub (b.indep i)⟩

omit h [Params] in
private theorem label_complete {x y u v : DifferentialLayer.Vec w.Sym}
    (hx : DifferentialLayer.VPred Label x) (hy : DifferentialLayer.VPred Label y)
      (hu : DifferentialLayer.VPred Label u) (hv : DifferentialLayer.VPred Label v) :
    DifferentialLayer.MPred Label (complete x y u v) :=
  complete_pred id (fun a b c e => diff (a.mul b) (c.mul e)) hx hy hu hv

theorem R : DifferentialLayer.MPred Label d.R :=
  fun i j => label_complete (h.axis h.slotX).label (h.axis h.slotY).label
    (h.ok.label_wave _) (h.ok.label_wave _) j i

theorem S : DifferentialLayer.MPred Label d.S :=
  label_complete (h.ok.label_wave _) (h.ok.label_wave _)
    (h.axis h.slotX).label (h.axis h.slotY).label

theorem laws : d.cell.Laws := h.ok.laws _

theorem frame : (Cell.FramePair d.cell) d.R d.S where
  laws := h.laws
  sr := h.sr
  slowR i j := Score.slow_label (h.R i j)
  dtR i j := (h.R i j).static.dt
  slowS i j := Score.slow_label (h.S i j)
  dtS i j := (h.S i j).static.dt

theorem rs : d.R * d.S = 1 := h.frame.rs

theorem R_quiet : DifferentialLayer.MPred d.quiet d.R := fun i j => (h.R i j).indep _

theorem S_quiet : DifferentialLayer.MPred d.quiet d.S := fun i j => (h.S i j).indep _

end Valid
end Reel
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
