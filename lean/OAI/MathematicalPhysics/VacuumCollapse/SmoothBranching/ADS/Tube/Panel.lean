module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabWave

/-!
# Quietness and linearity for panel circuits
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Panel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

variable [Setup] [UIdx]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Action E}
variable {u : Fld Split} {Y Y' : Fld Res} {s s' : Fld State}

lemma Wired.quiet (hf : Wired (@f)) (z : ℝ)
    (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) :
    Quiet (f z u Y s) := by
  induction hf with
  | input => exact hY.pair hs
  | pair _ _ a b => exact a.pair b
  | gate B cd off _ _ a =>
    refine ⟨((Fine.const z).pair ((hu.pair hu.parts).pair a.toFine)).post
      (fun _ => cd.contDiffAt), fun x hx => ?_⟩
    simp only [a.still x hx, off]
  | wave W _ a => exact (W.quiet_send a).parts
  | groutDiv _ a => exact grout.quiet_send a.edge₃

lemma Wired.add (hf : Wired (@f))
    (hu : Fine u) (hY : Quiet Y) (hY' : Quiet Y') (hs : Quiet s) (hs' : Quiet s') :
    f 0 u (Y + Y') (s + s') = f 0 u Y s + f 0 u Y' s' := by
  induction hf <;> beta_reduce at *
  case input => rfl
  case pair _ _ a b => rw [a, b]; rfl
  case gate lin _ _ a =>
    rw [a]
    exact funext fun _ => (lin _).map_add _ _
  case wave W _ h a =>
    have hf := (h.quiet 0 hu hY hs).toFine
    have hf' := (h.quiet 0 hu hY' hs').toFine
    rw [a, W.send_add hf hf']
    exact extD_add LinearMap.id (W.fine_send hf) (W.fine_send hf')
  case groutDiv h a =>
    have hf := (h.quiet 0 hu hY hs).toFine
    have hf' := (h.quiet 0 hu hY' hs').toFine
    rw [a, edge₃_eq, extD_add _ hf hf']
    exact grout.send_add (hf.extD _) (hf'.extD _)

omit [Setup] [UIdx] [FiniteDimensional ℝ E] in
lemma extD_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Frm E →ₗ[ℝ] F) (c : ℝ) (g : Fld E) :
    extD d (c • g) = c • extD d g := by
  funext x
  rw [Pi.smul_apply, extD, extD, ← map_smul]
  exact congrArg d (funext fun _ => pd_const_smul c)

lemma Wired.smul (hf : Wired (@f))
    (hu : Fine u) (hY : Quiet Y) (hs : Quiet s) (c : ℝ) :
    f 0 u (c • Y) (c • s) = c • f 0 u Y s := by
  induction hf <;> beta_reduce at *
  case input => rfl
  case pair a b => rw [a, b]; rfl
  case gate lin _ _ a =>
    rw [a]
    exact funext fun _ => (lin _).map_smul _ _
  case wave W _ h a =>
    rw [a, W.send_smul (h.quiet 0 hu hY hs).toFine]
    exact extD_smul LinearMap.id ..
  case groutDiv h a =>
    rw [a, edge₃_eq, extD_smul]
    exact grout.send_smul ((h.quiet 0 hu hY hs).toFine.extD _) c

lemma Wired.sub (hf : Wired (@f))
    (hu : Fine u) (hY : Quiet Y) (hY' : Quiet Y') (hs : Quiet s) (hs' : Quiet s') :
    f 0 u (Y - Y') (s - s') = f 0 u Y s - f 0 u Y' s' := by
  rw [eq_sub_iff_add_eq, ← hf.add hu (hY.sub hY') hY' (hs.sub hs') hs',
    sub_add_cancel, sub_add_cancel]

lemma Wired.nil (hf : Wired (@f))
    (hu : Fine u) :
    f 0 u 0 0 = 0 := by
  simpa only [zero_smul] using hf.smul hu .zero .zero 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Panel
