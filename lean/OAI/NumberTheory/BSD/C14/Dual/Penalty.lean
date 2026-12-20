module

public import OAI.NumberTheory.BSD.C14.Dual.Spec
public import OAI.NumberTheory.BSD.C03.Form.Embed
import OAI.NumberTheory.BSD.C03.Form.LatSub

/-!
# Leakage penalty

Given local dual cut Y at duration t and bundle B, `v.penalty t B Y`
has the same generic fiber, modified to add a fee for leakage outside
Y, weighted by `v.n`.

This lets us use categorical tools (HN convolution, etc.) directly
on comparisons incorporating such penalties. Tensor compatibility in
a separate file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC}

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ) (B : A.Bundle)

/-- Modify by local target, then twist up by duration. -/
def penaltyForm (Y : (v.RL t B).DCut) : A.Form B.fiber :=
  v.shift (max t 0) (v.embed t B ((v.wrapR t B).symm (ofDual Y))).form

/-- Bundle modified to penalize leakage. Fiber definitionally unchanged. -/
@[implicit_reducible] def penalty (Y : (v.RL t B).DCut) : A.Bundle :=
  (v.penaltyForm t B Y).bundle

@[simp] theorem penalty_rank (Y : (v.RL t B).DCut) :
    (v.penalty t B Y).rank = B.rank := rfl

@[simp] theorem penalty_form (Y : (v.RL t B).DCut) :
    (v.penalty t B Y).form = v.penaltyForm t B Y :=
  (v.penaltyForm t B Y).bundle_form

section arrow
variable {B} {D : A.Bundle} (f : B ⟶ᵦ D) (X : (v.RL t B).DCut) (Y : (v.RL t D).DCut)

theorem integral_penalty_iff :
    (v.penalty t B X).Integral (v.penalty t D Y) f.fiber ↔
      ((v.redL t).map f.obj).dmap Y ≤ X := by
  change (v.penaltyForm t B X).Integral (v.penaltyForm t D Y) f.fiber ↔ _
  rw [penaltyForm, penaltyForm, v.integral_shift_shift_iff, Hom.dmap_le_iff_le_dcomap]
  exact v.integral_embed_iff t f _ _

/-- Arrow between penalized bundles induced by an arrow respecting the local target. -/
def penaltyHom (h : ((v.redL t).map f.obj).dmap Y ≤ X) :
    v.penalty t B X ⟶ᵦ v.penalty t D Y :=
  ((v.integral_penalty_iff t f X Y).mpr h).lift

@[simp] theorem penaltyHom_fiber (h : ((v.redL t).map f.obj).dmap Y ≤ X) :
    (v.penaltyHom t f X Y h).fiber = f.fiber :=
  Bundle.Integral.lift_fiber _

end arrow

/-! ### Fee after twisting -/

@[simp] theorem dgood_tw (X : B.DCut) : (v.tw t B).DGood X ↔ B.DGood X :=
  v.good_tw t B (ofDual X)

theorem fee_tw {X : B.DCut} (hx : B.DGood X) :
    (v.tw t B).fee X = B.fee X + v.n * t * len X := by
  rw [Bundle.fee, v.mass_tw, v.price_tw t B hx.good, Bundle.fee, DCut.len_def, Bundle.rank]
  ring

/-! ### Fee with penalty -/

variable (Y : (v.RL t B).DCut)

@[simp] theorem good_penalty (U : B.Cut) :
    (v.penalty t B Y).Good U ↔ B.Good U :=
  (shift (v.embed t B ((v.wrapR t B).symm (ofDual Y))) (max t 0)).bundle_good U

@[simp] theorem dgood_penalty (X : B.DCut) :
    (v.penalty t B Y).DGood X ↔ B.DGood X :=
  v.good_penalty t B Y (ofDual X)

theorem price_penalty {U : B.Cut} (hu : B.Good U) :
    (v.penalty t B Y).price U =
      B.price U + v.n * len (v.wrapR t B (v.sp t B U) ⊓ ofDual Y) := by
  have h := v.price_shift_embed t B (max t 0) ((v.wrapR t B).symm (ofDual Y)) hu
  rw [sub_self, zero_mul, add_zero, ← v.ord_len, ← v.len_wrapR,
      map_inf, OrderIso.apply_symm_apply] at h
  exact h

theorem mass_penalty :
    (v.penalty t B Y).mass = B.mass + v.n * len (ofDual Y) := by
  have h := v.price_penalty t B Y B.good_top
  rwa [Bundle.price_top, Bundle.price_top, v.sp_top, map_top, top_inf_eq] at h

theorem fee_penalty_dsp {X : B.DCut} (hx : B.DGood X) :
    (v.penalty t B Y).fee X = B.fee X + v.n * gap (v.dsp t B X) Y := by
  rw [Bundle.fee, v.mass_penalty, v.price_penalty t B Y hx.good, Bundle.fee,
    DCut.gap_def, gap, ofDual_dsp, inf_comm (ofDual Y)]
  ring

end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place) (t : ℝ) (B : A.Bundle) (Y : (v.RL t B).DCut)

theorem price_penalty_spec {U : B.Cut} (hu : B.Good U) :
    (v.penalty t B Y).price U =
      B.price U + v.n * len (v.specL t B U ⊓ ofDual Y) := by
  rw [v.price_penalty t B Y hu, specL, v.spec_eq_sp t hu]

/-- Penalty identity for local leakage. -/
theorem fee_penalty {X : B.DCut} (hx : B.DGood X) :
    (v.penalty t B Y).fee X = B.fee X + v.n * gap (v.dspec t B X) Y := by
  rw [v.fee_penalty_dsp t B Y hx, v.dspec_eq_dsp t hx]

end Place
end OAI.NumberTheory.BSD.AC
