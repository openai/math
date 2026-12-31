module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.SynchronizingAngularAnswer
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.VariationWithRelabeling
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakCalc
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Position recovery to velocity recovery

Paper IV, CF.f. In the synchronized offset we substitute the smooth
nominal representative: then we can normalize translations and take
a material derivative without needing high regularity of the actual
velocity.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RotatingShear.Decode

open Analysis.AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
variable {a : Aperture} {m : Motion} {C : Capture}
  {v : AsymptoticVector3 → AsymptoticVector3} {fee : AsymptoticVector3 → 𝓡}
variable {g : Generator}

structure Synced (a : Aperture) (m : Motion) (C : Capture)
    (v : AsymptoticVector3 → AsymptoticVector3) (g : Generator) : Prop extends InSync a m C v g where
  ctrl : Controls a m
  valid : Valid a m C
  relabel : ∀ x ∈ a.core, ‖v x‖ ≤ exp a.d

section
variable (m : Motion) (C : Capture) (v : AsymptoticVector3 → AsymptoticVector3) (g : Generator)

def delay (t : 𝓡) := C.r t + g.age t

/-- Offset using the representative, at fixed label. -/
def shift (x : AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  m.Z v t x - g.mat *ᵥ m.F t x - delay C g t • C.fields.H t (m.F t x)

def frame : Gauge :=
  ⟨g, shift m C v g 0⟩

def gap (x : AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  shift m C v g x t - (frame m C v g).T t

def advect (x : AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  RotatingShear.dt (gap m C v g x) t - C.fields.B t x *ᵥ gap m C v g x t

def residual (x : AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  corrected m C.r C.fields t (m.F t x) - response C.fields (frame m C v g) t (m.F t x)

end

theorem chain {f : Flow} (hf : Regular (Function.uncurry f))
    {z : 𝓡 → AsymptoticVector3} (hz : Regular z) (t : 𝓡) :
    HasRegularDerivAlongAt t 1 (fun s ↦ f s (z s))
      (dt f t (z t) + jacobianWithin univ (f t) (z t) *ᵥ RotatingShear.dt z t) := by
  rw [jacobianWithin_mulVec]
  have h := hf.atPoint (x := (t, z t))
  exact HasRegularDerivAlongAt.comp (f := fun s ↦ (s, z s)) ⟨h, h.dirDerivWithin_pair _ _⟩
    (HasRegularDerivAlongAt.id.prod (hz.atPoint.cdat 1))

namespace Synced
attribute [local trop_rule] norm_mulVec_le

variable (H : Synced a m C v g)
include H

theorem shift_regular (x : AsymptoticVector3) : Regular (shift m C v g x) := by
  have hf := time_slice H.ctrl.regular_F x
  exact ((regular_Z_time H.ctrl x).sub ((RegularOn.const _).mulVec hf)).sub
    (((H.valid.window false).regular_r.add (regular_age g)).smul
      ((H.valid.fields false).reg.after (.prod .id hf)))

theorem gap_regular (x : AsymptoticVector3) : Regular (gap m C v g x) :=
  (H.shift_regular x).sub (H.shift_regular 0)

theorem dt_Z (x : AsymptoticVector3) (t : 𝓡) :
    dt (m.Z v) t x = dt m.Y t x + A' m t x *ᵥ v x := by
  have ha := (time_slice H.ctrl.A_regular x).atPoint (x := t)
  exact (((time_slice H.ctrl.regular_Y x).atPoint.cdat 1).add
    ⟨ha.mulVec (.const (v x)), ha.dirDerivWithin_mulVec_const _ _⟩).eqn

variable {x : AsymptoticVector3} {t : 𝓡} {b : Bool}

section

variable (hx : x ∈ a.core) (ht : t ∈ (C.window b).span)

include ht

theorem dt_delay : HasRegularDerivAlongAt t 1 (delay C g) (m.clock t + g 4) := by
  have hw := H.valid.window b
  refine HasRegularDerivAlongAt.add ⟨hw.regular_r.atPoint, hw.clock _ ht⟩ ?_
  refine ((HasRegularDerivAlongAt.id.const_mul (g 4)).add (.const (g 5))).of_eq ?_
  rw [mul_one, add_zero]

theorem dt_shift (x : AsymptoticVector3) :
    RotatingShear.dt (shift m C v g x) t =
      dt (m.Z v) t x - g.mat *ᵥ dt m.F t x -
      ((m.clock t + g 4) • C.fields.H t (m.F t x) +
        delay C g t • (dt C.fields.H t (m.F t x) +
          jacobianWithin univ (C.fields.H t) (m.F t x) *ᵥ dt m.F t x)) := by
  have hf := time_slice H.ctrl.regular_F x
  have hz := ((regular_Z_time (v := v) H.ctrl x).atPoint (x := t)).cdat 1
  have hl : HasRegularDerivAlongAt t 1 (fun s ↦ g.mat *ᵥ m.F s x) (g.mat *ᵥ dt m.F t x) :=
    ⟨(RegularAt.const g.mat).mulVec hf.atPoint, hf.atPoint.dirDerivWithin_const_mulVec _ _⟩
  exact ((hz.sub hl).sub ((H.dt_delay ht).smul
    (chain (H.valid.fields b).reg hf t))).eqn

theorem delay_bound : ‖delay C g t‖ ≤ exp (10 ^ 6 * a.d) := by
  rw [delay]
  trop [(band_age g).norm t ht, H.linear, (H.valid.window b).r_bound _ ht, lin% a.d_pos]

include hx

theorem sample : AtSample a m (C.window b) C.fields t x :=
  (H.valid.fields b).sample x hx t ht

theorem material :
    dt (m.Z v) t x = C.fields.U t (m.F t x) + C.fields.B t x *ᵥ m.Z v t x := by
  rw [H.dt_Z, (H.sample hx ht).variation, (H.sample hx ht).tangent,
    Motion.Z, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-! ### Low bounds -/

theorem H_bound : ‖C.fields.H t (m.F t x)‖ ≤ exp a.d := by
  trop [(H.sample hx ht).vel, (H.sample hx ht).velApprox,
    lin% a.d_pos, lin% (C.window b).δ_pos]

theorem grad_bound : ‖jacobianWithin univ (C.fields.H t) (m.F t x)‖ ≤ exp a.d := by
  trop [((H.valid.fields b).band x hx).norm _ ht, (H.sample hx ht).gradApprox,
    lin% a.d_pos, lin% (C.window b).δ_pos]

theorem shift_bound : ‖shift m C v g x t‖ ≤ exp (2 * 10 ^ 6 * a.d) := by
  rw [shift, Motion.Z]
  trop [lin% a.d_pos, (H.sample hx ht).posVar, H.relabel x hx,
    ((H.valid.window b).band_A x hx).norm _ ht, norm_mat g, H.linear,
    (H.sample hx ht).pos, H.delay_bound ht, H.H_bound hx ht]

theorem rate_bound : ‖RotatingShear.dt (shift m C v g x) t‖ ≤ exp (2 * 10 ^ 6 * a.d) := by
  rw [H.dt_shift ht x, H.dt_Z]
  have hs := H.sample hx ht
  have hw := H.valid.window b
  trop [lin% a.d_pos, hs.velVar, H.relabel x hx, (hw.band_A' x hx).norm _ ht,
    norm_mat g, H.linear, hs.vel, H.ctrl.clock _ (hw.span ht), norm_le_pi_norm g 4,
    H.H_bound hx ht, H.delay_bound ht, hs.velRate, H.grad_bound hx ht]

end

theorem bound : GaugeBound a C.window (frame m C v g) where
  linear := H.linear.trans (by trop [lin% a.d_pos])
  reg := H.shift_regular 0
  offset _ _ ht := H.shift_bound (zero_core _) ht
  rate _ _ ht := H.rate_bound (zero_core _) ht

theorem dt_gap (x : AsymptoticVector3) (t : 𝓡) :
    RotatingShear.dt (gap m C v g x) t =
    RotatingShear.dt (shift m C v g x) t - (frame m C v g).T' t :=
  (H.shift_regular x).atPoint.cdr.dirDerivWithin_sub H.bound.reg.atPoint.cdr _

/-! ### Weak estimates -/

theorem shift_ni (x : AsymptoticVector3) (b : Bool) :
    NearlyInternalOn (shift m C v g x) (C.window b).span :=
  (H.shift_regular x).ni.onSet

theorem replace (hx : x ∈ a.core) {ψ} (hp : Test (C.window b) ψ) :
    ‖(C.window b).pair ψ (shift m C v g x) -
      (C.window b).pair ψ (fun t ↦ offset m C v g t x)‖ ≤
        exp (-0.996 * (C.window b).δ) := by
  have hn := (regular_offset_time (v := v) H.ctrl H.valid.toScanOK g x).ni.onSet
    (S := (C.window b).span)
  rw [← Window.pair_sub hp.ni (H.shift_ni x b) hn]
  refine (Weak.of_bound ((H.shift_ni x b).sub hn) ?_).test hp
  intro t ht
  have he : shift m C v g x t - offset m C v g t x =
      delay C g t • (dt m.F t x - C.fields.H t (m.F t x)) := by
    simp only [shift, offset, delay, column, inputColumn, smul_sub, add_smul]
    abel
  rw [he]
  trop [H.delay_bound ht, (H.sample hx ht).velApprox, lin% (H.valid.window b).gain, lin% a.d_pos]

theorem gap_weak (hx : x ∈ a.core) (b : Bool) :
    Weak (C.window b) (gap m C v g x) (exp (-0.996 * (C.window b).δ)) where
  ni := (H.gap_regular x).ni.onSet
  bound t ht := by
    rw [gap]
    trop [H.shift_bound hx ht, H.bound.offset b t ht, lin% (H.valid.window b).gain, lin% a.d_pos]
  test := by
    intro ψ hp
    change ‖(C.window b).pair ψ (fun t ↦ shift m C v g x t - shift m C v g 0 t)‖ ≤ _
    rw [Window.pair_sub hp.ni (H.shift_ni x b) (H.shift_ni 0 b)]
    exact um_trans (H.replace hx hp)
      (um_trans' (H.position b x hx ψ hp) (H.replace (zero_core a) hp))

theorem advect_weak (hx : x ∈ a.core) (b : Bool) :
    Weak (C.window b) (advect m C v g x) (exp (-0.99 * (C.window b).δ)) := by
  have hw := H.gap_weak hx b
  have hd : Weak (C.window b) (RotatingShear.dt (gap m C v g x)) (exp (-0.99 * (C.window b).δ)) := by
    refine hw.diff (dt_regular (H.gap_regular x)).ni.onSet
      (fun t _ ↦ (dt_spec (H.gap_regular x) t).hasDerivWithinAt) ?_ ?_
    · intro t ht
      rw [H.dt_gap]
      trop [H.rate_bound hx ht, H.bound.rate b t ht, lin% (H.valid.window b).gain, lin% a.d_pos]
    · rw [(H.valid.window b).omega]
      trop [lin% (H.valid.window b).gain, a.budget]
  have hB := (H.valid.fields b).band x hx
  exact (hd.sub (hB.mulVec_weak hw)).mono (by trop [lin% (H.valid.window b).gain, lin% a.d_pos])

/-! ### Recovering velocity -/

/-- The discrepancy only sees errors in the smooth representative. -/
theorem discrepancy (hx : x ∈ a.core) (b : Bool) :
    Weak (C.window b) (residual m C v g x - advect m C v g x)
      (exp (-0.99 * (C.window b).δ)) := by
  let e t := dt m.F t x - C.fields.H t (m.F t x)
  let J t := jacobianWithin univ (C.fields.H t) (m.F t x)
  have eq t (ht : t ∈ (C.window b).span) :
      (residual m C v g x - advect m C v g x) t =
        g.mat *ᵥ e t + delay C g t • (J t *ᵥ e t) -
          (C.fields.B t x - J t) *ᵥ
            (g.mat *ᵥ m.F t x + (frame m C v g).T t +
              delay C g t • C.fields.H t (m.F t x)) := by
    rw [Pi.sub_apply, advect, H.dt_gap, H.dt_shift ht, H.material hx ht]
    dsimp only [residual, corrected, response, gap, shift, frame, delay, J, e]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, add_smul, smul_add, smul_sub]
    abel
  apply Weak.of_bound
  · have hx₀ := time_slice H.ctrl.regular_F x
    have hz := RegularOn.id.prod hx₀
    let I := (C.window b).span
    have hf := (H.valid.fields b).reg
    have hj := ((hf.jacobianWithin_slice isOpen_univ).after hz).ni.onSet (S := I)
    have hv := (hf.after hz).ni.onSet (S := I)
    have hb := ((H.valid.fields b).band x hx).ni
    have he := ((dt_regular hx₀).ni.onSet (S := I)).sub hv
    have hd := ((H.valid.window b).regular_r.add (regular_age g)).ni.onSet (S := I)
    have ho := (((NearlyInternalOn.const g.mat).mulVec
      (hx₀.ni.onSet (S := I))).add H.bound.reg.ni.onSet).add
      (hd.smul hv)
    exact ((((NearlyInternalOn.const g.mat).mulVec he).add (hd.smul (hj.mulVec he))).sub
      ((hb.sub hj).mulVec ho)).congr (fun t ht => eq t ht)
  · intro t ht
    rw [eq t ht]
    have hs := H.sample hx ht
    trop [hs.velApprox, hs.gradApprox, hs.pos, H.H_bound hx ht, H.grad_bound hx ht,
      norm_mat g, H.linear, H.delay_bound ht, H.bound.offset b t ht,
      lin% (H.valid.window b).gain, lin% a.d_pos]

theorem velocity (hx : x ∈ a.core) (b : Bool) :
    Weak (C.window b) (residual m C v g x) (exp (-0.99 * (C.window b).δ)) := by
  simpa only [Pi.sub_apply, sub_add_cancel, max_self] using
    (H.discrepancy hx b).add (H.advect_weak hx b)

end Synced

/-- Velocity recovery at the samples, up to a common gauge. -/
public theorem samples (hc : Controls a m) (hC : Valid a m C) (hs : NullSignal a m v fee) :
    ∃ G, GaugeBound a C.window G ∧ ∀ b, ∀ x ∈ a.core, Read m G C b x := by
  obtain ⟨g, hg⟩ := synchronized hc hC.toScanOK hs
  have H : Synced a m C v g := ⟨hg, hc, hC, fun _ hx ↦ (hs.jet_v _ hx).norm⟩
  exact ⟨_, H.bound, fun b _ hx ↦ H.velocity hx b⟩

end StableCascade.RotatingShear.Decode

end

end OAI.MathematicalPhysics.NavierStokes
