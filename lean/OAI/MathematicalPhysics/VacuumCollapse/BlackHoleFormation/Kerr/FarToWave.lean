module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarErr
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataPoint
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Wave
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisComm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataLemmas

/-!
# Translating the fields and parameter costs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.CEFE
open Far

variable {d : Drum}

namespace Sheet
open SmoothBranching

variable (s : Sheet d)

def wave : Wave d (V 4) Spin (Frm TAlg) where
  p := s.p
  q := s.p.P 0
  u := s.err.spin
  a := s.err.a

theorem wave_q [UIdx] (z : d.zone.Loc) :
    s.wave.q z = deriv s.h.p (z.val 0) := by
  simpa only [ite_true] using! s.P_p 0 z

theorem radial_p : Jet.Z .radial s.wave.p = 0 := by
  apply Jet.ext; intro i z
  change Jet.D _ s.p z = 0
  rw [s.D_p, show d.vec .radial z 0 = 0 from rfl, zero_smul]

theorem radial_q : Jet.Z .radial s.wave.q = 0 := by
  have e : s.wave.q = Jet.Z .time s.wave.p := by
    have he : d.vec .time = Jet.const d.zone (Pi.single 0 1) :=
      Jet.ext fun z => Axis.time_vec z.val
    rw [Jet.Z, he]; rfl
  rw [e, Jet.Z_comm_time, radial_p, Jet.Z, Jet.D_zero]

theorem wave_param {t : d.Time} (h : s.err.Param 1 true t) (hr : ‖s.ref‖ ≺₀ 1) :
    s.wave.Param 1 true t where
  p n z ht := by
    have he : s.wave.p = s.err.p + Jet.const d.zone s.ref :=
      (sub_add_cancel ..).symm
    rw [he]
    exact (h.cap z ht n).zcap.add (Jet.Cap.const hr)
  q n := h.slabs.mono fun _ _ hh z hz => by
    have he : s.wave.q = s.err.p.P 0 := by
      rw [err_p, Jet.P, Jet.D_sub, Jet.D_const, sub_zero]; rfl
    rw [he]
    exact (hh z hz n 0).zcap

end Sheet

namespace Ctx

variable (c : Ctx)

def wave := c.s.wave - c.s'.wave

theorem wave_u : c.wave.u = c.err.spin :=
  Jet.ext fun z => (map_sub Spin.ofTwoL (c.s.err.w z) (c.s'.err.w z)).symm

theorem wave_a : c.wave.a = c.err.a := rfl

theorem wave_param {θ : Bool} {t : c.d.Time} (h : c.err.Param c.ε true t) :
    c.wave.Param c.ε θ t where
  p n z ht := by
    rw [show c.wave.p = c.err.p from c.err_p.symm]
    exact (h.cap z ht n).zcap.of_little
  q n := h.slabs.mono fun _ _ hh z hz => by
    have he : c.wave.q = c.err.p.P 0 := by
      rw [err_p, Jet.P, Jet.D_sub]; rfl
    rw [he]
    exact (hh z hz n 0).zcap.of_little

end Ctx
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
