module

public import OAI.Analysis.AsymptoticField.CauchyInvariants
public import OAI.Analysis.AsymptoticField.InducedField
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Beam
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Impulse dynamics

A few changes of language for linearized Euler used repeatedly
in clearance. Coordinates follow the reference solution; force and
momentum stored in physical components.

* A momentum equation plus projection gives a Delta; the appearance
  of the transpose in that equation contrasts with the direct strain
  term in the recoil equation for Delta.
* Conversely if one has the momentum law (fed with velocity)
  and Delta law for velocity, one can propagate their match from
  the launching time.
* On an Euler trajectory, varying position (and possibly the launch)
  gives a handy momentum. See `rub`.

This is for Paper III RX (reactivation); the momentum correction
is analogous to the one in Skull (`circle_dot`). There one varies with
a stress and records label components (time derivative picks up the
force as well); here one varies launch/position and records physical
components, so they slot directly into our other Delta arguments.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.LinearAlgebra.CrossProduct
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3

variable [Scale]

namespace VorticityClearance

/-- Light of a compact momentum. -/
abbrev light : Set ST → Vec → Vec → Vec := MovingDomain.pullOp NearlyInternal.cLeray

/-- Velocity variation induced by displacement (read at the original
position; subtract the change from sampling the old velocity field
at a different position). -/
def stir (Y η : Vec) (q : ST) :=
  MovingDomain.dot η q - MovingDomain.strainY Y q *ᵥ η q

/-- The momentum from position variation η and a launch p in label
components. -/
def rub (Y η : Vec) (p : AsymptoticVector3 → AsymptoticVector3) (q : ST) :=
  MovingDomain.swirlDrive Y η q + MovingDomain.worldForm Y (fun z => p z.2) q

/-- An allowed incident on the workspace (stored as values on labels). -/
structure Allowed (S : Set ST) (Y h : Vec) : Prop where
  reg : RegularOn h S
  div : EqOn (MovingDomain.divY Y h) 0 S
  curl : EqOn (MovingDomain.curlY Y h) 0 S

/-- The match of a linearized solution to its inducing momentum;
includes both local and exterior measurements. Intended for compact
momentum. -/
structure Generates (S K : Set ST) (Y v h f n : Vec) : Prop where
  delta : MovingDomain.Delta S K Y v h f
  light : EqOn v (light S Y n + h) S
  glow : MovingDomain.glow S Y v = MovingDomain.emitOp NearlyInternal.cLeray S Y n
  start (t) : MovingDomain.Starts S Y v t (MovingDomain.freeze (MovingDomain.oneForm Y n) t)

namespace Dynamics

/-! ## Matching velocity to momentum

Given compact momentum n, write w for its light (with *no* imposed
field). It has the same physical curl as n. Thus to match a velocity v
to this momentum (with imposed field) we can test at curl level, provided
v satisfies the self-field/incident law.
-/

variable {S K : Set ST} {U : Set 𝓡}
  {Y v h n f η : Vec} {p : AsymptoticVector3 → AsymptoticVector3} {q : ST}

variable (g : MovingDomain.Move S Y)
include g

lemma glow_match (a : EqOn (MovingDomain.curlY Y v) (MovingDomain.curlY Y n) S) :
    MovingDomain.glow S Y v = MovingDomain.glow S Y n := by
  funext ⟨t, x⟩
  apply congrFun ((g.place t).glow_eq (v := MovingDomain.freeze n t)
    (w := MovingDomain.freeze v t) ?_) x
  rw [← MovingDomain.freeze_curlY, ← MovingDomain.freeze_curlY]
  exact fun _ hx => a hx

section

variable (r : RegularOn n S) (w : EqOn (MovingDomain.haul Y n) (f + MovingDomain.swirlDrive Y v) S)
include r w

lemma driver (hq : q ∈ S) :
    MovingDomain.dot (MovingDomain.swirl Y n) q = MovingDomain.swirl Y
      (fun z => MovingDomain.swirlDrive Y v z + f z) q := by
  rw [g.dot_swirl_drive r hq, ← MovingDomain.haul_swirl]
  apply MovingDomain.labelCurl_congr
  filter_upwards [g.nhds hq] with z hz
  rw [MovingDomain.oneForm, MovingDomain.oneForm, w hz, Pi.add_apply, add_comm]

lemma advance (a : MovingDomain.Delta S K Y v h f) {t} (s : MovingDomain.TimeStar S t)
    (b : MovingDomain.Starts S Y v t (MovingDomain.freeze (MovingDomain.oneForm Y n) t)) :
    EqOn (MovingDomain.swirl Y v) (MovingDomain.swirl Y n) S :=
  fun _ hq => MovingDomain.eq_of_dot_eq g.isOpen (g.reg_swirl a.reg) (g.reg_swirl r) (s hq)
    (b.swirl_eq (s.base hq)) (fun _ hz =>
      (a.dot_swirl (s hq _ hz)).trans (driver g r w (s hq _ hz)).symm)

lemma delta (a : MovingDomain.Current S K Y v h)
    (e : EqOn (MovingDomain.swirl Y v) (MovingDomain.swirl Y n) S) :
    MovingDomain.Delta S K Y v h f := by
  have m : RegularOn (MovingDomain.haul Y n) S :=
    (r.timeDot g.isOpen).add (g.reg_strainY.transpose.mulVec r)
  have z : RegularOn f S :=
    (m.sub (g.reg_swirlDrive a.reg)).congr fun _ hq => (eq_sub_iff_add_eq.mpr (w hq).symm)
  refine ⟨a, z, fun _ hq => (g.dot_swirl_drive_iff a.reg (z.regAt (g.nhds hq)) hq).mp ?_⟩
  rw [MovingDomain.dot_congr (e.eventuallyEq_of_mem (g.nhds hq))]
  exact driver g r w hq

end

section

variable [NearlyInternal.ColKernelTheory]
variable (i : MovingDomain.Inlage U S K)
include i

lemma incident (a : Allowed S Y h) : MovingDomain.Current S K Y h h := by
  apply Current.of_velocity g.op g.reg a.reg
  intro t
  apply Velocity.of_incident (g.place t) (i.slice t) (a.reg.freeze t)
  · rw [← MovingDomain.freeze_divY]; exact fun _ hx => a.div hx
  · rw [← MovingDomain.freeze_curlY]; exact fun _ hx => a.curl hx

variable (away : IsOpen (S \ K)) {t : 𝓡} (star : MovingDomain.TimeStar S t)
  (r : RegularOn n S) (src : MovingDomain.Inside S K n)
include away r src

variable (w : EqOn (MovingDomain.haul Y n) (f + MovingDomain.swirlDrive Y v) S)
include w

lemma of_current (a : MovingDomain.Current S K Y v h)
    (e : EqOn (MovingDomain.swirl Y v) (MovingDomain.swirl Y n) S) :
    Generates S K Y v h f n := by
  obtain ⟨j, m, c⟩ := g.of_impulse i.slice (i.lading r src) (src.curlY away)
  have eqc : EqOn (MovingDomain.curlY Y v) (MovingDomain.curlY Y n) S :=
    fun _ hq => (g.swirl_eq_iff (a.reg.regAt (g.nhds hq)) (r.regAt (g.nhds hq)) hq).mp (e hq)
  have eqg := glow_match g (eqc.trans c.symm)
  refine ⟨delta g r w a e, ?_, eqg.trans m,
    (g.starts_all_iff a.reg (g.reg_oneForm r)).mpr e⟩
  intro q hq
  rw [a.velo q hq, Pi.add_apply, eqg, light, j.velo q hq, zero_add, add_comm]

/-- Compact momentum with the right haul and projection
has all the linearized dynamics and the right measurements. -/
lemma generate (l : EqOn v (light S Y n + h) S) (a : Allowed S Y h) :
    Generates S K Y v h f n := by
  obtain ⟨j, -, c⟩ := g.of_impulse i.slice (i.lading r src) (src.curlY away)
  have k : MovingDomain.Current S K Y v h :=
    (j.add (incident g i a)).congr (eqOn_refl _ _) l (fun _ _ => (zero_add _).symm)
  refine of_current g i away r src w k fun q hq => ?_
  apply (g.swirl_eq_iff (k.reg.regAt (g.nhds hq)) (r.regAt (g.nhds hq)) hq).mpr
  rw [MovingDomain.curlY_congr .rfl (l.eventuallyEq_of_mem (g.nhds hq))]
  change MovingDomain.curlY Y (fun z => light S Y n z + h z) q = _
  rw [MovingDomain.curlY_add (j.reg.regAt (g.nhds hq)) (a.reg.regAt (g.nhds hq)), c hq, a.curl hq,
    Pi.zero_apply, add_zero]

omit g
include star

/-- For a linearized solution and momentum with the right haul,
a match at one time propagates. -/
lemma match_from (a : MovingDomain.Delta S K Y v h f)
    (b : MovingDomain.Starts S Y v t (MovingDomain.freeze (MovingDomain.oneForm Y n) t)) :
    Generates S K Y v h f n :=
  of_current a.move i away r src w a.toCurrent (advance a.move r w a star b)

end

/-! ## Varying the position

Pull rub to labels; there it is simply launch plus the
cross of a label displacement with the Cauchy invariant.
-/

open Matrix in
omit g in
theorem cross_pull {A : AsymptoticMatrix3} (ha : A.det = 1) (v η : AsymptoticVector3) :
    Aᵀ *ᵥ (v ⨯₃ (A *ᵥ η)) = (A⁻¹ *ᵥ v) ⨯₃ η := by
  have d : IsUnit A.det := ha.symm ▸ isUnit_one
  simpa only [mulVec_inv _ d, ha, one_smul] using transpose_cross_pair A (A⁻¹ *ᵥ v) η

def lag (Y η : Vec) (q : ST) := (MovingDomain.frame Y q)⁻¹ *ᵥ η q

def ω (Y : Vec) := MovingDomain.swirl Y (MovingDomain.dot Y)

lemma lag_dot (a : RegularOn η S) (hq : q ∈ S) :
    MovingDomain.dot (lag Y η) q = lag Y (stir Y η) q := by
  have z : MovingDomain.dot (lag Y η) q =
      MovingDomain.dot (fun z => (MovingDomain.frame Y z)⁻¹) q *ᵥ η q +
        (MovingDomain.frame Y q)⁻¹ *ᵥ MovingDomain.dot η q :=
    (g.reg_inv.regAt (g.nhds hq)).cdr.dirDerivWithin_mulVec (a.regAt (g.nhds hq)).cdr _
  rw [z, g.dot_frame_inv hq, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, add_comm,
    ← sub_eq_add_neg, ← Matrix.mulVec_sub]
  rfl

lemma drive (hq : q ∈ S) :
    (MovingDomain.frame Y q)ᵀ *ᵥ MovingDomain.swirlDrive Y η q = lag Y η q ⨯₃ ω Y q := by
  rw [MovingDomain.swirlDrive, ← g.frame_swirl (g.reg_dot.regAt (g.nhds hq)) hq]
  exact cross_pull (g.vol q hq) _ _

lemma form_rub (hq : q ∈ S) :
    MovingDomain.oneForm Y (rub Y η p) q =
      (MovingDomain.frame Y q)ᵀ *ᵥ MovingDomain.swirlDrive Y η q + p q.2 := by
  rw [MovingDomain.oneForm, rub, Matrix.mulVec_add]
  congr 1
  exact g.oneForm_worldForm hq (fun z => p z.2)

lemma key (hq : q ∈ S) :
    MovingDomain.oneForm Y (rub Y η p) q = (lag Y η q ⨯₃ ω Y q) + p q.2 := by
  rw [form_rub g hq, drive g hq]

lemma reg (a : RegularOn η S) (rp : RegularOn (fun z => p z.2) S) :
    RegularOn (rub Y η p) S :=
  (g.reg_swirlDrive a).add (g.reg_worldForm rp)

lemma vary (a : RegularOn η S) (m : EqOn (MovingDomain.dot (ω Y)) 0 S)
    (rp : RegularOn (fun z => p z.2) S) (hq : q ∈ S) :
    MovingDomain.haul Y (rub Y η p) q = MovingDomain.swirlDrive Y (stir Y η) q := by
  have rn := reg g a rp
  have e : MovingDomain.oneForm Y (rub Y η p) =ᶠ[nhds q] fun z => (lag Y η z ⨯₃ ω Y z) + p z.2 :=
    Filter.mem_of_superset (g.nhds hq) (fun _ => key g)
  have l : RegularAt (lag Y η) q := (g.reg_inv.mulVec a).regAt (g.nhds hq)
  have w : RegularAt (ω Y) q := (g.reg_swirl g.reg_dot).regAt (g.nhds hq)
  have z : MovingDomain.dot (fun z => p z.2) q = 0 :=
    (rp.regAt (g.nhds hq)).hasDerivAt_dot.unique (hasDerivAt_const q.1 (p q.2))
  apply g.eq_of_oneForm hq
  rw [← MovingDomain.haul_form g rn hq, MovingDomain.dot_congr e, MovingDomain.oneForm, drive g hq]
  unfold MovingDomain.dot at z ⊢
  rw [(l.cross w).cdr.dirDerivWithin_add (rp.regAt (g.nhds hq)).cdr,
    z, add_zero, l.cdr.dirDerivWithin_cross w.cdr]
  change (MovingDomain.dot _ _ ⨯₃ _) + (_ ⨯₃ MovingDomain.dot _ _) = _
  rw [lag_dot g a hq, m hq, Pi.zero_apply, map_zero, add_zero]

omit g in
lemma quiet (e : MovingDomain.Euler S K Y h 0) : EqOn (MovingDomain.dot (ω Y)) 0 S :=
  fun _ hq => (e.dot_swirl hq).trans
    ((e.move.swirl_zero_iff (.const 0) hq).mpr (MovingDomain.curlY_const 0))

omit g in
/-- Rub haul gives exactly the swirl-drive from the linearized velocity. -/
lemma haul_rub (e : MovingDomain.Euler S K Y h 0) (a : RegularOn η S) (r : Regular p) :
    EqOn (MovingDomain.haul Y (rub Y η p)) (MovingDomain.swirlDrive Y (stir Y η)) S :=
  fun _ hq => vary e.move a (quiet e) (r.comp (by fun_prop) (mapsTo_univ _ _)) hq

end Dynamics
end VorticityClearance

/-!
## Light algebra

Leray exposure and pack incidents. Leray uses density push; here we
have a move, so no Jacobian correction. Slice arguments also give
linearity at arbitrary times.
-/

namespace Repinning

open VorticityClearance

variable {S K : Set ST} {Y f g : Vec} {U : Set 𝓡}

namespace Source

lemma zero : Source S K 0 := ⟨RegularOn.const _, fun _ _ h => (h rfl).elim⟩

lemma add (a : Source S K f) (b : Source S K g) : Source S K (f + g) :=
  ⟨a.reg.add b.reg, a.inside.add b.inside⟩

lemma sub (a : Source S K f) (b : Source S K g) : Source S K (f - g) :=
  ⟨a.reg.sub b.reg, a.inside.sub b.inside⟩

lemma regular_put (a : Source S K f) (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) (t) :
    Regular (MovingDomain.put (MovingDomain.fibre S t)
      (MovingDomain.freeze Y t) (MovingDomain.freeze f t)) :=
  (h.place t).regular_put (i.slice t) (a.reg.freeze t) (a.inside.slice t)

lemma supp_put (a : Source S K f) (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) (t) :
    BoundedSupport (MovingDomain.put (MovingDomain.fibre S t)
      (MovingDomain.freeze Y t) (MovingDomain.freeze f t)) :=
  (h.place t).supp_put (i.slice t) (a.inside.slice t)

end Source

lemma leray_eq (h : MovingDomain.Move S Y) (f : Vec) (t) :
    beam .leray S Y f t = NearlyInternal.cLeray (MovingDomain.put (MovingDomain.fibre S t)
      (MovingDomain.freeze Y t) (MovingDomain.freeze f t)) :=
  h.freeze_emit NearlyInternal.cLeray f t

lemma leray_trim {Z : Vec} {D : Set ST} (h : MovingDomain.Move S Y) (h' : MovingDomain.Move D Z) {t}
    (sub : MovingDomain.fibre D t ⊆ MovingDomain.fibre S t)
    (hf : MovingDomain.Inside (MovingDomain.fibre S t)
      (MovingDomain.fibre D t) (MovingDomain.freeze f t))
    (hy : EqOn (MovingDomain.freeze Z t) (MovingDomain.freeze Y t) (MovingDomain.fibre D t))
    (he : EqOn (MovingDomain.freeze g t) (MovingDomain.freeze f t) (MovingDomain.fibre D t)) :
    beam .leray D Z g t = beam .leray S Y f t := by
  rw [leray_eq h', leray_eq h, ← (h.place t).put_restrict (h'.place t).op sub hf,
    (h'.place t).put_congr hy.symm he.symm]

lemma light_eq (S : Set ST) (Y f : Vec) (q) :
    light S Y f q = beam .leray S Y f q.1 (Y q) := rfl

lemma light_zero [NearlyInternal.ColKernelTheory] (h : MovingDomain.Move S Y) : light S Y 0 = 0 := by
  funext q
  rw [light_eq, beam_zero_at h.toTravel (fun _ _ => rfl)]
  rfl

lemma light_trim {Z : Vec} {D : Set ST} (h : MovingDomain.Move S Y) (h' : MovingDomain.Move D Z)
    {q : ST} (hq : q ∈ D)
    (sub : MovingDomain.fibre D q.1 ⊆ MovingDomain.fibre S q.1)
    (hf : MovingDomain.Inside (MovingDomain.fibre S q.1)
      (MovingDomain.fibre D q.1) (MovingDomain.freeze f q.1))
    (hy : EqOn (MovingDomain.freeze Z q.1) (MovingDomain.freeze Y q.1) (MovingDomain.fibre D q.1))
    (he : EqOn (MovingDomain.freeze g q.1) (MovingDomain.freeze f q.1) (MovingDomain.fibre D q.1)) :
    light D Z g q = light S Y f q := by
  have e : Z q = Y q := hy hq
  rw [light_eq, light_eq, leray_trim h h' sub hf hy he, e]

namespace Source

variable [NearlyInternal.ColKernelTheory]

lemma leray_add (a : Source S K f) (b : Source S K g)
    (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) :
    beam .leray S Y (f + g) = beam .leray S Y f + beam .leray S Y g := by
  rw [← sub_eq_iff_eq_add, ← beam_sub h.toTravel i (a.add b) b, add_sub_cancel_right]

lemma light_add (a : Source S K f) (b : Source S K g)
    (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) :
    light S Y (f + g) = light S Y f + light S Y g := by
  funext q
  rw [light_eq, a.leray_add b h i]
  rfl

lemma light_sub (a : Source S K f) (b : Source S K g)
    (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) :
    light S Y (f - g) = light S Y f - light S Y g := by
  rw [eq_sub_iff_add_eq, ← (a.sub b).light_add b h i, sub_add_cancel]

variable [p : Params]

lemma visible (a : Source S K f) (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) (χ) :
    Visible (expose .leray S Y f χ) := by
  apply Visible.of_regular
  intro t _
  rw [expose, leray_eq h]
  exact (RegularOn.const _).smul
    (NearlyInternal.cLeray_op.reg (a.regular_put h i t) (a.supp_put h i t))

variable [HarmonicTransfer.Return.Baseline] [HarmFrame]

lemma charge_add (a : Source S K f) (b : Source S K g)
    (h : MovingDomain.Move S Y) (i : MovingDomain.Inlage U S K) (χ) :
    emit (expose .leray S Y (f + g) χ) =
      emit (expose .leray S Y f χ) + emit (expose .leray S Y g χ) := by
  rw [← emit_add (a.visible h i χ) (b.visible h i χ)]
  congr 1
  rw [← sub_eq_iff_eq_add, ← expose_sub h.toTravel i (a.add b) b, add_sub_cancel_right]

end Source

/-! ### Incident -/

variable [p : Params]

lemma Fair.allowed {d : Ports.Dial} {D b P} (h : Fair d D b P)
    (u : MovingDomain.Travel S Y) (op : IsOpen D) (m : MapsTo (MovingDomain.along Y) S D) :
    Allowed S Y (fun q => b q.1 (Y q)) where
  reg := h.reg.comp u.reg_along m
  div := by
    rintro ⟨t, x⟩ hx
    change MovingDomain.freeze (MovingDomain.divY _ _) t x = _
    rw [MovingDomain.freeze_divY]
    exact ((u.slice t).divAt_comp hx (h.reg.regAt (op.mem_nhds (m hx))).freeze).trans (h.div (m hx))
  curl := by
    rintro ⟨t, x⟩ hx
    change MovingDomain.freeze (MovingDomain.curlY _ _) t x = _
    rw [MovingDomain.freeze_curlY]
    exact ((u.slice t).curlAt_comp hx (h.reg.regAt (op.mem_nhds (m hx))).freeze).trans (h.curl (m hx))

end Repinning
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
