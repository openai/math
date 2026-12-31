module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.obiMomentLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces

/-!
# Tangent path and physical linearization

## The route

Differentiating the full Engine update along a line in waking moments.

Crucially the derivative factors through the **drives** (geometry and
pressure) in each engine bank; drives have variations that are themselves
waking; and waking changes in drive can always be made on a fixed-radius
ball. This yields a sup bound of bundle and moments variations based just
on drive variation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField ElasticDrive Filter
open scoped FastPack Topology

section

open ElasticDrive.Extension
open scoped Pointwise

variable [Scale]

/-! ### Waking changes in drive -/

open Packet (Agree Good)

def waking (w : Width) : Submodule 𝓡 Ypk where
  carrier := {f | Good w f ∧ Agree (Column front) f 0}
  zero_mem' := ⟨(IsTest.good _).disk.zero, .refl _ _⟩
  add_mem' := fun h g => ⟨h.1.add g.1, (h.2.add g.2).trans (.of_eq (add_zero _))⟩
  smul_mem' := fun c _ h => ⟨h.1.smul c, (h.2.smul c).trans (.of_eq (smul_zero _))⟩

theorem waking_closed (w) : IsClosed (waking w : Set Ypk) :=
  (IsTest.good w).closed.inter (Packet.agree_zero_test _).closed

theorem waking_of_agree {w} {f g : Ypk} (hf : Good w f) (hg : Good w g)
    (ha : Agree (Column front) f g) : f - g ∈ waking w :=
  ⟨hf.sub hg, (ha.sub (.refl _ _)).trans (.of_eq (sub_self g))⟩

def driveWake (w : Width) : Submodule 𝓡 Drive :=
  Submodule.prod ⊥ ((waking w).prod (waking w))

private theorem driveWake_closed (w) : IsClosed (driveWake w : Set Drive) :=
  isClosed_singleton.prod ((waking_closed w).prod (waking_closed w))

section

variable [Vacuum] [Reference] {i : Bank}

private theorem ball {w} (h : (origin.drive i).OK w i)
    (v : Drive) (hv : v ∈ driveWake w) (hn : ‖v‖ ≤ Drive.error) :
    ((origin.drive i) + v).OK w i := by
  have gr : ((origin.drive i) + v).gr = (origin.drive i).gr := by
    change (origin.drive i).gr + v.gr = _
    rw [show v.gr = 0 from hv.1, add_zero]
  obtain ⟨_, ny, np⟩ := (show ‖v.gr‖ ≤ Drive.error ∧ ‖v.dY‖ ≤ Drive.error ∧ ‖v.p‖ ≤ Drive.error
    by simpa only [Prod.norm_def, max_le_iff] using hn)
  exact {
    gr := gr.symm ▸ h.gr
    gr_real := by rw [gr]; exact h.gr_real
    gr_close := by rw [gr]; exact h.gr_close
    dY := h.dY.add hv.2.1.1
    p := h.p.add hv.2.2.1
    dY_close := by
      rw [show (origin.drive i + v).dY - origin.dY i = v.dY from add_sub_cancel_left ..]
      exact Packet.wake_wOver hv.2.1.1.macro hv.2.1.2 ny
    p_close := by
      rw [show (origin.drive i + v).p - origin.p i = v.p from add_sub_cancel_left ..]
      exact Packet.wake_wOver hv.2.2.1.macro hv.2.2.2 np }

variable [Challenge] [ElasticDrive.Base] [GratingSpectrum] [Ride.Solver] [Wake.Factory]

/-- A derivative of the bundle in a waking direction, calculated along an
actual curve that stays within the front data. -/
structure Path (i : Bank) (w : World) (D : 𝓡 → Drive) (e : Drive) (y : Bundle) : Prop where
  wake : e ∈ driveWake w.width
  small : ‖y‖ ≤ Real.exp 1e3 * ‖e‖
  drive : Var D (origin.drive i) e
  bundle : Var (fun t => bundle i (D t)) (origin.active i) y
  valid : ∀ᶠ t in 𝓝 0, (D t).OK w.width i
  stay : ∀ᶠ t in 𝓝 0, D t - origin.drive i ∈ driveWake w.width

variable [Admission] [CastLaw]

private theorem path {w : World} {D e} (hd : Var D (origin.drive i) e)
    (hm : ∀ᶠ t in 𝓝 0, (D t).OK w.width i ∧ D t - origin.drive i ∈ driveWake w.width) :
    ∃ y, Path i w D e y := by
  have hs := hm.mono (fun _ h => h.2)
  have he : e ∈ driveWake w.width :=
    Asymptotic.tangent_mem (driveWake_closed _) (fun _ h _ => Submodule.smul_mem _ _ h) hd.deriv
      (by rw [hd.zero]; exact hs)
  obtain ⟨A, hn, h⟩ := Asymptotic.RigOn.tangent (CastLaw.rig w i)
    (fun _ hx => (CastLaw.good w hx).norm)
    (driveWake w.width) _ (Real.exp_pos _) (ball (Admission.ok w.width i))
  rw [one_div, ← Real.exp_neg, neg_neg] at hn
  exact ⟨A ⟨e, he⟩, he, A.le_of_opNorm_le hn _, hd,
    ⟨congrArg _ hd.zero, h D _ hd.zero hd.deriv hs⟩, hm.mono (fun _ h => h.1), hs⟩

end

/-! ### Along a line in the wake -/

def routed (x : Rows) (u : Skt) (e : Ypk) (i : Bank) : Drive :=
  match i with
  | .core =>
    (0, -(liftY (intY .core (x .spin).n) + uppY .core (x .core).n),
      liftY u + priY (x .core).g)
  | .spin =>
    (0, -uppY .core (x .spin).n,
      liftY u + (liftY (intY .core (x .core).g) + priY (x .spin).g + e))

variable [Challenge] [Reference] {x : Duo Rows}

section
variable [DirectMap] [FullOp] [WakeOpLaw]

private theorem step_var (hx : x ∈ V) :
    Var (fun t => FullOp.step seedInput (momentLine x t)) seedRows (Extension.L x) := by
  have g0 := WakeOpLaw.rig.comp ((RigOn.const seedInput).prodMk (momentLine_rig x))
    (fun _ ht => ⟨nearby_seed_input, momentLine_maps x ht⟩)
  have g : RigOn (fun t => FullOp.step seedInput (momentLine x t)) (patch x) := g0
  simp only [Extension.L, lineDeriv, zero_add, F_ref, deriv_sub_const]
  exact Var.at_zero g (near hx) (by rw [momentLine_zero, WakeOpLaw.seed])

variable [ElasticOp] [Vacuum] [ElasticDrive.Base]
  [GratingSpectrum] [Ride.Solver] [Wake.Factory] [CastOpLaw]
  [Elastic] [ElasticDryLaw]

/-- Preservation of the diagonal needed for norm estimates on pairs. -/
theorem diagonal (hx : x ∈ V) (he : x .wet = x .dry) :
    Extension.L x .wet = Extension.L x .dry := by
  have h := step_var hx
  apply (h.apply _).eq (h.apply _)
  filter_upwards [near hx] with t hpatch
  have ht := momentLine_maps x hpatch
  have r : momentLine x t .wet = momentLine x t .dry :=
    congrArg (fun u => origin.rows + t • u) he
  have e := ElasticDryLaw.pure (nearbyRows.sub_elasticDomain ht) r.symm
  have s : form seedInput (momentLine x t) .wet = form seedInput (momentLine x t) .dry :=
    Prod.ext rfl (Prod.ext r e.symm)
  funext i
  rw [CastOpLaw.step, CastOpLaw.step, s]

end

variable [DirectMap] [ElasticOp] [ElasticOpLaw] [Vacuum] [FormLaw] {w : World} {i : Bank}

/-- Variation in drive. First-order route through geometry and pressure. -/
def route (x : Duo Rows) (w : World) (i : Bank) :=
  routed (x w) (swell x w) (bend x w) i

private theorem drive_var [ExteriorPotential.API] (hx : x ∈ V) :
    Var (fun t => (stateLine x w t).drive i) (origin.drive i) (route x w i) := by
  have g := stateLine_rig x w
  have hu : Var (fun t => (stateLine x w t).bore) origin.bore (swell x w) := by
    have d : RigOn State.bore {s | ExteriorPotential.Valid s.iY} := State.rig_bore (fun _ h => h)
    have b := d.comp g fun _ h =>
      (FormLaw.bounds nearby_seed_input (momentLine_maps x h)).valid w
    exact Var.at_zero b (near hx) (congrArg State.bore (stateLine_zero x w))
  have he : Var (fun t => (stateLine x w t).elastic) origin.elastic (bend x w) :=
    Var.at_zero g.snd.snd (near hx) (congrArg State.elastic (stateLine_zero x w))
  have row : Var (fun t => (stateLine x w t).rows) origin.rows (x w) :=
    (Var.line seedRows x).apply w
  have nc := (row.apply .core).fst
  have ns := (row.apply .spin).fst
  have gc := (row.apply .core).snd.snd
  have gs := (row.apply .spin).snd.snd
  have gr := Var.const origin.gr
  have pu := (hu.cmap liftY).const_add (origin.feed.dp i)
  cases i with
  | core =>
    have ny := ((ns.cmap (intY .core)).cmap liftY).add (nc.cmap (uppY .core))
    exact gr.prodMk ((ny.const_sub (origin.feed.dY .core)).prodMk (pu.add (gc.cmap priY)))
  | spin =>
    have pg := ((gc.cmap (intY .core)).cmap liftY).add (gs.cmap priY)
    exact gr.prodMk
      (((ns.cmap (uppY .core)).const_sub (origin.feed.dY .spin)).prodMk (pu.add (pg.add he)))

variable [Capacity] [Elastic] [Rectification.Solver] [Demand] [ReferenceLaw] [CoreLaw] [CoreLocality]
  [ExteriorPotential.Join] [ElasticDrive.Base] [GratingSpectrum]
    [Ride.Solver] [Wake.Factory] [FullOp] [CastOpLaw]

private theorem stay (hx : x ∈ V) {t} (ht : momentLine x t ∈ nearbyRows) :
    let d := (stateLine x w t).drive i
    d.OK w.width i ∧ d - origin.drive i ∈ driveWake w.width := by
  have r v : (momentLine x t v).Match front (seedRows v) :=
    ((Rows.Match.refl _ _).add ((hx v trivial).2.smul_zero t)).trans (.of_eq (add_zero _))
  have hm := match_origin ht r w
  have h := CastOpLaw.drive_ok nearby_seed_input ht w i
  have hs := CastOpLaw.drive_ok nearby_seed_input nearby_seed_rows w i
  have v := (FormLaw.bounds nearby_seed_input ht).valid w
  have vs := (FormLaw.bounds nearby_seed_input nearby_seed_rows).valid w
  rw [form_seed] at hs vs
  exact ⟨h, sub_self _, waking_of_agree h.dY hs.dY (hm.dY i),
    waking_of_agree h.p hs.p (hm.p stable_front v vs i)⟩

variable [Admission] [CastLaw] [WakeOpLaw] [ExteriorPotential.API]

/-- Tangent of the whole step as output of a bundle path. -/
theorem path_step (hx : x ∈ V) (w : World) (i : Bank) :
    ∃ D y, Path i w D (route x w i) y ∧ Extension.L x w i = y.output := by
  obtain ⟨y, h⟩ := path (w := w) (drive_var (w := w) (i := i) hx)
    (mem_of_superset (near hx) fun _ ht => stay hx (momentLine_maps x ht))
  exact ⟨_, y, h, (((step_var hx).apply w).apply i).eq h.bundle.snd.snd.fst
    (.of_forall fun _ => CastOpLaw.step ..)⟩

end

/-!
## Converting bundle physics to Jacobi notation
-/

namespace Jac

section

variable [Scale] [ElasticDrive.Base]

def base (i : Bank) (d : Drive) (x : Bundle) : Base where
  l := x.motion
  Y := d.Y i
  Z := d.Z
  pz := d.pz
  pa := d.pa
  h := Ring.inverse (2 * pull (d.Y i)) * x.motion.D (pull d.Z)
  r := x.rr

/-- A bundle over the reference solution. -/
def reference [Vacuum] [Reference] [GratingSpectrum] [Ride.Solver] [Wake.Factory] (i : Bank) : Base :=
  base i (origin.drive i) (bundle i (origin.drive i))

namespace Base
omit [ElasticDrive.Base]
variable (b : Base)
open Motion TrigonometricField

omit [Scale] in
private theorem move {R} [AddCommGroup R] {x y z : R} (h : x = -y - z) :
    x + y + z = 0 := by rw [h]; abel

omit [Scale] in
private theorem move' {R} [AddCommGroup R] {x y z w : R} (h : x = w - y - z) :
    x + y + z = w := by rw [h]; abel

theorem eqns
    (hp : Bundle.Physics b.l b.r (pull b.Y) b.z (pull b.pz) (pull b.pa))
    (hc : ‖b.C - 1‖ < 1)
    (hh : b.h = Ring.inverse b.C * b.l.D b.z) :
    b.Eqns where
  radial := by
    rw [hh, ← mul_assoc, Ring.mul_inverse_cancel _ (near_unit hc), one_mul]
  curvature := by
    have hr : b.r + b.h ^ 2 + b.l.v ^ 2 = Ring.inverse b.C * b.l.D (b.l.D b.z) := by
      rw [hh]
      exact move' hp.rr_eq
    rw [hr, ← mul_assoc, Ring.mul_inverse_cancel _ (near_unit hc), one_mul]
  axial := move hp.z
  angular := move hp.a

end Base

variable [Vacuum] [Reference] {w : Width} {i : Bank} {d : Drive} {x : Bundle}

theorem base_eqns (hx : Bundle.Good w i d x) (hc : ‖(base i d x).C - 1‖ < 1) :
    (base i d x).Eqns :=
  Base.eqns _ hx.physics hc rfl

theorem base_ok (hx : Bundle.Good w i d x) (hc : ‖(base i d x).C - 1‖ < 1)
    (hs : ‖TrigonometricField.dz (base i d x).z‖ < 1)
    (hb : ∀ p ∈ physY.dom, x.motion.m (p, qBand.lo) = 0 ∧ x.motion.m (p, qBand.hi) = 0) :
    (base i d x).OK :=
  { base_eqns hx hc with
    C_small := hc
    slope := hs
    boundary := hb }

end

/-!
## Linearizing the physical identities along a curve

Differentiation is in field space, so commutes with all partial derivatives
and integration over speed. We work on the whole strip; we make no changes
of speed coordinate depending on the variation.
-/

open TrigonometricField Motion

variable [Scale]

def delta (d : Drive) (y : Bundle) (h : PhysQ) : Change where
  l := y.motion
  Y := d.Z
  pz := d.pz
  pa := d.pa
  h := h
  r := y.rr

/-- A continuity equation and its linearization. -/
structure Continuity (l k : Motion) : Prop where
  cont : dt l.m + dz l.j + da (l.m * l.v) + Motion.dq (l.m * l.w) = 0
  lin :
    dt k.m +
      dz (k.m * l.u + l.m * k.u) +
      da (k.m * l.v + l.m * k.v) +
      Motion.dq (k.m * l.w + l.m * k.w) = 0

/-- Moment identities on a variation. -/
structure Reports (b : Base) (c : Change) (y : Bundle) : Prop where
  n : Packet.playY y.output.n = c.n
  j : Packet.playY y.output.j = c.j b
  raw : Packet.playY y.raw = -(c.bend b)
  g : y.output.g = Packet.red y.raw

/-! ### Differentiating the equations in Jacobi notation -/

omit [Scale] in
private lemma shuffle {R} [AddCommGroup R] (a b c d e f g : R) :
    a + (b + c) + (d + e) + (f + g) = b + d + f + (a + c + e + g) := by abel

private theorem var_D {L : 𝓡 → Motion} {l k : Motion} (hl : Var L l k)
    {P : 𝓡 → PhysQ} {x dx : PhysQ} (hx : Var P x dx) :
    Var (fun t => (L t).D (P t)) (l.D x) (along k.vel x + l.D dx) := by
  have ht := hx.cmap dt
  have hz := hl.fst.fst.mul (hx.cmap dz)
  have ha := hl.fst.snd.mul (hx.cmap da)
  have hq := hl.snd.fst.mul (hx.cmap Motion.dq)
  refine (((ht.add hz).add ha).add hq).cong ?_
  exact shuffle ..

private theorem linear_eqns {P : 𝓡 → Base} {b : Base} {c : Change}
    (hl : Var (fun t => (P t).l) b.l c.l)
    (hh : Var (fun t => (P t).h) b.h c.h)
    (hr : Var (fun t => (P t).r) b.r c.r)
    (hC : Var (fun t => (P t).C) b.C (2 * c.area))
    (hz : Var (fun t => (P t).z) b.z c.area)
    (hpz : Var (fun t => (P t).pz) b.pz c.pz)
    (hpa : Var (fun t => (P t).pa) b.pa c.pa)
    (hy : Quiet c.Y) (hz₀ : Quiet c.pz) (ha₀ : Quiet c.pa)
    (he : ∀ᶠ t in 𝓝 0, (P t).Eqns) :
    c.OK b where
  radial := (hC.mul hh).eq (var_D hl hz) (he.mono fun _ h => h.radial)
  curvature :=
    (hC.mul ((hr.add hh.sq).add hl.fst.snd.sq)).eq (var_D hl (var_D hl hz))
      (he.mono fun _ h => h.curvature)
  axial :=
    (((var_D hl hl.fst.fst).add (hpz.cmap pull)).add (hr.mul (hz.cmap dz))).vanishes
      (he.mono fun _ h => h.axial)
  angular :=
    (((var_D hl (hC.mul hl.fst.snd)).add (hpa.cmap pull)).add (hr.mul (hz.cmap da))).vanishes
      (he.mono fun _ h => h.angular)
  quietY := hy
  quietZ := hz₀
  quietA := ha₀

/-! ### Linearization along a bundle family -/

variable [ElasticDrive.Base] [Vacuum] [Reference]
variable {D : 𝓡 → Drive} {X : 𝓡 → Bundle}
  {d e : Drive} {x y : Bundle}
  {w : Width} {i : Bank}

theorem linear_ok (hd : Var D d e) (hx : Var X x y)
    (hc : ‖(base i d x).C - 1‖ < 1)
    (hy : Quiet e.Z) (hz₀ : Quiet e.pz) (ha₀ : Quiet e.pa)
    (he : ∀ᶠ t in 𝓝 0, Bundle.Good w i (D t) (X t)) :
    ∃ h : PhysQ, (delta e y h).OK (base i d x) := by
  let P (t) := base i (D t) (X t)
  let b := base i d x
  have hC : Var (fun t => (P t).C) b.C (2 * pull e.Z) :=
    (((hd.snd.fst.const_add (Base.Yref i)).cmap Packet.playY).cmap pull).const_mul 2
  have hz := (hd.snd.fst.cmap Packet.playY).cmap pull
  have hh := (hC.inv (near_unit hc)).mul (var_D hx.fst hz)
  refine ⟨_, linear_eqns (P := P) hx.fst hh hx.snd.fst hC hz
    ((hd.snd.snd.cmap Packet.gz).cmap Packet.playY)
    ((hd.snd.snd.cmap Packet.da).cmap Packet.playY) hy hz₀ ha₀ ?_⟩
  have ht := (hC.deriv.continuousAt.sub_const 1).norm.eventually
    (gt_mem_nhds (show ‖(P 0).C - 1‖ < 1 by rw [hC.zero]; exact hc))
  filter_upwards [he, ht] with t he ht
  exact base_eqns he ht

theorem linear_continuity (hx : Var X x y)
    (he : ∀ᶠ t in 𝓝 0, Bundle.Good w i (D t) (X t)) :
    Continuity x.motion y.motion where
  cont := by
    have h := he.self_of_nhds
    rw [hx.zero] at h
    exact h.physics.cont
  lin := by
    have hl := hx.fst
    have hm := hl.snd.snd
    have ht := hm.cmap dt
    have hz := (hm.mul hl.fst.fst).cmap dz
    have ha := (hm.mul hl.fst.snd).cmap da
    have hq := (hm.mul hl.snd.fst).cmap Motion.dq
    exact (((ht.add hz).add ha).add hq).vanishes (he.mono fun _ h => h.physics.cont)

open Packet (playY playQ red)

theorem linear_reports (hx : Var X x y)
    (he : ∀ᶠ t in 𝓝 0, Bundle.Good w i (D t) (X t)) {h} :
    Reports (base i d x) (delta e y h) y := by
  have hm := hx.fst.snd.snd
  have ho := hx.snd.snd.fst
  have hr := hx.snd.snd.snd
  refine { n := ?_, j := ?_, raw := ?_, g := ?_ }
  · exact (ho.fst.cmap playY).eq ((hm.sub_const (playQ (Base.m i))).cmap sumQ)
      (he.mono fun _ hx => hx.n)
  · have hv := (hm.mul hx.fst.fst.fst).sub_const (playQ (Base.m i * Compact.speed))
    exact (ho.snd.fst.cmap playY).eq (hv.cmap sumQ) (he.mono fun _ hx => hx.j)
  · exact (hr.cmap playY).eq (((hm.mul hx.snd.fst).cmap sumQ).neg)
      (he.mono fun _ hx => hx.raw_eq)
  · exact ho.snd.snd.eq (hr.cmap red) (he.mono fun _ hx => hx.g)

end Jac

/-- Reference Engine as input for Jacobi estimates. -/
class Baseline [Scale] [ElasticDrive.Base] [Vacuum] [Reference]
    [GratingSpectrum] [Ride.Solver] [Wake.Factory] : Prop where
  ok (i : Bank) : (Jac.reference i).OK
  slow (i : Bank) : (Jac.reference i).Slow
  chart (i : Bank) : ∃ k, Jac.ChartOK i (Jac.reference i).l k

/-! ## Applying the linearization along a waking path

In particular, the varied motion vanishes both early and on the front.
-/

variable [Scale]

theorem play_quiet {w f} (h : f ∈ waking w) : Jac.Quiet (Packet.playY f) := by
  intro x hx hor
  apply deckY.play_apply_eq_zero hx
  intro l
  rcases hor with ht | hz
  · exact h.1.silent _ _ (deckY.dom hx) ht
  · exact h.2 _ _ (deckY.dom hx) hz

theorem wake_gz {w f} (h : f ∈ waking w) : Packet.gz f ∈ waking w :=
  ⟨h.1.gz, (h.2.gz stable_front.column).trans (.of_eq (map_zero _))⟩

theorem wake_da {w f} (h : f ∈ waking w) : Packet.da f ∈ waking w :=
  ⟨h.1.da, h.2.da.trans (.of_eq (map_zero _))⟩

private theorem of_agree_sub_zero {f g : Ypk}
    (h : Packet.Agree (Column front) (f - g) 0) : Packet.Agree (Column front) f g := by
  simpa using h.add (.refl _ g)

/-! ### Quiet velocity, quiet mass -/

def Still (w : Width) (f : PhysQ) := f ∈ Wake.Quiet w ∧ Wake.Agrees f 0

structure Initial (w : Width) (k : Motion) : Prop where
  u : Still w k.u
  v : Still w k.v
  drift : Still w k.w
  m : Still w k.m

private theorem var_still {P : 𝓡 → PhysQ} {x v} (h : Var P x v)
    {w} (ht : ∀ᶠ t in 𝓝 0, Train w (P t))
    {s : _ → 𝓒} (hs : ∀ᶠ t in 𝓝 0, ∀ p ∈ physQ.dom, Early (Frame.t p) → P t p = s p)
    (hf : ∀ᶠ t in 𝓝 0, Wake.Agrees (P t) x) : Still w v := by
  have tv : Train w v :=
    Asymptotic.tangent_mem (Train.closed _) (fun y hy c => by
      simpa using Train.smul (show Train w y from hy) (algebraMap 𝓡 𝓒 c))
      h.deriv (ht.mono fun _ g => g.sub ht.self_of_nhds)
  exact ⟨⟨tv, fun p hp e =>
    (h.cmap (TrigonometricField.evL p)).eq (Var.const (s p)) (hs.mono fun _ g => g p hp e)⟩,
    fun {p} hp =>
    (h.cmap (TrigonometricField.evL p)).eq (Var.const (x p)) (hf.mono fun _ g => g hp)⟩

/-! ### Consequences for the Jacobi calculation -/

private theorem var_wake {P : 𝓡 → Ypk} {x v} (h : Var P x v)
    {w} (hg : ∀ᶠ t in 𝓝 0, Packet.Good w (P t))
    (ha : ∀ᶠ t in 𝓝 0, Packet.Agree (Column front) (P t) x) : v ∈ waking w :=
  Asymptotic.tangent_mem (waking_closed _) (fun _ k _ => Submodule.smul_mem _ _ k)
    h.deriv ((hg.and ha).mono fun _ ⟨k, a⟩ =>
      waking_of_agree k hg.self_of_nhds (by rw [h.zero]; exact a))

variable [Challenge] [ElasticDrive.Base] [GratingSpectrum]
  [Vacuum] [Reference] [Wake.Factory] [Ride.Solver] [CastLaw]
  {i : Bank} {w : World} {D : 𝓡 → Drive} {e : Drive} {y : Bundle}
  (h : Path i w D e y)

include h

private theorem good :
    ∀ᶠ t in 𝓝 0, Bundle.Good w.width i (D t) (bundle i (D t)) :=
  h.valid.mono fun _ g => CastLaw.good w g

omit [CastLaw] in
private theorem gr :
    ∀ᶠ t in 𝓝 0, (D t).gr = (origin.drive i).gr :=
  h.stay.mono fun _ g => sub_eq_zero.mp g.1

section
variable [Admission]

private theorem aligned :
    ∀ᶠ t in 𝓝 0, Bundle.Match (bundle i (D t)) (origin.active i) := by
  filter_upwards [h.valid, h.stay, gr h] with t valid stay hg
  exact CastLaw.front w valid (Admission.ok w.width i) hg
    (of_agree_sub_zero stay.2.1.2) (of_agree_sub_zero stay.2.2.2)

theorem Path.out_wake :
    y.output.n ∈ waking w.width ∧ y.output.j ∈ waking w.width ∧ y.raw ∈ waking w.width := by
  have n := h.bundle.snd.snd
  exact ⟨var_wake n.fst.fst ((good h).mono fun _ g => g.output.n)
      ((aligned h).mono fun _ g => g.output.n),
    var_wake n.fst.snd.fst ((good h).mono fun _ g => g.output.j)
      ((aligned h).mono fun _ g => g.output.j),
    var_wake n.snd ((good h).mono fun _ g => g.raw) ((aligned h).mono fun _ g => g.raw)⟩

theorem Path.initial : Initial w.width y.motion := by
  have m := h.bundle.fst
  have ht := (good h).mono (fun _ g => g.trains)
  have hg := good h
  have ha := aligned h
  constructor
  · exact var_still m.fst.fst (ht.mono fun _ g => g.u.train)
      (s := Packet.playQ Compact.speed) (hg.mono fun _ g => g.early_u)
      (ha.mono fun _ g => g.u)
  · exact var_still m.fst.snd (ht.mono fun _ g => g.v.train)
      (s := 0) (hg.mono fun _ g => g.early_v) (ha.mono fun _ g => g.v)
  · exact var_still m.snd.fst (ht.mono fun _ g => g.w_drift.train)
      (s := 0) (hg.mono fun _ g => g.early_w) (ha.mono fun _ g => g.w)
  · refine var_still m.snd.snd (ht.mono fun _ g => g.m.train)
      (s := Packet.playQ (Base.m i + (origin.drive i).injection i)) ?_
      (ha.mono fun _ g => g.m)
    filter_upwards [h.valid, gr h] with t valid hg
    have hi : (D t).injection i = (origin.drive i).injection i := by
      rw [Drive.injection, Drive.injection, hg]
    rw [← hi]
    exact CastLaw.early_m w valid

end

theorem Path.continuity :
    Jac.Continuity (origin.active i).motion y.motion :=
  Jac.linear_continuity h.bundle (good h)

theorem Path.solution [Baseline] : ∃ k,
    (Jac.delta e y k).OK (Jac.reference i) ∧
    Jac.Reports (Jac.reference i) (Jac.delta e y k) y := by
  obtain ⟨k, ok⟩ := Jac.linear_ok h.drive h.bundle (Baseline.ok i).C_small
    (play_quiet h.wake.2.1) (play_quiet (wake_gz h.wake.2.2)) (play_quiet (wake_da h.wake.2.2))
    (good h)
  exact ⟨k, ok, Jac.linear_reports h.bundle (good h)⟩

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
