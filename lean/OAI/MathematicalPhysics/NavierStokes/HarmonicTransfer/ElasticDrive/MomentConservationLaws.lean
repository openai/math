module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpoolMomentGuarantees
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Drive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RideSolver


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet Ride Compact
open scoped FastPack

variable [Scale]

namespace ElasticDrive.Tick

variable [Base] [GratingSpectrum]
variable (s : Tick)

def drift := s.kit.w s.run

/-- Material derivative in the updated particle flow. -/
def mater (f) := s.kit.D s.run f

lemma u_eq : s.u = speed + s.run.du := (s.drive.free s.b).u_eq _
lemma v_eq : s.v = s.run.dv := (s.drive.free s.b).v_eq _
lemma m₀_eq : s.kit.m₀ = Base.m s.b + s.inj := rfl
lemma m_eq : s.m = s.kit.m₀ + s.run.dm := rfl
lemma drift_eq : s.drift = damp * (s.run.du + speed * pitch * s.run.dv) := rfl

lemma drift_zero :
    Agree (Column (Set.Iio Bw)) (dq (s.m * s.drift)) 0 := by
  rw [s.drift_eq, mul_left_comm]
  exact no_flux_left _

lemma mater_eq (p) :
    s.mater p = dt p + s.u * dz p + s.v * da p + s.drift * dq p := rfl
lemma cont_eq :
    s.kit.cont s.run = dt s.m + dz (s.m * s.u) + da (s.m * s.v) + dq (s.m * s.drift) :=
  rfl

lemma mater_one : s.mater 1 = 0 := Leibniz.one (s.kit.D_mul _)

omit [Scale] [Base] [GratingSpectrum] in
private lemma balance {R : Type} [CommRing R] (dt dz da dq : R → R)
    (ht : Leibniz dt) (hz : Leibniz dz) (ha : Leibniz da) (hq : Leibniz dq)
    (m u v w p : R) :
    dt (m * p) + dz (m * (u * p)) + da (m * (v * p)) + dq (m * (w * p)) =
      (dt m + dz (m * u) + da (m * v) + dq (m * w)) * p +
      m * (dt p + u * dz p + v * da p + w * dq p) := by
  rw [← mul_assoc m u, ← mul_assoc m v, ← mul_assoc m w, ht, hz, ha, hq]
  ring

omit [Base] [GratingSpectrum] in
private lemma drift_edge (f : Qpkt) :
    intQ (dq (damp * f)) = 0 := by
  have van (q) (hq : q ∈ qBand.dom) (he : q ∉ Set.Icc (3 / 4) (5 / 2)) :
      dipQ q (damp * f) = 0 := by
    refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
    have h0 : dampFld (x, q) = 0 := by
      by_contra h
      exact he (damp_support (x := (x, q)) ⟨hx, hq⟩ h).2.2
    rw [dipQ_apply _ _ hx hq, damp, Pack.single_mul_apply,
      TrigonometricField.mul_apply, h0, zero_mul]
    rfl
  rw [intQ_dq, van _ qBand.hi_mem _, van _ qBand.lo_mem _, sub_self]
  all_goals norm_num [qBand, qBandMk]

omit [Base] [GratingSpectrum] in
private lemma travel_flux (f : Qpkt) :
    dt f + dz (f * speed) = travel f := by
  rw [travel_apply, pd_mul, dz_speed, mul_zero, add_zero, mul_comm _ speed]

section conservation
variable [GrateGood]

lemma kit_cont (d : Drive) (b : Bank) (h : travel (Base.m b) = 0) :
    (d.kit b).cont₀ = 0 := by
  have hg : travel (d.injection b) = 0 := by
    unfold Drive.injection
    split
    · refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
      rw [travel_at _ _ hx, GrateGood.feed_free _ _ _ hx]
      rfl
    · exact map_zero _
  replace h : travel ((d.kit b).m₀) = 0 :=
    (map_add travel _ _).trans (by rw [h, hg, add_zero])
  change dt _ + dz (_ * (speed + 0)) + da (_ * 0) = _
  rw [add_zero, mul_zero, map_zero, add_zero, travel_flux]
  exact h

namespace OK
variable {s : Tick} (hs : s.OK)
include hs

private lemma initial : s.kit.cont₀ = 0 := kit_cont _ _ hs.free

lemma equation : ZeroOnZ (active s.μ) (s.kit.cont s.run) := by
  have h := hs.good.equation.dm
  change ZeroOnZ _ (s.kit.cont s.run - s.kit.cont₀ - 0) at h
  rwa [hs.initial, sub_zero, sub_zero] at h

private lemma pair (p) :
    Agree (Column (active s.μ))
      (dt (s.m * p) + dz (s.m * (s.u * p)) + da (s.m * (s.v * p)) +
        dq (s.m * (s.drift * p)))
      (s.m * s.mater p) := by
  rw [s.mater_eq, balance dt dz da dq (pd_mul _) (pd_mul _) da_mul dq_mul, ← s.cont_eq]
  exact ((hs.equation.mul_right p).add (.refl _ _)).trans
    (Agree.of_eq (by rw [zero_mul, zero_add]))

end OK

end conservation

/-- Absolute moment against a test. -/
def meas (p) := intQ (s.m * p)

/-- Difference moment; subtract free mass (excluding grating)
tested against a comparison function. -/
def diff (p p₀) := s.meas p - intQ (Base.m s.b * p₀)

private lemma diff_same (p) : s.diff p p = intQ ((s.m - Base.m s.b) * p) := by
  rw [diff, meas, sub_mul, map_sub]

lemma diff_split (p p₀) : s.diff p p₀ = s.diff p₀ p₀ + s.meas (p - p₀) := by
  simp only [diff, meas, mul_sub, map_sub]
  abel

private lemma diff_zero (p) : s.diff p 0 = s.meas p := by
  simp only [diff, mul_zero, map_zero, sub_zero]

lemma diff_one : s.diff 1 1 = s.out.n := by rw [diff_same, mul_one]; rfl

lemma diff_u : s.diff s.u speed = s.out.j := by rw [diff, meas, ← map_sub]; rfl

lemma out_j : s.out.j = s.diff speed speed + s.meas s.run.du := by
  rw [← diff_u, diff_split, s.u_eq, add_sub_cancel_left]

lemma out_g : s.out.g = red s.raw := by rw [raw, map_neg]; rfl

namespace OK
variable [GrateGood]
variable {s : Tick} (hs : s.OK)
include hs

/-- Moment flux equation in the active region. -/
lemma conserved (p) :
    Agree (Column (active s.μ))
      (dt (s.meas p) + dz (s.meas (s.u * p)) + da (s.meas (s.v * p)))
      (s.meas (s.mater p)) := by
  have h := Agree.intQ (hs.pair p)
  rw [map_add, map_add, map_add, vert_intQ.dt, vert_intQ.dz, vert_intQ.da,
    s.drift_eq, mul_assoc damp, mul_left_comm s.m damp, drift_edge, add_zero] at h
  exact h

/-- Evolution equation in difference form also works for free
comparison profiles transported at the free speed. -/
lemma evolved (p) {p₀} (hfree : travel p₀ = 0) :
    Agree (Column (active s.μ)) (dt (s.diff p p₀))
      (s.meas (s.mater p) - dz (s.diff (s.u * p) (speed * p₀)) -
        da (s.meas (s.v * p))) := by
  have h := hs.conserved p
  have h0 :
      dt (intQ (Base.m s.b * p₀)) =
        -dz (intQ (Base.m s.b * (speed * p₀))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← vert_intQ.dt, ← vert_intQ.dz, ← map_add,
      mul_comm speed, ← mul_assoc, travel_flux, travel_mul,
      hs.free, hfree, zero_mul, mul_zero, add_zero, map_zero]
  rw [diff, map_sub, h0, diff, map_sub]
  symm
  exact ((h.symm.sub (.refl _ _)).sub (.refl _ _)).trans (Agree.of_eq (by abel))

lemma dt_n :
    Agree (Column (active s.μ)) (dt s.out.n)
      (-dz s.out.j - da (s.meas s.v)) := by
  have h := hs.evolved 1 (p₀ := 1)
    (by rw [travel_apply, pd_one, pd_one, mul_zero, add_zero])
  have : s.meas 0 = 0 := by rw [meas, mul_zero, map_zero]
  rwa [diff_one, mul_one, mul_one, mul_one, diff_u, mater_one, this, zero_sub] at h

lemma dt_j :
    Agree (Column (active s.μ)) (dt s.out.j)
      (s.meas (s.mater s.u) - dz (s.diff (s.u * s.u) (speed * speed)) -
        da (s.meas (s.v * s.u))) := by
  rw [← diff_u]
  exact hs.evolved s.u (by rw [travel_apply, dt_speed, dz_speed, mul_zero, add_zero])

lemma dt_k :
    Agree (Column (active s.μ)) (dt (s.meas s.v))
      (s.meas (s.mater s.v) - dz (s.meas (s.v * s.u)) -
        da (s.meas (s.v * s.v))) := by
  have h := hs.evolved s.v (map_zero travel)
  rwa [diff_zero, mul_zero, diff_zero, mul_comm s.u s.v] at h

lemma cont :
    Agree (Column (active s.μ)) (mean (dt s.out.n + dz s.out.j)) 0 :=
  (hs.dt_n.add (.refl _ _)).mean.trans (Agree.of_eq (by
    rw [map_add, map_sub, map_neg, mean_da, sub_zero, neg_add_cancel]))

end OK

/-! ### Qualitative properties of the solution -/

lemma rr_eq :
    s.rr =
      Ring.inverse (2 * s.kit.Y) * s.mater (s.kit.H s.run) -
        (Ring.inverse (2 * s.kit.Y) * s.kit.H s.run) ^ 2 - s.v ^ 2 := rfl

namespace OK
variable {s : Tick} (hs : s.OK)
include hs

lemma silent_v : Silent s.v := by rw [s.v_eq]; exact hs.good.silent.dv

private lemma real_m : star s.m = s.m := by rw [s.m_eq, star_add, hs.kit_real.m₀, hs.real.dm]

lemma compact_m : CompactSym s.w s.m := hs.good.compact_m

lemma compact_v : CompactSym s.w s.v := hs.good.compact_v

lemma macro_meas {p} (hp : CompactSym s.w p) : Macro s.w (s.meas p) :=
  (hs.compact_m.mul hp).intQ

private lemma good_meas {p} (hp : CompactSym s.w p) (hq : Silent p) (hr : star p = p) :
    Packet.Good s.w (s.meas p) := by
  refine ⟨hs.macro_meas hp, vert_intQ.silent (hq.mul_left _), ?_⟩
  rw [meas, ← vert_intQ.star, star_mul', hs.real_m, hr]

lemma compact_u : CompactSym s.w s.u := hs.good.compact_u

lemma compact_mater {p} (hp : CompactSym s.w p) : CompactSym s.w (s.mater p) :=
  hs.good.ready.old.compact_D hs.good.sym hp

lemma good_raw : Packet.Good s.w s.raw :=
  (hs.good_meas hs.good.rr_sym
    (hs.good.ready.rr_silent hs.good.silent)
    (hs.good.ready.rr_real hs.kit_real hs.real)).neg

end OK

/-! ### Injection

Although it is present at the earliest times, its complete moments
are then zero, like the fields that build up from silence.
-/

def prog := if s.b = .core then s.drive.gr else 0

omit [Base] in
private lemma inj_prog : s.inj = GratingSpectrum.feed s.prog := by
  unfold inj Drive.injection prog
  split
  · rfl
  · exact (map_zero _).symm

namespace OK
variable {s : Tick} (hs : s.OK)
include hs

lemma program : Grating s.w s.prog := by
  unfold prog
  split
  · exact hs.gr
  · exact Grating.zero

variable [GrateGood]

lemma inject : GrateInjection s.w s.prog s.inj := by
  rw [s.inj_prog]
  exact (GrateGood.compile hs.program.toGrateShape).inject

lemma inj_label {i} (h : s.inj i ≠ 0) : i.isK ∨ i.isD :=
  hs.inject.k_or_d hs.program.toGrateShape h

end OK

/-- Speed-monomial tests, only using algebraic properties. Here we
don't even require the test packet to be independent of time. -/
structure Probe (w : Width) (p : Qpkt) : Prop where
  sym : CompactSym w p
  sole : Sole p
  small : ‖p‖ ≤ 1
  axial : dz p = 0
  real : star p = p

namespace Probe
omit [Base] [GratingSpectrum]
variable {w : Width}

lemma coef {p} (hp : Probe w p) (x i g) :
    ‖(g * p) i x‖ ≤ ‖g i x‖ := by
  rw [mul_comm, hp.sole.mul_apply, TrigonometricField.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Packet.norm_at_le ..).trans hp.small)

lemma over {p} (hp : Probe w p) {g u R c} (h : WOver g u R c) :
    WOver (g * p) u R c :=
  fun x hx hr i => (hp.coef ..).trans (h x hx hr i)

lemma speed : Probe w speed :=
  ⟨compact_speed, Sole.single_zero _, norm_speed.le, dz_speed, star_speed⟩

lemma one : Probe w 1 := ⟨.one, .one, norm_one.le, pd_one _, star_one _⟩

lemma mul {p q} (hp : Probe w p) (hq : Probe w q) : Probe w (p * q) :=
  ⟨hp.sym.mul hq.sym, hp.sole.mul hq.sole, (norm_mul_le ..).trans
    (ProductBound.le_one hp.small (norm_nonneg _) hq.small),
    by rw [pd_mul, hp.axial, hq.axial, mul_zero, zero_mul, add_zero],
    by rw [star_mul', hp.real, hq.real]⟩

end Probe

omit [Base] in
/-- Pure grating part. -/
def signal (p) := intQ (s.inj * p)

lemma diff_signal (p) :
    s.diff p p = s.signal p + intQ (s.run.dm * p) := by
  rw [diff_same, s.m_eq, s.m₀_eq, add_assoc, add_sub_cancel_left,
    add_mul, map_add]
  rfl

namespace OK
variable [GrateGood]
variable {s : Tick} (hs : s.OK)
include hs

lemma macro_signal {p} (hp : Probe s.w p) : Macro s.w (s.signal p) :=
  (hs.inject.compact.mul hp.sym).intQ

lemma signal_far {p} (hp : Probe s.w p) {x} (hx : x ∈ ySlab.dom)
    (hz : ‖B‖ < ‖Frame.z x‖) (i) :
    s.signal p i x = 0 := by
  by_contra hn
  have lo := (hs.macro_signal hp).core.low_far hx hz hn
  have : s.inj i = 0 := by
    by_contra h
    exact (hs.inj_label h).elim lo.not_isK lo.not_isD
  apply hn
  rw [signal, intQ_coeff, mul_comm, hp.sole.mul_apply, this,
    mul_zero, map_zero]
  rfl

private lemma silent_signal {p} (hp : Probe s.w p) : Silent (s.signal p) :=
  (vert_intQ.stray ((hs.inject.stray hs.program).mul_sole hp.sole)).silent (hs.macro_signal hp).core

private lemma good_probe {p} (hp : Probe s.w p) :
    Packet.Good s.w (s.diff p p) := by
  rw [diff_signal]
  refine Good.add ⟨hs.macro_signal hp, hs.silent_signal hp, ?_⟩
    ⟨(hs.good.sym.dm.mul hp.sym).intQ,
      vert_intQ.silent (hs.good.silent.dm.mul_right _), ?_⟩
  · rw [signal, ← vert_intQ.star, star_mul', hs.real_inj, hp.real]
  · rw [← vert_intQ.star, star_mul', hs.real.dm, hp.real]

lemma out_good : s.out.Good s.w := by
  constructor
  · rw [← diff_one]; exact hs.good_probe .one
  · rw [out_j]
    exact (hs.good_probe .speed).add
      (hs.good_meas hs.good.sym.du hs.good.silent.du hs.real.du)
  · rw [out_g]
    exact hs.good_raw.red

end HarmonicTransfer.ElasticDrive.Tick.OK

end

end OAI.MathematicalPhysics.NavierStokes
