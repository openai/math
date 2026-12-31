module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Thrust
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch.Rider
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch.Lighter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.HopGait
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# From nozzle to powered motion

Preparing the same contact both for sweep propagation
(via a joint probe) and for reseeding.
Even at the very last step we'll want sweep propagation
estimates, this time simultaneously with the
two-cell cut-test estimates.

Here: the normalization and coupling procedure.

* Using a filled spiral request, take the nozzle operations
  S and T on venues; thus also the cable.
* They carry periods up to conjugacy,
  so we can lift operations to active (controlled objects).
* By composing with ribbons, match sweep units,
  preserving discrepancy estimates and path visibility.
* Get guarantees for the same cable.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
open LatticeModifications Emission Reservoir _root_.CategoryTheory
open Sweep Cache Mountain Supply PIT DG
open scoped Water CloudYears
open UpperHalfPlane (I)

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}
variable [MintLaw] [RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M} {a : b.Spiral} {p : b.Socket}

namespace Bronze.Spiral.Nozzle

/-! ## The given nozzle picks both Nick operations and the cable -/
section

variable (n : a.Nozzle p)

structure Armed : Prop extends n.Full where
  voucher : b.o.Showing (b.h a.w) (a.grant a.w) a.τ
  small : a.Small
  fine : b.r.meter.Small I a.τ.a ((a.y : ℝ) - a.t) (1/256)

abbrev rig := a.kite a.w n.moon
abbrev rod := n.DX.rods a.w
abbrev pulse := n.DY.wave a.w a.y

abbrev swing := n.rig.rack.T n.pulse

abbrev cable : Cable b.o.d (b.X.dial a.w) (b.Y.dial a.w) :=
  n.rig.cable n.rod n.pulse a.τ.mask a.t a.y a.τ.a (a.grant a.w).rate

lemma rate : 0 < n.cable.r :=
  ((a.offers p).permit a.w).rate

lemma tuned : n.rig.y.Tuned n.pulse a.y :=
  n.rig.y.tuned (n.DY.rods a.w) a.y

abbrev trolley := b.o.trolley (b.h a.w) (a.grant a.w) a.τ n.moon

namespace Armed
variable {n} (z : n.Armed)
include z

lemma hot : n.trolley.HotY n.pulse :=
  (a.ready p).hot (a.aperture p) z.satellite a.gas.high n.tuned

lemma leg_mem : n.leg ∈ (b.parcel a.w a.τ).S a.t :=
  Thermo.mem_S z.satellite (n.rig.x.tuned n.rod a.t)

lemma swing_mem : n.swing ∈ (b.parcel a.w a.τ).T a.y :=
  Thermo.mem_T a.gas.high z.satellite n.tuned

lemma leg_drift (v) :
    Drift (b.priceX a.w) ((b.Y.dial a.w).price I)
      n.cable.r (1/256) v (n.lift.S.obj v) :=
  ((a.offers p).released a.w).motion z.leg_mem I (1/256) (by
    rw [show a.t = a.τ.label from rfl, sub_self]
    exact z.small.zero) v

variable [DayLaw] [Forge.DialLaw] [KiteAPI]

lemma taut :
    ∃ s, ((a.yD p).inn n.lift.readY).Reporting s ∧
      n.cable.Taut s b.r (a.xD p).home a.ξ :=
  let offer := a.offers p
  n.DY.taut a.w n.cable
    (z.voucher.taut (offer.permit a.w) (offer.released a.w)
      z.satellite a.gas.high a.gas.door n.tuned n.rod (n.DY.rods a.w))

lemma clutch : b.r.meter.Clutches (b.X.dial a.w) (b.X.dial a.w)
    n.cable.U.obj n.cable.a n.cable.offset n.cable.r :=
  let offer := a.offers p
  z.voucher.steady (offer.permit a.w) (offer.released a.w) z.swing_mem

end Armed
end

/-! ## Carry periods, to lift the three functors -/
section

open River Fanfare

-- One conjugacy per period and object suffices for the echoes condition.
abbrev Escorts {C D : DGCat.{0}} [Stable C] [Stable D]
    {R : River ι} (s : Performance C (R.thread U)) (t : Performance D (R.thread U))
    (F : Enh C D) : Prop :=
  ∀ d : Width, Conveys s t (R.bell U d).g F

section
omit [MintLaw] [RoofLaw] [Probe.PricingAPI] [U.CI]

omit [WaterLaw] in
lemma echoes {C D : DGCat.{0}} [Stable C] [Stable D]
    {R : River ι} {s : Performance C (R.thread U)} {t : Performance D (R.thread U)}
    {F : Enh C D} (h : Escorts s t F) (Q) : Rings s t Q F.h :=
  River.Sync.rings (fun d X => Turn.symm (h d X)) Q

lemma stride {x y : Auric K S A U} (X : x.Inertial) (Y : y.Inertial) {w : Width}
    {F : Enh (x.dial w).C (y.dial w).C}
    (h : Escorts (X.ship.actor w) (Y.ship.actor w) F)
    {r : ℝ} (hr : 0 < r)
    (t : ∀ v, Drift ((x.dial w).price I) ((y.dial w).price I) r (1/256) v (F.h.obj v)) :
    Gait (X.davit w) (Y.davit w) F.h := by
  refine X.gait Y F.exact (echoes h _) (Drift.sends t) (by norm_num)
    (c := (1 + 1/256)/r) (by positivity) (fun v => ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀' hr]
  exact (t v).mass

lemma award {x : Years K S} {f : Face} {m : S.Records} (h : x.Sweet U f m) :
    Awards (L := f.cone) (m := .direct) (score x U f m) h.watts (h.actor .direct) :=
  ⟨(h.prompt .direct).l, (h.prompt .direct).Y, (h.prompt .direct).ready, h.lights .direct⟩

end

namespace Armed
variable {n : a.Nozzle p} (z : n.Armed)
include z

-- Common yearly lamp data; hence same `Sweet.watts`
-- serve for `Awards` on both slots.
lemma escorts (d : Width) :
    let s := p.X.ship.actor a.w
    let t := p.Y.ship.actor a.w
    let g := ((⟨A⟩ : River ι).bell U d).g
    Conveys s t g n.leg.tgt ∧ Conveys s s g n.swing.src ∧ Conveys s s g n.swing.tgt := by
  let x := p.X.ship.sweet a.w
  let y := p.Y.ship.sweet a.w
  let f := (⟨A⟩ : River ι).bell U d
  have h := z.carries x.watts (eX := p.X.ship.actor a.w) (eY := p.Y.ship.actor a.w)
    f.g (award x) (award y) f.rock.wt₁
  exact ⟨(h.1 (n.DX.wave a.w a.t)).2, h.2 n.pulse z.hot⟩

lemma leg_gait : Gait (a.xD p) (a.yD p) n.lift.S :=
  stride p.X p.Y (F := n.leg.tgt) (fun d => (z.escorts d).1) n.rate z.leg_drift

lemma swing_gait [DayLaw] [Forge.DialLaw] [KiteAPI] :
    Gait (a.xD p) (a.xD p) n.swing.tgt.h :=
  stride p.X p.X (F := n.swing.tgt) (fun d => (z.escorts d).2.2) n.rate
    (z.clutch I (1/256) z.fine)

lemma src_gait (passive : (b.priceX a.w).Sends (b.priceX a.w) n.swing.src.h 0) :
    Gait (a.xD p) (a.xD p) n.swing.src.h := by
  have B : (b.priceX a.w).MapBounded (b.priceX a.w) n.swing.src.h :=
    let phase := p.X.pos.slice I
    ((z.voucher.drum z.satellite).2.boundedT phase phase n.pulse z.hot).1
  obtain ⟨c, hc⟩ := B.mass
  exact p.X.gait p.X n.swing.src.exact (echoes (F := n.swing.src) (fun d => (z.escorts d).2.1) _)
    passive (by norm_num) (c := max c 0) (le_max_right ..)
    (fun v => (hc v).trans <| mul_le_mul_of_nonneg_right (le_max_left ..)
      ((b.priceX a.w).mass_nonneg v))

end Armed
end

/-! ## Normalize S; credentials for sweep propagation -/
section

namespace Armed
variable {n : a.Nozzle p} (z : n.Armed)

omit [WaterLaw] [MintLaw] [Probe.PricingAPI] [GeneralizedBooleanAlgebra M] in
-- Pin the names before making the expensive projections.
lemma cuff {X Y} {d} (k : Kite M X Y) (p : k.x.Rod d) (q) (m t y a r v)
    (leg : Nick M X.C Y.C) (c)
    (leg_eq : leg = k.rack.SAt (k.x.wave p t))
    (c_eq : c = k.cable p q m t y a r) :
    IsoArrow (atV (leg.cash m) v) ((tap d Y.C c.t).map (c.β v)) := by
  subst leg; subst c
  let e := (k.tapRow p t v).symm
  exact ⟨Row.srcIso e, Row.tgtIso e, e.hom.comm m⟩

include z

lemma ride : Nonempty n.lift.Ride :=
  haveI : (a.yD p).enter.Full := ⟨fun f => ⟨f, rfl⟩⟩
  haveI : (a.yD p).enter.Faithful := ⟨fun h => h⟩
  Dispatch.ride z.leg_gait

lemma coupled (r : n.lift.Ride) : r.winch.Coupled n.cable := by
  let tapback (u) (v : (a.xD p).Act) :=
    (n.rig.tapRow n.rod u ((a.xD p).enter.obj v)).symm
  refine r.coupled z.board ?_ ?_
  · exact fun u _ v => ⟨(n.fuse u).app v ≪≫ Row.srcIso (tapback u v)⟩
  · intro v
    let op := atV (n.leg.cash a.τ.mask) ((a.xD p).enter.obj v)
    refine Winch.via (g := op) ?_ ?_
    · exact ⟨(n.fuse a.t).app v, Iso.refl _, Category.comp_id _⟩
    · exact cuff (X := (a.xD p).dial) (Y := (a.yD p).dial) n.rig n.rod n.pulse
        a.τ.mask a.t a.y a.τ.a (a.grant a.w).rate ((a.xD p).enter.obj v)
        n.leg n.cable rfl rfl

lemma forecast (v) :
    |n.cable.r * p.Y.fee a.w (n.cable.shuttle v) - p.X.fee a.w v| ≤
      a.η * (b.priceX a.w).mass v := by
  have i : n.cable.shuttle v ≅ n.leg.tgt.h.obj v :=
    Row.tgtIso (n.rig.tapRow n.rod a.t v)
  rw [(p.Y.charge a.w).iso i, p.payY, p.payX]
  exact (a.gas.drift _ z.leg_mem v).trans
    (mul_le_mul_of_nonneg_right z.small.eta ((b.priceX a.w).mass_nonneg v))

variable [DayLaw] [Forge.DialLaw] [KiteAPI]

lemma power (r : n.lift.Ride) {F : (a.yD p).Act ⥤ (a.yD p).Act} {j}
    (spin : Auric.Inertial.Whirl F (p.Y.ribbon a.w j) n.cable.r) :
    (r.winch.dress F).Power b.r n.cable a.η a.ε := by
  obtain ⟨_, x⟩ := n.DX.report a.w
  obtain ⟨_, y, taut⟩ := z.taut
  exact (z.coupled r).power r.passes x y (Db.integral _) (Db.integral _) taut rfl
    (a.gas.aperture.trans z.small.eps) (a.gas.offset.trans z.small.eps)
    (a.gas.erosion.trans z.small.eps) z.forecast spin.swings (z.seeded spin)

end Armed
end

/-! ## Normalize T; credentials for reseeding -/
section

variable [DayLaw] [Forge.DialLaw] [KiteAPI]

namespace Armed
variable {n : a.Nozzle p} (z : n.Armed)
include z

lemma fires (w : Winch (a.xD p) (a.yD p) a.t)
    (h : ∀ v, |p.X.fee a.w v| ≤ (b.priceX a.w).mass v) :
    ∃ u, w.Fires n.cable u a.η a.cost a.k := by
  obtain ⟨j, ⟨F, spin⟩, scale⟩ := p.spinX a.w _ n.rate
  let π := p.X.ribbon a.w j
  let u := dress (cashBow a.τ.mask n.swing) π.h scale.exact
  have gait : Gait (a.xD p) (a.xD p) π.h :=
    ⟨F, spin.swings.exact, spin.swings.passes, spin.swings.square⟩
  have q : Toast (b.priceX a.w) u (p.X.fee a.w) a.η a.cost a.k := by
    rw [p.payX] at h ⊢
    exact (a.gas.toast h _ z.swing_mem _ scale).mono z.small.eta
  have passive : (b.priceX a.w).Sends (b.priceX a.w) n.swing.src.h 0 := by
    have s := spin.swings.shows I
    exact ⟨fun _ _ h => s.ge_iff.mp (q.passive.ge h),
      fun _ _ h => s.low_iff.mp (q.passive.low h)⟩

  have : (a.xD p).enter.Full := ⟨fun f => ⟨f, rfl⟩⟩
  have : (a.xD p).enter.Faithful := ⟨fun h => h⟩
  refine w.flares (b := u) spin.swings.shows ?_ z.clutch z.small.off (min_le_left ..)
    q.quick q.passive ((z.src_gait passive).comp gait) (z.swing_gait.comp gait)
  exact fun v => ⟨Iso.refl _, Iso.refl _,
    (Category.comp_id (u.β.app v)).trans (Category.id_comp _).symm⟩

lemma glows : a.Glows p := by
  obtain ⟨r⟩ := z.ride
  obtain ⟨j, ⟨F, spin⟩, _⟩ := p.spinY a.w _ n.rate
  exact ⟨_, n.cable, r, F, _, spin, z.enamel, z.power r spin, z.fires _⟩

end Armed

open Filter

public theorem thrust (p : b.Socket) :
    ∀ᶠ a in Spiral.field b, a.Vented p → a.Glows p := by
  filter_upwards [small p,
    smallMeter p (fun _ => 1/256) (fun _ => by norm_num) (fun _ => by norm_num)]
    with a tiny fine
  rintro ⟨voucher, n, full⟩
  exact Armed.glows (n := n) ⟨full, voucher, tiny, fine _ (a.offset p)⟩

end
end Bronze.Spiral.Nozzle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
