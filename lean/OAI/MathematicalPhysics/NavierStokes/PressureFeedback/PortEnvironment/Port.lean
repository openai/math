module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch.LateAperturesAndDepthGauges
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Bearing.SymbolAlgebra
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates

/-!
# Common station and clearance; lower-tier ribbon

* `Berth.look`: through-day clearance and costs needed by worlds
  (given `Uptick`, frame control on caps to permit tiny shifts).
* `station`: install common-suffix atlas geometry for a given berth
  with cheap pack.
* `Box.body`: vertical room remains after anchoring; also the trivial anchor.
* `Plain.ribbon`: issuing E/P ribbons directly from Hero certificates
  (P application here, E in Spring).
-/

open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Safety of occupied points

From the reference common-suffix atlas: a berth occupies exactly the same port
(`seen`) as the reference.
-/

namespace Launch
open ReferenceMotion

lemma body_lt (L : Launch) : L.body < 8 :=
  L.belts.2.1.trans L.belts.2.2

lemma inner_lt (L : Launch) : L.inner < 8 :=
  L.belts.1.trans L.body_lt

lemma inner_lo (L : Launch) : 1 < L.inner := by
  cases L <;> norm_num [inner]

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Material.Farm] [LaunchLabels.Address]
  [BufferedCylinder.Signal] [BufferedCylinder.Appointment]

variable [FarApart] [GridOK] [BufferedCylinder.Dates] [BufferedCylinder.PaidOK]
variable {L : Launch} {t : 𝓡}

lemma noon_lot (ht : t ∈ L.noon) :
    MovingDomain.fibre L.domain t = yard 8 :=
  (L.late ht.1 (.inl (L.noon_pin ht).1.le)).1

namespace Berth

variable [ReferenceMotion.Plate] [Repinning.Base]

variable {Y : StressInverse.Vec} {x : Repinning.Pack} (h : L.Berth Y x)
include h

lemma place (ht : t ∈ L.noon) : MovingDomain.Place (yard 8) (MovingDomain.freeze Y t) :=
  (noon_lot ht) ▸ h.law.move.place t

lemma velocity [Calendar] [YardLaws] (ht : t ∈ L.noon) :
    MovingDomain.Velocity (yard 8) (yard L.inner) (MovingDomain.freeze Y t)
      (MovingDomain.freeze (MovingDomain.dot Y) t)
      (x.ambient t ∘ MovingDomain.freeze Y t) := by
  rw [← noon_lot ht]
  have v := h.law.velocity t
  have e : MovingDomain.freeze (L.air Y x) t = x.ambient t ∘ MovingDomain.freeze Y t := by
    funext z
    exact congrFun (ite_eq_right (L.noon_entry ht).1.not_ge) _
  rw [e] at v
  exact { v with
    inset := by
      rw [noon_lot ht]
      exact YardLaws.margin L.inner_lt (L.inner_lt.trans (by norm_num))
    inside := fun z hz => h.core (q := (t, z)) hz ht.2 }

variable [JoinedLayer.Page] [Days] [Depth₁] [Plate.Room]

lemma port (ht : t ∈ L.noon) {r} (hr : r ≤ 8) :
    MovingDomain.freeze Y t '' yard r = Plate.seen 0 t r := by
  apply Plate.Room.keep (Nat.zero_le _) (L.screen ht) (hr.trans_lt (by norm_num))
  · exact (h.place ht).reg.mono (yard_mono hr)
  · exact fun _ hz => (h.place ht).det _ (yard_mono hr hz)
  · intro z hz
    have hx : z ∈ MovingDomain.fibre L.domain t := by rw [noon_lot ht]; exact yard_mono hr hz
    exact (h.close hx ht.2).trans <|
      div_le_div_of_nonneg_right (by tfast)
        (zero_le_one.trans (Depth₁.line.one_le (Nat.zero_le _) t))

lemma also (ht : t ∈ L.noon) {z} (hz : z ∈ yard 8) :
    Y (t, z) ∈ Plate.seen 0 t 8 :=
  (h.port ht le_rfl).subset ⟨z, hz, rfl⟩

lemma safe [Return.Baseline] [Plate.Clear] [Safety] {q} (hq : q ∈ L.domain) :
    Repinning.Safe q.1 (Y q) := by
  by_cases late : L.activate ≤ q.1
  · have ht : q.1 ∈ L.noon := ⟨(L.dom.mp hq).1, .inl late⟩
    have hx : Y q ∈ Plate.seen 0 q.1 8 := h.also ht (L.dom.mp hq).2.1
    obtain ⟨z, hz, e⟩ := hx
    rw [← e]
    exact Plate.Clear.label (Nat.zero_le _) _ (L.screen ht) z (yard8_band hz)
  · exact Safety.early ((lt_of_not_ge late).le.trans L.activation.2.1.le) _ (h.cage _ hq)

variable [Plate.Static]

lemma buffer (ht : t ∈ L.noon) {r} (hr : r ≤ 8) {y} (hy : y ∈ Plate.seen 0 t r) :
    Metric.closedBall y L.tier.G⁻¹ ⊆ MovingDomain.freeze Y t '' yard r := by
  rw [h.port ht hr]
  exact (Metric.closedBall_subset_closedBall (Plate.Static.margin
    L.pin_entry.2.1.le L.toll_price t (L.noon_common ht))).trans <|
    Plate.Room.buffer (Nat.zero_le _) (L.screen ht) (hr.trans_lt (by norm_num)) y hy

omit h in
lemma room (c : Cargo) (h' : L.Berth c.Y x) : (L.desk c).Room := by
  intro t ht y hy
  have ht' : t ∈ L.noon := ht
  exact h'.buffer ht' L.body_lt.le (by rw [← h'.port ht' L.body_lt.le]; exact hy)

lemma clear [Calendar] [Routes] (ht : t ∈ exposure) {z} (hz : z ∈ yard 8) :
    1 ≤ ‖Moments.position t (Y (t, z))‖ := by
  obtain ⟨a, ha, e⟩ := h.also (L.exposed ht) hz
  rw [← e]
  exact Plate.Static.clear _ ht a (yard8_band ha)

omit h
variable [Calendar] [Routes] [YardLaws]
variable [Return.Baseline] [Plate.Clear] [Safety]
variable [BufferedCylinder.AppointmentOK] [BufferedCylinder.SignalOK]

def Uptick (L : PortEnvironment.Launch) (Y : StressInverse.Vec) :=
  ∀ q ∈ L.domain, L.pin ≤ q.1 → ∀ v, ‖StressInverse.cap L.tier.H (L.z q.1) v‖ ≤ 1 →
    ‖MovingDomain.frame Y q *ᵥ v‖ ≤ (Moments.bill L.tier.G)⁻¹

lemma look (c : Cargo) (h : L.Berth c.Y x) (hu : Uptick L c.Y) :
    (L.desk c).Look where
  back := by rw [pier]; exact L.back_pin
  safe _ := h.safe
  clear _ ht _ hx := h.clear ht (by rwa [← L.omega c])
  hist := ((L.lighting.mild _).hist L.dial_ok).mono
    (show _ ≤ L.tier.G by ratify L.tier)
  mute _ _ := L.mute
  full _ := L.lit
  label _ hz :=
    (YardLaws.bands.bounded _ (yard8_band (L.dom.mp hz).2.1)).trans (by tfast)
  shift := by rw [pier]; exact hu

end Berth
end Launch

/-!
## Station for the incident atmosphere

After activation, the berth occupies exactly a port of the common
reference. Thus the reference atlas and cheap linearized probe work
for us too, even with the perturbation of the incident.
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
namespace Launch
open ReferenceMotion Repinning

variable [Return.Baseline]
variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar]
variable (L : Launch) {x : Pack} (hx : Cheap L.dial x)
include hx

variable [Base] [Profile]
variable [Material.Farm] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [Plate] [BufferedCylinder.PaidOK] [Plate.Static] [Plate.Reserve] [JoinedLayer.Page] [Days]

lemma stable {a b} (ha : a ∈ L.noon) (hb : b ∈ L.noon) {v} (hv : v ∈ ReferenceMotion.work) :
    LinStable (clin (fun t => Slot.regField (x.model t))
      (Plate.parcel v)) a b L.tier.G := by
  have sub := L.noon_ord.uIcc_subset ha hb
  have hist := (hx.effective L.dial_ok).val
  refine LinStable.weaken (Plate.Reserve.stable L.pin_entry.1.ne' L.pin_entry.2.1.le
    (sub.trans L.noon_common) ?_ ?_ v hv ?_ ?_) L.toll_price
  · exact (Plate.Static.regular _ hv).ni.mono (sub.trans L.screen)
  · exact ((Profile.report L.dial_ok).model.val.ni.add hist.ni).mono fun _ hr => (sub hr).1.1
  · intro r _
    rw [Plate.parcel, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · intro r hr
    refine .inl ?_
    rw [Pack.model, Pi.add_apply, add_sub_cancel_left]
    exact (hist.bound (sub hr).1.1).trans (by tfast)

variable [LaunchLabels.Address] [Depth₁] [Plate.Room] [Routes] [YardLaws]

lemma station (c : Cargo) (hy : L.Berth c.Y x) :
    ∃ core Γ Γ' q w h j, (L.desk c).Station core Γ Γ' q w h j := by
  have bod : L.body < 9 := L.body_lt.trans (by norm_num)
  have inner : L.inner < 9 := L.belts.1.trans bod
  have lo := L.inner_lo
  obtain ⟨Γ', outer⟩ := Plate.Static.guide lo.le L.belts.1 bod
  obtain ⟨Γ, guide⟩ := Plate.Static.guide le_rfl lo inner
  have hi := L.pin_entry.2.1.le
  have ord := Plate.Static.order hi
  obtain ⟨v, hv⟩ := Plate.Static.puncture
  have hv' := yard_mono lo.le hv
  have hv'' := yard_band inner hv'
  exact ⟨yard L.inner, Γ, Γ', Plate.parcel v, L.window, x.model, x.J, {
    core_subset := yard_mono L.belts.1.le
    closed := (YardLaws.isClopen _).isClosed
    prices := L.prices L.open_noon (L.noon_common.trans inter_subset_left)
    span := fun t _ => L.dial_span t
    variable_width := fun _ _ _ => L.window_same
    atlas := outer.atlas hi L.toll_price L.noon_common (fun _ _ => L.window_le) _
    covers t ht := by
      erw [hy.port ht L.inner_lt.le]
      intro y hy
      obtain ⟨a, ha, rfl⟩ := outer.covers _ (L.screen ht) hy
      refine ⟨a, ha, ?_⟩
      rw [sub_self, norm_zero]
      exact inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le _)
    outer t ht := by
      erw [hy.port ht L.body_lt.le]
      exact outer.inside hi L.toll_price _ (L.noon_common ht)
    stage := guide.stage (ord.2.trans L.toll_price) Subset.rfl (fun _ _ => L.window_le)
      (L.prices ExposureLaw.region.isOpen (fun _ h => h.1)) _
    inner t ht := by
      erw [hy.port (L.exposed ht) L.inner_lt.le]
      exact guide.inside hi L.toll_price _ (L.noon_common (L.exposed ht))
    parcel := (Plate.Static.regular _ hv'').mono L.screen
    paid _ ht := Plate.Static.parcel inner _ hv' _ (L.screen ht) _ L.window_le _
      (ord.1.trans (ord.2.trans L.toll_price)) _
    buffer _ ht := hy.buffer ht L.inner_lt.le ⟨v, hv', rfl⟩
    velocity _ ht := by rw [L.omega]; exact hy.velocity ht
    stable _ ha _ hb := L.stable hx ha hb hv''
  }⟩

end Launch

end

/-!
## Anchors preserve the marker region
-/

section

namespace Bearing.Box

open Filter Topology

variable [Scale] [p : Params] [Material.Farm] [YardLaws]

private lemma identities {ψ} (h : EqOn ψ id (yard 8)) {x} (hx : x ∈ yard 8) :
    jacobianWithin univ ψ x = 1 :=
  (jacobianWithin_congr (eventually_of_mem ((YardLaws.region _).isOpen.mem_nhds hx) h)).trans
    (jacobianWithin_id _)

variable [FarApart]

lemma of_id {ψ} (h : EqOn ψ id (yard 8)) : Box ψ where
  reg := RegularOn.id.congr h
  onto := (bijOn_id _).congr h.symm
  close _ hx := by rw [h hx]; simp; exact (Real.exp_pos _).le
  vertical _ hx := by rw [h hx]; rfl
  shoulder _ hx _ _ := by rw [identities h hx]; simp
  density _ hx := by rw [identities h hx]; simp
  roomy := by
    refine ⟨_, fun _ hx => (JetBound.id (yard_bound hx)
      (fun _ hv => hv.1.trans (by tfast))).congr ?_⟩
    exact eventually_of_mem ((YardLaws.region _).isOpen.mem_nhds hx) h

lemma id_box : Box id := of_id (fun _ _ => rfl)

lemma id_undo : Box (undo id) := of_id fun _ hx => id_box.left hx

lemma port {ψ} (h : Box ψ) {r} (hr : r ≤ 8) : ψ '' yard r = yard r := by
  have tiny : Real.exp (-p.B 303) ≤ Real.exp (-p.B 281) := by tfast
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact YardLaws.stable hx ((h.close _ (yard_mono hr hx)).trans tiny)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h.onto.surjOn (yard_mono hr hy)
    exact ⟨x, YardLaws.stable hy ((norm_sub_rev _ _).trans_le
      ((h.close _ hx).trans tiny)), rfl⟩

lemma body {ψ} (h : Box ψ) (L : PortEnvironment.Launch) :
    ∀ x ∈ ψ '' yard L.body, ∀ u : 𝓡, ‖u‖ ≤ L.tier.Z⁻¹ →
      x + u • asymptoticUnitVec 2 ∈ ψ '' yard L.body := by
  rw [h.port L.body_lt.le]
  intro x hx u hu
  refine YardLaws.stable hx ?_
  rw [add_sub_cancel_left, norm_smul, norm_asymptoticUnitVec, mul_one]
  exact hu.trans (by ratify L.tier)

end Bearing.Box

end

/-!
## Through-day geometry, desks with plain anchors (E/P)

Spend depth to fit caps directly. In particular larger
vertical width late in the P application.
-/

section

namespace Launch

variable [Scale] [p : Params]

abbrev stamp (L : Launch) := L.tier.fee 296 331 331
abbrev run (L : Launch) (t : 𝓡) := reach t / L.tier.fee 295 330 330
abbrev scale (L : Launch) := Real.exp (-p.B (L.tier.which 295 432 432))

/-- Still leaves a bill's worth after the Hero cost. -/
abbrev pel (L : Launch) := L.scale / L.stamp ^ 64 / Moments.bill L.tier.G

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

/-- Two options to fit a cap box: desk rates and a depth below `deep`,
or wider vertical and shallower. -/
def Tall (L : Launch) (d z : ℝ) :=
  (d ≤ L.deep ∧ ∃ t, z = L.z t) ∨ (d ≤ L.shoal ∧ z = L.tier.payZ)

variable [FarApart] (L : Launch)

lemma rise (nk : L ≠ K) (t : 𝓡) : (L.z t)⁻¹ ≤ L.pel / L.deep ^ 3 := by
  cases L
  case K => exact absurd rfl nk
  all_goals tfast

variable [GridOK]

lemma tall_fit (nk : L ≠ K) {d z : ℝ} (hd : 1 ≤ d) (e : L.Tall d z)
    {v} (hv : ‖StressInverse.cap L.tier.H z v‖ ≤ 1) : v ∈ Geo.box d L.pel := by
  have hz : L.tier.H ≤ z := by
    rcases e with ⟨_, t, rfl⟩ | ⟨_, rfl⟩
    exact L.H_le t
    exact L.tier.H_payZ
  have h := (StressInverse.cap_le L.tier.H_pos hz).mp hv
  refine ⟨h.1.trans (by ratify L.tier), h.2.trans ?_⟩
  rcases e with ⟨hi, t, rfl⟩ | ⟨hi, rfl⟩
  · trop [hd, hi, L.rise nk t]
  · ratify L.tier [hd, hi]

variable [BufferedCylinder.Dates] [Calendar]

lemma run_same {t s} (hs : L.clock.same t s) : L.run t = L.run s := by
  rw [run, run, L.dial_ok.same_reach hs]

lemma stamp_fit (t : 𝓡) :
    L.clock.span t < L.run t :=
  (L.dial_span _).trans_le <| div_le_div_of_nonneg_left (reach_pos _).le (Real.exp_pos _)
    (by cases L <;> tfast)

lemma stamp_cost {t} (ht : t ∈ L.clock.dom) :
    L.clock.span t ≤ (L.stamp ^ 64)⁻¹ :=
  (L.dial_brief ht.1).le.trans (by cases L <;> tfast)

variable [Material.Farm] [LaunchLabels.Address] [BufferedCylinder.Appointment]
variable [ReferenceMotion.Plate] [Repinning.Base]

structure Plain (c : Cargo) (d : 𝓡 → ℝ) (x : Repinning.Pack) : Prop extends L.Berth c.Y x where
  stage : L ≠ K
  stars : c.stars = ∅
  gauge : L.Gauge d
  hero : ∀ t ∈ L.clock.dom, Geo.Hero c.Y (yard 8) t (d t) L.stamp (L.run t) L.scale

namespace Plain

variable {L} {c : Cargo} {x : Repinning.Pack} {d : 𝓡 → ℝ}
variable (h : L.Plain c d x)
include h
variable {t : 𝓡}

lemma stamp (ht : t ∈ L.clock.dom)
    {D : MovingDomain.Ledger AsymptoticVector3} (ok : D.OK) (clk : D.clock = L.clock)
    (sub : D.dom ⊆ L.domain)
    {z} (cap : D.cap t = StressInverse.cap L.tier.H z) (tall : L.Tall (d t) z) :
    Geo.Issued D c.Y t (yard 8) (d t) L.stamp (L.run t) L.scale where
  ok := ok
  mem := by rw [clk]; exact ht
  depth := h.gauge.lo _
  price := by ratify L.tier
  width_pos := Real.exp_pos _
  width_le := by ratify L.tier
  cap _ hv := by
    rw [cap] at hv
    exact Geo.box_mono (zero_lt_one.trans_le (h.gauge.lo t)) (by ratify L.tier)
      (L.tall_fit h.stage (h.gauge.lo t) tall hv)
  span := by rw [clk]; exact L.stamp_fit _
  span_small := by rw [clk]; exact L.stamp_cost ht
  sub _ hp := (L.dom.mp (sub hp.1)).2.1
  regular := by
    rw [clk]
    exact h.law.move.reg.mono fun _ hp =>
      L.dom.mpr ⟨L.clock_ok.mem ht hp.1, hp.2, fun e => (h.stage e).elim⟩
  hero s hs := by
    rw [clk] at hs
    rw [L.run_same hs, ← h.gauge.same ht hs]
    exact h.hero s (L.clock_ok.mem ht hs)

omit [BufferedCylinder.Dates] [Calendar] in
lemma uptick : Berth.Uptick L c.Y := by
  intro q hq _ v hv
  obtain ⟨ht, hx, _⟩ := L.dom.mp hq
  have lo := h.gauge.lo q.1
  have box := L.tall_fit h.stage lo (.inl ⟨h.gauge.hi _, _, rfl⟩) hv
  exact (Geo.bar_mulVec_box (zero_lt_one.trans_le lo)
    ((h.hero _ ht).frame _ hx).norm box).trans (by ratify L.tier [lo])

variable [BufferedCylinder.Signal] [YardLaws]

lemma issued (ht : t ∈ L.clock.dom) :
    Geo.Issued (L.desk c).L c.Y t (yard 8) (d t) L.stamp (L.run t) L.scale :=
  h.stamp ht (L.ok c) rfl Subset.rfl rfl (.inl ⟨h.gauge.hi t, _, rfl⟩)

variable [Geo.RibbonTheory]

lemma recorded (ht : t ∈ L.clock.dom) :
    let D := (L.desk c).L.day t
    Geo.Ribbon D c.Y L.tier.G L.tier.resolution ∧
    D.Lips c.Y (MovingDomain.dot c.Y) L.tier.G ∧
    Geo.Tape D c.Y (d t) L.tier.G :=
  Geo.RibbonTheory.issue (h.issued ht) (by ratify L.tier)
    (by ratify L.tier [h.gauge.lo t, h.gauge.hi t])

variable [Routes] [BufferedCylinder.PaidOK]

lemma paid (ht : t ∈ L.noon) :
    Geo.Ribbon ((L.desk c).paid.day t) c.Y L.tier.G L.tier.G :=
  have low := h.gauge.shallow (L.noon_pin ht).1.le
  (Geo.RibbonTheory.issue (h.stamp ht.1 (L.paid_ok c) rfl inter_subset_left rfl
    (.inr ⟨low, rfl⟩)) (by ratify L.tier) (by ratify L.tier [low, h.gauge.lo t])).1

lemma ribbon : (L.desk c).Ribbon where
  move := h.law.move
  geometry _ ht := (h.recorded ht).1
  inside := ink h.law
  lips _ ht := (h.recorded ht.1).2.1
  awake _ hs := (h.stars.le hs).elim
  skew _ hs := (h.stars.le hs).elim
  tallP _ _ ht := h.paid ht

end Plain

omit [BufferedCylinder.Dates] [Calendar] in
lemma plain_P [Depth₁] {Y x} (hy : Bearing.P Y x) :
    Strip.Plain (cargoP Y) (d₁ nodeStar) x where
  toBerth := hy.toBerth
  stage := by decide
  stars := rfl
  gauge := gauge_P
  hero := hy.hero

end Launch

end

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
