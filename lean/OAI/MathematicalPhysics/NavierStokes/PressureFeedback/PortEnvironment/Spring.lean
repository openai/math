module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Port
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.RibbonProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof

/-!
# Installing E: motion geometry and initial circle

* E geometry from the T1 reference at site N in all three cases.
  Thus a plain ribbon and also E-specific prices through the depth range.
* Circle change (the initial potential, velocity and stress).
  In particular the through-pier projection in the larger disk.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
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
## Through E

Activation in depth-one suffix; still the sharp vorticity estimate
through the desk's done mark.
-/

section

open ReferenceMotion

namespace Launch

lemma edge_lo (L : Launch) : 6 < L.edge := by
  cases L <;> norm_num [edge]

abbrev E (L : Launch) := L.tier = .E

namespace E

variable {L : Launch} (e : L.E)
include e

lemma tier_eq : L.tier = .E := e

lemma stage : L ≠ K := by rintro rfl; cases e

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

omit [BufferedCylinder.Hall] [Encore] in
lemma node : L.node = nodeN := by cases L <;> cases e <;> rfl
lemma track : L.track = t1 := by cases L <;> cases e <;> rfl
omit [Encore] [Act] in
lemma depth : L.depth = d₁ nodeN := by cases L <;> cases e <;> rfl

lemma onset : L.onset = t1.start nodeN := by rw [Launch.onset, e.node, e.track]
lemma dom : L.clock.dom = (LaunchDepth.Track.screen t1) nodeN := by cases L <;> cases e <;> rfl

section
variable [Material.Farm] [LaunchLabels.Address]

lemma lot : L.domain = (LaunchDepth.Track.screen t1) nodeN ×ˢ yard 8 := by
  rw [domain, ite_eq_right e.stage, e.dom]

lemma superset {r} (hr : r ≤ 6) : (LaunchDepth.Track.screen t1 nodeN ×ˢ yard r) ⊆ L.work := by
  rw [work, ite_eq_right e.stage, e.dom]
  exact prod_mono Subset.rfl (yard_mono (hr.trans L.edge_lo.le))

end

open BufferedCylinder (paid cut)

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [FarApart] [BufferedCylinder.PaidOK]

omit [Encore] [Act] [FarApart] in
lemma activation : Before BufferedCylinder.paid L.activate ∧
    Before L.activate BufferedCylinder.cut := by
  cases L <;> cases e <;> exact mid_paid

omit [Encore] [Act] in
lemma done : L.activate + 3 * StressInverse.tick ≤ BufferedCylinder.cut :=
  (e.activation.2.left ((tick₃ _).weaken snow.le)).1.le

variable [GridOK] [BufferedCylinder.Dates] {t : 𝓡}

lemma floor [Depth₁] (ht : t ∈ L.noon) : d₁ nodeN t = 1 := by
  have h : BufferedCylinder.paid ≤ t :=
    (e.activation.1.right ((snow_after ht.2).weaken snow.le)).1.le
  have hm : t1.gate t1.m ≤ t :=
    (Dates.gate_le le_rfl).trans (PaidOK.after.le.trans h)
  exact shallow GridOK.n.lt.le (suffixBand.mpr (.le hm))

omit [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [FarApart] [BufferedCylinder.PaidOK] in
lemma disc (ht : t ∈ L.clock.dom) (early : t ≤ L.pin) : t ∈ ReferenceMotion.stage nodeN :=
  ⟨(e.dom.le ht).2, .inl (early.trans (Dates.gate_le L.pin_entry.2.1.le))⟩

variable [Calendar] [Depth₁] [Material.Farm] [LaunchLabels.Address]

lemma clock (c) : (L.desk c).Depth :=
  have eq : (L.desk c).depth = d₁ nodeN := e.depth
  have g : L.Gauge (L.desk c).depth := eq.symm ▸ gauge_E e
  { lo := fun t _ => g.lo t
    hi := fun t _ => (g.hi t).trans (show L.deep ≤ L.tier.resolution by ratify L.tier)
    same := fun _ ht _ hs => (g.same ht hs).symm
    receipt := by
      rw [pier]
      exact fun t _ hp => (g.shallow hp).trans (show L.shoal ≤ L.tier.G by ratify L.tier)
    late := by rw [eq]; exact fun _ ht => e.floor ht
    mono := fun _ _ _ _ h => g.anti h
    earlier := fun _ ht => g.early ht }

end E

variable [Scale] [p : Params]

lemma E.run {L : Launch} (e : L.E) : L.run = ReferenceMotion.rate := by
  unfold Launch.run
  rw [e]; rfl

omit [Scale] in
lemma E.stamp {L : Launch} (e : L.E) : L.stamp = ReferenceMotion.price := by
  unfold Launch.stamp
  rw [e]

omit [Scale] in
lemma E.scale {L : Launch} (e : L.E) : L.scale = ReferenceMotion.width := by
  unfold Launch.scale
  rw [e, Real.exp_neg]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]

lemma nodeN_le : nodeN ≤ t1.m := GridOK.n.lt.le

variable [Plate] [JoinedLayer.Page] [Material.Farm]
  [LaunchLabels.Address] [Repinning.Base]

lemma live [Plate.CurrentLaws] :
    (Plate.play nodeN).Live Plate.n nodeN (LaunchDepth.Track.screen t1 nodeN) (yard 8) :=
  Plate.CurrentLaws.screen nodeN_le (by norm_num) (by norm_num)

namespace E

variable {L : Launch} (e : L.E)
include e

-- Through the depth test a trim price suffices.
omit [Repinning.Base] in
lemma fine [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [FarApart] [Depth₁] {t x}
    (h : (Plate.play nodeN).Trim (d₁ nodeN t) (t, x)) :
    (L.desk cargoE).Fine t x := by
  have hd := (gauge_E e).lo t
  rw [StressInverse.ProbeBudget.Fine, show (L.desk cargoE).depth = _ from e.depth]
  exact ⟨h.frame.trans (by tfast), h.inverse.trans (by tfast),
    h.skew.trans (by trop [hd])⟩

variable [YardLaws]

section
variable [Plate.CurrentLaws]

lemma pure :
    MovingDomain.Euler L.domain L.work cargoE.Y (L.air cargoE.Y 0) 0 := by
  have h := live.pure
  have a : L.air cargoE.Y 0 = (Plate.play nodeN).air nodeN := by
    unfold air; rw [e.node, e.track]; rfl
  rw [a]
  rw [← e.lot] at h
  exact { h with
    inset := L.marker
    inside := fun _ hp hn => e.superset (by norm_num) (h.inside hp hn) }

lemma delta :
    MovingDomain.Delta L.domain L.work cargoE.Y cargoE.circleV 0
      (-MovingDomain.sdivY cargoE.Y cargoE.circleS) := by
  have h := live.circle
  rw [← e.lot] at h
  exact { h with
    inset := L.marker
    inside := fun _ hp hn => e.superset le_rfl (h.inside hp hn) }

end

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
  [FarApart] [BufferedCylinder.Dates] [Calendar] [BufferedCylinder.PaidOK]

omit [Plate] [JoinedLayer.Page] [Material.Farm]
  [LaunchLabels.Address] [Repinning.Base] [YardLaws] in
lemma common : L.noon ⊆ ReferenceMotion.common nodeN := by
  intro t ht
  have h := (L.noon_entry ht).1.le
  unfold entry at h
  rw [e.track, e.node] at h
  exact ⟨ht.1.1, suffixBand.mpr (.le h)⟩

omit [Repinning.Base] [YardLaws] in
lemma reference [Plate.OnScreen] :
    EqOn cargoE.Y (Plate.y 0) (L.noon ×ˢ yard 8) :=
  (Plate.OnScreen.same nodeN_le).2.2.mono (prod_mono e.common yard8_band)

variable [Depth₁] [Plate.OnScreen] [Plate.CurrentLaws]

lemma berth : L.Berth cargoE.Y 0 where
  law := e.pure
  cage q hq := by
    have hx := e.lot.le hq
    exact (Plate.OnScreen.steps nodeN_le).cage _ hx.1 _ (yard8_band hx.2)
  core hq _ hs := yard_mono L.inner_lo.le
    (live.pure.inside (e.lot.le hq) hs).2
  tangent hq i j := live.tangent _ (e.lot.le hq) i j
  close hq ht := by
    obtain ⟨hs, hx, _⟩ := L.dom.mp hq
    rw [e.reference ⟨⟨hs, ht⟩, hx⟩, sub_self, norm_zero]
    exact div_nonneg (Real.exp_pos _).le
      (zero_le_one.trans (Depth₁.line.one_le (Nat.zero_le _) _))

variable [Plate.Charges]

lemma plain : L.Plain cargoE (d₁ nodeN) 0 where
  toBerth := e.berth
  stage := e.stage
  stars := rfl
  gauge := gauge_E e
  hero t ht := by
    rw [e.stamp, e.run, e.scale]
    exact (Plate.Charges.slice nodeN_le (by norm_num) t (e.dom.le ht)).1

variable [Geo.RibbonTheory]

lemma horizontal {t} (ht : t ∈ L.clock.dom) :
    Geo.RibbonH ((L.desk cargoE).L.day t) cargoE.Y (d₁ nodeN t) L.tier.G := by
  refine Geo.RibbonTheory.fine (e.plain.issued ht) ?_ (by ratify e.tier_eq) (by ratify e.tier_eq)
  intro s hs
  rw [e.stamp, ← (gauge_E e).same ht hs]
  exact (Plate.Charges.slice nodeN_le (by norm_num) s (e.dom.le (L.clock_ok.mem ht hs))).2

lemma depthE [Plate.Sharp] : (L.desk cargoE).DepthE :=
  have eq : (L.desk cargoE).depth = d₁ nodeN := e.depth
  { toDepth := e.clock cargoE
    tape := by
      rw [eq]
      exact fun _ ht => (e.plain.recorded ht).2.2
    horiz := by
      rw [eq]
      exact fun _ ht => e.horizontal ht
    cheap := fun t _ hd x hx =>
      have h := e.lot.le hx
      e.fine (Plate.Sharp.through nodeN_le t h.1 (hd.trans e.done) x (yard8_band h.2)) }

end E
end Launch

end

/-!
## Circle prices through the reference
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

namespace Launch
open ReferenceMotion

namespace E
variable {L : Launch} (e : L.E)
include e

variable [Plate] [JoinedLayer.Page] [Material.Farm]
  [LaunchLabels.Address] [Repinning.Base]
variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar] [BufferedCylinder.PaidOK]

variable [Depth₁] [Plate.OnScreen] [Plate.CurrentLaws] [Plate.Charges] [YardLaws]

-- The cones from Thru are already wider than this desk day
-- (cap inclusion and width tests in the issue certificate).
private lemma loan {F : Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {F₀ : ℕ → Type} [Model F F₀] [ModelVectorSpace F F₀] [FiniteDimensional 𝓡 F]
    {f : StressInverse.ST → F} (hr : RegularOn f (LaunchDepth.Track.screen t1 nodeN ×ˢ yard 8))
    (hp : ∀ t ∈ (LaunchDepth.Track.screen t1) nodeN, ∀ x ∈ yard 8,
      JetBound (ReferenceMotion.cone t (d₁ nodeN t)) f (t, x) L.tier.resolution) :
    MovingDomain.LineExtensionBound (L.desk cargoE).L f L.tier.resolution := by
  rw [← e.lot] at hr
  refine LineExtensionBound.of_days (L.ok cargoE) (Real.exp_pos _).le hr.ni ?_
  intro t ht
  apply Geo.Issued.Mark.loan (h := e.plain.issued ht) _ (Real.exp_pos _).le
  constructor
  · refine hr.mono fun q hq => e.lot.ge ⟨?_, hq.2⟩
    exact e.dom.le (L.clock_ok.mem ht hq.1)
  · rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [← e.plain.gauge.same ht hs, L.run_same hs, e.run, e.scale]
    exact hp s (e.dom.le (L.clock_ok.mem ht hs)) x hx

lemma credit : MovingDomain.LineExtensionBound
    (L.desk cargoE).L cargoE.circleV L.tier.resolution := by
  refine e.loan live.circle.reg ?_
  intro t ht x hx
  refine (Plate.Charges.credit nodeN_le (by norm_num) _ ht x hx).1.mono ?_
  ratify e.tier_eq [e.plain.gauge.lo t, e.plain.gauge.hi t]

lemma stress : MovingDomain.LineExtensionBound
    (L.desk cargoE).L cargoE.circleS L.tier.resolution := by
  refine e.loan live.regular ?_
  intro t ht x hx
  refine (Plate.Charges.length nodeN_le (by norm_num) _ ht x hx).stress.1.mono ?_
  ratify e.tier_eq [e.plain.gauge.lo t]

end E

variable [GridOK] [Plate] [JoinedLayer.Page] [Material.Farm] [LaunchLabels.Address]

abbrev datum := MovingDomain.freeze (Plate.play nodeN).m (t1.start nodeN)
abbrev seed (x) := datum x 2

lemma frontN [Plate.OnScreen] :
    (Plate.play nodeN).FrontLaw nodeN Plate.n Plate.k :=
  Plate.OnScreen.front.each nodeN_le

omit [Plate] [Material.Farm] [LaunchLabels.Address] in
lemma first [Days] : t1.start nodeN ∈ ReferenceMotion.stage nodeN :=
  (Days.card nodeN_le).launch_stage

variable [Days] [Plate.OnScreen]

omit [Days] in
lemma seed_vertical : StressInverse.vertical seed = datum := by
  ext x i
  by_cases hi : i = 2
  · simp [StressInverse.vertical, seed, hi, asymptoticUnitVec]
  · have h : datum x i = 0 := frontN.m_line x i hi
    simp [StressInverse.vertical, h, asymptoticUnitVec, hi]

lemma datum_support : Function.support datum ⊆ shelf :=
  fun x hx => Shelf.k (frontN.m_inside _ first x hx)

lemma seed_support : Function.support seed ⊆ shelf :=
  fun _ hx => datum_support (fun h => hx (by rw [seed, h]; rfl))

lemma datum_regular : Regular datum :=
  frontN.m_reg.comp (f := fun y => (_, y)) (by fun_prop) fun _ _ => ⟨first, trivial⟩

open Filter Topology

variable [LaunchLabels.AddressOK] [FarApart] [Depth₁]

-- Slice the front momentum at node start to get the launch impulse;
-- fee through the test volume from Thru, zero elsewhere.
lemma E.seed_file {L : Launch} (e : L.E) :
    MovingDomain.HasLineExtensionBound (StressInverse.space L.tier.H (L.z L.onset)) seed := by
  suffices h : MovingDomain.LineExtensionBound
    (StressInverse.space L.tier.H (L.z L.onset)) datum L.tier.resolution from
    (h.apply 2).filed
  refine StressInverse.lineExtensionBound_space datum_regular fun x => ?_
  by_cases hx : x ∈ shelf
  · have lo := (gauge_E e).lo (t1.start nodeN)
    have hi := (gauge_E e).hi (t1.start nodeN)
    have jet := (frontN.ready _ first x (Shelf.sub hx)).m_jet
    refine (jet.right ?_).mono (by ratify e.tier_eq [lo, hi])
    intro v hv
    refine ⟨norm_zero.trans_le (by unfold ReferenceMotion.small; positivity), ?_⟩
    exact Geo.box_mono (zero_lt_one.trans_le lo) (by ratify e.tier_eq)
      (L.tall_fit e.stage lo (.inl ⟨hi, _, rfl⟩) hv)
  · refine ((JetBound.const 0).mono (by simp; exact (Real.exp_pos _).le)).congr ?_
    filter_upwards [Shelf.clopen.1.isOpen_compl.mem_nhds hx] with y hy
    exact not_ne_iff.mp (fun h => hy (datum_support h))

/-!
## Impulse and support of the circle change

On screen we have a Delta for this change; its circle datum
is vertical even on the larger disk. Through the pier,
the impulse of the larger disk projects onto this change.
-/

namespace E

variable {L : Launch} (e : L.E)
include e

variable [Calendar] [BufferedCylinder.Dates] [Routes]

omit [Days] [LaunchLabels.AddressOK] in
lemma withdraw (x) (hx : x ∈ LaunchLabels.Address.disk) :
    let p := (L.pin, x)
    let P := Plate.play nodeN
    ‖(P.F p)ᵀ *ᵥ P.cash p‖ ≤ L.tier.G := by
  have ht := e.disc L.pin_mem le_rfl
  have g := gauge_E e
  dsimp only
  rw [Playhead.cash, mulVec_invT _ (by rw [frontN.det _ ht _ hx]; exact isUnit_one)]
  exact (frontN.ready _ ht x hx).m_jet.norm.trans
    (by ratify e.tier_eq [g.pin, g.lo L.pin])

variable [YardLaws] [Repinning.Base] [Plate.CurrentLaws]
variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
  [BufferedCylinder.PaidOK] [Plate.Sharp] [Plate.Charges]

lemma circle :
    (L.desk cargoE).Circle (ReferenceMotion.stage nodeN) LaunchLabels.Address.disk
      (Plate.play nodeN).cash seed :=
  have live_d := Plate.CurrentLaws.disk nodeN_le
  have cash := Plate.CurrentLaws.cash nodeN_le
  have dist (x : AsymptoticVector3) (u : 𝓡) :
      ‖(x + u • asymptoticUnitVec 2) - x‖ = ‖u‖ := by simp [norm_smul, norm_asymptoticUnitVec]
  have lots := L.full_lot L.onset_mem (fun h => (e.stage h).elim)
  have six_work : yard 6 ⊆ MovingDomain.fibre L.work L.onset :=
    (yard_mono L.edge_lo.le).trans lots.2.ge
  have ws := lots.1.le.trans Shelf.yard8
  have room : MovingDomain.fibre L.work L.onset ⊆ shelf := fun _ hx => ws (L.lot_sub hx)
  have start : MovingDomain.Starts L.domain cargoE.Y cargoE.circleV L.onset
    (StressInverse.vertical seed) := by
    rw [MovingDomain.Starts, lots.1, e.onset, seed_vertical]; exact live.start1
  -- The two Thru workspaces, screen (live) and extended (live_d),
  -- witness a change on the desk day range and the larger impulse
  -- description through pier respectively.
  { change := e.delta
    starts := start
    column := fun q hq => live.column q (e.lot.le hq)
    loan := e.credit
    hasLineExtensionBound_stress := e.stress.filed
    filed := e.seed_file
    support := seed_support
    curl := by rw [seed_vertical]; exact (Plate.CurrentLaws.support1 nodeN_le).trans six_work
    filter_disk := fun x hx u hu =>
      Shelf.stable ((union_subset seed_support room) hx)
        ((dist x u).trans_le (hu.trans (by tfast)))
    filter_marker := fun x hx u hu =>
      lots.2.ge (YardLaws.stable (lots.2.le hx)
        ((dist x u).trans_le (hu.trans (by tfast))))
    times := by rw [pier]; exact fun _ ht => e.disc ht.1 ht.2
    workspace := ws.trans Shelf.sub
    inset := Shelf.inset
    move := live_d.pure.move
    inside_stress := fun _ hq hn => ⟨hq.1, six_work (live_d.inside hq hn).2⟩
    inside_skew := fun _ hq hn =>
      ⟨hq.1, six_work (yard_mono (by norm_num) (ink live_d.pure hq hn).2)⟩
    cheap := fun t ht _ x hx => e.fine (Plate.Sharp.disk nodeN_le t ht x hx)
    reg := cash.reg
    inside := fun _ hq hn => ⟨hq.1, Shelf.k (cash.inside hq hn).2⟩
    project := fun _ ht x _ => congrFun (cash.representation _ ht) ((Plate.play nodeN).y (_, x))
    evolution := cash.evolution
    start := by
      rw [show (L.desk cargoE).launch = _ from e.onset, seed_vertical]
      exact cash.launch
    end_bound := by rw [pier]; exact e.withdraw }

end E
end Launch

end

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
