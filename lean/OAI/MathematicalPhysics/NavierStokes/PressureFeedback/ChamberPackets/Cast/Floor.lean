module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.MomentumColumns
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cast

open Hyperfinite hiding Ang
open Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence
open BufferedCylinder (Day Hall)
open Material (Farm)
open LaunchLabels (Address)
open FinalInsertion FinalInsertion.Gallery FinalInsertion.Nominal
open Cargo (PacketField fee)
open VX VX.Theater
open LayerGeneration
open Real (exp)

section
variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [Material.Farm] [Address] [Marker]

inductive Leg where
  | localAt (n : ℕ)
  | station

def Leg.no : Leg → ℕ
  | .localAt n => n
  | .station => nodeV

/-- Time band including virtual launch. -/
def Leg.slot : Leg → Set 𝓡
  | .localAt i => stint i
  | .station => FinalInsertion.span

def Leg.view : Leg → Picture → PacketField
  | .localAt i, f => (f.player i).Y
  | .station, f => f.Y

abbrev Leg.Y [Nominal] (a : Leg) := a.view picture

inductive Show where
  | short
  | long

def Show.leg (m : Show) (i : ℕ) : Leg :=
  match m with
  | .short => .localAt i
  | .long => if i < nodeV then .localAt i else .station

def Show.duty : Show → Set 𝓡
  | .long => univ
  | .short => LaunchDepth.Track.toGate t2 nodeV

abbrev Show.session (m : Show) := LaunchDepth.Track.screen t2 0 ∩ m.duty
/-- The portion used in the actual chronology (with collars). -/
abbrev Show.cut (m : Show) (i : ℕ) := VV.route.patch 0 i ∩ m.duty

def Show.last [VX.Theater] [Relay.Helm] : Show → 𝓡
  | .long => scene.g.stop
  | .short => scene.pivot

variable [FinalInsertion.Stage]

abbrev seats (I : Set 𝓡) : Set Pt := I ×ˢ arena ×ˢ univ

/-- At fixed phase offset. -/
def seat {X : Type} (β : FinalInsertion.Ang) (f : Pt → X) (z : Stage) : X :=
  watch f (z.1, z.2, β)

def unseat {X : Type} (f : FinalInsertion.Ang → Stage → X) (z : Pt) : X :=
  f (z.2.2 - Stage.reed.phase z.2.1) (z.1, z.2.1)

abbrev cap (b : ℝ) := Relay.Deck.cap b (p.B 880)

/-- Wave on a leg: rough rates in all variables and probe tame. -/
structure Wave (I : Set 𝓡) (f : Pt → 𝓡) : Prop where
  reg : RegularOn f (seats I)
  rate : ∃ b C, ∀ z ∈ seats I, JetBound (cap b) f z C
  period : ∀ i, ∀ z ∈ seats I, f (z + (0, 0, Pi.single i 1)) = f z
  tune : ∀ z ∈ seats I, StdBandR (Relay.Deck.cycle f z)
  quiet : ∀ t ∈ I, ∀ x ∈ arena \ angle, ∀ θ η, f (t, x, θ) = f (t, x, η)

def Band (I : Set 𝓡) (f : PacketField) : Prop :=
  ∀ i, Wave I (fun z => f z i)

/-! ## Static laws -/

class Floor : Prop where
  stage : OpenRep arena
  seats : OpenRep workspace
  box : OpenRep FinalInsertion.active
  ink : OpenRep FinalInsertion.ink
  stalls : MovingDomain.Inset arena FinalInsertion.ink
  room : workspace ⊆ arena
  inner : FinalInsertion.active ⊆ workspace
  bright : FinalInsertion.ink ⊆ FinalInsertion.active
  holo : angle ⊆ lanes
  zone : IsOpen (arena \ angle)
  phase : Regular Stage.reed.phase
  jet {x} : x ∈ arena →
    JetBound Master.window Stage.reed.phase x (fee 836)

variable [Nominal] [FinalInsertion.Room] [Gates]

/-- Nominal label curl on a seat. -/
abbrev flux := Gallery.flux picture.potential

def sing (ψ : Shape) : PacketField := fun z => ψ z.2 • asymptoticUnitVec 2

def Leg.Watch (a : Leg) : Prop := a.no ≤ nodeV

/-- Must pay rough season rates. -/
def Leg.prime (a : Leg) : Prop := nodeF ≤ a.no

/-- Charges on nominal placements and letters. -/
class Flood : Prop where
  position (a : Leg) : a.Watch → a.prime → Band a.slot a.Y
  launch {ψ} : Script ψ → ∀ I, Band I (sing ψ)

/-- For repricing the position plots first on oversized caps. -/
def oversized (b : ℝ) : Set Pt :=
  {z | ‖z.1‖ ≤ fee 400 * exp (-b) ∧
    ‖z.2.1‖ ≤ (VR.κ 0.981)⁻¹ ∧ ‖z.2.1 2‖ ≤ (fee 875)⁻¹ ∧
    ∀ i, ‖z.2.2 i‖ ≤ fee 400 * exp (-Relay.Deck.angleRate i)}

/-- The winding pieces, before the final schedule. -/
class Runway : Prop where
  timed : VV.route.OK encoreW 1
  fat (a : Leg) :
    ∀ᶠ b in atTop, JetThick (seats a.slot) (oversized b)

abbrev σ [Handoff] := VV.shift Handoff.bias

/-- First-pass station relabel (before sealing). -/
class Turn [Handoff] : Prop where
  reg : RegularOn σ arena
  stays : MapsTo σ arena arena
  here : EqOn σ id FinalInsertion.active
  lift {z : Pt} : z.2.1 ∈ arena → ∀ b,
    PositiveOrderJetBound (cap b) (fun q => (q.1, σ q.2.1, q.2.2)) z (cap b)
  replay (β) {z} : z ∈ (LaunchDepth.Track.shortBand t2) nodeV ×ˢ arena →
    seat β picture.Y z = seat β (.localAt nodeV : Leg).Y (z.1, σ z.2)

/-- Joined positions in the final release. -/
class Release [Inventory] [Return.Baseline] : Prop where
  station (β) : MovingDomain.Move (FinalInsertion.span ×ˢ arena) (seat β picture.Y)
  safe (a : Leg) : a.Watch → ∀ z ∈ seats a.slot, Repinning.Safe z.1 (a.Y z)
  take (m : Show) {i} : i ≤ nodeV → ∀ β,
    EqOn (sleeve β) (seat β (m.leg i).Y) (m.cut i ×ˢ FinalInsertion.active)

/-- Calendar through the movie. Section statements are literal everywhere. -/
class Onscreen [Inventory] [Theater] [Relay.Helm] : Prop where
  W : scene.g.W = workspace
  active : scene.active = FinalInsertion.active
  lanes : scene.g.lanes = lanes
  phase : scene.g.phase = Stage.reed.phase
  actual (β) : seat β scene.actual.Y = sleeve β
  virtual : scene.virtual.Y = picture.Y
  frame (β) : seat β scene.actual.F = MovingDomain.frame (sleeve β)
  leaf (β) : seat β scene.virtual.F = MovingDomain.frame (seat β picture.Y)
  flux (β x) : scene.actual.η (x, Stage.reed.phase x + β) = Cast.flux β x

/-! ## Engagement -/

/-- A displacement script (one vector per leg). -/
abbrev Roles := ℕ → PacketField

/-- Charges on the displacement and letter. Charged even on very
early legs (but not their rates). -/
def Show.ticket : Show → ℝ
  | .short => fee 900 ^ (-0.499 : ℝ)
  | .long => fee 854

def pull (a : Leg) (h : Vec) : PacketField :=
  fun z => h (z.1, a.Y z)

/-- Play in all the pieces, on their own bookings.
Variation incident is `h` through all placements. -/
structure Runs (m : Show) (ψ : Shape) (D : Roles) (h : Vec) : Prop where
  letter : Letter ψ
  cheap (x) : ‖ψ x‖ ≤ m.ticket
  price {i} : i ≤ nodeV → ∀ z ∈ seats (m.leg i).slot, ‖D i z‖ ≤ m.ticket
  spun {i} : i ≤ nodeV → ∀ β,
    Spun (m.leg i).slot arena ink (t2.start i) (atPhase ψ β) (flux β)
      (seat β (m.leg i).Y) (seat β (D i)) h
  tracks {i} : i ≤ nodeV → nodeF ≤ i → Band (m.leg i).slot (D i)
  air {i} : i ≤ nodeV → Band (m.leg i).slot (pull (m.leg i) h)
  silent : EqOn h 0 (Show.short.session ×ˢ univ)
  match_leg {i} : i < nodeV → ∀ t, ‖t - t2.gate (i + 1)‖ < Cadence.collar →
    ∀ x ∈ ink, ∀ θ, D i (t, x, θ) = D (i + 1) (t, x, θ)

/-- Actuator roles. -/
class Parts : Prop where
  act {f} : Pulse f → ∃ D, Runs .short (spark f) D 0

open ReturnCalibration Coupon

/-- Momentum in labels (assembled seat by seat). -/
def castLeg (m : Show) (ψ : Shape) (D : Roles) (i : ℕ) : PacketField :=
  unseat fun β => spool (atPhase ψ β) (flux β) (seat β (m.leg i).Y) (seat β (D i))

/-- Self-induced velocity on one seat. -/
def castBeam (m : Show) (ψ : Shape) (D : Roles) (i : ℕ) (β : FinalInsertion.Ang) : Vec :=
  beam arena (seat β (m.leg i).Y) (seat β (castLeg m ψ D i))

section
variable [Coupon]

def line (c : Code) : Vec := Function.uncurry (bid c).incident

/-- All coupons. The derivative of source is read exactly by the piece's beam. -/
class Patrons [Surveys] : Prop where
  cold {t} : t ≤ t2.launch → forecast t = 0 ∧ ∀ c, estimate c t = 0
  take (c) : ∃ D, Runs .long (letter c) D (line c) ∧
    ∀ i, i ≤ nodeV → ∀ t ∈ Show.long.cut i,
      estimate c t = SupplementaryPaths.light₂ 0 t • MovingDomain.freeze
        (castBeam .long (letter c) D i 0) t
end

def pulledBeam (m : Show) (ψ : Shape) (D : Roles) (i : ℕ) : PacketField :=
  unseat fun β => castBeam m ψ D i β ∘ MovingDomain.along (seat β (m.leg i).Y)

end

section
variable [p : Params]
wvariable HarmonicTransfer.FarApart FinalInsertion.Zoned
  YardLaws WindingPlacement.ArcOK Issued Master.Law

theorem floor : Floor where
  stage := YardLaws.region _
  seats := YardLaws.region _
  box := (YardLaws.region _).inter
    ((WindingPlacement.ArcOK.lanes_open _).union (WindingPlacement.ArcOK.lanes_open _))
  ink := Zoned.ink.op
  stalls := by
    obtain ⟨L, h, k, g⟩ := YardLaws.margin (show (7.2 : ℝ) < 8 by tfast) (by tfast)
    exact ⟨L, h, inter_subset_left.trans k, g⟩
  room := yard_mono (by tfast)
  inner := inter_subset_left.trans (yard_mono (by tfast))
  bright := Zoned.in_active
  holo := Zoned.inset
  zone := (YardLaws.region _).isOpen.sdiff (margin_closed Zoned.angle)
  phase := (Master.Law.works _ Issued.ready).reg
  jet hx := (Master.Law.works _ Issued.ready).jet
    ((YardLaws.bands.bounded _ (yard_band (by tfast) hx)).trans (by tfast))

end

section
wvariable Onscreen Floor

theorem inside : scene.active ⊆ arena :=
  Onscreen.active.subset.trans (Floor.inner.trans Floor.room)

theorem hall : scene.g.W ⊆ arena :=
  Onscreen.W.subset.trans Floor.room

end

theorem late {r : ℝ} (hr : 0 < r) : ∀ᶠ b in atTop, exp (-b) < r :=
  Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)

theorem tiny (K : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ b in atTop, K * exp (-b) < r :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K).eventually
    (gt_mem_nhds (by rwa [mul_zero]))

section
wvariable GridOK Routes Calendar HarmonicTransfer.FarApart YardLaws

theorem runway : Runway where
  timed := SupplementaryPaths.Roll.ok₂ GridOK.v.lt.le
  fat a := by
    filter_upwards [tiny (fee 400) (show 0 < Cadence.collar from Real.exp_pos _),
      tiny (fee 400) Ports.horizon_pos] with b hb hk
    intro z hz v hv s hs
    let w := z + s • v
    have e : ‖w.1 - z.1‖ ≤ fee 400 * exp (-b) := by
      change ‖_ + s • v.1 - z.1‖ ≤ _
      rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans hv.1
    refine ⟨?_, YardLaws.stable hz.2.1 ?_, trivial⟩
    · have h := hz.1
      cases a with
      | localAt i =>
        rw [Leg.slot, stint] at h ⊢
        split_ifs at h ⊢ <;> exact mem_thicken_of_close h (e.trans_lt hb)
      | station =>
        refine ⟨Ports.of_near_mem_hours h.1 ?_
          ((e.trans_lt hk).trans_le (Ports.horizon_le_reach _)),
          mem_thicken_of_close h.2 (e.trans_lt hb)⟩
        exact le_trans (by norm_num) (Calendar.two.margin GridOK.v.lt.le h.2).le
    · change ‖_ + s • v.2.1 - z.2.1‖ ≤ _
      rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans (hv.2.1.trans (by tfast))

end

theorem floorStep :
    WStep (GridOK Routes Calendar FinalInsertion.Zoned YardLaws
      WindingPlacement.ArcOK Issued Master.Law HarmonicTransfer.FarApart)
      (Floor : Runway) := by
  filter_upwards with p
  intros
  exact ⟨floor, runway⟩

/-! ### Booking geometry -/
section
open SupplementaryPaths SupplementaryPaths.Roll
open Runway

section
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable {i : ℕ}

theorem Leg.connected (a : Leg) : a.slot.OrdConnected := by
  cases a with
  | localAt i =>
    rw [Leg.slot, stint]; split
    · exact LaunchDepth.Track.ord_pairBand t2 i
    · exact LaunchDepth.Track.ord_shortBand t2 i
  | station => exact LaunchDepth.Track.ord_screen t2 _

theorem Leg.open_slot (a : Leg) : OpenRep a.slot := by
  cases a with
  | localAt i =>
    rw [Leg.slot, stint]; split
    · exact LaunchDepth.Track.open_pairBand t2 i
    · exact LaunchDepth.Track.open_shortBand t2 i
  | station => exact LaunchDepth.Track.open_screen t2 _

namespace Show
variable (m : Show)

section
omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]

theorem leg_of_lt (hi : i < nodeV) : m.leg i = .localAt i := by
  cases m <;> simp [leg, hi]

theorem station : long.leg nodeV = .station := by simp [leg]

theorem no (hi : i ≤ nodeV) : (m.leg i).no = i := by
  rcases hi.lt_or_eq with h | rfl
  · rw [m.leg_of_lt h]; rfl
  · cases m
    · rfl
    · rw [station]; rfl

theorem watch (hi : i ≤ nodeV) : (m.leg i).Watch := (m.no hi).trans_le hi

theorem prime (hi : i ≤ nodeV) (h : nodeF ≤ i) : (m.leg i).prime :=
  h.trans_eq (m.no hi).symm

end

theorem piece (hi : i ≤ nodeV) :
    (long.leg i).slot = VV.route.piece i := by
  rcases hi.lt_or_eq with h | rfl
  · rw [long.leg_of_lt h, Leg.slot, stint, ite_eq_left h, Roll.leg h]
  · rw [station, VV.route.station]
    rfl

theorem duty_open : OpenRep m.duty := by
  cases m
  · exact LaunchDepth.Track.open_toGate t2 _
  · exact OpenRep.univ

theorem session_open : OpenRep m.session :=
  (LaunchDepth.Track.open_screen t2 _).inter m.duty_open

theorem last_slot : (short.leg nodeV).slot = (LaunchDepth.Track.shortBand t2) nodeV :=
  ite_eq_right (lt_irrefl _)

theorem cut_open (i) : OpenRep (m.cut i) :=
  (VV.route.open_patch 0 i).inter m.duty_open

wvariable Runway

theorem cut_subset (hi : i ≤ nodeV) : m.cut i ⊆ m.session :=
  fun _ h => ⟨timed.patch_screen i.zero_le hi h.1, h.2⟩

theorem slot (hi : i ≤ nodeV) : (m.leg i).slot = VV.route.piece i ∩ m.duty := by
  cases m with
  | long => rw [piece hi, duty, inter_univ]
  | short =>
    rw [duty]
    rcases hi.lt_or_eq with h | rfl
    · rw [← piece hi, long.leg_of_lt h, short.leg_of_lt h, Leg.slot, stint, ite_eq_left h]
      refine (inter_eq_left.mpr ?_).symm
      rw [timed.route.pair (h.trans_le timed.le)]
      exact inter_subset_right.trans (timed.route.to_mono h timed.le)
    · rw [last_slot, VV.route.station]
      rw [LaunchDepth.Track.screen, inter_assoc, ← timed.route.short timed.le,
        inter_eq_right.mpr (timed.season.short timed.le)]

theorem in_slot (hi : i ≤ nodeV) : m.cut i ⊆ (m.leg i).slot := by
  rw [m.slot hi]
  exact inter_subset_inter_left _ patch_piece

theorem through (hi : i ≤ nodeV) : (LaunchDepth.Track.shortBand t2) i ⊆ (m.leg i).slot := by
  rw [m.slot hi]
  refine subset_inter (timed.short_piece hi) ?_
  cases m with
  | long => exact subset_univ _
  | short =>
    rw [timed.route.short (timed.le_m hi)]
    exact inter_subset_right.trans (timed.route.to_mono hi timed.le)

theorem start (hi : i ≤ nodeV) : t2.start i ∈ (m.leg i).slot :=
  m.through hi (subset_thicken (Real.exp_pos _) (left_mem_Icc.mpr
    (timed.laws.start_lt (timed.le_m hi)).le))

theorem session_cover {t} (ht : t ∈ m.session) :
    ∃ i, i ≤ nodeV ∧ t ∈ m.cut i := by
  obtain ⟨i, _, hi, k⟩ := timed.cover (Nat.zero_le _) ht.1
  exact ⟨i, hi, k, ht.2⟩

theorem cover_from (hi : i ≤ nodeV) {t}
    (ht : t ∈ (Ports.hours ∩ (LaunchDepth.Track.suffixBand t2) i) ∩ m.duty) :
    ∃ j, i ≤ j ∧ j ≤ nodeV ∧ t ∈ m.cut j := by
  obtain ⟨j, a, b, c⟩ := timed.cover hi ⟨ht.1.1, timed.enter le_rfl hi ht.1.2⟩
  exact ⟨j, a, b, OK.next_patch a ht.1.2 c, ht.2⟩

theorem both (hi : i < nodeV) {t} (ht : ‖t - t2.gate (i + 1)‖ < Cadence.collar) :
    t ∈ m.cut i ∩ m.cut (i + 1) := by
  have a := (timed.route.gate_overlap _ _).mpr ht
  have d : t ∈ m.duty := by
    cases m
    · exact timed.route.to_mono hi timed.le a.1
    · trivial
  exact ⟨⟨mem_patch ((Roll.leg hi).symm.subset (timed.collar_leg hi ht))
        (timed.route.suffix_anti (Nat.le_succ _) (timed.le_m hi) a.2), d⟩,
    mem_patch (timed.short_piece hi (timed.collar_short hi ht)) a.2, d⟩

end Show
end

/-! ### Theater -/

open Relay.Helm

theorem sea_inside [Scale] {S : Set 𝓡} (op : IsOpen S) (ord : S.OrdConnected)
    {w : Relay.Watch} (ha : w.start ∈ S) (hb : w.stop ∈ S) :
    ∀ᶠ b in atTop, w.sea b ⊆ S := by
  obtain ⟨r, hr, l⟩ := Metric.isOpen_iff.mp op _ ha
  obtain ⟨s, hs, u⟩ := Metric.isOpen_iff.mp op _ hb
  filter_upwards [late hr, late hs] with b e f
  intro t ht
  change t ∈ thicken (exp (-b)) (Icc w.start w.stop) at ht
  rcases le_total t w.start with h | h
  · apply l; rw [Metric.mem_ball, dist_eq_norm]; exact (thicken_close_left ht h).trans e
  rcases le_total w.stop t with k | k
  · apply u; rw [Metric.mem_ball, dist_eq_norm]; exact (thicken_close_right ht k).trans f
  exact ord.out ha hb ⟨h, k⟩

theorem span_subset [Scale] {w : Relay.Watch} {U} (h : ∀ᶠ b in atTop, w.sea b ⊆ U) :
    w.span ⊆ U :=
  let ⟨_, h'⟩ := h.exists; (w.span_subset_sea _).trans h'

section
wvariable View.Scene GridOK

theorem Show.warm (m : Show) : View.S.I ⊆ m.session := by
  refine subset_inter stove_show ?_
  cases m
  · exact stove_V
  · exact subset_univ _

theorem Show.collar (m : Show) : View.S.Collar (· ⊆ m.session) := by
  obtain ⟨l, r, hl, hr, sub⟩ := widen_Icc m.session_open.isOpen
    ((View.Scene.s.trans_lt launch_lt_F).trans_eq View.Scene.f.symm).le m.warm
  exact ⟨l, r, Icc_subset_Ioo hl hr, sub⟩

end

namespace Show

section
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

abbrev eve (m : Show) (i : ℕ) :=
  Ports.hours ∩ (LaunchDepth.Track.suffixBand t2) i ∩ m.duty

theorem on (m : Show) {t} (h : t ≤ t2.gate nodeV) : t ∈ m.duty := by
  cases m
  · exact subset_thicken (Real.exp_pos _) h
  · trivial

wvariable Runway

theorem end_cut (m : Show) : m.eve nodeV ⊆ m.cut nodeV := by
  intro t ht
  obtain ⟨i, l, u, g⟩ := m.cover_from le_rfl ht
  rwa [le_antisymm l u]

end

variable [p : Params]
wvariable GridOK Matinee Fitted
variable (m : Show)

theorem done : t2.gate nodeV ≤ m.last ∧ m.last ≤ PressureLaw.finish ∧ m.last ∈ m.duty := by
  cases m
  · rw [last, show scene.pivot = _ from Matinee.pivot]
    exact ⟨le_rfl, V_lt_last.le, short.on le_rfl⟩
  · rw [last, show scene.g.stop = _ from Fitted.stop]
    exact ⟨V_lt_last.le, le_rfl, trivial⟩

theorem end_eve {i} (k : t2.gate i ≤ t2.gate nodeV) : m.last ∈ m.eve i :=
  ⟨⟨(all_show ⟨(launch_lt_F.trans F_lt_V).le.trans m.done.1, m.done.2.1⟩).1,
    subset_thicken (Real.exp_pos _) (k.trans m.done.1)⟩, m.done.2.2⟩

theorem eve_sea {i} (k : t2.gate i ≤ t2.gate nodeV) {t} (ht : t ∈ m.eve i) :
    ∀ᶠ b in atTop, (scene.stage t m.last).sea b ⊆ m.eve i := by
  refine sea_inside
    ((Ports.hours_open.inter
      (LaunchDepth.Track.open_suffixBand t2 _).isOpen).inter m.duty_open.isOpen)
    ((Ports.hours_ord.inter (LaunchDepth.Track.ord_suffixBand t2 _)).inter ?_) ht (m.end_eve k)
  cases m
  · exact LaunchDepth.Track.ord_toGate t2 _
  · exact ordConnected_univ

theorem era :
    scene.enter ≤ m.last ∧ ∀ᶠ b in atTop, (scene.stage scene.enter m.last).sea b ⊆ m.eve nodeF := by
  rw [show scene.enter = _ from Matinee.enter]
  exact ⟨F_lt_V.le.trans m.done.1, m.eve_sea F_lt_V.le
    ⟨⟨(all_show ⟨launch_lt_F.le, F_lt_V.le.trans V_lt_last.le⟩).1,
      subset_thicken (Real.exp_pos _) le_rfl⟩, m.on F_lt_V.le⟩⟩

wvariable Runway

theorem final_sea :
    ∀ᶠ b in atTop, (scene.stage scene.g.start m.last).sea b ⊆ (m.leg nodeV).slot := by
  rw [show scene.g.start = _ from Fitted.start]
  exact sea_inside (Leg.open_slot _).isOpen (Leg.connected _) (m.start le_rfl)
    (m.in_slot le_rfl (m.end_cut (m.end_eve le_rfl)))

wvariable HarmonicTransfer.FarApart

theorem overlap : ∀ᶠ b in atTop, (scene.stage scene.meet m.last).sea b ⊆ m.eve nodeV := by
  refine m.eve_sea le_rfl ?_
  have meet : scene.meet = t2.gate nodeV - cpowN (-p.S 209) := by
    rw [← Matinee.pivot]
    exact Matinee.meet
  have j : ‖scene.meet - t2.gate nodeV‖ < Cadence.collar := by
    rw [meet, sub_right_comm, sub_self, zero_sub, norm_neg, norm_cpowN]
    tfast
  exact ⟨⟨timed.season.short timed.le (timed.collar_short le_rfl j), _, le_rfl, j⟩,
    m.on (meet.trans_le (sub_le_self _ (cpowN_pos _).le))⟩

theorem overlap_cut : ∀ᶠ b in atTop, (scene.stage scene.meet m.last).sea b ⊆ m.cut nodeV :=
  m.overlap.mono fun _ h => h.trans m.end_cut

end Show

section
wvariable GridOK Matinee Fitted

theorem stageSpan : scene.showtime.span ⊆ Icc t2.launch PressureLaw.finish :=
  Icc_subset_Icc (launch_lt_F.trans_eq Matinee.enter.symm).le Fitted.stop.le

theorem air : scene.showtime.span ⊆ Guard.dSpan :=
  stageSpan.trans (Icc_subset_Icc_left
    (le_trans (by unfold Guard.dStart; norm_num) GridOK.launch₂.le))

theorem stageScreen : scene.showtime.span ⊆ (LaunchDepth.Track.screen t2) 0 :=
  stageSpan.trans all_show

wvariable HarmonicTransfer.FarApart

theorem stageLit {t} (ht : t ∈ scene.showtime.span) : SupplementaryPaths.light₂ 0 t = 1 :=
  SupplementaryPaths.lighting₂.full_suffix GridOK.timed₂ GridOK.f.pos GridOK.f.lt.le
    (span_subset Show.long.era.2 ht).1.2

end

end

end PressureFeedback.ChamberPackets.Cast

end

end OAI.MathematicalPhysics.NavierStokes
