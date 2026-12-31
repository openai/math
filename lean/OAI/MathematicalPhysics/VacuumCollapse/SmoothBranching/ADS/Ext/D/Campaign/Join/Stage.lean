module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderWalls

/-!
# Vocabulary at the stage for the chamber exit

We work directly in the single-step scenario for the final optical joins
(ADS `dann`). Here we establish some basic names, marker geometry,
scanner cone and deck bookkeeping, and elementary plate accounting.

For reuse in these joins:
* `fare` for price arithmetic;
* `depths [hints]` for order reasoning with the characteristic region depths
  and margins (also accepts halos);
* `zone` for the joining neighborhood (as distinct from the larger-scale
  project's `Plate.Zone`, a region we leave alone).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Doors XPay XShape

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

abbrev today := nowTicket.slip
abbrev aheadDay := nextTicket.slip
abbrev layout := nowTicket.hall
abbrev dial := today.nextDial
abbrev plans := nowTicket.filmIssue

theorem pair_days : today.SendsTo aheadDay :=
  Calendar.sendsTo Calendar.today

theorem scale_days : aheadDay.x = today.f :=
  pair_days.x

theorem menu_days : today.page.Next aheadDay.page :=
  Desk.menu_next 0

theorem prices_days : aheadDay.dialPrices = today.nextDialPrices :=
  today.dialPrices_step _ pair_days.age_ne_zero pair_days.page pair_days.old pair_days.x

theorem dial_days : aheadDay.dial = dial :=
  congrArg Dial.atPrices prices_days

scoped macro &"fare" : tactic =>
  `(tactic|
    (xshape [today.x, aheadDay.x, today.page, aheadDay.page]
     xpay today.pos [scale_days, menu_days]))

example :
    today.nextDialPrices.W < aheadDay.x * db today.page ∧
    0 < nextTicket.slip.year.P 2 ∧
    0 < nowTicket.slip.year.P 2 := by fare

theorem margin [FrontTheory] : layout.Margin today.X today.x :=
  FrontTheory.conditions.margin Calendar.today

theorem regular [Warden.Entry] : layout.ann.Regular today.x :=
  Warden.Entry.budget.regular.mono Warden.Entry.budget.stipend_le

/-! ## The tested cone

Use a halo-open cone: it suffices for the cone we want at the end of
the chamber solve, and it freely tolerates the little shifts during
canonical carries.
-/

open Plate

structure Scan (z : Pt K) : Prop where
  unit : z ∈ sphere
  hit : ∃ r : ℝ, r < 1 ∧ layout.Cone (layout.eta + K.real r / today.X) z.1 z.2

namespace Scan

variable {z : Pt K}

theorem band (h : Scan z) : z ∈ Plate.band := sphere_subset_band h.unit

theorem rot (h : Scan z) (θ : K) : Scan (Plate.rot θ z) := by
  obtain ⟨r, hr, g⟩ := h.hit
  refine ⟨rot_mem_sphere θ h.unit, r, hr, (layout.cone_rot θ _ _ (ktx 0 z.2)).mpr ?_⟩
  change layout.Cone _ z.1 (ksp _)
  rwa [ksp_ktx]

variable [FrontTheory]

theorem cone (h : Scan z) : layout.Cone (layout.eta + 1 / today.X) z.1 z.2 := by
  obtain ⟨r, hr, g⟩ := h.hit
  have l : K.real r ≤ 1 := (K.real_strictMono hr).le.trans_eq (map_one _)
  exact ⟨g.1, g.2.trans (add_le_add le_rfl (div_le_div_of_nonneg_right l margin.X_pos.le))⟩

theorem move (h : Scan z) (hr : ExactPrice 0 (Hall.radius z.1)) {w : ℝ} (hw : 2*today.x ≤ w)
    {z' : Pt K} (hz : z' ∈ sphere ∩ disc w z) :
    Scan z' := by
  obtain ⟨r, lt, g⟩ := h.hit
  obtain ⟨s, e, e'⟩ := exists_between lt
  refine ⟨hz.1, s, e', ?_⟩
  have width (a : ℝ) : layout.eta + K.real a / today.X =
      layout.coneWidth today.X (2 - K.real a) := by
    rw [Hall.coneWidth, sub_sub_cancel]; rfl
  rw [width] at g ⊢
  refine margin.cone_move (sub_lt_sub_left (K.real_strictMono e) _) ?_ g hr h.band
    (hz.2.fst.mono hw) (hz.2.snd.mono hw)
  rw [sub_sub_sub_cancel_left, ← map_sub]
  exact (ExactPrice.real (sub_ne_zero.mpr e.ne')).low

end Scan

/-! ## Period conventions

For the cheap stage we must preserve the full lattice associated
to this stage's inherited and slow frequencies. We keep
the resulting final-time subgroup throughout this stage; we describe
it here unconcerned with any particular splitting into time and axial generators.
-/

abbrev group : Credit.Lattice := ⟨today.time.inherited, today.time.slow, layout.mz⟩

abbrev early := Beat .entered today.time layout.mz

abbrev late := Beat .merged today.time layout.mz

section
variable {a : Sky} {v v' t θ : K}

theorem jump_beat (j : group.Jump v v' t θ) :
    early ![t, θ, v' - v] :=
  ⟨j.axial, j.round⟩

theorem early_jump (h : early a) (b : Sky) :
    group.Jump (b 2) ((a+b) 2) (a 0) (a 1) := by
  refine ⟨?_, h.spin⟩
  rw [Pi.add_apply, add_sub_cancel_right]
  exact h.round

theorem late_jump (refine : Cadence.Refine today.time layout.mz .entered .merged)
    (h : late a) (u) : group.Jump u u (a 0) (a 1) := by
  refine ⟨?_, h.spin⟩
  rw [sub_self, ← h.round.1]
  exact (refine.back h).round

theorem periods_like {f} (h : Periods layout today f) (j : group.Jump v v' t θ) :
    Like t θ (f v) (f v') := by
  intro z hz
  have e := h.round _ _ j.round v (rot_mem_slit θ hz)
  rwa [add_sub_cancel, h.spin v θ j.axial z hz] at e

theorem currency_alike {w P} (h : Currency w layout today P)
    (j : group.Jump v v' t θ) : Alike t θ (P v) (P v') :=
  ⟨periods_like h.mix_periods j, periods_like h.graph_periods j⟩

theorem gross_push {w V r g} (h : Warden.Gross w layout today.time V r g)
    (j : group.Jump v v' t θ) : Peel.Pushes t θ (g v) (g v') := by
  intro X
  rw [Rotate.Iso.pos_az_eq, Rotate.Iso.azMat_eq_rotM]
  have e := h.time j.round v (AxK.rot θ X)
  rwa [add_sub_cancel, h.axial j.axial v X] at e

theorem gross_deck {w V r g} (h : Warden.Gross w layout today.time V r g) :
    Prism.Deck group g :=
  fun {_ _ _ _} => gross_push h

end

def Recurrent (P : Plate K) : Prop :=
  ∀ a, late a → Alike (a 0) (a 1) P P

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] in
private theorem turn_zero (x : K) : Turn x 0 := by simp [Turn]

theorem Recurrent.time {P} (h : Recurrent P) :
    Time today.time.merged P.S ∧ Time today.time.merged P.H := by
  have p {t} (e : Turn today.time.merged t) : Alike t 0 P P :=
    h ![t, 0, 0] ⟨turn_zero _, rfl, e⟩
  exact ⟨fun t e z hz => by rw [← rigid_shift, (p e).mix z hz],
    fun t e z hz => by rw [← rigid_shift, (p e).graph z hz]⟩

theorem Recurrent.spin {P} (h : Recurrent P) :
    Spin layout.mz P.S ∧ Spin layout.mz P.H := by
  have p {θ} (e : Turn layout.mz θ) : Alike 0 θ P P :=
    h ![0, θ, 0] ⟨e, rfl, turn_zero _⟩
  exact ⟨fun θ e z hz => by rw [← rigid_rot, (p e).mix z hz],
    fun θ e z hz => by rw [← rigid_rot, (p e).graph z hz]⟩

/-! ## Physical scales of the joining neighborhoods -/

abbrev Wfee := today.nextDialPrices.W
abbrev Ofee := 2 * today.nextDialPrices.δ
/-- Basic room width. -/
abbrev breeze := today.x * c 90
/-- Room width for the narrow-depth thresholds as well. -/
abbrev draft := 2.15 * today.nextDialPrices.δ

theorem posW : 0 < dial.W := mon_pos Wfee
theorem exactW : ExactPrice Wfee dial.W := ExactPrice.mon _

theorem posΔ : 0 < dial.Δ := mon_pos _
theorem exactΔ : ExactPrice today.nextDialPrices.Δ dial.Δ := ExactPrice.mon _

theorem posO : 0 < dial.Odiam := sq_pos_of_pos (mon_pos _)
theorem exactO : ExactPrice Ofee dial.Odiam := by
  rw [Dial.Odiam, sq, Ofee, two_mul]
  exact (ExactPrice.mon _).mul (ExactPrice.mon _)

theorem posL : 0 < dial.Ldiam := mul_pos (by norm_num) posO

private theorem small_W : 10^30 * dial.W < dial.Hdiam := by
  have t : (10:ℝ)^30 < ↑(c 42) / 2 := by fare
  exact mul_lt_mul_of_pos_right (by simpa [map_ofNat] using K.real_strictMono t) posW

theorem posH : 0 < dial.Hdiam := by doors [posW, small_W]

theorem exactH : ExactPrice Wfee dial.Hdiam := by
  unfold Dial.Hdiam; zprice [exactW]
theorem exactL : ExactPrice Ofee dial.Ldiam := by
  unfold Dial.Ldiam; zprice [exactO]

section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

private theorem less {q} {x y : K} (pos : 0 < y) (lo : Low q y)
    (hi : High q x) : x < y :=
  (le_abs_self _).trans_lt ((hi.abs_lt lo).trans_eq (abs_of_pos pos))

private theorem gl_low {q} {x} (h : T.Glide.Pos q x) : Low q x := by
  zprice [h.pos, h.inv]

end

theorem lengths :
    0 < dial.Ldiam ∧
    dial.Ldiam ≤ 1e-14 * dial.Odiam ∧
    1e-14 * dial.Odiam ≤ dial.Ldiam ∧
    10^30 * dial.Odiam < dial.W ∧
    10^30 * dial.W < dial.Hdiam :=
  ⟨posL, le_rfl, le_rfl, less posW exactW.low
    ((show Price Ofee (10^30 * dial.Odiam) from by zprice [exactO]).high (by fare)), small_W⟩

scoped macro &"depths" " [" ts:term,* "]" : tactic => do
  let a : Array Lean.Term := #[← `(lengths)] ++ ts.getElems
  `(tactic| doors! [$a,*])

abbrev Region := Set (KV 4)
abbrev level := layout.level
abbrev ap := dial.Admit layout.ann

variable {X Y : KV 4} {j k : K}

theorem admits (h : ap j X) (l : k ≤ j) : ap k X :=
  h.mono posΔ.le l

theorem excludes (h : ¬ ap j X) (l : j ≤ k) : ¬ ap k X :=
  fun g => h (admits g l)

abbrev shoal : Region := {X | Fuzzy |level X| (10 * dial.Hdiam)}
abbrev zone : Region := {X | Fuzzy |level X| (2.5 * dial.Hdiam)}

theorem zone_shoal (h : X ∈ zone) : X ∈ shoal := by depths [h]

section
variable [Warden.Entry]

private theorem quiet_bound : 10^8 * dial.Hdiam < layout.ann.a * layout.ann.quiet / 2 := by
  apply less (half_pos (mul_pos regular.a.pos regular.quiet.pos))
    (q := today.x + today.x)
  · zprice [gl_low regular.a, gl_low regular.quiet]
  · exact (show Price Wfee _ from by zprice [exactH]).high (by fare)

theorem shoal_tube (h : X ∈ shoal) : X ∈ layout.ann.tube :=
  Door.tube regular (le_trans (by depths [h]) quiet_bound.le)

theorem zone_tube (h : X ∈ zone) : X ∈ layout.ann.tube :=
  shoal_tube (zone_shoal h)

/-- Moving without disturbing the chamber boundaries, above small
depth `δ` (which depends on whether we need to resolve the narrow depths). -/
structure Through (δ : K) (X Y : KV 4) : Prop where
  lower {d} : Fuzzy δ d → Fuzzy d (level X) → Fuzzy d (level Y)
  upper {d} : Fuzzy δ d → Fuzzy (level X) d → Fuzzy (level Y) d
  inside : X ∈ zone → Y ∈ zone
  same {j : K} : X ∈ zone → (ap j Y ↔ ap j X)

private theorem high_zone (h : Y ∈ disc breeze X) (z : X ∈ zone) : Y ∈ zone :=
  (show Fuzzy _ _ from z).perturb (p := Wfee) (by zprice [exactH])
    ((Door.high_level regular (h.mono (by fare))).of_abs_le (abs_abs_sub_abs_le_abs_sub ..))

private theorem high_ap (h : Y ∈ disc breeze X) (z : Y ∈ zone) (a : ap j X) : ap j Y :=
  a.perturb regular (by fare) posΔ.le exactΔ.low (h.mono (by fare)) (zone_tube z)

private theorem high_through {p q : ℝ} {δ : K} (pos : 0 < δ) (l : Low p δ)
    (hb : breeze ≤ q) (e : p + today.x ≤ q) (h : Y ∈ disc q X) :
    Through δ X Y :=
  let k := Door.high_level regular (h.mono e)
  ⟨fun ok g => g.perturb_right (ok.low pos.le l) k,
   fun ok g => g.perturb (ok.low pos.le l) k,
   high_zone (h.mono hb), fun z =>
    ⟨high_ap (show High breeze (X - Y) from by simpa only [neg_sub] using (h.mono hb).neg) z,
      high_ap (h.mono hb) (high_zone (h.mono hb) z)⟩⟩

abbrev PassW := Through (1e-21 * dial.W)
abbrev PassL := Through (1e-21 * dial.Ldiam)

theorem passW (h : Y ∈ disc breeze X) : PassW X Y :=
  high_through (p := Wfee) (by depths []) (by zprice [exactW]) le_rfl (by fare) h

theorem passL (h : Y ∈ disc draft X) : PassL X Y :=
  high_through (p := Ofee) (by depths []) (by zprice [exactL]) (by fare) (by fare) h

theorem zone_wide : Avg.Wide breeze zone := fun _ z _ h => (passW h).inside z

abbrev turn (t θ : K) := (Rotate.Iso.az t θ).pos

theorem level_turn (t θ : K) (X) : level (turn t θ X) = level X := by
  unfold turn level Hall.level T.Glide.Ann.level
  rw [Rotate.Iso.pos_az_eq, regular.pitch_time, regular.pitch_rot]

theorem through_turn (δ t θ : K) : Through δ X (turn t θ X) := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun h => ?_, fun _ => ?_⟩
  · rwa [level_turn]
  · rwa [level_turn]
  · change Fuzzy |level _| _
    rwa [level_turn]
  · unfold turn ap
    rw [Rotate.Iso.pos_az_eq, Dial.admit_shift regular]

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] [Warden.Entry] in
theorem turn_zero_eq (θ) : turn 0 θ X = AxK.rot θ X := by
  simp [turn, Rotate.Iso.pos_az_eq, AxK.shiftT]

theorem through_rot (δ θ) : Through δ X (AxK.rot θ X) :=
  turn_zero_eq θ ▸ through_turn δ 0 θ

/-! ## Some regions in physical space -/

abbrev domain := Bat.belt plans (1e-19 * dial.Ldiam)
abbrev main : Region := {X | X ∈ domain ∧ ap 550 X}
abbrev side : Region := {X | X ∈ domain ∧ ¬ ap 580 X}
abbrev dark : Region := {X | X ∈ domain ∧ ¬ ap 390 X}

/-- Slightly enlarged splice depth range. -/
abbrev shelf : Region := {X | Fuzzy (3e-6 * dial.W) (level X) ∧
    Fuzzy (level X) (1e-5 * dial.W)}

/-- Where the cheap plate is guaranteed to fit, at least at the coupon price. -/
abbrev active : Region := Bat.belt plans (1.68e-6 * dial.W)

/-- Outer region, with access to the earnings even far out. -/
abbrev far : Region := {X | Fuzzy (50 * dial.W) (level X)}

end

theorem domain_pos (h : X ∈ domain) : 0 < level X := by depths [h]

theorem domain_zone (h : X ∈ domain) : X ∈ zone := by
  change Fuzzy |level X| _
  rw [abs_of_pos (domain_pos h)]
  depths [h]

theorem shelf_active : shelf ⊆ active := fun _ h => by depths [h]
theorem active_domain : active ⊆ domain := fun _ h => by depths [h]

theorem shelf_domain : shelf ⊆ domain := shelf_active.trans active_domain

theorem Through.mono {δ η} (h : Through δ X Y) (l : Fuzzy δ η) : Through η X Y :=
  ⟨fun ok => h.lower (l.trans ok), fun ok => h.upper (l.trans ok), h.inside, fun z => h.same z⟩

theorem Through.coarse (h : PassL X Y) : PassW X Y :=
  h.mono (by depths [])

theorem Through.shelf (h : PassW X Y) (z : X ∈ shelf) : Y ∈ shelf :=
  ⟨h.lower (by depths []) z.1, h.upper (by depths []) z.2⟩

theorem Through.active (h : PassW X Y) (z : X ∈ active) : Y ∈ active :=
  ⟨h.lower (by depths []) z.1, h.upper (by depths []) z.2⟩

theorem Through.far (h : PassW X Y) (z : X ∈ far) : Y ∈ far :=
  h.lower (by depths []) z

theorem Through.domain (h : PassL X Y) (z : X ∈ domain) : Y ∈ domain :=
  ⟨h.lower (by depths []) z.1, h.upper (by depths []) z.2⟩

theorem Through.main (h : PassL X Y) (z : X ∈ main) : Y ∈ main :=
  ⟨h.domain z.1, (h.same (domain_zone z.1)).mpr z.2⟩

theorem Through.side (h : PassL X Y) (z : X ∈ side) : Y ∈ side :=
  ⟨h.domain z.1, mt (h.same (domain_zone z.1)).mp z.2⟩

/-! ## Depth taps -/

section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

structure Tap (w : ℝ) (f : KV 4 → K) : Prop extends UniformZ w f where
  range (X : KV 4) : f X ∈ Set.Icc 0 1
  steady (t θ : K) (X : KV 4) : f (turn t θ X) = f X

variable {w v : ℝ} {f g : KV 4 → K}

theorem Tap.price (h : Tap w f) (X) : Price 0 (f X) :=
  Price.one.of_abs_le (by rw [abs_of_nonneg (h.range X).1, abs_one]; exact (h.range X).2)

theorem Tap.tint (h : Tap w f) : Tint w f :=
  ⟨h.toUniformZ, h.price⟩

theorem Tap.mono (h : Tap w f) (l : w ≤ v) : Tap v f :=
  ⟨(h.tint.mono l).toUniformZ, h.range, h.steady⟩

theorem Tap.mul (h : Tap w f) (k : Tap w g) : Tap w (f * g) where
  toUniformZ := (h.tint.mul k.tint).toUniformZ
  range X := ⟨mul_nonneg (h.range X).1 (k.range X).1,
    (mul_le_of_le_one_left (k.range X).1 (h.range X).2).trans (k.range X).2⟩
  steady t θ X := by simp only [Pi.mul_apply, h.steady, k.steady]

theorem Tap.compl (h : Tap w f) : Tap w (1 - f) where
  lifts := .sub (.const 1) h.lifts
  hol X := .sub (.const 1) (h.hol X)
  range X := ⟨sub_nonneg.mpr (h.range X).2, sub_le_self _ (h.range X).1⟩
  steady t θ X := by simp only [Pi.sub_apply, Pi.one_apply, h.steady]

end

def tap (α β : K) (x : KV 4) : K :=
  K.smoothTransition ((level x - α) / (β - α))

variable {α β : K}

theorem tap_zero (l : α < β) (h : level X ≤ α) : tap α β X = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr l).le)

theorem tap_one (l : α < β) (h : β ≤ level X) : tap α β X = 1 :=
  K.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr l)).mpr (sub_le_sub_right h _))

section
variable [Warden.Entry]

private theorem small_limit {x : K} (l : |x| ≤ dial.Hdiam) :
    |x| ≤ layout.ann.a * layout.ann.wide / 2 := by
  refine l.trans ((show dial.Hdiam ≤ _ from le_trans (by depths []) quiet_bound.le).trans ?_)
  gcongr
  · exact regular.a.pos.le
  · doors [regular.quiet_small, regular.near_small, regular.quiet.pos]

variable [Warden.RepairTheory]

private theorem tap_bound {p : ℝ} (hp : 0 ≤ p) (a : |α| ≤ dial.Hdiam)
    (b : |β| ≤ dial.Hdiam) (low : Low p α) (gap : ¬ Fuzzy β α) :
    Tap (2*today.x+p) (tap α β) where
  range _ := ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  steady _ _ _ := by simp only [tap, level_turn]
  toUniformZ := by
    have d : Low p (β - α) := fun h => gap ((Fuzzy.refl _).perturb low h)
    exact Warden.RepairTheory.ramp regular (small_limit a) (by
      rw [add_sub_cancel]
      exact small_limit b) hp d.inv

private theorem tap_small {p w : ℝ} {z : K} (hp : 0 ≤ p) (hw : 2*today.x+p ≤ w)
    (pos : 0 < z) (low : Low p z)
    (ok : z ≤ α ∧ ¬ Fuzzy β α ∧ β ≤ dial.Hdiam) : Tap w (tap α β) := by
  refine (tap_bound hp ?_ ?_ ?_ ok.2.1).mono hw
  · rw [abs_of_pos (by doors [ok, pos])]
    doors [ok]
  · rw [abs_of_pos (by doors [ok, pos])]
    exact ok.2.2
  · exact (Fuzzy.of_le ok.1).low pos.le low

theorem tapW (ok : 1e-21 * dial.W ≤ α ∧ ¬ Fuzzy β α ∧ β ≤ dial.Hdiam) :
    Tap breeze (tap α β) :=
  tap_small (p := Wfee) (by fare) (by fare) (by depths []) (by zprice [exactW]) ok

theorem tapL (ok : 1e-21 * dial.Ldiam ≤ α ∧ ¬ Fuzzy β α ∧ β ≤ dial.Hdiam) :
    Tap draft (tap α β) :=
  tap_small (p := Ofee) (by fare) (by fare) (by depths []) (by zprice [exactL]) ok

end

/-- Forward splice, level in four to eight parts per million of `W`. -/
def rise := tap (4.25e-6 * dial.W) (7.75e-6 * dial.W)

/-- Same switch, but staying on original data well off the splice. -/
def wet := 1 - (1 - rise) * tap (-dial.W) (-(0.5 * dial.W))

theorem rise_zero (h : Fuzzy (level X) (4e-6 * dial.W)) : rise X = 0 :=
  tap_zero (by depths []) (by depths [h])
theorem rise_one (h : Fuzzy (8e-6 * dial.W) (level X)) : rise X = 1 :=
  tap_one (by depths []) (by depths [h])

theorem wet_pos (h : 0 ≤ level X) : wet X = rise X := by
  change 1 - (1 - rise X) * _ = _
  rw [tap_one, mul_one, sub_sub_cancel]
  · exact neg_lt_neg (by depths [])
  · exact (neg_nonpos.mpr (by depths [])).trans h

theorem wet_support (ne : wet X ≠ 1) : Fuzzy |level X| dial.W := by
  rcases le_total (-dial.W) (level X) with l|l
  · rcases le_total (level X) dial.W with r|r
    · exact Fuzzy.of_le (abs_le.mpr ⟨l, r⟩)
    · exact (ne ((wet_pos (by depths [r])).trans (rise_one (by depths [r])))).elim
  · refine (ne ?_).elim
    change 1 - (1 - rise X) * _ = _
    rw [tap_zero (neg_lt_neg (by depths [])) l, mul_zero, sub_zero]

theorem wet_live (ne : wet X ≠ 1) : X ∈ zone := by depths [wet_support ne]

/-- Switch supported where side data are available, even if not axial
all the way down. -/
def bottom := tap (3e-20 * dial.Ldiam) (8e-20 * dial.Ldiam)

theorem bottom_zero (h : Fuzzy (level X) (2e-20 * dial.Ldiam)) : bottom X = 0 :=
  tap_zero (by depths []) (by depths [h])

theorem bottom_one (h : Fuzzy (1e-19 * dial.Ldiam) (level X)) : bottom X = 1 :=
  tap_one (by depths []) (by depths [h])

/-- For the tuning source, leave room within the shelf. -/
def porch :=
  tap (3.25e-6 * dial.W) (3.75e-6 * dial.W) *
  (1 - tap (8.25e-6 * dial.W) (9.75e-6 * dial.W))

theorem porch_one (l : Fuzzy (4e-6 * dial.W) (level X))
    (r : Fuzzy (level X) (8e-6 * dial.W)) : porch X = 1 := by
  simp only [porch, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rw [tap_one, tap_zero, sub_zero, mul_one] <;> depths [l, r]

theorem porch_support (h : porch X ≠ 0) : X ∈ shelf := by
  simp only [porch, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at h
  constructor <;> by_contra j <;> apply h
  · rw [tap_zero, zero_mul] <;> depths [j]
  · rw [tap_one (α := 8.25e-6 * dial.W), sub_self, mul_zero] <;> depths [j]

section
variable [Warden.Entry] [Warden.RepairTheory]

theorem rise_tap : Tap breeze rise :=
  tapW (by depths [])

theorem wet_tap : Tap breeze wet := by
  have k : Tap (2*today.x + Wfee) (tap (-dial.W) (-(0.5 * dial.W))) := by
    apply tap_bound
    · fare
    · rw [abs_neg, abs_of_pos posW]
      depths []
    · rw [abs_neg, abs_of_pos (by depths [])]
      depths []
    · exact exactW.low.neg
    · rw [Fuzzy.neg_iff]
      depths []
  exact (rise_tap.compl.mul (k.mono (by fare))).compl

theorem bottom_tap : Tap draft bottom :=
  tapL (by depths [])

theorem porch_tap : Tap breeze porch :=
  (tapW (by depths [])).mul (tapW (by depths [])).compl

end

/-! ## Meridional neighborhood -/

section
variable [Warden.Entry]

theorem shoal_quiet (h : X ∈ shoal) : layout.ann.Quiet (layout.ann.pitch X) :=
  Door.quiet regular (show |level X| ≤ _ from le_trans (by depths [h]) quiet_bound.le)

theorem zone_quiet (h : X ∈ zone) : layout.ann.Quiet (layout.ann.pitch X) :=
  shoal_quiet (zone_shoal h)

theorem shoal_cyl (h : X ∈ shoal) :
    4 ≤ X 1 ^ 2 + X 2 ^ 2 ∧ X 1 ^ 2 + X 2 ^ 2 ≤ 10 := by
  have r := abs_lt.mp (regular.locus (shoal_tube h)).1
  rw [← K.sq_sqrt (show 0 ≤ X 1 ^ 2 + X 2 ^ 2 by positivity)]
  change 4 ≤ AxK.cylrad X ^ 2 ∧ AxK.cylrad X ^ 2 ≤ 10
  constructor <;> nlinarith

theorem zone_cyl (h : X ∈ zone) :
    4 ≤ X 1 ^ 2 + X 2 ^ 2 ∧ X 1 ^ 2 + X 2 ^ 2 ≤ 10 :=
  shoal_cyl (zone_shoal h)

theorem shoal_radius (h : X ∈ shoal) : 2 ≤ Hall.radius X ∧ Hall.radius X ≤ 4 := by
  have e : Hall.radius X ^ 2 = X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
    calc
      _ = (Hall.spatialPart X ⬝ᵥ Hall.spatialPart X) :=
        K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
      _ = _ := by simp only [sq, dotProduct, Fin.sum_univ_three]; rfl
  have k := shoal_cyl h
  have r := abs_lt.mp (regular.locus (shoal_tube h)).2
  have sn : 0 ≤ Hall.radius X := K.sqrt_nonneg _
  constructor <;> nlinarith

theorem zone_radius (h : X ∈ zone) : 2 ≤ Hall.radius X ∧ Hall.radius X ≤ 4 :=
  shoal_radius (zone_shoal h)

theorem zone_exact (h : X ∈ zone) : ExactPrice 0 (Hall.radius X) := by
  have e : |Hall.radius X| = Hall.radius X := abs_of_nonneg (K.sqrt_nonneg _)
  exact ⟨(Price.ofNat 4).of_abs_le (by rw [e]; exact (zone_radius h).2.trans (le_abs_self _)),
    ExactPrice.one.low.of_abs_le (by rw [e, abs_one]; exact le_trans (by norm_num) (zone_radius h).1)⟩

theorem shoal_reef [T.Fill.Entry] (h : X ∈ shoal) :
    |layout.R X - 0.005| ≤ 0.00001 :=
  T.Fill.Entry.holds.reef X (regular.quiet_near (shoal_quiet h))

theorem zone_reef [T.Fill.Entry] (h : X ∈ zone) :
    |layout.R X - 0.005| ≤ 0.00001 :=
  shoal_reef (zone_shoal h)

end

theorem hem_high (h : X ∈ zone) :
    |level X| < 10000 * hem today.X := by
  change |level X| < 10000 * (mon (-today.x) ^ 10)⁻¹
  refine lt_trans (show |level X| < 10 * dial.Hdiam from by depths [h])
    (less (q := 10 * today.x) ?_ ?_ ?_)
  · have := mon_pos (-today.x)
    positivity
  · zprice []
  · exact (show Price Wfee _ from by zprice [exactH]).high (by fare)

section
variable [Cast] [Hand] [NomNext] [TrayBed] [Warden.Next]

/-- Common reference for reading all Hamiltonians. -/
abbrev ground := NomNext.g

theorem ground_cart (v) (h : X ∈ zone) : ground v X = layout.ann.gCart X :=
  Warden.Next.near v X (hem_high h).le

theorem ground_paid :
    Warden.Paid (today.x * c 98) layout today.time Scenario.venue (5 - today.X⁻¹) ground :=
  Warden.Next.paid

theorem ground_deck : Prism.Deck group ground :=
  gross_deck ground_paid.toGross

open scoped Matrix

variable [Warden.Entry]

theorem ground_rot (v v' θ) (h : X ∈ zone) :
    ground v' (turn 0 θ X) = Rotate.Iso.azMat θ * ground v X * (Rotate.Iso.azMat θ)ᵀ := by
  rw [ground_cart v' ((through_turn 0 _ _).inside h),
    ground_cart v h, turn_zero_eq, Rotate.Iso.azMat_eq_rotM]
  exact (regular.toric (zone_tube h)).axial _

end

/-! ## Plate accounting

Through the joins we only need an *actual* plate at the chosen instant
(v = 0); the slow phase family is needed inside the tuning construction.
The plate is valid and recurrent at merged periods. We keep any changes
within a window. Thus we can freely bookkeep (e.g.) the unchanging exterior
values and the confinement of the plate's generator. In the joining
neighborhood the plate is always shallow (very small generator) and its
static graph always axially symmetric.
-/

abbrev cost := Candle.finish plans
abbrev wage := today.f * today.page.v 231

structure Stored (P : Plate K) : Prop where
  valid : Valid cost P
  repeatable : Recurrent P
  small {z} : z ∈ band → z.1 ∈ zone → Price wage (P.S z)
  axial {z} : z ∈ slit → z.1 ∈ zone → AxialAt P.H z

/-- Over this set the mixed generator and static graph are unchanged. -/
def Fixed (U : Region) (P Q : Plate K) : Prop :=
  ∀ z ∈ slit, z.1 ∈ U → P.S z = Q.S z ∧ P.H z = Q.H z

abbrev window : Region :=
  {X | Fuzzy |level X| (20 * dial.W)}

theorem window_zone : window ⊆ zone :=
  fun _ h => by depths [h]

theorem far_out (h : X ∈ far) : X ∉ window :=
  show ¬ Fuzzy |level X| _ from by depths [h, le_abs_self (level X)]

theorem wet_out (h : X ∉ window) : wet X = 1 := by
  by_contra j
  exact h (by depths [wet_support j])

variable {P Q R : Plate K} {U V : Region}

section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

theorem Fixed.trans (a : Fixed U P Q) (b : Fixed U Q R) : Fixed U P R :=
  fun z hz x => ⟨(a z hz x).1.trans (b z hz x).1, (a z hz x).2.trans (b z hz x).2⟩

theorem Fixed.mono (a : Fixed U P Q) (l : V ⊆ U) : Fixed V P Q :=
  fun z hz x => a z hz (l x)

end

theorem Fixed.paid (a : Fixed windowᶜ P Q) (p : Stored P) (q : Stored Q) :
    Paid wage (P.S - Q.S) := by
  intro z hz
  by_cases g : z.1 ∈ window
  · exact (p.small hz (window_zone g)).sub (q.small hz (window_zone g))
  · rw [Pi.sub_apply, (a z (band_subset_slit hz) g).1, sub_self]
    exact Price.zero

theorem zone_clear (h : X ∈ zone) : ¬ Zone layout today.X X := by
  intro g
  exact (hem_high h).not_ge <|
    le_trans (show _ ≤ 10^9 * hem today.X from by
      have e : 0 < hem today.X := inv_pos.mpr (pow_pos (mon_pos _) _)
      doors [e])
      (le_trans g.2.1 (le_abs_self _))

theorem zone_low [T.Fill.Entry] [Warden.Entry] (h : X ∈ zone) :
    layout.R X < 85/1000 ∧ layout.R X ≤ seam aheadDay.X := by
  have e := (abs_le.mp (zone_reef h)).2
  constructor
  · linarith only [e]
  · exact le_add_of_le_of_nonneg (by linarith only [e])
      (div_nonneg (by norm_num) (mon_pos _).le)

theorem short_X : today.X⁻¹ < 1 :=
  less zero_lt_one ExactPrice.one.low
    ((ExactPrice.mon (-today.x)).inv.price.high (by fare))

theorem radius_fake : 4 < 5 - today.X⁻¹ := by linarith only [short_X]

private theorem still : 4 ≤ radius today.X := by
  unfold radius
  linarith only [short_X]

def AxisRecord (Q : Plate K) : Prop :=
  ∀ z ∈ slit, layout.R z.1 ≤ seam aheadDay.X →
    ¬ Zone layout today.X z.1 → AxialAt Q.H z

variable [Warden.Entry]

theorem AxisRecord.zone [T.Fill.Entry] (h : AxisRecord Q) {z}
    (hz : z ∈ slit) (x : z.1 ∈ zone) : AxialAt Q.H z :=
  h z hz (zone_low x).2 (zone_clear x)

theorem Fixed.confined (a : Fixed windowᶜ P Q) (k : Confined today.X Q.S) :
    Confined today.X P.S := by
  intro z hz high
  rw [(a z hz (fun l => high.not_ge <| (zone_radius (window_zone l)).2.trans still)).1]
  exact k z hz high

private theorem zone_rot (θ) (z : Pt K) :
    (rot θ z).1 ∈ zone ↔ z.1 ∈ zone := by
  change Fuzzy |level (AxK.rot θ _)| _ ↔ _
  rw [← turn_zero_eq, level_turn]
  rfl

theorem Fixed.axisRecord (a : Fixed windowᶜ P Q) (k : AxisRecord Q) (p : Stored P) :
    AxisRecord P := by
  intro z hz low wo
  by_cases x : z.1 ∈ zone
  · exact p.axial hz x
  intro θ
  rw [(a z hz (fun l => x (window_zone l))).2,
    (a _ (rot_mem_slit θ hz) (fun l => x ((zone_rot θ z).mp (window_zone l)))).2]
  exact k z hz low wo θ

theorem window_wide : Avg.Wide breeze window := by
  intro X h Y e
  exact (show Fuzzy _ _ from h).perturb (p := Wfee) (by zprice [exactW])
    ((Door.high_level regular (e.mono (by fare))).of_abs_le (abs_abs_sub_abs_le_abs_sub ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
