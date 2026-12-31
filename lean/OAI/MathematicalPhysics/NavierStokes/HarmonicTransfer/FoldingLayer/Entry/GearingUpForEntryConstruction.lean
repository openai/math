module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.CoordinatesOnCover
public import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Band
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Normed.Operator.Prod


open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

/-!
## Standing coordinates and estimates at node zero

`world` maps eigenplane $(u, v)$ to the physical meridian in $(r, z)$
coordinates. It respects deck symmetry. Above cutoff, this gives good
coordinates (modulo deck), with prescribed area density.

Sharp estimates here are insensitive to polylog losses.
-/

variable [Scale]

/-- Radius to radial area. -/
def area (y : Plane) : Plane := (y.1 ^ 2 / 2, y.2)

theorem regular_area : Regular area := by unfold area; fun_prop (disch := simp)

theorem jac_area (y) : jac area y = y.1 := by
  have h (v) : HasRegularDerivAlongAt y v area (y.1 * v.1, v.2) := by
    unfold area
    jets
    congr 1
    ring
  rw [jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ, (h _).eqn, (h _).eqn]
  simp [wedge]

/-! ### Standing hypotheses

For the entry construction. -/

class Setting where
  film : Band
  route : Route
  σ : ℝ

export Setting (film route σ)

section
variable [Setting]

class Tour : Prop where
  good : route.Good
  σ_low : scalePowerNorm (-0.001) ≤ σ
  σ_lt : σ < 1

class Rich [Params] [MovingLoop] [MovingLoop.Wind] : Prop where
  good : film.Good
  σ_high : film.budget ≤ σ

/-- Node-0 area density. -/
def density := route.J * route.lam 0

/-- Rate K of the frame. -/
def fee [Params] := route.rate (ps 1) 0

/-- Node-0 clearance score. -/
def mark (x : Plane) := route.score 0 (xy x)

/-- The placed eigenplane. -/
def world (x : Plane) : Plane :=
  let p := route.Y 0 (xy x)
  (Polar.rad p.1, p.2)

variable [Tour]

theorem base_node : route.At 0 := Tour.good.node Tour.good.zero_node

@[simp] theorem norm_density : ‖density‖ = 1 := by
  rw [density, norm_mul, base_node.norm_lam, Tour.good.norm_J, mul_one]

theorem density_pos : 0 < density := mul_pos Tour.good.J_pos base_node.lam_pos

theorem norm_fee [Params] : ‖fee‖ = pe 1 := by
  rw [fee, base_node.norm_rate, Tour.good.q_zero, norm_one, one_mul, ps, norm_cpowN]

omit [Setting] [Tour] in
theorem xy_jet (x) : PositiveOrderJetBound (costs 1) xy x (costs 1) :=
  unit_id.clm xy fun _ h => by simpa [costs]

theorem mark_fixed : Fixed mark := by
  intro d x
  rw [mark, Shift.act, map_add, base_node.score_deck _ d.lattice]
  rcases d.sign with h | h
  · rw [h, one_smul]; rfl
  · rw [h, neg_one_smul, map_neg, base_node.score_even]; rfl

theorem mark_regular : Regular mark := base_node.score_regular.after (RegularOn.id.clm xy)

theorem mark_jet (x) : JetBound (costs 1) mark x 1 :=
  (base_node.score_jet _).comp (xy_jet x)

theorem mark_lip (x y) : ‖mark x - mark y‖ ≤ ‖x - y‖ := by
  simpa only [mul_one] using mark_regular.lip_unit (y := x) (x := y) isOpen_univ
    (fun _ _ => trivial) (fun _ _ => mark_jet _)

theorem mark_one {x} : 1 ≤ mark x ↔ route.clear 0 1 (xy x) :=
  base_node.score_iff (by constructor <;> norm_num)

private theorem regular_Y : Regular (fun x => route.Y 0 (xy x)) :=
  base_node.Y_regular.after (RegularOn.id.clm xy)

private theorem jet_Y (x) : JetBound (costs 1) (fun x => route.Y 0 (xy x)) x 1 :=
  (base_node.Y_jet _).comp (xy_jet x)

theorem world_regular : Regular world :=
  (((RegularOn.const _).mul regular_Y.fst).csqrt (fun _ _ =>
    mul_pos zero_lt_two (base_node.area_pos _))).prod regular_Y.snd

private theorem unit_Y (x) : ‖(route.Y 0 (xy x)).1‖ = 1 :=
  le_antisymm (jet_Y x).fst.norm (by
    simpa using norm_mono one_half_pos.le (base_node.Y_right (xy x)).le)

@[simp] theorem world_unit (x) : ‖(world x).1‖ = 1 := by
  dsimp only [world]
  rw [Polar.norm_rad (base_node.area_pos _).le, unit_Y, Real.sqrt_one]

theorem world_jet (x) : JetBound (costs 1) world x 1 := by
  have b := Asymptotic.CJet.rad ((jet_Y x).fst.mono (unit_Y x).ge) (base_node.area_pos _)
  exact (b.prod (jet_Y x).snd).mono (max_le (world_unit x).le le_rfl)

theorem world_lip (x y) : ‖world x - world y‖ ≤ ‖x - y‖ := by
  simpa using world_regular.lip_unit (y := x) (x := y) isOpen_univ (fun _ _ => trivial)
    (fun _ _ => world_jet _)

theorem world_fixed : Fixed world := by
  intro d x
  dsimp only [world, Shift.act]
  rw [map_add, base_node.Y_deck _ d.lattice]
  rcases d.sign with h | h
  · rw [h, one_smul]
  · rw [h, neg_one_smul, map_neg, base_node.Y_even]

theorem world_area (x) : area (world x) = route.Y 0 (xy x) := by
  dsimp only [world, area]
  rw [Polar.sq_rad (base_node.area_pos _).le, mul_div_cancel_left₀ _ two_ne_zero]

theorem world_jac {x} (hx : 1 ≤ mark x) :
    (world x).1 * jac world x = density := by
  have eq : area ∘ world = route.Y 0 ∘ xy := funext world_area
  have e := congrArg (jac · x) eq
  unfold Function.comp at e
  rw [jac_comp regular_area.atPoint.diff world_regular.atPoint.diff, jac_area,
    jac_comp base_node.Y_regular.atPoint.diff xy.differentiableAt, jac_xy,
    base_node.Y_jac (mark_one.mp hx), mul_one] at e
  exact e

theorem world_jac_unit {x} (hx : 1 ≤ mark x) : ‖jac world x‖ = 1 := by
  simpa using congrArg norm (world_jac hx)

theorem bij_world {x} (hx : 1 ≤ mark x) : Function.Bijective (fderiv 𝓡 world x) :=
  bijective_of_jac (norm_ne_zero_iff.mp (by rw [world_jac_unit hx]; simp))

theorem world_inj {x y} (hx : 1 ≤ mark x) (hy : 1 ≤ mark y) (h : world x = world y) :
    ∃ d : Shift, d.act x = y := by
  have e : route.Y 0 (xy y) = route.Y 0 (xy x) := by rw [← world_area, ← world_area, h]
  rcases base_node.Y_inj (mark_one.mp hy) (mark_one.mp hx) e with hn | hn
  · have : Lattice (y - x) := by rwa [Lattice, map_sub]
    exact ⟨.shift this, by simp⟩
  · have : Lattice (y + x) := by rwa [Lattice, map_add]
    exact ⟨Shift.shift this * .refl, by simp [Shift.mul_act, add_left_comm]⟩

theorem world_iso {x} (hx : 1 ≤ mark x) (v) : ‖dirDerivWithin univ v world x‖ = ‖v‖ :=
  iso_of_jac (world_jet x) (world_jac_unit hx) v

theorem world_chord {x y} (hx : 1 ≤ mark x) (h : ‖x - y‖ < 1) :
    ‖world x - world y‖ = ‖x - y‖ :=
  unit_iso world_regular.onSet (fun z _ => world_jet z) (world_iso hx)
    (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]) (Metric.mem_ball_self zero_lt_one)

/-- Deck translates distinct even locally, above cutoff. -/
theorem shift_free {d : Shift} {x} (hx : 1 ≤ mark x) (h : ‖x - d.act x‖ < 1) : d = 1 := by
  have hf : d.act x = x := by
    symm
    simpa [world_fixed d, sub_eq_zero] using (world_chord hx h).symm
  have f : (fun y => world (d.act y)) = world := funext (world_fixed d)
  have e := congrArg (fun g => fderiv 𝓡 g x dx) f
  rw [fderiv_fun_comp x world_regular.atPoint.diff d.reg.atPoint.diff,
    ContinuousLinearMap.comp_apply, d.deriv, hf] at e
  have he := (bij_world hx).1 e
  have hs : d.s = 1 := by simpa [dx] using congrArg Prod.fst he
  exact Shift.ext hs (by simpa [Shift.act, hs] using hf)

end

/-! ### Coordinates along the circuit -/

section

abbrev now (x : 𝓡) := (ChargingGeometry.entry, x)

theorem now_entry (x) : (now x).1 ≤ ChargingGeometry.join := ChargingGeometry.entry_lt_join.le

theorem regular_now : Regular now := (RegularOn.const _).prod RegularOn.id

variable [MovingLoop]

abbrev pre (x : 𝓡) := MovingLoop.Y (now x)

abbrev reach (x : 𝓡) := ‖gg x‖⁻¹

/-- Caps for curve parameter and area. -/
abbrev cap1 (x : 𝓡) : Set 𝓡 := costs (reach x)

abbrev cap2 (x : 𝓡) : Set Plane := cap1 x ×ˢ costs 1

theorem g_pos (x) : 0 < gg x := MovingLoop.g_pos _
theorem g_ne (x) : gg x ≠ 0 := (g_pos x).ne'
theorem g_low (x) : 1 ≤ ‖gg x‖ := MovingLoop.one_le_g _

theorem now_jet (x) : PositiveOrderJetBound (cap1 x) now x (MovingLoop.cap (now x)) :=
  (PositiveOrderJetBound.const _ unit_zero).prod (.refl _ (by simp))

theorem regular_pre : Regular pre := MovingLoop.regular_Y.after regular_now
theorem regular_g : Regular gg := MovingLoop.regular_g.after regular_now

theorem deriv_pre (x) : deriv pre x = gg x • MovingLoop.tangent (now x) := by
  rw [MovingLoop.tangent, smul_inv_smul₀ (g_ne _)]
  have c : HasRegularDerivAlongAt x 1 now (0, 1) :=
    (HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id
  rw [deriv, ← dirDerivWithin_univ]
  exact ((MovingLoop.regular_Y.atPoint.cdat _).comp c).eqn

theorem period_g {k} (hk : k ∈ cInt) : Function.Periodic gg k :=
  periodic_cInt_one regular_g.ni (fun x => by
    simpa only [now, Prod.mk_add_mk, add_zero] using MovingLoop.period_g (now x)) hk

theorem jet_g (x) : JetBound (cap1 x) gg x ‖gg x‖ :=
  (MovingLoop.jet_g (now x)).comp (now_jet x)

variable [Params] [MovingLoop.Wind] [MovingLoop.Room]

theorem g_high (x) : ‖gg x‖ ≤ scalePowerNorm 1.2 := MovingLoop.Room.g_disk (now_entry x)

theorem jet_pre (x) : JetBound (cap1 x) pre x 1 :=
  (MovingLoop.Room.jet_Y _).comp (now_jet x)

theorem radius_unit (x) : ‖MovingLoop.r (now x)‖ = 1 := MovingLoop.Room.r_disk (now_entry x)

end

section
variable [Params]

theorem toll_pos : 0 < toll := cpowN_pos _
theorem toll_ne : toll ≠ 0 := toll_pos.ne'

theorem open_dom (b : Band) : OpenRep b.dom := OpenRep.univ.prod (OpenRep.Ioo _ _)

theorem dom_nhds {b : Band} {x} (hx : x ∈ b.dom) : b.dom ∈ 𝓝 x :=
  (open_dom b).isOpen.mem_nhds hx

variable [Setting] [MovingLoop] [MovingLoop.Wind] [Rich]

theorem length_nonneg : 0 ≤ film.L := Rich.good.L_nonneg

omit [Rich] [MovingLoop.Wind] [MovingLoop] in
theorem interval_sub : Icc 0 film.L ⊆ film.openQ :=
  fun _ h => ⟨(neg_neg_of_pos toll_pos).trans_le h.1,
    h.2.trans_lt (lt_add_of_pos_right _ toll_pos)⟩

theorem zero_q : 0 ∈ film.openQ := interval_sub ⟨le_rfl, length_nonneg⟩

theorem ref_ok : film.OK film.ref := Rich.good.ok

theorem regular_center : Regular film.center :=
  ref_ok.reg_y.comp (RegularOn.id.prod (RegularOn.const 0)) (fun _ _ => ⟨trivial, zero_q⟩)

theorem period_center {k} (hk : k ∈ cInt) : Function.Periodic film.center k :=
  periodic_cInt_one regular_center.ni (fun x => by
    simpa only [Band.center, Prod.mk_add_mk, add_zero] using
      ref_ok.per_y (x, 0) ⟨trivial, zero_q⟩) hk

theorem jet_center (x) : JetBound (cap1 x) film.center x (scalePowerNorm (-0.6)) := Rich.good.jet _

end

/-! ### Conormal atlas

Plane counterpart of the folding frame in three dimensions.
-/

/-- Tangent letter. -/
def along (w : Plane → 𝓡) (x : Plane) : Plane := (1, w x)

section
variable [Setting] [Params]

/-- Cheap directions at entry. -/
def glyphs (w : Plane → 𝓡) : Set (Plane → Plane) :=
  {along w, fun _ => fee⁻¹ • dy}

/-- Global conormality in the meridian (doesn't include periodicity). -/
structure Cheap {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (w : Plane → 𝓡)
    (f : Plane → Y) (a : ℝ) : Prop where
  reg : Regular f
  co (x) : CoAt (glyphs w) f x a

/-- Smooth invariant line field with conormal estimates. -/
structure Wash (w : Plane → 𝓡) : Prop where
  fixed : Fixed w
  cheap : Cheap w w 1
  vertical : Cheap w (dirDerivWithin univ dy w) 1

end

/-! ### Milestones in the geometry -/

/-- Lift of the displaced circuit to the folding plane. -/
class Canal where
  /-- Arguments: circuit parameter and area offset *relative to center*. -/
  Z : Plane → Plane

export Canal (Z)

def banks : Set Plane := {x | ‖x.2‖ < 1}

def thin [MovingLoop] : Set Plane := {x | ‖x.2‖ < reach x.1}

theorem banks_open : OpenRep banks := by
  have e : banks = Prod.snd ⁻¹' Metric.ball 0 1 := by ext; simp [banks]
  exact e.symm ▸ (OpenRep.ball ..).preimage NearlyInternalOn.id.snd

theorem banks_nhds {x} (hx : x ∈ banks) : banks ∈ 𝓝 x := banks_open.isOpen.mem_nhds hx

theorem banks_zero (x) : (x, 0) ∈ banks := by simp [banks]

theorem thin_banks [MovingLoop] : thin ⊆ banks :=
  fun _ hp => lt_of_lt_of_le hp (inv_le_one_of_one_le₀ (g_low _))

section
variable [Canal]

def keel (x : 𝓡) : Plane := Z (x, 0)

section
variable [Setting] [MovingLoop] [MovingLoop.Wind]

def surface (p : Plane) : Plane := here p.1 (film.center p.1 + p.2)

/-- Properties of the canal: Z immerses the (two-sided) area-offset strip
into the good region and projects in space to our actual area charts
around the moved circuit. Local collars of width reach are also embedded in
the quotient, modulo circuit periods; the center curves are transverse to vertical
and isolated from other deck copies (`align`). -/
class Dug : Prop where
  reg : RegularOn Z banks
  jet {p} (hp : p ∈ banks) : PositiveOrderJetBound (cap2 p.1) Z p (costs 1)
  place {p} (hp : p ∈ banks) : world (Z p) = surface p
  high {p} (hp : p ∈ banks) : 90 ≤ mark (Z p)
  jac {p} (hp : p ∈ banks) : jac Z p = -gg p.1 / density
  period {k} (hk : k ∈ cInt) :
    ∃ l, Lattice l ∧ ∀ p ∈ banks, Z (p + (k, 0)) = Z p + l
  speed (x) : ‖(deriv keel x).1‖ = ‖gg x‖
  align {x y} {d : Shift} (h : ‖keel x - d.act (keel y)‖ < reach x) :
    ∀ z, ∃ z', d.act (keel z) = keel z'
  same {p q} {d : Shift} (hp : p ∈ thin) (hq : q ∈ thin) (h : Z p = d.act (Z q)) :
    d.s = 1 ∧ ∃ k ∈ cInt, p = q + (k, 0)

end

/-- Center graph and baseline line field. -/
class Stripe where
  trace : 𝓡 → 𝓡
  baseline : Plane → 𝓡

export Stripe (trace baseline)

class Striped [Setting] [Params] [MovingLoop] [Stripe] : Prop where
  inj : Function.Injective keel
  keel (x) : (keel x).2 = trace (keel x).1
  reg : Regular trace
  jet (u) : PositiveOrderJetBound (costs 1) trace u (costs 1)
  wash : Wash baseline
  exact {p} (hp : p ∈ thin) : baseline (Z p) = deriv trace (Z p).1

end

/-! ## Circuit estimates -/

theorem banks_move {p} (hp : p ∈ banks) (k) : p + (k, 0) ∈ banks := by
  simpa [banks] using hp

section
variable [MovingLoop]

theorem zero_cap1 (x) : 0 ∈ cap1 x := by simp [cap1, costs]

theorem inv_cap (x) : (gg x)⁻¹ ∈ cap1 x := by simp [cap1, costs, reach]

theorem horizontal (x) : ((gg x)⁻¹, (0 : 𝓡)) ∈ cap2 x := ⟨inv_cap x, unit_zero⟩

theorem vertical (x) : dy ∈ cap2 x := ⟨zero_cap1 x, show ‖(1 : 𝓡)‖ ≤ 1 by simp⟩

theorem reach_pos (x) : 0 < reach x := by trop [g_low x]
theorem reach_le (x) : reach x ≤ 1 := by trop [g_low x]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace Y Y₀]

theorem banks_lip {f : Plane → Y} (hf : RegularOn f banks) (x)
    (hj : ∀ b, (x, b) ∈ banks → PositiveOrderJetBound (cap2 x) f (x, b) (costs 1))
    {a : 𝓡} (ha : ‖a‖ < 1) : ‖f (x, a) - f (x, 0)‖ ≤ ‖a‖ := by
  have m : MapsTo (fun b => (x, b)) (uIcc 0 a) banks :=
    fun _ h => (dc_norm_step h).trans_lt ha
  have h := (hf.comp ((RegularOn.const _).prod RegularOn.id) m).ni.norm_sub_le'
    (fun _ h => (hasDerivAt_dirDerivWithin_right (hj _ (m h)).reg.diff).hasDerivWithinAt)
    (fun _ h => ((hj _ (m h)).cjet_dirDerivWithin (vertical x)).norm)
  simpa using h

theorem banks_dirDerivWithin {f : Plane → Y} (hf : RegularOn f banks)
    (hj : ∀ {p}, p ∈ banks → PositiveOrderJetBound (cap2 p.1) f p (costs 1))
    {x v} (hv : v ∈ cap2 x) {a : 𝓡} (ha : ‖a‖ < 1) :
    ‖dirDerivWithin univ v f (x, a) - dirDerivWithin univ v f (x, 0)‖ ≤ ‖a‖ :=
  banks_lip (hf.cds_univ banks_open.isOpen [v]) x
    (fun _ h => ((hj h).cjet_dirDerivWithin hv).map) ha

end

section
variable [Setting] [MovingLoop] [MovingLoop.Wind]

theorem Z_height [Canal] [Dug] {p} (hp : p ∈ banks) : ‖Z p - keel p.1‖ ≤ ‖p.2‖ :=
  banks_lip Dug.reg _ (fun _ => Dug.jet) hp

theorem keel_regular [Canal] [Dug] : Regular keel :=
  Dug.reg.comp (RegularOn.id.prod (RegularOn.const _)) (fun _ _ => banks_zero _)

/-- Circuit after movement. -/
def post (x : 𝓡) := surface (x, 0)

variable [Params] [Rich]

theorem move_lip (x y) :
    ‖(post x - post y) - (pre x - pre y)‖ ≤ film.budget * ‖pre x - pre y‖ := by
  rw [sub_sub_sub_comm]
  simp only [post, surface, add_zero]
  exact Rich.good.lip x y

theorem chord_post (x y) : ‖post x - post y‖ = ‖pre x - pre y‖ :=
  um_eq_rel Rich.good.budget.2 (move_lip x y)

end

/-! ## Conormal toolkit -/

theorem cv_dirDerivWithin {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (v) (f : Plane → Y) (p) : cv v f p = dirDerivWithin univ
      (v p) f p := (dirDerivWithin_univ ..).symm

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Conormal span in target vectors along a foreground map. -/
abbrev Spanned (P : Set (X → X)) (F : X → Y) (x : X) :=
  CoSpan P x ((fun w => cv w F) '' P)

theorem spans {P : Set (X → X)} {F : X → Y} {x v} (h : v ∈ P) :
    Spanned P F x (cv v F) := .of_mem ⟨_, h, rfl⟩

theorem co_const (z : 𝓡) {P} {x : X} : CoAt P (fun _ => z) x ‖z‖ :=
  coAt_const le_rfl

theorem co_fst {f : X → Plane} {P p A} (h : CoAt P f p A) :
    CoAt P (fun x => (f x).1) p A :=
  (h.clm (ContinuousLinearMap.fst ..)).mono (by rw [ContinuousLinearMap.norm_fst, one_mul])

theorem co_snd {f : X → Plane} {P p A} (h : CoAt P f p A) :
    CoAt P (fun x => (f x).2) p A :=
  (h.clm (ContinuousLinearMap.snd ..)).mono (by rw [ContinuousLinearMap.norm_snd, one_mul])

end

theorem co_wedge {P p} {f g : Plane → Plane} {A B}
    (hf : CoAt P f p A) (hg : CoAt P g p B) :
    CoAt P (fun x => wedge (f x) (g x)) p (A * B) :=
  (((co_fst hf).mul (co_snd hg)).sub ((co_snd hf).mul (co_fst hg))).mono (max_self _).le

section
variable [Setting] [Params]

theorem along_in (w) : along w ∈ glyphs w := Or.inl rfl

variable [Tour]

theorem fee_low [FarApart] : 1 ≤ ‖fee‖ := by trop [norm_fee]

end

/-! ### Parity bookkeeping and stability under deck action -/

inductive Tint
| even
| odd

def Tint.sign : Tint → Shift → 𝓡
  | .even => fun _ => 1
  | .odd => Shift.s

@[simp] theorem Tint.norm_sign (c : Tint) (d : Shift) : ‖c.sign d‖ = 1 := by
  cases c <;> simp [sign]

@[simp] theorem Tint.sign_one (c : Tint) : c.sign 1 = 1 := by cases c <;> rfl

theorem Tint.sign_mul (c : Tint) (d e : Shift) :
    c.sign (d * e) = c.sign d * c.sign e := by cases c <;> simp [sign]

def Hue {Y : Type} [SMul 𝓡 Y] (c : Tint) (f : Plane → Y) :=
  ∀ (d : Shift) x, f (d.act x) = c.sign d • f x

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f : Plane → Y}

theorem Fixed.hue (h : Fixed f) : Hue .even f := fun d x => (h d x).trans (one_smul _ _).symm
theorem Hue.fixed (h : Hue .even f) : Fixed f := fun d x => (h d x).trans (one_smul _ _)

theorem Signed.hue (h : Signed f) : Hue .odd f := h
theorem Hue.signed (h : Hue .odd f) : Signed f := h

end

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Plane → Y}

variable [ModelVectorSpace Y Y₀]

theorem Hue.dirDerivWithin_act {c} (hf : Hue c f) (hr : Regular f) (v) (d : Shift) (x) :
    dirDerivWithin univ v f (d.act x) = (d.s * c.sign d) • dirDerivWithin univ v f x := by
  have a : HasRegularDerivAlongAt x (d.s • v) d.act v :=
    (d.reg.atPoint.cdat _).of_eq (by
      rw [dirDerivWithin_univ, d.deriv, smul_smul, Shift.mul_s, one_smul])
  rw [← (a.after f hr.atPoint).eqn, funext (hf d), dirDerivWithin_smul_dir,
    ((hr.atPoint.cdat v).const_smul _).eqn, smul_smul]

theorem Fixed.cd (hf : Fixed f) (hr : Regular f) (v) : Signed (dirDerivWithin univ v f) := by
  intro d x
  simpa only [Tint.sign, mul_one] using hf.hue.dirDerivWithin_act hr v d x

theorem Signed.cd (hf : Signed f) (hr : Regular f) (v) : Fixed (dirDerivWithin univ v f) := by
  intro d x
  simpa only [Tint.sign, Shift.mul_s, one_smul] using hf.hue.dirDerivWithin_act hr v d x

variable [Setting] [Params]
variable {w w' : Plane → 𝓡} {p : Plane} {A : ℝ}

theorem Hue.shift_co {c} (hf : Hue c f) (hw : Fixed w)
    (h : CoAt (glyphs w) f p A) (d : Shift) : CoAt (glyphs w) f (d.act p) A := by
  have s : CoSubmersion (glyphs w) (glyphs w) d.act p := by
    refine ⟨d.reg.atPoint, ?_, fun v hv => ?_⟩
    · exact ⟨_, d⁻¹.reg.atPoint, d.inv_act _, Eventually.of_forall (d.act_inv)⟩
    have fixed : Fixed v := by
      rcases hv with rfl | k
      · exact fun e x => Prod.ext rfl (hw e x)
      · rw [mem_singleton_iff.mp k]; exact fun _ _ => rfl
    refine (CoSpan.smul (coAt_const d.norm_s.le) (spans hv)).congr ?_
    filter_upwards with x
    rw [Function.comp_apply, fixed d, cv, d.deriv, smul_smul, Shift.mul_s, one_smul]
  refine CoAt.of_comp ?_ s
  exact (((coAt_const (c.norm_sign d).le).smul h).mono (one_mul _).le).congr
    (Eventually.of_forall (hf d))

theorem co_change (e : w' =ᶠ[𝓝 p] w) (h : CoAt (glyphs w) f p A) :
    CoAt (glyphs w') f p A := by
  refine h.change ?_
  rintro v (rfl | k)
  · exact (.congr (.of_mem (along_in w)) (e.mono (fun _ h => Prod.ext rfl h)))
  · exact .of_mem (Or.inr k)

end

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
