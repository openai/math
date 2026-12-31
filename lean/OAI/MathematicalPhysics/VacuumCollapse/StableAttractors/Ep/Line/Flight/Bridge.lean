module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Geary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelClock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Load -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.LowCoeff

-- internal

/-!
# Positive branch symbols on packet profiles

The equation for branch variables and its reconstruction of wave solutions
(`Sea.wave`). In addition, within this packet class solutions of the wave
are automatically on the branch, even quantitatively: wave residual controls
branch-equation residual (`Sea.recover_vel`, `Sea.recover`).

See EPacket, PLine.

* Phase estimates: use Lens patches at parcel modes, obtaining
  regularity by radial Laurent plotting; `tail_mode` via cancellation
  of the generator against the axis matrix after accounting for frame
  and weight transport.
* Operator identities are modulo `Absent`. The core calculation
  `exchange` intertwines graphs via the symbol equation; `Differential`
  handles terms that recover differential operators.
* `flow_equiv`: after multiplying out its weight, normalized branch
  flow becomes the generator graph. Thus read and lift intertwine
  velocity defect with normalized flow (`note_flow`, `rise_flow`).
* Residual factors (`factor_core`) through the velocity defect by
  the Riccati equation. Thus vanishing defect implies vanishing
  residual. Conversely, actually estimate defect by residual
  (`oppose_controls`), integrating along the longitudinal direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section
noncomputable section

open StableAttractors.Extensions
open scoped Est Price

-- Throughout, allow the common ambient assumptions (epoch classes,
-- goodness, flight film; matrix indices always finite), even in helper lemmas.

set_option linter.unusedSectionVars false
open Packet ER PS Fifth
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Velocity contribution to acceleration. -/
@[expose] def A1_diff [Cur] (b : Birth) (l : LF) (u : CLight) : CLight := fun y =>
  let a := (glass l).wave (b.com y)
  (∑ i, (2 * a.p.d i) • b.pt i.succ u y) +
    (cx (Matrix.of (a.low (some 0)))).mulVec (u y)

/-! ## Phase conventions and transfer -/

/-- A patch for a packet operator. -/
structure Lens (b : ℋ Birth) (t : ℋ ℝ) (P : Patch pScope) : Prop where
  axis : AxisPatch t P
  slope : P.d = z
  mag : K.Mag P.ℓ (b.L t)
  time : Ev (P.z.1 0 = t)

variable [Ladder] [Fact (Source.Good cfg rates)]
  {b : ℋ Birth} {t : ℋ ℝ} {x : ℋ (X 3)} {k : ℋ Net.Key}

-- begin internal

private theorem axis_near (t : ℋ ℝ) (hx : NearPos x) : AxisBox t (X.cons t x) := by
  unfold AxisBox axisEvent
  unfold NearPos pslope at hx
  simp only [← X.cons_sub, sub_self]
  apply Scale.Bd.of_norm
  simp only [X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)]
  dust [hx]

-- end internal

theorem Sail.at_box (hs : Sail b t) (hx : Ev (x ∈ b.parcel.box)) :
    AxisBox t (X.cons t (b.pos t x)) := /-impl-/
  axis_near t (hs.air.near_pos hs.shape hx)

-- begin internal

private theorem Sail.posL (hs : Sail b t) : Ev (0 < b.L t) := by
  evt [hs.shape.pos]
  exact div_pos ‹_› (b.d_positive t)

private theorem Sail.patch (hs : Sail b t) (hx : AxisBox t (X.cons t x))
    {ξ : ℋ (X 3)} (hf : NearFreq b t ξ) :
    ∃ P : Patch pScope, @Eq (ℋ Z4) (@Patch.z _ P) (X.cons t x, ξ) ∧ Lens b t P ∧
      K.Mag P.ℓ (ξ 0) ∧ Ev (ξ 0 < 0) := by
  have hl := hs.air.L_lo hs.shape
  have hu := hs.air.L_hi hs.shape
  obtain ⟨ℓ, hℓ⟩ := hu.modt.mag hl.not_negl
  have hlo := hl.le hℓ.bd
  have hhi := hℓ.lo.le hu
  obtain ⟨hr1, hr2⟩ := Ev.and_iff.mp hf.1
  have hratio : Ev (0 < -ξ 0 / b.L t) := by
    evt [hr1] with hr1
    exact lt_of_lt_of_le (by norm_num) hr1
  have hpos : Ev (0 < -ξ 0) := by
    evt [hs.posL, hratio] with hp hr
    exact (div_pos_iff_of_pos_right hp).mp hr
  have hξ : K.Mag ℓ (ξ 0) := by
    dust +defeq [hr1, hr2, hℓ, hratio,
      show (0 : ℝ) < 0.88 by norm_num, show (0 : ℝ) < 1.12 by norm_num]
  have hneg : Ev (ξ 0 < 0) := by simpa using hpos
  have hlt : Ev (‖ξ.tail‖ < -ξ 0) := by dust [hξ, hpos, hf.2, hlo]
  have hn : Ev (‖ξ‖ = -ξ 0) := by
    evt [hlt, hneg]
    nth_rw 1 [← X.cons_tail ξ]
    rw [X.norm_cons, Real.norm_eq_abs, abs_of_neg ‹_›, max_eq_left (le_of_lt ‹_›)]
  have hm : K.Mag ℓ ξ := by dust [hn, hξ]
  have hc : Cv (‖ξ‖⁻¹ • ξ.tail) 0 := by rw [cv_zero_iff]; dust [hm, hf.2, hlo]
  have hd : AxisDirected ξ := by
    have hf' : Continuous fun u : X 2 => X.cons (-1) u :=
      X.continuous_cons.comp (continuous_const.prodMk continuous_id)
    refine (hc.post hf'.continuousAt).congr_ev ?_
    evt [hn, hneg]
    have he : ‖ξ‖⁻¹ * ξ 0 = -1 := by
      rw [‹‖ξ‖ = _›, inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt ‹_›)]
    rw [← he, X.cons_smul, X.cons_tail]
  let P : Patch pScope := {
    z := (X.cons t x, ξ)
    ℓ := ℓ
    d := z
    pos := by simp only [pScope]; price only
    freq := hm
    lower := by simp only [pScope]; price only [hlo]
    upper := hhi
    nonneg := by price only
    small := by simp only [pScope]; price only }
  have hpa : AxisPatch t P := ⟨by price only, le_rfl, hx, hd⟩
  exact ⟨P, rfl, ⟨hpa, rfl, hℓ, Ev.all rfl⟩, hξ, hneg⟩

private theorem Sail.ray (hs : Sail b t)
    (θ : ℋ (X 2)) (hθ : K.Bd (-0.5*p) θ) :
    NearFreq b t (b.L t • X.cons (-1) θ) := by
  constructor
  · evt [hs.posL] with h
    simp only [Pi.smul_apply, X.cons_zero, smul_eq_mul, mul_neg, mul_one, neg_neg,
      div_self h.ne']
    constructor <;> norm_num
  · simp only [X.tail_smul, X.tail_cons]
    dust [hs.air.L_hi hs.shape, hθ]

-- end internal

/-- A patch even right at the pole. -/
theorem Sail.make (hs : Sail b t) (hx : AxisBox t (X.cons t x)) :
    ∃ P : Patch pScope, @Eq (ℋ (X 4)) P.z.1 (X.cons t x) ∧ Lens b t P := /-impl-/ by
  obtain ⟨P, h, hp, -⟩ := hs.patch hx (hs.ray 0 .zero)
  refine ⟨P, ?_, hp⟩
  rw [h]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- To check applicability of the packet calculus, it suffices to
check symbol and radial plot conditions on Lens patches. -/
theorem Sail.ok (hs : Sail b t)
    {a : ℋ (Z4 → E)} {r : ℝ}
    (h : ∀ P : Patch pScope, Lens b t P →
      K.ASym P.cap r a P.z ∧ K.Plot .laur (fun u => a (P.z.1, u • P.z.2))) :
    FlightOK b t a r := /-impl-/ by
  constructor
  · intro x ξ hx hf
    obtain ⟨P, hz, hp, -⟩ := hs.patch (axis_near t hx) hf
    have ha := (h P hp).1
    rw [hz] at ha
    apply ha.cost
    rintro (i | i)
    · refine Fin.cases ?_ (fun j => ?_) i
      all_goals simp only [Patch.cap, cpCapsT, Sum.elim_inl, hp.slope,
        X.cons_zero, X.cons_succ, pslope]
      all_goals dust [fastT_mag]
    · simp only [Patch.cap, cpCapsT, Sum.elim_inr]
      dust [hp.mag, fastT_mag]
  · intro x hx θ hθ
    refine ⟨1, ?_, ?_⟩
    · evt []; constructor <;> norm_num
    obtain ⟨P, hz, hp, -⟩ := hs.patch (axis_near t hx) (hs.ray θ hθ)
    have ha := (h P hp).2
    rw [hz] at ha
    simpa only [smul_smul, mul_one] using ha

-- begin internal

private theorem laur_power {w : ℝ} (hw : ∃ n : ℤ, w = n/2) :
    K.Plot .laur (fun u => u ^ w) := by
  obtain ⟨n, rfl⟩ := hw
  refine (K.plot_mono (m := .laur) (j := n) (.inl rfl)).congr fun u hu => ?_
  evt [hu.pos] with hu
  simp only [PlotKind.mono, Real.sqrt_eq_rpow, ← Real.rpow_mul_intCast hu.le]
  congr 1
  ring

omit [Fact (Source.Good cfg rates)] in
private theorem ps_small {h : ℋ ℝ} (hh : K.Bd 0 h) : pScope.Small h :=
  hh.mono (by change 0 ≤ 0.82*p; price only)

private theorem arc_id : pScope.ArcSmall (fun u => u) :=
  ⟨K.plot_id _, fun _ => ps_small⟩

private theorem radial_aux (P : Patch pScope) (a : ℋ (ℝ → Z4 → E))
    {w : ℝ} (hw : ∃ n : ℤ, w = n/2)
    (ha : K.Plot .arc (fun u => a u P.z))
    (hd : ∀ u : ℋ ℝ, pScope.Small u⁻¹ → Ev (0 < u) → K.Mag 0 u →
      K.Negl (a (u*u⁻¹) (P.z.1, u • P.z.2) - (u ^ w) • a u⁻¹ P.z)) :
    K.Plot .laur (fun u => a 1 (P.z.1, u • P.z.2)) := by
  have hi : K.Plot .laur (fun u => u⁻¹) := by
    simpa only [Real.rpow_neg_one] using
      (laur_power (w := -1) ⟨-2, by norm_num⟩)
  refine ((laur_power hw).smul (ha.comp hi (fun u hu => by dust [hu.mag]))).congr_negl ?_
  intro u hu
  refine (hd u (ps_small (by dust [hu.mag])) hu.pos hu.mag).neg.congr ?_
  evt [hu.pos] with hu
  rw [mul_inv_cancel₀ hu.ne', neg_sub]

-- end internal

/-- Radial test using regularity of the arc in semiclassical parameter. -/
theorem radial {P : Patch pScope} {G : ℋ Glass} {w : ℝ}
    {a : ℋ (Glass → ℝ → Z4 → E)}
    (ha : pScope.Regular w a) (hg : P.Fits G) (hw : ∃ n : ℤ, w = n/2) :
    K.Plot .laur (fun u => a G 1 (P.z.1, u • P.z.2)) := /-impl-/
  radial_aux P (a G) hw (ha.plot hg.arc arc_id) fun _ => ha.dil hg

theorem radial_change {P : Patch pScope} {G : ℋ Glass} {W : ℋ Change} {m w : ℝ}
    {a : ℋ (Glass → Change → ℝ → Z4 → E)}
    (ha : pScope.RegularChange m w a)
    (hg : P.Fits G) (hW : P.Field m W) (hw : ∃ n : ℤ, w = n/2) :
    K.Plot .laur (fun u => a G W 1 (P.z.1, u • P.z.2)) := /-impl-/ by
  refine radial_aux P (a G W) hw (ha.plot hg.arc (fun _ _ => hW) ?_ arc_id)
    fun _ => ha.dil hg hW
  intro x hx
  exact .const ((show K.Bd m (W x) from Scale.Bd.of_dom (hW x hx).val).modt)

end

-- begin internal

private theorem depth_pos (b : ℋ Birth) (t : ℋ ℝ) : Ev (0 < b.d t) :=
  Ev.all (Birth.d_positive _ _)

private theorem tiny_axis (i : Fin 2) : 0 ≤ rates.α i ∧ rates.α i ≤ 1 := by
  obtain ⟨ha, hb⟩ := abs_lt.mp (show |rates.α i - α| < α^3 from
    (Fact.out (p := Source.Good cfg rates)).near i)
  constructor <;> price only [ha, hb]

private theorem slack_pos : 0 ≤ tipSlack := by unfold tipSlack; price only

private theorem Lens.depth {P : Patch pScope} (hp : Lens b t P) (hs : Sail b t) :
    K.Lo (-P.ℓ) (b.d t) ∧ K.Bd (-P.ℓ + tipSlack) (b.d t) := by
  have hl := hp.mag
  unfold Birth.L at hl
  constructor
  · dust [hl, hs.shape.tone_lo]
  · unfold tipSlack
    dust [hl, hs.shape.tone_hi]

-- end internal

/-- Box modes have Lens patches as well as the stronger Tip localization. -/
theorem Sail.tip (hs : Sail b t) (hx : Ev (x ∈ b.parcel.box))
    (hk : Ev (k ∈ b.parcel.band)) :
    ∃ P : Patch pScope, @Eq (ℋ Z4) P.z (mode b t x k) ∧
      Lens b t P ∧ Tip rates (axisEvent t) P.ℓ P.z := /-impl-/ by
  obtain ⟨P, hz, hp, hf, hn⟩ := hs.patch (hs.at_box hx) (hs.air.near_freq hs.shape hk)
  refine ⟨P, hz, hp, ?_⟩
  obtain ⟨hd, he⟩ := hp.depth hs
  have hx' (i) : K.Bd 0 (x i) :=
    (hs.shape.box_size hx).mono_left (Ev.all (norm_le_pi_norm _ _))
  rw [hz]
  refine ⟨P.lower, P.upper, Ev.all rfl, hn, hf, ?_, ?_, ?_⟩
  · simp only [axisEvent, X.tail_sub, X.tail_cons, Pi.sub_apply, Birth.pos_apply,
      add_sub_cancel_left, Birth.scale_zero]
    dust [he, hx' 0]
  · intro i
    simp only [axisEvent, X.tail_sub, X.tail_cons, Pi.sub_apply, Birth.pos_apply,
      add_sub_cancel_left]
    change K.Bd _ (b.d t ^ rates.α i * x i.succ)
    dust [he, hx' i.succ, depth_pos b t, (tiny_axis i).1, (tiny_axis i).2, slack_pos]
  · intro i
    simp only [Birth.freq_apply]
    change K.Bd _ ((b.d t ^ rates.α i)⁻¹ * Net.eta k i.succ)
    have he : K.Bd tipSlack (Net.eta k) := by
      unfold tipSlack
      dust [(Parcel.band_bounds hk).2.2]
    have hei : K.Bd tipSlack (Net.eta k i.succ) :=
      he.mono_left (Ev.all (norm_le_pi_norm _ _))
    dust [hd, (tiny_axis i).1, depth_pos b t, hei]

/-! ## Operators -/

omit [Fact (Source.Good cfg rates)] in
theorem ps_one : pScope.Small 1 := /-impl-/
  ps_small (by dust [])

variable [FlightFilm] {l : ℋ LF}

omit [Fact (Source.Good cfg rates)] in
theorem Soft.content (hl : Soft t l) : AxisContent t l := /-impl-/
  FlightFilm.axis_content hl (by price only)

-- begin internal

private theorem patch_lo (P : Patch pScope) : 0.96*p ≤ P.ℓ := P.lower
private theorem patch_hi (P : Patch pScope) : P.ℓ ≤ 1.04*p := P.upper

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℋ (Glass → ℝ → Z4 → E)} {w : ℝ}

private theorem lens_sym (hl : Soft t l) (ha : pScope.Regular w a) (hw : w ≤ 1)
    {P : Patch pScope} (hp : Lens b t P) :
    K.ASym P.cap 1 (a (glass l) 1) P.z := by
  have hs : K.ASym P.cap (w * P.ℓ) (a (glass l) 1) P.z :=
    ha.sym (hl.content.fits hp.axis) ps_one _ P.box_self
  exact hs.mono (by dust [patch_lo P, patch_hi P, hw])

private theorem reg_ok (hs : Sail b t) (hl : Soft t l)
    (ha : pScope.Regular w a) (hw : w ≤ 1) (hn : ∃ n : ℤ, w = n/2) :
    FlightOK b t (a (glass l) 1) 1 :=
  hs.ok fun _ hp =>
    ⟨lens_sym hl ha hw hp, radial ha (hl.content.fits hp.axis) hn⟩

private theorem reg_mode (hs : Sail b t) (hl : Soft t l)
    (ha : pScope.Regular w a) (hw : w ≤ 1)
    (hx : Ev (x ∈ b.parcel.box)) (hk : Ev (k ∈ b.parcel.band)) :
    K.g.Dom (a (glass l) 1 (mode b t x k))
      (b.d t ^ (-w) * K.val ^ (nine/2)) := by
  obtain ⟨P, hz, hp, -⟩ := hs.tip hx hk
  have hv : K.Bd (w * P.ℓ) (a (glass l) 1 P.z) :=
    (ha.sym (hl.content.fits hp.axis) ps_one).bd
  change @Eq _ (@Patch.z _ P) _ at hz
  rw [hz] at hv
  obtain ⟨hlo, hhi⟩ := hp.depth hs
  have hs : tipSlack ≤ nine/2 := by unfold tipSlack; price only
  dust [hv, hlo, hhi, depth_pos b t, hw, hs]

end

open Gauge

private theorem dial_sym {P : Patch pScope} (hp : Lens b t P) :
    K.ASym P.cap 1 dial P.z := by
  have hoff : K.ASym P.cap 0 (fun w => X.tail w.1 - Cyl.focus) P.z := by
    apply Drift.sym
    · apply Drift.sub _ (Drift.const _)
      apply Drift.of_coord
      intro i
      refine Drift.coord_self (Sum.inl i.succ) ?_
      simp only [Patch.cap, Sum.elim_inl, hp.slope]
      dust []
    · have hu := hp.axis.center
      unfold AxisBox at hu
      have hn : Ev (‖X.tail P.z.1 - Cyl.focus‖ ≤ ‖P.z.1 - axisEvent t‖) := by
        evt []
        simpa [X.tail_sub, axisEvent] using X.norm_tail_le (P.z.1 - axisEvent t)
      exact ((hu.mono_left hn).mono (by price only : -0.8*Ep.l ≤ 0)).dom
  have hf : K.ASym P.cap P.ℓ (fun w => w.2) P.z :=
    P.sym_freq _ P.box_self
  unfold dial
  unfold Scale.ASym at *
  est_core <;> first | exact le_rfl | intro; dust [] | dust [patch_hi P]

private theorem axis_sym {P : Patch pScope} (hp : Lens b t P) :
    K.ASym P.cap 0 (fun w => cx (axisMatrix (w.1 0))) P.z := by
  refine (((FlightFilm.axis_sym (P.z.1 0)).clm cxL).comp
    (x := P.z) (f := fun (w : Z4) => w.1 0) ?_)
  refine Drift.fits (s := K.val ^ (-z)) (Drift.coord_self (Sum.inl 0) ?_) ?_
  · simp only [Patch.cap, Sum.elim_inl, hp.slope]
    dust []
  · intro j
    dust []

private theorem good : Source.Good cfg rates := Fact.out

omit [Epoch] [Ladder] [Fact (Source.Good cfg rates)] [FlightFilm] in
private theorem axis_pole : -(X.cons 1 0 : X 3) = axisCov := by
  simp [← X.cons_neg, axisCov]

-- end internal

omit [Fact (Source.Good cfg rates)] [FlightFilm] in
theorem tip_glass (g : AxisContent t l) : TipGlass z (axisEvent t) (glass l) := /-impl-/ by
  refine ⟨by price only, by unfold tipSlack; price only, ?_, ?_, ?_⟩
  · apply g.valid
    · simp only [AxisBox, sub_self]
      exact .zero
    · rw [axis_pole]
      have hn : ‖axisCov‖ = 1 := by simp [axisCov, X.norm_cons]
      simp only [AxisDirected, hn, inv_one, one_smul]
      exact cv_const
  · intro x _
    evt [g.time] with h
    exact h x
  · intro x hx
    apply g.field
    unfold tipNear at hx
    exact hx.mono (by price only)

-- begin internal

private theorem Sail.vel_mode (hs : Sail b t) (hl : Soft t l)
    (hx : Ev (x ∈ b.parcel.box)) (hk : Ev (k ∈ b.parcel.band)) :
    K.Bd (0.3*p) (pScope.vel (glass l) 1 (mode b t x k)) := by
  obtain ⟨P, hz, _, ht⟩ := hs.tip hx hk
  change @Eq _ (@Patch.z _ P) _ at hz
  rw [hz] at ht
  exact (tip_glass hl.content).vel good (FlightFilm.axis_read hl) ht

private theorem trace_eq :
    (rates.κ + rates.b 0 + rates.b 1) / 2 = 1 - rates.κ * power := by
  unfold power Source.m Cyl.Rates.s Cyl.Rates.α
  field_simp [good.pos.ne']
  ring

private theorem speed_eq : X.cons rates.κ rates.b = Birth.slope := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (mul_one rates.κ).symm
  · change rates.b j = rates.κ * (rates.b j / rates.κ)
    field_simp [good.pos.ne']

-- end internal

namespace Sail

variable (hs : Sail b t) (hl : Soft t l)
include hs hl

theorem read_ok : FlightOK b t (pScope.read (glass l) 1) 1 := /-impl-/
  reg_ok hs hl pScope.regular_read (by norm_num) ⟨1, by norm_num⟩

theorem lift_ok : FlightOK b t (pScope.lift (glass l) 1) 1 := /-impl-/
  reg_ok hs hl pScope.regular_lift (by norm_num) ⟨-1, by norm_num⟩

theorem vel_ok : FlightOK b t (pScope.vel (glass l) 1) 1 := /-impl-/
  reg_ok hs hl pScope.regular_vel le_rfl ⟨2, by norm_num⟩

theorem accel1_ok : FlightOK b t (accel1 (glass l).wave 1) 1 := /-impl-/
  reg_ok hs hl pScope.regular_accel1 le_rfl ⟨2, by norm_num⟩

-- begin internal

private theorem gen_ok : FlightOK b t (pScope.gen (glass l) 1) 1 :=
  reg_ok hs hl pScope.regular_gen le_rfl ⟨2, by norm_num⟩

-- end internal

/-- The symbol remainder (generator with leading behavior removed)
still satisfies the packet calculus conditions. -/
theorem tail_ok : FlightOK b t (tailSym l) 1 := /-impl-/ by
  refine hs.ok fun P hp => ?_
  have hg := lens_sym hl pScope.regular_gen le_rfl hp
  have hd := dial_sym hp
  have hc := axis_sym hp
  constructor
  · unfold tailSym
    unfold Scale.ASym at *
    est_core <;> first | exact le_rfl | intro; dust [] | dust []
  · have hdp : K.Plot .laur (fun u => dial (P.z.1, u • P.z.2)) := by
      have hb : K.Bd 1 (dial P.z) := .of_dom hd.val
      refine ((K.plot_id _).smul (.const hb.modt)).congr ?_
      intro u _
      evt []
      exact (smul_dotProduct ..).symm
    have hr := radial pScope.regular_gen (hl.content.fits hp.axis) ⟨2, by norm_num⟩
    have hc' : K.Bd 0 (cx (axisMatrix (P.z.1 0))) := .of_dom hc.val
    unfold tailSym
    refine ((hr.add ?_).sub (K.plot_const ..)).sub (.const hc'.modt)
    exact ((K.plot_const _ _).mul hdp.ofReal).smul (K.plot_const ..)

/-- Generator cancellation. Dial removes the principal;
the depth weight correction exactly combines with the subprincipal
half-divergence, letting us peel off the axis matrix. -/
theorem tail_mode (hx : Ev (x ∈ b.parcel.box)) (hk : Ev (k ∈ b.parcel.band)) :
    K.Bd (-100*nine) (tailSym l (mode b t x k)) := /-impl-/ by
  obtain ⟨P, hz, _, ht⟩ := hs.tip hx hk
  change @Eq _ (@Patch.z _ P) _ at hz
  rw [hz] at ht
  have hg := (tip_glass hl.content).gen good (FlightFilm.axis_read hl) ht
  have hc : K.Bd (-2*p) (cx ((glass l).turn (axisPole t) - 1 - axisMatrix t)) :=
    Scale.Bd.of_dom ((FlightFilm.axis_turn hl).dom.clm cxL)
  refine ((hg.mono ?_).add (hc.mono ?_)).congr ?_
  · price only
  · price only
  evt []
  rw [cx_sub, cx_sub, cx_one]
  unfold tailSym dial
  simp only [trace_eq, axis_pole, speed_eq, X.tail_sub, mode, axisPole, axisEvent,
    X.cons_zero, X.tail_cons, neg_mul,
    neg_smul, sub_smul, one_smul]
  abel

end Sail

/-! ## Mode bounds in operator form

`note` and `rise` exchange weight `Source.m rates` with weight 0, at
cost `nine` in the exponent. `velo` and `Op accel1` lose one weight.
-/

variable {I : ℋ (Set ℝ)} {r : ℝ} {u : ℋ CLight} {q : ℋ State}

-- begin internal

variable {ι μ σ : Type} [Fintype ι] [Fintype μ] [Fintype σ]
  {y : ℋ (X 4)}

private theorem reg_budget
    {a : ℋ (Glass → ℝ → Z4 → Matrix ι μ ℂ)}
    {w w₁ : ℝ} {f : ℋ (X 4 → μ → ℂ)}
    (hs : Sea b I) (hl : Bearing I l)
    (ha : pScope.Regular w a) (hw : w ≤ 1)
    (hf : Rollable b I f) (hb : Budget b I w₁ r f) :
    Budget b I (w₁ - w) (r + nine) (cpOpT b (a (glass l) 1) f) := by
  refine (hs.cp_cost hf hb (w₂ := -w) (s := nine/2) ?_).mono (by price only)
  exact fun _ ht _ hx _ hk => reg_mode (hs.sail ht) (hl ht) ha hw hx hk

private theorem Budget.on_tint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ} {f : ℋ (X 4 → E)} (h : Budget b I w r f) (w' : ℝ) :
    Budget b I (w' + w) r (tint b w' f) := by
  intro y hy
  dsimp only [tint]
  dust +defeq [h y hy, depth_pos b (y 0)]

-- end internal

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

theorem note_budget (hu : Rollable b I u)
    (hb : Budget b I (Source.m rates) r u) :
    Sized b I (r + nine) (note b l u) := /-impl-/ by
  have h := (reg_budget hs hl pScope.regular_read (by norm_num) hu hb).on_tint (-power)
  rw [show -power + (Source.m rates - 1/2) = 0 by unfold power; ring] at h
  exact sized_iff.mpr h

theorem rise_budget (hq : Rollable b I q)
    (hb : Sized b I r q) :
    Budget b I (Source.m rates) (r + nine) (rise b l q) := /-impl-/ by
  have h := (reg_budget hs hl pScope.regular_lift (by norm_num) hq
    (sized_iff.mp hb)).on_tint power
  rw [show power + (0 - -(1/2)) = Source.m rates by unfold power; ring] at h
  exact h

theorem velo_budget (hu : Rollable b I u)
    (hb : Budget b I (Source.m rates) r u) :
    Budget b I (Source.m rates - 1) (r + nine) (velo b l u) := /-impl-/
  reg_budget hs hl pScope.regular_vel le_rfl hu hb

theorem accel1_budget (hu : Rollable b I u)
    (hb : Budget b I (Source.m rates) r u) :
    Budget b I (Source.m rates - 1) (r + nine) (cpOpT b (accel1 (glass l).wave 1) u) := /-impl-/
  -- Infer without expected type (don't unify the accel1 expressions early).
  have h := reg_budget hs hl pScope.regular_accel1 le_rfl hu hb
  h

end Sea

-- begin internal

/-! ## Profile algebra -/

section
variable {E : Type} [NormedAddCommGroup E] {f g : ℋ (X 4 → E)}

private theorem Absent.plus (hf : Absent b I f) (hg : Absent b I g) :
    Absent b I (f + g) :=
  fun _ hy => (hf _ hy).add (hg _ hy)

private theorem Absent.minus (hf : Absent b I f) (hg : Absent b I g) :
    Absent b I (f - g) :=
  fun _ hy => (hf _ hy).sub (hg _ hy)

private theorem Absent.by_eqn (hf : Absent b I f)
    (h : ∀ [Cur], f = g) : Absent b I g := by
  have e : @Eq _ (@f) (@g) := by funext c; exact h
  exact e ▸ hf

variable [NormedSpace ℝ E]

private theorem Absent.on_tint (hf : Absent b I f) (hs : Sea b I) (w : ℝ) :
    Absent b I (tint b w f) := by
  intro y hy
  obtain ⟨_, hh⟩ := hs.weight w
  dsimp only [tint]
  dust +defeq [hf _ hy, (hh hy.time).1]

private theorem tint_left (b : Birth) (w : ℝ) (f : X 4 → E) :
    tint b (-w) (tint b w f) = f := by
  funext y
  rw [tint, tint, smul_smul, ← Real.rpow_add (b.d_positive _), neg_add_cancel,
    Real.rpow_zero, one_smul]

private theorem tint_right (b : Birth) (w : ℝ) (f : X 4 → E) :
    tint b w (tint b (-w) f) = f := by
  simpa only [neg_neg] using tint_left b (-w) f

private theorem tint_sub (b : Birth) (w : ℝ) (f g : X 4 → E) :
    tint b w (f-g) = tint b w f - tint b w g := by
  funext y
  exact smul_sub ..

end

private abbrev MS (ι μ : Type) := Z4 → Matrix ι μ ℂ
private abbrev PF (μ : Type) := X 4 → μ → ℂ

section
variable [Cur] (b : Birth) (a c : Z4 → Matrix ι μ ℂ) (f g : X 4 → μ → ℂ)

private def leaf (t : ℝ) (m : MS ι μ) (z : Z3) :=
  m (X.cons t z.1, z.2)

private theorem op_add :
    cpOpT b (a+c) f = cpOpT b a f + cpOpT b c f := by
  funext y
  exact cpOp_add_left b (y 0) (leaf _ a) (leaf _ c) _ _

private theorem op_sub :
    cpOpT b (a-c) f = cpOpT b a f - cpOpT b c f := by
  rw [eq_sub_iff_add_eq]
  rw [← op_add, sub_add_cancel]

private theorem op_right :
    cpOpT b a (f-g) = cpOpT b a f - cpOpT b a g := by
  funext y
  exact cpOp_sub_right b (y 0) _ (fun x => f (X.cons (y 0) x))
    (fun x => g (X.cons (y 0) x)) _

private theorem op_tint (w : ℝ) :
    cpOpT b a (tint b w f) = tint b w (cpOpT b a f) := by
  funext y
  have he := cpOp_smul_right b (y 0) (leaf (y 0) a)
    (fun x => f (X.cons (y 0) x)) (X.tail y) (Complex.ofReal (b.d (y 0) ^ w))
  simp only [Complex.coe_smul] at he
  exact he

private def graph (T : MS μ μ) (u : PF μ) : PF μ :=
  b.pt 0 u - cpOpT b T u

private theorem op_cons (t : ℝ) (x : X 3) :
    cpOpT b a f (X.cons t x) =
      cpOp b t (leaf t a) (fun u => f (X.cons t u)) x := by
  simp only [cpOpT, X.cons_zero, X.tail_cons]
  rfl

private theorem leaf_prod (t : ℝ) (d : MS μ σ) :
    leaf t (pScope.plan.prod 1 a d) =
      cpPlan.prod 1 (leaf t a) (leaf t d) := by
  funext z
  unfold leaf Plan.prod
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  have e (v : X 3) : X.cons t z.1 + (@Dim.lift 4 _ v) = X.cons t (z.1 + v) := by
    change X.cons t z.1 + X.cons 0 v = _
    rw [← X.cons_add, add_zero]
  rw [e]
  rfl

end

private def Ready (b : ℋ Birth) (I : ℋ (Set ℝ)) (m : ℋ (MS ι μ)) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ I) → FlightOK b t m 1

section
variable {f : ℋ (X 4 → μ → ℂ)} {a : ℋ (Z4 → Matrix ι μ ℂ)}

private theorem Ready.negl (ha : Ready b I a) (hs : Sea b I) (hf : Absent b I f) :
    Absent b I (cpOpT b a f) := by
  refine hs.cp_negl hf fun t ht x hx k hk => ?_
  exact (Scale.Bd.of_dom ((ha t ht).sym _ _
    ((hs.air ht).near_pos hs.shape hx) ((hs.air ht).near_freq hs.shape hk)).val).modt

private theorem Ready.leib (ha : Ready b I a) (hs : Sea b I)
    (hf : Rollable b I f) :
    Absent b I (b.pt 0 (cpOpT b a f) -
      (cpOpT b (pd (.inl 0) a) f + cpOpT b a (b.pt 0 f))) := by
  intro y hy
  obtain ⟨_, hf⟩ := hf
  have h := (hf hy.time).cp_leibniz hs.shape (hs.air hy.time) (ha _ hy.time) 0 hy.box
  simp only [X.cons_tail] at h
  exact h.negl (by dust [])

private theorem Ready.prod (ha : Ready b I a) (hs : Sea b I)
    (hf : Rollable b I f)
    {c : ℋ (MS σ ι)} (hc : Ready b I c) :
    Absent b I (cpOpT b c (cpOpT b a f) -
      cpOpT b (pScope.plan.prod 1 c a) f) := by
  intro y hy
  obtain ⟨_, hf⟩ := hf
  have ht := hs.air hy.time
  have e := (hf hy.time).slice.cp_assoc hs.shape ht
    ((hc _ hy.time).slice ht hs.shape).sym
    ((ha _ hy.time).slice ht hs.shape) hy.box
    (fun u v w => (Matrix.mulVec_mulVec ..).symm)
  refine (e.negl (by dust [])).congr ?_
  evt []
  conv_rhs =>
    rw [← X.cons_tail y]
    simp only [Pi.sub_apply, op_cons, leaf_prod]
  rfl

private theorem op_absent (hs : Sea b I) (hl : Bearing I l)
    (hf : Rollable b I f)
    (h : ∀ P : Patch pScope, P.Fits (glass l) → K.Negl (a P.z)) :
    Absent b I (cpOpT b a f) := by
  intro y hy
  obtain ⟨_, hf⟩ := hf
  refine Dust.negl ((hf hy.time).slice.cp_left_dust hs.shape
    (a := leaf (y 0) a) ?_) (by dust [])
  intro k hk
  obtain ⟨P, hz, hp, -⟩ := (hs.sail hy.time).tip hy.box hk
  have hv := h P ((hl hy.time).content.fits hp.axis)
  change @Eq _ (@Patch.z _ P) _ at hz
  rw [hz] at hv
  exact hv

/-- Intertwine two graph operators using the symbol equation. -/
private theorem exchange (hs : Sea b I) (hl : Bearing I l) (hf : Rollable b I f)
    (ha : Ready b I a)
    {S : ℋ (MS μ μ)} {T : ℋ (MS ι ι)}
    (hS : Ready b I S) (hT : Ready b I T)
    (h : ∀ P : Patch pScope, P.Fits (glass l) →
      K.Negl ((pd (.inl 0) a + pScope.plan.prod 1 a S - pScope.plan.prod 1 T a) P.z)) :
    Absent b I (graph b T (cpOpT b a f) - cpOpT b a (graph b S f)) := by
  refine ((((ha.leib hs hf).plus (hS.prod hs hf ha)).minus
    (ha.prod hs hf hT)).plus (op_absent hs hl hf
      (a := pd (.inl 0) a + pScope.plan.prod 1 a S - pScope.plan.prod 1 T a) h)).by_eqn ?_
  intro
  rw [op_sub, op_add, graph, graph, op_right]
  abel

end

/-! ## Differential symbols

A small calculus: establish the differential operator realized (modulo Absent)
by base symbols, their frequency multiples, and sums.
-/

private theorem mv_cost (M : ℋ (Matrix ι μ ℂ)) (f : ℋ (μ → ℂ)) :
    K.g.Dom (M.mulVec f) (‖M‖ * ‖f‖) :=
  PO.m_bound M f

/-- A symbol realization criterion composable with differentiation
without a full pseudo-differential branch calculus for the symbol. -/
private structure Differential (b : ℋ Birth) (I : ℋ (Set ℝ))
    (m : ℋ (MS ι ι)) (D : ℋ (PF ι → PF ι)) : Prop where
  modt {y : ℋ (X 4)} {k : ℋ Net.Key}
    (hy : Here b I y) (hk : Ev (k ∈ b.parcel.band)) :
    K.Modt (m (mode b (y 0) (X.tail y) k))
  error {f : ℋ (PF ι)} (hf : Rollable b I f) :
    Absent b I (cpOpT b m f - D f)

namespace Differential
variable {m n : ℋ (Z4 → Matrix ι ι ℂ)}
  {D F : ℋ ((X 4 → ι → ℂ) → X 4 → ι → ℂ)}

private theorem add (h : Differential b I m D) (h' : Differential b I n F) :
    Differential b I (m+n) (D+F) where
  modt hy hk := (h.modt hy hk).add (h'.modt hy hk)
  error hf := ((h.error hf).plus (h'.error hf)).by_eqn <| by
    intro
    rw [op_add]
    exact sub_add_sub_comm ..

private theorem sub (h : Differential b I m D) (h' : Differential b I n F) :
    Differential b I (m-n) (D-F) where
  modt hy hk := (h.modt hy hk).sub (h'.modt hy hk)
  error hf := ((h.error hf).minus (h'.error hf)).by_eqn <| by
    intro
    rw [op_sub]
    exact sub_sub_sub_comm ..

private theorem sum {m : ℋ (Fin 3 → MS ι ι)} {D : ℋ (Fin 3 → PF ι → PF ι)}
    (h : ∀ i, Differential b I (m i) (D i)) :
    Differential b I (∑ i, m i) (∑ i, D i) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem base (hs : Sea b I) (a : ℋ (X 4 → Matrix ι ι ℂ))
    (ha : ∀ y : ℋ (X 4), Here b I y → K.Modt (a (b.com y))) :
    Differential b I (fun w => a w.1) (fun f y => (a (b.com y)).mulVec (f y)) where
  modt hy _ := ha _ hy
  error {f} hf := by
    intro y hy
    obtain ⟨_, hf⟩ := hf
    have h1 : K.Negl (cpOpT b (fun _ => (1 : ℂ)) f y - f y) := by
      have e := ((hf hy.time).slice.cp_id hs.shape (y 0) hy.box).negl (by dust [])
      simp only [X.cons_tail] at e
      exact e
    have hv (v : ℋ (ι → ℂ)) (hv : K.Negl v) :
        K.Negl ((a (b.com y)).mulVec v) := by
      dust [ha _ hy, hv, mv_cost (a (b.com y)) v]
    refine (hv _ h1).congr ?_
    evt []
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    congr 1
    simp only [cpOpT, cpOp, Join.m_scalar, Join.m_vec, one_smul, Matrix.mulVec_sum,
      Matrix.mulVec_smul]
    rfl

private theorem freq (h : Differential b I m D) (hs : Sea b I) (i : Fin 3) :
    Differential b I (fun w => (Complex.I * (w.2 i : ℂ)) • m w)
      (fun f => D (b.pt i.succ f)) where
  modt {y k} hy hk := by
    obtain ⟨P, hz, -⟩ := (hs.sail hy.time).tip hy.box hk
    have hf : K.Bd P.ℓ (P.z.2 i) :=
      P.freq.bd.mono_left (Ev.all (norm_le_pi_norm _ _))
    change @Eq _ (@Patch.z _ P) _ at hz
    rw [hz] at hf
    dust +defeq [hf, h.modt hy hk]
  error {f} hf := by
    intro y hy
    have he := h.error (hf.pt hs i.succ) y hy
    obtain ⟨_, hf⟩ := hf
    have hv := ((hf hy.time).cp_spatial (a := m) (x := y.tail) hs.shape (hs.air hy.time)
      (fun _ hk => h.modt hy hk) i).negl (by dust [])
    simp only [X.cons_tail] at hv
    refine (he.sub hv).congr ?_
    evt []
    simp only [Pi.sub_apply]
    abel

private theorem by_eq (h : Differential b I m D)
    (h1 : ∀ [Cur], m = n) (h2 : ∀ [Cur], D = F) :
    Differential b I n F := by
  have h3 : @Eq _ (@m) (@n) := by funext c; exact h1
  have h4 : @Eq _ (@D) (@F) := by funext c; exact h2
  subst n F
  exact h

variable [DecidableEq ι]

private theorem scalar (hs : Sea b I) (a : ℋ (X 4 → ℝ))
    (ha : ∀ y : ℋ (X 4), Here b I y → K.Modt (a (b.com y))) :
    Differential (ι := ι) b I (fun w => a w.1 • 1) (fun f y => a (b.com y) • f y) := by
  refine (base (ι := ι) hs (fun x => a x • 1) ?_).by_eq (by intros; rfl) ?_
  · intro y hy
    dust +defeq [ha _ hy]
  · intro
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem ident (hs : Sea b I) : Differential (ι := ι) b I (fun _ => 1) (fun f => f) := by
  refine (base (ι := ι) hs (fun _ => 1) (by intros; dust [])).by_eq (by intros; rfl) ?_
  intro
  simp only [Matrix.one_mulVec]

end Differential

/-! ## Normalized branch flow -/

private def offset (i : Fin 3) (x : X 4) : ℝ :=
  (Birth.slope * (X.tail x - Cyl.focus)) i

private theorem offset_eq (b : Birth) (y : X 4) (i : Fin 3) :
    offset i (b.com y) = Birth.slope i * (b.scale (y 0) i * y i.succ) := by
  change Birth.slope i * (b.pos (y 0) (X.tail y) i - Cyl.focus i) = _
  rw [Birth.pos_apply, add_sub_cancel_left]
  rfl

private theorem offset_modt (hs : Sea b I) (i : Fin 3)
    (y : ℋ (X 4)) (hy : Here b I y) : K.Modt (offset i (b.com y)) := by
  have hx : K.Bd 0 (y i.succ) :=
    (hs.shape.box_size hy.box).mono_left (Ev.all (norm_le_pi_norm (X.tail y) i))
  simp only [offset_eq]
  dust [hx, (hs.air hy.time).scale_small i]

private def adv (b : Birth) (q : State) : State :=
  fun y => ∑ i, offset i (b.com y) • b.pt i.succ q y

private theorem dial_diff (hs : Sea b I) :
    Differential b I (fun w => (Complex.I * (dial w : ℂ)) • 1) (adv b) := by
  have h := Differential.sum fun i =>
    (Differential.scalar (ι := BIndex) hs (offset i) (offset_modt hs i)).freq hs i
  refine h.by_eq ?_ ?_
  · intro
    funext w
    simp only [Finset.sum_apply, dial, dotProduct, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_mul, mul_smul, Complex.coe_smul, offset]
  · intro
    funext q y
    simp only [Finset.sum_apply, adv]

private theorem tail_diff (hs : Sea b I) (l : ℋ LF) :
    Differential b I (tailSym l - pScope.gen (glass l) 1)
      (fun q y => adv b q y - (rates.κ * power) • q y - linear q y) := by
  have hp := Differential.scalar (ι := BIndex) hs (fun _ => rates.κ * power)
    (by intros; dust [])
  have hm := Differential.base hs (fun x => cx (axisMatrix (x 0))) (by
    intro y hy
    exact (Scale.Bd.of_dom ((FlightFilm.axis_sym (y 0)).clm cxL).val).modt)
  refine (((dial_diff hs).sub hp).sub hm).by_eq ?_ (by intros; rfl)
  intro
  funext w
  simp only [Pi.sub_apply, tailSym]
  abel

private theorem adv_eq (b : Birth) (q : State) (y : X 4) (hq : CAt 1 q y) :
    b.pt 0 q y = pd 0 q y - adv b q y := by
  rw [b.pt_zero hq]
  unfold adv
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.pt_succ hq, offset_eq, smul_smul]
  congr 1
  field_simp [(b.scale_pos (y 0) i).ne']

private theorem flow_equiv (hs : Sea b I) (l : ℋ LF) (hq : Rollable b I q) :
    Absent b I (graph b (pScope.gen (glass l) 1) (tint b power q) -
      tint b power (flow b l q)) := by
  intro y hy
  refine (((tail_diff hs l).error hq).on_tint hs power y hy).congr ?_
  evt [here_tint hq hy power, (hq.ucat hy).ev_one le_top] with ht hd
  rw [graph, op_tint, op_sub]
  simp only [Pi.sub_apply, ht, adv_eq b q y hd, tint, flow, wake, smul_add, smul_sub]
  abel

private def defect [Cur] (b : Birth) (l : LF) (u : CLight) : CLight :=
  b.pt 0 u - velo b l u

-- end internal

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

-- begin internal

private theorem vel_ready : Ready b I (pScope.vel (glass l) 1) :=
  fun _ ht => (hs.sail ht).vel_ok (hl ht)

private theorem gen_ready : Ready b I (pScope.gen (glass l) 1) :=
  fun _ ht => (hs.sail ht).gen_ok (hl ht)

private theorem lift_ready : Ready b I (pScope.lift (glass l) 1) :=
  fun _ ht => (hs.sail ht).lift_ok (hl ht)

private theorem read_ready : Ready b I (pScope.read (glass l) 1) :=
  fun _ ht => (hs.sail ht).read_ok (hl ht)

private theorem accel1_ready : Ready b I (accel1 (glass l).wave 1) :=
  fun _ ht => (hs.sail ht).accel1_ok (hl ht)

private theorem roll_defect (hu : Rollable b I u) :
    Rollable b I (defect b l u) :=
  (hu.pt hs 0).sub (hu.cp_one hs (hs.vel_ready hl)) hs

-- end internal

theorem roll_note (hu : Rollable b I u) :
    Rollable b I (note b l u) := /-impl-/
  (hu.cp_one hs (hs.read_ready hl)).on_tint hs _

theorem roll_rise (hq : Rollable b I q) :
    Rollable b I (rise b l q) := /-impl-/
  (hq.cp_one hs (hs.lift_ready hl)).on_tint hs _

-- begin internal

private theorem note_flow (hu : Rollable b I u) :
    Absent b I (flow b l (note b l u) - note b l (defect b l u)) := by
  have he := exchange hs hl hu (hs.read_ready hl) (hs.vel_ready hl) (hs.gen_ready hl)
    (fun _ hg => hg.evolves_read)
  refine (((he.minus (flow_equiv hs l (hs.roll_note hl hu))).on_tint hs (-power))).by_eqn ?_
  intro
  unfold note
  rw [tint_right]
  rw [sub_sub_sub_cancel_left, tint_sub, tint_left]
  rfl

private theorem rise_flow (hq : Rollable b I q) (h : Absent b I (flow b l q)) :
    Absent b I (defect b l (rise b l q)) := by
  have hg : Absent b I (graph b (pScope.gen (glass l) 1) (tint b power q)) := by
    refine ((flow_equiv hs l hq).plus (h.on_tint hs power)).by_eqn ?_
    intro
    rw [sub_add_cancel]
  have he := exchange hs hl (hq.on_tint hs power) (hs.lift_ready hl)
    (hs.gen_ready hl) (hs.vel_ready hl) (fun _ hg => hg.evolves_lift)
  refine (he.plus ((hs.lift_ready hl).negl hs hg)).by_eqn ?_
  intro
  rw [sub_add_cancel, op_tint]
  rfl

-- end internal

/-- `rise` left inverts `note` up to negligible error on rollable profiles. -/
theorem project (hu : Rollable b I u) :
    Absent b I (rise b l (note b l u) - u) := /-impl-/ by
  have ha := (hs.read_ready hl).prod hs hu (hs.lift_ready hl)
  have he := op_absent hs hl hu
    (a := pScope.plan.prod 1 (pScope.lift (glass l) 1) (pScope.read (glass l) 1) - fun _ => 1)
    (fun _ hg => by simp only [Pi.sub_apply]; exact hg.lift_read)
  refine ((ha.plus he).plus ((Differential.ident hs).error hu)).by_eqn ?_
  intro
  rewrite [op_sub, rise, note, op_tint, tint_right]
  rw [sub_add_sub_cancel, sub_add_sub_cancel]

end Sea

-- begin internal

/-! ## Wave factorization -/

private def low (w : Wave.Coeff IdS) (i : Option (Fin 4)) :=
  cx (Matrix.of (w.low i))

private def A0_diff [Cur] (b : Birth) (l : LF) (u : CLight) : CLight := fun y =>
  let w := (glass l).wave (b.com y)
  (∑ i, ∑ j, w.p.c i j • b.pt i.succ (b.pt j.succ u) y) +
    (∑ i : Fin 3, (low w (some i.succ)).mulVec (b.pt i.succ u y)) +
    (low w none).mulVec (u y)

private theorem pt_pt (b : Birth) (i j : Fin 4) (u : CLight) (y : X 4) :
    b.pt i (b.pt j u) y = pd i (pd j (u ∘ b.uncom)) (b.com y) := by
  have e : b.pt j u ∘ b.uncom = pd j (u ∘ b.uncom) := by
    funext x
    simp only [Function.comp_apply, Birth.pt, b.com_uncom]
  exact congrArg (fun f => pd i f (b.com y)) e

private theorem split_low (w : Wave.Coeff IdS) (u v : CLight) (x : X 4) :
    w.lower (Wave.jet u v x) =
      (low w none).mulVec (u x) +
        ((low w (some 0)).mulVec (v x) +
          ∑ i : Fin 3, (low w (some i.succ)).mulVec (pd i.succ u x)) := by
  have e (Y) : w.lower Y = ∑ k, (low w k).mulVec (Y k) := by
    ext
    simp [Wave.Coeff.lower, Complex.real_smul, Matrix.mulVec, dotProduct, low, cx]
  rw [e, Fintype.sum_option, Fin.sum_univ_succ]
  rfl

private theorem residual_eq [Cur] (b : Birth) (l : LF) (u : CLight) :
    residual b l u =
      b.pt 0 (b.pt 0 u) - (A0_diff b l u + A1_diff b l (b.pt 0 u)) := by
  funext y
  simp only [residual, Wave.Coeff.acc, Wave.Coeff.vel, split_low, Wave.WP.vel,
    Function.comp_apply, b.uncom_com, pds_cons, pds_nil, Pi.sub_apply, Pi.add_apply,
    A0_diff, A1_diff, pt_pt]
  simp only [low, Birth.pt, Function.comp_apply]
  abel

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

private theorem coeff (hy : Here b I y) :
    K.Bd (0.024*p) ((glass l).wave (b.com y)) ∧
    K.Bd 0 (((glass l).wave (b.com y)).p) := by
  obtain ⟨P, hz, hp⟩ := (hs.sail hy.time).make ((hs.sail hy.time).at_box hy.box)
  have hh := (hl hy.time).content.fits hp.axis
  have hf : Ev (P.z.1 = b.com y) := by evt []; exact congrFun hz _
  exact ⟨hh.wave.bd.congr (by evt [hf]; rw [hf]),
    hh.wave_p.bd.congr (by evt [hf]; rw [hf])⟩

private theorem bd_low (hy : Here b I y) (i : Option (Fin 4)) :
    K.Bd (0.024*p) (low ((glass l).wave (b.com y)) i) := by
  have h : K.Bd (0.024*p) (Matrix.of (((glass l).wave (b.com y)).low i)) :=
    (hs.coeff hl hy).1.mono_left <| Ev.all <|
      (norm_le_pi_norm ((glass l).wave (b.com y)).low i).trans (le_max_right _ _)
  exact .of_dom (h.dom.clm cxL)

private theorem bd_d (hy : Here b I y) (i : Fin 3) :
    K.Bd 0 (2 * ((glass l).wave (b.com y)).p.d i) := by
  have hh : K.Bd 0 (((glass l).wave (b.com y)).p.d i) :=
    (hs.coeff hl hy).2.mono_left <| Ev.all <|
      (norm_le_pi_norm _ _).trans (le_max_right _ _)
  dust [hh]

private theorem bd_c (hy : Here b I y) (i j : Fin 3) :
    K.Bd 0 (((glass l).wave (b.com y)).p.c i j) :=
  (hs.coeff hl hy).2.mono_left <| Ev.all <|
    (norm_le_pi_norm _ _).trans <| (norm_le_pi_norm _ _).trans (le_max_left _ _)

private theorem accel1_diff :
    Differential b I (accel1 (glass l).wave 1) (A1_diff b l) := by
  have hd := Differential.sum fun i =>
    (Differential.scalar (ι := IdS) hs (fun x => 2 * ((glass l).wave x).p.d i)
      (fun _ hy => (hs.bd_d hl hy i).modt)).freq hs i
  have hn := Differential.base hs (fun x => low ((glass l).wave x) (some 0))
    (fun _ hy => (hs.bd_low hl hy _).modt)
  refine (hd.add hn).by_eq ?_ ?_
  · intro
    funext w
    ext i j
    simp only [accel1, dotProduct,
      Pi.add_apply, Finset.sum_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, low, cx, Complex.real_smul, smul_eq_mul,
      Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_one,
      one_mul, add_left_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    split
    · apply Finset.sum_congr rfl
      intros
      ring
    · rfl
  · intro; funext f y
    simp only [Pi.add_apply, Finset.sum_apply, A1_diff, low]

private theorem accel0_diff :
    Differential b I (accel0 (glass l).wave 1) (A0_diff b l) := by
  have hd := Differential.sum fun i => Differential.sum fun j =>
    ((Differential.scalar (ι := IdS) hs (fun x => ((glass l).wave x).p.c i j)
      (fun _ hy => (hs.bd_c hl hy i j).modt)).freq hs i).freq hs j
  have hn (k) := Differential.base hs (fun x => low ((glass l).wave x) k)
    (fun _ hy => (hs.bd_low hl hy k).modt)
  have ht := Differential.sum fun i : Fin 3 => (hn (some i.succ)).freq hs i
  refine ((hd.add ht).add (hn none)).by_eq ?_ ?_
  · intro
    funext w
    ext i j
    simp only [accel0, one_pow, Complex.ofReal_neg,
      Pi.add_apply, Finset.sum_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, low, cx, Complex.real_smul, smul_eq_mul,
      Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_one,
      one_mul, add_left_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    congr 1
    · split
      · simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        linear_combination
          (w.2 s : ℂ) * (w.2 r : ℂ) * (((glass l).wave w.1).p.c r s : ℂ) * Complex.I_sq
      · rfl
    · apply Finset.sum_congr rfl
      intros
      ring
  · intro; funext f y
    simp only [Pi.add_apply, Finset.sum_apply, A0_diff]

end Sea

private theorem pt_sub {f g : ℋ (PF ι)} (hf : Rollable b I f)
    (hg : Rollable b I g) (hy : Here b I y) (i : Fin 4) :
    Ev (b.pt i (f-g) y = b.pt i f y - b.pt i g y) := by
  evt [(hf.ucat hy).ev_one le_top, (hg.ucat hy).ev_one le_top] with hf hg
  rw [b.pt_fd hf, b.pt_fd hg, b.pt_fd (f := f-g) (hf.sub hg),
      fderiv_sub hf.diff1 hg.diff1]
  rfl

/-- The operator Riccati calculation. -/
private theorem factor_core {A B V : ℋ (MS ι ι)}
    {D E : ℋ (PF ι → PF ι)} {f : ℋ (PF ι)}
    (hs : Sea b I) (hl : Bearing I l) (hf : Rollable b I f)
    (hd : Differential b I A D) (he : Differential b I B E)
    (hb : Ready b I B) (hv : Ready b I V)
    (hr : ∀ P : Patch pScope, P.Fits (glass l) →
      K.Negl ((pd (.inl 0) V + pScope.plan.prod 1 V V -
        (A + pScope.plan.prod 1 B V)) P.z)) :
    Absent b I
      ((b.pt 0 (b.pt 0 f) - (D f + E (b.pt 0 f))) -
      (b.pt 0 (graph b V f) + cpOpT b V (graph b V f) - cpOpT b B (graph b V f))) := by
  have h1 := ((hv.leib hs hf).plus (hv.prod hs hf hv)).minus (hv.prod hs hf hb)
  have h2 := op_absent hs hl hf (a := pd (.inl 0) V + pScope.plan.prod 1 V V -
    (A + pScope.plan.prod 1 B V)) hr
  have h3 := (hd.error hf).plus (he.error (hf.pt hs 0))
  intro y hy
  refine (((h1.plus h2).plus h3) y hy).congr ?_
  evt [pt_sub (hf.pt hs 0) (hf.cp_one hs hv) hy 0] with e
  simp only [graph, op_add, op_sub, op_right, Pi.add_apply, Pi.sub_apply, e]
  clear * -
  abel

/-- The other factor, in symbol-realization form. -/
private def complement [Cur] (b : Birth) (l : LF) (u : CLight) : CLight :=
  b.pt 0 u + velo b l u - cpOpT b (accel1 (glass l).wave 1) u

-- end internal

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

/-- `Op accel1` realizes the velocity coefficient operator. -/
theorem diff_accel1 (hu : Rollable b I u) :
    Absent b I (cpOpT b (accel1 (glass l).wave 1) u - A1_diff b l u) := /-impl-/
  (hs.accel1_diff hl).error hu

-- begin internal

private theorem factor (hu : Rollable b I u) :
    Absent b I (residual b l u - complement b l (defect b l u)) := by
  simp only [residual_eq]
  have h := factor_core hs hl hu (hs.accel0_diff hl) (hs.accel1_diff hl)
    (hs.accel1_ready hl) (hs.vel_ready hl)
    (fun _ hg => by simp only [Pi.sub_apply, Pi.add_apply]; exact hg.riccati)
  exact h

private theorem residual_of_defect (hu : Rollable b I u)
    (h : Absent b I (defect b l u)) : Absent b I (residual b l u) := by
  have ha : Absent b I (complement b l (defect b l u)) :=
    (((hs.roll_defect hl hu).absent_pt hs h 0).plus
      ((hs.vel_ready hl).negl hs h)).minus ((hs.accel1_ready hl).negl hs h)
  refine ((hs.factor hl hu).plus ha).by_eqn ?_
  intro
  rw [sub_add_cancel]

-- end internal

/-- Reconstruct a wave solution and its velocity from branch evolution. -/
theorem wave (hq : Rollable b I q) (eqn : Absent b I (flow b l q)) :
    Absent b I (residual b l (rise b l q)) ∧
    Absent b I (b.pt 0 (rise b l q) - velo b l (rise b l q)) := /-impl-/ by
  have h := hs.rise_flow hl hq eqn
  exact ⟨hs.residual_of_defect hl (hs.roll_rise hl hq) h, h⟩

theorem residual_absent (hu : Rollable b I u) (hb : Absent b I u) :
    Absent b I (residual b l u) := /-impl-/
  hs.residual_of_defect hl hu ((hu.absent_pt hs hb 0).minus ((hs.vel_ready hl).negl hs hb))

end Sea

-- begin internal

/-! ## Recovering the velocity graph

The second factor is coercive along the packet: its only large term is
an invertible coefficient times the longitudinal derivative. Integrate
across the longitudinal box and iterate (renewing packet estimates).
-/

/-- The longitudinal derivative controls the value. -/
private theorem across (hs : Sea b I) (hu : Rollable b I u) {w : ℝ}
    (hd : Budget b I w r (pd 1 u)) : Budget b I w r u := by
  intro y hy
  let edge : ℋ ℝ := 4*b.parcel.width
  let Xs : ℋ (ℝ → X 3) := fun s => X.cons s (X.tail (X.tail y))
  have box (s : ℋ ℝ) (h : Ev (s ∈ Set.uIcc edge (X.tail y 0))) :
      Ev (Xs s ∈ b.parcel.box) := by
    evt [h, hy.box] with h hy
    have hh := (norm_le_pi_norm (X.tail y) 0).trans hy
    rw [Set.uIcc_of_ge ((le_abs_self _).trans hh)] at h
    change ‖X.cons _ _‖ ≤ _
    rw [X.norm_cons, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨(abs_le.mp hh).1.trans h.1, h.2⟩)
      ((X.norm_tail_le _).trans hy)
  -- Values at one longitudinal end are negligible.
  have ho : ¬ Heart b.parcel (Xs edge) := by
    intro hg
    have he : Ev False := by
      evt [hg.small 1, hs.shape.wide_pos] with h hp
      dsimp only [Xs, edge] at h
      rw [X.norm_cons, Real.norm_eq_abs, abs_of_pos (by positivity),
        Nat.cast_one, one_mul, max_le_iff] at h
      linarith only [h.1, hp]
    exact he.exists.choose_spec
  have hn : K.Negl (u (X.cons (y 0) (Xs edge))) := by
    obtain ⟨_, hu⟩ := hu
    exact ((hu hy.time).slice.tail _ (box _ (.all Set.left_mem_uIcc)) ho).negl (by dust [])
  obtain ⟨_, hw⟩ := hs.weight w
  -- Integrate with angle fixed from there.
  suffices K.g.Dom (u (X.cons (y 0) (Xs (X.tail y 0)))) (b.d (y 0)^w * K.val ^ r) by
    simpa only [Xs, X.cons_tail]
  refine Dom.mvt_end (f := fun s => u (X.cons (y 0) (Xs s))) (s := edge)
    (by dust [hn, (hw hy.time).2]) ?_ ?_
  · have hh := (hs.shape.box_size hy.box).mono_left (Ev.all (norm_le_pi_norm _ 0))
    dust +zeta [hs.shape.width, hh]
  intro s hs
  have hz : Here b I (X.cons (y 0) (Xs s)) :=
    ⟨hy.time, by simpa only [X.tail_cons] using box s hs⟩
  refine ⟨_, ?_, hd (X.cons (y 0) (Xs s)) hz⟩
  evt [(hu.ucat hz).diff le_top] with h
  refine h.along_path (t := s) (p := fun t => X.cons (y 0) (Xs t)) (v := axis _ 1) ?_ rfl
  have he : axis (X 4) 1 = X.cons 0 (axis _ 0) := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact (hasDerivAt_const _ _).xcons (X.hasDerivAt_time ..)

private theorem Budget.of_close {E : Type} [NormedAddCommGroup E]
    {f g : ℋ (X 4 → E)} {w : ℝ} (h : Budget b I w r f) (hs : Sea b I)
    (hc : Absent b I (f-g)) :
    Budget b I w r g := by
  intro y hy
  have h1 := (absent_iff_budget hs w).mp hc r y hy
  simpa only [Pi.sub_apply, sub_sub_cancel] using (h y hy).sub h1

private def transverse [Cur] (b : Birth) (l : LF) (u : CLight) : CLight := fun y =>
  let a := (glass l).wave (b.com y)
  (∑ i : Fin 2, (2 * a.p.d i.succ) • b.pt i.succ.succ u y) +
    (low a (some 0)).mulVec (u y)

/-- Equivalent to `complement` on rollable profiles; this form exposes
the longitudinal derivative for estimating the velocity defect. -/
private def oppose [Cur] (b : Birth) (l : LF) (u : CLight) : CLight :=
  b.pt 0 u + velo b l u - A1_diff b l u

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

private theorem factor_oppose (hu : Rollable b I u) :
    Absent b I (residual b l u - oppose b l (defect b l u)) := by
  have e := hs.diff_accel1 hl (hs.roll_defect hl hu)
  refine ((hs.factor hl hu).minus e).by_eqn ?_
  intro
  simp only [complement, oppose]
  abel

variable {w : ℝ}

private theorem easy_terms (hu : Rollable b I u) (hb : Budget b I w r u) :
    Budget b I w (r + 0.4*p) (b.pt 0 u + velo b l u - transverse b l u) := by
  have hv : Budget b I w (r + 0.4*p) (velo b l u) := by
    unfold velo
    rw [← add_zero w]
    refine (hs.cp_cost hu hb (s := 0.3*p) ?_).mono (by price only)
    intro t ht x hx k hk
    simp only [Real.rpow_zero, one_mul]
    exact ((hs.sail ht).vel_mode (hl ht) hx hk).dom
  intro y hy
  simp only [transverse, Pi.add_apply, Pi.sub_apply]
  have hr := hu.renew_budget hs hb hy.time
  refine (Dom.add ?_ (hv _ hy)).sub (Dom.add ?_ ?_)
  · have ht := (hr.pt_zero hs.shape).slice.val hy.box
    simp only [X.cons_tail] at ht
    dust +defeq [ht, fastT_mag]
  · refine Dom.sum _ (fun i _ => ?_)
    have hi := (hr.pt_succ hs.shape i.succ).slice.val hy.box
    simp only [X.cons_tail] at hi
    dust +defeq [hi, hs.bd_d hl hy i.succ, hs.shape.tone_hi,
      ((hs.air hy.time).scale_tail i).1]
  · dust +defeq [hs.bd_low hl hy (some 0), hb y hy,
      mv_cost (low ((glass l).wave (b.com y)) (some 0)) (u y)]

private theorem improve (hu : Rollable b I u)
    (he : Budget b I (w-1) r (oppose b l u))
    (hb : Budget b I w (r + 0.4*p) u) :
    Budget b I w r u := by
  refine across hs hu ?_
  intro y hy
  have h1 : K.g.Dom ((2 * ((glass l).wave (b.com y)).p.d 0) • b.pt 1 u y)
      (b.d (y 0) ^ (w-1) * K.val ^ r) := by
    refine (((hs.easy_terms hl hu hb y hy).trans ?_).sub (he y hy)).congr ?_
    · dust +defeq [depth_pos b (y 0), (hs.air hy.time).1]
    evt []
    simp only [Pi.sub_apply, oppose, A1_diff, transverse, low]
    rw [Fin.sum_univ_succ (fun i : Fin 3 =>
      (2 * ((glass l).wave (b.com y)).p.d i) • b.pt i.succ u y)]
    abel
  have hd := (hl hy.time).content.drift (b.com y) ((hs.sail hy.time).at_box hy.box)
  have hz : Ev (b.pt 1 u y = (b.d (y 0))⁻¹ • pd 1 u y) := by
    evt [(hu.ucat hy).ev_one le_top] with h
    have e := b.pt_succ h 0
    rw [b.scale_zero] at e
    exact e
  dust +defeq [hd, hz, h1, depth_pos b (y 0)]

private theorem oppose_controls (hu : Rollable b I u)
    (he : Budget b I (w-1) r (oppose b l u)) :
    Budget b I w r u := by
  obtain ⟨s, hb⟩ := hu.budget hs w
  exact arch_back (fun r => Budget b I w r u) (d := 0.4*p) (by price only) s
    (fun _ h => hb.mono h) (fun _ h => hs.improve hl hu (he.mono h))

private theorem defect_est (hu : Rollable b I u)
    (he : Budget b I (w-1) r (residual b l u)) :
    Budget b I w r (defect b l u) :=
  hs.oppose_controls hl (hs.roll_defect hl hu)
    (he.of_close hs (hs.factor_oppose hl hu))

end Sea

-- end internal

/-! ## Recovery -/

namespace Sea
variable (hs : Sea b I) (hl : Bearing I l)
include hs hl

/-- Quantitative control of velocity defect via wave residual. -/
theorem recover_vel (hu : Rollable b I u)
    (hu_eqn : Budget b I (Source.m rates - 1) r (residual b l u)) :
    Budget b I (Source.m rates) (r + p) (b.pt 0 u - velo b l u) := /-impl-/
  (hs.defect_est hl hu hu_eqn).mono (by price only)

/-- Automatic selection of the branch, also with finite-precision error. -/
theorem recover (hu : Rollable b I u)
    (hu_eqn : Budget b I (Source.m rates - 1) r (residual b l u)) :
    Sized b I (r + p) (flow b l (note b l u)) := /-impl-/ by
  have hv := hs.note_budget hl (hs.roll_defect hl hu) (hs.defect_est hl hu hu_eqn)
  intro y hy
  have h := (hs.note_flow hl hu) y hy
  simp only [Pi.sub_apply] at h
  dust +defeq [hv y hy, h]

end Sea

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
