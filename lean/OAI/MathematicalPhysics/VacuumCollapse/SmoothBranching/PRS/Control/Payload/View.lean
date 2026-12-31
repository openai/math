module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Visit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Fragment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Propagate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# View through a zoom

Transfer at the focal aperture (PRS III.E), between the physical replay
and through-focus WKB modes. In body time angular labels, the device width
is a proper-time width; zooming rescales it, while the device still expects
time in units of that width. Fluxes and phases obey the same scaling as in
the manuscript's coordinate comparisons; in particular the density field
itself is re-indexed with **no** Jacobian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 50000

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

section

open _root_.Set _root_.Filter _root_.Matrix Ultra WJ EAlg Cyl
open Stab Stab.Laser Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef Stab.Port.Control
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Way} {i : UnitID}

/-! ## Aperture scale -/

lemma duty_relabel (hp : 0 < W.ζ i) {r l} :
    W.relabel i l ∈ duty r r ↔ l ∈ duty (r / W.ζ i) r := by
  change |W.ζ i * l.1| ≤ r ∧ _ ↔ _
  rw [abs_mul, abs_of_pos hp, ← le_div_iff₀' hp]
  rfl

/-- Device law in zoom units from the same law in chamber units. -/
lemma demands_zoom (hp : 0 < W.ζ i) {dev : Device} {r h Z y y'}
    (hn : dev.Nice r) (hd : dev.Demands h r r Z y)
    (he : ∀ l ∈ duty (r / W.ζ i) r, y (W.relabel i l) = W.ζ i * y' l) :
    dev.Demands h (r / W.ζ i) r (Z ∘ W.relabel i) y' := by
  obtain ⟨v, hc, hv, hd⟩ := hd
  let c := (W.ζ i)⁻¹
  have e (l : Label) : (l.1 / (r / W.ζ i), l.2) =
      ((W.relabel i l).1 / r, (W.relabel i l).2) :=
    Prod.ext (by dsimp [Way.relabel]; rw [div_div_eq_mul_div, mul_comm]) rfl
  refine ⟨c • v, hc.const_smul c, fun l hl => ?_, fun l => ?_⟩
  · rw [Pi.smul_apply, e, hv _ ((duty_relabel hp).mpr hl), he _ hl]
    exact inv_mul_cancel_left₀ hp.ne' _
  · rw [e, Function.comp_apply, div_eq_inv_mul, mul_assoc, hd, hn.smul hc, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_left_comm]

local notation "tier" => Budget.level 1

/-- Enough for duty to be contained well within the aperture in zoom coords,
and for width conversions and label masks to be tame. -/
structure Aperture (B : Budget) (W : Hy Way) (i : Hy UnitID) (r : Hy ℝ) : Prop where
  pos : Ev (0 < W.w i)
  tier_le : tier ≤ B
  fare : Way.Fare W i
  width : r ≺ W.ζ i

namespace Aperture

variable {B : Budget} {W : Hy Way} {i : Hy UnitID} {r : Hy ℝ}
variable (h : Aperture B W i r)
include h

lemma zoom_pos : Ev (0 < W.ζ i) := h.pos.mono fun hp => sq_pos_of_pos hp

lemma zoom : W.ζ i ≐[B] 1 :=
  ⟨h.fare.ζ.1.mono h.tier_le, h.fare.ζ.2.mono h.tier_le⟩

lemma width_small : r ≺ W.w i := by
  have := h.width
  unfold Way.ζ at this
  ugrow [this, h.fare.narrow]

lemma aperture (l : Hy Label) (hl : Ev (l ∈ duty r r)) : Near (𝓝 0) (W.size i l) := by
  have h₁ : l.1 ≲ r := .of_abs_le (hl.mono fun h => h.1.trans (le_abs_self _))
  have h₂ : rad l.2 ≲ r := by
    have := hl.mono fun h => (rad_le l.2).trans (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _))
    ugrow [this, Ev.of_forall (rad_nonneg l.2)]
  rw [near_zero_iff]
  unfold Way.size
  ugrow [h₁, h₂, h.width, h.width_small, h.pos, h.zoom_pos]

lemma inner : Ev (∀ l ∈ duty r r, W.size i l < 1) :=
  ev_forall.mpr fun l => ev_imp.mpr fun hl => (h.aperture l hl).mem (Iio_mem_nhds zero_lt_one)

lemma label {l : Hy Label} (hl : Ev (l ∈ W.labels i)) : ‖l‖ ≲[tier] 1 :=
  (tier).of_bound (h.fare.label hl)

lemma zoomLabel {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    TameAt B (W.zoomLabel i) l := (h.fare.zoomLabel (h.label hl)).mono_budget h.tier_le

omit h in
private lemma of_cd {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E → E'} (hf : ContDiff ℝ ∞ f) {x : Hy E} (hx : ‖x‖ ≲ 1) :
    TameAt B f x := by
  obtain ⟨M, hM⟩ := bound_one_iff.mp hx
  obtain ⟨y, hy⟩ := exists_near_of_norm_le (hM.mono fun h => (le_abs_self _).trans h)
  exact .of_near (.of_forall fun _ => hf.contDiffAt) hy

lemma size {l : Hy Label} (hl : Ev (l ∈ W.labels i)) :
    TameAt B (W.size i) l := (h.fare.size (h.label hl)).mono_budget h.tier_le

omit h in
private lemma tame_of {y : Hy (Label → ℝ)}
    (hy : ∀ l : Hy Label, TameAt B y l) : Tame B y :=
  ⟨(ev_forall.mpr fun l => (hy l).sm).mono fun hc => contDiff_iff_contDiffAt.mpr hc,
    fun l => (hy l).jet⟩

lemma mask {y : Hy (Label → ℝ)}
    (hy : ∀ l : Hy Label, Ev (W.size i l < 4) → TameAt B y l) :
    Tame B (fun l => Real.smoothTransition (2 - W.size i l) * y l) := by
  refine tame_of (fun l => ?_)
  by_cases he : Ev (W.size i l < 4)
  · have hi : Ev (l ∈ W.labels i) := he.mono fun h => h.trans (by norm_num)
    have hz : ‖2 - W.size i l‖ ≲ 1 := by
      refine bound_one_iff.mpr ⟨2, ?_⟩
      filter_upwards [he] with j he
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have : 0 ≤ W.size i l := by unfold Way.size; positivity
      constructor <;> linarith only [he, this]
    jgrow [of_cd (B := B) Real.smoothTransition.contDiff hz, h.size hi, hy l he]
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr he] with j hj
    have h : 2 < W.size i l := (by norm_num : (2 : ℝ) < 4).trans_le (le_of_not_gt hj)
    filter_upwards [(Way.cd_size _ _).continuous.continuousAt (Ioi_mem_nhds h)] with l hl
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hl)), zero_mul]

lemma emits {Z : Hy (Label → ℝ)} (hz : Emits B r r Z) :
    Emits B (r / W.ζ i) r (Z ∘ W.relabel i) := by
  refine ⟨tame_of (fun l => ?_), ?_⟩
  · have hg : TameAt B Z (W.relabel i l) :=
      ⟨hz.jets _, fun _ => hz.cd.mono fun h => h.contDiffAt⟩
    refine JAt.comp_centered (g := Z) (f := W.relabel i) hg ?_
    have hid : TameAt B (fun y => -l + y) l :=
      JAt.comp_add_left (-l) (JAt.id (by simp only [neg_add_cancel, norm_zero]; ugrow []))
    have ht : TameAt B (fun y => (W.ζ i * (-l + y).1, (-l + y).2)) l := by
      jgrow [h.zoom, hid]
    refine ht.congr (.of_forall (.of_forall fun y => ?_))
    dsimp only
    rw [add_comm (-l)]
    simp only [Way.relabel, Prod.mk_sub_mk, ← mul_sub]
    rw [← sub_eq_add_neg]
    rfl
  · filter_upwards [hz.support, h.zoom_pos] with j hs hp l hl
    exact (duty_relabel hp).mp (hs hl)

end Aperture

/-! ## Covariance of the phase readout -/

open Stab.Port
open Render (VField)

variable {d : VField}

local notation "Q" => W.inlet i (W.zoomParam d i)

section
local notation "A" => W.basis i
local notation "b" => W.basis i 0 0
local notation "m" => W.met i.origin

/-- Generator covariance. Time conversion is `ζ * A₀₀`; tangent `−g⁻¹ k`
and metric variation transform by A. Thus dividing by the zero
component of this tangent leaves a factor `A₀₀`. -/
lemma rate_scale (g : (Q).Core)
    (ha : (A).det ≠ 0) (hb : b ≠ 0)
    {X : V 4} (hl : W.ZoomLaws d i X) (hx : X ∈ (Q).c.diamond (Q).c.maxT) (hn : ‖X‖ ≤ 1)
    {z : Sky} (hz : z.1 = W.blow i X)
    (hk : (Q).c.k .back X = Aᵀ *ᵥ z.cov m)
    (hu : bil (m z.1)⁻¹ (z.cov m) (z.cov m) = 0) (w : Fabric) :
    (Q).rhs (W.load i w) X = b * (Signal.receive m z ⬝ᵥ w z.1) := by
  let v := -((Reduced.decode (W.zoomBase i X))⁻¹ *ᵥ (Q).c.k .back X)
  have ht : Reduced.decode (W.zoomBase i X) = pull (m z.1) A :=
    (g.metric hx).symm.trans (hz.symm ▸ W.zoomG_in i hn)
  have hv : A *ᵥ v = z.nullVec m := by
    unfold v; rw [ht, hk, mulVec_neg, raise_pull _ ha]
    rfl
  have hv₀ : z.nullVec m 0 = b * v 0 := by
    rw [← hv]
    simp [Way.basis, Way.basisMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  have hp : ((Q).c.lc X).a = Reduced.psym (W.zoomBase i X) := rfl
  have hp' : bil (Reduced.decode (W.zoomBase i X))⁻¹ ((Q).c.k .back X) ((Q).c.k .back X) = 0 := by
    rw [ht, hk, bil_inv_pull _ ha, hu]
  refine (ratio_physical _ hl.good hp hp' _).trans ?_
  change -(2 * v 0)⁻¹ * bil (fderiv ℝ Reduced.decode (W.zoomBase i X)
    (W.H i *ᵥ w (W.blow i X))) v v = _
  rw [hl.decode, bil_pull, hv, receive_physical, Way.base, ← hz]
  dsimp only
  rw [hv₀, mul_left_comm (2 : ℝ), mul_inv b _, ← mul_assoc _ (-_), mul_neg,
    mul_inv_cancel_left₀ hb]

end

open MeasureTheory

lemma edible_cv {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (h : W.span i ≠ 0) :
    IntervalIntegrable (fun t => f (W.blowTime i t)) volume a b ↔
    IntervalIntegrable f volume (W.blowTime i a) (W.blowTime i b) := by
  let m := W.span i
  let t₀ := W.time i
  have e (t) : W.blowTime i t = m * t + t₀ := add_comm ..
  simp only [e]
  conv => rhs; rw [← IntervalIntegrable.comp_add_right_iff,
    ← IntervalIntegrable.comp_mul_left_iff h]
  rw [mul_div_cancel_left₀ _ h, mul_div_cancel_left₀ _ h]

lemma eq_arc_ae {E : Type} {f g : ℝ → E} {a b : ℝ}
    (h : EqOn f g (uIoo a b)) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → f t = g t := by
  filter_upwards [Measure.ae_ne volume (max a b)] with t hne ht
  exact h ⟨ht.1, ht.2.lt_of_ne hne⟩

lemma short_cv {w : Fabric} {l : Label} (hn : W.span i ≠ 0)
    (ha : W.blowTime i ((Q).stamp .back) = W.seam i .back)
    (hb : W.blowTime i ((Q).c.clock l.1) = W.clock i (W.relabel i l).1)
    (he : ∀ t ∈ uIoo ((Q).stamp .back) ((Q).c.clock l.1),
      (Q).rhs (W.load i w) ((Q).point l t) =
        W.basis i 0 0 * W.rate i w (W.relabel i l) (W.blowTime i t))
    (hf : W.Edible i w (W.relabel i l) (W.seam i .back) (W.clock i (W.relabel i l).1)) :
    (Q).Edible (W.load i w) l ∧
      W.ζ i * (Q).readShort (W.load i w) l = W.short i w (W.relabel i l) := by
  have he := eq_arc_ae he
  rw [Way.Edible, ← ha, ← hb] at hf
  constructor
  · exact (((edible_cv hn).mpr hf).const_mul (W.basis i 0 0)).congr_ae
      (EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr he))
  · rw [Inlet.readShort, intervalIntegral.integral_congr_ae he,
      intervalIntegral.integral_const_mul, ← mul_assoc, ← Way.span]
    rw [Way.short, Way.read, ← ha, ← hb]
    simp only [Way.blowTime, intervalIntegral.integral_comp_add_mul _ hn,
      smul_eq_mul, mul_inv_cancel_left₀ hn]

/-! ## Scene

The affine comparison needs only the exact geometry at a single
aperture and its chamber.
-/

structure Scene (W : Way) (d : VField) (i : UnitID) : Prop where
  G : W.Good
  hi : W.has i
  eff : W.Effective d i
  wet : W.Wet i (W.zoomParam d i)

namespace Scene

variable (s : Scene W d i)
include s

lemma core : (Q).Core := s.G.inlet_core s.hi s.wet

open Way (maxT L)
variable {x X : V 4} {T : ℝ} {l : Label}

lemma dia_iff (hT : T ≤ maxT) : W.blow i X ∈ W.diamond i T ↔ X ∈ (Q).c.diamond T := by
  rw [← s.G.inlet_diamond s.hi (W.zoomParam d i) hT, s.G.zoom_blow s.hi]

lemma hole_iff : W.blow i X ∈ W.hole i ↔ X ∈ (Q).hole := by
  rw [← s.G.inlet_hole s.hi (W.zoomParam d i), s.G.zoom_blow s.hi]

lemma zoom_in (hx : x ∈ W.diamond i maxT) : ‖W.zoom i x‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hb := Way.dia_small hz
  have hb' : ‖z‖ < 0.1 := hb.trans (by norm_num [maxT, L])
  exact lt_of_le_of_lt (s.G.chart_bound s.hi (hb'.le.trans (by norm_num)))
    (by linarith only [hb'])

lemma dia_in (hx : X ∈ (Q).c.diamond maxT) : ‖X‖ < 1 := by
  rw [← s.G.zoom_blow s.hi X]
  exact s.zoom_in ((s.dia_iff le_rfl).mpr hx)

lemma world (hx : X ∈ (Q).c.diamond maxT) :
    (Q).c.toChart X = W.loc i (W.blow i X) := by
  rw [← s.G.inlet_toChart s.hi (W.zoomParam d i) ((s.dia_iff le_rfl).mpr hx),
    s.G.zoom_blow s.hi]

lemma seam : W.blowTime i ((Q).stamp .back) = W.seam i .back := by
  change W.blowTime i ((Q).c.clock ((-1) * (2 * L))) = _
  rw [s.G.inlet_clock s.hi _ (by norm_num [maxT, L]), s.G.blow_zoomTime s.hi]
  rfl

lemma clock (hl : l ∈ W.labels i) :
    W.blowTime i ((Q).c.clock (W.zoomLabel i l).1) = W.clock i l.1 := by
  have h : |(W.zoomLabel i l).1| ≤ maxT :=
    (s.G.label_time s.hi hl).le.trans (by norm_num [maxT, Way.tw, L])
  rw [s.G.inlet_clock s.hi _ h, s.G.blow_zoomTime s.hi, s.G.clock_stamp s.hi]
  rfl

lemma short_pass (hl : l ∈ W.labels i) {t}
    (ht : t ∈ Ioo (W.seam i .back) (W.clock i l.1)) :
    let x := W.place i.origin i l t
    W.On i.origin i l x ∧ x ∈ W.diamond i (8 * L) ∧ W.leg i.origin i l t = .back := by
  obtain ⟨ha, -, hb, -⟩ := s.G.diamond_seam_point s.hi hl .back
  have hp : W.Pass i.origin i l t :=
    ⟨s.hi, hl, ha.after.trans ht.1, fun _ => ht.2.ne⟩
  exact ⟨hp.on, s.G.diamond_segment ha Way.eight_le hb t
    (mem_uIcc.mpr (.inr ⟨ht.1.le, ht.2.le⟩)),
    (W.leg_back ..).mpr fun hout => ht.2.not_gt hout.2⟩

lemma short_blow (hl : l ∈ W.labels i) {t}
    (ht : t ∈ uIoo ((Q).stamp .back) ((Q).c.clock (W.zoomLabel i l).1)) :
    W.blowTime i t ∈ Ioo (W.seam i .back) (W.clock i l.1) ∧
    (Q).point (W.zoomLabel i l) t = W.zoom i (W.place i.origin i l (W.blowTime i t)) := by
  have hm := s.G.blowTime_mono s.hi
  have hc := (s.G.seams s.hi hl).1
  rw [← s.seam, ← s.clock hl, hm.lt_iff_lt] at hc
  rw [uIoo_of_lt hc] at ht
  have hp : W.blowTime i t ∈ Ioo (W.seam i .back) (W.clock i l.1) :=
    ⟨s.seam ▸ hm ht.1, s.clock hl ▸ hm ht.2⟩
  obtain ⟨ha, hb, -⟩ := s.short_pass hl hp
  refine ⟨hp, ?_⟩
  rw [← s.G.inlet_point (t := W.blowTime i t) s.hi (W.zoomParam d i) hl ha.after
      (W.diamond_mono _ Way.eight_le hb),
    s.G.zoom_blowTime s.hi]

variable [Bank.ZoomAPI]

lemma rate (hl : l ∈ W.labels i) {t}
    (ht : t ∈ uIoo ((Q).stamp .back) ((Q).c.clock (W.zoomLabel i l).1)) (w : Fabric) :
    (Q).rhs (W.load i w) ((Q).point (W.zoomLabel i l) t) =
      W.basis i 0 0 * W.rate i w l (W.blowTime i t) := by
  obtain ⟨hp, he⟩ := s.short_blow hl ht
  obtain ⟨ha, hb, hr⟩ := s.short_pass hl hp
  have hx := W.diamond_mono _ Way.eight_le hb
  have hn := s.zoom_in hx
  rw [he]
  refine rate_scale s.core (s.G.basis_det s.hi) (s.G.basis_pos s.hi).ne' (s.eff.laws hn)
    ((s.G.inlet_diamond s.hi _ le_rfl _).mpr hx) hn.le
    (z := W.sky i.origin i l (W.blowTime i t)) ?_ ?_ ?_ w
  · rw [s.G.blow_zoom s.hi, W.sky_place]
  · have := s.G.inlet_k ha hx (W.zoomParam d i)
    simpa only [W.place_time, hr, s.G.k_sky ha, Way.orientation, ite_true, one_smul] using this
  · have := s.G.k_null ha.lanes
    simpa only [s.G.k_sky ha, Way.orientation, ite_true, one_smul, W.place_time,
      W.sky_place] using this

/-- Phase reading up to the vertex. The field may be singular. -/
lemma short {w : Fabric} (hl : W.relabel i l ∈ W.labels i)
    (hf : W.Edible i w (W.relabel i l) (W.seam i .back) (W.clock i (W.relabel i l).1)) :
    (Q).Edible (W.load i w) l ∧
      W.ζ i * (Q).readShort (W.load i w) l = W.short i w (W.relabel i l) := by
  have hc := s.clock hl
  rw [s.G.zoomLabel_relabel s.hi] at hc
  refine short_cv (s.G.span_pos s.hi).ne' s.seam hc (fun t ht => ?_) hf
  rw [← s.G.zoomLabel_relabel s.hi l] at ht
  have := s.rate hl ht w
  rwa [s.G.zoomLabel_relabel s.hi] at this

/-! ## Emission and source -/

lemma emit_lane (hx : x ∈ W.diamond i maxT) (Z : Label → ℝ)
    (ha : W.On i.origin i l x) (hb : W.clock i l.1 < x 0) :
    W.acc i (W.emission i Z) (W.zoom i x) =
      (Q).emission (Z ∘ W.relabel i) (W.zoom i x) := by
  have hr := (W.leg_out ..).mpr ⟨rfl, hb⟩
  have hon : (Q).On .out (W.zoomLabel i l) (W.zoom i x) :=
    (s.G.inlet_on s.hi _ _ _ hx).mpr ⟨ha, hr⟩
  have hk := s.G.inlet_k ha hx (W.zoomParam d i)
  rw [hr] at hk
  rw [Way.acc, Way.load, s.G.blow_zoom s.hi, s.G.emission_on ha hb, mulVec_smul,
    Inlet.emission_on _ hon, Function.comp_apply, s.G.relabel_zoomLabel s.hi, hk,
    s.G.inlet_flux ha hx]
  rw [show (Q).c.base = W.zoomBase i from rfl, (s.eff.laws (s.zoom_in hx)).emit,
    s.G.blow_zoom s.hi, smul_smul, smul_smul, Way.span, mul_pow, mul_assoc, mul_assoc,
    mul_assoc, mul_comm (W.basis i 0 0 ^ 2), mul_assoc]

/-- Density emitted in chamber coordinates, under acceleration conversion
to zoom coordinates. -/
lemma emits (hX : X ∈ (Q).c.diamond maxT) (Z : Label → ℝ) :
    W.acc i (W.emission i Z) X = (Q).emission (Z ∘ W.relabel i) X := by
  have hx := (s.dia_iff le_rfl).mpr hX
  rw [← s.G.zoom_blow s.hi X]
  generalize W.blow i X = x at *
  by_cases ha : ∃ l, W.On i.origin i l x ∧ W.clock i l.1 < x 0
  · obtain ⟨l, h, h'⟩ := ha
    exact s.emit_lane hx Z h h'
  push Not at ha
  have h (l) : ¬(Q).On .out l (W.zoom i x) := by
    intro h
    obtain ⟨hb, hc⟩ := (s.G.inlet_on' s.hi _ _ _ hx).mp h
    exact (ha _ hb).not_gt ((W.leg_out ..).mp hc).2
  rw [Way.acc, Way.load, s.G.blow_zoom s.hi, Way.emission_off (fun _ hb => (ha _ hb).not_gt),
    mulVec_zero, smul_zero, Inlet.emission, ite_eq_right (h _)]

end Scene

/-- The acceleration operator in chamber coordinates. We can use an
extension away from the interior; only its values on the core matter here. -/
def Exact (W : Way) (d : VField) (i : UnitID) (P : V 4 → LC (Fin 10) ℝ) : Prop :=
  ∀ x, rad (sp x) ≤ 0.121 → P x = House.outP i.origin W.g d x

open Way (maxT L)

namespace Scene
variable (s : Scene W d i) {X : V 4} [Bank.ZoomAPI] {P : V 4 → LC (Fin 10) ℝ}
include s

lemma act (hP : Exact W d i P) (hx : X ∈ (Q).c.diamond maxT)
    {v : Fabric} (hv : ContDiffAt ℝ ∞ v (W.blow i X)) :
    (Q).c.mean (W.load i v) X = W.acc i (Shard.act P v) X := by
  have hn := s.dia_in hx
  refine ((s.eff.laws hn).load
    (hv.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top))).trans ?_
  simp only [Way.acc, Way.load, Shard.act, hP _ (s.eff.core _ hn)]

end Scene

lemma fifteen_le : 15 * L ≤ maxT := by norm_num [maxT, L]

lemma load_add (W : Way) (i : UnitID) (w p : Fabric) :
    W.load i (w + p) = W.load i w + W.load i p :=
  funext fun _ => mulVec_add ..

/-! ## Receipt for a node -/

/-- Data for physical replay: discrepancy between initial and provisional
phase at the backward seam, in chamber units. -/
def offset (W : Way) (d : VField) (i : UnitID) (φ₀ φₚ : V 4 → ℝ) : Label → ℝ :=
  fun l => Real.smoothTransition (2 - W.size i l) *
    (W.ζ i * (φ₀ - φₚ) ((W.inlet i (W.zoomParam d i)).seam .back (W.zoomLabel i l)))

section

variable (W d i)

/-- Interior part of the physical Replay reply. -/
structure Cue (P : V 4 → LC (Fin 10) ℝ) (dev : Device) (h r T : ℝ)
    (F f : Fabric) (φ₀ φₚ φ : V 4 → ℝ) (w p : Fabric) (Z : Label → ℝ) : Prop where
  cd : ContDiff ℝ ∞ w
  demand : dev.Demands h r r Z (offset W d i φ₀ φₚ + W.long i w + W.short i p)
  chamber (ξ) : punct (15 * L) ξ →
    let x := W.chart i ξ
    Shard.act P (w + p) x = F x + W.emission i Z x
  edible (l) : l ∈ W.labels i → W.Edible i w l (W.kick i.origin i) (W.clock i l.1)
  matches_source : EqOn (W.acc i F) f ((Q).c.diamond T)
  pay (l) : (Q).size l < 4 →
    W.ζ i * (φ - φ₀) ((Q).seam .back l) =
      W.read i w (W.relabel i l) (W.kick i.origin i) (W.seam i .back)

end

namespace Cue

variable [Bank.ZoomAPI] {P dev h r T F f φ₀ φₚ φ w p Z}
variable (C : Cue W i d P dev h r T F f φ₀ φₚ φ w p Z) (s : Scene W d i)
include C s

lemma solve (hP : Exact W d i P) (hT : T ≤ 15 * L)
    (hp : ∀ ξ, punct (15 * L) ξ → ContDiffAt ℝ ∞ p (W.chart i ξ))
    {X} (hx : X ∈ (Q).c.diamond T) (hoff : sp ((Q).c.toChart X) ≠ 0) :
    (Q).c.mean (W.load i w + W.load i p) X = f X + (Q).emission (Z ∘ W.relabel i) X := by
  have h15 := (Q).c.diamond_mono hT hx
  have hmax := (Q).c.diamond_mono fifteen_le h15
  obtain ⟨ha, hb⟩ := s.G.diamond_loc s.hi fifteen_le _ ((s.dia_iff fifteen_le).mpr h15)
  rw [s.world hmax] at hoff
  have hz : punct (15 * L) (W.loc i (W.blow i X)) :=
    ⟨ha, (rad_nonneg _).lt_of_ne (Ne.symm (mt rad_eq_zero.mp hoff))⟩
  have he := C.chamber _ hz
  dsimp only at he; rw [hb] at he
  have hc := (C.cd.contDiffAt.add (hp _ hz))
  rw [hb] at hc
  rw [← load_add, s.act (v := w + p) hP hmax hc, ← C.matches_source hx, ← s.emits hmax]
  simp only [Way.acc, Way.load, he, mulVec_add, smul_add]

/-- Exact reading balance. Long regular = kick-to-seam + short regular.
The exterior pays for kick-to-seam by changing the phase at the seam.
The pole occurs only on the short piece. -/
lemma balance (hp : ∀ l ∈ W.labels i, W.Edible i p l (W.seam i .back) (W.clock i l.1))
    (l) (hl : W.size i (W.relabel i l) < 1) :
    (Q).Edible (W.load i w + W.load i p) l ∧
    (offset W d i φ₀ φₚ + W.long i w + W.short i p) (W.relabel i l) =
      W.ζ i * ((φ - φₚ) ((Q).seam .back l) + (Q).readShort (W.load i w + W.load i p) l) := by
  rw [← load_add]
  have hs : W.relabel i l ∈ W.labels i := hl.trans (by norm_num)
  have ha := (s.G.kick_seam s.hi).le
  have hb := (s.G.seams s.hi hs).1.le
  have hc := ha.trans hb
  have he : W.Edible i w (W.relabel i l) (W.kick i.origin i) (W.seam i .back) :=
    IntervalIntegrable.mono_set (C.edible _ hs) (by
      rw [uIcc_of_le ha, uIcc_of_le hc]; exact Icc_subset_Icc_right hb)
  have he' : W.Edible i w (W.relabel i l) (W.seam i .back) (W.clock i (W.relabel i l).1) :=
    IntervalIntegrable.mono_set (C.edible _ hs) (by
      rw [uIcc_of_le hb, uIcc_of_le hc]; exact Icc_subset_Icc_left ha)
  obtain ⟨hf, hg⟩ := s.short hs (he'.add (hp _ hs))
  refine ⟨hf, ?_⟩
  have hz : (Q).size l < 4 := by
    rw [← s.G.zoomLabel_relabel s.hi l, W.inlet_size]
    exact hl.trans (by norm_num)

  rw [mul_add, hg]
  simp only [Pi.add_apply, offset, s.G.zoomLabel_relabel s.hi, Way.long, Way.short]
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hl]), one_mul, ← Way.read_trans he he',
    Way.read_add he' (hp _ hs), ← C.pay _ hz, ← add_assoc, ← mul_add, Pi.sub_apply, Pi.sub_apply,
    Pi.sub_apply, add_comm (_ - _) (_ - _), sub_add_sub_cancel, add_assoc]

lemma demands (hn : dev.Nice r)
    (hp : ∀ l ∈ W.labels i, W.Edible i p l (W.seam i .back) (W.clock i l.1))
    (hs : ∀ l ∈ duty r r, W.size i l < 1) :
    (∀ l ∈ duty (r / W.ζ i) r, (Q).Edible (W.load i w + W.load i p) l) ∧
      dev.Demands h (r / W.ζ i) r (Z ∘ W.relabel i)
        ((φ - φₚ) ∘ (Q).seam .back + (Q).readShort (W.load i w + W.load i p)) := by
  have hz := s.G.ζ_pos s.hi
  have e (l) (hl : l ∈ duty (r / W.ζ i) r) := C.balance s hp l (hs _ ((duty_relabel hz).mpr hl))
  exact ⟨fun l hl => (e l hl).1, demands_zoom hz hn C.demand fun l hl => (e l hl).2⟩

end Cue

/-! ## Reduced aperture, with estimates -/

/-- Environment for transfer through a zoom. Includes both the exact scene
and the zoom estimates needed here. -/
structure Pane (Ω : Scale) (W : Hy Way) (d : Hy VField)
    (P : Hy (V 4 → LC (Fin 10) ℝ)) (i : Hy UnitID) (r : Hy ℝ) : Prop
    extends Aperture Ω.sub W i r where
  scene : Ev (Scene W d i)
  exact : Ev (Exact W d i P)
  core : (Harbor.mk (W.inlet i (W.zoomParam d i)) L Ω).Core
  H : ‖W.H i‖ ≲[Ω.sub] 1
  inv : ‖(W.H i)⁻¹‖ ≲[Ω.sub] 1

namespace Pane

variable {Ω : Scale} {W : Hy Way} {d : Hy VField}
    {P : Hy (V 4 → LC (Fin 10) ℝ)} {i : Hy UnitID} {r : Hy ℝ}
variable (g : Pane Ω W d P i r)
include g

local notation "q" => W.inlet i (W.zoomParam d i)
local notation "hvr" => Harbor.mk q L Ω

lemma offset_tame [Tram] {T} (hT : Games.Range L T) {φ₀ φₚ : Hy (V 4 → ℝ)}
    (a : Games.TameOn Ω.sub ((q).overlap T ∩ (q).lane .back 10) φ₀)
    (b : Games.TameOn Ω.sub ((q).overlap T ∩ (q).lane .back 12) φₚ) :
    Tame Ω.sub (offset W d i φ₀ φₚ) := by
  unfold offset
  apply g.mask
  intro l hl
  let l' : Hy Label := W.zoomLabel i l
  have hm : Ev (l ∈ W.labels i) := hl.mono fun h => h.trans (by norm_num)
  have hm' : Ev (l' ∈ (q).labels) := hm
  have hs := Tram.seam_tame g.core .back Ω.sub hm'
  have hon {n : ℝ} (hn : 4 ≤ n) : Ev ((q).seam .back l' ∈ (q).overlap T ∩ (q).lane .back n) := by
    filter_upwards [g.scene, hm', hl] with j s hm hl
    exact ⟨Tram.seam_overlap s.core _ hT hm, l', Tram.seam_on s.core _ hm, hl.trans_le hn⟩
  have hv := (a _ (hon (by norm_num))).sub (b _ (hon (by norm_num)))
  have hx : TameAt Ω.sub (fun l => (φ₀ - φₚ) ((q).seam .back (W.zoomLabel i l))) l :=
    (g.zoomLabel hm).comp_left (hs.comp_left hv)
  jgrow [hx, g.zoom]

lemma load_axis {p : Hy Fabric} (h : Axis Ω.sub (15 * L) (p ∘ W.chart i)) :
    Axis Ω.sub (15 * L) (W.load i p ∘ (q).c.chart) := by
  apply (Axis.bilinear mulVecB (.const g.H) h).congr
  filter_upwards [g.scene] with j s ξ hξ
  rw [Function.comp_apply, Function.comp_apply, s.G.inlet_chart s.hi _
    ((dia_time hξ.1).le.trans fifteen_le), Way.load, s.G.blow_zoom s.hi]
  rfl

omit g in
lemma recenter {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E} {a : Hy F} {f : Hy (E → F)}
    {B : Budget} (h : TameAt B (fun y => f y - a) x) :
    TameAt B (fun y => f y - f x) x :=
  (h.sub (.const h.val)).congr (.of_forall (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm))

lemma load_tame {w : Hy Fabric} (h : Games.TameOn Ω.sub (W.tile i) w) :
    Games.TameOn Ω.sub ((q).c.diamond (15 * L)) (W.load i w) := by
  intro X hx
  have ht : Ev (W.blow i X ∈ W.tile i) := by
    filter_upwards [g.scene, hx] with j s hx using
      s.G.diamond_tile s.hi fifteen_le ((s.dia_iff fifteen_le).mpr hx)
  have hb : ‖X‖ ≲[tier] 1 := by
    have : Ev (‖X‖ ≤ 1) := by
      filter_upwards [g.scene, ht] with j s ht using (s.G.blow_mem_tile_iff s.hi X).mp ht
    ugrow [this]
  have hw : TameAt Ω.sub (fun y => w (W.blow i y)) X :=
    (h _ ht).comp_centered ((recenter (g.fare.blow hb)).mono_budget g.tier_le)
  simpa only [one_mul] using! JAt.bilinear mulVecB (.const g.H) hw

lemma pole_transfer {p : Hy Fabric} (h : Way.Pole W i Ω.sub p) :
    Ev (Function.support (W.load i p) ⊆ (q).hole) ∧
    ∀ X : Hy (V 4), Ev (W.load i p X ≠ 0) → Near (𝓝 0) ((q).c.toChart X) := by
  have ht : Ev (∀ X, W.load i p X ≠ 0 → p (W.blow i X) ≠ 0 ∧ X ∈ (q).hole ∧
      W.loc i (W.blow i X) = (q).c.toChart X) := by
    filter_upwards [g.scene, h.support] with j s hs X hx
    have he : p (W.blow i X) ≠ 0 := fun he => hx (by rw [Way.load, he, mulVec_zero])
    have hd := W.diamond_mono i Way.eight_le (W.hole_diamond _ (hs he))
    exact ⟨he, s.hole_iff.mp (hs he), (s.world ((s.dia_iff le_rfl).mp hd)).symm⟩
  refine ⟨ht.mono (fun h _ hx => (h _ hx).2.1), fun X hx => ?_⟩
  have := (ht.and hx).mono fun h => h.1 _ h.2
  exact (h.tiny _ (this.mono fun h => h.1)).congr (this.mono fun h => h.2.2)

omit g in
lemma emits_congr {B : Budget} {r t : Hy ℝ} {Z Z' : Hy (Label → ℝ)}
    (h : Emits B t r Z) (he : Ev (Z' = Z)) : Emits B t r Z' := by
  refine ⟨Aperture.tame_of (fun l => ?_), ?_⟩
  · have hx : TameAt B Z l := ⟨h.jets _, fun _ => h.cd.mono fun h => h.contDiffAt⟩
    exact hx.congr (he.mono fun h => EventuallyEq.of_eq h)
  · filter_upwards [h.support, he] with j hs he
    rwa [he]

/-- Interior receipt for zoom data, from a chamber reply at one node. -/
lemma receives [Bank.ZoomAPI]
    {dev : Hy Device} {T : ℝ} {h : Hy ℝ} {F f w p v : Hy Fabric}
    {Z D : Hy (Label → ℝ)} {φ₀ φₚ φ : Hy (V 4 → ℝ)}
    (hT : Games.Range L T) (hn : Ev (dev.Nice r))
    (C : Ev (Cue W i d P dev h r T F f φ₀ φₚ φ w p Z))
    (hw : Games.TameOn Ω.sub (W.tile i) w)
    (hp : Way.Pole W i Ω.sub p) (hz : Emits Ω.sub r r Z)
    (ev : Ev (v = W.load i w)) (ed : Ev (D = Z ∘ W.relabel i)) :
    receipt hvr (r / W.ζ i) r dev h T f φₚ ⟨v, W.load i p, D, φ⟩ := by
  obtain ⟨hs, ht⟩ := g.pole_transfer hp

  have hd : Ev (
      (∀ l ∈ duty (r / W.ζ i) r, (q).Edible (v + W.load i p) l) ∧
      dev.Demands h (r / W.ζ i) r D
        ((φ - φₚ) ∘ (q).seam .back + (q).readShort (v + W.load i p))) := by
    filter_upwards [C, g.scene, hn, hp.edible, g.inner, ev, ed] with j c s hn hp hi ev ed
    rw [ev, ed]
    exact c.demands s hn hp hi
  refine ⟨⟨fun X hx => ?_, g.load_axis hp.axis, hs, ht, emits_congr (g.emits hz) ed,
    ?_, hd.mono (fun h => h.1)⟩, hd.mono (fun h => h.2)⟩
  · exact (g.load_tame hw X hx).congr (ev.mono fun h => EventuallyEq.of_eq h)
  · filter_upwards [C, g.scene, g.exact, hp.smooth, ev, ed] with j c s he hp ev ed X hx hoff
    rw [ev, ed]
    exact c.solve s he hT.2.le hp hx hoff

end Pane

/-! ## A singular torch

To provide replay data we transport a singular local solution *out* of
zoom coordinates. It is supported near the axis in a small hole and
its wave operator regularly corrects the emission.
-/

structure WickCore (q : Inlet) (Z : Label → ℝ) (v h : Fabric) : Prop where
  support : Function.support v ⊆ q.hole
  inside {X} : X ∈ q.c.diamond (8 * q.c.L) → sp (q.c.toChart X) ≠ 0 →
    ContDiffAt ℝ ∞ v X ∧ h X + q.c.mean v X = q.emission Z X
  regular {X} : X ∈ q.c.diamond (8 * q.c.L) → ContDiffAt ℝ ∞ h X

/-- In zoom coordinates a singular local field removes the singularity;
the regular solver will solve with a different (regular) right-hand side
in this patch. -/
structure Wick (H : Harbor) (Z : Hy (Label → ℝ)) (v h : Hy Fabric) : Prop where
  core : Ev (WickCore H.q Z v h)
  tame : Games.TameOn H.ω.sub (H.q.c.diamond (8 * H.L)) h
  axis : Axis H.ω.sub (15 * H.L) (v ∘ H.q.c.chart)
  tiny (X : Hy (V 4)) : Ev (v X ≠ 0) → Near (𝓝 0) (H.q.c.toChart X)

def SmoothOutside (W : Way) (i : UnitID) (Z : Label → ℝ) : Prop :=
  ∀ x, x ∉ W.hole i → ContDiffAt ℝ ∞ (W.emission i Z) x

structure Flame (W : Way) (P : V 4 → LC (Fin 10) ℝ) (i : UnitID)
    (Z : Label → ℝ) (p g : Fabric) : Prop where
  support : Function.support p ⊆ W.hole i
  smooth (ξ) : punct (15 * L) ξ → ContDiffAt ℝ ∞ p (W.chart i ξ)
  inside (ξ) : punct (15 * L) ξ →
    let x := W.chart i ξ
    g x + Shard.act P p x = W.emission i Z x
  regular : ContDiff ℝ ∞ g
  outside (x) : x ∉ W.hole i → g x = W.emission i Z x

/-- In chamber coordinates a singular local field and a regular right-hand
side. Their equation here is punctured (see `Flame`);
the sender proof will use these bounds to cross the axis. -/
structure Torch (Ω : Scale) (W : Hy Way) (P : Hy (V 4 → LC (Fin 10) ℝ))
    (i : Hy UnitID) (Z : Hy (Label → ℝ)) (p g : Hy Fabric) : Prop where
  core : Ev (Flame W P i Z p g)
  tame : Games.TameOn Ω.sub (W.hole i) g
  axis : Axis Ω.sub (15 * L) (p ∘ W.chart i)
  tiny (x : Hy (V 4)) : Ev (p x ≠ 0) → Near (𝓝 0) (W.loc i x)

def unload (W : Way) (i : UnitID) (v : Fabric) : Fabric :=
  fun x => (W.H i)⁻¹ *ᵥ v (W.zoom i x)

def unacc (W : Way) (i : UnitID) (h : Fabric) : Fabric :=
  fun x => (W.span i ^ 2)⁻¹ • unload W i h x

open scoped Classical in
def fuse (W : Way) (i : UnitID) (Z : Label → ℝ) (h : Fabric) : Fabric :=
  fun x => if x ∈ W.diamond i (8 * L) then unacc W i h x else W.emission i Z x

lemma hole_closed (G : W.Good) (hi : W.has i) : IsClosed (W.hole i) := by
  have e : W.hole i = W.tile i \ W.exterior i.origin := by
    ext x
    exact ⟨fun hx => ⟨G.hole_tile hi hx, fun he => he.2 i hi rfl hx⟩,
      fun hx => of_not_not fun he => hx.2 ((G.tile_exterior hi hx.1).mpr he)⟩
  rw [e]
  exact (G.tile_compact hi).isClosed.sdiff (G.exterior_open _)

lemma off_hole (G : W.Good) (hi : W.has i)
    {v : Fabric} (hv : Function.support v ⊆ W.hole i) {x} (hx : x ∉ W.hole i) :
    v =ᶠ[𝓝 x] 0 := by
  filter_upwards [(hole_closed G hi).isOpen_compl.mem_nhds hx] with y hy using
    of_not_not fun h => hy (hv h)

namespace Scene
variable (s : Scene W d i) {Z : Label → ℝ} {v h : Fabric} {x : V 4}
include s

lemma unload_support (hv : Function.support v ⊆ (Q).hole) :
    Function.support (unload W i v) ⊆ W.hole i := by
  intro x hx
  apply (s.G.inlet_hole s.hi (W.zoomParam d i) x).mp
  apply hv
  exact fun e => hx (by rw [unload, e, mulVec_zero])

variable [Bank.ZoomAPI]

lemma H_unit : IsUnit (W.H i).det :=
  isUnit_iff_ne_zero.mpr (s.eff.laws (z := 0) (by simp)).H_det

lemma load_unload : W.load i (unload W i v) = v := by
  funext X
  rw [Way.load, unload, s.G.zoom_blow s.hi, mulVec_mulVec,
    mul_nonsing_inv _ s.H_unit, one_mulVec]

lemma acc_unacc : W.acc i (unacc W i h) = h := by
  funext X
  rw [Way.acc, Way.load, unacc, mulVec_smul, smul_inv_smul₀ (pow_ne_zero _ (s.G.span_pos s.hi).ne')]
  exact congrFun s.load_unload X

variable {P : V 4 → LC (Fin 10) ℝ}
variable (w : WickCore (W.inlet i (W.zoomParam d i)) (Z ∘ W.relabel i) v h)
include w

omit [Bank.ZoomAPI] in
lemma unacc_cd (hx : x ∈ W.diamond i (8 * L)) : ContDiffAt ℝ ∞ (unacc W i h) x :=
  (contDiffAt_const (c := (W.span i ^ 2)⁻¹)).smul ((mulVecB (W.H i)⁻¹).contDiff.contDiffAt.comp _
    ((w.regular ((s.G.inlet_diamond s.hi _ Way.eight_le _).mpr hx)).comp _
      (W.cd_zoom i).contDiffAt))

lemma wick_inside (he : Exact W d i P) (hx : x ∈ W.diamond i (8 * L))
    (ho : sp (W.loc i x) ≠ 0) :
    ContDiffAt ℝ ∞ (unload W i v) x ∧
      unacc W i h x + Shard.act P (unload W i v) x = W.emission i Z x := by
  rw [← s.G.inlet_toChart s.hi (W.zoomParam d i) (W.diamond_mono i Way.eight_le hx)] at ho
  have hx' := (s.G.inlet_diamond s.hi (W.zoomParam d i) Way.eight_le _).mpr hx
  have hX := (Q).c.diamond_mono Way.eight_le hx'
  obtain ⟨hc, hw⟩ := w.inside hx' ho
  have cu : ContDiffAt ℝ ∞ (unload W i v) x :=
    (mulVecB (W.H i)⁻¹).contDiff.contDiffAt.comp _ (hc.comp _ (W.cd_zoom i).contDiffAt)
  refine ⟨cu, ?_⟩
  rw [← s.acc_unacc (h := h), ← s.load_unload (v := v), s.act he hX (by rwa [s.G.blow_zoom s.hi]),
    ← s.emits hX] at hw
  simp only [Way.acc, Way.load, s.G.blow_zoom s.hi, ← smul_add, ← mulVec_add] at hw

  exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr s.H_unit)
    ((smul_right_inj (pow_ne_zero _ (s.G.span_pos s.hi).ne')).mp hw)

omit w [Bank.ZoomAPI] in
lemma frequently_off (hx : x ∈ W.diamond i (8 * L)) : ∃ᶠ y in 𝓝 x, sp (W.loc i y) ≠ 0 := by
  by_cases h : sp (W.loc i x) ≠ 0
  · exact fun hf => hf.self_of_nhds h
  have he := not_not.mp h
  obtain ⟨hz, hl⟩ := s.G.diamond_loc s.hi Way.eight_le _ hx
  let t := W.loc i x 0
  have h0 : tx t 0 = W.loc i x := by rw [← he, tx_sp]
  have ht : |t| ≤ 2 := (dia_time hz).le.trans (by norm_num [L])
  let f := W.chart i ∘ tx t
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 x) := by
    have : f 0 = x := (congrArg _ h0).trans hl
    have hc : ContinuousAt (tx t : V 3 → V 4) 0 := continuousAt_const.tx continuousAt_id
    have h' : ContinuousAt f 0 :=
      (s.G.chart_cd s.hi (z := tx t 0) ht).continuousAt.comp hc
    exact this ▸ h'.continuousWithinAt
  refine hf.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold f
  rw [Function.comp_apply, s.G.loc_chart s.hi (z := tx t z) ht, sp_tx]
  exact hz

/-- Regular right-hand side agrees with emission off-hole: evident in the
exterior away from the axis, hence also on the axis by continuity. -/
lemma fuse_outside (he : Exact W d i P) (hc : SmoothOutside W i Z) (ho : x ∉ W.hole i) :
    fuse W i Z h x = W.emission i Z x := by
  by_cases hx : x ∈ W.diamond i (8 * L)
  swap
  · exact ite_eq_right hx
  rw [fuse, ite_eq_left hx]
  refine tendsto_nhds_unique_of_frequently_eq (s.unacc_cd w hx).continuousAt
    (hc _ ho).continuousAt ?_
  have h := (s.frequently_off hx).and_eventually
    (inter_mem ((s.G.diamond_open s.hi Way.eight_le).mem_nhds hx)
      ((hole_closed s.G s.hi).isOpen_compl.mem_nhds ho))
  refine h.mono ?_
  rintro y ⟨hoff, hy, ho⟩
  have eq := (s.wick_inside w he hy hoff).2
  have hz := off_hole s.G s.hi (s.unload_support w.support) ho
  rwa [Shard.act_congr rfl hz, Shard.act_zero, Pi.zero_apply, add_zero] at eq

omit w [Bank.ZoomAPI] in
lemma fuse_inside (hx : x ∈ W.diamond i (8 * L)) :
    fuse W i Z h =ᶠ[𝓝 x] unacc W i h := by
  filter_upwards [(s.G.diamond_open s.hi Way.eight_le).mem_nhds hx] with y hy
  exact ite_eq_left hy

lemma flame (he : Exact W d i P) (hc : SmoothOutside W i Z) :
    Flame W P i Z (unload W i v) (fuse W i Z h) := by
  have hs := s.unload_support w.support
  have hin ξ (hz : punct (15 * L) ξ) :
      let x := W.chart i ξ
      ContDiffAt ℝ ∞ (unload W i v) x ∧
      fuse W i Z h x + Shard.act P (unload W i v) x = W.emission i Z x := by
    intro x
    by_cases hx : x ∈ W.hole i
    · have hd := W.hole_diamond _ hx
      rw [(s.fuse_inside hd).self_of_nhds]
      apply s.wick_inside w he hd
      rw [show x = W.chart i ξ from rfl,
        s.G.loc_chart s.hi ((dia_time hz.1).le.trans (by norm_num [L]))]
      exact rad_pos_iff.mp hz.2
    · have h₀ := off_hole s.G s.hi hs hx
      refine ⟨contDiffAt_const.congr_of_eventuallyEq h₀, ?_⟩
      rw [Shard.act_congr rfl h₀, Shard.act_zero, Pi.zero_apply, add_zero]
      exact s.fuse_outside w he hc hx
  refine ⟨hs, fun ξ hz => (hin ξ hz).1, fun ξ hz => (hin ξ hz).2, ?_,
    fun _ hx => s.fuse_outside w he hc hx⟩
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ W.hole i
  · have hd := W.hole_diamond _ hx
    exact (s.unacc_cd w hd).congr_of_eventuallyEq (s.fuse_inside hd)
  · apply (hc _ hx).congr_of_eventuallyEq
    filter_upwards [(hole_closed s.G s.hi).isOpen_compl.mem_nhds hx] with y hy
      using s.fuse_outside w he hc hy

end Scene

namespace Pane

variable {Ω : Scale} {W : Hy Way} {d : Hy VField}
    {P : Hy (V 4 → LC (Fin 10) ℝ)} {i : Hy UnitID} {r : Hy ℝ}
variable (g : Pane Ω W d P i r)
include g

local notation "q" => W.inlet i (W.zoomParam d i)

lemma zoom_tame {x : Hy (V 4)} (hx : Ev (x ∈ W.tile i)) :
    TameAt Ω.sub (W.zoom i) x := by
  have hb : ‖W.zoom i x‖ ≲[tier] 1 := by
    have : Ev (‖W.zoom i x‖ ≤ 1) := hx
    ugrow [this]
  have ht : ‖x - W.event i‖ ≲[tier] 1 :=
    (Budget.Bound.of_ev_eq (g.scene.mono fun s =>
      congrArg (fun y => ‖y - W.event i‖) (s.G.blow_zoom s.hi x).symm)).trans (g.fare.blow hb).val
  exact (g.fare.zoom ht).mono_budget g.tier_le

/-- Transfer a singular solution to the chamber. -/
lemma torch [Bank.ZoomAPI] {Z : Hy (Label → ℝ)} {v h : Hy Fabric}
    (w : Wick ⟨q, L, Ω⟩ (Z ∘ W.relabel i) v h)
    (hc : Ev (SmoothOutside W i Z)) :
    Torch Ω W P i Z (unload W i v) (fuse W i Z h) := by
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · filter_upwards [g.scene, g.exact, w.core, hc] with j s he w hc using s.flame w he hc
  · have ht : Ev (x ∈ W.tile i) :=
      (g.scene.and hx).mono fun ⟨s, h⟩ => s.G.hole_tile s.hi h
    have hd : Ev (W.zoom i x ∈ (q).c.diamond (8 * L)) :=
      (g.scene.and hx).mono fun ⟨s, h⟩ =>
        (s.G.inlet_diamond s.hi _ Way.eight_le _).mpr (W.hole_diamond _ h)
    have hu : TameAt Ω.sub (unload W i h) x := by
      simpa only [one_mul] using!
        JAt.bilinear mulVecB (.const g.inv) ((g.zoom_tame ht).comp_left (w.tame _ hd))
    have hb : 1 ≲[Ω.sub] W.span i := g.fare.span.2.mono g.tier_le
    have hu' : TameAt Ω.sub (unacc W i h) x := by unfold unacc; jgrow [hu, hb]
    exact hu'.congr ((g.scene.and hx).mono fun ⟨s, h⟩ => s.fuse_inside (W.hole_diamond _ h))
  · apply (Axis.bilinear mulVecB (.const g.inv) w.axis).congr
    filter_upwards [g.scene] with j s ξ hξ
    dsimp only [Function.comp_apply]
    rw [s.G.inlet_chart s.hi _ ((dia_time hξ.1).le.trans fifteen_le)]
    rfl
  · have hv : Ev (v (W.zoom i x) ≠ 0) :=
      hx.mono fun h e => h (by rw [unload, e, mulVec_zero])
    apply (w.tiny _ hv).congr
    filter_upwards [g.scene, w.core, hx] with j s w hx
    have hh := s.unload_support w.support hx
    exact s.G.inlet_toChart s.hi _ (W.diamond_mono _ Way.eight_le (W.hole_diamond _ hh))

end Pane

end

/-!
# Antennas

Read along and emit into a chamber ray. Control on the short reading ray
and along the long outgoing tail require only the optical rig: no
all-order ray estimates beyond those.

On the reading ray, in particular, the apparent inverse frequency in the
receiver is unnecessary; the symbol reduces to a smooth function of the
metric, spatial momentum and ray velocity, all controlled even through
the vertex. In the exterior, Eulerian estimates for the emitted fields are
then direct from homogeneous scaling and lane estimates.
-/

open _root_.Set _root_.Filter _root_.Matrix WJ Ultra EAlg Cyl MeasureTheory
open Stab Stab.Laser Stab.Laser.Polar Stab.Laser.Ray Stab.Port PRS.Control Stab.Port.Control
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Way} {i : UnitID} {l : Label} {t : ℝ}

namespace Antenna

/-! ## Along the reading ray -/

local notation "z" => W.sky i.origin i l t
local notation "m" => W.met i.origin
local notation "x" => W.place i.origin i l t

variable (G : W.Good) (hi : W.has i) (hl : l ∈ W.labels i)
    (ht : W.start i.origin i l < t)
include G hi hl ht

lemma slice : Sliced (m x) :=
  G.sliced _ (le_trans (le_of_lt (G.place_mem hi hl ht)) (by norm_num))

lemma live : (z).2 ≠ 0 := (G.through hi hl ht ht).lives.start.2

lemma tang : HasDerivAt (W.place i.origin i l) (Bichar.tang (m x) (z).2) t := by
  have hz : tx t (z).phase.1 = x := by rw [Sky.phase, W.sky_place]; exact tx_sp x
  have hd := (G.through hi hl ht ht).lives.base_deriv
  rw [Bichar.ray_self, hz] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  rw [← W.sky_place, G.follows hi hl ht hu, Sky.atTime, W.sky_t]
  rfl

end Antenna

namespace Antenna

/-- Affine frequency given the velocity. -/
def frequency (M : Mat 4 4) (p : V 3) (T : V 4) : ℝ :=
  (M⁻¹ *ᵥ tx (-(p ⬝ᵥ sp T)) p) 0

lemma frequency_eq {M : Mat 4 4} (hs : Sliced M) {p} (hp : p ≠ 0) :
    frequency M p (Bichar.tang M p) = Bichar.aff M p := by
  rw [frequency, Bichar.sp_tang, Bichar.dot_vel hs hp]
  rfl

def receive (a : Mat 4 4 × V 3 × V 4) : Ten ℝ :=
  let u := Reduced.encode a.1
  let T := a.2.2
  let c := -(frequency a.1 a.2.1 T) / 2;
  -(Real.exp (2 * Reduced.size u) • ((Reduced.lift u)ᵀ *ᵥ (c • dualTen (vecMulVec T T))))

lemma receive_eq {m : Bichar.Met} {z : Sky} (hs : Sliced (m z.1)) (hp : z.2 ≠ 0) :
    Signal.receive m z = receive (m z.1, z.2, Bichar.tang (m z.1) z.2) := by
  have eh : ∀ a : ℝ, a < 0 → (2 * -a)⁻¹ * -a * -a = -a / 2 := by
    intro a ha
    have := ha.ne; field_simp
  have ev : z.nullVec m = (-Bichar.aff (m z.1) z.2) • Bichar.tang (m z.1) z.2 := by
    rw [Sky.nullVec, Sky.cov, Bichar.raise_wav hs hp, neg_smul]
  simp only [Signal.receive, receive, frequency_eq hs hp, Sky.src, ev,
    vecMulVec_smul, smul_vecMulVec, map_smul, Pi.smul_apply, Bichar.tang_time, smul_eq_mul,
    mul_one, smul_smul]
  rw [← mul_assoc, eh _ (Bichar.aff_neg hs hp)]

lemma receive_cd {a : Mat 4 4 × V 3 × V 4} (hs : Sliced a.1) :
    ContDiffAt ℝ ∞ receive a := by
  have hp := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := a)).fst
  have ht := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := a)).snd
  have hm := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := a)
  have hu := Reduced.encode_cd hm (Reduced.sliced_entry hs).ne'
  have hf : ContDiffAt ℝ ∞ (fun a => frequency a.1 a.2.1 a.2.2) a :=
    contDiffAt_pi.mp (((hm.matrix_inv hs.det_ne).matrix_mulVec ((hp.dotProduct ht.sp).neg.tx hp))) 0
  have hv : ContDiffAt ℝ ∞ (fun a => vecMulVec a.2.2 a.2.2) a :=
    contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp ht i).mul (contDiffAt_pi.mp ht j)
  refine (((contDiffAt_const (c := (2 : ℝ))).mul (Reduced.size_cd hu)).exp.smul
    (((Reduced.lift_cd hu).matrix_transpose).matrix_mulVec
      ((hf.neg.div_const 2).smul (dualTen.contDiff.contDiffAt.comp _ hv)))).neg

section
variable (W i)

def slope (a : Label × ℝ) : V 4 :=
  fderiv ℝ (fun b : Label × ℝ => W.place i.origin i b.1 b.2 - W.event i) a (0, 1)

def sample (a : Label × ℝ) : Mat 4 4 × V 3 × V 4 :=
  (W.met i.origin (W.place i.origin i a.1 a.2), (W.sky i.origin i a.1 a.2).2, slope W i a)

/-- Receiver tensor per unit time. -/
def incoming (a : Label × ℝ) : Ten ℝ :=
  Signal.receive (W.met i.origin) (W.sky i.origin i a.1 a.2)

end

variable (G : W.Good) (hi : W.has i) (hl : l ∈ W.labels i)
    (ht : W.start i.origin i l < t)
include G hi hl ht

lemma slope_eq : slope W i (l, t) =
    Bichar.tang (W.met i.origin (W.place i.origin i l t)) (W.sky i.origin i l t).2 := by
  apply HasDerivAt.unique _ ((tang G hi hl ht).sub_const (W.event i))
  exact (((G.place_cd hi hl ht.le).sub contDiffAt_const).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t l).prodMk (hasDerivAt_id' t))

lemma incoming_eq : incoming W i (l, t) = receive (sample W i (l, t)) := by
  have e := receive_eq (by rw [W.sky_place]; exact slice G hi hl ht) (live G hi hl ht)
  simpa only [incoming, sample, slope_eq G hi hl ht, W.sky_place] using e

lemma incoming_near : incoming W i =ᶠ[𝓝 (l, t)] receive ∘ sample W i := by
  have hc := (G.start_cd i.origin hi (Way.size_le hl)).continuousAt.comp
    (continuous_fst.continuousAt (x := (l, t)))
  filter_upwards [hc.eventually_lt continuous_snd.continuousAt ht,
    continuous_fst.continuousAt ((W.labels_open i).mem_nhds hl)] with a ht hl
  exact incoming_eq G hi hl ht

lemma incoming_ct : ContinuousAt (incoming W i) (l, t) := by
  have hp := G.place_cd hi hl ht.le
  have hs : ContDiffAt ℝ ∞ (slope W i) (l, t) :=
    ((hp.sub (contDiffAt_const (c := W.event i))).fderiv_right (by simp)).clm_apply contDiffAt_const
  have ha : ContDiffAt ℝ ∞ (sample W i) (l, t) :=
    ((G.met_cd i.origin).contDiffAt.comp _ hp).prodMk
      ((G.sky_cd hi (Way.size_le hl) ht.le).snd.prodMk hs)
  exact (((receive_cd (a := sample W i (l, t)) (slice G hi hl ht)).comp _ ha).congr_of_eventuallyEq
    (incoming_near G hi hl ht)).continuousAt

/-- The outgoing source weight at all times on this ray. -/
def outgoing (W : Way) (i : UnitID) (a : Label × ℝ) : Ten ℝ :=
  Signal.send (W.met i.origin) (W.clock i a.1.1) (W.sky i.origin i a.1 a.2)

lemma outgoing_ct : ContinuousAt (outgoing W i) (l, t) := by
  unfold outgoing; simp only [Signal.send, W.sky_t, Sky.nullVec, Sky.cov, W.sky_place,
    Pi.neg_apply, abs_neg]
  let M := W.met i.origin (W.place i.origin i l t)
  let p := (W.sky i.origin i l t).2
  have hs : Sliced M := slice G hi hl ht
  have hp : p ≠ 0 := live G hi hl ht
  have hz := G.sky_cd hi (Way.size_le hl) ht.le
  have hm := (G.met_cd i.origin).contDiffAt.comp _ (G.place_cd hi hl ht.le)
  have hu := Reduced.encode_cd hm (Reduced.sliced_entry hs).ne'
  have hk := (Bichar.cd_wav hs hp).comp (l, t) (hm.prodMk hz.snd)
  have hv := (Bichar.cd_aff hs hp).comp (l, t) (hm.prodMk hz.snd)
  have he := Reduced.emit_cd hu hk (Reduced.good_encode hs)
  have hc := (G.clock_cd hi hl).continuousAt.comp (x := (l, t))
    ((continuous_fst.comp continuous_fst).continuousAt (x := (l, t)))
  exact ((((continuousAt_const (y := (2 : ℝ))).mul (hc.sub continuous_snd.continuousAt)).rexp).div
    ((hm.matrix_det.continuousAt.abs.sqrt).mul hv.continuousAt.abs)
    (mul_ne_zero ((Real.sqrt_ne_zero (abs_nonneg _)).mpr (abs_ne_zero.mpr hs.det_ne))
      (abs_ne_zero.mpr (Bichar.aff_neg hs hp).ne))).smul he.continuousAt

end Antenna

lemma edible (G : W.Good) (hi : W.has i) (hl : l ∈ W.labels i)
    {u : Fabric} (hc : Continuous u) :
    W.Edible i u l (W.kick i.origin i) (W.clock i l.1) := by
  refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
  rw [uIcc_of_le ((G.kick_seam hi).trans (G.seams hi hl).1).le] at ht
  have ha := (G.start_kick _ hi hl).trans_le ht.1
  exact (((Antenna.incoming_ct G hi hl ha).dotProduct
    (hc.continuousAt.comp (G.sky_cd hi (Way.size_le hl) ha.le).continuousAt.fst)).comp
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

/-! ## Cabinet

Use smooth formulas on the chamber metric's cabinet, with auxiliary
variables in a ball. We need level prices, not uniform price on all data. -/

namespace Antenna

local notation "fee" => Budget.level 1

private lemma compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Hy (Set E)} (hs : Std 1 s) (hc : Ev (IsCompact s))
    {f : E → F} (hf : Ev (∀ x ∈ s, ContDiffAt ℝ ∞ f x))
    {x : Hy E} (hx : Ev (x ∈ s)) : TameAt fee f x := by
  have h := (hf.and hx).mono (fun ⟨h, hx⟩ => h x hx)
  refine ⟨fun n => ⟨h.mono (fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)),
    (fee).bound_one.mpr ⟨_, hs.map (fun s => sSup (jnorm n f '' s)), ?_⟩⟩, fun _ => h⟩
  filter_upwards [hc, hf, hx] with j hc hf hx
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  have ht : ContinuousOn (jnorm n f) s := by
    intro y hy
    have hd := (hf y hy).of_le (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞))))
    exact (hd.continuousAt_jnorm (k := n)).continuousWithinAt
  exact le_csSup (hc.bddAbove_image ht) (mem_image_of_mem _ hx)

variable {W : Hy Way} {K : Hy ℝ} {H : Hy (UnitID → ℝ)}
    (R : Way.Rig W K H)
include R

lemma cabinet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : Mat 4 4 × E → Ten ℝ} (hf : ∀ a, Sliced a.1 → ContDiffAt ℝ ∞ f a)
    (b : Hy Bool) {x : Hy (V 4)} (hx : Ev (x ∈ Way.field)) {a : Hy E} (ha : ‖a‖ ≲[fee] 1) :
    TameAt fee f (W.met b x, a) := by
  obtain ⟨S, hS, hc⟩ := R.cabinet
  obtain ⟨c, hs, hb⟩ := (fee).bound_one.mp ha
  have st : Std 1 (S ×ˢ Metric.closedBall (0 : E) c) := by ustd [hs, hS]
  refine compact st (hc.mono (fun h => h.1.prod (isCompact_closedBall ..)))
    (hc.mono (fun h a ha => hf _ (h.2.1 ha.1))) ?_
  filter_upwards [hc, hx, hb] with j hc hx hb
  exact ⟨hc.2.2 _ _ ((le_of_lt hx).trans (by norm_num)), by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (le_abs_self _).trans hb⟩

variable {i : Hy UnitID} {l : Hy Label} {t : Hy ℝ}

lemma incoming_tame (hi : Ev (W.has i)) (hl : Ev (l ∈ W.labels i))
    (ht : Ev (W.start i.origin i l < t)) (ha : i.age t ≲[fee] 1) :
    TameAt fee (incoming W i) (l, t) := by
  have hx : Ev (W.place i.origin i l t ∈ Way.field) := by
    filter_upwards [R.good, hi, hl, ht] with j G hi hl ht using G.place_mem hi hl ht
  have ray := R.ray_short hi hl (ht.mono le_of_lt) ha
  have hm := (R.met_field hx i.origin).met.comp_centered
    (f := fun a : Label × ℝ => W.place i.origin i a.1 a.2) (x := (l, t)) (Pane.recenter ray.place)
  have hp : TameAt fee (fun a : Label × ℝ => (W.sky i.origin i a.1 a.2).2) (l, t) :=
    ray.sky.snd.congr (.of_forall (.of_forall fun _ => (sub_zero _).symm))
  have ht' : TameAt fee (slope W i) (l, t) := by
    unfold slope; jgrow [ray.place.fderiv]
  have hv := hp.prodMk ht'
  have hs : TameAt fee (sample W i) (l, t) := hm.prodMk hv
  have hd : TameAt fee receive (sample W i (l, t)) := cabinet R (fun _ => receive_cd) _ hx hv.val
  apply (hs.comp_left hd).congr
  filter_upwards [R.good, hi, hl, ht] with j G hi hl ht using incoming_near G hi hl ht

omit R in
lemma in_slot {i : UnitID} {W : Way} {t} (hm : i.Home W.ticks)
    (h : i.age t ∈ Ioo 0.11 (Real.log 2 - 0.11)) :
    t ∈ Ioo 0 W.period := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : 0 ≤ shift i.slot := mul_nonneg (by exact_mod_cast hm.1) hp.le
  have hhi : shift i.slot + Real.log 2 ≤ W.period := by
    rw [show Real.log 2 = shift 1 from by simp [Cyl.shift], ← shift_add]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Int.add_one_le_of_lt hm.2)) hp.le
  unfold UnitID.age at h
  constructor <;> linarith only [h.1, h.2, hlo, hhi]

lemma rate_tame {B : Budget} (hb : fee ≤ B) (hi : Ev (W.has i)) (hl : Ev (l ∈ W.labels i))
    (ht : Ev (W.start i.origin i l < t)) (ha : i.age t ≲[fee] 1)
    {u : Hy Fabric} (hu : TameAt B u (W.sky i.origin i l t).1) :
    TameAt B (Function.uncurry (W.rate i u)) (l, t) := by
  have hs : TameAt fee (fun a : Label × ℝ => (W.sky i.origin i a.1 a.2).1 - W.event i) (l, t) :=
    (R.ray_short hi hl (ht.mono le_of_lt) ha).sky.fst
  have hm := Pane.recenter hs
  have hv := JAt.comp_centered (f := fun a : Label × ℝ => (W.sky i.origin i a.1 a.2).1)
    (x := (l, t)) (g := u) hu (hm.mono_budget hb)
  simpa only [one_mul] using!
    JAt.bilinear dotProductB ((incoming_tame R hi hl ht ha).mono_budget hb) hv

/-- Read from kick to vertex. This uses only short-age estimates and the
jets of the field up to (not past) the period. -/
lemma long_tame {B : Budget} (hb : fee ≤ B) (hi : Ev (W.has i)) (him : Ev (i.Home W.ticks))
    {u : Hy Fabric} (hu : ∀ x : Hy (V 4), Ev (x 0 ≤ W.period) → TameAt B u x)
    (hl : Ev (l ∈ W.labels i)) :
    TameAt B (W.long i u) l := by
  have clock : TameAt fee (fun l : Label => i.age (W.clock i l.1)) l :=
    (JAt.id ((fee).of_bound ((R.fare hi).label hl))).fst.comp_left ((R.fare hi).clock hl)
  have hc : i.age (W.clock i l.1) ≲[fee] 1 := by ugrow [clock.val]
  have hm := Pane.recenter (f := fun l : Label => W.clock i l.1) (a := shift i.slot) clock
  have hk := (R.fare hi).kick_age i.origin
  unfold Way.long Way.read
  refine Light.integral_jet (s := fun _ => W.kick i.origin i) (a := 1) (f := W.rate i u)
    (Light.Slide.const (W.kick i.origin i))
    (t := fun l : Label => W.clock i l.1)
    ⟨hm.mono_budget hb⟩ ?_ (fun t ht => ?_)
  · unfold UnitID.age at hc hk
    have := hc.sub hk
    simp only [sub_sub_sub_cancel_right] at this
    exact this.mono hb
  · have hs : Ev (W.start i.origin i l < t ∧ t ≤ W.period ∧
        |i.age t| ≤ |i.age (W.kick i.origin i)| + |i.age (W.clock i l.1)|) := by
      filter_upwards [R.good, hi, him, hl, ht] with j G hi him hl ht
      have hc := in_slot him (G.clock_in_slot hi hl)
      rw [uIcc_of_le ((G.kick_seam hi).trans (G.seams hi hl).1).le] at ht
      refine ⟨(G.start_kick _ hi hl).trans_le ht.1, ht.2.trans hc.2.le, ?_⟩
      rw [abs_le]
      exact ⟨((neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
        (neg_abs_le _)).trans (sub_le_sub_right ht.1 _),
        (sub_le_sub_right ht.2 _).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))⟩
    refine rate_tame R hb hi hl (hs.mono fun h => h.1) ?_ (hu _ ?_)
    · have := hs.mono fun h => h.2.2
      ugrow [this, hc, hk]
    · filter_upwards [hs] with j h
      rw [W.sky_place, W.place_time]
      exact h.2.1

lemma masked_tame {B : Budget} {r : Hy ℝ} (h : Aperture B W i r)
    (hi : Ev (W.has i)) (him : Ev (i.Home W.ticks))
    {u : Hy Fabric} (hc : Ev (ContDiff ℝ ∞ u))
    (hu : ∀ n (x : Hy (V 4)), Ev (x 0 ≤ W.period) → jnorm n u x ≲[B] 1) :
    Stab.Port.Control.Tame B (masked W i u) := by
  refine h.mask (fun l hl => long_tame R h.tier_le hi him (fun x hx => ?_)
    (hl.mono fun h => h.trans (by norm_num)))
  exact ⟨fun n => ⟨hc.mono (fun h => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    hu n x hx⟩, fun _ => hc.mono fun h => h.contDiffAt⟩

end Antenna

/-! ## Emission in the exterior

Along a lane it is particularly simple. It is also smooth in the vacuum
between lanes: here we use genuine clearance in ordinary variables, rather
than negligibility.
-/

/-- Emitting through an inner aperture at an active node. -/
structure Flash (W : Way) (i : UnitID) (Z : Label → ℝ) : Prop where
  G : W.Good
  hi : W.has i
  cd : ContDiff ℝ ∞ Z
  support (l : Label) : Z l ≠ 0 → W.size i l ≤ 1

namespace Flash
variable {Z : Label → ℝ} (f : Flash W i Z)
include f

lemma labels (l) (h : Z l ≠ 0) : l ∈ W.labels i :=
  (f.support l h).trans_lt (by norm_num)

lemma compact : HasCompactSupport Z :=
  let hc := f.G.compact_labels f.hi 1
  hc.of_isClosed_subset (isClosed_tsupport Z)
    (closure_minimal (fun _ h => f.support _ h) hc.isClosed)

lemma on {x} (hx : W.emission i Z x ≠ 0) :
    ∃ l, W.On i.origin i l x ∧ W.clock i l.1 < x 0 ∧ W.size i l ≤ 1 := by
  rw [Way.emission] at hx
  split at hx
  · rename_i h
    exact ⟨_, h.1, h.2, f.support _ fun e => hx (by rw [e, mul_zero, zero_smul])⟩
  · exact (hx rfl).elim

lemma emitted {x} (hx : W.emission i Z x ≠ 0) :
    rad (sp x) < 0.11 ∧ 0 < i.age (x 0) := by
  obtain ⟨l, ha, hb, -⟩ := f.on hx
  have h := f.G.out_rad f.hi ha.small hb.le
  rw [ha.eq] at h
  have hc := (f.G.clock_in_slot f.hi ha.small).1
  exact ⟨h, lt_trans ((by norm_num : (0 : ℝ) < 0.11).trans hc) (sub_lt_sub_right hb _)⟩

lemma formula {x} (ha : W.On i.origin i l x) (hb : W.clock i l.1 < x 0) :
    W.emission i Z =ᶠ[𝓝 x] fun y =>
      (W.flux i.origin y * Z (W.label i.origin y)) •
        Reduced.emit (W.base i.origin y) (W.k i.origin y) := by
  filter_upwards [f.G.near_on ha] with y h
  exact f.G.emission_on h.1 (h.2.mpr ⟨rfl, hb⟩).2 _

lemma quiet {x} (hx : x ∉ W.hole i)
    (hn : ¬∃ l, W.On i.origin i l x ∧ W.clock i l.1 < x 0) :
    W.emission i Z =ᶠ[𝓝 x] 0 := by
  by_cases hz : x ∈ Way.field
  swap
  · have h : 0.11 < rad (sp x) :=
      lt_of_lt_of_le (by norm_num) (le_of_not_gt hz)
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (Ioi_mem_nhds h)]
      with y hy using of_not_not fun he => (f.emitted he).1.not_gt hy
  by_cases ha : ∃ l, W.On i.origin i l x
  · obtain ⟨l, h⟩ := ha
    filter_upwards [f.G.near_on h] with y hy
    by_contra he
    obtain ⟨l', ha, hb, -⟩ := f.on he
    cases (f.G.unique ha hy.1).2
    exact hn ⟨l, h, (hy.2.mp ⟨rfl, hb⟩).2⟩
  have hd : (1 : ℝ) < 16 := by norm_num
  have hm := f.G.off (b := i.origin) f.hi hz hd (fun _ l hl e =>
    hx (e.symm ▸ f.G.vertex_hole f.hi (hl.trans_lt hd))) (fun l _ h => ha ⟨l, h⟩)
  filter_upwards [hm] with y hy
  by_contra he
  obtain ⟨l, h, -, hl⟩ := f.on he
  exact hy _ hl h

lemma smooth : SmoothOutside W i Z := by
  intro x hx
  by_cases hon : ∃ l, W.On i.origin i l x ∧ W.clock i l.1 < x 0
  · obtain ⟨l, ha, hb⟩ := hon
    have hs := f.G.sliced i.origin ((le_of_lt (f.G.on_field ha)).trans (by norm_num))
    have hu : ContDiffAt ℝ ∞ (W.base i.origin) x :=
      Reduced.encode_cd (f.G.met_cd _).contDiffAt (Reduced.sliced_entry hs).ne'
    have he := Reduced.emit_cd hu (f.G.k_cd ha.lanes) (Reduced.good_encode hs)
    exact (((f.G.flux_cd ha.lanes).mul
      (f.cd.contDiffAt.comp _ (f.G.label_cd ha.lanes))).smul he).congr_of_eventuallyEq
      (f.formula ha hb)
  · exact contDiffAt_const.congr_of_eventuallyEq (f.quiet hx hon)

lemma hole (him : i.Home W.ticks) {x} (hx : x ∈ W.hole i) :
    rad (sp x) ≤ 0.12 ∧ 0 < x 0 :=
  let ht := f.G.hole_tile f.hi hx
  ⟨(f.G.centered i f.hi x ht).le.trans (by norm_num),
    (Antenna.in_slot him (f.G.tile_slot f.hi ht)).1⟩

lemma fire (him : i.Home W.ticks) {P p g} (h : Flame W P i Z p g) {x} (hx : g x ≠ 0) :
    rad (sp x) ≤ 0.12 ∧ 0 < x 0 := by
  by_cases hd : x ∈ W.hole i
  · exact f.hole him hd
  rw [h.outside x hd] at hx
  obtain ⟨ha, hb⟩ := f.emitted hx
  have h₀ : 0 ≤ shift i.slot :=
    mul_nonneg (by exact_mod_cast him.1) (Real.log_pos (by norm_num)).le
  exact ⟨ha.le.trans (by norm_num), h₀.trans_lt (sub_pos.mp hb)⟩

/-- For a home sender the regular right-hand side satisfies `Watch 0`. -/
lemma watch (him : i.Home W.ticks) {P p g} (h : Flame W P i Z p g) :
    Signal.Watch 0 g :=
  ⟨h.regular, fun _ hx => of_not_not fun he => (f.fire him h he).2.not_ge hx,
    fun _ he => (f.fire him h he).1⟩

end Flash

namespace Antenna

lemma emit_smul (a : ℝ) (u : Ten ℝ) (k : V 4) :
    Reduced.emit u (a • k) = a ^ 2 • Reduced.emit u k := by
  rw [Reduced.emit, Reduced.emit, vecMulVec_smul, smul_vecMulVec,
    smul_smul a, ← pow_two, map_smul, mulVec_smul, smul_comm]

local notation "fee" => Budget.level 1

variable {Ω : Scale} {W : Hy Way} {H : Hy (UnitID → ℝ)} (R : Way.Rig W Ω.K H)
    {i : Hy UnitID} {Z : Hy (Label → ℝ)}

include R

/-- `Reduced.emit`: smooth cabinet coefficient times a homogeneous quadratic.
Normalizing lets us use the composition macro at a level-bounded point. -/
lemma emit_tame (hb : fee ≤ Ω.sub)
    {b : Hy Bool} {x : Hy (V 4)} (hx : Ev (x ∈ Way.field))
    {k : Hy (V 4 → V 4)} (hk : TameAt Ω.sub k x) :
    TameAt Ω.sub (fun y => Reduced.emit (W.base b y) (k y)) x := by
  let a : Hy ℝ := 1 + ‖k x‖
  have hp : Ev (0 < a) := .of_forall (by intro; dsimp only [a]; positivity)
  have ha : a ≐[Ω.sub] 1 := by
    dsimp only [a]; ugrow [hk.val, Ev.of_forall (norm_nonneg (k x))]
  have ht : ‖a⁻¹ • k x‖ ≲[fee] 1 := by
    simp only [norm_smul, a]
    ugrow [Ev.of_forall (norm_nonneg (k x))]
  have hw : TameAt Ω.sub (fun y => a⁻¹ • k y) x := by jgrow [ha, hk]
  let f : Mat 4 4 × V 4 → Ten ℝ := fun a => Reduced.emit (Reduced.encode a.1) a.2
  have hf : TameAt fee f (W.met b x, a⁻¹ • k x) :=
    cabinet R (fun _ hs => Reduced.emit_cd
      (Reduced.encode_cd contDiffAt_fst (Reduced.sliced_entry hs).ne') contDiffAt_snd
      (Reduced.good_encode hs)) _ hx ht
  have hv : TameAt Ω.sub (fun y => Reduced.emit (W.base b y) (a⁻¹ • k y)) x :=
    (((R.met_field hx b).met.mono_budget hb).prodMk hw).comp_left (g := f) (hf.mono_budget hb)
  have hu : TameAt Ω.sub (fun y => a ^ 2 • Reduced.emit (W.base b y) (a⁻¹ • k y)) x := by
    jgrow [ha, hv]
  apply hu.congr
  filter_upwards [hp] with j hp
  exact .of_forall fun y => by dsimp only; rw [← emit_smul, smul_inv_smul₀ hp.ne']

lemma emission_tame (hb : fee ≤ Ω.sub) (hi : Ev (Flash W i Z))
    (hz : ∀ l : Hy Label, TameAt Ω.sub Z l)
    {x : Hy (V 4)} (hx : Ev (x ∉ W.hole i)) (ha : Ev (i.age (x 0) ≤ 100 * H i)) :
    TameAt Ω.sub (W.emission i Z) x := by
  by_cases h : Ev (∃ l, W.On i.origin i l x ∧ W.clock i l.1 < x 0)
  swap
  · apply JAt.zero.congr
    filter_upwards [hi, hx, ev_not.mpr h] with j f hx hn using f.quiet hx hn
  obtain ⟨l, h⟩ := ev_exists.mp h
  have hon := h.mono fun h => h.1
  have he : Ev (x ∈ W.exterior i.origin) := by
    filter_upwards [hi, hx, hon] with j f hx hon using (f.G.home_exterior hon).mpr hx
  have lane := R.lane hon (R.far hon he) ha
  have hdec : Real.exp (-2 * i.age (x 0)) ≲[Ω.sub] 1 := by
    apply Budget.Bound.of_abs_le
    filter_upwards [hi, h] with j f h
    rw [abs_of_pos (Real.exp_pos _), abs_one]
    have hc := (f.G.clock_in_slot f.hi h.1.small).1
    have hlo : 0.11 < i.age (x 0) := hc.trans (sub_lt_sub_right h.2 _)
    exact Real.exp_le_one_iff.mpr (by linarith only [hlo])
  have hw : TameAt Ω.sub (W.flux i.origin) x := lane.flux.mono hdec
  have ht := emit_tame (b := i.origin) R hb (he.mono fun h => h.1) lane.k
  have hv := lane.label.comp_left (g := Z) (hz _)
  have hm := (hw.mul hv).smul ht
  simp only [one_mul] at hm
  apply hm.congr
  filter_upwards [hi, h] with j f h using f.formula h.1 h.2

end Antenna

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
