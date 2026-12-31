module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightResize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross

/-!
# Tail bills

Part of the flight envelope proof (`EnvelopeAPI`).
A launch tracking the sheet on side `b` after an initial leg
extends all along that tail (with Cartesian time running to
minus infinity or plus infinity according to side).
We bill the derivative growth and nonconjugacy costs under
strong convergence of geometries and launch. These same bounds
apply to both metrics, on either side where the tail hypothesis
is available. Cf. Mj, Ml, Xc.
-/

noncomputable section

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open SmoothBranching.Geometry SmoothBranching.Bichar _root_.Set _root_.Filter Real
open SmoothBranching.Cyl hiding face
open SmoothBranching.PRS SmoothBranching.Rig.Geo
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances

@[expose] public section

section
variable {g : Fabric} {s u v r : ℝ} {e : Phase} {x y z : V 4} {p : V 3}

/-- Open inner tube in chamber coordinates, large enough to include
all the tail entries, small enough for `resize`. -/
def bay : Set (V 4) := {x | rad (sp x) < 0.114}

lemma bay_in : bay ⊆ inside := fun _ hx =>
  inside_117 ((le_of_lt hx).trans (by norm_num))

lemma barrier (hb : Cyl.Base g) (h : Lives (gi g) s e u)
    (hx : u ≤ s) (hs : tx s e.1 ∈ bay) :
    Through (gi g) bay s e u := by
  refine ⟨h, ?_⟩
  rw [uIcc_of_ge hx]
  intro t ht
  rcases ht.2.lt_or_eq with hts | rfl
  · let z v := tx v (ray (gi g) s e v).1
    change rad (sp (z t)) < 0.114
    have hh (v) (hv : v ∈ Icc t s) :=
      h.sub (u := v) (by rw [uIcc_of_ge hx]; exact ⟨ht.1.trans hv.1, hv.2⟩)
    have hz : rad (sp (z s)) < 0.114 := by
      simpa only [z, ray_self] using! hs
    refine lt_of_not_ge fun hge =>
      hz.not_ge (Sector.after_crossing (f := fun v => rad (sp (z v))) hts
        (fun v hv => continuous_rad.continuousAt.comp
          (hh v hv).base_deriv.continuousAt.sp) ?_ hge).le
    intro v hv he
    have hv' := hh v hv
    have hd : DifferentiableAt ℝ (fun w => rad (sp w)) (z v) :=
      (differentiableAt_rad (rad_pos_iff.mp (by rw [he]; norm_num))).comp _
        (contDiff_sp.differentiable (n := 1) one_ne_zero _)
    change 0 < deriv ((fun w => rad (sp w)) ∘ z) v
    rw [(hd.hasFDerivAt.comp_hasDerivAt _ hv'.base_deriv).deriv]
    exact hb.rad_i (by rw [he]; constructor <;> norm_num) _
      (tang_causal hv'.finish.1.sliced hv'.finish.2)
      (fun he => by simpa using congrFun he 0)
  · rwa [ray_self]

abbrev phase (b : Bool) (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) :=
  entry g (x,p) b s

@[simp] lemma slice_false (s) : slice false s = qTime s := one_mul _

lemma phase_false (g x p s) :
    phase false g x p s = Sector.enter g s (x 0) (sp x, p) := by
  rw [phase, entry, unswing_false, slice_false, id_eq, resize, neg_neg]
  rfl

structure Side (b : Bool) (g : Fabric) : Prop where
  base : Cyl.Base (face b g)
  live : Live g
  side : Live (face b g)

/-- Record a leg to the inner chart. No ordering needed: the leg and the
tail can harmlessly overlap. -/
structure Entry (b : Bool) (g : Fabric) (h : Sheet) (x : V 4) (p : V 3) (s : ℝ) : Prop
    extends Side b g where
  leg : Through (met g) X (x 0) (sp x, p) (slice b s)
  small : rad (phase b g x p s).1 < 0.114
  approaches : h.Approaches (gi (face b g)) s (phase b g x p s)

/-- Variation at entry in chamber units. -/
def variation (b : Bool) (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) (v : Phase) : Phase :=
  fderiv ℝ (unswing b)
    (resize (-s) (ray (met g) (x 0) (sp x, p) (slice b s)))
    (resize (-s) (phaseD (ray (met g)) (x 0) (sp x, p) (slice b s) v))

variable {b : Bool}

def highRegion : Set (V 4) := {z | rad (sp z) < 0.14}

namespace Entry

variable {h : Sheet} (he : Entry b g h x p s)
include he

lemma here : tx s (phase b g x p s).1 ∈ bay := by
  change rad (sp _) < _
  rw [sp_tx]
  exact he.small

lemma past_i (hu : u ≤ s) :
    Through (gi (face b g)) bay s (phase b g x p s) u :=
  barrier he.base (he.approaches.lives u hu) hu he.here

lemma high : h.RayHere (gi (face b g)) highRegion s (phase b g x p s) :=
  ⟨he.approaches, fun _ hu =>
    lt_trans (b := (0.114 : ℝ)) (he.past_i hu).finish (by norm_num)⟩

end Entry

lemma clock (b) {z : V 3} (hz : tx s z ∈ inside) :
    (send b).time (tx s z) = slice b s := by
  change into b _ 0 = _
  rw [into_inside b hz, tx_zero]

/-- Continue the leg on another inner slice. -/
lemma ride [ChangeAPI] {q : ℝ} (hg : Live g) (hb : Live (face b g))
    (hl : Through (met g) X q e (slice b s))
    (ht : Through (gi (face b g)) inside s
      (unswing b (resize (-s) (ray (met g) q e (slice b s)))) u) :
    Through (met g) X q e (slice b u) ∧
    ray (met g) q e (slice b u) = resize u (swing b
      (ray (gi (face b g)) s
        (unswing b (resize (-s) (ray (met g) q e (slice b s)))) u)) := by
  have ha : ∀ z ∈ inside, (send b).At (gi (face b g)) (met g) z :=
    fun _ => at_inside hg hb
  have hm := ht.map ha
  have hr := ht.ray_map ha
  rw [clock _ ht.start, clock _ ht.finish, phase_inside hg hb ht.start, swing_unswing,
    resize_cancel_neg] at hm hr
  have he := hl.trans (hm.mono (by rintro _ ⟨z, -, rfl⟩; exact into_ne b z))
  rw [phase_inside hg hb ht.finish, hl.lives.comp he.lives] at hr
  exact ⟨he,hr⟩

namespace Entry

variable [ChangeAPI] {h : Sheet} (he : Entry b g h x p s)
include he

lemma continues (hu : u ≤ s) :
    Through (met g) X (x 0) (sp x,p) (slice b u) ∧
    ray (met g) (x 0) (sp x,p) (slice b u) = resize u (swing b
      (ray (gi (face b g)) s (phase b g x p s) u)) :=
  ride he.live he.side he.leg ((he.past_i hu).mono bay_in)

end Entry

/-- Side-oriented time. Along the tail it runs to minus infinity. -/
def toward (b : Bool) (q : ℝ) := (send b).σ * q

lemma toward_slice (b s) : toward b (slice b s) = qTime s := by
  rw [toward, slice, ← mul_assoc, ← sq, send_sign, one_mul]

@[simp] lemma toward_false (q) : toward false q = q := one_mul _
@[simp] lemma toward_true (q) : toward true q = -q := neg_one_mul _

namespace Entry

variable {h : Sheet} (he : Entry b g h x p s)
include he

lemma past [ChangeAPI] {q : ℝ} (hq : toward b q ≤ toward b (x 0)) :
    Through (met g) X (x 0) (sp x,p) q := by
  have ht : Tendsto qTime atBot atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  obtain ⟨t, hts, htq⟩ := ((eventually_le_atBot s).and
    (ht.eventually (eventually_le_atBot (toward b q)))).exists
  refine (he.continues hts).1.sub ?_
  rw [← toward_slice b t] at htq
  cases b
  · exact mem_uIcc_of_ge (by simpa using htq) (by simpa using hq)
  · exact mem_uIcc_of_le (by simpa using hq) (by simpa using htq)

/-- Vertical variation agrees with the derivative used to define `Geo.tailRank`. -/
lemma vertical (w : V 3) :
    fderiv ℝ (fun p => phase b g x p s) p w = variation b g x p s (0,w) :=
  DFunLike.congr_fun (((cd_unswing b).differentiable (by decide) _).hasFDerivAt.comp _
    ((resizeL (-s)).hasFDerivAt.comp _ ((phaseD_deriv he.leg.lives.cd1).comp p
      ((hasFDerivAt_const (sp x) p).prodMk (hasFDerivAt_id _))))).fderiv w

lemma jac [ChangeAPI] (hu : u ≤ s) (v : Phase) :
    phaseD (ray (met g)) (x 0) (sp x,p) (slice b u) v =
      let e := phase b g x p s
      let f := ray (gi (face b g))
      resize u (fderiv ℝ (swing b) (f s e u)
        (phaseD f s e u (variation b g x p s v))) := by
  have hl := he.leg
  have hi := (he.past_i hu).mono bay_in
  have he' := ((cd_unswing b).differentiable (by decide) _).hasFDerivAt.comp _
    ((resizeL (-s)).hasFDerivAt.comp _ (phaseD_deriv hl.lives.cd1))
  have hm := (phaseD_deriv hi.lives.cd1).comp (f := unswing b ∘ resizeL (-s) ∘
    fun y => ray (met g) (x 0) y (slice b s)) (sp x,p) he'
  have h := (resizeL u).hasFDerivAt.comp _
    (((cd_swing b).differentiable (by decide) _).hasFDerivAt.comp _ hm)
  refine DFunLike.congr_fun (h.congr_of_eventuallyEq ?_).fderiv v
  filter_upwards [
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (hl.eventually isOpen_X),
    (tendsto_const_nhds.prodMk_nhds
      (he'.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
      (hi.eventually inside_open)] with y hy hy'
  exact (ride he.live he.side hy hy').2

end Entry

end

/-- Favorable directions at the entry section imply quantitative
nonfocusing also at arbitrarily late ages on that side. -/
structure Focus (b : Bool) (g : Fabric) (h : Sheet) (x : V 4) (p : V 3) (s : ℝ) : Prop where
  rank : ∀ w, p ⬝ᵥ w = 0 →
    fderiv ℝ (h.label (gi (face b g)) s) (phase b g x p s) (variation b g x p s (0, w)) = 0 → w = 0
  lens : ∀ t, toward b t < toward b (x 0) → Geometry.Lens (met g) (x 0) (sp x, p) t

open SmoothBranching.Ultra

/-- The strong convergence package, in both coordinate systems. -/
structure Heat (b : Bool) (g : Hy Fabric) (g₀ : Fabric) (ν : ℝ)
    (h : Hy Sheet) (h₀ : Sheet) (κ : ℝ) : Prop where
  seed : Side b g₀
  target : Ev (Side b g)
  plus : Plus uf (fun _ => met g) (fun _ => Corr.unit) (met g₀) X
  pos : 0 < κ
  margin : 8 * κ ≤ ν
  high : Sheet.High h (gi (face b g)) h₀ (gi (face b g₀)) κ highRegion

/-- Converging launches. -/
structure Track (b : Bool) (g : Hy Fabric) (g₀ : Fabric) (ν : ℝ)
    (h : Hy Sheet) (h₀ : Sheet) (κ : ℝ)
    (x : Hy (V 4)) (x₀ : V 4) (p : Hy (V 3)) (p₀ : V 3) : Prop where
  heat : Heat b g g₀ ν h h₀ κ
  start : Near (𝓝 x₀) x
  freq : Near (𝓝 p₀) p

/-- Phase derivative, physical coordinates. -/
abbrev jac (g : Fabric) (x : V 4) (p : V 3) (q : ℝ) :=
  phaseD (ray (met g)) (x 0) (sp x, p) q

end

open SmoothBranching.Ultra

variable {b : Bool} {g : Hy Fabric} {g₀ : Fabric} {ν κ : ℝ} {h : Hy Sheet} {h₀ : Sheet}
    {x : Hy (V 4)} {x₀ : V 4} {p : Hy (V 3)} {p₀ : V 3} {q : Hy ℝ} {q₀ : ℝ} {B : Hy ℝ}
    (T : Track b g g₀ ν h h₀ κ x x₀ p p₀)

namespace Track

include T

public lemma time : Near (𝓝 (x₀ 0)) (x 0) := T.start.apply 0

public lemma launch : Near (𝓝 (sp x₀, p₀)) (sp x, p) :=
  (T.start.map_nhds continuous_sp.continuousAt).prodMk T.freq

section

variable (h₁ : Through (met g₀) X (x₀ 0) (sp x₀, p₀) q₀) (hq : Near (𝓝 q₀) q)
include h₁ hq

public lemma through : Ev (Through (met g) X (x 0) (sp x, p) q) :=
  (T.time.prodMk (T.launch.prodMk hq)).index_pair.ev
    (T.heat.plus.toLite.eventually_through h₁)

omit hq in
lemma near_flow :
    TendsCAt 1 uf (fun _ => inputs (ray (met g))) (inputs (ray (met g₀)))
      (x₀ 0, (sp x₀, p₀), q₀) :=
  T.heat.plus.full _ h₁

lemma near_ray : Near (𝓝 (ray (met g₀) (x₀ 0) (sp x₀, p₀) q₀))
    (ray (met g) (x 0) (sp x, p) q) :=
  have h := (T.near_flow h₁).near (T.time.prodMk (T.launch.prodMk hq))
  h

lemma near_pos : Near (𝓝 (pos (met g₀) x₀ p₀ q₀)) (pos (met g) x p q) :=
  (hq.prodMk (T.near_ray h₁ hq).fst).map_nhds
    (continuousAt_fst.tx continuousAt_snd)

lemma near_jac : Near (𝓝 (jac g₀ x₀ p₀ q₀)) (jac g x p q) :=
  have h := (tends_phaseD (k := 0) (T.near_flow h₁)).near
    (T.time.prodMk (T.launch.prodMk hq))
  h

end

variable {s : ℝ} (he : Entry b g₀ h₀ x₀ p₀ s)
include he

lemma near_phase :
    Near (𝓝 (phase b g₀ x₀ p₀ s)) (phase b g x p s) :=
  ((T.near_ray he.leg (.const _)).map_nhds (resizeL (-s)).continuous.continuousAt).map_nhds
    (cd_unswing b).continuous.continuousAt

lemma near_variation {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (variation b g₀ x₀ p₀ s w₀)) (variation b g x p s w) :=
  ((((T.near_ray he.leg (.const _)).map_nhds (resizeL (-s)).continuous.continuousAt).map_nhds
    ((cd_unswing b).continuous_fderiv (by decide)).continuousAt)).clm_apply
    (((T.near_jac he.leg (.const _)).clm_apply hw).map_nhds
      (resizeL (-s)).continuous.continuousAt)

variable [Sheet.GentleHighAPI]

public lemma entry : Ev (Entry b g h x p s) := by
  have near := T.near_phase he
  have ha := T.heat.high.approaches he.high (.const s) near
  have hb := (near.fst.map_nhds continuous_rad.continuousAt).ev_lt (.const _) he.small
  exact ((T.heat.target.and (T.through he.leg (.const _))).and (hb.and ha)).mono
    fun ⟨⟨a, c⟩, d, e⟩ => ⟨a, c, d, e⟩

lemma highTail (t : Hy ℝ) (ht : Near atBot t) :
    Sheet.HighTail h (gi (face b g)) h₀ (gi (face b g₀)) κ
      s (phase b g₀ x₀ p₀ s) s (phase b g x p s) t :=
  T.heat.high.tail he.high (.const s) (T.near_phase he) ht

end Track

/-! ## Comparing growth in launch and endpoint units -/

public lemma phaseNorm_pos {x : V 4} {w : Phase} (hx : 0 < rad x) (hw : w ≠ 0) :
    0 < phaseNorm x w := by
  rcases eq_or_ne w.1 0 with h|h
  · have : w.2 ≠ 0 := fun e => hw (Prod.ext h e)
    unfold phaseNorm
    positivity
  · unfold phaseNorm; positivity

public lemma phaseNorm_smul (x : V 4) (w : Phase) (a : ℝ) :
    phaseNorm x (a • w) = |a| * phaseNorm x w := by
  simp only [phaseNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    mul_add, mul_div_assoc, mul_assoc]

public lemma near_phaseNorm (hx : Near (𝓝 x₀) x) (hne : 0 < rad x₀)
    {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (phaseNorm x₀ w₀)) (phaseNorm x w) :=
  have hr := hx.map_nhds continuous_rad.continuousAt
  (hw.fst.norm.div hr hne.ne').add (hw.snd.norm.mul hr)

public lemma age_nonneg (x : V 4) (q : ℝ) : 0 ≤ age x q :=
  log_nonneg (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (rad_nonneg _)))

lemma Heat.cost (H : Heat b g g₀ ν h h₀ κ) (hb : Near atTop B)
    (x : Hy (V 4)) (q : Hy ℝ) : Ev (B ≤ Flight.cost B ν x q) :=
  (near_atTop.mp hb 0).mono fun hb =>
    le_mul_of_one_le_right hb (one_le_exp_iff.mpr (mul_nonneg
      ((mul_pos (by norm_num) H.pos).le.trans H.margin) (age_nonneg _ _)))

/-- Billing anything limited by a positive-standard unit. -/
public lemma pay {a b : Hy ℝ} {a₀ b₀ : ℝ} (hb : Near atTop B)
    (ha : Near (𝓝 a₀) a) (hc : Near (𝓝 b₀) b) (hp : 0 < b₀) : Ev (a ≤ B * b) := by
  let k := a₀ / b₀ + 1
  have h := (ha.div hc hp.ne').ev_lt (.const k) (lt_add_one _)
  exact ((h.and (near_atTop.mp hb k)).and (hc.ev_pos hp)).mono fun ⟨⟨h, hk⟩, hp⟩ =>
    (div_le_iff₀ hp).mp (h.le.trans hk)

lemma normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Hy (E → Prop)}
    (zero : Ev (P 0))
    (smul : Ev (∀ a : ℝ, 0 < a → ∀ v, P v → P (a • v)))
    (at_unit : ∀ (v : Hy E) (v₀ : E), Near (𝓝 v₀) v → v₀ ≠ 0 → Ev (P v)) :
    Ev (∀ v, P v) := by
  refine ev_forall.mpr fun v => ?_
  by_cases hz : Ev (v = 0)
  · exact (zero.and hz).mono fun ⟨h, e⟩ => e.symm ▸ h
  have hp := (ev_not.mpr hz).mono fun h => norm_pos_iff.mpr h
  let w : Hy E := ‖v‖⁻¹ • v
  have hw : Ev (‖w‖ = 1) := hp.mono fun hp => by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  obtain ⟨w₀, h⟩ := exists_near_of_norm_le (hw.mono fun h => h.le)
  have hu : 0 < ‖w₀‖ := (h.norm.eq_of_const hw).symm ▸ zero_lt_one
  exact ((hp.and smul).and (at_unit w w₀ h (norm_pos_iff.mp hu))).mono
    fun ⟨⟨hp, hs⟩, ha⟩ => by simpa only [w, smul_inv_smul₀ hp.ne'] using hs _ hp _ ha

lemma bounds_of
    (lower : Ev (rad x + |q - x 0| ≤ B * rad (pos (met g) x p q)))
    (upper : Ev (rad (pos (met g) x p q) ≤ B * (rad x + |q - x 0|)))
    (flow : ∀ (w : Hy Phase) (w₀ : Phase), Near (𝓝 w₀) w → w₀ ≠ 0 →
      Ev (phaseNorm (pos (met g) x p q) (jac g x p q w) ≤
        cost B ν x q * phaseNorm x w)) :
    Ev (Bounds B ν (met g) x p q) := by
  have hflow : Ev (∀ w, phaseNorm (pos (met g) x p q) (jac g x p q w) ≤
      cost B ν x q * phaseNorm x w) := by
    refine normalize (.of_forall (by simp [phaseNorm])) (.of_forall ?_) flow
    intro i a _ w hw
    rw [map_smul, phaseNorm_smul, phaseNorm_smul, mul_left_comm (cost ..)]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  exact (lower.and (upper.and hflow)).mono fun ⟨a, b, c⟩ => ⟨a, b, c⟩

lemma lens_of
    (lens : ∀ (w : Hy (V 3)) (w₀ : V 3), Near (𝓝 w₀) w → w₀ ≠ 0 → Ev (p ⬝ᵥ w = 0) →
      Ev (rad x * ‖w‖ * min 1 (age x q) ≤
        cost B ν x q * (‖(jac g x p q (0, w)).1‖ / rad (pos (met g) x p q)))) :
    Ev (Flight.Lens B ν (met g) x p q) := by
  unfold Flight.Lens
  refine normalize (.of_forall (by simp [Prod.mk_zero_zero])) (.of_forall ?_)
    (fun w w₀ hw hn => ev_imp.mpr (lens w w₀ hw hn))
  intro i a ha w hw he
  rw [dotProduct_smul] at he
  rw [show (0, a • w) = a • ((0:V 3), w) by simp, map_smul, Prod.smul_fst, norm_smul,
    norm_smul, mul_div_assoc, mul_left_comm (rad x), mul_assoc, mul_left_comm (cost ..)]
  exact mul_le_mul_of_nonneg_left (hw ((smul_eq_zero.mp he).resolve_left ha.ne'))
    (norm_nonneg _)

/-! ## Billing at finite time -/

namespace Track

variable (hb : Near atTop B)
    (ht : Through (met g₀) X (x₀ 0) (sp x₀, p₀) q₀) (hq : Near (𝓝 q₀) q)
include T hb ht hq

public lemma bounds_finite : Ev (Bounds B ν (met g) x p q) := by
  have hx : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using ht.start)
  have hy : 0 < rad (pos (met g₀) x₀ p₀ q₀) := rad_pos_iff.mpr ht.finish
  have near := T.near_pos ht hq
  have hr := near.map_nhds continuous_rad.continuousAt
  have hs : Near (𝓝 (rad x₀ + |q₀ - x₀ 0|)) (rad x + |q - x 0|) :=
    (T.start.map_nhds continuous_rad.continuousAt).add
      ((hq.sub T.time).map_nhds continuous_abs.continuousAt)
  refine bounds_of (pay hb hs hr hy) (pay hb hr hs (by positivity)) ?_
  intro w w₀ hw hn
  have hw' := near_phaseNorm T.start hx hw
  have hn' := phaseNorm_pos hx hn
  have hp := pay hb (near_phaseNorm near hy ((T.near_jac ht hq).clm_apply hw)) hw' hn'
  exact ((hp.and (T.heat.cost hb x q)).and (hw'.ev_pos hn')).mono
    fun ⟨⟨h, c⟩, h'⟩ => h.trans (mul_le_mul_of_nonneg_right c h'.le)

public lemma lens_finite [LensAPI]
    (hl : Geometry.Lens (met g₀) (x₀ 0) (sp x₀, p₀) q₀ ∨ x₀ 0 = q₀) :
    Ev (Flight.Lens B ν (met g) x p q) := by
  have hx : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using ht.start)
  have hy : 0 < rad (pos (met g₀) x₀ p₀ q₀) := rad_pos_iff.mpr ht.finish
  obtain ⟨C, _, h⟩ := T.heat.plus.toWeak.lens_bound ht hl T.time.tendsto T.launch.tendsto hq.tendsto
  have hr := (T.near_pos ht hq).map_nhds continuous_rad.continuousAt
  have hB := pay hb ((Near.const C).mul hr) (.const 1) zero_lt_one
  unfold Ev
  filter_upwards [h, hr.ev_pos hy, (T.start.map_nhds continuous_rad.continuousAt).ev_pos hx,
    hB, T.heat.cost hb x q] with i hi hy hx hB hc w hw
  rw [mul_one] at hB
  have ha : age x q ≤ |q - x 0| / rad x := by
    unfold age
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by abel)
  calc
    _ ≤ rad x * ‖w‖ * (|q - x 0| / rad x) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ha) (by positivity)
    _ = |q - x 0| * ‖w‖ := by rw [mul_right_comm, mul_div_cancel₀ _ hx.ne']
    _ ≤ _ := (hi w hw).trans (by
      rw [← mul_div_assoc, le_div_iff₀ hy, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hB.trans hc) (norm_nonneg _))

end Track

/-! ## Late bills

Compare endpoint units. The endpoint in the chamber stays compact in
position; momentum and phase derivative are little-oh of
`exp (2*κ*(-t))`. Normalize momentum going through the unit-scale
change, spending at most double the exponent for derivative growth.
The spatial lens lower bound passes directly through the unit-scale
spatial diffeomorphism.
-/

lemma near_span {t : Hy ℝ} (ht : Near atBot t) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 1) ((rad x + |slice b t - x 0|) / exp (-t)) := by
  have hy := ht.map tendsto_neg_atBot_atTop |>.map tendsto_exp_atTop
  have h : Near (𝓝 (-(send b).σ - (0:ℝ))) (-(send b).σ - x 0 / exp (-t)) :=
    (Near.const _).sub ((hx.apply 0).tendsto.div_atTop hy.tendsto)
  have h' : Near (𝓝 (0 + |(-(send b).σ - (0:ℝ))|))
      (rad x / exp (-t) + |-(send b).σ - x 0 / exp (-t)|) :=
    Near.add ((hx.map_nhds continuous_rad.continuousAt).tendsto.div_atTop hy.tendsto)
      (h.map_nhds continuous_abs.continuousAt)
  rw [sub_zero, abs_neg, show |(send b).σ| = 1 by cases b <;> simp [send, mirror], zero_add] at h'
  refine h'.congr (.of_forall ?_)
  intro i
  rw [add_div, ← abs_of_pos (exp_pos (-t)), ← abs_div]
  simp only [abs_of_pos (exp_pos _), slice, qTime, mul_neg, mul_div_assoc, mul_one,
    sub_div, neg_div, div_self (exp_pos _).ne']

lemma age_le {t : Hy ℝ} (ht : Near atBot t) (hx : Near (𝓝 x₀) x)
    (hr : 0 < rad x₀) :
    Ev (-t ≤ 2 * age x (slice b t)) := by
  have h := near_span (b := b) ht hx
  have hx := hx.map_nhds continuous_rad.continuousAt
  have he : Near (𝓝 (log 1 - log (rad x₀))) (age x (slice b t) + t) := by
    refine Near.congr (Near.sub (h.tendsto.log one_ne_zero)
      (hx.tendsto.log hr.ne')) ?_
    refine (hx.ev_pos hr).mono fun hp => ?_
    have hne : (rad x + |slice b t - x 0|) ≠ 0 := by positivity
    rw [log_div hne (exp_pos _).ne', log_exp, age,
      show 1 + |slice b t - x 0| / rad x = (rad x + |slice b t - x 0|) / rad x by
        rw [add_div, div_self hp.ne'],
      log_div hne hp.ne']
    abel
  let k := log 1 - log (rad x₀) - 1
  exact ((ht.ev (eventually_le_atBot (2*k))).and
    ((Near.const k).ev_lt he (sub_lt_self _ zero_lt_one))).mono
      fun ⟨h, h'⟩ => by linarith only [h, h']

lemma swing_small {e v : Hy Phase} {e₀ : Phase} {r : Hy ℝ} (hr : Near (𝓝 0) r)
    (he : Near (𝓝 e₀) (rescale r e)) (hv : Near (𝓝 0) (r • v)) :
    Near (𝓝 0) ((r * r) • fderiv ℝ (swing b) e v) := by
  have ha : Near (𝓝 0) (rescale r (r • v)) := by
    have h := hv.fst.prodMk (hr.smul hv.snd)
    rw [zero_smul] at h
    exact h
  have hd := (he.map_nhds
    ((cd_swing b).continuous_fderiv (by decide)).continuousAt).clm_apply ha
  rw [map_zero] at hd
  have hm : Near (𝓝 0) (rescale r (fderiv ℝ (swing b) e (r • v))) := by
    have d := (cd_swing b).differentiable (by decide)
    exact hd.congr (.of_forall (square (rescaleL r).hasFDerivAt (d _).hasFDerivAt
      (d e).hasFDerivAt (rescaleL r).hasFDerivAt
      (.of_forall (swing_rescale b r)) (r • v)))
  have h := (hr.smul hm.fst).prodMk hm.snd
  rw [zero_smul] at h
  exact h.congr (.of_forall (by intro; rw [map_smul, ← smul_smul]; rfl))

lemma swing_large {e v : Hy Phase} {x : V 3} {r : Hy ℝ} (he : Near (𝓝 x) e.1)
    (hr : Ev (0 ≤ r)) (hv : Near atTop (r * ‖v.1‖)) :
    Near atTop (r * ‖(fderiv ℝ (swing b) e v).1‖) := by
  obtain ⟨K, hK, hk⟩ := ((he.map_nhds (cd_hinge b).continuous.continuousAt).map_nhds
    ((cd_unhinge b).continuous_fderiv (by decide)).continuousAt).bounded
  refine near_atTop.mpr fun a => ?_
  filter_upwards [hr, hk, near_atTop.mp hv (K*a)] with i hr hk ha
  apply le_of_mul_le_mul_left _ hK
  rw [mul_left_comm K r]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hr)
  let x := (swing b e).1
  have hi : fderiv ℝ (unhinge b) x (fderiv ℝ (swing b) e v).1 = v.1 := by
    have d := ((cd_unhinge b).differentiable (by decide) x).hasFDerivAt
    have h := d.comp e (((cd_swing b).differentiable (by decide) e).hasFDerivAt.fst)
    rw [show unhinge b ∘ (fun e => (swing b e).1) = Prod.fst
      from funext fun _ => unhinge_hinge b _] at h
    exact DFunLike.congr_fun (h.unique hasFDerivAt_fst) _
  rw [← hi]
  exact ((fderiv ℝ (unhinge b) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))

namespace Track

variable [ChangeAPI] [Sheet.GentleHighAPI] {s : ℝ} {t : Hy ℝ}
    (he : Entry b g₀ h₀ x₀ p₀ s)
    (hb : Near atTop B) (ht : Near atBot t)

include he

omit [ChangeAPI] [Sheet.GentleHighAPI] in
lemma rad_pos : 0 < rad x₀ :=
  rad_pos_iff.mpr (by simpa using he.leg.start)

include T ht

local notation "e" => phase b g x p s
local notation "F" => ray (gi (face b g))
local notation "J" => phaseD F s e t

omit [ChangeAPI] in
lemma endpoint : ∃ y, Near (𝓝 y) (F s e t).1 := by
  apply exists_near_of_norm_le (C := 0.114)
  filter_upwards [T.entry he, ht.ev (eventually_le_atBot s)] with i hi ht
  rw [show (F s e t).1 = sp (tx t (F s e t).1) from (sp_tx ..).symm]
  exact (norm_le_rad _).trans (le_of_lt (hi.past_i ht).finish)

lemma near_size :
    ∃ k > 0, Near (𝓝 k) (rad (pos (met g) x p (slice b t)) / exp (-t)) := by
  obtain ⟨y, hy⟩ := T.endpoint he ht
  have hp : tx (-(send b).σ) (hinge b y) ≠ 0 :=
    fun h => neg_ne_zero.mpr (send_sign_ne _) (congrFun h 0)
  have h := ((hy.map_nhds (cd_hinge b).continuous.continuousAt).map_nhds
    ((continuousAt_const (y := -(send b).σ)).tx continuousAt_id)).map_nhds
      continuous_rad.continuousAt
  refine ⟨_, rad_pos_iff.mpr hp, h.congr ?_⟩
  filter_upwards [T.entry he, ht.ev (eventually_le_atBot s)] with i hi ht
  rw [pos, (hi.continues ht).2]
  rw [resize, ← show exp (-t) * -(send b).σ = slice b t from by
    rw [slice, qTime, mul_neg, mul_neg, mul_comm], tx_smul, rad_smul,
    abs_of_pos (exp_pos _), mul_div_cancel_left₀ _ (exp_pos _).ne']
  rfl

include hb in
omit [ChangeAPI] [Sheet.GentleHighAPI] in
lemma cost_late {a : ℝ} (ha : 0 < a) (ha' : a ≤ 4 * κ) :
    Ev (B * exp (a * -t) ≤ cost B ν x (slice b t)) := by
  have h := age_le (b := b) ht T.start (rad_pos he)
  refine (h.and (near_atTop.mp hb 0)).mono fun ⟨h, hb⟩ =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb
  exact (mul_le_mul_of_nonneg_left h ha.le).trans
    (by rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [ha', T.heat.margin]) (age_nonneg _ _))

lemma decay {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 0) (phaseNorm (pos (met g) x p (slice b t)) (jac g x p (slice b t) w) /
      exp (4*κ*(-t))) := by
  have h : Near (𝓝 0) (exp (2*κ*t) • J) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using!
      (T.highTail he t ht).jac.tendsto
  have hz : Near (𝓝 0) (exp (2*κ*t) • J (variation b g x p s w)) :=
    h.clm_apply (T.near_variation he hw)
  obtain ⟨y, hy⟩ := T.endpoint he ht
  have he' : Near (𝓝 (y,0)) (rescale (exp (2*κ*t)) (F s e t)) := by
    apply hy.prodMk
    refine (h.clm_apply ((Near.const 0).prodMk (T.near_phase he).snd)).snd.congr ?_
    filter_upwards [T.entry he, ht.ev (eventually_le_atBot s)] with i hi ht
    change (exp (2*κ*t) • J (radial e)).2 = _
    rw [(hi.past_i ht).lives.phaseD_radial]; rfl
  have hscale : Near (𝓝 0) (exp (2*κ*t)) :=
    tendsto_exp_atBot.comp (ht.tendsto.const_mul_atBot (mul_pos (by norm_num) T.heat.pos))
  have hz := swing_small (b := b) hscale he' hz
  simp_rw [← exp_add, ← add_mul, show (2:ℝ)+2=4 by norm_num] at hz
  obtain ⟨k, hk, hk'⟩ := T.near_size he ht
  have hm := (hz.fst.norm.div hk' hk.ne').add (hz.snd.norm.mul hk')
  rw [Prod.fst_zero, Prod.snd_zero, norm_zero, zero_div, zero_mul, add_zero] at hm
  refine hm.congr (((T.entry he).and (ht.ev (eventually_le_atBot s))).mono
    fun ⟨hi, h⟩ => ?_)
  rw [jac, hi.jac h, phaseNorm, resize, Prod.smul_fst, Prod.smul_snd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [mul_neg, exp_neg (4 * κ * t)]
  rw [exp_neg t]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, add_mul]
  ac_rfl

include hb

lemma bounds_late : Ev (Bounds B ν (met g) x p (slice b t)) := by
  obtain ⟨k, hk, hy⟩ := T.near_size he ht
  have hx := near_span (b := b) ht T.start
  refine bounds_of ?_ ?_ ?_
  · exact (pay hb hx hy hk).mono fun h => by
      rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (exp_pos _)] at h
  · exact (pay hb hy hx zero_lt_one).mono fun h => by
      rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (exp_pos _)] at h
  intro w w₀ hw hn
  have hk := T.heat.pos
  have h := near_phaseNorm T.start (rad_pos he) hw
  have hp := phaseNorm_pos (rad_pos he) hn
  refine (((pay hb (T.decay he ht hw) h hp).and (h.ev_pos hp)).and
    (T.cost_late he hb ht (by positivity) le_rfl)).mono fun ⟨⟨h, hp⟩, hc⟩ => ?_
  rw [div_le_iff₀ (exp_pos _), mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc hp.le)

lemma lens_late (hf : Focus b g₀ h₀ x₀ p₀ s) :
    Ev (Flight.Lens B ν (met g) x p (slice b t)) := by
  refine lens_of fun w w₀ hw hn hd => ?_
  have hd₀ : p₀ ⬝ᵥ w₀ = 0 :=
    ((T.freq.prodMk hw).map_nhds
      (continuous_fst.dotProduct continuous_snd).continuousAt).eq_of_const hd
  have hw' := T.near_variation he ((Near.const 0).prodMk hw)
  have hl := (T.highTail he t ht).slow hw'
    (fun h => hn (hf.rank _ hd₀ h))
  obtain ⟨_, he'⟩ := T.endpoint he ht
  have hl := swing_large (b := b) he' (.of_forall (exp_pos _).le) hl
  obtain ⟨k, hk, hy⟩ := T.near_size he ht
  have hp := pay hb
    (((T.start.map_nhds continuous_rad.continuousAt).mul hw.norm).mul hy)
    (.const 1) zero_lt_one
  have hc := T.cost_late he hb ht (mul_pos (by norm_num) T.heat.pos)
    (mul_le_mul_of_nonneg_right (show (0.001:ℝ) ≤ 4 by norm_num) T.heat.pos.le)
  filter_upwards [T.entry he, ht.ev (eventually_le_atBot s), hp, hy.ev_pos hk,
    near_atTop.mp hl 1, near_atTop.mp hb 0, hc] with i hi ht hp hy hl hb hc
  refine (mul_le_of_le_one_right (mul_nonneg (rad_nonneg _) (norm_nonneg _))
    (min_le_left ..)).trans ?_
  rw [jac, hi.jac ht, resize, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    mul_comm (exp _), ← div_div_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hy]
  exact hp.trans ((mul_le_mul_of_nonneg_left hl hb).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)))

end Track

namespace Track
open SmoothBranching.Ultra.Extensions

variable [LensAPI] [ChangeAPI] [Sheet.GentleHighAPI] (hb : Near atTop B)
    {s : ℝ} (he : Entry b g₀ h₀ x₀ p₀ s)

include T hb he

/-- The whole tail bill under strong convergence. The budget `B`
can be arbitrarily slowly divergent. -/
public lemma past_cases (hq : Ev (toward b q ≤ toward b (x 0))) :
    Ev (Bounds B ν (met g) x p q) ∧
    (Focus b g₀ h₀ x₀ p₀ s → Ev (Flight.Lens B ν (met g) x p q)) := by
  have ti : Function.Involutive (toward b) := by intro; cases b <;> simp
  by_cases hlo : ∃ lo : ℝ, Ev (lo ≤ toward b q)
  · obtain ⟨lo, hlo⟩ := hlo
    have tc : Continuous (toward b) := continuous_const.mul continuous_id
    have hn := T.time.map_nhds tc.continuousAt
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := lo) (b := toward b (x₀ 0) + 1)).exists_near
      (hlo.and ((hq.and (hn.ev (eventually_le_nhds (lt_add_one _)))).mono
        fun ⟨h, h'⟩ => h.trans h'))
    have hq' := (hr.map_nhds tc.continuousAt).congr (.of_forall (ti q))
    have hu := (hq'.map_nhds tc.continuousAt).le hn hq
    have ht := he.past hu
    exact ⟨T.bounds_finite hb ht hq', fun hf =>
      T.lens_finite hb ht hq' (hu.lt_or_eq.imp (hf.lens _) (fun h => ti.injective h.symm))⟩
  have hlo (a : ℝ) : Ev (toward b q < a) :=
    (ev_not.mpr (fun h => hlo ⟨a, h⟩)).mono fun h => not_le.mp h
  have hq' : Near atBot (toward b q) := tendsto_atBot.mpr fun a => (hlo a).mono fun h => h.le
  let t : Hy ℝ := -log (-toward b q)
  have ht : Near atBot t :=
    ((hq'.map tendsto_neg_atBot_atTop).map tendsto_log_atTop).map tendsto_neg_atTop_atBot
  have hqt : Ev (slice b t = q) := (hlo 0).mono fun h =>
    ti.injective ((toward_slice b t).trans (qTime_neg_log h))
  exact ⟨((T.bounds_late he hb ht).and hqt).mono fun ⟨h, h'⟩ => h' ▸ h,
    fun hf => ((T.lens_late he hb ht hf).and hqt).mono fun ⟨h, h'⟩ => h' ▸ h⟩

end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross
