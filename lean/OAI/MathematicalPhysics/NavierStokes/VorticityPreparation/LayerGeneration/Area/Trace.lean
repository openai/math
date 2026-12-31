module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Dyn.LocalTestForSignedAreaTrace
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Play
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Dyn.Pulse

/-!
# Imprint of a calibrated seed
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Dyn

open Set Filter VortexLayer Phys Z
open scoped ContDiff Topology FastNormed FastVector

/-!
## Release forecast

Port proxies need only approximate the actual fields **in value**.
One proxy, hence one seed, works across a vertical segment.
-/

section Forecast

open Rigging

/-! ### Stowing the source and letter -/

/-- Source from a port impulse/vorticity pair. -/
def grab : (R3 × R3) →L[ℝ] R3 :=
  putCLM.comp ((hor.comp (.fst ..)).prod ((EuclideanSpace.proj 2).comp (.snd ..)))

lemma grab_apply (v : R3 × R3) :
    grab v = put (hor v.1) (v.2 2) := rfl

lemma norm_grab : ‖grab‖ ≤ 2 := by
  apply grab.opNorm_le_bound (by norm_num)
  intro v
  rw [grab_apply, two_mul]
  exact (norm_put_le ..).trans (add_le_add ((norm_hor_le _).trans (norm_fst_le _))
    ((PiLp.norm_apply_le v.2 2).trans (norm_snd_le _)))

lemma source_stow (r : ℝ) (b : R2) (v : R3 × R3) :
    source (stow r b v) = grab v := by
  rw [source_mw, stow_apply, GS.m_pack, GS.w_pack, transp_ramp_apply, aft_apply, grab_apply]
  rfl

lemma select_stow (r : ℝ) (b : R2) (v : R3 × R3) :
    select (stow r b v) = r • grab v.swap - N b (grab v) := by
  rw [select_mw, stow_apply, GS.m_pack, GS.w_pack, transp_ramp_apply, aft_apply, grab_apply,
    N_apply, grab_apply]
  ext i
  fin_cases i <;> simp [dot, Fin.sum_univ_two] <;> ring

lemma select_turn (r : ℝ) (b : R2) (g : GS) :
    select (turn r b g) = r • select g - N b (source g) :=
  select_stow r b (GS.m g, GS.w g)

variable {d : Rigging} {r : Ripple} {x y a : R3}

/-! ### Seed of a proxy -/

private def sig (F : R3 → R3) (z : R3) := grab (F z, curl F z)

private def make (F : R3 → R3) (z : R3) : Seed where
  a := sig F z
  A := (fderiv ℝ (sig F) z).comp insetXY

private lemma make_letter {F : R3 → R3} {z : R3} (hf : DifferentiableAt ℝ F z)
    (hc : DifferentiableAt ℝ (curl F) z) :
    (make F z).letter = !₂[partialDeriv 1 (curl F) z 2,
      -partialDeriv 0 (curl F) z 2, curl F z 2] := by
  have ha (u : R2) :
      (make F z).A u = grab (fderiv ℝ F z (insetXY u), fderiv ℝ (curl F) z (insetXY u)) :=
    DFunLike.congr_fun (grab.hasFDerivAt.comp z
      (hf.hasFDerivAt.prodMk hc.hasFDerivAt)).fderiv (insetXY u)
  have e₀ : insetXY (unitVec 0) = unitVec 0 := by
    ext i; fin_cases i <;> simp [insetXY_apply, unitVec_apply]
  have e₁ : insetXY (unitVec 1) = unitVec 1 := by
    ext i; fin_cases i <;> simp [insetXY_apply, unitVec_apply]
  rw [Seed.letter, ha, ha, e₀, e₁]
  rfl

section
open Purify Metric

variable {p : TierBudgets} {b : Port} {Λ : Finset ℝ} {f : Target}
  {m W F : R3 → R3} {z : R3} (h : PortProxy p b Λ f m W z F)

include h

private lemma make_jet : JetBoundOn 2 1 1 (sig F) (closedBall z 1) 1 :=
  ((h.jet.prodMk h.jetcurl).map grab).weaken (by payfund [norm_grab])

private lemma make_small : ‖(make F z).a‖ ≤ 1 ∧ ‖(make F z).A‖ ≤ 1 := by
  have j := make_jet h z (mem_closedBall_self zero_le_one)
  refine ⟨j.norm_le, (ContinuousLinearMap.opNorm_comp_le ..).trans ?_⟩
  payfund [j.fderiv_le zero_lt_one (by decide), norm_insetXY]

private lemma make_match :
    ‖(make F z).letter - letter (signal Λ f) (b.cart z)‖ ≤ p.D ^ (1.49 : ℝ) := by
  have hz := mem_closedBall_self (x := z) zero_le_one
  rw [make_letter ((h.jet z hz).smooth.differentiableAt (by decide))
    ((h.jetcurl z hz).smooth.differentiableAt (by decide)), letter]
  apply (norm_le_sum_coord _).trans
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs]
  have neg (x y : ℝ) : |-x - -y| = |x - y| := by rw [neg_sub_neg, abs_sub_comm]
  refine ((add_le_add (add_le_add (h.horiz 1 (by decide))
    ((neg ..).le.trans (h.horiz 0 (by decide)))) h.third)).trans ?_
  payfund []

private lemma make_affine {y : R3} {v : R2} (hv : ‖v‖ ≤ p.E⁻¹)
    (hy : ‖y - z - insetXY v‖ ≤ p.E ^ (-4 : ℝ)) :
    ‖(m y, W y)‖ ≤ 1 ∧
    ‖grab (m y, W y) - ((make F z).a + (make F z).A v)‖ ≤ p.E ^ (-1.9 : ℝ) := by
  have hz := mem_closedBall_self (x := z) zero_le_one
  have near : ‖y - z‖ ≤ 4 * p.E⁻¹ :=
    (norm_le_norm_sub_add _ (insetXY v)).trans (by payfund [hy, norm_insetXY_apply v, hv])
  have hy' := mem_closedBall.mpr ((dist_eq_norm y z).le.trans
    (near.trans (show _ ≤ 1 by payfund [])))
  let Y := (F y, curl F y)
  have he : ‖(m y, W y) - Y‖ ≤ p.E ^ (-7 : ℝ) :=
    max_le (h.near y hy') (h.nearcurl y hy')
  have hb : ‖Y‖ ≤ p.D ^ (0.7 : ℝ) := max_le (h.jet y hy').norm_le (h.jetcurl y hy').norm_le
  refine ⟨(norm_le_norm_sub_add _ Y).trans (by payfund [he, hb]), ?_⟩
  let L := fderiv ℝ (sig F) z
  have hL : ‖L‖ ≤ 1 := ((make_jet h z hz).fderiv_le zero_lt_one (by decide)).trans (by simp)
  have tay : ‖sig F y - (sig F z + L (y - z))‖ ≤ 1 * (‖y - z‖ / 1) ^ 2 := by
    have hj := JetBoundOn.taylor_le (k := 1) (x := z) (y := y - z) ((make_jet h).subset (by
      rw [add_sub_cancel]
      exact (convex_closedBall z 1).segment_subset hz hy')) zero_lt_one
    rw [add_sub_cancel, taylorApprox_one] at hj
    exact hj
  change ‖grab (m y, W y) - (sig F z + L (insetXY v))‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (sig F y) _).trans
  change ‖_ - grab Y‖ + _ ≤ _
  rw [← map_sub]
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (sig F z + L (y - z)) _)).trans ?_
  rw [add_sub_add_left_eq_sub, ← map_sub]
  payfund [he, norm_grab, tay, near, hL, hy]

end

/-! ### Segment geometry -/

def plumb (x : R3) (t : ℝ) := x + t • ez

lemma d_plumb (x : R3) (t : ℝ) : HasDerivAt (plumb x) ez t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const ez).const_add x

lemma plumb_add (x : R3) (u v : ℝ) : plumb x (u + v) = plumb (plumb x u) v := by
  simp only [plumb, add_smul, add_assoc]

lemma plumb_box {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : t ∈ Icc 0 B) :
    plumb x t ∈ box x B 1 := by
  rw [mem_box, plumb, add_sub_cancel_left, map_smul, vertScale_ez, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), norm_ez, mul_one]
  exact (mul_inv_le_iff₀ hB).mpr (by rw [one_mul]; exact ht.2)

/-- Length of one vertical test segment. -/
def span (d : Rigging) := d.Q⁻¹ * d.p.E ^ 9

attribute [trop_rule] span.eq_1

def ladder (d : Rigging) (x : R3) :=
  plumb x '' Icc 0 (span d)

lemma span_range (h : d.OK) : 0 < span d ∧ span d ≤ d.p.V⁻¹ := by
  constructor <;> payfund [h.pitch, h.q]

lemma segment_size (ha : a ∈ ladder d x) : ‖a - x‖ ≤ span d := by
  obtain ⟨t, ht, rfl⟩ := ha
  simpa [plumb, norm_smul, abs_of_nonneg ht.1] using ht.2

lemma segment_hor (ha : a ∈ ladder d x) : hor a = hor x := by
  obtain ⟨t, ht, rfl⟩ := ha
  simp [plumb]

lemma segment_box (h : d.OK) (ha : a ∈ ladder d x) :
    a ∈ box x d.p.V⁻¹ 1 := by
  obtain ⟨t, ht, rfl⟩ := ha
  exact plumb_box (by payfund []) ⟨ht.1, ht.2.trans (span_range h).2⟩

/-- Horizontal increment plus a slip charged to vertical distance. -/
lemma slip {B : Flat} {Φ : R3 → R3} {v T : ℝ} (h : Maps B Φ v)
    (hs : segment ℝ x y ⊆ B.dom)
    (hb : ∀ z ∈ segment ℝ x y, ‖tilt Φ 1 z‖ ≤ T) :
    ‖Φ y - Φ x - insetXY (hor (y - x))‖ ≤ |y 2 - x 2| * (T + |v|) := by
  let L := insetXY.comp hor
  rw [show insetXY (hor (y - x)) = L y - L x from map_sub L y x, sub_sub_sub_comm]
  apply norm_sub_along_segment (f := Φ - ⇑L)
    (fun z _ => (h.diff z).sub L.differentiableAt)
  intro z hz
  have hr := h.ramp_eq (hs hz) 1
  rw [vertScale_one, mul_one, mul_one] at hr
  rw [((h.diff z).hasFDerivAt.sub L.hasFDerivAt).fderiv, hr, sub_apply, ramp_apply]
  change ‖put _ _ - put (hor (y - x)) 0‖ ≤ _
  rw [← put_sub, add_sub_cancel_left, sub_zero, mul_comm v, put_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_put_le ..).trans
    (add_le_add (hb z hz) le_rfl)) (abs_nonneg _)

namespace Run

variable (R : Run d r)
include R

lemma span_hot (hx : 0.602 ≤ d.n.U.hot x) (ha : a ∈ ladder d x) :
    0.601 ≤ d.n.U.hot a :=
  R.warm .U hx (segment_box R.ok ha) (by norm_num)

lemma near_dom (hx : 0.601 ≤ d.n.U.hot x) (hy : y ∈ box x d.p.V⁻¹ 8) :
    segment ℝ x y ⊆ d.U.dom :=
  (convex_box.segment_subset (by simp) hy).trans fun _ hz => R.dom (R.hot hx hz)

private lemma wind_slip (hx : 0.601 ≤ d.n.U.hot x) (ha : a ∈ ladder d x) (hy : y ∈ patch d a) :
    ‖d.wind y - d.wind x - insetXY (hor (y - a))‖ ≤ d.p.E ^ (-4 : ℝ) := by
  have hs := R.near_dom hx (box_mono (by norm_num)
    (box_trans (segment_box R.ok ha) (patch_box R.ok _ hy)))
  rw [map_sub, segment_hor ha, ← map_sub]
  apply (slip R.ok.exit.maps (R.ok.chartU.dom ▸ hs)
    (fun _ hz => R.ok.tilt_wind 1 (hs hz))).trans
  have hz : |a 2 - x 2| ≤ span d := (PiLp.norm_apply_le (a - x) 2).trans (segment_size ha)
  rw [abs_one, abs_of_nonneg (sq_nonneg d.Sc)]
  payfund [abs_sub_le (y 2) (a 2) (x 2), (patch_axes R.ok hy).2, hz, R.ok.q, R.ok.pitch]

omit R in
lemma tile_cont (h : d.OK) : ContinuousOn (tile d) d.U.dom :=
  fun _ hz => ((continuousWithinAt_const (b := d.h⁻¹)).smul
    ((h.chartU.chart.diff (left_mem_Icc.mpr h.rs) hz).continuousAt.continuousWithinAt))

private lemma tile_short (hx : 0.601 ≤ d.n.U.hot x) (ha : a ∈ ladder d x) :
    ‖tile d a - tile d x‖ ≤ d.p.E ^ (-4 : ℝ) := by
  have hs := R.near_dom hx (box_mono (by norm_num) (segment_box R.ok ha))
  have hc := R.ok.chartU.chart
  have ht := left_mem_Icc.mpr R.ok.rs
  have hF : ‖d.U.F release a - d.U.F release x‖ ≤
      d.p.geo ^ 2 * (d.R release ^ 2 * span d) := by
    apply norm_sub_along_segment (fun _ hz => hc.diff ht (hs hz))
    intro z hz
    rw [hc.fderiv_eq ht, ContinuousLinearMap.comp_apply]
    have inv : ‖(d.U.ax release).inverse‖ ≤ d.R release ^ 2 := hc.norm_inverse_ax ht
    payfund [hc.norm_L ht (hs hz), inv, segment_size ha, (span_range R.ok).1]
  rw [tile, tile, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ d.h⁻¹ by payfund [R.ok.pitch])]
  have dep := R.ok.timing.release_depth
  payfund [hF, dep.1, dep.2, R.ok.q, R.ok.pitch]

/-! ### Match to the request -/

/-- Input target for one chord point or variation. -/
def target (i : Eye) : Target := i.mail d.p R.s R.u

def message (i : Eye) := letter (Purify.signal R.Λ.base (R.g.req (R.target i)))

lemma ink_hit (i : Eye) :
    Purify.Hit d.p d.port R.Λ.base (R.g.req (R.target i))
      (i.port d R.f R.u).m (i.port d R.f R.u).W := by
  cases i with
  | side b =>
    change Purify.Hit _ _ _ (R.g.req (R.s.base.f + _ • R.s.tan.f)) _ _
    rw [map_add, map_smul]
    exact (R.verdict.base _ ((R.hit b).trans (by norm_num [head]))).hits
  | sec => exact (R.verdict.shot R.u (R.inside.trans (by norm_num))).hits

lemma paint (i : Eye) :
    Painted d R.k R.Λ (r.area d) (R.target i) (R.g.up (R.target i)) (R.message i) := by
  apply R.scheme.paint
  cases i with
  | side b => exact (R.scan _ (R.unit b)).target
  | sec => exact TargetOK.tangent (fun _ hu => (R.scan _ hu).target)

lemma message_lip (i : Eye) (x y : R3) : ‖R.message i y - R.message i x‖ ≤ ‖y - x‖ := by
  simpa using (R.paint i).jet.norm_sub_le_unit le_rfl convex_univ (mem_univ y) (mem_univ x)

private lemma select_small {v : R3 × R3} (hy : y ∈ d.U.dom) (hv : ‖v‖ ≤ 1) :
    ‖select (stow d.q⁻¹ (tilt d.wind d.Q⁻¹ y) v)‖ ≤ d.p.E ^ (-4 : ℝ) := by
  rw [select_stow]
  have ht := R.ok.tilt_wind d.Q⁻¹ hy
  rw [abs_of_pos (show 0 < d.Q⁻¹ by payfund [R.ok.q, R.ok.pitch])] at ht
  apply (norm_sub_le ..).trans
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ d.q⁻¹ by payfund [R.ok.q])]
  have hswap : ‖v.swap‖ ≤ 1 := by simpa [Prod.norm_def, max_comm] using hv
  payfund [hv, hswap, ht, R.ok.q, R.ok.pitch, norm_grab, R.costs.coupling]

/-- Release forecast: the same seed across an entire segment. -/
theorem forecast (hx : 0.602 ≤ d.n.U.hot x) :
    ∃ s : Eye → Seed, ∀ a ∈ ladder d x,
      R.LocalSeed a s ∧
        ∀ i, ‖(s i).letter - R.message i (tile d a)‖ ≤ d.p.D ^ (1.48 : ℝ) := by
  have hx' : 0.601 ≤ d.n.U.hot x := by linarith
  have dom := R.dom (show 0.60 ≤ d.n.U.hot x by linarith)
  choose F hF using (fun i => R.ink_hit i (d.wind x) (R.ok.wind_inside dom))
  let s i := make (F i) (d.wind x)
  refine ⟨s, fun a ha => ⟨?_, ?_⟩⟩
  · refine ⟨fun i => (make_small (hF i)).1, fun i => (make_small (hF i)).2, ?_⟩
    intro i y hy
    have hot := R.patch_hot (R.span_hot hx ha) hy
    have lit : y ∈ d.litU := le_trans (by norm_num) hot
    obtain ⟨hv, hmatch⟩ := make_affine (hF i) (patch_axes R.ok hy).1
      (R.wind_slip hx' ha hy)
    have he : R.G i release y = _ := release_read R.ok R.early R.hit lit i
    rw [he, source_stow]
    exact ⟨R.select_small (R.dom hot) hv, hmatch⟩
  · intro i
    have eq : tile d x = d.port.cart (d.wind x) := by
      rw [tile, R.ok.exit.place x dom]
      rfl
    have h₁ : ‖(s i).letter - R.message i (tile d x)‖ ≤ d.p.D ^ (1.49 : ℝ) := by
      rw [eq]; exact make_match (hF i)
    have h₂ := (R.message_lip i _ _).trans (R.tile_short hx' ha)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (R.message i (tile d x)) _).trans
    rw [norm_sub_rev (R.message i (tile d x))]
    payfund [h₁, h₂]

end Run

end Forecast

/-!
## The vertical trace

Read out each short segment with a common seed. Subtracting
an explicit vertical derivative reveals the signed area
contribution pointwise; after integration we recover the calibrated
message.

Transfers the result also to the inserted body.
-/

section Trace

open Rigging _root_.MeasureTheory

/-! ### The remaining output as vertical primitive plus area -/

def wedge (b c : R2) : ℝ := (b 0 * c 1 - b 1 * c 0) / 2

def Seed.potential (s : Seed) (b : R2) :=
  N b (s.a - (1 / 2 : ℝ) • s.A b)

def Seed.tail (s : Seed) (b c : R2) :=
  N c (s.a - s.A b) - wedge b c • s.letter

private lemma split_A (s : Seed) (b : R2) :
    s.A b = b 0 • s.A (unitVec 0) + b 1 • s.A (unitVec 1) := by
  nth_rw 1 [← sum_unitVec b]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul]

/-- Alternating bilinear identity. -/
private lemma alt (s : Seed) (b c : R2) :
    wedge b c • s.letter =
      (1 / 2 : ℝ) • (N b (s.A c) - N c (s.A b)) := by
  rw [split_A s c, split_A s b, N_apply, N_apply, Seed.letter, wedge]
  ext i
  fin_cases i <;> simp <;> ring

lemma Seed.d_potential (s : Seed) {b : ℝ → R2} {c : R2} {t Q : ℝ}
    (hb : HasDerivAt b (Q • c) t) :
    HasDerivAt (fun u => s.potential (b u)) (Q • s.tail (b t) c) t := by
  have hb' := N.hasFDerivAt.comp_hasDerivAt t hb
  have ha := ((s.A.hasFDerivAt.comp_hasDerivAt t hb).const_smul (1 / 2 : ℝ)).const_sub s.a
  convert! hb'.clm_apply ha using 1
  rw [tail, alt]
  simp only [Function.comp_apply, map_sub, map_smul, smul_apply, map_neg, Pi.smul_apply]
  module

private lemma compare {f g : ℝ → R3} {l B : ℝ} (hl : 0 ≤ l)
    (hf : ContinuousOn f (Icc 0 l)) (hg : ContinuousOn g (Icc 0 l))
    (near : ∀ t ∈ Icc 0 l, ‖f t - g t‖ ≤ B) :
    ‖∫ t in 0..l, f t‖ ≤ B * l + ‖∫ t in 0..l, g t‖ := by
  simpa only [sub_zero] using compare_cell hl hf hg near

/-! ### Output and accuracy -/

def amp (d : Rigging) := d.p.a * d.q
attribute [trop_rule] amp.eq_1

namespace Run

variable {d : Rigging} {r : Ripple} (R : Run d r) {x y : R3}

/-- Flat readout. -/
def raw (i : Eye) (x : R3) :=
  amp d • select (R.G i d.g x)

def color (i : Eye) := ink d (r.area d) (R.message i)

def goal (i : Eye) := letter (profile R.Λ (R.g.up (R.target i)))

def loss (i : Eye) (x : R3) := R.raw i x - R.goal i x

include R in
lemma end_mem : d.g ∈ era d := right_mem_Icc.mpr R.ok.rg

include R in
lemma soft : Soft d.p (d.fastU.d d.g) (d.p.tierBudget 221000) := by
  change Soft d.p (d.p.V * d.R d.g ^ 2)⁻¹ _
  unfold Soft
  constructor
  · payfund [R.ok.r_at_g]
  exact ⟨by payfund [], by payfund [R.ok.r_at_g]⟩

private lemma raw_jet (i : Eye) (hx : 0.60 ≤ d.n.U.hot x) :
    DJetAt 2 (d.fastU.d d.g) (R.raw i) x (d.p.E ^ 4) :=
  (((R.jet R.end_mem hx i).map select).const_smul (amp d)).weaken (by
    rw [abs_of_pos (show 0 < amp d by payfund [R.ok.q])]
    payfund [R.ok.q, R.costs.output])

/-- The flat readout is the nominal calibration integrand plus a
vertical derivative, up to small pointwise error. -/
private lemma day (i : Eye) {s : Eye → Seed} (hx : 0.601 ≤ d.n.U.hot x)
    (seed : R.LocalSeed x s)
    (match' : ‖(s i).letter - R.message i (tile d x)‖ ≤ d.p.D ^ (1.48 : ℝ)) :
    ‖(R.raw i x - R.color i x) - amp d • (s i).tail (r.B d d.g x) (r.Bp d d.g x)‖ ≤
      d.p.D ^ (0.47 : ℝ) := by
  rw [raw, color, ink, Seed.tail]
  change ‖(_ - ((amp d) * r.area d x) • _) -
    amp d • (_ - r.area d x • _)‖ ≤ _
  rw [← smul_smul, ← smul_sub, ← smul_sub, sub_sub_sub_comm,
    ← smul_sub (r.area d x), norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans
  rw [norm_smul, norm_sub_rev (R.message i _) _, Real.norm_eq_abs (r.area d x),
    Real.norm_of_nonneg (show 0 ≤ amp d by payfund [R.ok.q])]
  have dom := R.dom (le_trans (by norm_num) hx)
  payfund [R.ripple.good.size_area R.ok dom, R.ok.q, R.arrival R.pulsing hx seed i, match']

include R in
private lemma boundary {s : Seed} (ha : ‖s.a‖ ≤ 1) (hA : ‖s.A‖ ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (dom : ∀ t ∈ Icc 0 l, plumb x t ∈ d.U.dom) :
    let tail := fun t => amp d • s.tail (r.B d d.g (plumb x t)) (r.Bp d d.g (plumb x t))
    ContinuousOn tail (Icc 0 l) ∧ ‖∫ t in 0..l, tail t‖ ≤ d.p.E ^ 4 / d.Q := by
  intro tail
  let b := fun t => r.B d d.g (plumb x t)
  let c := fun t => r.Bp d d.g (plumb x t)
  have w := R.ripple.good
  have db t (ht : t ∈ Icc 0 l) : HasDerivAt b (d.Q • c t) t := by
    have diff := (w.reg_B R.ok (dom t ht)).differentiableAt (by simp)
    rw [show d.Q • c t = _ from (w.axial R.ok (dom t ht)).symm]
    exact diff.hasFDerivAt.comp_hasDerivAt t (d_plumb x t)
  have ht : ContinuousOn tail (Icc 0 l) := by
    have cb : ContinuousOn b (Icc 0 l) := fun t h => (db t h).continuousAt.continuousWithinAt
    have cc : ContinuousOn c (Icc 0 l) := fun t h =>
      ((w.reg_Bp R.ok (dom t h)).continuousAt.comp (d_plumb x t).continuousAt).continuousWithinAt
    change ContinuousOn (fun t => amp d • s.tail (b t) (c t)) _
    refine continuousOn_const.fun_smul ?_
    unfold Seed.tail wedge
    fun_prop
  refine ⟨ht, ?_⟩
  let U := fun t => (amp d / d.Q) • s.potential (b t)
  have hu t (h : t ∈ uIcc 0 l) : HasDerivAt U (tail t) t := by
    have hd := (s.d_potential (db t (uIcc_of_le hl ▸ h))).const_smul (amp d / d.Q)
    rw [smul_smul, div_mul_cancel₀ _ (by payfund [R.ok.pitch, R.ok.q])] at hd
    exact hd
  have hp t (h : t ∈ Icc 0 l) : ‖s.potential (b t)‖ ≤ 1 := by
    have hb : ‖b t‖ ≤ d.p.tierBudget 113000 * d.p.r := w.size_B R.ok R.end_mem (dom t h)
    rw [Seed.potential]
    have hhalf : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
    payfund [R.costs.coupling, ha, hA, hb, hhalf]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hu (ht.intervalIntegrable_of_Icc hl)]
  dsimp only [U]
  rw [← smul_sub, norm_smul,
    Real.norm_of_nonneg (show 0 ≤ amp d / d.Q by payfund [R.ok.pitch, R.ok.q])]
  payfund [hp l ⟨hl, le_rfl⟩, hp 0 ⟨le_rfl, hl⟩, R.ok.pitch, R.ok.q]

private lemma goal_jet (i : Eye) (x : R3) :
    DJetAt 2 (d.fastU.d d.g) (R.goal i) x (d.p.tierBudget 171000) :=
  ((R.spell R.palette (R.paint i).letters R.soft).letter x (mem_univ x)).order (by
    unfold high; omega)

private lemma loss_jet (i : Eye) (hx : 0.60 ≤ d.n.U.hot x) :
    DJetAt 2 (d.fastU.d d.g) (R.loss i) x (d.p.E ^ 5) :=
  ((R.raw_jet i hx).sub (R.goal_jet i x)).weaken (by payfund [])

private lemma cont (i : Eye) {l : ℝ}
    (hot : ∀ t ∈ Icc 0 l, 0.60 ≤ d.n.U.hot (plumb x t)) :
    ContinuousOn (fun t => R.raw i (plumb x t)) (Icc 0 l) ∧
    ContinuousOn (fun t => R.color i (plumb x t)) (Icc 0 l) ∧
    ContinuousOn (fun t => R.goal i (plumb x t)) (Icc 0 l) := by
  have color : ContinuousOn (R.color i) d.U.dom :=
    (continuousOn_const.mul (R.ripple.good.continuous_area R.ok)).smul
      ((R.paint i).jet.contDiff.continuous.comp_continuousOn (tile_cont R.ok))
  refine ⟨fun t ht => ?_, color.comp (fun _ _ => ?_) (fun t ht => R.dom (hot t ht)), fun t _ => ?_⟩
  · exact (((R.raw_jet i (hot t ht)).smooth R.soft.1.ne').continuousAt.comp
      (d_plumb x t).continuousAt).continuousWithinAt
  · exact (d_plumb _ _).continuousAt.continuousWithinAt
  · exact (((R.goal_jet i _).smooth R.soft.1.ne').continuousAt.comp
      (d_plumb x t).continuousAt).continuousWithinAt

include R in
lemma plumb_hot (hx : 0.61 ≤ d.n.U.hot x) {l : ℝ} (hl : l ∈ Icc 0 d.p.V⁻¹) (t : ℝ)
    (ht : t ∈ Icc 0 l) : 0.602 ≤ d.n.U.hot (plumb x t) :=
  R.warm .U hx (plumb_box (by payfund []) (Icc_subset_Icc le_rfl hl.2 ht)) (by norm_num)

private lemma run_segment (i : Eye)
    (hx : 0.602 ≤ d.n.U.hot x) {l : ℝ} (hl : l ∈ Icc 0 (span d)) :
    ‖∫ t in 0..l, (R.raw i (plumb x t) - R.color i (plumb x t))‖ ≤
      d.p.D ^ (0.47 : ℝ) * l + d.p.E ^ 4 / d.Q := by
  have mem t (ht : t ∈ Icc 0 l) : plumb x t ∈ ladder d x :=
    ⟨t, Icc_subset_Icc le_rfl hl.2 ht, rfl⟩
  have hot t (ht : t ∈ Icc 0 l) : 0.60 ≤ d.n.U.hot (plumb x t) :=
    le_trans (by norm_num) (R.span_hot hx (mem t ht))
  have dom t (ht : t ∈ Icc 0 l) := R.dom (hot t ht)
  obtain ⟨s, hs⟩ := R.forecast hx
  have hz := (hs _ (mem 0 ⟨le_rfl, hl.1⟩)).1
  obtain ⟨cont, bound⟩ := R.boundary (hz.amp i) (hz.slope i) hl.1 dom
  obtain ⟨cr, cc, -⟩ := R.cont i hot
  refine (compare hl.1 (cr.sub cc) cont ?_).trans (add_le_add le_rfl bound)
  intro t ht
  have hm := mem t ht
  exact R.day i (R.span_hot hx hm) (hs _ hm).1 ((hs _ hm).2 i)

/-- Combining with calibration gives the U test. -/
private lemma test_U (i : Eye)
    (hx : 0.61 ≤ d.n.U.hot x) {l : ℝ} (hl : l ∈ Icc 0 d.p.V⁻¹) :
    ContinuousOn (fun t => R.loss i (plumb x t)) (Icc 0 l) ∧
    ‖∫ t in 0..l, R.loss i (plumb x t)‖ ≤
      d.p.D ^ (0.43 : ℝ) * l + d.p.V ^ (-1.26 : ℝ) := by
  let f := fun t => R.raw i (plumb x t)
  let g := fun t => R.color i (plumb x t)
  let v := fun t => R.goal i (plumb x t)
  have hot t (ht : t ∈ Icc 0 l) : 0.60 ≤ d.n.U.hot (plumb x t) :=
    le_trans (by norm_num) (R.plumb_hot hx hl t ht)
  have dom t (ht : t ∈ Icc 0 l) := R.dom (hot t ht)
  obtain ⟨cf, cg, cv⟩ := R.cont i hot
  refine ⟨cf.sub cv, ?_⟩
  have cf' : ContinuousOn (fun t => f t - g t) (Icc 0 l) := cf.sub cg
  have cg' : ContinuousOn (fun t => g t - v t) (Icc 0 l) := cg.sub cv
  have written : ‖∫ t in 0..l, (g t - v t)‖ ≤ d.p.D * l + d.p.V ^ (-1.27 : ℝ) :=
    (R.paint i).calibrate x l hl dom
  have flown : ‖∫ t in 0..l, (f t - g t)‖ ≤ d.p.D ^ (0.45 : ℝ) * l + d.p.E ^ 4 / d.Q := by
    conv_rhs => rw [← sub_zero l]
    apply concat (span_range R.ok).1 hl.1 cf' (fun _ => True) trivial
    intro a ha _ u hu h
    have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := u) (fun t => f t - g t) a
    rw [add_zero] at eq
    rw [← eq]
    simp only [f, g, plumb_add]
    have k := R.run_segment i (R.plumb_hot hx hl a
      ⟨ha, (le_add_of_nonneg_right hu.1).trans h⟩) hu
    refine ⟨k.trans (add_le_add (by payfund [hu.1]) le_rfl), fun full => ⟨trivial, k.trans ?_⟩⟩
    rw [full]
    payfund [R.ok.pitch, R.ok.q]
  have split t : R.loss i (plumb x t) = (f t - g t) + (g t - v t) :=
    (sub_add_sub_cancel ..).symm
  simp_rw [split]
  rw [intervalIntegral.integral_add (cf'.intervalIntegrable_of_Icc hl.1)
    (cg'.intervalIntegrable_of_Icc hl.1)]
  apply (norm_add_le ..).trans
  refine (add_le_add flown written).trans ?_
  rw [add_add_add_comm]
  apply add_le_add
  · payfund [hl.1]
  · payfund [R.ok.pitch, R.ok.q]

/-! ### Transfer -/

private lemma horizontal (i : Eye)
    (hxy : ∀ z ∈ segment ℝ x y, 0.60 ≤ d.n.U.hot z)
    (hz : y 2 = x 2) :
    ‖R.loss i y - R.loss i x‖ ≤ d.p.E ^ 5 * ‖y - x‖ := by
  have horiz s : vertScale s (y - x) = y - x := by apply coord_ext <;> simp [hz]
  simpa only [horiz] using stretch_mvt R.soft.1.ne'
    (fun z hs => (R.loss_jet i (hxy z hs)).order (by decide))

def flat (j : Part) (i : Eye) (x : R3) :=
  select (i.state d.p (j.plot R.f) R.u d.g x)

def lossT (i : Eye) (x : R3) :=
  R.flat .T i x - letter (profile R.Λ (R.target i)) x

lemma flat_eq (j : Part) (i : Eye) (hx : x ∈ j.lit d) :
    R.flat j i x = amp d • select (i.state d.p (j.swift R.f) R.u d.g x) := by
  rw [flat, change_frame R.ok R.early R.hit j hx, map_smul, select_turn, map_zero,
    zero_apply, sub_zero, smul_smul]
  have eq : gain d * aspect d = amp d := by
    unfold gain aspect
    payfund [R.ok.r_at_g, R.ok.pitch, R.ok.q]
  rw [eq]

lemma lossT_eq (i : Eye) (hx : x ∈ d.litT) :
    R.lossT i x = R.loss i (d.bind x) -
      amp d • N (tilt d.bind d.Q⁻¹ x) (source (R.G i d.g (d.bind x))) := by
  have bind : i.state d.p (Part.T.swift R.f) R.u d.g x =
      turn 1 (tilt d.bind d.Q⁻¹ x) (R.G i d.g (d.bind x)) :=
    fast_bind R.ok R.early R.end_mem R.hit hx i
  rw [lossT, flat_eq R .T i hx, bind, select_turn, one_smul, smul_sub,
    ← (R.paint i).agrees _ (Part.T.lit_chart R.ok hx), sub_right_comm]
  rfl

include R in
private lemma bind_hot (hx : x ∈ d.litT) : d.n.U.hot (d.bind x) = 1 :=
  R.ok.insertion.bind x (Part.T.lit_chart R.ok hx)

lemma lossT_cont (i : Eye) : ContinuousOn (R.lossT i) d.litT := by
  have m := R.ok.insertion.maps.smooth
  refine ContinuousOn.congr ?_ (fun _ hx => R.lossT_eq i hx)
  have hot x (hx : x ∈ d.litT) : 0.60 ≤ d.n.U.hot (d.bind x) := by
    rw [R.bind_hot hx]; norm_num
  have gc : ContinuousOn (fun x => R.G i d.g (d.bind x)) d.litT := fun x hx =>
    (((R.jet R.end_mem (hot x hx) i).smooth R.soft.1.ne').continuousAt.comp
      m.continuous.continuousAt).continuousWithinAt
  have tc : Continuous (tilt d.bind d.Q⁻¹) := by
    unfold tilt
    exact (continuous_const (y := d.Q⁻¹)).smul (hor.continuous.comp
      ((m.continuous_fderiv (by simp)).clm_apply continuous_const))
  refine ContinuousOn.sub (fun x hx => ?_) ((continuousOn_const (c := amp d)).smul
    (((N.continuous.comp tc).continuousOn).clm_apply (source.continuous.comp_continuousOn gc)))
  exact (((R.loss_jet i (hot x hx)).smooth R.soft.1.ne').continuousAt.comp
    m.continuous.continuousAt).continuousWithinAt

include R in
private lemma shifted (x : R3) {t : ℝ} (ht : t ∈ Icc 0 d.p.V⁻¹) :
    d.bind (plumb x t) 2 = plumb (d.bind x) t 2 ∧
    ‖d.bind (plumb x t) - plumb (d.bind x) t‖ ≤ d.p.V ^ (-0.9 : ℝ) := by
  have ez' : d.bind (plumb x t) 2 = plumb (d.bind x) t 2 := by
    simp [plumb, R.ok.insertion.maps.third]
  refine ⟨ez', ?_⟩
  rw [← put_hor (d.bind (plumb x t) - _), map_sub]
  simp only [PiLp.sub_apply, ez', sub_self, norm_put_zero,
    show hor (plumb (d.bind x) t) = hor (d.bind x) from by simp [plumb]]
  have j := R.ok.insertion.coarse 1
  have k := JetBoundOn.norm_sub_le (fun z _ => j z) (by payfund []) le_rfl convex_univ
    (mem_univ (plumb x t)) (mem_univ x)
  refine k.trans ?_
  rw [plumb, add_sub_cancel_left, norm_smul, norm_ez, Real.norm_of_nonneg ht.1]
  payfund [ht.1, ht.2]

private lemma transfer (i : Eye) (hx : x ∈ d.litT) {t : ℝ} (ht : t ∈ Icc 0 d.p.V⁻¹)
    (hy : plumb x t ∈ d.litT) :
    ‖R.lossT i (plumb x t) - R.loss i (plumb (d.bind x) t)‖ ≤ d.p.V ^ (-0.8 : ℝ) := by
  have h₁ : 0.601 ≤ d.n.U.hot (plumb (d.bind x) t) :=
    le_trans (by norm_num) (R.plumb_hot (by rw [R.bind_hot hx]; norm_num) ht t ⟨ht.1, le_rfl⟩)
  have h₂ : 0.60 ≤ d.n.U.hot (d.bind (plumb x t)) := by rw [R.bind_hot hy]; norm_num
  obtain ⟨hz, small⟩ := R.shifted x ht
  have box' : d.bind (plumb x t) ∈ box (plumb (d.bind x) t) d.p.V⁻¹ 8 := by
    rw [mem_box, vertScale_apply, PiLp.sub_apply, hz, sub_self, mul_zero, norm_put_zero]
    exact (norm_hor_le _).trans (small.trans (by payfund []))
  have seg := convex_box.segment_subset (center_mem_box.mpr (by norm_num)) box'
  have inc := R.horizontal i (fun z h => R.hot h₁ (seg h)) hz
  have tilt' := R.ok.tilt_bind d.Q⁻¹ (plumb x t)
  rw [abs_of_pos (show 0 < d.Q⁻¹ by payfund [R.ok.q, R.ok.pitch])] at tilt'
  rw [R.lossT_eq i hy, sub_right_comm]
  apply (norm_sub_le ..).trans
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ amp d by payfund [R.ok.q])]
  payfund [inc, small, tilt', R.ok.pitch, R.ok.q, R.costs.coupling, R.costs.input,
    (R.jet R.end_mem h₂ i).norm_le]

lemma reportU (i : Eye) :
    Reported d.p (R.flat .U i) (R.goal i) {x | 0.61 ≤ d.n.U.hot x} := by
  intro x hx l hl
  have eq : ∫ t in 0..l, (R.flat .U i (x + t • ez) - R.goal i (x + t • ez)) =
      ∫ t in 0..l, R.loss i (plumb x t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl.1]
    intro t ht
    have lit : x + t • ez ∈ d.litU :=
      le_trans (by norm_num) (R.plumb_hot hx hl t ht)
    dsimp only
    rw [R.flat_eq .U i lit]
    rfl
  rw [eq]
  exact (R.test_U i hx hl).2.trans (add_le_add (by payfund [hl.1]) (by payfund []))

lemma reportT (i : Eye) :
    Reported d.p (R.flat .T i) (letter (profile R.Λ (R.target i)))
      {x | 0.61 ≤ d.n.T.hot x} := by
  intro x hx l hl
  change ‖∫ t in 0..l, R.lossT i (plumb x t)‖ ≤ _
  change 0.61 ≤ d.n.T.hot x at hx
  have lit : x ∈ d.litT := le_trans (by norm_num) hx
  have lit' t (ht : t ∈ Icc 0 l) : plumb x t ∈ d.litT :=
    R.warm .T hx (plumb_box (by payfund []) (Icc_subset_Icc le_rfl hl.2 ht)) (by norm_num)
  obtain ⟨cu, hu⟩ := R.test_U i (x := d.bind x)
    (by rw [R.bind_hot lit]; norm_num) hl
  have ct : ContinuousOn (fun t => R.lossT i (plumb x t)) (Icc 0 l) :=
    (R.lossT_cont i).comp (fun _ _ => (d_plumb _ _).continuousAt.continuousWithinAt) lit'
  apply (compare hl.1 ct cu (fun t ht =>
    R.transfer i lit (Icc_subset_Icc le_rfl hl.2 ht) (lit' t ht))).trans
  apply (add_le_add le_rfl hu).trans
  rw [← add_assoc]
  exact add_le_add (by payfund [hl.1]) (by payfund [])

end Run

end Trace

end VorticityPreparation.LayerGeneration.Area.Dyn

namespace VorticityPreparation.LayerGeneration.Area

open Set VortexLayer Phys

/-- Signed area trace from static calibration. -/
theorem imprint (k : ℕ) :
    ∀ᶠ p in funded, ∀ {d : Rigging} {Λ : Carriers} {r : Ripple}
      {g : Scheme} {K : Set R3} {s : Scan} {D : Design} {u : ℝ} {f : Tape},
    d.p = p → d.OK → Palette d.p Λ → r.OK d →
    g.Good d k Λ r K → s.OK d.p d.plan Λ k D → f.Early d s k (r.u d) →
    |u| ≤ 0.80 → Span d u f →
    Purify.Verdict d.p d.port Λ.base (g.req s.base.f) (g.req s.tan.f) (f.dock d) →
    Trace d Λ g s u f := by
  filter_upwards [spell k, Dyn.costs] with p sp cs
  rintro d Λ r g K s des u f rfl ok palette ripple scheme scan early inside jets verdict
  let R : Dyn.Run d r :=
    { k, Λ, g, K, s, des, u, f, ok, palette, ripple, scheme, scan, early, inside, jets, verdict
      costs := cs, spell := sp }
  exact ⟨R.reportU, R.reportT⟩

end VorticityPreparation.LayerGeneration.Area

end

end OAI.MathematicalPhysics.NavierStokes
