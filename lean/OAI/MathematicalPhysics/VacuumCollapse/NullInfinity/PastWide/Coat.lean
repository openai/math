module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Exterior
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Exterior

/-!
# II.B past stability: perturb on the wedge

Obtain a DN chart on the perturbed wedge
to any fixed gate, with full-order estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology SmoothBranching.Middle SmoothBranching.Past SmoothBranching.Past.Exterior
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-!
## Physical: Perturb on a fixed physical wedge in the past exterior

Solve the vacuum equations for the perturbed data on the tail, up to a given
finite gate (`p 0 = b < 1`). Use `Middle.pass_tail`, the underlying solver
for the Middle region, with an amplified weight and without a core.

Uses annular convergence throughout: on annuli `|sp p| ~ R`, zoom to fixed
coordinates, then let `R` and the sequence index tend to infinity independently.
Get the weighted `Middle.Pair` estimates relative to the stationary exterior.

Next: reimpose DN gauge on this wedge starting at the bottom.
-/

section

@[expose] public section

/-- We stay uniformly away from scri in the physical solve. -/
structure Box (b ε : ℝ) : Prop where
  span : 0 ≤ b
  pos : 0 < ε
  small : ε < 1 / 20
  top : b + ε < 1

/-- A wedge with a speed buffer `δ` as in `Middle` for the flat metric.
Compact patch solvers then work on annuli. -/
structure Band (b ε δ : ℝ) : Prop extends Box b ε where
  buffer : 0 < δ
  slow {p} : p ∈ coneSlab b ε → Slow δ L (gm 0 p) p

/-- Wedge region for a mass-`m` reference. -/
structure Zone (m : ℝ) (p : V 4) : Prop where
  wedge : Wedge.Zone m (turn p)
  pos : 0 < turn p 0

/-- Amplified weight to get uniform convergence on a fixed exterior. -/
def amp (i : ℕ × ℝ) : ℝ := i.1 * √i.2

/-- Just the data assumptions used here and in past interior. -/
structure Close (m : ℝ) (d : Data) (e : ℕ → Data) : Prop where
  mass : 0 ≤ m
  farEnd : ∃ R, d.StaticEnd m R
  smooth (n : ℕ) : (e n).SmoothVac
  tends (x : V 3) : TendsCAt 100 atTop e d x
  tail (x : V 3) : x ≠ 0 → TendsCAt 420 both
    (fun i => amp i • (e i.1 - d).zoom i.2) 0 x

def sideFree : Base := ⟨fun _ => 0, 0, 1, 2, 0, id, 0, 0⟩

def refScaled (m : ℝ) (i : ℕ × ℝ) := gm (m / i.2)

structure Physical (b ε δ m : ℝ) (e : ℕ → Data) (g : ℕ → Met) : Prop where
  band : Band b ε δ
  mass : 0 ≤ m
  pair {p} : p ∈ coneSlab b ε →
    Pair 400 both amp (refScaled m) (distant g) (gm 0) p
  ev {p} : p ∈ coneSlab b ε → ∀ᶠ j in both ×ˢ 𝓝 p,
    Hit sideFree b δ 400 (marked m (e j.1.1)) (g j.1.1) (Static.dil j.1.2 j.2)

end

variable {b ε δ η m : ℝ} {p : V 4} {x : V 3} {d : Data} {e : ℕ → Data}

lemma amp_ok : Weight both amp := by
  have ht : Tendsto amp both atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp tendsto_snd)
  exact ⟨(ht.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne', 0,
    tendsto_inv_atTop_zero.comp ht⟩

lemma no_side (x : V 3) : ¬sideFree.last ≤ sideFree.A x :=
  one_pos.not_ge

lemma Band.half (h : Band b ε δ) : Band b (ε / 2) δ :=
  have he := half_lt_self h.pos
  ⟨⟨h.span, half_pos h.pos, he.trans h.small,
      lt_trans (by gcongr) h.top⟩,
    h.buffer, fun hp => h.slow (coneSlab_mono he.le hp)⟩

/-! ### Reference and flat limit -/

public lemma cd_turn {r : ℕ∞ω} : ContDiff ℝ r turn := turn_cd

lemma sign_turn (p : V 4) : jacmat turn p 0 0 = -1 := turn_sign p

public lemma det_turn (p : V 4) : (jacmat turn p).det ≠ 0 := turn_det p

@[scoped simp] public lemma sp_turn (p : V 4) : sp (turn p) = sp p := sp_tx ..

@[scoped simp] public lemma turn_zero (p : V 4) : turn p 0 = 1 - p 0 := rfl

@[scoped simp] public lemma turn_turn (p : V 4) : turn (turn p) = p := by simp [turn]

public lemma Zone.ev (h : Zone m p) : ∀ᶠ q in 𝓝 p, Zone m q := by
  have ht := cd_turn (r := ∞) |>.continuous.continuousAt (x := p)
  filter_upwards [ht.eventually h.wedge.eventually,
    ((continuous_apply 0).continuousAt.comp ht).eventually (lt_mem_nhds h.pos)] with _ hw hp
  exact ⟨hw, hp⟩

lemma Box.zone (h : Box b ε) (ht : p 0 ∈ Icc (-ε) (b + ε)) (hx : Wedge.End m (sp p)) :
    Zone m p := by
  have h1 : 0 < turn p 0 := sub_pos.mpr (lt_of_le_of_lt ht.2 h.top)
  exact ⟨⟨by rwa [sp_turn], lt_trans (by norm_num) h1,
      by rw [turn_zero]; linarith only [ht.1, h.small]⟩, h1⟩

public lemma Box.flat (h : Box b ε) (hp : p ∈ coneSlab b ε) : Zone 0 p :=
  h.zone (Ioo_subset_Icc_self hp.1) (flat_end hp.2)

public lemma Box.ev (h : Box b ε) (hm : 0 ≤ m) (hp : p ∈ coneSlab b ε) :
    ∀ᶠ j in both ×ˢ 𝓝 p, Zone (m / j.1.2) j.2 := by
  filter_upwards [tendsto_snd.eventually ((coneSlab_open ..).mem_nhds hp),
    scaled_end hm (tendsto_snd.comp tendsto_fst)
      (continuous_sp.continuousAt.tendsto.comp tendsto_snd) hp.2]
    with _ hq hz using h.zone (Ioo_subset_Icc_self hq.1) hz

variable [Wedge.Chart]

lemma scale_eq {c : ℝ} (hc : 0 < c) (hp : Zone (m / c) p) :
    scale c (gm m) p = gm (m / c) p :=
  (dil_gm hc hp.wedge).symm

variable [CurvatureAPI]

-- As Exterior.vac, but on the larger region

lemma Zone.vac (hp : Zone m p) (k : ℕ := 3) : VacAt k (gm m) p := by
  have hf := hp.wedge.metricFacts
  obtain ⟨hg, hs⟩ := physical hf.smooth.cd
    (hp.wedge.eventually.mono fun _ h => h.metricFacts.dn) hp.pos
  have he := hg.pullback turn_cd.contDiffAt (turn_det p)
  refine ⟨he.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    (turn_slice p).sliced hs (turn_det p), ?_⟩
  rw [gm, (hg.of_le (by decide)).ricci_pullback turn_cd.contDiffAt (turn_det p),
    Coord.pullback, hf.ricci hp.pos, zero_pull]

lemma band (hb : b ∈ Ico 0 1) : ∃ ε δ, Band b ε δ := by
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 20 by norm_num)
    (sub_pos.mpr hb.2))
  obtain ⟨h1, h2⟩ := lt_min_iff.mp he'
  have h : Box b ε := ⟨hb.1, he, h1, by linarith only [h2]⟩
  -- Find a speed buffer on the unit cylinder.
  let K := {p : V 4 | p 0 ∈ Icc (-ε) (b + ε) ∧ sp p ∈ Metric.sphere 0 1}
  have hk : IsCompact K := compact_tx isCompact_Icc (isCompact_sphere ..)
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ K, Slow δ L (gm 0 p) p := by
    refine hk.eventually_all fun p hp => ?_
    have hx : sp p ≠ 0 := by
      intro hz
      simpa [hz] using hp.2
    have hz := h.zone hp.1 (flat_end hx)
    have hv := hz.vac 3
    have hc := hv.cd.continuousAt.tendsto.cone_ofSlice hv.sliced
      (hz.ev.mono fun _ hz => (hz.vac 3).sliced.isSymm)
    exact (slow_zero hv.sliced).ev (L_cd hx) (hc.comp tendsto_snd) tendsto_snd
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
  obtain ⟨δ, hd, hd'⟩ := (ev.and self_mem_nhdsWithin).exists
  -- Dilate.
  refine ⟨ε, δ, h, hd', fun {p} hp => ?_⟩
  have hr : 0 < ‖sp p‖ := norm_pos_iff.mpr hp.2
  have hc := inv_pos.mpr hr
  have e : scale ‖sp p‖⁻¹ (gm 0) p = gm 0 p := by
    rw [scale_eq hc, zero_div]
    rw [zero_div]; exact h.flat hp
  rw [← e, slow_scale hc hp.2]
  apply hd
  exact ⟨Ioo_subset_Icc_self hp.1, by
    rw [Static.sp_dil, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, inv_mul_cancel₀ hr.ne']⟩

lemma Box.background (h : Box b ε) (hm : 0 ≤ m) (hp : p ∈ coneSlab b ε) :
    Background ∞ both (distant (fun _ => gm m)) (gm 0) p := by
  have z := h.flat hp
  have ht : TendsCAt ∞ both (refScaled m) (gm 0) p :=
    (gm_limit z.wedge z.pos).reindex (tendsto_const_nhds.div_atTop tendsto_snd)
  have e := (h.ev hm hp).and (tendsto_fst.eventually both_pos)
  refine ⟨ht.congr (e.mono fun _ ⟨hz, hc⟩ => (scale_eq hc hz).symm) .rfl,
    (z.vac 3).sliced, ?_⟩
  filter_upwards [e] with j hj
  exact vac_reg (k := 3) le_rfl (hj.1.ev.mono fun _ hz =>
    (hz.vac 3).congr (hz.ev.mono fun _ => scale_eq hj.2))

/-! ### Relabeled data

As in `Exterior.Early.tails`, with amplification.
-/

omit [Wedge.Chart] [CurvatureAPI] in
lemma marked_amp (d : Data) {i : ℕ × ℝ} (hi : 0 < i.2) :
    marked (m / i.2) (amp i • d.zoom i.2) = amp i • (marked m d).zoom i.2 := by
  have smul (a : ℝ) (v : Data) : marked (m / i.2) (a • v) = a • marked (m / i.2) v := by
    funext x
    apply Prod.ext <;> simp [marked, Data.pullback, Data.flipK, Data.h, Data.k,
      Coord.pullback, smul_pull, neg_pull]
  rw [amp, mul_smul, smul, marked_zoom hi, mul_smul]

variable [Static.API] [SecondAPI]

omit [CurvatureAPI] in
lemma Close.mark (h : Close m d e) (hx : x ≠ 0) :
    TendsCAt 420 both
      (fun i => amp i • (marked m (e i.1) - Coord.sliceData (gm m) 0).zoom i.2) 0 x := by
  obtain ⟨R, hs⟩ := h.farEnd
  obtain ⟨ℓ, hl⟩ := (early (R := R) h.mass).exists
  have hf := (flat_end hx).markFacts
  have ht : TendsCAt 420 both
      (fun i => marked (m / i.2) (amp i • (e i.1 - d).zoom i.2)) (marked 0 0) x :=
    (h.tail _ hf.outer.ne_zero).data_flipK.data_pullback
      ((hf.smooth.tends.reindex (tendsto_const_nhds.div_atTop tendsto_snd)).of_le (by decide))
  rw [zero_marked] at ht
  refine ht.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually both_pos, outside_scale (ℓ + 3)
    (tendsto_snd.comp tendsto_fst) tendsto_snd hx] with j hj hz
  rw [marked_amp _ hj, sub_marked]
  have hz' : marked m d (j.1.2 • j.2) = _ := hl.bottom hs hz
  simp [Data.zoom, Data.h, Data.k, hz']

omit [Static.API] [SecondAPI] in
lemma Close.vac (h : Close m d e) (hx : x ≠ 0) :
    ∀ᶠ j in both ×ˢ 𝓝 x, ∀ᶠ z in 𝓝 (j.1.2 • j.2), (marked m (e j.1.1)).VacAt z := by
  filter_upwards [tendsto_fst.eventually both_pos,
    scaled_end h.mass (tendsto_snd.comp tendsto_fst) tendsto_snd hx] with j hj hz
  have hu := (Wedge.end_smul hj).mpr hz
  rw [Function.comp_apply, mul_div_cancel₀ _ hj.ne'] at hu
  filter_upwards [hu.eventually] with z hz
  exact vacuum_data (h.smooth _) (hz.markFacts.smooth.cd.of_le (by decide)) hz.markFacts.det

/-! ### Apply the middle solver

See also `Middle.tail_input`, `Middle.tail_ready`.
-/

lemma Band.ready (a : Band b ε δ) (h : Close m d e) (hp : p ∈ coneSlab b ε) :
    Middle.Ready sideFree b δ 400 both Prod.snd amp (fun _ => gm m)
      (fun i => marked m (e i.1)) (gm 0) p := by
  have bg := a.background h.mass hp
  refine ⟨⟨(bg.of_le (by decide)).approx, fun ht => ⟨?_, ?_⟩⟩, ?_, fun u hc => ?_⟩
  · refine ((h.mark hp.2).congr ?_ .rfl).of_le (by decide)
    have tx' : Tendsto (tx 0) (𝓝 (sp p)) (𝓝 p) := by
      conv_rhs => rw [← tx_sp p, ht]
      exact (continuousAt_const.tx continuousAt_id).tendsto
    filter_upwards [(tendsto_fst.prodMk (tx'.comp tendsto_snd)).eventually bg.ev,
      tendsto_fst.eventually both_pos] with j hj hr
    rw [zoom_sub, rescale, scale_data' hr hj.1]
    rfl
  · exact (h.vac hp.2).mono fun _ hj => hj.self_of_nhds.toValidAt.zoom
  · simp only [Static.sp_dil]
    exact (tendsto_fst.prodMk (continuous_sp.continuousAt.tendsto.comp
      tendsto_snd)).eventually (h.vac hp.2)
  · have s := (a.slow hp).ev (L_cd hp.2) hc tendsto_snd tendsto_const_nhds
    filter_upwards [s, tendsto_fst.eventually both_pos,
      tendsto_snd.eventually ((coneSlab_open ..).mem_nhds hp)] with i hs hr hz
    refine ⟨(slow_scale hr hz.2).mp ?_, fun ha => (no_side _ ha).elim,
      fun _ ha => (no_side _ ha).elim⟩
    rwa [scale_inv hr]

open SmoothBranching.PDE.Ein in
public theorem Close.physical [PDE.Ein.Evolution] [CauchyAPI] [Reduction]
    (h : Close m d e) (hb : b ∈ Ico 0 1) :
    ∃ ε δ g, Physical b ε δ m e g := by
  obtain ⟨ε, δ, a⟩ := band hb
  have pass {p} (hp : p ∈ coneSlab b (ε / 2)) :=
    pass_tail hb.1 a.buffer (by decide) amp_ok both_pos a.pos (fun _ => a.ready h) hp
  refine ⟨ε / 2, δ, fun n => canonical sideFree b δ (gm m) (marked m (e n)), a.half,
    h.mass, fun {p} hp => ?_, fun hp => (pass hp).ev⟩
  have eq : ∀ᶠ j in both ×ˢ 𝓝 p, scale j.1.2 (gm m) j.2 = refScaled m j.1 j.2 := by
    filter_upwards [tendsto_fst.eventually both_pos, a.half.ev h.mass hp]
      with _ hc hz using scale_eq hc hz
  have pair := (pass hp).pair
  exact ⟨pair.left.congr eq .rfl, pair.right,
    pair.track.congr eq (.of_forall fun _ => rfl)⟩

end

/-!
## Lens: Patching double-null charts

Use the same lens geometry and uniqueness-on-intersections idea
as for solving on the wedge (`Middle.Step`).

For optical functions, the difference satisfies a transport equation
in a causal direction (the sum, up to sign, of the gradients).
Uniqueness for transport from the slice is a simple pointwise maximum
argument. Also gives uniqueness of transported coordinates. Thus we get
a single chart, picking at each point a patch on which the solution exists.
Also verify naturality for coordinate dilations. This way we can assemble
annular solutions and get estimates on all scales for the same chart.
-/

section

open SmoothBranching.Middle.Gate
variable {b δ : ℝ} {K : Set (V 4)} {p v : V 4} {g : Met} {F : V 4 → V 4}

/-! ### Scalar transport -/

variable {u w : V 4 → ℝ}

lemma max_ray (step : Step sideFree b δ K) (hp : p ∈ K)
    (h : IsMaxOn u K p) (hv : Move sideFree b δ p v) {c : ℝ}
    (hd : HasDerivAt (u ∘ ray p v) c 0) : c ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [step p hp v hv, self_mem_nhdsWithin] with s hs hs'
  rw [zero_add, Function.comp_apply, Function.comp_apply, ray_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hs').le (sub_nonpos.mpr (h hs))

/-- If nonzero somewhere, weight the square by exp(-time²); at the maximum its
derivative should be positive in some allowed (sliceward) direction, impossible. -/
lemma transport_zero (step : Step sideFree b δ K) (hK : IsCompact K)
    (hu : ∀ x ∈ K, DifferentiableAt ℝ u x)
    (tr : ∀ x ∈ K, x 0 = 0 → u x = 0)
    (eqn : ∀ x ∈ K, x 0 ≠ 0 →
      ∃ v, Move sideFree b δ x v ∧ fderiv ℝ u x v = 0)
    (hp : p ∈ K) : u p = 0 := by
  by_contra hn
  let f := fun x => (u x) ^ 2 * Real.exp (-(x 0) ^ 2)
  have hc : ContinuousOn f K := fun x hx =>
    (((hu x hx).continuousAt.pow 2).mul
      (Real.continuous_exp.continuousAt.comp
        ((continuous_apply _).continuousAt.pow 2).neg)).continuousWithinAt
  obtain ⟨q, hq, hm⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hc
  have hp' : 0 < f p := mul_pos (sq_pos_of_ne_zero hn) (Real.exp_pos _)
  have hq' : 0 < (u q) ^ 2 :=
    pos_of_mul_pos_left (hp'.trans_le (hm hp)) (Real.exp_pos _).le
  have ht : q 0 ≠ 0 := by intro ht; simp [tr q hq ht] at hq'
  obtain ⟨v, mv, hv⟩ := eqn q hq ht
  have du : HasDerivAt (u ∘ ray q v) 0 0 := by
    have h0 : fderiv ℝ u q (towards q v) = 0 := by
      unfold towards; split <;> simp [hv]
    simpa only [h0] using (hu q hq).hasFDerivAt.comp_hasDerivAt_of_eq _
      (ray_deriv q v) (ray_zero ..).symm
  have dt : HasDerivAt (fun s => ray q v s 0) (towards q v 0) 0 :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ (ray_deriv q v)
  have h := max_ray step hq hm mv ((du.pow 2).mul (dt.pow 2).neg.exp)
  simp only [Pi.pow_apply, Function.comp_apply, ray_zero, mul_zero, zero_mul,
    zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  have vpos := (abs_nonneg _).trans_lt mv.speed
  apply h.not_gt
  refine mul_pos hq' (mul_pos (Real.exp_pos _) (neg_pos.mpr ?_))
  rcases ht.lt_or_gt with ht | ht
  · rw [towards, ite_eq_right ht.not_gt]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ht) vpos
  · rw [towards, ite_eq_left ht, Pi.neg_apply]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) ht) (neg_neg_of_pos vpos)

lemma transport_eq (step : Step sideFree b δ K) (hK : IsCompact K)
    (hu : ∀ x ∈ K, DifferentiableAt ℝ u x) (hw : ∀ x ∈ K, DifferentiableAt ℝ w x)
    (tr : ∀ x ∈ K, x 0 = 0 → u x = w x)
    (eqn : ∀ x ∈ K, x 0 ≠ 0 →
      ∃ v, Move sideFree b δ x v ∧ fderiv ℝ u x v = fderiv ℝ w x v) :
    EqOn u w K := by
  intro p hp
  refine sub_eq_zero.mp (transport_zero step hK (fun x hx => (hu x hx).sub (hw x hx))
    (fun x hx ht => sub_eq_zero.mpr (tr x hx ht)) ?_ hp)
  intro x hx ht
  obtain ⟨v, mv, hv⟩ := eqn x hx ht
  exact ⟨v, mv, by rw [fderiv_sub (hu x hx) (hw x hx)]; exact sub_eq_zero.mpr hv⟩

lemma move (ht : p 0 ≠ 0) (speed : |δ * fderiv ℝ L (sp p) (sp v)| < v 0) :
    Move sideFree b δ p v :=
  ⟨ht, speed, fun h => (no_side _ h).elim, fun _ h => (no_side _ h).elim⟩

lemma grad_eq (step : Step sideFree b δ K) (he : EqOn u w K)
    (hp : p ∈ K) (ht : p 0 ≠ 0)
    (hu : DifferentiableAt ℝ u p) (hw : DifferentiableAt ℝ w p) :
    grad u p = grad w p := by
  have core (v : V 4) (mv : Move sideFree b δ p v) :
      fderiv ℝ u p v = fderiv ℝ w p v := by
    have eu := hu.hasFDerivAt.comp_hasDerivAt_of_eq _ (ray_deriv p v) (ray_zero ..).symm
    have ew := hw.hasFDerivAt.comp_hasDerivAt_of_eq _ (ray_deriv p v) (ray_zero ..).symm
    have h := tendsto_nhds_unique_of_eventuallyEq eu.tendsto_slope_zero_right
      ew.tendsto_slope_zero_right (by
        filter_upwards [step p hp v mv] with t ht
        simp only [Function.comp_apply, zero_add, ray_zero, he ht, he hp])
    unfold towards at h
    split at h <;> simpa using h
  apply cov_ext
  intro v
  rw [grad_pair, grad_pair]
  obtain ⟨T, hT⟩ := exists_gt (max 0 (|δ * fderiv ℝ L (sp p) (sp v)| - v 0))
  obtain ⟨hp', hT⟩ := max_lt_iff.mp hT
  have h := core (v + tx T 0) (move ht (by
    rw [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]; linarith only [hT]))
  rw [map_add, map_add, core (tx T 0) (move ht (by simpa using hp'))] at h
  exact add_right_cancel h

/-! ### Optical functions -/

open SmoothBranching.Bichar (Optical)

def future (g : Met) (u : V 4 → ℝ) (p : V 4) :=
  -((g p)⁻¹ *ᵥ grad u p)

lemma causal_optical (hs : Sliced (g p)) (h : Optical g u p) :
    (Cone.ofSlice (g p)).causal (future g u p) := by
  refine hs.causal_iff.mpr ⟨?_, (neg_pos.mpr h.2).le⟩
  rw [future, bil_neg_neg, hs.toLorentz.bil_raise, h.1]

lemma move_optical (hs : Sliced (g p)) (slow : Slow δ L (g p) p) (ht : p 0 ≠ 0)
    (h : Optical g u p) : Move sideFree b δ p (future g u p) := by
  have hp : 0 < future g u p 0 := neg_pos.mpr h.2
  have hn : future g u p ≠ 0 := by intro hz; rw [hz] at hp; exact lt_irrefl _ hp
  exact move ht (slow _ (causal_optical hs h) hn)

lemma move_add {v' : V 4} (h : Move sideFree b δ p v) (h' : Move sideFree b δ p v') :
    Move sideFree b δ p (v + v') := by
  apply move h.off
  rw [sp_add, map_add, mul_add]
  exact lt_of_le_of_lt (abs_add_le ..) (add_lt_add h.speed h'.speed)

lemma df_future (g : Met) (u w : V 4 → ℝ) (p : V 4) :
    fderiv ℝ u p (future g w p) = -bil (g p)⁻¹ (grad u p) (grad w p) := by
  rw [future, map_neg, ← grad_pair]
  rfl

lemma optical_eq (step : Step sideFree b δ K) (hK : IsCompact K)
    (hg : ∀ x ∈ K, Sliced (g x) ∧ Slow δ L (g x) x)
    (hu : ∀ x ∈ K, DifferentiableAt ℝ u x ∧ Optical g u x)
    (hw : ∀ x ∈ K, DifferentiableAt ℝ w x ∧ Optical g w x)
    (tr : ∀ x ∈ K, x 0 = 0 → u x = w x) :
    EqOn u w K := by
  refine transport_eq step hK (fun x hx => (hu x hx).1) (fun x hx => (hw x hx).1) tr ?_
  intro x hx ht
  have uo := (hu x hx).2
  have wo := (hw x hx).2
  obtain ⟨hs, hl⟩ := hg x hx
  refine ⟨_, move_add (move_optical hs hl ht uo) (move_optical hs hl ht wo), ?_⟩
  simp only [map_add, df_future, uo.1, wo.1, neg_zero, zero_add, add_zero]
  rw [hs.toLorentz.inv.bil_comm]

/-! ### DN charts -/

public structure Sol (g : Met) (F : V 4 → V 4) (p : V 4) : Prop where
  chart : Gate.Chart 2 F p
  null : Null g F p
  sign : Increasing g F p
  tr : p 0 = 0 → F p = turn p

def Covered (b δ : ℝ) (g : Met) (p q : V 4) : Prop :=
  ∃ F K, p ∈ K ∧ Step sideFree b δ K ∧ IsCompact K ∧
    (∀ x ∈ K, Sliced (g x) ∧ Slow δ L (g x) x) ∧
    (∀ x ∈ K, Sol g F x) ∧ q = F p

/-- Deterministic glued chart. -/
def stitched (b δ : ℝ) (g : Met) (p : V 4) :=
  Classical.epsilon (Covered b δ g p)

lemma Sol.t (h : Sol g F p) : DifferentiableAt ℝ (τ F) p ∧ Optical g (τ F) p :=
  ⟨h.chart.tcd.differentiableAt (by decide), h.null.t, h.sign.1⟩

lemma Sol.y (h : Sol g F p) : DifferentiableAt ℝ (σ F) p ∧ Optical g (σ F) p :=
  ⟨h.chart.ycd.differentiableAt (by decide), h.null.y, h.sign.2⟩

lemma Sol.space (h : Sol g F p) (i : Fin 3) :
    DifferentiableAt ℝ (fun x => W F x i) p ∧
    fderiv ℝ (fun x => W F x i) p (future g (τ F) p) = 0 := by
  have hd := h.chart.wcd.differentiableAt (by decide)
  refine ⟨(differentiableAt_pi.mp hd) i, ?_⟩
  rw [fderiv_apply hd, ContinuousLinearMap.comp_apply, future, map_neg, h.null.transport,
    neg_zero, map_zero]

variable {F' : V 4 → V 4}

lemma sol_eq (step : Step sideFree b δ K) (hK : IsCompact K)
    (hg : ∀ x ∈ K, Sliced (g x) ∧ Slow δ L (g x) x)
    (h : ∀ x ∈ K, Sol g F x) (h' : ∀ x ∈ K, Sol g F' x) :
    EqOn F F' K := by
  have tr x (hx : x ∈ K) (ht : x 0 = 0) := ((h x hx).tr ht).trans ((h' x hx).tr ht).symm
  have et := optical_eq step hK hg (fun x hx => (h x hx).t) (fun x hx => (h' x hx).t)
    (fun _ hx ht => congrArg Far.t (tr _ hx ht))
  have ey := optical_eq step hK hg (fun x hx => (h x hx).y) (fun x hx => (h' x hx).y)
    (fun _ hx ht => congrArg (-Far.y) (tr _ hx ht))
  intro p hp
  have ew : W F p = W F' p := by
    ext i
    refine transport_eq step hK (fun x hx => ((h x hx).space i).1)
      (fun x hx => ((h' x hx).space i).1)
      (fun _ hx ht => congrArg (fun y => sp y i) (tr _ hx ht)) ?_ hp
    intro x hx ht
    have eg : future g (τ F) x = future g (τ F') x := by
      unfold future
      rw [grad_eq step et hx ht (h x hx).t.1 (h' x hx).t.1]
    refine ⟨_, move_optical (hg x hx).1 (hg x hx).2 ht (h x hx).t.2, ?_⟩
    rw [((h x hx).space i).2, eg, ((h' x hx).space i).2]
  rw [decode F p, decode F' p, et hp, ey hp, ew]

lemma stitched_eq (step : Step sideFree b δ K) (hK : IsCompact K)
    (hg : ∀ x ∈ K, Sliced (g x) ∧ Slow δ L (g x) x)
    (h : ∀ x ∈ K, Sol g F x) :
    EqOn (stitched b δ g) F K := by
  intro p hp
  have he : Covered b δ g p (stitched b δ g p) :=
    Classical.epsilon_spec (p := Covered b δ g p) ⟨_, F, K, hp, step, hK, hg, h, rfl⟩
  obtain ⟨F', K', hp', step', hK', -, h', e⟩ := he
  exact e.trans (sol_eq (step.inter step') (hK.inter hK') (fun x hx => hg x hx.1)
    (fun x hx => h' x hx.2) (fun x hx => h x hx.1) ⟨hp, hp'⟩)

lemma Sol.congr (h : Sol g F p) (e : F' =ᶠ[𝓝 p] F) : Sol g F' p := by
  have ew : W F' =ᶠ[𝓝 p] W F := e.fun_comp sp
  have et : grad (τ F') p = grad (τ F) p := grad_congr (e.fun_comp Far.t)
  have ey : grad (σ F') p = grad (σ F) p := grad_congr (e.fun_comp (-Far.y))
  refine ⟨⟨h.chart.cd.congr_of_eventuallyEq e, by rw [e.self_of_nhds]; exact h.chart.pos,
    by rw [ew.self_of_nhds]; exact h.chart.ne⟩, ?_, ?_, fun ht => e.self_of_nhds.trans (h.tr ht)⟩
  · rw [null_fields, et, ey, ew.fderiv_eq, ← null_fields]; exact h.null
  · rw [Increasing, et, ey]; exact h.sign

/-- The DN cross term is positive in a genuine chart: nonnegative by causality;
if zero, the first optical generator is annihilated by all chart components. -/
public lemma Sol.cross_pos (h : Sol g F p) (hs : Sliced (g p))
    (hj : (jacmat F p).det ≠ 0) : 0 < cross g F p := by
  have hc := hs.good.bil_causal (causal_optical hs h.t.2) (causal_optical hs h.y.2)
  rw [Cone.ofSlice_g, future, future, bil_neg_neg, hs.toLorentz.bil_raise] at hc
  refine neg_pos.mpr (lt_of_le_of_ne hc ?_)
  intro he
  let v := (g p)⁻¹ *ᵥ grad (τ F) p
  have hx : sp (jacmat F p *ᵥ v) = 0 := (h.chart.dw v).symm.trans h.null.transport
  have ht : Far.dt (F p) ⬝ᵥ (jacmat F p *ᵥ v) = 0 := by
    rw [← transpose_mulVec_dot, ← h.chart.dt]
    exact h.null.t
  rw [hs.toLorentz.inv.bil_comm] at he
  change grad (σ F) p ⬝ᵥ v = 0 at he
  rw [h.chart.dy, transpose_mulVec_dot, neg_dotProduct, Far.dy_dot h.chart.ne,
    ht, mul_zero, add_zero, neg_eq_zero,
    mul_eq_zero_iff_left (Real.exp_ne_zero _)] at he
  have hz : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hj (by
    rw [← tx_sp (jacmat F p *ᵥ v), hx, he]; exact tx_sp (0 : V 4))
  have hv : v 0 < 0 := h.sign.1
  rw [hz] at hv
  exact lt_irrefl _ hv

/-! ### Scaling -/

variable {R : ℝ}

lemma raise_scale (hR : 0 < R) (g : Met) (p a : V 4) :
    D R *ᵥ (scale R g p)⁻¹ *ᵥ (D R)ᵀ *ᵥ a =
      R ^ 2 • ((g (Static.dil R p))⁻¹ *ᵥ a) := by
  rw [scale_apply, Coord.inv_smul, inv_inv, Matrix.smul_mulVec, Matrix.mulVec_smul,
    raise_pull _ (D_det hR)]

lemma optical_scale (hR : 0 < R) {c : ℝ} (hc : 0 < c)
    (h : Optical g u (Static.dil R p))
    (e : grad w p = c • ((D R)ᵀ *ᵥ grad u (Static.dil R p))) :
    Optical (scale R g) w p := by
  constructor
  · rw [e, bil_smul_left, bil_smul_right, bil, transpose_mulVec_dot, raise_scale hR,
      dotProduct_smul, ← bil, h.1, smul_zero, mul_zero, mul_zero]
  · rw [e, Matrix.mulVec_smul, Pi.smul_apply, ← Static.dil_zero R ((scale R g p)⁻¹ *ᵥ _),
      ← D_mul, raise_scale hR, Pi.smul_apply]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg (pow_pos hR _) h.2)

lemma Sol.scaleChart (hR : 0 < R) (h : Sol g F (Static.dil R p)) :
    Gate.Chart 2 (adapt R F) p := by
  refine ⟨(dil_cd _).contDiffAt.comp _ (h.chart.cd.comp _ (dil_cd _).contDiffAt),
    h.chart.pos, ?_⟩
  simp only [W, adapt, Function.comp_apply, Static.sp_dil]
  exact smul_ne_zero (inv_pos.mpr hR).ne' h.chart.ne

lemma Sol.scale_sol (hR : 0 < R) (h : Sol g F (Static.dil R p)) :
    Sol (scale R g) (adapt R F) p := by
  have c := h.scaleChart hR
  have hj := adapt_jac hR h.chart.diff
  have et : grad (τ (adapt R F)) p = (D R)ᵀ *ᵥ grad (τ F) (Static.dil R p) := by
    rw [c.dt, h.chart.dt, dt_dil hR c.ne, adapted hR, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hj, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have ey : grad (σ (adapt R F)) p = R • ((D R)ᵀ *ᵥ grad (σ F) (Static.dil R p)) := by
    rw [c.dy, h.chart.dy, dy_dil hR c.ne, adapted hR, ← smul_neg, ← Matrix.mulVec_neg,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hj,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have t := optical_scale (w := τ (adapt R F)) hR one_pos h.t.2 (by rw [et, one_smul])
  have y := optical_scale hR hR h.y.2 ey
  refine ⟨c, ⟨t.1, y.1, ?_⟩, ⟨t.2, y.2⟩, fun hp => ?_⟩
  · apply (smul_eq_zero_iff_right hR.ne').mp
    rw [et, c.dw, ← Static.sp_dil, ← D_mul, Matrix.mulVec_mulVec, hj, ← Matrix.mulVec_mulVec,
      raise_scale hR, Matrix.mulVec_smul, sp_smul, ← h.chart.dw, h.null.transport, smul_zero]
  · have e := h.tr hp
    simp only [adapt, Function.comp_apply, e, turn, Static.sp_dil, Static.dil_zero]
    rw [Static.dil, sp_tx, inv_smul_smul₀ hR.ne']; rfl

lemma Sol.unscale (hR : 0 < R) (h : Sol (scale R g) F p) :
    Sol g (adapt R⁻¹ F) (Static.dil R p) := by
  rw [← inv_dil hR p] at h
  simpa only [inv_scale hR] using h.scale_sol (inv_pos.mpr hR)

end

/-!
## Reach: Optical functions of the reference wedge

Both are explicit. Also check that their generators reach the initial slice:
the log-radius speed bound suffices, so no separate computation of the generators.
-/

section

open SmoothBranching.Middle.Gate SmoothBranching.Eikonal

variable {b ε δ m : ℝ} {p : V 4} {u : V 4 → ℝ}

/-! ### Gauge of the reference metric -/

section
variable [Wedge.Chart] [CurvatureAPI]

lemma Zone.sol (h : Zone m p) : Sol (gm m) turn p := by
  obtain ⟨s, x, rfl⟩ : ∃ s x, tx s x = p := ⟨_, _, tx_sp p⟩
  have c : Gate.Chart 2 turn (tx s x) := ⟨cd_turn.contDiffAt, h.pos, h.wedge.sp_ne⟩
  have hs := (h.vac 2).sliced
  have hd : Far.DN (Far.phys (Wedge.h m) (turn (tx s x))) (turn (tx s x)) :=
    smul_dn h.wedge.metricFacts.dn (pow_pos (inv_pos.mpr (Far.y_pos.mpr h.pos)) _)
  obtain ⟨hn, hc⟩ := (c.dn rfl (det_turn _) hs).mp hd
  have tr : Trace s (1 - s) id turn x := .of_forall fun z => by simp [turn]
  exact ⟨c, hn, (orientation c tr differentiableAt_id hs hn).mpr
    ⟨by rw [sign_turn]; norm_num, hc⟩, fun _ => rfl⟩

lemma Zone.reg (h : Zone m p) : Bichar.Regular (gm m) p :=
  ⟨(h.vac 2).cd, h.ev.mono fun _ hz => (hz.vac 2).sliced⟩

lemma Zone.outgoing (h : Zone m p) : Solution (gm m) (τ turn) p :=
  ⟨h.reg, h.sol.chart.tcd, h.ev.mono fun _ hz => hz.sol.t.2⟩

lemma Zone.incoming (h : Zone m p) : Solution (gm m) (σ turn) p :=
  ⟨h.reg, h.sol.chart.ycd, h.ev.mono fun _ hz => hz.sol.y.2⟩

end

/-! ### Reach the slice -/

lemma speed {g : Met} (h : Solution g u p) (slow : Slow δ L (g p) p) :
    |δ * fderiv ℝ L (sp p) (sp (direction g u p))| < 1 := by
  have hs := h.regular.sliced
  have ho := h.optical_near.self_of_nhds
  have eq : direction g u p 0 = 1 := inv_mul_cancel₀ ho.2.ne
  have hn : direction g u p ≠ 0 := by intro hz; simp [hz] at eq
  rw [← eq]
  refine slow _ (hs.causal_iff.mpr ⟨?_, by rw [eq]; exact zero_le_one⟩) hn
  dsimp only [direction]
  rw [bil_smul_left, bil_smul_right, hs.toLorentz.bil_raise, ho.1, mul_zero, mul_zero]

lemma lip {f : ℝ → ℝ} {s a : ℝ} (h : HasDerivAt f a s) (ha : |a| < 1) :
    ∀ᶠ t in 𝓝 s, |f t - f s| ≤ |t - s| := by
  have ev : ∀ᶠ t in 𝓝 s, t ≠ s → |slope f s t| < 1 :=
    eventually_nhdsWithin_iff.mp (h.tendsto_slope.abs.eventually (gt_mem_nhds ha))
  filter_upwards [ev] with t ht
  by_cases he : t = s
  · simp [he]
  specialize ht he
  rw [slope_def_field, abs_div, div_lt_one (abs_pos.mpr (sub_ne_zero.mpr he))] at ht
  exact ht.le

lemma stay {c r : ℝ} (hp : p ∈ lens b δ ε c r) (hz : 0 ∈ Icc (-ε) (b + ε))
    {f : ℝ → V 4} {v : V 4} (hf : f (p 0) = p) (hd : HasDerivAt f v (p 0))
    (hv : |δ * fderiv ℝ L (sp p) (sp v)| < 1) :
    ∀ᶠ t in 𝓝 (p 0), t ∈ uIcc 0 (p 0) → f t 0 = t → f t ∈ lens b δ ε c r := by
  have dx : HasDerivAt (fun t => sp (f t)) (sp v) (p 0) :=
    (spCLM 3).hasFDerivAt.comp_hasDerivAt _ hd
  have dl : HasDerivAt (fun t => L (sp (f t))) (fderiv ℝ L (sp p) (sp v)) (p 0) :=
    ((L_cd (k := 1) hp.2.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      _ dx (by rw [hf])
  filter_upwards [lip (dl.const_mul δ) hv,
    dx.continuousAt.eventually (eventually_ne_nhds (show sp (f (p 0)) ≠ 0 by
      rw [hf]; exact hp.2.1))] with t hl hx ht eq
  refine ⟨eq.symm ▸ ordConnected_Icc.uIcc_subset hz hp.1 ht, hx, ?_⟩
  have ht' : |t| + |t - p 0| = |p 0| := by
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonneg (h.1.trans h.2)]
      ring
    · rw [abs_of_nonpos h.2, abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (h.1.trans h.2)]
      ring
  rw [hf] at hl
  rw [eq]
  linarith only [ht', hl, hp.2.2, abs_sub_le (δ * L (sp (f t))) (δ * L (sp p)) c]

lemma Band.lens (h : Band b ε δ) (hp : p ∈ coneSlab b ε) :
    ∃ η c r, lens b δ η c r ∈ 𝓝 p ∧ 0 < η ∧ lens b δ η c r ⊆ coneSlab b ε := by
  obtain ⟨η, hl, he⟩ := exists_between (max_lt h.pos (max_lt
    (show -(p 0) < ε by linarith only [hp.1.1])
    (show p 0 - b < ε by linarith only [hp.1.2])))
  simp only [max_lt_iff] at hl
  have hm : p ∈ coneSlab b η :=
    ⟨⟨by linarith only [hl.2.1], by linarith only [hl.2.2]⟩, hp.2⟩
  obtain ⟨c, r, hk⟩ := lens_nhds hm δ
  exact ⟨_, _, _, hk, hl.1, fun x hx => ⟨smaller he hx.1, hx.2.1⟩⟩

lemma Band.patch (h : Band b ε δ) (hp : p ∈ coneSlab b ε) :
    ∃ K ∈ 𝓝 p, IsCompact K ∧ K ⊆ coneSlab b ε ∧ Step sideFree b δ K ∧
      ∀ R, 0 < R → Step sideFree b δ (Static.dil R '' K) := by
  obtain ⟨η, c, r, hk, hη, hs⟩ := h.lens hp
  refine ⟨_, hk, lens_compact h.buffer, hs, lens_step (box0 h.span hη), fun R hR => ?_⟩
  rw [lens_image hR]
  exact lens_step (box0 h.span hη)

lemma Band.reach [Eikonal.API] (h : Band b ε δ)
    (hu : ∀ x ∈ coneSlab b ε, Solution (gm 0) u x) (hp : p ∈ coneSlab b ε) :
    ∃ γ, Reach (gm 0) u 0 p γ ∧ ∀ t ∈ uIcc 0 (p 0), γ t ∈ coneSlab b ε := by
  obtain ⟨η, c, r, hk, hη, hs⟩ := h.lens hp
  obtain ⟨γ, hγ, hk'⟩ := Eikonal.API.reach (a := 0) (lens_compact h.buffer)
    (mem_of_mem_nhds hk) (fun y hy => hu y (hs hy)) (by
      intro y hy _ _ _ f hf hd
      have hv := speed (hu y (hs hy)) (h.slow (hs hy))
      exact (stay hy (box0 h.span hη) hf hd hv).mono fun _ ht ha he _ => ht ha he)
  exact ⟨γ, hγ, fun t ht => hs (hk' t ht).1⟩

end

/-!
## Coat: Perturb optical functions and transported coordinates

Get a perturbed DN chart with annular weighted stability on the wedge.

* Work at scaled points throughout. Perturb the flat optical functions,
  shooting null generators from the slice (Eikonal theory).
  Do this for both reference and perturbed sequences. Get tracking estimates
  between these two by adding a parameter as in `Middle.Pair.localFoot`.
* On compact patches, identify the reference chart by uniqueness.
* Also by uniqueness, the perturbed chart is consistent across scales:
  dilate each patch back to original scale and stitch there.
-/

section

open SmoothBranching.Middle.Gate SmoothBranching.Eikonal

@[expose] public section

abbrev Map := V 4 → V 4

def onAnnulus (F : ℕ → Map) (i : ℕ × ℝ) := adapt i.2 (F i.1)

structure Coat (b ε : ℝ) (g : ℕ → Met) (F : ℕ → Map) : Prop where
  pair {p} : p ∈ coneSlab b ε → Pair 380 both amp (fun _ => turn) (onAnnulus F) turn p
  ev {p} : p ∈ coneSlab b ε → ∀ᶠ j in both ×ˢ 𝓝 p,
    Sol (g j.1.1) (F j.1.1) (Static.dil j.1.2 j.2)

end

variable {p : V 4} {u : V 4 → ℝ}

def trace (u : V 4 → ℝ) := u ∘ tx 0

def guess (u : V 4 → ℝ) := back (gm 0) u 0

def feet (u : V 4 → ℝ) (g : Met) := foot g 0 (trace u) (guess u)

structure FeetOK (u : V 4 → ℝ) (g : Met) (p : V 4) : Prop where
  ne : feet u g p ≠ 0
  foot : Foot g 0 (trace u) (feet u g) p

/-! ### Interpolate for the weighted estimate -/

variable {f f' : ℕ × ℝ → Met}

structure Match (f f' : ℕ × ℝ → Met) (p : V 4) : Prop where
  pair : Pair 400 both amp f f' (gm 0) p
  sliced : ∀ᶠ j in both ×ˢ 𝓝 p, Sliced (f j.1 j.2) ∧ Sliced (f' j.1 j.2)

structure FeetPair (u : V 4 → ℝ) (f f' : ℕ × ℝ → Met) (p : V 4) : Prop where
  pair : Pair 380 both amp (fun i => feet u (f i)) (fun i => feet u (f' i)) (guess u) p
  ne : guess u p ≠ 0
  ev : ∀ᶠ j in both ×ˢ 𝓝 p, FeetOK u (f j.1) j.2 ∧ FeetOK u (f' j.1) j.2

lemma Match.plot (h : Match f f' p) (hs : ∀ᶠ x in 𝓝 p, Sliced (gm 0 x)) (r : ℝ) :
    Bichar.PlotAt 382 both (interp amp f f') (fun _ => gm 0) (r, p) := by
  have ht := (h.pair.of_le (show 382 ≤ (400 : ℕ∞ω) by decide)).interp r
  have snd := continuous_snd.tendsto (r, p)
  refine Bichar.plotAt_of_sliced ht (by decide) (snd.eventually hs)
    (ht.tendsto.eventually_sliced hs.self_of_nhds ?_)
  filter_upwards [(tendsto_fst.prodMk (snd.comp tendsto_snd)).eventually h.sliced] with j hj
  exact hj.1.isSymm.add (((hj.2.isSymm.sub hj.1.isSymm).smul _).smul _)

section
variable [Eikonal.API] {γ : ℝ → V 4} (reach : Reach (gm 0) u 0 p γ)
  (cd : ContDiffAt ℝ 382 (trace u) (sp (γ 0)))
include reach cd

lemma tracking (h : ∀ t ∈ uIcc 0 (p 0), Match f f' (γ t)) :
    Tracks 380 both amp (fun i => feet u (f i)) (fun i => feet u (f' i)) p := by
  obtain ⟨eq, ft, -, path⟩ := Eikonal.API.back_info reach (A := trace u) .rfl
  have hb : Tendsto (guess u) (𝓝 p) (𝓝 (sp (γ 0))) :=
    eq ▸ ft.cd.continuousAt.tendsto
  have shot : Shot (gm 0) 0 (trace u) (sp (γ 0)) p := eq ▸ ft.toShot
  let A := fun i r => feet u (interp amp f f' i r)
  refine (Pair.eval (A := A) (a₀ := feet u (gm 0)) amp_ok (by decide)
    (fun r => ?_)).track.congr
    (.of_forall fun _ => by simp only [A, interp_left])
    ((tendsto_fst.eventually amp_ok.1).mono fun j hj => by simp only [A, interp_right _ _ hj])
  refine (Eikonal.param (g := fun _ => gm 0) (A := fun _ => trace u)
    (gi := interp amp f f') (Ai := fun _ _ => trace u)
    (by decide) (by decide) shot hb cd.tendsCAt.snd' ?_).1
  intro t ht
  have e : Bichar.event (gm 0) 0 (sp (γ 0), grad (trace u) (sp (γ 0))) t = γ t := path t ht
  exact e ▸ (h t ht).plot (reach.solution t ht).regular.sliced_near r

lemma endpoint (h : ∀ t ∈ uIcc 0 (p 0), TendsCAt 400 both f (gm 0) (γ t))
    (hs : ∀ t ∈ uIcc 0 (p 0), ∀ᶠ j in both ×ˢ 𝓝 (γ t), Sliced (f j.1 j.2))
    (hz : sp (γ 0) ≠ 0) :
    TendsCAt 380 both (fun i => feet u (f i)) (guess u) p ∧ guess u p ≠ 0 ∧
      ∀ᶠ j in both ×ˢ 𝓝 p, FeetOK u (f j.1) j.2 := by
  have ht := Eikonal.API.perturb (k := 380) (A := trace u) (by decide) (by decide)
    reach .rfl (cd.tendsCAt.of_le (by decide)) (fun t ht => (h t ht).of_le (by decide)) hs
  have ne := ht.value.trans_ne hz
  exact ⟨ht.tends, ne,
    ((ht.tends.tendsto.eventually (eventually_ne_nhds ne)).and ht.eventually_foot).mono
      fun _ hj => ⟨hj.1, hj.2⟩⟩

end

variable {b ε δ m : ℝ}

lemma feet_pair [Eikonal.API] (band : Band b ε δ)
    (h : ∀ x ∈ coneSlab b ε, Match f f' x)
    (hu : ∀ x ∈ coneSlab b ε, Solution (gm 0) u x)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 382 (trace u) z)
    (hp : p ∈ coneSlab b ε) :
    FeetPair u f f' p := by
  obtain ⟨γ, reach, mem⟩ := band.reach hu hp
  have hz := (mem 0 left_mem_uIcc).2
  have hm := fun t ht => h _ (mem t ht)
  obtain ⟨tl, ne, el⟩ := endpoint reach (hc _ hz) (fun t ht => (hm t ht).pair.left)
    (fun t ht => (hm t ht).sliced.mono fun _ hj => hj.1) hz
  obtain ⟨tr, -, er⟩ := endpoint reach (hc _ hz) (fun t ht => (hm t ht).pair.right)
    (fun t ht => (hm t ht).sliced.mono fun _ hj => hj.2) hz
  exact ⟨⟨tl, tr, tracking reach (hc _ hz) hm⟩, ne, el.and er⟩

/-! ### Chart formula from the feet -/

def combine (z : V 3 × V 3) : V 4 :=
  tx (Real.exp (L z.2) / Real.exp (L z.1)) z.1

def chart (g : Met) (p : V 4) : V 4 :=
  combine (feet (τ turn) g p, feet (σ turn) g p)

lemma trace_t : trace (τ turn) = L := by
  funext z; simp [trace, τ, Far.t, L]

lemma trace_y : trace (σ turn) = fun z => -Real.exp (L z) := by
  funext z; simp [trace, σ, Far.y, Far.t, L]

lemma chart_sol {g : Met} (ht : FeetOK (τ turn) g p) (hy : FeetOK (σ turn) g p)
    (hc : ContDiffAt ℝ 2 (chart g) p) : Sol g (chart g) p := by
  have et : τ (chart g) = trace (τ turn) ∘ feet (τ turn) g := by
    rw [trace_t]
    funext x
    simp [τ, chart, combine, Far.t, L]
  have ey : σ (chart g) = trace (σ turn) ∘ feet (σ turn) g := by
    rw [trace_y]
    funext x
    simp [σ, Far.y, chart, combine, Far.t, L,
      mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  have ew : W (chart g) = feet (τ turn) g := by
    funext x; simp [W, chart, combine]
  refine ⟨⟨hc, div_pos (Real.exp_pos _) (Real.exp_pos _), by rw [ew]; exact ht.ne⟩,
    ?_, ?_, fun hp => ?_⟩
  · rw [null_fields, et, ey, ew]
    exact ⟨ht.foot.optical.1, hy.foot.optical.1,
      (direction_zero_iff ht.foot.optical.2 _).mp ht.foot.transport⟩
  · rw [Increasing, et, ey]
    exact ⟨ht.foot.optical.2, hy.foot.optical.2⟩
  · simp [chart, ht.foot.trace hp, hy.foot.trace hp, combine, turn, hp]

variable [Wedge.Chart] [CurvatureAPI] [Eikonal.API]

lemma paired_chart (band : Band b ε δ) (h : ∀ x ∈ coneSlab b ε, Match f f' x)
    (hp : p ∈ coneSlab b ε) :
    Tracks 380 both amp (fun i => chart (f i)) (fun i => chart (f' i)) p ∧
    ∀ᶠ j in both ×ˢ 𝓝 p, Sol (f j.1) (chart (f j.1)) j.2 ∧
      Sol (f' j.1) (chart (f' j.1)) j.2 := by
  have t := feet_pair band h (fun _ hx => (band.flat hx).outgoing)
    (fun z hz => by rw [trace_t]; exact L_cd hz) hp
  have y := feet_pair band h (fun _ hx => (band.flat hx).incoming)
    (fun z hz => by rw [trace_y]; exact (L_cd hz).exp.neg) hp
  let z := (guess (τ turn) p, guess (σ turn) p)
  have cd : ContDiffAt ℝ ∞ combine z :=
    (((L_cd (show z.2 ≠ 0 from y.ne)).comp _ contDiffAt_snd).exp.div
      ((L_cd (show z.1 ≠ 0 from t.ne)).comp _ contDiffAt_fst).exp
      (Real.exp_ne_zero _)).tx contDiffAt_fst
  have pair := (t.pair.prod y.pair).post cd (by decide)
  refine ⟨pair.track, ?_⟩
  have hle : (2 : ℕ∞ω) ≤ 380 := by decide
  filter_upwards [t.ev, y.ev, pair.left.eventually_contDiffAt hle (by decide),
    pair.right.eventually_contDiffAt hle (by decide)] with j ht hy l r
  exact ⟨chart_sol ht.1 hy.1 l, chart_sol ht.2 hy.2 r⟩

/-! ### Patch -/

namespace Physical

variable {g : ℕ → Met} {e : ℕ → Data} (h : Physical b ε δ m e g)

include h

omit [Eikonal.API] in
lemma matched (hp : p ∈ coneSlab b ε) : Match (refScaled m) (distant g) p := by
  refine ⟨h.pair hp, ?_⟩
  filter_upwards [h.band.ev h.mass hp, h.ev hp, tendsto_fst.eventually both_pos]
    with j hz hj r using ⟨(hz.vac 2).sliced, sliced_scale r hj.vac.sliced⟩

structure Good (δ m : ℝ) (g : ℕ → Met) (i : ℕ × ℝ) (x : V 4) : Prop where
  ref_guard : Sliced (refScaled m i x) ∧ Slow δ L (refScaled m i x) x
  ref_sol : Sol (refScaled m i) turn x
  ref_chart : Sol (refScaled m i) (chart (refScaled m i)) x
  guard : Sliced (g i.1 (Static.dil i.2 x)) ∧
    Slow δ L (g i.1 (Static.dil i.2 x)) (Static.dil i.2 x)
  chart : Sol (g i.1) (adapt i.2⁻¹ (chart (distant g i))) (Static.dil i.2 x)

lemma good (hp : p ∈ coneSlab b ε) : ∀ᶠ j in both ×ˢ 𝓝 p, Good δ m g j.1 j.2 := by
  have hc := (h.pair hp).left.tendsto.cone_ofSlice ((h.band.flat hp).vac 2).sliced
    ((h.matched hp).sliced.mono fun _ hj => hj.1.isSymm)
  filter_upwards [h.band.ev h.mass hp, h.ev hp, tendsto_fst.eventually both_pos,
    (paired_chart h.band (fun _ => h.matched) hp).2,
    (h.band.slow hp).ev (L_cd hp.2) hc tendsto_snd tendsto_const_nhds]
    with j hz hj hr hs slow
  exact ⟨⟨(hz.vac 2).sliced, slow⟩, hz.sol, hs.1, ⟨hj.vac.sliced, hj.guard.slow⟩, hs.2.unscale hr⟩

def F (b δ : ℝ) (g : ℕ → Met) (n : ℕ) := stitched b δ (g n)

lemma patch (hp : p ∈ coneSlab b ε) :
    ∀ᶠ j in both ×ˢ 𝓝 p, chart (refScaled m j.1) j.2 = turn j.2 ∧
      chart (distant g j.1) j.2 = onAnnulus (F b δ g) j.1 j.2 ∧
      Sol (g j.1.1) (F b δ g j.1.1) (Static.dil j.1.2 j.2) := by
  obtain ⟨K, nh, cp, sub, step, step'⟩ := h.band.patch hp
  filter_upwards [tendsto_fst.eventually both_pos,
    tendsto_fst.eventually (cp.eventually_all (p := Good δ m g)
      (fun _ hx => h.good (sub hx))),
    tendsto_snd.eventually (eventually_eventually_nhds.mpr nh)] with j hr hg hx
  have mem := mem_of_mem_nhds hx
  constructor
  · exact sol_eq step cp (fun x h => (hg x h).ref_guard)
      (fun x h => (hg x h).ref_chart) (fun x h => (hg x h).ref_sol) mem
  have eq : EqOn (F b δ g j.1.1) (adapt j.1.2⁻¹ (chart (distant g j.1)))
      (Static.dil j.1.2 '' K) := by
    refine stitched_eq (step' _ hr) (cp.image (dil_diff _).continuous) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).guard
    · rintro _ ⟨x, hx, rfl⟩; exact (hg x hx).chart
  refine ⟨?_, (hg _ mem).chart.congr (mem_of_superset (dil_nhds hr hx) eq)⟩
  simp only [onAnnulus, adapt, Function.comp_apply,
    eq (mem_image_of_mem (Static.dil j.1.2) mem), inv_inv, inv_dil hr]

public theorem coat : ∃ F, Coat b ε g F := by
  refine ⟨F b δ g, fun hp => ?_, fun hp => (h.patch hp).mono fun _ hj => hj.2.2⟩
  have track := (paired_chart h.band (fun _ => h.matched) hp).1
  have patch := h.patch hp
  have track' := track.congr (a' := fun _ => turn) (b' := onAnnulus (F b δ g))
    (patch.mono fun _ hj => hj.1) (patch.mono fun _ hj => hj.2.1)
  exact ⟨cd_turn.contDiffAt.tendsCAt, track'.tends amp_ok cd_turn.contDiffAt.tendsCAt, track'⟩

end Physical
end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide
