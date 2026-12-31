module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Fit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Construction of the fleet

This file provides the contracts on launch families in `Launch.Deck`.
Compare the ADS cap exit and preparation for Y degree; also the
matching update of an AD exterior in SB ADg.

For each mission:

* Start with a family of pulses `z` with exterior `g`.
* Use the erasure deformation `Melts` to get the path on the pulse
  annulus, exact near its inner seam.
* Use `Tailors` for the outer perturbation: cut off and supply a piece
  of our solution (minus exterior) near the next seam; get a solution
  that fits and also puts on the knobs we want to tolerance.
* Sew these, keeping the needed exact matchings.

`TendsCAt` (variation) also deals with a negative-side extension at the
wall. Where exact matchings require switching extensions, we do a
closed-condition splice with agreeing jets.

The estimates on the sewn solution are straightforward combinations;
away from the pulse, we can in particular convert conormal estimates
to ordinary ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Shipyard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped RealLinear

open Ultra _root_.Filter Years Canvas Align
open scoped _root_.ContDiff Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped Price

/-! ## Elementary variation lemmas -/

abbrev χ (p : V 4) := rad (sp p)

lemma continuous_χ : Continuous χ :=
  continuous_rad.comp continuous_sp

def solid := {p : V 4 | χ p ≤ π / 2}

lemma solid_unique : UniqueDiffOn ℝ solid := by
  apply uniqueDiffOn_convex
  · intro p hp q hq a b ha hb he
    change rad (sp _) ≤ _
    rw [sp_add, sp_smul, sp_smul]
    apply (rad_add_le ..).trans
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)).trans
      (by rw [← add_mul, he, one_mul])
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : χ 0 < π / 2 := by
      rw [χ, sp_zero, rad_zero]; exact half_pos Real.pi_pos
    exact continuous_χ.continuousAt.eventually (ge_mem_nhds h)

section
variable [Dial]

def Vary (f : Batch) (q : Control) (p : V 4) : Prop :=
  TendsCAt ∞ (𝓝[controlSet] q) f (f q) p

def Match (f g : Batch) (p : V 4) : Prop :=
  ∀ᶠ x in 𝓝 p, ∀ q ∈ controlSet, f q x = g q x

variable {f g : Batch} {p : V 4} {q : Control}

lemma Match.at_q (h : Match f g p) (hq : q ∈ controlSet) :
    f q =ᶠ[𝓝 p] g q :=
  Eventually.mono h (fun _ h => h q hq)

lemma Match.vary (h : Match f g p) (hq : q ∈ controlSet) (hv : Vary g q p) :
    Vary f q p := by
  refine hv.congr ?_ (h.at_q hq).symm
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually h]
    with z hz he using (he _ hz).symm

lemma switch {C : Set Control} [DecidablePred (· ∈ C)]
    (hC : IsClosed C) (hp : p ∈ solid)
    (hf : Vary f q p) (hg : Vary g q p)
    (he : q ∈ C → f q =ᶠ[𝓝[solid] p] g q) :
    Vary (fun r => if r ∈ C then f r else g r) q p := by
  simp only [Vary]
  split
  next h =>
    refine ⟨hf.contDiffAt, fun h₁ h₂ => ?_, fun k hk => ?_⟩
    · filter_upwards [hf.eventually_contDiffAt h₁ h₂, hg.eventually_contDiffAt h₁ h₂]
        with z h₃ h₄
      split <;> assumption
    have e : iteratedFDeriv ℝ k (f q) p = iteratedFDeriv ℝ k (g q) p := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv solid_unique (hf.contDiffAt.of_le hk) hp,
          ← iteratedFDerivWithin_eq_iteratedFDeriv solid_unique (hg.contDiffAt.of_le hk) hp]
      exact (he h).iteratedFDerivWithin_eq ((he h).eq_of_nhdsWithin hp) k
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    filter_upwards [(hf.tendsto_jet k hk).eventually hS,
      (hg.tendsto_jet k hk).eventually (e ▸ hS)] with z h₃ h₄
    split <;> assumption
  next h =>
    refine hg.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually
      (mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds h))]
      with z hz
    rw [ite_eq_right hz]

end

variable [Request] [Design]

section
variable [Moment]

/-! ## Regions -/

def Gaps : Prop :=
  2 ≤ π ∧ r0 < 0.0001 ∧ r1 < 0.0001 * r0 ∧ r2 < 0.00000001 * r1 ∧ 0 < r2

/-- Portion with exterior estimates. -/
def far := {p : V 4 | p ∈ short ∧ r0 / 1000 ≤ χ p}

/-- Window to supply to the tailor. -/
def window := {p : V 4 |
  |p 0 - r0| ≤ 0.008 * r1 ∧ |χ p - rim| ≤ 0.04 * r1}

def pane := {p : V 4 |
  |p 0 - r0| ≤ 0.002 * r1 ∧ |χ p - rim| ≤ 0.02 * r1}

/-- Time-band and three overlapping regions for sewing. -/
def band := {p : V 4 | |p 0 - r0| < 200 * r2}

def inner := {p : V 4 | χ p < r0 - 7 * r1}
def middle := {p : V 4 | r0 - 8 * r1 < χ p ∧ χ p < rim + 0.001 * r1}
def outer := {p : V 4 | rim - 0.001 * r1 < χ p}

/-- Longer time interval. -/
def early := {p : V 4 | |p 0| ≤ 8 * r0}

end

-- Linear arithmetic, expanding regions.

local macro "geo" "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [Gaps, solid, far, short, window, pane, band, inner,
    middle, outer, rim, sparkSlab, deck, slab, bed, jacketShort, jacketLong,
    lightRegion, early, u]) [$hs,*])

section
variable [Moment] {p : V 4}

lemma Gaps.spark (h : Gaps) (hp : p ∈ deck) : p ∈ sparkSlab := by geo [h, hp]

lemma Gaps.far_bed (h : Gaps) (hp : p ∈ bed) : p ∈ far := by geo [h, hp]

lemma Gaps.bed (h : Gaps) (hp : p ∈ window) : p ∈ Launch.bed := by geo [h, hp]

lemma Gaps.cover (h : Gaps) (p : V 4) :
    p ∈ inner ∨ p ∈ middle ∨ p ∈ outer := by geo [h]

lemma Gaps.band_nhds (h : Gaps) (hp : p ∈ deck) : band ∈ 𝓝 p :=
  (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).mem_nhds
    (show p ∈ band by geo [h, hp])

lemma window_closed : IsClosed window :=
  (isClosed_le ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
    (isClosed_le (continuous_χ.sub continuous_const).abs continuous_const)

lemma inner_open : IsOpen inner := isOpen_lt continuous_χ continuous_const

lemma middle_open : IsOpen middle :=
  (isOpen_lt continuous_const continuous_χ).inter (isOpen_lt continuous_χ continuous_const)

lemma outer_open : IsOpen outer := isOpen_lt continuous_const continuous_χ

/-! ## Cutting the swatch -/

def coord (p : V 4) : ℝ × ℝ :=
  r1⁻¹ • (5 * (p 0 - r0), χ p - rim)

def bump : ContDiffBump (0 : ℝ × ℝ) := ⟨0.025, 0.04, by geo [], by geo []⟩

def mask := bump ∘ coord

lemma coord_dist (p : V 4) :
    dist (coord p) 0 = max |5 * (p 0 - r0)| |χ p - rim| / r1 := by
  rw [dist_zero_right, coord, norm_smul, Real.norm_of_nonneg (inv_pos.mpr r1_pos).le,
    Prod.norm_def, div_eq_inv_mul]
  rfl

lemma window_iff : p ∈ window ↔ dist (coord p) 0 ≤ 0.04 := by
  rw [coord_dist, div_le_iff₀ r1_pos]
  geo []

lemma pane_window (hp : p ∈ pane) : p ∈ window := by geo [hp]

lemma mask_zero (hp : p ∉ window) : mask p = 0 :=
  bump.zero_of_le_dist (le_of_not_ge (mt window_iff.mpr hp))

lemma mask_one (hp : p ∈ pane) : mask =ᶠ[𝓝 p] 1 := by
  have hb : dist (coord p) 0 < 0.025 := by
    rw [coord_dist, div_lt_iff₀ r1_pos]
    geo [hp, r1_pos]
  have hc : Continuous coord := by
    unfold coord
    have := continuous_χ
    fun_prop
  exact hc.continuousAt.eventually (bump.eventuallyEq_one_of_mem_ball hb)

lemma mask_smooth (h : Gaps) (hp : p ∈ window) : ContDiffAt ℝ ∞ mask p := by
  have hχ : ContDiffAt ℝ ∞ χ p :=
    (contDiffAt_rad (rad_pos_iff.mp (show 0 < χ p by geo [h, hp]))).comp p contDiff_sp.contDiffAt
  apply bump.contDiff.contDiffAt.comp p (f := coord)
  unfold coord
  fun_prop

variable [Dial]

def cut (g : Loft) (v : Batch) : Batch :=
  fun q p => mask p • (v q p - g p)

variable {g : Loft} {z v : Batch} {q : Control}

lemma cut_zero (hp : p ∉ window) : cut g v q p = 0 := by
  rw [cut, mask_zero hp, zero_smul]

lemma cut_out (hp : p ∉ window) : Match (cut g v) 0 p :=
  Eventually.mono (window_closed.isOpen_compl.mem_nhds hp) fun _ hx _ _ => cut_zero hx

lemma cut_eq (hp : p ∈ pane) : v q =ᶠ[𝓝 p] g + cut g v q := by
  filter_upwards [mask_one hp] with x hx
  rw [Pi.add_apply, cut, hx, Pi.one_apply, one_smul, add_sub_cancel]

/-- Internal inputs through the erasure step. -/
structure Before (g : Loft) (z v : Batch) : Prop where
  gaps : Gaps
  gv (p : V 4) : p ∈ far → Valid 1 ∞ g p
  gn (p : V 4) : p ∈ short → Normalized g p
  zv : ∀ q ∈ controlSet, ∀ p ∈ sparkSlab, Valid 1 ∞ (z q) p
  zt : Varies sparkSlab z
  zd (q : Control) : z q = z (dry q)
  za : ∀ q ∈ controlSet, ∀ p ∈ sparkSlab, u p ≤ -r2 → z q =ᶠ[𝓝 p] g
  vv : ∀ q ∈ controlSet, ∀ p ∈ bed, Valid 1 ∞ (v q) p
  vt : Varies bed v
  va : ∀ q ∈ controlSet, ∀ p ∈ bed, q.1 = 1 ∨ χ p ≤ r0 - 7 * r1 → v q p = z q p

namespace Before

variable (h : Before g z v)
include h

lemma cut_varies : Varies Set.univ (cut g v) := by
  intro q hq p _
  by_cases hp : p ∈ window
  · have hb := h.gaps.bed hp
    exact (mask_smooth h.gaps hp).tendsCAt.smul
      ((h.vt q hq p hb).sub (h.gv p (h.gaps.far_bed hb)).cd.tendsCAt)
  · exact (cut_out hp).vary hq contDiffAt_const.tendsCAt

lemma cut_smooth (hq : q ∈ controlSet) : ContDiff ℝ ∞ (cut g v q) :=
  contDiff_iff_contDiffAt.mpr fun p => (h.cut_varies q hq p trivial).contDiffAt

lemma cut_symm (hq : q ∈ controlSet) (p : V 4) : (cut g v q p).IsSymm := by
  by_cases hp : p ∈ window
  · have hb := h.gaps.bed hp
    exact ((h.vv q hq p hb).sliced.isSymm.sub
      (h.gv p (h.gaps.far_bed hb)).sliced.isSymm).smul _
  · rw [cut_zero hp]
    exact Matrix.isSymm_zero

lemma cut_valid [Canvas.API] (hq : q ∈ controlSet) (hp : p ∈ pane) :
    Valid 1 ∞ (g + cut g v q) p :=
  API.valid_congr (h.vv q hq p (h.gaps.bed (pane_window hp))) (cut_eq hp)

lemma cut_endpoint (hq : q ∈ controlSet) (he : q.1 = 1) :
    cut g v q = 0 := by
  funext p
  by_cases hp : p ∈ window
  · have hz := h.za q hq p (by geo [h.gaps, hp]) (by geo [h.gaps, hp])
    rw [cut, h.va q hq p (h.gaps.bed hp) (.inl he), hz.self_of_nhds, sub_self, smul_zero]
    rfl
  · exact cut_zero hp

end Before

/-! ## Sewing the launch

Away from the endpoint we just use the three formulas as the
radius increases. At the endpoint the through-pulse launch has
not been changed, and we specify the launch more precisely (as
a global function); in particular with no knob it is exactly
the original. The result can be described locally by three
overlapping rules, with the outer rule including a switch.
-/

open Classical

def dryEnd : Set Control := {q | q.1 = 1 ∧ amp q = 0}

lemma dryEnd_closed : IsClosed dryEnd :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq amp_continuous continuous_const)

def out (z w : Batch) (q : Control) : Loft :=
  if q ∈ dryEnd then z q else w q

def weave (z v w : Batch) (q : Control) : Loft :=
  if q.1 = 1 then
    if amp q = 0 then z q else overcoat (w q) (z q)
  else fun p =>
    if p ∈ inner then z q p
    else if p ∈ middle then v q p
    else w q p

variable {w : Batch}

lemma end_dry (he : q.1 = 1) (ha : amp q = 0) : weave z v w q = z q := by
  rw [weave, ite_eq_left he, ite_eq_left ha]

lemma end_inner (he : q.1 = 1) (hp : χ p < 300 * r0) :
    weave z v w q =ᶠ[𝓝 p] z q := by
  rw [weave, ite_eq_left he]
  split
  · exact .rfl
  · exact overcoat_inner hp

/-- Internal inputs after tailoring. -/
structure Ready (g : Loft) (z v w : Batch) : Prop extends Before g z v where
  wv : ∀ q ∈ controlSet, ∀ p, (p ∈ jacketShort ∨ (q.1 = 1 ∧ p ∈ jacketLong)) →
    Valid 1 ∞ (w q) p ∧ Normalized (w q) p
  wt : Varies jacketShort w
  wa : ∀ q ∈ controlSet, ∀ p ∈ jacketShort,
    χ p ≤ rim + 0.001 * r1 → w q p = (g + cut g v q) p
  buffer : ∀ q ∈ controlSet, q.1 = 1 → ∀ p ∈ jacketShort ∪ jacketLong,
    amp q = 0 ∨ χ p ≤ 700 * r0 → w q p = g p

namespace Ready

variable (h : Ready g z v w)
include h

lemma inner_rule (hi : p ∈ inner) : weave z v w q p = z q p := by
  by_cases he : q.1 = 1
  · exact (end_inner he (by geo [h.gaps, hi])).self_of_nhds
  · rw [weave, ite_eq_right he, ite_eq_left hi]

lemma middle_rule (hq : q ∈ controlSet) (hb : p ∈ band) (hm : p ∈ middle) :
    weave z v w q p = v q p := by
  have ha := h.va q hq p (by geo [h.gaps, hb, hm])
  by_cases he : q.1 = 1
  · rw [ha (.inl he)]
    exact (end_inner he (by geo [h.gaps, hm])).self_of_nhds
  by_cases hi : p ∈ inner
  · rw [h.inner_rule hi, ha (.inr (le_of_lt hi))]
  rw [weave, ite_eq_right he, ite_eq_right hi, ite_eq_left hm]

lemma outer_z (hq : q ∈ controlSet) (hp : p ∈ jacketShort) :
    z q =ᶠ[𝓝 p] g :=
  h.za q hq p (by geo [h.gaps, hp]) (by geo [h.gaps, hp])

lemma outer_endpoint (hq : q ∈ controlSet) (he : q.1 = 1) (hp : p ∈ jacketShort)
    (ha : amp q = 0 ∨ χ p ≤ 700 * r0) : z q p = w q p := by
  rw [h.buffer q hq he p (.inl hp) ha]
  exact (h.outer_z hq hp).self_of_nhds

lemma outer_rule (hq : q ∈ controlSet) (hb : p ∈ band) (ho : p ∈ outer) :
    weave z v w q p = out z w q p := by
  rw [weave, out]
  by_cases he : q.1 = 1
  · rw [ite_eq_left he]
    by_cases ha : amp q = 0
    · rw [ite_eq_left ha, ite_eq_left (show q ∈ dryEnd from ⟨he, ha⟩)]
    rw [ite_eq_right ha, ite_eq_right (show q ∉ dryEnd from fun hd => ha hd.2), overcoat]
    split
    next hr =>
      exact h.outer_endpoint hq he (by geo [h.gaps, hb, ho, hr]) (.inr (by geo [h.gaps, hr]))
    · rfl
  rw [ite_eq_right he, ite_eq_right (show q ∉ dryEnd from fun hd => he hd.1)]
  rw [ite_eq_right (show p ∉ inner by geo [h.gaps, ho])]
  split
  next hm =>
    rw [h.wa q hq p (by geo [h.gaps, hb, ho, hm]) (le_of_lt hm.2)]
    exact (cut_eq (by geo [h.gaps, hb, ho, hm])).self_of_nhds
  · rfl

lemma match_inner (hi : p ∈ inner) : Match (weave z v w) z p :=
  Eventually.mono (inner_open.mem_nhds hi) fun _ hi _ _ => h.inner_rule hi

lemma match_middle (hp : p ∈ deck) (hm : p ∈ middle) : Match (weave z v w) v p := by
  filter_upwards [h.gaps.band_nhds hp, middle_open.mem_nhds hm] with x hb hm
  exact fun q hq => h.middle_rule hq hb hm

lemma match_outer (hp : p ∈ deck) (ho : p ∈ outer) : Match (weave z v w) (out z w) p := by
  filter_upwards [h.gaps.band_nhds hp, outer_open.mem_nhds ho] with x hb ho
  exact fun q hq => h.outer_rule hq hb ho

lemma out_vary (hq : q ∈ controlSet) (hp : p ∈ deck) (ho : p ∈ outer) :
    Vary (out z w) q p := by
  refine switch dryEnd_closed hp.2 (h.zt q hq p (h.gaps.spark hp))
    (h.wt q hq p (by geo [h.gaps, hp, ho])) (fun hd => ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (h.gaps.band_nhds hp),
    mem_nhdsWithin_of_mem_nhds (outer_open.mem_nhds ho)] with x hs hb ho
  exact h.outer_endpoint hq hd.1 (by geo [h.gaps, hs, hb, ho]) (.inl hd.2)

lemma valid [Canvas.API] (hq : q ∈ controlSet) (hp : p ∈ deck) :
    Valid 1 ∞ (weave z v w q) p ∧ Vary (weave z v w) q p := by
  have hs := h.gaps.spark hp
  rcases h.gaps.cover p with hi | hm | ho
  · have e := h.match_inner hi
    exact ⟨API.valid_congr (h.zv q hq p hs) (e.at_q hq).symm, e.vary hq (h.zt q hq p hs)⟩
  · have e := h.match_middle hp hm
    have hb : p ∈ bed := by geo [h.gaps, hp, hm]
    exact ⟨API.valid_congr (h.vv q hq p hb) (e.at_q hq).symm, e.vary hq (h.vt q hq p hb)⟩
  · have e := h.match_outer hp ho
    refine ⟨API.valid_congr ?_ (e.at_q hq).symm, e.vary hq (h.out_vary hq hp ho)⟩
    rw [out]
    split
    · exact h.zv q hq p hs
    · exact (h.wv q hq p (.inl (by geo [h.gaps, hp, ho]))).1

lemma normalized (hq : q ∈ controlSet) (hp : p ∈ deck) :
    Normalized (weave z v w q) p := by
  intro hr
  have ho : p ∈ outer := by geo [h.gaps, hr]
  have hj : p ∈ jacketShort := by geo [h.gaps, hp, ho]
  have hw := (h.wv q hq p (.inl hj)).2 hr
  rw [((h.match_outer hp ho).at_q hq).self_of_nhds, out]
  split
  next hd =>
    rw [h.outer_endpoint hq hd.1 hj (.inl hd.2)]
    exact hw
  · exact hw

lemma wall (hq : q ∈ controlSet) (he : q.1 = 1) (ha : amp q = 0)
    (hp : p ∈ deck) (hr : χ p = π / 2) :
    weave z v w q =ᶠ[𝓝 p] g := by
  rw [end_dry he ha]
  exact h.outer_z hq (by geo [h.gaps, hp, hr])

lemma keeps_inner (he : q.1 = 1) (hp : χ p ≤ 100 * r0) :
    weave z v w q =ᶠ[𝓝 p] weave z v w (dry q) := by
  rw [end_dry (show (dry q).1 = 1 from he) (amp_dry q), ← h.zd q]
  exact end_inner he (by geo [h.gaps, hp])

lemma density (he : q.1 = 1) (f : Loft) {s : ℝ} (hs : |s - r0| ≤ 100 * r2)
    {θ : V 3} (hθ : rad θ = 1) :
    launchDensity (weave z v w q) f s θ = launchDensity (z q) f s θ := by
  apply intervalIntegral.integral_congr
  intro a ha
  have hp : χ (tx s ((s - a) • θ)) < 300 * r0 := by
    rw [χ, sp_tx, rad_smul, hθ, mul_one]
    rw [Set.uIcc_of_le (by geo [h.gaps])] at ha
    geo [h.gaps, hs, ha]
  simp only [pd]
  rw [((end_inner he hp).sub (EventuallyEq.refl _ f)).fderiv_eq]

end Ready

/-! ## Longer update -/

def update (g : Loft) (w : Batch) (q : Control) : Loft :=
  if amp q = 0 then g else overcoat (w q) g

lemma endpoint_update (he : q.1 = 1) {z₀ : Loft} (hz : z q = overcoat g z₀) :
    weave z v w q = overcoat (update g w q) z₀ := by
  rw [weave, ite_eq_left he, hz, update]
  split
  · rfl
  funext p
  unfold overcoat
  split <;> rfl

namespace Ready

variable (h : Ready g z v w)
include h

lemma update_core (hq : q ∈ controlSet) (he : q.1 = 1) (hp : p ∈ early)
    (hr : amp q = 0 ∨ χ p ≤ 500 * r0) :
    update g w q =ᶠ[𝓝 p] g := by
  rw [update]
  split
  · exact .rfl
  next ha =>
    have hr' : χ p < 700 * r0 := by geo [h.gaps, hr.resolve_left ha]
    have ht : |p 0 - r0| < 10 * r0 := by geo [h.gaps, hp]
    filter_upwards [continuous_χ.continuousAt.eventually (ge_mem_nhds hr'),
      ((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually (ge_mem_nhds ht)]
      with x hx xt
    rw [overcoat]
    split
    · rfl
    next xl =>
      change χ x ≤ 700 * r0 at hx
      exact h.buffer q hq he x (.inr ⟨xt, by geo [h.gaps, hx, xl]⟩) (.inr hx)

lemma update_cases (hq : q ∈ controlSet) (he : q.1 = 1) (hp : p ∈ early) (hs : p ∈ solid) :
    update g w q =ᶠ[𝓝 p] g ∨ (p ∈ jacketLong ∧ update g w q =ᶠ[𝓝 p] w q) := by
  by_cases hr : amp q = 0 ∨ χ p ≤ 500 * r0
  · exact .inl (h.update_core hq he hp hr)
  obtain ⟨ha, hr'⟩ := not_or.mp hr
  rw [update, ite_eq_right ha]
  exact .inr ⟨by geo [h.gaps, hp, hs, hr'], overcoat_outer (by geo [h.gaps, hr'])⟩

lemma move [Canvas.API] (hq : q ∈ controlSet) (he : q.1 = 1) : Move g (update g w q) := by
  intro p hp hs
  refine ⟨fun hr => h.update_core hq he hp (.inr hr), fun hr => ?_⟩
  rcases h.update_cases hq he hp hs with e | ⟨hj, e⟩
  · exact API.valid_congr (h.gv p (by geo [h.gaps, hp, hs, hr])) e.symm
  · exact API.valid_congr (h.wv q hq p (.inr ⟨he, hj⟩)).1 e.symm

lemma normal (hq : q ∈ controlSet) (he : q.1 = 1) (hp : p ∈ early) :
    Normalized (update g w q) p := by
  intro hr
  rcases h.update_cases hq he hp hr.le with e | ⟨hj, e⟩
  · rw [e.self_of_nhds]
    exact h.gn p (by geo [h.gaps, hp, hr]) hr
  · rw [e.self_of_nhds]
    exact (h.wv q hq p (.inr ⟨he, hj⟩)).2 hr

end Ready

end

variable [Scene]

lemma gaps [Sparse] : Ev Gaps := by
  unfold Gaps
  exact ev_and.mpr ⟨.of_forall Real.two_le_pi, by price []⟩

/-! ## Exterior properties -/

section
variable [Arenas]

-- We can use actual exterior representatives.

def Original (g : Hy Loft) : Prop :=
  @g = (fun [UIdx] => arena.cap) ∨ @g = (fun [UIdx] => arena.seed)

namespace Original

variable {g : Hy Loft}

lemma exterior (h : Original @g) : Exterior g := by
  rcases h with rfl | rfl
  · exact .inl (.of_forall rfl)
  · exact .inr (.of_forall rfl)

variable [ArenaAPI]

lemma normalized (h : Original @g) : Ev (∀ p ∈ short, Normalized g p) := by
  rcases h with rfl | rfl
  · exact ArenaAPI.normalized .cap
  · exact ArenaAPI.normalized (.seed .past)

variable [Sparse]

lemma valid (h : Original @g) : Ev (∀ p ∈ far, Valid 1 ∞ g p) := by
  have valid (use : Use) : Ev (∀ p ∈ far, Valid 1 ∞ (arena.ext use) p) := by
    have hm : Ev (m * use.bottomRadius Arenas.δ ≤ r0 / 1000) := by price []
    filter_upwards [hm, ArenaAPI.valid use] with i hm hv
    exact fun p hp => hv p hp.1 (hm.trans hp.2)
  rcases h with rfl | rfl
  · exact valid .cap
  · exact valid (.seed .past)

lemma close (h : Original @g) {p : Hy (V 4)} (hp : Ev (p ∈ far)) :
    AllJetAt b1 m (g - arena.fill) p := by
  rcases h with rfl | rfl
  · exact ((ArenaAPI.alignment .cap).far hp).mono_budget b0_le_b1
  · exact ((ArenaAPI.alignment (.seed .past)).far hp).mono_budget b0_le_b1

lemma wall (h : Original @g) :
    Ev (∀ p ∈ deck, χ p = π / 2 → g =ᶠ[𝓝 p] arena.cap) := by
  rcases h with rfl | rfl
  · exact .of_forall (fun _ _ _ => .rfl)
  filter_upwards [gaps, ArenaAPI.same_far] with i hg hs
  exact fun p hp hr => (hs p (by geo [hg, hp]) (by geo [hg, hr])).symm

end Original

end

/-! ## Paying for the swatch -/

variable {p : Hy (V 4)}

lemma here [Sparse] (hp : Ev (p ∈ deck)) : Here b1 p :=
  ⟨(gaps.and hp).mono fun ⟨h, hp⟩ => h.spark hp, r0_unit'⟩

lemma width [Sparse] (hs : Here b1 p) (hu : Ev (r1 / 10 ≤ |u p|)) :
    w p ≐[b1] 1 :=
  ⟨hs.w_bound, by price [hu]⟩

lemma mask_price [Sparse] (hs : Here b1 p) (hp : Ev (p ∈ window)) :
    AllJetAt b1 1 mask p := by
  have hf : Front p := (gaps.and hp).mono fun ⟨h, hp⟩ => by geo [h, hp]
  have h₁ : AllJetAt b1 1 (fun x : V 4 => 5 * (x 0 - r0)) p := by
    have hr : ‖r0‖ ≲[b1] 1 := by price []
    simpa only [one_mul] using!
      ((hs.id_jet.apply 0).sub (.const hr)).const_smul (.const 5)
  have h₂ : AllJetAt b1 1 (fun x => χ x - rim) p :=
    (hs.rad_jet hf).sub (.const (by unfold rim; price []))
  have hi : r1⁻¹ ≲[b1] 1 := by price []
  have hc : AllJetAt b1 1 coord p := by
    simpa only [one_mul] using! (h₁.prodMk h₂).const_smul hi
  exact hc.comp_left (AllJetAt.of_compact (isCompact_closedBall 0 0.04)
    (fun _ _ => bump.contDiff.contDiffAt) (hp.mono fun hp => window_iff.mp hp))

variable [Dial] {g : Hy Loft} {z v : Hy Batch} {q : Hy Control}

lemma cut_price [Sparse] (hm : Melt g z v) (hq : Ev (q ∈ controlSet)) :
    AllJetAt b1 m (cut g v q) p := by
  by_cases hp : Ev (p ∈ window)
  · have hs : Here b1 p :=
      ⟨(gaps.and hp).mono (fun ⟨h, hp⟩ => by geo [h, hp]), r0_unit'⟩
    have hw := width hs ((gaps.and hp).mono (fun ⟨h, hp⟩ => by geo [h, hp]))
    have hb := (gaps.and hp).mono (fun ⟨h, hp⟩ => h.bed hp)
    simpa only [one_mul] using!
      (mask_price hs hp).smul ((hm.price (hq.and hb)).ordinary hs hw)
  · exact AllJetAt.zero.congr (((ev_not.mpr hp).and hq).mono fun ⟨hp, hq⟩ =>
      (cut_out hp).at_q hq)

/-! ## Inputs and completion -/

section
variable [Arenas]

structure Input (g : Hy Loft) (z : Hy Batch) : Prop where
  original : Original g
  spark {q : Hy Control} : Ev (q ∈ controlSet) → Spark g arena.fill (z q)
  varies : Ev (Varies sparkSlab z)
  dry : Ev (∀ q, z q = z (dry q))

structure Complete [Motives] (g : Hy Loft) (z v w : Hy Batch) : Prop extends Input g z where
  melt : Melt g z v
  jacket : Jacket g (cut g v) w

variable [Sparse] [ArenaAPI]

lemma Input.before (h : Input g z) (hm : Melt g z v) : Ev (Before g z v) := by
  have hv : Ev (∀ q ∈ controlSet, ∀ p ∈ sparkSlab, Valid 1 ∞ (z q) p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => (h.spark hq).valid
  have ha : Ev (∀ q ∈ controlSet, ∀ p ∈ sparkSlab, u p ≤ -r2 → z q =ᶠ[𝓝 p] g) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => (h.spark hq).agree
  filter_upwards [gaps, h.original.valid, h.original.normalized, hv, h.varies, h.dry, ha,
    hm.valid, hm.varies, hm.agree] with i hg gv gn zv zt zd za vv vt va
  exact ⟨hg, gv, gn, zv, zt, zd, za, vv, vt, va⟩

lemma Input.swatch [Canvas.API] (h : Input g z) (hm : Melt g z v) : Swatch g (cut g v) where
  smooth := (h.before hm).mono fun b _ => b.cut_smooth
  symm := (h.before hm).mono fun b _ => b.cut_symm
  varies := (h.before hm).mono fun b => b.cut_varies
  support := .of_forall fun _ _ p hn =>
    show p ∈ window from by_contra fun hp => hn (cut_zero hp)
  price _ := cut_price hm
  valid := (h.before hm).mono fun b _ hq _ ht hr => b.cut_valid hq ⟨ht, hr⟩
  endpoint := (h.before hm).mono fun b _ => b.cut_endpoint

variable [Motives]

lemma Input.complete [Canvas.API] [Melts] [Tailors] (h : Input g z) :
    ∃ v w : Hy Batch, Complete g z v w := by
  have he := h.original.exterior
  obtain ⟨v, hm⟩ := Melts.deform he h.varies (fun _ => h.spark)
  obtain ⟨w, hj⟩ := Tailors.fit he (h.swatch hm)
  exact ⟨v, w, h, hm, hj⟩

lemma Complete.ready {w : Hy Batch} (h : Complete g z v w) :
    Ev (Ready g z v w) := by
  filter_upwards [h.before h.melt, h.jacket.valid, h.jacket.varies, h.jacket.agree,
    h.jacket.buffer] with i b wv wt wa wb
  exact ⟨b, wv, wt, wa, wb⟩

end

/-! ## Paying for the sewn solution -/

/-- The two prices on the path. -/
structure Bill (q : Hy Control) (A : Hy ℝ) (f : Hy Loft) (p : Hy (V 4)) : Prop where
  cost : Con b1 A f p
  smooth : Ev (q.1 ≤ 0.6) → AllJetAt b1 A f p

namespace Bill

variable {A B : Hy ℝ} {f : Hy Loft}

lemma ordinary [Sparse] (hp : Ev (p ∈ deck)) (hf : AllJetAt b1 A f p) :
    Bill q A f p :=
  ⟨.of_ordinary (here hp) hf, fun _ => hf⟩

lemma add (hf : Bill q A f p) (hg : Bill q A g p) : Bill q A (f + g) p :=
  ⟨hf.cost.add hg.cost, fun hc => (hf.smooth hc).add (hg.smooth hc)⟩

lemma mono (hf : Bill q A f p) (hm : A ≲[b1] B) : Bill q B f p :=
  ⟨hf.cost.mono hm, fun hc => (hf.smooth hc).mono hm⟩

lemma congr (hf : Bill q A f p) (he : Ev (g =ᶠ[𝓝 p] f)) : Bill q A g p :=
  ⟨hf.cost.congr he, fun hc => (hf.smooth hc).congr he⟩

end Bill

lemma slack_bound (q : Hy Control) : m ≲[b1] slack q :=
  Budget.Bound.of_le (.of_forall m_pos.le) (.of_forall
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos M_pos _).le (norm_nonneg _))))

lemma Bill.sub_light [Motives] [LightBase] (hg : Bill q m g p)
    (hp : Ev (p ∈ lightRegion ∧ χ p ≤ 10 ^ 4 * r0)) :
    Bill q (slack q) (g - light (amp q)) p := by
  refine (hg.mono (slack_bound q)).congr ?_
  filter_upwards [hp, LightBase.inner] with i hp h
  filter_upwards [h (amp q) p hp.1 hp.2] with x hx
  rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]

namespace Complete

variable [Sparse] [Arenas] [ArenaAPI] [Motives] {w : Hy Batch} (h : Complete g z v w)
include h

section
variable (hq : Ev (q ∈ controlSet)) (hp : Ev (p ∈ deck))
include hq hp

lemma bill_inner (hi : Ev (p ∈ inner)) :
    Bill q m (weave z v w q - arena.fill) p := by
  have hs := here hp
  have hw : Launch.w p ≐[b1] 1 := by
    apply width hs
    filter_upwards [gaps, hp, hi] with i hg hp hi
    geo [hg, hp, hi]
  have c := ((h.spark hq).cost hs.slab).mono_budget b0_le_b1
  refine Bill.ordinary hp ((c.ordinary hs hw).congr ?_)
  filter_upwards [h.ready, hq, hi] with i r hq hi
  exact ((r.match_inner hi).at_q hq).sub .rfl

lemma bill_middle (hm : Ev (p ∈ middle)) :
    Bill q m (weave z v w q - arena.fill) p := by
  have hb : Ev (p ∈ bed) := by
    filter_upwards [gaps, hp, hm] with i hg hp hm
    geo [hg, hp, hm]
  have hf := (gaps.and hb).mono fun ⟨hg, hb⟩ => hg.far_bed hb
  have c : Bill q m (v q - g) p :=
    ⟨h.melt.price (hq.and hb), fun hc => h.melt.erased (hq.and (hb.and hc))⟩
  refine (c.add (.ordinary hp (h.original.close hf))).congr ?_
  filter_upwards [h.ready, hq, hp, hm] with i r hq hp hm
  rw [sub_add_sub_cancel]
  exact ((r.match_middle hp hm).at_q hq).sub .rfl

lemma strip (hu : Ev (|u p| ≤ r1 ^ 2)) :
    Bill q m (weave z v w q - arena.fill) p := by
  apply h.bill_middle hq hp
  have hs : Ev (r1 ^ 2 < r1 / 10) := by price []
  filter_upwards [gaps, hp, hu, hs] with i hg hp hu hs
  geo [hg, hp, hu, hs]

variable [LightBase]

lemma bill_outer (ho : Ev (p ∈ outer)) :
    Bill q (slack q) (weave z v w q - arena.fill - light (amp q)) p := by
  have hj : Ev (p ∈ jacketShort) := by
    filter_upwards [gaps, hp, ho] with i hg hp ho
    geo [hg, hp, ho]
  have hf : Ev (p ∈ far) :=
    (gaps.and hj).mono fun ⟨hg, hj⟩ => by geo [hg, hj]
  have c : AllJetAt b1 (slack q) (out z w q - g - light (amp q)) p := by
    by_cases hd : Ev (q ∈ dryEnd)
    · refine AllJetAt.zero.congr ?_
      filter_upwards [h.ready, hq, hd, hj, LightBase.smul] with i r hq hd hj hlin
      have hzero : light 0 = 0 := by simpa only [zero_smul] using hlin 0 0
      rw [out, ite_eq_left hd, hd.2, hzero, sub_zero]
      filter_upwards [r.outer_z hq hj] with x hx
      rw [Pi.sub_apply, hx, sub_self]
    refine (h.jacket.price (hq.and (hj.mono Or.inl))).congr ((ev_not.mpr hd).mono fun hn => ?_)
    rw [out, ite_eq_right hn]
  refine Bill.ordinary hp ((c.add ((h.original.close hf).mono (slack_bound q))).congr ?_)
  filter_upwards [h.ready, hq, hp, ho] with i r hq hp ho
  filter_upwards [(r.match_outer hp ho).at_q hq] with x hx
  simp only [Pi.sub_apply, hx]
  abel

lemma bill : Bill q (slack q) (weave z v w q - arena.fill - light (amp q)) p := by
  have hc := gaps.mono fun hg => hg.cover p
  rw [ev_or, ev_or] at hc
  rcases hc with hi | hm | ho
  · apply (h.bill_inner hq hp hi).sub_light
    filter_upwards [gaps, hp, hi] with i hg hp hi
    geo [hg, hp, hi]
  · apply (h.bill_middle hq hp hm).sub_light
    filter_upwards [gaps, hp, hm] with i hg hp hm
    geo [hg, hp, hm]
  · exact h.bill_outer hq hp ho

end

lemma close [Canvas.API] [LightBase] (hq : Ev (q ∈ controlSet)) (he : Ev (q.1 = 1)) :
    EqualClose g (update g w q) where
  move := by
    filter_upwards [h.ready, hq, he] with i r hq he using r.move hq he
  normal := by
    filter_upwards [h.ready, hq, he] with i r hq he using fun _ hp => r.normal hq he hp
  cost {p} hp := by
    have hc : Ev (update g w q =ᶠ[𝓝 p] g ∨
        (p ∈ jacketLong ∧ update g w q =ᶠ[𝓝 p] w q)) := by
      filter_upwards [h.ready, hq, he, hp] with i r hq he hp
      exact r.update_cases hq he hp.1 hp.2
    rw [ev_or, ev_and] at hc
    rcases hc with hc | ⟨hj, hc⟩
    · refine AllJetAt.zero.congr (hc.mono fun E => ?_)
      filter_upwards [E] with x hx
      rw [Pi.sub_apply, hx, sub_self]
    have hl : Ev (p ∈ lightRegion) :=
      (gaps.and hp).mono fun ⟨hg, hp⟩ => by geo [hg, hp]
    have ha := hq.mono fun hq => amp_bound hq
    have ha' : ‖amp q‖ ≲[bM] m := by price [ha]
    have hs : slack q ≲[bM] m := by unfold slack; price [ha]
    have l := ((LightBase.price (amp q) hl).mono_budget (b0_le_b1.trans b1_le_bM)).mono ha'
    have c := h.jacket.price (hq.and ((he.and hj).mono Or.inr))
    refine (((c.mono_budget b1_le_bM).mono hs).add l).congr (hc.mono fun E => ?_)
    filter_upwards [E] with x hx
    simp only [Pi.sub_apply, hx, sub_add_cancel]

end Complete

/-! ## The missions

The flagship and one mission per AD spark. For the latter,
at the outset we canonicalize the spark in the exterior,
changing no launch germs.
-/

omit [Dial] in
lemma coated [Sparse] [Canvas.API] {f z₀ : Hy Loft} (h : Spark g f z₀) :
    Spark g f (overcoat g z₀) := by
  have e : Ev (∀ p ∈ sparkSlab, overcoat g z₀ =ᶠ[𝓝 p] z₀) := by
    filter_upwards [gaps, h.agree] with i hg ha
    intro p hp
    by_cases hr : χ p < 300 * r0
    · exact overcoat_inner hr
    exact (overcoat_congr (ha p hp (by geo [hg, hp, hr])).symm).2
  exact {
    valid := (e.and h.valid).mono fun ⟨e, hv⟩ p hp =>
      API.valid_congr (hv p hp) (e p hp).symm
    agree := (e.and h.agree).mono fun ⟨e, ha⟩ p hp hu =>
      (e p hp).trans (ha p hp hu)
    cost := fun hp => (h.cost hp).congr ((e.and hp).mono fun ⟨e, hp⟩ => (e _ hp).sub .rfl)
    rel := fun hp => (h.rel hp).congr ((e.and hp).mono fun ⟨e, hp⟩ => (e _ hp.1).sub .rfl)
  }

variable [Arenas]

abbrev Challenge := {z₀ : Hy Loft // Spark arena.seed arena.fill z₀}

@[instance_reducible] public def fleet : Fleet where
  Mission := Option Challenge
  flagship := none

attribute [local instance] fleet

variable [Flotilla]

-- For each mission select exterior and pulse input.

def exteriorOf (j : Mission) [UIdx] : Loft :=
  match (j : Option Challenge) with
  | none => arena.cap
  | some _ => arena.seed

def pulseOf (j : Mission) [UIdx] (q : Control) : Loft :=
  match (j : Option Challenge) with
  | none => flagshipZ q.2.2.1
  | some c => overcoat arena.seed c.val

variable [Sparse] [Canvas.API] [FlotillaBase]

lemma input (j : Mission) : Input (exteriorOf j) (pulseOf j) := by
  have norm {q : Control} (hq : q ∈ controlSet) : ‖q.2.2.1‖ ≤ 1 := by
    have h := hq.2
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
    exact h.2.1
  cases j with
  | none =>
    refine ⟨.inl rfl, fun hq => FlotillaBase.spark (hq.mono fun h => norm h), ?_,
      .of_forall fun _ => rfl⟩
    filter_upwards [FlotillaBase.tends] with i h
    intro q hq p hp
    have hc : Continuous (fun q : Control => q.2.2.1) := continuous_snd.snd.fst
    exact (h _ (norm hq) p hp).reindex
      (hc.continuousWithinAt.tendsto_nhdsWithin (fun _ hq =>
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact norm hq)))
  | some c =>
    have hs := coated c.property
    refine ⟨.inr rfl, fun _ => hs, ?_, .of_forall fun _ => rfl⟩
    exact hs.valid.mono fun hv _ _ p hp => (hv p hp).cd.tendsCAt

variable [ArenaAPI] [Motives] [Melts] [Tailors]

def erased (j : Mission) : Hy Batch :=
  (input j).complete.choose

def jacket (j : Mission) : Hy Batch :=
  (input j).complete.choose_spec.choose

lemma complete (j : Mission) :
    Complete (exteriorOf j) (pulseOf j) (erased j) (jacket j) :=
  (input j).complete.choose_spec.choose_spec

@[instance_reducible] public def decks : Decks where
  launch := weave (pulseOf target) (erased target) (jacket target)

attribute [local instance] decks

public theorem base : DeckBase where
  valid := (complete target).ready.mono fun r _ hq _ hp => (r.valid hq hp).1
  normalized := (complete target).ready.mono fun r _ hq _ => r.normalized hq
  tends := (complete target).ready.mono fun r _ hq _ hp => (r.valid hq hp).2

public theorem prices [LightBase] : DeckPrice where
  price h := by
    obtain ⟨hq, hp⟩ := ev_and.mp h
    exact ((complete target).bill hq hp).cost
  smooth h := by
    rw [ev_and, ev_and] at h
    exact ((complete target).bill h.1 h.2.1).smooth h.2.2
  strip h := by
    rw [ev_and, ev_and] at h
    exact ((complete target).strip h.1 h.2.1 h.2.2).cost
  strip_smooth h := by
    rw [ev_and, ev_and, ev_and] at h
    exact ((complete target).strip h.1 h.2.1 h.2.2.1).smooth h.2.2.2

public theorem ends : DeckEnd where
  wall := by
    intro _
    have c := complete target
    filter_upwards [c.ready, c.original.wall] with i r hw
    exact fun _ hq he ha p hp hr => (r.wall hq he ha hp hr).trans (hw p hp hr)
  inner := (complete target).ready.mono fun r _ _ he _ _ => r.keeps_inner he

public theorem reference : DeckRef where
  match_pulse h := by
    refine .of_forall fun q _ he ha => ?_
    refine (end_dry (z := pulseOf target) (v := erased target) (w := jacket target)
      he ha).trans ?_
    rw [h]; rfl
  density h := by
    refine (complete target).ready.mono fun r q _ he s hs θ hθ => ?_
    refine (r.density he arena.fill hs hθ).trans ?_
    rw [h]; rfl

public theorem challenges [LightBase] : DeckAD where
  ad {z₀} hz := by
    let c : Challenge := ⟨z₀, hz⟩
    let j : Mission := some c
    refine ⟨⟨j⟩, Option.some_ne_none c, fun q h => ?_⟩
    obtain ⟨hq, he⟩ := ev_and.mp h
    exact ⟨update (exteriorOf j) (jacket j) q, (complete j).close hq he,
      he.mono fun he => endpoint_update
        (z := pulseOf j) (v := erased j) he rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Launch.Shipyard.fleet SmoothBranching.ADS.Launch.Shipyard.decks
  SmoothBranching.ADS.Launch.Shipyard.base SmoothBranching.ADS.Launch.Shipyard.prices
  SmoothBranching.ADS.Launch.Shipyard.ends SmoothBranching.ADS.Launch.Shipyard.reference
  SmoothBranching.ADS.Launch.Shipyard.challenges

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Shipyard
