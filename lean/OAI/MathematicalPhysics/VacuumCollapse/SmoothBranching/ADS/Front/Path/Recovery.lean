module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral

/-!
# Recovery of X

We prove the path recovery estimate `RecoveryAPI.recovery`
in the presence of a phase potential. This is our version
of ADS Xray, Section 6. See also Dials for the form bound,
and for adaptive time resolution to control phase mismatch.

First we recover one spatial band of X from

* the supremum in time of the energy,
* the dual error.

This uses synthesis and our estimates for scalar phase
paths, applied after analysis. The bounds for the error in
the analysis transport identity are most conveniently
stated by testing against good paths, as in Probe.
Recovery on one band gives us global recovery modulo a
very high frequency cutoff. Finally we close the estimates
using the energy bound (itself using only a logarithmic
number of tests against the solution).

## Main results

* `local_rebuild`: recovery after localizing analysis
* `reel_bound`: recovery for one spatial band
* `wheel`: harmonic spectral resolution with finite quadrature
* `recovery_regular`: recovery of X on paths sufficiently regular
* `recovery`, `recoveryThm`: end results
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake
open scoped Real Years.TimePrice

/-! ## A low frequency rake

Here we can just take spectral reading. No potential can match.
-/

section

variable [BaseAPI]

def seats (p : ℝ) : Finset S3.Freq := (finite_slam_le (2^22 * p)).toFinset

def seat (p : ℝ) (j : Fin (seats p).card) : S3.Freq :=
  ((seats p).equivFin.symm j).val

def seatOp (p : ℝ) : MatOp S3.Freq (Fin (seats p).card) :=
  ⟨fun j k => unit (seat p j) k * rakeCut (slam k / p)⟩

def placid (p : ℝ) : Rake where
  n := (seats p).card
  read _ _ := seatOp p
  pos _ _ _ := 1
  freq _ _ _ := 0

variable {p : ℝ} (hp : 0 < p)
include hp

omit [BaseAPI] in
theorem rake_band {k} (h : rakeCut (slam k / p) ≠ 0) :
    slam k ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) := by
  have hb := rakeCut_support h
  rw [Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hb
  constructor <;> linarith only [hp, hb.1, hb.2]

theorem seatGram :
    (seatOp p)† ⊚ seatOp p = MatOp.diag (rakeDiag p) := by
  classical
  ext k l
  rw [MatOp.diag_get, MatOp.mul_get, ← ((finite_rowFin _).hasSum _ _).tsum_eq, tsum_fintype]
  simp only [MatOp.dag_get, MatOp.col_apply, seatOp, unit_apply]
  by_cases h : rakeCut (slam k / p) = 0
  · simp [rakeDiag, h]
  have hk : k ∈ seats p := (Set.Finite.mem_toFinset _).mpr (rake_band hp h).2
  let j := (seats p).equivFin ⟨k,hk⟩
  have hj : seat p j = k := by simp [j, seat]
  rw [Finset.sum_eq_single j]
  · rw [hj]
    by_cases e : k = l
    · subst l; simp [rakeDiag, sq]
    · simp [e, Ne.symm e]
  · intro i _ hi
    have he : k ≠ seat p i :=
      fun e => hi ((seats p).equivFin.symm.injective (Subtype.ext (e.symm.trans hj.symm)))
    simp [he]
  · simp

theorem placid_tight : (placid p).Tight p where
  contDiff _ _ _ := contDiff_const
  gram _ _ := seatGram hp
  support _ _ _ _ h := rake_band hp (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h))

omit hp in
theorem placid_residual [KitPt] (p t) :
    (placid p).residual t = (placid p).matrix t ⊚ sliceH t := by
  have he : (placid p).matrixDeriv t = 0 := by
    ext j k
    rw [MatOp.zero_get]
    simp [matrixDeriv, readDeriv, readFiber, placid]
  rw [Rake.residual, he, MatOp.mul_zero, zero_add]

omit [BaseAPI] in
theorem matrix_neg {r : Rake} (h : r.Tight p) (t) :
    MBd (spat (-1)) 1 (r.matrix t) (2^22 * p) := by
  let f : Arr (S3.Freq × WaveIx) := fun k => if slam k.1 ≤ 2^22 * p then 1 else 0
  have hc : 0 ≤ 2^22 * p := by positivity
  have hm : MBd (spat (-1)) 1 (MatOp.diag f) (2^22 * p) := by
    refine MBd.diag hc (fun k => ?_)
    change 1 * ‖f k‖ ≤ _
    rw [one_mul, spat_apply, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (slam_pos _)]
    by_cases hq : slam k.1 ≤ 2^22 * p
    · simp [f, hq]
    · simp [f, hq, hp.le]
  have he : r.matrix t ⊚ MatOp.diag f = r.matrix t := by
    ext j k
    rw [MatOp.mul_diag_get]
    by_cases hz : (r.matrix t).get j k = 0
    · rw [hz, zero_mul]
    · rw [show f k = 1 from ite_eq_left (h.matrix_support t j k hz).2, mul_one]
  simpa only [he, one_mul] using (h.matrix_mbd t).mul hm

end

section

variable [Request] [Design] [Scene] [BaseAPI]

theorem placid_warp [Kit] [GraphAPI] [Stage] [Harness.Path] [SpatAPI]
    {p : Hy ℝ} (hp : Ev (0 < p)) (hl : p ≲[faint] 1) :
    Warp (placid p) p := by
  have ht := hp.mono placid_tight
  refine Warp.make ht (fun t => ?_)
  have hn : OMB .base (spat (-1)) 1 ((placid p).matrix t) (2^22 * p) :=
    RMB.of_mbd (hp.mono (fun h => matrix_neg h (placid_tight h) t))
  have hm : OMB .base 1 (spat (-1)) (sliceH t) 1 := by
    simpa using (Harness.Path.tension.roll t).omb (-1)
  simp only [placid_residual]
  exact ((hn.mul hm).mono (Budget.base_le _)).trans (by aprice [hl])

theorem placid_part {u : Hy PartVeil} (hu : PartVeil.Basic u) (p : Hy ℝ) :
    Ev (u.rate (placid p) = 0) := by
  filter_upwards [hu.band] with i h
  funext t j
  rw [PartVeil.rate, PartVeil.val, show (placid p).mom t j = 0 from rfl, smul_zero]
  have he (s x) : u.sym s t x 0 = 0 := by
    by_contra hn
    have := (h _ _ _ _ hn).1
    norm_num at this
  rw [he, smul_zero]
  rfl

theorem placid_rate {v : Hy Veil} (hv : Veil.Basic v) (p : Hy ℝ) :
    Ev (v.rate (placid p) = 0) := by
  have h : Ev (∀ u ∈ v, u.rate (placid p) = 0) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => placid_part (hv.pieces u hu) p
  filter_upwards [h] with i h
  funext t j
  rw [Veil.rate_eq, List.sum_eq_zero]
  · rfl
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    rw [h u hu]
    rfl

theorem placid_heard {v : Hy Veil} (hv : Veil.Basic v) (p c R L : Hy ℝ) :
    HeardAt v (placid p) c R L := by
  refine ⟨0, 0, by aprice [], by aprice [], ?_⟩
  filter_upwards [placid_rate hv p] with i h
  rw [h, muted_zero]
  exact Heard.zero ..

theorem placid_matches [Press] [PressAPI] {v : Hy Veil} (hv : Veil.Basic v)
    {p : Hy ℝ} (hp : Ev (0 < p)) (hl : p ≲[faint] 1) {c R : Hy ℝ} (hR : Ev (0 < R)) :
    Matches v (placid p) c R := by
  refine matches_of_parts hv hR (fun u hm t _ => RMB.zero.congr ?_)
  have hu := hv.pieces u hm
  have hc : Ev (2^50 * p < u.p) := by
    price [hp, hl, hu.high, hu.R_pos, hu.R_le, huge.one_strict]
  filter_upwards [hp, hc, placid_part hu p, PressAPI.rules] with i hp hc he hw
  rw [miss_rate_zero (by rw [he, Pi.zero_apply]),
    matrix_zero_piece (placid_tight hp) (fun h => hc.not_ge h.2) hw]

end

/-! ## Bounds for the localized phase input -/

theorem coeff_lp [Period] [TimeAPI]
    {x : Wave} (hx : Fits (full 1) x)
    {p : ℝ} {r : Rake} (h : r.Tight p)
    {c R B} {χ : ℝ → ℂ} (hc : Cut χ c R B) :
    lpNorm (χ • r.coeff x) 2 volume ≤ (B * crest x) * √(2 * R) := by
  refine lp_supp (smul_supp hc.supp_R _) hc.pos.le (fun t => ?_)
  rw [Pi.smul_apply', norm_smul]
  exact mul_le_mul (hc.bound t) (h.coeff_bound (crest_ball hx t)) (norm_nonneg _) hc.nonneg

theorem slot_integral [Press] [Period] [TimeAPI] [UIdx] {x : Wave} (hx : Fits (full 1) x)
    {v : Veil} {r : Rake} {c R C} (hr : 0 < R) (hc : 0 ≤ C)
    (hm : ∀ t ∈ probeSlot c R, MBd 1 1 (v.mismatch v r t) (C / R))
    {f : ℝ → r.Fiber} (hf : Tpath f) :
    (∫ t in probeSlot c R, ‖f t‖ * (‖track v v r x t‖ + edge x t / R)) ≤
      T R f * ((C+1) * crest x) := by
  have hh (t) := add_nonneg (norm_nonneg (track v v r x t)) (div_nonneg (edge_nonneg x t) hr.le)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have he : T R f * ((C+1) * crest x) =
      T R f * ((C / R) * crest x + crest x / R) * R := by field_simp
  have hn := crest_nonneg hx
  have hf₀ := T_nonneg R f
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_).trans
    (mul_le_mul_of_nonneg_left (vol_slot hr.le c) (by positivity))
  intro t ht
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh t))]
  refine mul_le_mul (eval_le_T R hf t) (add_le_add ?_
    (div_le_div_of_nonneg_right (edge_crest hx t) hr.le)) (hh t) hf₀
  rw [norm_track]
  exact ((hm t ht).ap (crest_ball hx t)).wnorm_le

section

variable [Request] [Design] [Scene] [Kit]

theorem xgraph_bound [GraphAPI] {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xgraph opPath 1 x ≲[.base] wnorm (full 1) x := by
  have h : OBall .base (full 1) x (wnorm (full 1) x) :=
    RBall.of_ball (hx.mono fun h => h.self)
  have hl : OBall .base 1 x (wnorm (full 1) x) :=
    RBall.of_ball (hx.mono fun h => h.self.wmono (full.one_le zero_le_one))
  have hp := (path_omb.ap h).norm
  unfold Xgraph
  aprice [hl.norm, hp]

theorem x_bound [GraphAPI] {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    X opPath x ≲[.base] wnorm (full 1) x :=
  (Budget.Bound.of_le (.of_forall (Xr_nonneg ..)) (hx.mono (Xr_le_graph opPath 1))).trans
    (xgraph_bound hx)

variable {p c R : Hy ℝ} {r : Hy Rake}
  {χ : Hy (ℝ → ℂ)} (h : Warp r p) (hc : HasCut χ c R)
include h hc

theorem local_lp [TimeAPI] {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    lpNorm (χ • r.coeff x) 2 volume / √R ≲[faint] crest x := by
  obtain ⟨B, hB, hb⟩ := hc
  have he : Ev (lpNorm (χ • r.coeff x) 2 volume ≤ (B * crest x) * √(2 * R)) := by
    filter_upwards [hx, h.tight, hb] with i hx ht hb using coeff_lp hx ht hb
  refine (Budget.Bound.of_le (.of_forall (div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _)))
    (he.mono (fun h => div_le_div_of_nonneg_right h (Real.sqrt_nonneg R)))).trans ?_
  aprice [hB, hb.mono Cut.pos]

variable [GraphAPI] [TimeAPI] [BaseAPI] [JointAPI]

theorem local_graph (hr : R⁻¹ ≲[coarse] 1)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (hb : OBall coarse (full 1) x 1) :
    Tgraph R (χ • r.coeff x) ≲[coarse] 1 := by
  have he : Ev (0 ≤ crest x ∧ crest x ≤ 4 * wnorm (full 1) x) :=
    hb.fits.mono fun h => ⟨crest_nonneg h, crest_le (edge_full h)⟩
  have hl := local_lp h hc hb.fits
  obtain ⟨B, hB, hs⟩ := hc
  have hd : Ev (lpNorm (deriv χ) 2 volume ≤ B / R * √(2 * R)) :=
    hs.mono fun s => lp_supp s.supp_R.deriv s.pos.le s.deriv
  have hd' : Ev (0 ≤ lpNorm (deriv χ) 2 volume) := .of_forall lpNorm_nonneg
  have ht : Ev (0 ≤ T R χ ∧ T R χ ≤ 2 * B) := hs.mono fun s => ⟨T_nonneg .., s.norm⟩
  have ha := h.analysis_deriv R (hs.mono Cut.path) (hs.mono Cut.supp_one) hx
  have hr' : Ev (0 < R ∧ R ≤ 1) := hs.mono Cut.rad
  unfold Tgraph pathMass
  aprice [he, hl, hB, hd, hd', ht, ha, hr, hr', hb.norm, x_bound hb.fits,
    xgraph_bound hb.fits, Budget.subpow_le_poly 0 m⁻¹]

end

def owed [KitPt] [Period] [Press] [UIdx] (v : Veil) (x : Wave) : ℝ :=
  Xdual opPath (opPath x + v.op x)

theorem owed_nonneg [KitPt] [Period] [Press] [UIdx] (v x) : 0 ≤ owed v x := XdualR_nonneg ..

section

variable [Request] [Design] [Scene] [Kit] [Press] [GraphAPI] [PressAPI]
  [TimeAPI] [BaseAPI] [JointAPI]
  {p c R : Hy ℝ} {r : Hy Rake} {χ : Hy (ℝ → ℂ)} (h : Warp r p) (hc : HasCut χ c R)
  {v : Hy Veil} (hv : Veil.Basic v)
  (hcont : Ev (Continuous (v.rate r))) (hm : Matches v r c R)
  (hr : R⁻¹ ≲[coarse] 1)
  {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (hb : OBall coarse (full 1) x 1)
include h hc hv hcont hm hr hx hb

theorem local_input : PhaseInput v r R c (owed v x + crest x) 0 (χ • r.coeff x) where
  path := by
    obtain ⟨_, -, hs⟩ := h
    obtain ⟨_, -, he⟩ := hc
    filter_upwards [hs, he, hx] with i hs he hx using hs.path he.path hx
  supp :=
    let ⟨_, _, he⟩ := hc
    he.mono fun e => smul_supp e.supp _
  graph := local_graph h hc hr hx hb
  nonneg := hb.fits.mono fun h => ⟨add_nonneg (owed_nonneg ..) (crest_nonneg h), le_rfl⟩
  test f hf := by
    have hz : Ev (Fits 1 (0 : Wave)) := .of_forall Fits.zero
    have hp := probe h hc hv hcont hx hz hf
    simp only [sub_zero, wnorm_zero, mul_zero, add_zero] at hp
    obtain ⟨C, hC, cp, hs⟩ := hm
    obtain ⟨_, -, he⟩ := hc
    have hi : Ev (let I := ∫ t in probeSlot c R, ‖f t‖ * (‖track v v r x t‖ + edge x t / R)
                  0 ≤ I ∧ I ≤ T R f * ((C+1) * crest x)) := by
      filter_upwards [hs, he, cp, hf, hb.fits] with i hs he cp hf hx
      refine ⟨integral_nonneg (fun t => ?_), slot_integral hx he.pos cp hs hf⟩
      exact mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _)
        (div_nonneg (edge_nonneg ..) he.pos.le))
    have ho : Ev (0 ≤ owed v x) := .of_forall (owed_nonneg ..)
    dsimp only at hi
    simp only [zero_div, zero_mul, add_zero]
    unfold owed at ho ⊢
    apply hp.trans
    aprice [hi, hC, ho, hb.fits.mono crest_nonneg]

theorem local_rebuild {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hp : Toneable v r R c L) (k : ℝ) :
    Ev (Fits (full 1) (r.rebuild c (χ • r.coeff x))) ∧
      X opPath (r.rebuild c (χ • r.coeff x)) ≲[faint]
        L ^ 2 * (owed v x + crest x + m ^ k) := by
  have ha := local_input h hc hv hcont hm hr hx hb
  have hs : Ev (PathSupp c 1 (χ • r.coeff x)) :=
    let ⟨_, _, he⟩ := hc
    he.mono fun e => smul_supp e.supp_one _
  have hf : Ev (Fits (full 1) (r.rebuild c (χ • r.coeff x))) := by
    filter_upwards [h.rules, ha.path, hs] with i h a s using h.rebuild_fits a s
  refine ⟨hf, ((Budget.Bound.of_le (.of_forall (Xr_nonneg ..))
    (hf.mono (X_le_Xr opPath R))).trans (h.synthesis R ha.path hs)).trans ?_⟩
  have ht := phase_bound hp ha k
  simp only [mul_zero, Real.sqrt_zero, add_zero] at ht
  have ho : Ev (0 ≤ owed v x) := .of_forall (owed_nonneg ..)
  apply ht.trans
  price [hL, local_lp h hc hb.fits, hb.fits.mono crest_nonneg, ho]

end

/-! ## Resolution of spatial bands -/

/-- The part of x read by a rake at pitch p. -/
def reel (p : ℝ) : Drum := MatOp.diag (fun i => rakeDiag p i.1.2)

theorem reel_ap (p x i) : reel p x i = rakeDiag p i.1.2 * x i := MatOp.diag_ap ..

theorem reel_mbd (p w) : MBd w w (reel p) 1 := by
  apply MBd.diag zero_le_one
  intro i
  rw [one_mul]
  exact mul_le_of_le_one_right (w.pos i).le (norm_rakeDiag ..)

theorem reel_fits {w} {x : Wave} (hx : Fits w x) (p) : Fits w (reel p x) :=
  (reel_mbd p w).maps.ap hx

attribute [irreducible] reel

section
variable [Period] [TimeAPI]

theorem reel_slice (p) {x : Wave} (hx : Fits 1 x) (t k) :
    atTime (reel p x) t k = rakeDiag p k.1 * atTime x t k := by
  have h := LocalTime.const (MatOp.RowFin.diag
    (fun i : S3.Freq × WaveIx => rakeDiag p i.1)) (MatOp.ColFin.diag _)
  rw [fiberOp_diag] at h
  unfold reel
  rw [h.exact_slice (sliceable_of_one hx), MatOp.diag_ap]

def reelNode (p c : ℝ) (χ : ℝ → ℂ) (x : Wave) : Wave :=
  byTime (wrap c χ • atTime (reel p x))

theorem reel_rebuild {p} {r : Rake} (h : r.Tight p)
    {x : Wave} (hx : Fits 1 x) (c χ) :
    reelNode p c χ x = r.rebuild c (χ • r.coeff x) := by
  rw [reelNode, rebuild_apply]
  congr 1
  funext t
  dsimp only
  rw [Pi.smul_apply', Pi.smul_apply', map_smul, wrap]
  change _ = χ (near c t) • r.synth (near c t) (r.coeff x (near c t))
  congr 1
  funext k
  rw [reel_slice _ hx, h.synth_coeff, per_near (atTime_per x)]

theorem reel_sum {s : Finset ℝ} {χ : ℝ → ℝ → ℂ}
    (h : ∀ t, ∑ c ∈ s, wrap c (χ c) t = 1) {x : Wave} (hx : Fits 1 x) (p) :
    ∑ c ∈ s, reelNode p c (χ c) x = reel p x := by
  simp only [reelNode, ← map_sum]
  have he : (∑ c ∈ s, wrap c (χ c) • atTime (reel p x)) = atTime (reel p x) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply', ← Finset.sum_smul, h, one_smul]
  rw [he, byTime_atTime (sliceable_of_one (reel_fits hx p))]

end

variable [Request] [Design] [Scene]
  [Kit] [Stage] [Harness.Path] [GraphAPI]
  [Press] [PressAPI] [SpatAPI] [TimeAPI] [BaseAPI] [JointAPI]
  [RakeData] [RakeBasic] [Yard] [RakeDynamics] [RakePositive] [PocketAPI]
  {v : Hy Veil} (hv : Veil.Basic v) (hs : Veil.Scalar v)
  {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
  {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (hb : OBall coarse (full 1) x 1)
include hv hs hL hl hx hb

theorem reelNode_bound {p c R : Hy ℝ} (ht : Timed v p c R)
    {χ : Hy (ℝ → ℂ)} (hc : HasCut χ c R) (k : ℝ) :
    Ev (Fits (full 1) (reelNode p c χ x)) ∧
      X opPath (reelNode p c χ x) ≲[faint] L ^ 2 * (owed v x + crest x + m ^ k) := by
  obtain ⟨r, hw, hr, hh, hm⟩ : ∃ r : Hy Rake, Warp r p ∧
      Ev (Continuous (v.rate r)) ∧ HeardAt v r c R L ∧ Matches v r c R := by
    by_cases hp : p ≲[faint] 1
    · exact ⟨placid p, placid_warp ht.pos hp,
        (placid_rate hv p).mono (fun e => by rw [e]; exact continuous_const),
        placid_heard hv .., placid_matches hv ht.pos hp ht.pos_R⟩
    have hs' := ht.to_scale (by aprice [hp])
    exact ⟨rake p R c, warp_rake hs' c, cont_rate (RakeBasic.structured hs' c) hv,
      heard hv hL hl hs' c, ht.matches_rake hv hs'⟩
  obtain ⟨hf, ha⟩ := local_rebuild hw hc hv hr hm ht.inv_R hx hb hL
    (hh.toneable hs ht.rad hL) k
  have he : Ev (reelNode p c χ x = r.rebuild c (χ • r.coeff x)) := by
    filter_upwards [hw.tight, hb.fits] with i ht hx using reel_rebuild ht (floor1 hx) c χ
  refine ⟨?_, (Budget.Bound.of_le (.of_forall (Xr_nonneg ..))
    (he.mono (fun e => by rw [e]))).trans ha⟩
  filter_upwards [he, hf] with i e f
  rwa [e]

theorem reel_bound [Sparse] {p : Hy ℝ} (hp : Pitch p) (k : ℝ) :
    X opPath (reel p x) ≲[faint] L ^ 2 * (owed v x + crest x + m ^ k) := by
  obtain ⟨s, rad, χ, h⟩ := dialing hv hp
  let A : Hy ℝ := L ^ 2 * (owed v x + crest x + m ^ k)
  have hA : Ev (0 ≤ A) := by
    have ho : Ev (0 ≤ owed v x) := .of_forall (owed_nonneg ..)
    unfold A; price [hL, ho, hb.fits.mono crest_nonneg]
  have hn (c : Hy ℝ) := reelNode_bound hv hs hL hl hx hb (h.timed c) (h.cut c) k
  have hf : Ev (∀ c, Fits (full 1) (reelNode p c (χ c) x)) :=
    ev_forall.mpr fun c => (hn c).1
  obtain ⟨C, hC, -, he⟩ := uniform_le faint (fun _ => True)
    (fun c => X opPath (reelNode p c (χ c) x)) (fun _ => A)
    (hA.mono fun a _ _ => a) (fun c _ => (hn c).2)
  have ha : Ev (X opPath (reel p x) ≤ s.card * (C * A)) := by
    filter_upwards [h.sum, hb.fits, hf, he] with i hs hx hf he
    rw [← reel_sum hs (floor1 hx), ← nsmul_eq_mul]
    exact (Xr_sum_le opPath 1 (fun c _ => hf c)).trans
      (Finset.sum_le_card_nsmul _ _ _ (fun c _ => he c trivial))
  change _ ≲[faint] A
  refine (Budget.Bound.of_le (.of_forall (Xr_nonneg ..)) ha).trans ?_
  aprice [h.count, hC]

end

section

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake
open scoped Real Years.TimePrice

/-! ## Finite resolution with logarithmic cost

In passing to spatial frequencies up to a large finite
power, we can resolve them simultaneously by a finite
combination of the spectral weights of our rakes. This
is a finite quadrature of integration over a log frequency
window with a little overhang.
-/

private theorem hull_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let F (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → E)) :=
    ∑ i, p.1.weights i • p.2 i
  have he : convexHull ℝ s = ⋃ n : Fin (Module.finrank ℝ E + 2),
      F n.val '' (Set.univ ×ˢ Set.univ.pi fun _ => s) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hr, ha, hp, hw, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      let t : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)) :=
        { weights := Finsupp.equivFunOnFinite.symm (w ∘ e)
          nonneg := fun i => (hp (e i)).le
          total := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            exact (e.sum_comp w).trans hw }
      exact ⟨⟨Fintype.card ι, Nat.lt_succ_of_le (ha.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _)))⟩, (t, z ∘ e),
        ⟨Set.mem_univ _, fun _ _ => hr ⟨_, rfl⟩⟩, (e.sum_comp (fun i => w i • z i)).trans he⟩
    · rintro ⟨n, ⟨t, z⟩, ⟨_, hz⟩, rfl⟩
      exact mem_convexHull_iff_exists_fintype.mpr
        ⟨_, inferInstance, t.weights, z, t.nonneg, t.total_of_fintype,
          fun i => hz i (Set.mem_univ i), rfl⟩
  rw [he]
  exact isCompact_iUnion fun _ =>
    (isCompact_univ.prod (isCompact_univ_pi fun _ => hs)).image (by unfold F; fun_prop)

private theorem quadrature {K : Type} [Fintype K] {F : ℝ → K → ℝ} (hf : Continuous F)
    {a b : ℝ} (h : a < b) :
    ∃ (ι : Type) (_ : Fintype ι) (w t : ι → ℝ), (∀ i, t i ∈ Set.Icc a b) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = b - a ∧
      ∀ k, ∑ i, w i * F (t i) k = ∫ x in Set.Icc a b, F x k := by
  have hi : IntegrableOn F (Set.Icc a b) := hf.continuousOn.integrableOn_Icc
  have hm := (convex_convexHull ℝ (F '' Set.Icc a b)).set_average_mem
    (hull_compact (isCompact_Icc.image hf)).isClosed
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne')
     measure_Icc_lt_top.ne
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => subset_convexHull ℝ _ ⟨x,hx,rfl⟩) hi
  rw [setAverage_eq, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr h.le)] at hm
  obtain ⟨ι, _, w, z, hp, hw, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose t ht hs using hz
  refine ⟨ι, inferInstance, fun i => (b-a) * w i, t, ht,
    fun i => mul_nonneg (sub_nonneg.mpr h.le) (hp i), by rw [← Finset.mul_sum, hw, mul_one],
    fun k => ?_⟩
  have he' : (b-a) • ∑ i, w i • z i = ∫ x in Set.Icc a b, F x := by
    rw [he, smul_inv_smul₀ (sub_ne_zero.mpr h.ne')]
  have hk : (∫ x in Set.Icc a b, F x k) = (∫ x in Set.Icc a b, F x) k :=
    (ContinuousLinearMap.proj (R := ℝ) k).integral_comp_comm hi
  rw [hk, ← he']
  simp only [hs, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def flange : ℝ := Real.log (2^21)

theorem flange_pos : 0 < flange := Real.log_pos (by norm_num)

private def spool (t : ℝ) : ℝ := rakeCut (Real.exp (-t)) ^ 2

private theorem spool_cont : Continuous spool :=
  ((rakeCut_smooth 0).continuous.comp continuous_id'.neg.rexp).pow _

private theorem spool_supp : PathSupp 0 flange spool := by
  intro t ht
  have h : rakeCut (Real.exp (-t)) ≠ 0 := fun e => ht (by simp [spool,e])
  obtain ⟨ha,hb⟩ := rakeCut_support h
  have hl := Real.log_le_log (by positivity) ha
  have hu := Real.log_le_log (by positivity) hb
  rw [one_div, Real.log_inv, Real.log_exp] at hl
  rw [Real.log_exp] at hu
  rw [sub_zero, abs_le, flange]
  constructor <;> linarith

def mass : ℝ := ∫ t, rakeCut (Real.exp (-t)) ^ 2

theorem mass_pos : 0 < mass := by
  change 0 < ∫ t, spool t
  refine integral_pos_of_integrable_nonneg_nonzero spool_cont
    (spool_cont.integrable_of_hasCompactSupport spool_supp.compact)
    (fun t => sq_nonneg _) (x := 0) ?_
  rw [spool, neg_zero, Real.exp_zero, rakeCut_one]
  · norm_num
  · constructor <;> norm_num

private theorem spool_mass {B k} (hk : slam k ≤ B) :
    (∫ t in Set.Icc (-flange) (Real.log B + flange),
      spool (t - Real.log (slam k))) = mass := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (measurePreserving_sub_right volume _).integral_comp
      (MeasurableEquiv.subRight _).measurableEmbedding spool
  · intro t ht
    by_contra hn
    have ha := abs_le.mp (spool_supp _ hn)
    have hb := Real.log_le_log (slam_pos k) hk
    have hc := Real.log_nonneg (one_le_slam k)
    exact ht (by constructor <;> linarith)

private theorem spool_eq (t k) :
    (spool (t - Real.log (slam k)) : ℂ) = rakeDiag (Real.exp t) k := by
  rw [spool, neg_sub, Real.exp_sub, Real.exp_log (slam_pos k), rakeDiag]

def cost (B : ℝ) : ℝ := mass⁻¹ * (Real.log B + 2 * flange)

theorem cost_pos {B : ℝ} (hB : 1 ≤ B) : 0 < cost B :=
  mul_pos (inv_pos.mpr mass_pos) (add_pos_of_nonneg_of_pos (Real.log_nonneg hB)
    (mul_pos zero_lt_two flange_pos))

structure Wheel (B : ℝ) where
  index : Type
  [fin : Fintype index]
  w : index → ℝ
  p : index → ℝ
  range (i) : p i ∈ Set.Ioc 0 (2 ^ 21 * B)
  nonneg (i) : 0 ≤ w i
  sum : ∑ i, w i = cost B
  low (k) (hk : slam k ≤ B) : ∑ i, w i • rakeDiag (p i) k = 1

attribute [instance] Wheel.fin

theorem wheel [BaseAPI] {B} (hB : 1 ≤ B) : Nonempty (Wheel B) := by
  let : Fintype {k // slam k ≤ B} := (finite_slam_le B).fintype
  let F (t : ℝ) (k : {k // slam k ≤ B}) := spool (t - Real.log (slam k.1))
  have hf : Continuous F := continuous_pi (fun _ => spool_cont.comp
    (continuous_id'.sub continuous_const))
  obtain ⟨ι, _, w, t, ht, hp, hw, he⟩ := quadrature hf
    (show -flange < Real.log B + flange by linarith only [flange_pos, Real.log_nonneg hB])
  refine ⟨⟨ι, fun i => mass⁻¹ * w i, fun i => Real.exp (t i), fun i => ⟨Real.exp_pos _, ?_⟩,
    fun i => mul_nonneg (inv_nonneg.mpr mass_pos.le) (hp i), ?_, fun k hk => ?_⟩⟩
  · refine (Real.exp_le_exp.mpr (ht i).2).trans ?_
    rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hB), flange,
      Real.exp_log (by positivity), mul_comm]
  · rw [← Finset.mul_sum, hw, cost]
    ring
  · have hd : ∑ i, w i * spool (t i - Real.log (slam k)) = mass :=
      (he ⟨k,hk⟩).trans (spool_mass hk)
    simp only [← spool_eq, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, mul_assoc, ← Finset.mul_sum, hd,
      inv_mul_cancel₀ mass_pos.ne', Complex.ofReal_one]

namespace Wheel
variable {B : ℝ} (W : Wheel B)

def gather (x : Wave) : Wave :=
  ∑ i, (W.w i : ℂ) • reel (W.p i) x

theorem gather_ap (x j) :
    W.gather x j = (∑ i, W.w i • rakeDiag (W.p i) j.1.2) * x j := by
  simp only [gather, Finset.sum_apply, Pi.smul_apply, reel_ap, smul_eq_mul, Complex.real_smul,
    Finset.sum_mul, mul_assoc]

theorem gather_low (x : Wave) {j} (h : slam j.1.2 ≤ B) : W.gather x j = x j := by
  rw [W.gather_ap, W.low _ h, one_mul]

theorem gather_eq {x : Wave} (hx : Below B x) : W.gather x = x := by
  funext j
  by_cases h : x j = 0
  · rw [W.gather_ap, h, mul_zero]
  · exact W.gather_low x (hx _ h)

theorem gather_ball {x : Wave} {w A} (hx : Ball w x A) :
    Ball w (W.gather x) (cost B * A) := by
  rw [← W.sum, Finset.sum_mul]
  refine Ball.sum (fun i _ => ?_)
  have h := ((reel_mbd (W.p i) w).ap hx).smul (W.w i)
  rwa [Complex.norm_real, Real.norm_of_nonneg (W.nonneg _), one_mul] at h

variable [Period]

theorem tail_norm (hB : 0 < B) {x : Wave} {A} (h : Ball (full 1) (x - W.gather x) A) :
    wnorm 1 (x - W.gather x) ≤ B⁻¹ * A := by
  refine (h.dom_mul (inv_nonneg.mpr hB.le) (fun j => ?_)).wnorm_le
  rw [full_apply, Real.rpow_one]
  rcases le_total (slam j.1.2) B with h | h
  · rw [Pi.sub_apply, W.gather_low x h, sub_self, norm_zero, mul_zero, mul_zero, mul_zero]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show 1 ≤ _ from by
      rw [← div_eq_inv_mul, one_le_div hB]
      exact h.trans (slam_le_lam _)) (norm_nonneg _)

theorem gather_X (D : Drum) {x} (hx : Fits (full 1) x) {Y}
    (h : ∀ p, p ∈ Set.Ioc 0 (2 ^ 21 * B) → X D (reel p x) ≤ Y) :
    X D (W.gather x) ≤ cost B * Y := by
  rw [gather, ← W.sum, Finset.sum_mul]
  refine (Xr_sum_le D 1 (fun i _ => (reel_fits hx _).smul _)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [Xr_smul, Complex.norm_real, Real.norm_of_nonneg (W.nonneg _)]
  exact mul_le_mul_of_nonneg_left (h _ (W.range _)) (W.nonneg _)

end Wheel

theorem reel_estimate [Period] [BaseAPI] {D : Drum} {C} (hD : MBd (full 1) 1 D C)
    {x : Wave} (hx : Fits (full 1) x) {B} (hB : 1 ≤ B) {Y}
    (h : ∀ p, p ∈ Set.Ioc 0 (2 ^ 21 * B) → X D (reel p x) ≤ Y) :
    X D x ≤ cost B * Y + √(B⁻¹ * (1+C)) * ((1 + cost B) * wnorm (full 1) x) := by
  obtain ⟨W⟩ := wheel hB
  let z := x - W.gather x
  let A := (1 + cost B) * wnorm (full 1) x
  have hg := W.gather_ball hx.self
  have hz : Ball (full 1) z A := by
    unfold A; rw [add_mul, one_mul]; exact hx.self.sub hg
  have hl : Ball 1 z A := hz.wmono (full.one_le zero_le_one)
  have ha : 0 ≤ A := (wnorm_nonneg ..).trans hl.wnorm_le
  have hgraph : Xgraph D 1 z ≤ (1+C) * A := by
    rw [Xgraph, pathMass_one, add_mul, one_mul, one_mul]
    exact add_le_add hl.wnorm_le (hD.ap hz).wnorm_le
  calc
    X D x ≤ X D (W.gather x) + X D z := by
      conv_lhs => rw [show x = W.gather x + z by exact (add_sub_cancel ..).symm]
      exact Xr_add_le D 1 hg.fits hz.fits
    _ ≤ cost B * Y + Xatom D 1 z :=
      add_le_add (W.gather_X D hx h) (Xr_le_atom D 1 hz.fits)
    _ ≤ cost B * Y + √(B⁻¹ * (1+C)) * A := by
      rw [Xatom]
      refine add_le_add le_rfl ((Real.sqrt_le_sqrt
        (mul_le_mul (W.tail_norm (zero_lt_one.trans_le hB) hz)
          hgraph (Xgraph_nonneg ..) (by have := zero_le_one.trans hB; positivity))).trans ?_)
      rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq ha]

variable [Request] [Design] [Scene]

theorem cost_faint {B : Hy ℝ} (hB : Ev (1 ≤ B)) (hp : B ≲[coarse] 1) :
    cost B ≲[faint] 1 := by
  obtain ⟨d, hd, h⟩ := huge.bound_poly_iff.mp hp
  have he : Ev (0 ≤ Real.log B ∧ Real.log B ≤ d * Real.log m⁻¹) := by
    filter_upwards [hB, h, huge.pos] with i hb h hm
    rw [abs_one, mul_one] at h
    rw [← Real.log_rpow hm]
    exact ⟨Real.log_nonneg hb, Real.log_le_log (zero_lt_one.trans_le hb)
      ((le_abs_self _).trans h)⟩
  unfold cost
  aprice [he, faint.bound_one.mpr (hd.subpow_ok m⁻¹), huge.log_subpow]

variable [Kit]

theorem reel_recovery [GraphAPI] [BaseAPI] {x : Hy Wave} (hx : OBall coarse (full 1) x 1)
    {Y : Hy ℝ} (hY : Ev (0 ≤ Y))
    (h : ∀ p : Hy ℝ, Pitch p → X opPath (reel p x) ≲[faint] Y)
    (k : ℝ) : X opPath x ≲[faint] Y + m ^ k := by
  let A : Hy ℝ := wnorm (full 1) x
  let B : Hy ℝ := 1 + (A / m ^ k) ^ 2
  have ha : Ev (0 ≤ A) := .of_forall (wnorm_nonneg ..)
  have hb : Ev (1 ≤ B) := .of_forall (le_add_of_nonneg_right (sq_nonneg _))
  have hp : B ≲[coarse] 1 := by
    unfold B A
    price [hx.norm, huge.same_poly]
  have ht : √B⁻¹ * A ≲[faint] m ^ k := by
    unfold B
    price [ha]
  obtain ⟨K, hK, -, hr⟩ := uniform_le faint (fun p => 0 < p ∧ p ≤ 2 ^ 21 * B)
    (fun p => X opPath (reel p x)) (fun _ => Y) (hY.mono fun hy _ _ => hy)
    (fun p he => h p ⟨he.mono (·.1), by aprice [he, hp]⟩)
  let C : Hy ℝ := |bdNorm (full 1) 1 opPath.run|
  have hc : C ≲[faint] 1 := by
    unfold C
    aprice [((RMB.iff.mp path_omb).2), Budget.base_le faint]
  have hc' : Ev (0 ≤ C) := .of_forall (abs_nonneg _)
  have hD : Ev (MBd (full 1) 1 opPath C) :=
    path_omb.maps.mono fun hm => hm.self.mono (le_abs_self _)
  have he : Ev (X opPath x ≤ cost B * (K * Y) + √(B⁻¹ * (1+C)) * ((1 + cost B) * A)) := by
    filter_upwards [hx.fits, hb, hD, hr] with i hx hb hd hr using reel_estimate hd hx hb hr
  refine (Budget.Bound.of_le (.of_forall (Xr_nonneg ..)) he).trans ?_
  price [hY, ht, cost_faint hb hp, hb, hK, hc, hc']

variable [Stage] [Harness.Path] [GraphAPI] [BaseAPI] [TimeAPI] [JointAPI]
  [Press] [PressAPI] {v : Hy Veil} (hv : Veil.Basic v) (hs : Veil.Scalar v)

include hv hs in
theorem perturbed : Ev (Clock (opPath + v.op)) := by
  have hm : Ev (MMaps 1 1 v.op) := by simpa using press_maps hv 0
  filter_upwards [path_clock, hm, PressAPI.selfAdjoint hs, PressAPI.rules] with i h hm hd hw
  refine clock_perturb h hm hd (pend_comm (fun q p hqp => ?_)) (hw.localTime v)
  obtain ⟨_, -, he⟩ := hw.veil_op v hqp
  exact he.sense

variable [SpatAPI] [RakeData] [RakeBasic] [Yard] [RakeDynamics] [RakePositive] [PocketAPI]
  [Sparse]
  {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)

section
include hv hs hL hl

theorem recovery_regular {x : Hy Wave} (hx : Ev (Fits (full 2) x))
    (hb : OBall coarse (full 1) x 1) (k : ℝ) :
    X opPath x ≲[faint] L ^ 4 * (wnorm 1 x + owed v x + m ^ k) := by
  have hc : crest x ^ 2 ≲[faint] wnorm 1 x ^ 2 + X opPath x * owed v x + m ^ (2*k) := by
    simpa only [MatOp.add_ap, owed] using recover_crest path_clock (perturbed hv hs) hb (2*k)
  have ho : Ev (0 ≤ owed v x) := .of_forall (owed_nonneg ..)
  have hw : Ev (0 ≤ wnorm 1 x) := .of_forall (wnorm_nonneg ..)
  have hn : Ev (0 ≤ X opPath x) := .of_forall (Xr_nonneg ..)
  have hY : Ev (0 ≤ L ^ 2 * (owed v x + crest x + m ^ k)) := by
    price [hL, ho, hb.fits.mono crest_nonneg]
  have h := reel_recovery hb hY (fun _ hp => reel_bound hv hs hL hl hx hb hp k) k
  price [hL, hc, h, ho, hw, hn, hb.fits.mono crest_nonneg]

open Filter Topology in
theorem recovery {x : Hy Wave} (hx : OBall coarse (full 1) x 1) (k : ℝ) :
    X opPath x ≲[faint] L ^ 4 * (wnorm 1 x + owed v x + m ^ k) := by
  let y : Hy (Finset (CIdx × WaveIx) → Wave) := fun s => projOp s x
  have hk : Ev (0 ≤ m ^ k) := by price []
  have hp (s : Hy (Finset (CIdx × WaveIx))) : OBall coarse (full 1) (y s) 1 :=
    let ⟨A, ha, hA⟩ := hx
    ⟨A, ha.mono (fun h => Ball.proj h _), hA⟩
  obtain ⟨C, hC, cp, he⟩ := uniform_le faint (fun _ => True) (fun s => X opPath (y s))
    (fun s => L ^ 4 * (wnorm 1 (y s) + owed v (y s) + m ^ k))
    (hk.mono fun h _ _ => mul_nonneg (by positivity) (add_nonneg
      (add_nonneg (wnorm_nonneg ..) (owed_nonneg ..)) h))
    (fun s _ => recovery_regular hv hs hL hl
      (.of_forall ((FinSupp.proj_finset _ _).fits _)) (hp s) k)
  have ha : Ev (X opPath x ≤ C * (L ^ 4 * (wnorm 1 x + owed v x + m ^ k))) := by
    filter_upwards [he, cp, hx.fits, path_clock, perturbed hv hs] with i he hp hx h g
    have ho : Tendsto (fun s => owed v (y s)) atTop (𝓝 (owed v x)) := by
      simpa only [MatOp.add_ap, owed] using
        tendsto_XdualR opPath 1 (hx.tendsto_proj.map g.maps)
    refine le_of_tendsto_of_tendsto' (tendsto_Xr opPath 1 h.maps hx.tendsto_proj)
      ((((ho.const_add _).add_const _).const_mul _).const_mul _) (fun s => (he s trivial).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add ((floor1 hx).self.proj _).wnorm_le le_rfl) le_rfl)
      (by positivity)) hp.le
  refine (Budget.Bound.of_le (.of_forall (Xr_nonneg ..)) ha).trans ?_
  aprice [hC]

end

theorem recoveryThm : RecoveryAPI where
  form_piece := form_piece
  form := form
  recovery {_} hv hs {_} hL hl := recovery hv hs hL hl
  free hx k := by
    have hv : Veil.Basic [] := ⟨by simp only [List.length_nil, Nat.cast_zero]; aprice [],
      Veil.Every.nil _⟩
    have hL : Ev ((1 : ℝ) ≤ 1) := .of_forall le_rfl
    simpa only [one_pow, one_mul, owed, Veil.op_nil, MatOp.zero_ap, add_zero] using
      recovery hv (Veil.Every.nil _) hL (Veil.Every.nil _) hx k

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Path.recoveryThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path
