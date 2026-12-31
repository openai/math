module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Bank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus

/-!
# A spatial Fourier synthesis estimate

On each time slice, project a real scalar field onto one spatial
frequency and take the real part (`piece`). We need:

* Differential identities and approximation in L² (finite subsums).
* Recombination on the slab with smoothly varying coefficients, even
  when the pieces have first been transformed by a change of coordinates.
  No smoothness required of frequency dependence. Estimate by applying
  Sobolev embedding in a variable that parametrizes the coefficients.

For constructing aligned corrections for the negative norm argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Toll.Tactic FilterAll RealArith Ultra.Grow

open Ultra _root_.Filter Topology
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

open Micro MeasureTheory

/-! ## A single slice -/

section

variable {f : V 3 → ℂ}

def scaleSum (s : Finset (Λ 3)) (a : Λ 3 → ℝ) (f : V 3 → ℂ) : V 3 → ℂ :=
  ∑ k ∈ s, (↑(a k) * analyze f k) • osc k

lemma cont_scaleSum (s : Finset (Λ 3)) (a : Λ 3 → ℝ) :
    Continuous (scaleSum s a f) := by
  change Continuous (fun x => scaleSum s a f x)
  simp only [scaleSum, Finset.sum_apply]
  exact continuous_finsetSum _ fun k _ => (continuous_osc k).const_smul _

variable (s : Finset (Λ 3)) (a : Λ 3 → ℝ)

lemma analyze_scaleSum (k : Λ 3) :
    analyze (scaleSum s a f) k = if k ∈ s then (a k : ℂ) * analyze f k else 0 := by
  simp [scaleSum, map_sum, analyze_osc, unit_apply, Finset.sum_apply]

lemma scaleSum_sq (hf : Continuous f) {C : ℝ} (ha : ∀ k ∈ s, ‖a k‖ ≤ C) :
    (∫ x, ‖scaleSum s a f x‖^2 ∂tvol) ≤ C^2 * ∫ x, ‖f x‖^2 ∂tvol := by
  refine hasSum_le ?_ (hasSum_analyze_sq (memLp_tvol (cont_scaleSum s a) _))
    ((hasSum_analyze_sq (memLp_tvol hf _)).mul_left (C^2))
  intro k
  rw [analyze_scaleSum]
  split
  · rename_i hk
    rw [norm_mul, Complex.norm_real, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k hk) _) (sq_nonneg _)
  · simpa using mul_nonneg (sq_nonneg C) (sq_nonneg ‖analyze f k‖)

lemma scaleSum_error (hf : Continuous f) :
    (∫ x, ‖f x - scaleSum s 1 f x‖^2 ∂tvol) =
      (∫ x, ‖f x‖^2 ∂tvol) - ∑ k ∈ s, ‖analyze f k‖^2 := by
  let b (k : Λ 3) := if k ∈ s then ‖analyze f k‖^2 else 0
  have hb : HasSum b (∑ k ∈ s, ‖analyze f k‖^2) := by
    rw [show (∑ k ∈ s, ‖analyze f k‖^2) = ∑ k ∈ s, b k from
      Finset.sum_congr rfl fun k hk => (ite_eq_left hk).symm]
    exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  apply HasSum.unique (hasSum_analyze_sq (memLp_tvol (hf.sub (cont_scaleSum s 1)) _))
  refine ((hasSum_analyze_sq (memLp_tvol hf _)).sub hb).congr_fun fun k => ?_
  rw [map_sub, Pi.sub_apply, analyze_scaleSum]
  by_cases hk : k ∈ s <;> simp [hk, b]

end

/-! ## Spatial projection

Defined as a convolution to make regularity and commutations obvious. -/

def pieceC (k : Λ 3) (f : Fld ℝ) : Fld ℂ :=
  fun x => ∫ y, osc (-k) y * f (x + tx 0 y) ∂tvol

def piece (k : Λ 3) (f : Fld ℝ) : Fld ℝ :=
  fun x => (pieceC k f x).re

def freeze (f : Fld ℝ) (t : ℝ) : V 3 → ℂ := fun y => f (tx t y)

variable {f : Fld ℝ}

lemma cont_freeze (hf : Fine f) (t : ℝ) : Continuous (freeze f t) :=
  Complex.continuous_ofReal.comp (hf.cd.continuous.comp (continuous_const.tx continuous_id))

lemma pieceC_slice (hf : Fine f) (k : Λ 3) (t : ℝ) (z : V 3) :
    pieceC k f (tx t z) = osc k z * analyze (freeze f t) k := by
  have hp : TPer (freeze f t) := by
    intro y j
    have h : tx t (y + grid j) = tx t y + lat j := by
      have hg : lat j = tx 0 (grid j) := congrArg (tx 0) (funext fun i => (grid_apply j i).symm)
      simpa only [add_zero, hg] using tx_add t 0 y (grid j)
    unfold freeze
    rw [h, hf.periodic]
  rw [← hp.analyze_comp_add (integrable_tvol (cont_freeze hf t)),
    analyze_eq (integrable_tvol (f := fun x => freeze f t (x+z)) ((cont_freeze hf t).comp (continuous_id'.add continuous_const)))]
  unfold pieceC freeze
  simp only [← tx_add, add_zero, add_comm z]

def stitch (s : Finset (Λ 3)) (a : Λ 3 → ℝ) (f : Fld ℝ) : Fld ℝ :=
  ∑ k ∈ s, a k • piece k f

lemma stitch_slice (hf : Fine f) (s : Finset (Λ 3)) (a : Λ 3 → ℝ)
    (t : ℝ) (z : V 3) :
    stitch s a f (tx t z) = (scaleSum s a (freeze f t) z).re := by
  simp only [stitch, scaleSum, Finset.sum_apply, Pi.smul_apply, piece,
    pieceC_slice hf, Complex.re_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, mul_comm _ (osc k z), Complex.mul_re (a k),
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

def bin (f : Fld ℝ) (t : ℝ) : ℝ :=
  ∫ z, ‖f (tx t z)‖^2 ∂tvol

lemma bin_complex (f : Fld ℝ) (t : ℝ) :
    bin f t = ∫ z, ‖freeze f t z‖^2 ∂tvol := by
  simp only [freeze, Complex.norm_real, bin]

lemma bin_le_re {g : Fld ℝ} {t : ℝ} {w : V 3 → ℂ} (hc : Continuous w)
    (h : ∀ z, g (tx t z) = (w z).re) :
    bin g t ≤ ∫ z, ‖w z‖^2 ∂tvol := by
  simp only [bin, h]
  exact integral_mono (integrable_tvol ((Complex.continuous_re.comp hc).norm.pow _))
    (integrable_tvol (hc.norm.pow _))
    fun z => pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _

lemma stitch_bin (hf : Fine f) (s : Finset (Λ 3)) (a : Λ 3 → ℝ)
    {C : ℝ} (ha : ∀ k ∈ s, ‖a k‖ ≤ C) (t : ℝ) :
    bin (stitch s a f) t ≤ C^2 * bin f t := by
  rw [bin_complex f]
  exact (bin_le_re (cont_scaleSum _ _) (stitch_slice hf s a t)).trans
    (scaleSum_sq s a (cont_freeze hf t) ha)

lemma stitch_error (hf : Fine f) (s : Finset (Λ 3)) (t : ℝ) :
    bin (f - stitch s 1 f) t ≤
      bin f t - ∑ k ∈ s, ‖analyze (freeze f t) k‖^2 := by
  rw [bin_complex f, ← scaleSum_error s (cont_freeze hf t)]
  exact bin_le_re ((cont_freeze hf t).sub (cont_scaleSum _ _)) fun z => by
    rw [Pi.sub_apply, stitch_slice hf]
    rfl

lemma bin_nonneg (f : Fld ℝ) (t : ℝ) : 0 ≤ bin f t :=
  integral_nonneg fun _ => sq_nonneg _

lemma bin_tendsto (hf : Fine f) (t : ℝ) :
    Tendsto (fun s => bin (f - stitch s 1 f) t) atTop (𝓝 0) := by
  have hd : Tendsto (fun s : Finset (Λ 3) => ∑ k ∈ s, ‖analyze (freeze f t) k‖^2)
      atTop (𝓝 (bin f t)) := by
    rw [bin_complex]
    exact hasSum_analyze_sq (memLp_tvol (cont_freeze hf t) _)
  have h := (tendsto_const_nhds (x := bin f t)).sub hd
  rw [sub_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bin_nonneg ..) (fun s => stitch_error hf s t)

/-! ## Differentiation -/

lemma smooth_pieceC (hf : Fine f) (k : Λ 3) :
    ContDiff ℝ ∞ (pieceC k f) ∧ ∀ i, pd i (pieceC k f) = pieceC k (pd i f) := by
  let W (x : V 4) (y : V 3) := osc (-k) y * f (x + tx 0 y)
  have h : ContDiff ℝ ∞ (fun z : V 4 × V 3 => W z.1 z.2) :=
    ((contDiff_osc (-k)).comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp
      (hf.cd.comp (contDiff_fst.add (contDiff_const.tx contDiff_snd))))
  have tank : Tank (tvol (n := 3)) := .of_cp isCompact_Icc
  refine ⟨tank.cd (f := W) h, fun i => funext fun x => (tank.pd (f := W) h i x).trans ?_⟩
  refine integral_congr_ae (.of_forall fun y => ?_)
  let L := (ContinuousLinearMap.mul ℝ ℂ (osc (-k) y)).comp Complex.ofRealCLM
  exact (L.hasFDerivAt.comp x ((hf.diff (x + tx 0 y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (tx 0 y)))).pd

lemma fine_piece (hf : Fine f) (k : Λ 3) : Fine (piece k f) := by
  refine ⟨Complex.reCLM.contDiff.comp (smooth_pieceC hf k).1, fun x j => ?_⟩
  unfold piece pieceC
  have h (z : V 4) := hf.periodic z j
  simp only [add_right_comm x (lat j), h]

lemma fine_stitch (hf : Fine f) (s : Finset (Λ 3)) (a : Λ 3 → ℝ) :
    Fine (stitch s a f) :=
  Fine.sum fun k _ => (fine_piece hf k).smul _

lemma pd_piece (hf : Fine f) (k : Λ 3) (i : Fin 4) :
    pd i (piece k f) = piece k (pd i f) := by
  have h := smooth_pieceC hf k
  funext x
  exact (pd_clm_comp Complex.reCLM (h.1.differentiable (by simp) x)).trans (by rw [h.2]; rfl)

/-- Spatial gradient of a piece is aligned with its frequency. -/
lemma direction_piece (hf : Fine f) (k : Λ 3) (x : V 4) :
    ∃ r : ℝ, ∀ i : Fin 3, piece k (pd i.succ f) x = freq k i * r := by
  obtain ⟨t,z,rfl⟩ : ∃ t z, tx t z = x := ⟨_,_,tx_sp x⟩
  refine ⟨(Complex.I * osc k z * analyze (freeze f t) k).re, fun i => ?_⟩
  have hd : Differentiable ℝ (osc k) :=
    (contDiff_osc k).differentiable one_ne_zero
  have h := smooth_pieceC hf k
  unfold piece
  rw [← h.2, ← pd_tx_right (h.1.differentiable (by simp) _)]
  simp only [pieceC_slice hf]
  rw [pd_fun_mul (hd _) (differentiableAt_const _), pd_const, mul_zero, add_zero,
    pd_osc, mul_comm Complex.I, mul_assoc _ Complex.I, mul_assoc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ## Estimates on the slab -/

lemma cont_bin (hf : Fine f) : Continuous (bin f) := by
  have h := hf.cd.continuous.comp
    (continuous_fst.tx continuous_snd)
  exact continuous_parametric_integral_of_continuous
    (f := fun t z => ‖f (tx t z)‖^2) (h.norm.pow _) isCompact_Icc

variable [Setup]

section
open Tube.Extensions
variable [UIdx]

lemma quiet_piece (hf : Quiet f) (k : Λ 3) : Quiet (piece k f) := by
  refine ⟨fine_piece hf.toFine k, fun x hx => ?_⟩
  have e (y : V 3) : f (x + tx 0 y) = 0 :=
    hf.still _ (by simpa only [slabTo, Set.mem_ofPred, Pi.add_apply, tx_zero, add_zero] using hx)
  simp only [piece, pieceC, e, Complex.ofReal_zero, mul_zero, integral_zero, Complex.zero_re]

lemma mass_bin (hf : Fine f) (ρ : ℝ) :
    mass ρ f ^ 2 = ∫ t in Set.Icc firstTime topTime, wt ρ t ^ 2 * bin f t := by
  rw [mass_sq, integral_svol]
  · simp only [mul_pow, tx_zero, integral_const_mul]
    rfl
  · exact (((cont_wt _).mul hf.cont.norm).pow 2).integrable_svol

lemma integrable_bin (hf : Fine f) (ρ : ℝ) :
    IntegrableOn (fun t => wt ρ t ^ 2 * bin f t) (Set.Icc firstTime topTime) :=
  ((show Continuous (wt ρ) from
    (continuous_const.mul (continuous_id.sub continuous_const)).rexp).pow 2
    |>.mul (cont_bin hf)).integrableOn_Icc

lemma mass_stitch (hf : Fine f) (ρ : ℝ) (s : Finset (Λ 3)) (a : Λ 3 → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ k ∈ s, ‖a k‖ ≤ C) :
    mass ρ (stitch s a f) ≤ C * mass ρ f := by
  apply le_of_sq_le_sq _ (mul_nonneg hc mass_nonneg)
  have h := fine_stitch hf s a
  rw [mul_pow, mass_bin h, mass_bin hf, ← integral_const_mul]
  refine integral_mono (integrable_bin h ρ)
    ((integrable_bin hf ρ).const_mul _) fun t => ?_
  dsimp only
  rw [mul_left_comm (C^2)]
  exact mul_le_mul_of_nonneg_left (stitch_bin hf s a ha t) (sq_nonneg _)

lemma stitch_tendsto (hf : Fine f) (ρ : ℝ) :
    Tendsto (fun s => mass ρ (f - stitch s 1 f)) atTop (𝓝 0) := by
  have h (s) := hf.sub (fine_stitch hf s 1)
  have h₂ : Tendsto (fun s => mass ρ (f - stitch s 1 f) ^ 2) atTop (𝓝 0) := by
    simp only [mass_bin (h _)]
    rw [← integral_zero (μ := volume.restrict (Set.Icc firstTime topTime)) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun s => (integrable_bin (h s) ρ).aestronglyMeasurable)
      (.of_forall fun s => .of_forall fun t => ?_)
      (integrable_bin hf ρ) (.of_forall fun t => ?_)

    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (bin_nonneg _ _))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (stitch_error hf s t).trans
        (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · simpa only [mul_zero] using (bin_tendsto hf t).const_mul (wt ρ t ^ 2)
  simpa only [Real.sqrt_sq mass_nonneg, Real.sqrt_zero] using h₂.sqrt

end

/-! ## Diagonal estimate -/

section Diagonal
variable [UIdx]

private lemma sq_cell (ρ : ℝ) (f : Fld ℝ) :
    mass ρ f ^ 2 = ∫ x in cell, (wt ρ (x 0) * ‖f x‖)^2 := mass_sq

private lemma volume_bound (hs : Span) : volume.real cell ≤ 1 := by
  simpa only [svol, Measure.real, Measure.restrict_apply_univ] using hs.vol_le

private lemma swap_charge {f : V 4 → V 4 → ℝ} (hc : Continuous (Function.uncurry f))
    {A : ℝ} (ha : 0 ≤ A) (hs : Span)
    (h : ∀ y ∈ slab, (∫ x in cell, f x y) ≤ A) :
    (∫ x in cell, ∫ y in cell, f x y) ≤ A := by
  have hk : IsCompact cell := isCompact_Icc
  rw [integral_integral_swap (by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hk.prod hk))]
  have hg : Continuous (fun y => ∫ x in cell, f x y) :=
    continuous_parametric_integral_of_continuous (f := fun y x => f x y) (hc.comp continuous_swap) hk
  refine (setIntegral_mono_on (hg.continuousOn.integrableOn_compact hk)
    (show IntegrableOn (fun _ => A) cell from continuousOn_const.integrableOn_compact hk)
    hk.measurableSet (fun y hy => h y ⟨hy.1 0,hy.2 0⟩)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_of_le_one_left ha (volume_bound hs)

private lemma diag (k : ℕ) {K A : ℝ} (hs : Span) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (sob : ∀ g : Fld ℝ, Fine g → ∀ x ∈ slab, ‖g x‖ ≤ K * burden k g)
    (Y : V 4 → Fld ℝ) (hf : ∀ x, Fine (Y x))
    (hc : ∀ l, Continuous (fun z : V 4 × V 4 => pds l (Y z.1) z.2))
    (ρ : ℝ) (hm : ∀ l ∈ words k, ∀ y ∈ slab, mass ρ (fun x => pds l (Y x) y) ≤ A) :
    mass ρ (fun x => Y x x) ≤ K * (words k).card * A := by
  let D := words k
  let N : ℝ := D.card
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let d := K^2 * N
  have hd : 0 ≤ d := mul_nonneg (sq_nonneg _) hn
  let w (x : V 4) := wt ρ (x 0)
  have cw : Continuous w :=
    (continuous_const.mul ((continuous_apply 0).sub continuous_const)).rexp
  let fee (l : Word) (x y : V 4) := (w x * ‖pds l (Y x) y‖)^2
  have cf (l) : Continuous (Function.uncurry (fee l)) :=
    ((cw.comp continuous_fst).mul (hc l).norm).pow 2
  let G (l : Word) (x : V 4) := ∫ y in cell, fee l x y
  have cg (l) : Continuous (G l) :=
    continuous_parametric_integral_of_continuous (cf l) isCompact_Icc

  have gx (x : V 4) (hx : x ∈ cell) :
      (w x * ‖Y x x‖)^2 ≤ d * ∑ l ∈ D, G l x := by
    let p (l : Word) := mass 0 (pds l (Y x))
    have e (l : Word) : G l x = w x ^ 2 * p l ^ 2 := by
      simp only [p, G, fee, sq_cell, wt, neg_zero, zero_mul, Real.exp_zero, one_mul,
        mul_pow, integral_const_mul]
    simp only [mul_pow, e, ← Finset.mul_sum]
    rw [mul_left_comm d]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h₁ : ‖Y x x‖ ≤ K * ∑ l ∈ D, p l := sob _ (hf x) x ⟨hx.1 0,hx.2 0⟩
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    rw [mul_pow, show d = K^2 * N from rfl, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => 1) p
  have ig (l : Word) : IntegrableOn (G l) cell :=
    (cg l).integrableOn_Icc
  have credit (l : Word) (hl : l ∈ D) : (∫ x in cell, G l x) ≤ A^2 := by
    refine swap_charge (cf l) (sq_nonneg _) hs fun y hy => ?_
    exact (sq_cell ρ (fun x => pds l (Y x) y)).symm.le.trans
      (pow_le_pow_left₀ mass_nonneg (hm l hl y hy) _)
  have cy : Continuous (fun x => Y x x) := (hc []).comp (continuous_id.prodMk continuous_id)
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hk hn) ha)
  rw [sq_cell]
  have ct : Continuous (fun x => d * ∑ l ∈ D, G l x) :=
    continuous_const.mul (continuous_finsetSum _ fun l _ => cg l)
  refine (setIntegral_mono_on (s := cell) (((cw.mul cy.norm).pow _).integrableOn_Icc)
    ct.integrableOn_Icc measurableSet_Icc gx).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun l _ => ig l)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum credit) hd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  change K^2 * N * (N * A^2) ≤ (K * N * A)^2
  exact le_of_eq (by rarith)

end Diagonal

variable [Ready]

private lemma sob_cell :
    ∃ K : ℝ, 0 ≤ K ∧ Ev (∀ g : Fld ℝ, Fine g →
      ∀ x ∈ slab, ‖g x‖ ≤ K * burden 4 g) :=
  ⟨_, burdenC_nonneg, span.mono fun hs _ hf _ hx => (burden_embed hs hf hx).trans
    (mul_le_mul_of_nonneg_left (burden.mono (by decide)) burdenC_nonneg)⟩

variable {Y : Hy (V 4 → Fld ℝ)} {A : Hy ℝ}

private lemma diag_est
    (hf : Ev (∀ x, Fine (Y x)))
    (hc : Ev (∀ l, Continuous (fun z : V 4 × V 4 => pds l (Y z.1) z.2)))
    (hm : ∀ l : Word, l.length ≤ 4 → ∀ y : Hy (V 4), Ev (y ∈ slab) →
      mass incline (fun x => pds l (Y x) y) ≲ A) :
    mass incline (fun x => Y x x) ≲ A := by
  obtain ⟨K,hk,hs⟩ := sob_cell
  obtain ⟨D,hD,hn,he⟩ := uniform_ceiling (A := A) (B := Budget.base)
    (p := fun z : Word × V 4 => z.1.length ≤ 4 ∧ z.2 ∈ slab)
    (u := fun z => mass incline (fun x => pds z.1 (Y x) z.2)) (by
      intro z hz
      obtain ⟨l,e⟩ := short_word _ (ev_and.mp hz).1
      have hl : l.length ≤ 4 :=
        ev_const.mp (filter_all _ => by rw [← ¡e]; exact (¡hz).1)
      exact Budget.bound_base.mpr
        (.trans (.of_ev_eq (filter_all _ => by rw [¡e])) (hm l hl _ (ev_and.mp hz).2)))

  have hb (c : ℝ) : c * D ≲ A := by ugrow [Budget.bound_base.mp hD]
  refine .trans (.of_le (.of_forall mass_nonneg) ?_) (hb (K * (words 4).card))
  exact filter_all _ => diag 4 ¡span hk ¡hn ¡hs _ ¡hf ¡hc _
    (fun l hl y hy => (¡he) (l,y) ⟨mem_words.mp hl,hy⟩)

/-! ## Recombination -/

/-- `R` can pull back spatial fields, with scalar cutoff. -/
structure Port (R : Hy (Fld ℝ → Fld ℝ)) : Prop where
  quiet : Ev (∀ g, Quiet g → Quiet (R g))
  repr : Ev (∀ x, ∃ z w, ∀ g, R g x = w * g z)
  cost (g : HF ℝ) : Ev (Quiet g) → mass incline (R g) ≲ mass incline g

omit [Ready] in
lemma quiet_stitch [UIdx] (hf : Quiet f) (s : Finset (Λ 3)) (a : Λ 3 → ℝ) :
    Quiet (stitch s a f) :=
  Quiet.sum fun k _ => (quiet_piece hf k).map (L := fun x => a k • x)
    (a k • LinearMap.id (R := ℝ) (M := ℝ)).isLinear

variable {R : Hy (Fld ℝ → Fld ℝ)} {X : HF ℝ}
  {s : Hy (Finset (Λ 3))}

omit [Ready] in
lemma Port.ship (h : Port R) (hf : Bond reserve 0 A X) :
    Bond reserve 0 A (R X) :=
  .reserve_mk (filter_all _ => (¡h.quiet) _ ¡hf.quiet)
    ((h.cost X hf.quiet).trans hf.reserve_bound)

omit [Ready] in
private lemma frozen (h : Port R) (hf : Bond reserve 0 A X)
    (s : Hy (Finset (Λ 3))) (a : Hy (Λ 3 → ℝ))
    (ha : ∀ k : Hy (Λ 3), Ev (k ∈ s) → a k ≲ 1) :
    mass incline (∑ k ∈ s, a k • R (piece k X)) ≲ A := by
  have he : Ev ((∑ k ∈ s, a k • R (piece k X)) = R (stitch s a X)) :=
    h.repr.mono fun hr => by
      funext x
      obtain ⟨z,w,e⟩ := hr x
      simp only [e, stitch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

  have hq : Ev (Quiet (stitch s a X)) := hf.quiet.mono fun hh => quiet_stitch hh _ _
  obtain ⟨D,hD,hn,hc⟩ := uniform_ceiling (A := 1) (B := Budget.base)
    (p := fun k => k ∈ s) (u := fun k => ‖a k‖)
    (fun k hk => Budget.bound_base.mpr (by ugrow [ha k hk]))
  refine .trans (.of_ev_eq (he.mono fun e => by rw [e])) ((h.cost _ hq).trans
    (.trans (.of_le (.of_forall mass_nonneg)
      (filter_all _ => mass_stitch ¡hf.fine _ _ _ ¡hn ¡hc)) ?_))
  have hm : mass incline X ≲ A := hf.reserve_bound
  ugrow [Budget.bound_base.mp hD, hm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Recombine after spatial pullback; coefficient indexed by frequency. -/
def weave (R : Fld ℝ → Fld ℝ) (s : Finset (Λ 3)) (b : Λ 3 → Fld E) (X : Fld ℝ) : Fld E :=
  ∑ k ∈ s, fun x => R (piece k X) x • b k x

private lemma scalar_charge (h : Port R) (hf : Bond reserve 0 A X)
    (b : Hy (Λ 3 → Fld ℝ))
    (hb : ∀ k : Hy (Λ 3), Ev (k ∈ s) → (firm 4).fits (b k)) :
    mass incline (weave R s b X) ≲ A := by
  let p : Hy (Λ 3 → Fld ℝ) := fun k => R (piece k X)
  let Y : Hy (V 4 → Fld ℝ) := fun x => ∑ k ∈ s, p k x • b k
  have hq : Ev (∀ k ∈ s, Fine (b k)) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => (hb k hk).fine
  have he : Ev (∀ l x y, pds l (Y x) y = ∑ k ∈ s, p k x • pds l (b k) y) :=
    hq.mono fun hh l x y => by
      dsimp only [Y]
      rw [pds_sum (fun k hk => ((hh k hk).smul _).low)]
      exact Finset.sum_congr rfl fun k hk =>
        pds_clm_comp (p k x • ContinuousLinearMap.id ℝ ℝ) (hh k hk).low

  have hg : Ev (weave R s b X = fun x => Y x x) := .of_forall (funext fun x => by
    simp only [Y, weave, Finset.sum_apply, Pi.smul_apply, p])
  refine .trans (.of_ev_eq (hg.mono fun e => by rw [e])) (diag_est (Y := Y)
    (hq.mono fun hh _ => Fine.sum fun k hk => (hh k hk).smul _) ?_ ?_)
  · have hp : Ev (∀ k, Continuous (p k)) :=
      filter_all _ => fun k => ((¡h.quiet) _ (quiet_piece ¡hf.quiet k)).toFine.cd.continuous
    filter_upwards [hp,hq,he] with _ hp' hq' he' l
    simp only [he']
    exact continuous_finsetSum _ fun k hk =>
      ((hp' k).comp continuous_fst).smul
        (((hq' k hk).pds l).cd.continuous.comp continuous_snd)
  · intro l hl y hy
    have ha (k : Hy (Λ 3)) (hk : Ev (k ∈ s)) : pds l (b k) y ≲ 1 := by
      have ht := Budget.bound_base.mp ((hb k hk).est l hl hy)
      ugrow [ht]
    refine .trans (.of_ev_eq ?_) (frozen h hf s (fun k => pds l (b k) y) ha)
    exact he.mono fun e => congrArg (mass _) (funext fun x => by
      rw [e, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..)

omit [Ready] in
private lemma via_coords {F : HF E}
    (h : ∀ L : E →ₗ[ℝ] ℝ, Bond reserve 0 A (fun x => L (F x))) :
    Bond reserve 0 A F := by
  let b := Module.finBasis ℝ E
  have h₁ (i) : Bond reserve 0 A (fun x => b.coord i (F x) • b i) :=
    (h (b.coord i)).map (LinearMap.toSpanSingleton ℝ E (b i)).isLinear
  refine (Bond.sum (s := Finset.univ) (a := fun i x => b.coord i (F x) • b i)
    (fun i _ => h₁ i)).congr (.of_forall (funext fun x => ?_))
  rw [Finset.sum_apply]
  exact b.sum_repr _

omit [Ready] [FiniteDimensional ℝ E] in
lemma quiet_weave [UIdx] {R : Fld ℝ → Fld ℝ} (h : ∀ g, Quiet g → Quiet (R g))
    {s : Finset (Λ 3)} {b : Λ 3 → Fld E}
    (hf : Quiet f) (hb : ∀ k ∈ s, Fine (b k)) :
    Quiet (weave R s b f) := by
  exact Quiet.sum fun k hk =>
    (h _ (quiet_piece hf k)).bilin (ContinuousLinearMap.lsmul ℝ ℝ |>.flip) (hb k hk)

/-- Diagonal synthesis estimate on the slab. -/
theorem Port.weave_est (h : Port R) (hf : Bond reserve 0 A X)
    (s : Hy (Finset (Λ 3))) (b : Hy (Λ 3 → Fld E))
    (hb : ∀ k : Hy (Λ 3), Ev (k ∈ s) → (firm 4).fits (b k)) :
    Bond reserve 0 A (weave R s b X) := by
  refine via_coords fun L => ?_
  have hq : Ev (∀ k ∈ s, Fine (b k)) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => (hb k hk).fine
  refine .reserve_mk (filter_all _ =>
    (quiet_weave ¡h.quiet ¡hf.quiet ¡hq).map L.isLinear) ?_
  refine .trans (.of_ev_eq ?_) (scalar_charge (s := s) h hf (fun k y => L (b k y))
    (fun k hk => (hb k hk).lin L))
  exact .of_forall (congrArg (mass _) (funext fun x => by
    simp only [weave, Finset.sum_apply, map_sum, map_smul]))

/-! ## Tuning lemma

We want to solve a symbol equation for a scalar source differentiated
in the `i`th direction, modulo controlled L² error. In a suitable
spacetime chart, the time derivative of the source is controlled; the
spatial gradients can be large. `R` transplants fields from the chart.
The direction matrix `d` expresses physical derivatives in terms of
chart derivatives on the transplant zone.

For each spatial frequency suppose we can strike the target exactly
at symbol level, with a field `b` uniformly smooth in physical
coordinates, supported in that zone.

We don't require any continuity as a function of direction. The
solution is just a finite sum `weave`; indeed, transplant the spatial
frequency pieces of the source, making a sufficiently small L²
truncation error even for their spatial derivatives. Modulo errors
from the time derivative and the derivatives of `b`, we can work
piece by piece and are then in the exact-solve situation.
-/

attribute [local toll_rule] bi_eval

abbrev DirMatrix := Fin 4 → Fin 4 → Fld ℝ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section
omit [Ready] [Setup]

def moved (R : Fld ℝ → Fld ℝ) (d : DirMatrix) (i : Fin 4) (f : Fld ℝ) : Fld ℝ :=
  ∑ j : Fin 4, fun x => d i j x * R (pd j f) x

def pull (d : DirMatrix) (x : V 4) (ξ : V 3) (i : Fin 4) : ℝ :=
  ∑ j : Fin 3, d i j.succ x * ξ j

abbrev Detector (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Fin 4 → E) →L[ℝ] F

/-- Spatial-gradient part of a derivative of `weave`. -/
private def high
    (R : Fld ℝ → Fld ℝ) (d : DirMatrix) (s : Finset (Λ 3))
    (b : Λ 3 → Fld E) (X : Fld ℝ) (i : Fin 4) : Fld E :=
  ∑ j : Fin 3, fun x => d i j.succ x • weave R s b (pd j.succ X) x

/-- Remaining part. -/
private def low
    (R : Fld ℝ → Fld ℝ) (d : DirMatrix) (s : Finset (Λ 3))
    (b : Λ 3 → Fld E) (X : Fld ℝ) (i : Fin 4) : Fld E :=
  weave R s (fun k => pd i (b k)) X +
  fun x => d i 0 x • weave R s b (pd 0 X) x

/-- Truncated spatial-gradient part of `moved`. -/
private def aim
    (R : Fld ℝ → Fld ℝ) (d : DirMatrix) (s : Finset (Λ 3))
    (X : Fld ℝ) (i : Fin 4) : Fld ℝ :=
  ∑ j : Fin 3, fun x => d i j.succ x * R (stitch s 1 (pd j.succ X)) x

end

section
omit [Ready]

variable [UIdx] {R : Fld ℝ → Fld ℝ} {d : DirMatrix} {s : Finset (Λ 3)}
    {b : Λ 3 → Fld E} {X : Fld ℝ}

private lemma pd_weave (hf : Quiet X)
    (hq : ∀ g, Quiet g → Quiet (R g)) (hb : ∀ k ∈ s, Fine (b k))
    (i : Fin 4) (x : V 4)
    (hd : ∀ k ∈ s, b k x ≠ 0 →
      ∀ g, Quiet g → pd i (R g) x = moved R d i g x) :
    pd i (weave R s b X) x = low R d s b X i x + high R d s b X i x := by
  have hr (k) : Fine (R (piece k X)) := (hq _ (quiet_piece hf k)).toFine
  simp only [low, high, weave, Finset.sum_apply, Pi.add_apply, Finset.smul_sum]
  rw [pd_sum (fun k hk => ((hr k).bi biSMul (hb k hk)).diff _),
    Finset.sum_comm (s := Finset.univ) (t := s),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(hr k).pdBi (hb k hk) biSMul, Pi.add_apply]
  by_cases hz : b k x = 0
  · simp only [hz, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [hd k hk hz _ (quiet_piece hf _)]
  simp only [moved, pd_piece hf.toFine, Finset.sum_apply, Finset.sum_smul, mul_smul]
  rw [Fin.sum_univ_succ, add_comm (_+_), add_assoc]

omit [Setup] [UIdx] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma hit (hf : Fine X) (i : Fin 4) (x : V 4)
    (M : Detector E F) (g : F)
    (hr : ∃ z w, ∀ f, R f x = w * f z)
    (symb : ∀ k ∈ s,
      M (fun j => pull d x (freq k) j • b k x) = pull d x (freq k) i • g) :
    M (fun j => high R d s b X j x) = aim R d s X i x • g := by
  obtain ⟨z,w,e⟩ := hr
  choose r er using fun k => direction_piece hf k z
  have he (j) :
      high R d s b X j x =
        ∑ k ∈ s, (w*r k) • pull d x (freq k) j • b k x := by
    simp only [high, weave, Finset.sum_apply, e, er, Finset.smul_sum,
      pull, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [smul_smul]
    congr 1
    rarith
  have he' :
      (fun j => high R d s b X j x) =
        ∑ k ∈ s, (w*r k) • (fun j => pull d x (freq k) j • b k x) := by
    funext j
    simp only [he, Finset.sum_apply, Pi.smul_apply]
  have ha :
      aim R d s X i x = ∑ k ∈ s, w*r k * pull d x (freq k) i := by
    simp only [aim, Finset.sum_apply, e, stitch, Pi.one_apply, one_smul, er,
      Finset.mul_sum, pull]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rarith
  rw [he', map_sum, ha, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k hk => by rw [map_smul, symb k hk, ← mul_smul]

end

omit [Ready] in
private lemma cutoff (hp : Ev (0 < A)) (hq : Ev (Quiet X)) :
    ∃ s : Hy (Finset (Λ 3)), ∀ i,
      Bond reserve 0 A (pd i X - stitch s 1 (pd i X)) := by
  have h : Ev (∃ s, ∀ i, mass incline (pd i X - stitch s 1 (pd i X)) ≤ A) := by
    filter_upwards [hp, hq] with _ hp' hq'
    exact (eventually_all.mpr fun i => (stitch_tendsto (hq'.pd i).toFine incline).eventually
      (ge_mem_nhds hp')).exists
  obtain ⟨s,he⟩ := ev_exists.mp h
  exact ⟨s, fun i => .reserve_mk
    (hq.mono fun hf => (hf.pd i).sub (quiet_stitch (hf.pd i) ..))
    (.of_le (.of_forall mass_nonneg) (he.mono fun hh => hh i))⟩

variable {d : Hy DirMatrix} [SlabAPI]

private lemma moved_tail (h : Port R) (i : Fin 4)
    (hd : ∀ j, (firm 0).fits (d i j))
    (ht : Bond reserve 0 A (pd 0 X))
    (hs : ∀ j, Bond reserve 0 A (pd j X - stitch s 1 (pd j X))) :
    Bond reserve 0 A (moved R d i X - aim R d s X i) := by
  have hc : Bond reserve 0 A (fun x => d i 0 x * R (pd 0 X) x) := by
    tollq [hd 0, h.ship ht]
  let diff : Hy (Fin 4 → Fld ℝ) :=
    fun j x => d i j x * R (pd j X - stitch s 1 (pd j X)) x
  have hj (j : Fin 4) : Bond reserve 0 A (diff j) := by
    unfold diff
    tollq [hd j, h.ship (hs j)]
  refine (hc.add (Bond.sum (s := Finset.univ)
    (a := fun j : Fin 3 => diff j.succ) (fun _ _ => hj _))).congr (h.repr.mono fun hh => ?_)
  funext x
  obtain ⟨z,w,e⟩ := hh x
  unfold diff moved aim
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, e, mul_sub]
  rw [Finset.sum_sub_distrib, ← add_sub_assoc]
  rw [Fin.sum_univ_succ (fun j => d i j x * (w * pd j X z))]

theorem tune (R : Hy (Fld ℝ → Fld ℝ)) (h : Port R)
    (d : Hy DirMatrix) (hd : ∀ i j, (firm 0).fits (d i j))
    (M : HF (Detector E F)) (hm : (firm 0).fits M)
    (g : HF F) (hg : (firm 0).fits g)
    (i : Fin 4)
    (b : Hy (Λ 3 → Fld E)) (hb : ∀ k : Hy (Λ 3), (firm 5).fits (b k))
    (chain : Ev (∀ x ∈ slab, ∀ k, b k x ≠ 0 → ∀ j f, Quiet f →
      pd j (R f) x = moved R d j f x))
    (symb : Ev (∀ x ∈ slab, ∀ k,
      M x (fun j => pull d x (freq k) j • b k x) = pull d x (freq k) i • g x))
    {D : Hy ℝ} (hp : Ev (0 < A)) (hle : A ≲ D)
    (hf : Bond reserve 0 (reserve.scale * A) X)
    (ht : Bond reserve 0 A (pd 0 X))
    (hn : ∀ j, Bond reserve 0 D (pd j X)) :
    ∃ a : HF E,
      Bond reserve 0 (reserve.scale * A) a ∧
      (∀ j, Bond reserve 0 D (pd j a)) ∧
      Bond reserve 0 A (fun x =>
        M x (CEFE.parts a x) - moved R d i X x • g x) := by
  obtain ⟨s,hs⟩ := cutoff hp hf.quiet
  let a : HF E := weave R s b X
  have hq : Ev (∀ k, Fine (b k)) := ev_forall.mpr fun k => (hb k).fine
  have cb (k : Hy (Λ 3)) (_ : Ev (k ∈ s)) : (firm 4).fits (b k) :=
    mint_relax (.refl _) (Nat.le_succ _) (hb k)
  have ha : Bond reserve 0 (reserve.scale * A) a := h.weave_est hf s b cb

  have hl (j : Fin 4) : Bond reserve 0 A (low R d s b X j) := by
    unfold low
    refine .add (h.weave_est hf.spend s (fun k => pd j (b k))
      (fun k _ => mint_pd j (show 4 < 5 from Nat.lt_succ_self _) (hb k))) ?_
    tollq [hd j 0, h.weave_est ht s b cb]
  have hh (j : Fin 4) : Bond reserve 0 D (high R d s b X j) := by
    unfold high
    refine Bond.sum (a := fun l : Fin 3 => fun x =>
      d j l.succ x • weave R s b (pd l.succ X) x) fun l _ => ?_
    tollq [hd j l.succ, h.weave_est (hn l.succ) s b cb]
  have he : Ev (∀ x ∈ slab, ∀ j, pd j a x =
      low R d s b X j x + high R d s b X j x) :=
    filter_all _ => fun x hx j => pd_weave ¡hf.quiet ¡h.quiet
      (fun k _ => (¡hq) k) j x (fun k _ hk => (¡chain) x hx k hk j)

  have da (j) : Bond reserve 0 D (pd j a) :=
    (((hl j).relax (Budget.bound_base.mpr hle)).add (hh j)).eqOn
      (ha.quiet.mono (fun h' => h'.pd j))
      (he.mono fun e x hx => (e x hx j).symm)
  have hard : Bond reserve 0 D (moved R d i X) := by
    unfold moved
    refine Bond.sum (a := fun j x => d i j x * R (pd j X) x) fun j _ => ?_
    tollq [hd i j, h.ship (hn j)]
  have ca : Bond reserve 0 D (CEFE.parts a) := Bond.pi (a := fun j => pd j a) da
  have crude : Bond reserve 0 D (fun x => M x (CEFE.parts a x) - moved R d i X x • g x) := by
    tollq [hm, ca, hard, hg]

  have paid : Bond reserve 0 A
      (fun x => M x (fun j => low R d s b X j x) -
        (moved R d i X - aim R d s X i) x • g x) := by
    tollq [hm, Bond.pi (a := low R d s b X) hl, moved_tail h i (hd i) ht hs, hg]

  refine ⟨a, ha, da, paid.eqOn crude.quiet ?_⟩
  filter_upwards [he, hf.fine, h.repr, symb] with _ e hf' hr hs'
  intro x hx
  have ex : CEFE.parts a x =
      (fun j => low R d s b X j x) + fun j => high R d s b X j x :=
    funext (e x hx)
  beta_reduce
  rw [ex, map_add, hit hf' i x (M x) (g x) (hr x) (fun k _ => hs' x hx k),
    Pi.sub_apply, sub_smul, sub_sub_eq_add_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
