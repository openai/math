module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Smooth dependence for a two-sided recurrence

Unknowns are bounded sequences in boxes `K i` (`i : ℤ`); the update for one row
may use the three current values (there and on the two neighboring rows).
We assume contraction in sup norms weighted by `w i = τ ^ i.natAbs`
(i.e., unit ball given by `‖x i‖ ≤ w i`), also with weights `(w i)^d` for control of
order `d` derivatives.

We solve by Picard iteration. For smooth convergence of the solution
(`tends_solve`), it suffices to have smooth convergence of each row update,
and uniform bounds with one spare derivative. We propagate bounds on
the jets of all iterates by induction on order, then interpolate.

Used in the bridge chart construction, for the graph transforms around
the saddle-node (manuscript Hb3).

First half: the abstract result (`Stencil`). Second half: quantitative
estimates and solution theory for the stencil used in Hb3.1 (`Make`).
For its inputs (from dynamics), outputs (center and wing orbits),
and comparison with the manuscript's construction see `Hb.Flight`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Filter Set
open scoped ContDiff Topology

section
namespace Stencil

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

@[expose] public section

structure Frame (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] where
  K : ℤ → Set S
  closed i : IsClosed (K i)
  convex i : Convex ℝ (K i)
  zero i : 0 ∈ K i
  R : ℝ
  bound {i x} : x ∈ K i → ‖x‖ ≤ R
  τ : ℝ
  τ_ge : 1 ≤ τ
  κ : ℝ
  κ_nn : 0 ≤ κ
  κ_lt : κ < 1

abbrev Tray (S : Type*) := S × S × S

abbrev Update (S : Type*) := ℤ → Tray S → S

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
def tray (x : ℤ → S) (i : ℤ) : Tray S := (x (i - 1), x i, x (i + 1))

namespace Frame
variable (p : Frame S)

def w (i : ℤ) : ℝ := p.τ ^ i.natAbs

lemma w_ge (i : ℤ) : 1 ≤ p.w i := one_le_pow₀ p.τ_ge
lemma w_pos (i : ℤ) : 0 < p.w i := zero_lt_one.trans_le (p.w_ge i)

lemma w_sub_le (i : ℤ) : p.w (i - 1) ≤ p.τ * p.w i := by
  rw [w, w, ← pow_succ']
  exact pow_le_pow_right₀ p.τ_ge (by omega)

lemma w_add_le (i : ℤ) : p.w (i + 1) ≤ p.τ * p.w i := by
  rw [w, w, ← pow_succ']
  exact pow_le_pow_right₀ p.τ_ge (by omega)

lemma R_nn : 0 ≤ p.R := (norm_nonneg _).trans (p.bound (p.zero 0))

def domain (i : ℤ) : Set (Tray S) :=
  p.K (i - 1) ×ˢ p.K i ×ˢ p.K (i + 1)

lemma domain_convex (i : ℤ) : Convex ℝ (p.domain i) :=
  (p.convex _).prod ((p.convex _).prod (p.convex _))

lemma tray_mem {x : ℤ → S} (hx : ∀ i, x i ∈ p.K i) (i : ℤ) :
    tray x i ∈ p.domain i :=
  ⟨hx _, hx _, hx _⟩

def Fits (d : ℕ) (C : ℝ) (i : ℤ) (v : Tray S) : Prop :=
  ‖v.1‖ ≤ C * p.w (i - 1) ^ d ∧
  ‖v.2.1‖ ≤ C * p.w i ^ d ∧
  ‖v.2.2‖ ≤ C * p.w (i + 1) ^ d

end Frame

/-- Hypotheses for solvability, including contraction bounds for controlling
derivatives up to order `k + 1`. -/
structure Good (p : Frame S) (k : ℕ) (U : Update S) : Prop where
  maps i : MapsTo (U i) (p.domain i) (p.K i)
  diff i : ∀ x ∈ p.domain i, DifferentiableAt ℝ (U i) x
  contracts {d} : 0 < d → d ≤ k + 1 → ∀ {C : ℝ}, 0 ≤ C →
    ∀ {i x}, x ∈ p.domain i → ∀ {v}, p.Fits d C i v →
      ‖fderiv ℝ (U i) x v‖ ≤ p.κ * (C * p.w i ^ d)

omit [NormedSpace ℝ S] in
def picard (U : Update S) : ℕ → ℤ → S
  | 0 => fun _ => 0
  | n+1 => fun i => U i (tray (picard U n) i)

structure Solves (p : Frame S) (U : Update S) (x : ℤ → S) : Prop where
  mem i : x i ∈ p.K i
  eqn i : U i (tray x i) = x i

end

public def solve (U : Update S) (i : ℤ) : S :=
  limUnder atTop (fun n => picard U n i)

/-! ## Picard convergence -/

variable {p : Frame S} {k : ℕ} {U : Update S} {i : ℤ}

namespace Good

public lemma lip (h : Good p k U) {C : ℝ} (hC : 0 ≤ C) {x y : ℤ → S}
    (hx : ∀ i, x i ∈ p.K i) (hy : ∀ i, y i ∈ p.K i)
    (hb : ∀ i, dist (x i) (y i) ≤ C * p.w i) (i : ℤ) :
    dist (U i (tray x i)) (U i (tray y i)) ≤ (p.κ * C) * p.w i := by
  let v := tray x i - tray y i
  have hv : p.Fits 1 C i v := by
    simp only [Frame.Fits, pow_one]
    simp only [dist_eq_norm] at hb
    exact ⟨hb _, hb _, hb _⟩
  let g : ℝ → Tray S := AffineMap.lineMap (tray y i) (tray x i)
  have hg : MapsTo g (Icc 0 1) (p.domain i) :=
    (p.domain_convex i).mapsTo_lineMap (p.tray_mem hy i) (p.tray_mem hx i)
  have hd : ∀ t ∈ Icc 0 1,
      HasDerivWithinAt (U i ∘ g) (fderiv ℝ (U i) (g t) v) (Icc 0 1) t :=
    fun t ht => ((h.diff i _ (hg ht)).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap).hasDerivWithinAt
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (fun _ ht =>
    h.contracts Nat.one_pos (Nat.succ_pos k) hC (hg (Ico_subset_Icc_self ht)) hv)
  simpa [g, dist_eq_norm, mul_assoc] using this

public lemma mem (h : Good p k U) (n : ℕ) : ∀ i, picard U n i ∈ p.K i := by
  induction n with
  | zero => exact p.zero
  | succ n ih => exact fun i => h.maps i (p.tray_mem ih i)

private lemma compare (h : Good p k U) {y : ℕ → ℤ → S}
    (hy : ∀ n i, y n i ∈ p.K i) (he : ∀ n i, U i (tray (y n) i) = y (n+1) i) (n : ℕ) :
    ∀ i, dist (picard U n i) (y n i) ≤ p.κ ^ n * p.R * p.w i := by
  induction n with
  | zero =>
    intro i
    rw [picard, dist_zero_left, pow_zero, one_mul]
    exact (p.bound (hy _ _)).trans (le_mul_of_one_le_right p.R_nn (p.w_ge i))
  | succ n ih =>
    intro i
    rw [picard, ← he, pow_succ', mul_assoc p.κ]
    exact h.lip (mul_nonneg (pow_nonneg p.κ_nn _) p.R_nn) (h.mem n) (hy n) ih i

private lemma decay (p : Frame S) (i : ℤ) :
    Tendsto (fun n : ℕ => p.κ ^ n * p.R * p.w i) atTop (𝓝 0) := by
  simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    p.κ_nn p.κ_lt).mul_const p.R).mul_const (p.w i)

public lemma tendsto [CompleteSpace S] (h : Good p k U) (i : ℤ) :
    Tendsto (fun n => picard U n i) atTop (𝓝 (solve U i)) := by
  suffices CauchySeq (fun n => picard U n i) from Cauchy.le_nhds_lim this
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨n, hn⟩ := ((decay p i).eventually (gt_mem_nhds he)).exists
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [dist_comm]
  exact (h.compare (y := fun n => picard U (d + n)) (fun n => h.mem _)
    (fun _ _ => rfl) n i).trans_lt hn

public lemma solves [CompleteSpace S] (h : Good p k U) :
    Solves p U (solve U) := by
  have hm i := (p.closed i).mem_of_tendsto (h.tendsto i) (.of_forall fun n => h.mem n i)
  refine ⟨hm, fun i => ?_⟩
  have ht : Tendsto (fun n => tray (picard U n) i) atTop (𝓝 (tray (solve U) i)) :=
    (h.tendsto _).prodMk_nhds ((h.tendsto _).prodMk_nhds (h.tendsto _))
  exact tendsto_nhds_unique
    (((h.diff _ _ (p.tray_mem hm i)).continuousAt.tendsto).comp ht)
    ((h.tendsto i).comp (tendsto_add_atTop_nat 1))

public lemma error (h : Good p k U) {x} (hx : Solves p U x) (n : ℕ) (i : ℤ) :
    dist (picard U n i) (x i) ≤ p.κ ^ n * p.R * p.w i :=
  h.compare (fun _ => hx.mem) (fun _ => hx.eqn) n i

public lemma unique (h : Good p k U) {x} (hx : Solves p U x) : solve U = x := by
  funext i
  have : Tendsto (fun n => picard U n i) atTop (𝓝 (x i)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => h.error hx n i) (decay p i))
  exact this.limUnder_eq

end Good

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Chain rule estimate with linear part separated

We estimate the d-th derivative of a composition after splitting off
the term `Dg ∘ (D^d f)`. For this we apply Faà di Bruno with outer function
g minus its linearization, whose first derivative vanishes (at the
relevant point). Then single-block partitions give zero; in the remaining
terms only derivatives of f of order < d occur.
-/

variable {d : ℕ} {x : E}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma sum_size (c : OrderedFinpartition d) :
    ∑ j, c.partSize j = d := by
  simpa using Fintype.card_congr c.equivSigma

private lemma size_lt (c : OrderedFinpartition d) (hc : 1 < c.length) (j : Fin c.length) :
    c.partSize j < d := by
  have h : 0 < ∑ k ∈ Finset.univ.erase j, c.partSize k := by
    refine Finset.sum_pos (fun k _ => c.partSize_pos k) (Finset.card_pos.mp ?_)
    simpa [Finset.card_erase_of_mem] using Nat.sub_pos_of_lt hc
  calc
    _ < c.partSize j + ∑ k ∈ Finset.univ.erase j, c.partSize k := lt_add_of_pos_right _ h
    _ = d := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), sum_size]

private def count (d : ℕ) : ℝ := Fintype.card (OrderedFinpartition d)

private lemma vanishes (hd : 1 < d) (L : E →L[ℝ] F) :
    iteratedFDeriv ℝ d L x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp [L.fderiv, iteratedFDeriv_const_of_ne (show d ≠ 0 by omega)]
  rfl

private lemma comp_flat {f : E → F} {g : F → S} {M B : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hg : ContDiffAt ℝ d g (f x)) (hf : ContDiffAt ℝ d f x)
    (hflat : fderiv ℝ g (f x) = 0)
    (hg' : ∀ j, 1 < j → j ≤ d → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ M)
    (hf' : ∀ j, 0 < j → j < d → ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ d (g ∘ f) x‖ ≤ count d * (M * B ^ d) := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (M * B ^ d) ?_).trans ?_
  · intro c _
    refine (c.norm_compAlongOrderedFinpartition_le ..).trans ?_
    change ‖iteratedFDeriv ℝ c.length g (f x)‖ *
      ∏ j, ‖iteratedFDeriv ℝ (c.partSize j) f x‖ ≤ M * B ^ d
    rcases (show 1 ≤ c.length from c.length_pos hd).eq_or_lt with h | h
    · have h' : ‖iteratedFDeriv ℝ c.length g (f x)‖ = 0 := by
        rw [← h, norm_iteratedFDeriv_one, hflat, norm_zero]
      rw [h', zero_mul]; positivity
    · refine mul_le_mul (hg' _ h c.length_le) ?_ (by positivity) hM
      calc
        _ ≤ ∏ j, B ^ c.partSize j :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => hf' _ (c.partSize_pos j) (size_lt c h j))
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_size]
  · exact le_of_eq (by rw [nsmul_eq_mul]; rfl)

private lemma comp_le {f : E → F} {g : F → S} {M B : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hg : ContDiffAt ℝ d g (f x)) (hf : ContDiffAt ℝ d f x)
    (hg' : jnorm d g (f x) ≤ M)
    (hf' : ∀ j, 0 < j → j < d → ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ d (g ∘ f) x‖ ≤
      ‖(fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ d f x)‖
      + count d * (M * B ^ d) := by
  let L := fderiv ℝ g (f x)
  have hv : ‖iteratedFDeriv ℝ d ((g - ⇑L) ∘ f) x‖ ≤ count d * (M * B ^ d) := by
    refine comp_flat hd hM hB (hg.sub L.contDiff.contDiffAt) hf ?_ ?_ hf'
    · have h : (d : ℕ∞ω) ≠ 0 := by exact_mod_cast hd.ne'
      rw [fderiv_sub (hg.differentiableAt h) L.differentiableAt, L.fderiv, sub_self]
    · intro j hj hjd
      rw [iteratedFDeriv_sub_apply (hg.of_le (Nat.cast_le.mpr hjd)) L.contDiff.contDiffAt,
        vanishes hj, sub_zero]
      exact jnorm_le_iff.mp hg' j hjd
  change ‖iteratedFDeriv ℝ d (g ∘ f - L ∘ f) x‖ ≤ _ at hv
  rw [iteratedFDeriv_sub_apply (hg.comp x hf) (L.contDiff.contDiffAt.comp x hf),
    L.iteratedFDeriv_comp_left hf le_rfl] at hv
  rw [norm_sub_rev] at hv
  exact (norm_le_norm_add_norm_sub ..).trans (add_le_add le_rfl hv)

private lemma id_bound (hd : 0 < d) : ‖iteratedFDeriv ℝ d id x‖ ≤ 1 := by
  rcases (show 1 ≤ d from hd).eq_or_lt with rfl | h
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · rw [show iteratedFDeriv ℝ d id x = 0 from vanishes h (ContinuousLinearMap.id ℝ E)]
    simp

end

/-! ## Jet bounds

We have to bound derivatives of a composition as above:
* outer: update for row i (depends jointly on parameter and states);
* inner: parameter paired with Picard at the three indices.

For derivative d assume bounds by `B * (w i)^j` at lower orders j
and by `C * (w i)^d` at order d on each row. The single-block (linear)
term is at most `κ C * (w i)^d` plus the direct effect of the parameter
(for d=1). The rest is at most `cost(B) * (w i)^d` by the chain rule
estimate: products of weights respect total order (neighbors cost a factor
at most τ per power). Hence sufficiently large C works (`advance`).
-/

@[expose] public def joint (f : E → Update S) (i : ℤ) (z : E × Tray S) : S :=
  f z.1 i z.2

/-- Pointwise bounds for a family of updates. -/
public structure Bounds (p : Frame S) (k : ℕ) (M : ℝ) (f : E → Update S) (x : E) : Prop where
  good : Good p k (f x)
  cd i z : z ∈ p.domain i → ContDiffAt ℝ (↑(k + 1 : ℕ)) (joint f i) (x, z)
  bound i z : z ∈ p.domain i → jnorm (k + 1) (joint f i) (x, z) ≤ M

variable {M C : ℝ} {f : E → Update S}

namespace Bounds

private def stage (f : E → Update S) (n : ℕ) (i : ℤ) (y : E) : S :=
  picard (f y) n i

private def input (f : E → Update S) (n : ℕ) (i : ℤ) (y : E) : E × Tray S :=
  (y, tray (picard (f y) n) i)

private lemma input_mem (h : Bounds p k M f x) (n : ℕ) (i : ℤ) :
    (input f n i x).2 ∈ p.domain i :=
  p.tray_mem (h.good.mem n) i

private lemma stage_cd (h : Bounds p k M f x) (n : ℕ) :
    ∀ i, ContDiffAt ℝ (↑(k + 1 : ℕ)) (stage f n i) x := by
  induction n with
  | zero => exact fun _ => contDiffAt_const
  | succ n ih =>
    intro i
    change ContDiffAt _ _ (joint f i ∘ input f n i) x
    exact (h.cd i _ (h.input_mem n i)).comp x
      (contDiffAt_id.prodMk ((ih _).prodMk ((ih _).prodMk (ih _))))

private def AtMost (p : Frame S) (f : E → Update S) (x : E) (n d : ℕ) (C : ℝ) : Prop :=
  ∀ i, ‖iteratedFDeriv ℝ d (stage f n i) x‖ ≤ C * p.w i ^ d

variable {n : ℕ}

private lemma input_fits (h : Bounds p k M f x) (hd : 0 < d) (hdk : d ≤ k + 1)
    (ha : AtMost p f x n d C) (i : ℤ) (v : Fin d → E) :
    let R := ∏ j, ‖v j‖
    let u := iteratedFDeriv ℝ d (input f n i) x v
    ‖u.1‖ ≤ R ∧ p.Fits d (R * C) i u.2 := by
  intro R
  have hb (j : ℤ) : ‖iteratedFDeriv ℝ d (stage f n j) x v‖ ≤ R * C * p.w j ^ d := by
    rw [mul_assoc, mul_comm R]
    exact ContinuousMultilinearMap.le_of_opNorm_le (ha j) v
  have le : (d : ℕ∞ω) ≤ ↑(k + 1 : ℕ) := Nat.cast_le.mpr hdk
  have hc := h.stage_cd n
  have e : input f n i = fun y =>
      (id y, stage f n (i-1) y, stage f n i y, stage f n (i+1) y) := rfl
  rw [e, iteratedFDeriv_prodMk contDiffAt_id
    ((hc _).prodMk ((hc _).prodMk (hc _))) le,
    iteratedFDeriv_prodMk (hc _) ((hc _).prodMk (hc _)) le,
    iteratedFDeriv_prodMk (hc _) (hc _) le]
  refine ⟨?_, hb _, hb _, hb _⟩
  change ‖iteratedFDeriv ℝ d id x v‖ ≤ R
  rw [← one_mul R]
  exact ContinuousMultilinearMap.le_of_opNorm_le (id_bound hd) v

private lemma input_bound (h : Bounds p k M f x) (hd : 0 < d) (hdk : d ≤ k + 1)
    (ha : AtMost p f x n d C) (hC : 1 ≤ C) (i : ℤ) :
    ‖iteratedFDeriv ℝ d (input f n i) x‖ ≤ (C * p.τ * p.w i) ^ d := by
  have hb := one_le_pow₀ (n := d) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC p.τ_ge) (p.w_ge i))
  refine ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hb) (fun v => ?_)
  obtain ⟨h₀, hl, hm, hr⟩ := h.input_fits hd hdk ha i v
  let R := ∏ j, ‖v j‖
  have hR : 0 ≤ R := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hj (j) (hw : p.w j ≤ p.τ * p.w i) :
      R * C * p.w j ^ d ≤ (C * p.τ * p.w i) ^ d * R := by
    rw [mul_assoc, mul_assoc C, mul_pow, mul_comm R]
    have hC' : C ≤ C ^ d := le_self_pow₀ hC hd.ne'
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC'
      (pow_le_pow_left₀ (p.w_pos j).le hw d) (pow_nonneg (p.w_pos j).le _)
      (zero_le_one.trans (hC.trans hC'))) hR
  have hi := le_mul_of_one_le_left (p.w_pos i).le p.τ_ge
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨h₀.trans (le_mul_of_one_le_left hR hb), hl.trans (hj _ (p.w_sub_le i)),
    hm.trans (hj _ hi), hr.trans (hj _ (p.w_add_le i))⟩

private lemma linear (h : Bounds p k M f x) (hd : 0 < d) (hdk : d ≤ k + 1)
    (ha : AtMost p f x n d C) (hC : 0 ≤ C) (hM : 0 ≤ M) (i : ℤ) :
    ‖(fderiv ℝ (joint f i) (input f n i x)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ d (input f n i) x)‖ ≤ M + p.κ * (C * p.w i ^ d) := by
  let z := (input f n i x).2
  let L := fderiv ℝ (joint f i) (x, z)
  have hz := h.input_mem n i
  have hL : ‖L‖ ≤ M := (fderiv_le_jnorm (Nat.succ_pos k)).trans (h.bound i z hz)
  have he (w : Tray S) : fderiv ℝ (f x i) z w = L (0, w) := by
    have hf := ((h.cd i z hz).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (joint f i ∘ (fun y => (x, y))) z w = _
    rw [(hf.comp z ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv]
    rfl
  refine ContinuousMultilinearMap.opNorm_le_bound (add_nonneg hM
    (mul_nonneg p.κ_nn (mul_nonneg hC (pow_nonneg (p.w_pos i).le _)))) (fun v => ?_)
  let u := iteratedFDeriv ℝ d (input f n i) x v
  let R := ∏ j, ‖v j‖
  have hR : 0 ≤ R := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  obtain ⟨hu, hfit⟩ := h.input_fits hd hdk ha i v
  change ‖L u‖ ≤ _ * R
  rw [show u = (u.1, 0) + (0, u.2) by simp, map_add, ← he]
  refine (norm_add_le ..).trans ?_
  calc
    _ ≤ M * R + p.κ * (R * C * p.w i ^ d) := by
      refine add_le_add ?_ (h.good.contracts hd hdk (mul_nonneg hR hC) hz hfit)
      exact (L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left (by simpa using hu) hM)
    _ = _ := by ring

private lemma advance (h : Bounds p k M f x) (hd : 0 < d) (hdk : d ≤ k + 1)
    {B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (low : ∀ j < d, AtMost p f x n j B) (high : AtMost p f x n d C)
    (slack : M + count d * (M * (B * p.τ) ^ d) ≤ (1 - p.κ) * C) :
    AtMost p f x (n+1) d C := by
  intro i
  have hc := h.stage_cd n
  have le : (d : ℕ∞ω) ≤ ↑(k + 1 : ℕ) := Nat.cast_le.mpr hdk
  have hin : ContDiffAt ℝ d (input f n i) x :=
    (contDiffAt_id.prodMk ((hc _).prodMk ((hc _).prodMk (hc _)))).of_le le
  have hb : 0 ≤ B * p.τ * p.w i := mul_nonneg
    (mul_nonneg (zero_le_one.trans hB) (zero_le_one.trans p.τ_ge)) (p.w_pos i).le
  have hz := h.input_mem n i
  change ‖iteratedFDeriv ℝ d (joint f i ∘ input f n i) x‖ ≤ _
  refine (comp_le (f := input f n i) (x := x) hd hM hb ((h.cd i _ hz).of_le le) hin
    ((jnorm_mono hdk).trans (h.bound i _ hz)) (fun j hj hjd =>
      h.input_bound hj (hjd.le.trans hdk) (low j hjd) hB i)).trans ?_
  refine (add_le_add (h.linear hd hdk high hC hM i) le_rfl).trans ?_
  rw [mul_pow (B * p.τ)]
  calc
    _ ≤ M * p.w i ^ d + p.κ * (C * p.w i ^ d)
        + count d * (M * ((B * p.τ) ^ d * p.w i ^ d)) :=
          add_le_add (add_le_add (le_mul_of_one_le_right hM
            (one_le_pow₀ (p.w_ge i))) le_rfl) le_rfl
    _ = ((M + count d * (M * (B * p.τ) ^ d)) + p.κ * C) * p.w i ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [slack]) (pow_nonneg (p.w_pos i).le _)

private lemma control (p : Frame S) (hM : 0 ≤ M) (hdk : d ≤ k + 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → Update S) x, Bounds p k M f x →
      ∀ n j, j ≤ d → AtMost p f x n j C := by
  induction d with
  | zero =>
    refine ⟨max 1 p.R, le_max_left .., fun f x h n j hj i => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, pow_zero, mul_one, norm_iteratedFDeriv_zero]
    exact (p.bound (h.good.mem n i)).trans (le_max_right ..)
  | succ d ih =>
    obtain ⟨B, hB, low⟩ := ih (Nat.le_of_succ_le hdk)
    let s := M + count (d + 1) * (M * (B * p.τ) ^ (d + 1))
    let C := max B (s / (1 - p.κ))
    have hBC : B ≤ C := le_max_left ..
    have hC : 0 ≤ C := zero_le_one.trans (hB.trans hBC)
    have slack : s ≤ (1 - p.κ) * C :=
      (div_le_iff₀' (sub_pos.mpr p.κ_lt)).mp (le_max_right ..)
    refine ⟨C, hB.trans hBC, fun f x h n j hj => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact fun i => (low f x h n j (Nat.le_of_lt_succ hj) i).trans
        (mul_le_mul_of_nonneg_right hBC (pow_nonneg (p.w_pos i).le _))
    induction n with
    | zero =>
      intro i
      change ‖iteratedFDeriv ℝ (d + 1) (fun _ => (0 : S)) x‖ ≤ _
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC (pow_nonneg (p.w_pos i).le _)
    | succ n high =>
      exact h.advance (Nat.succ_pos d) hdk hM hB hC
        (fun j hj => low f x h n j (Nat.le_of_lt_succ hj)) high slack

end Bounds

/-! ## Smooth convergence -/

open Bounds

/-- Smooth convergence for the solution of the recurrence.

`f x i` updates row `i` with parameter `x`. Assume order `k` convergence of updates
for each row (testing at `x` times the domain) and the `Bounds` near `x` (uniform
contraction at each parameter, uniform jet bounds to order `k + 1`).
Then there is order `k` convergence of solutions, tested at `x`, each row. -/
public theorem tends_solve [CompleteSpace S] {ι : Type*} {l : Filter ι} {g : ι → E → Update S}
    (ht : ∀ i, ∀ z ∈ p.domain i,
      TendsCAt k l (fun a => joint (g a) i) (joint f i) (x, z))
    (hM : 0 ≤ M) (hf : ∀ᶠ y in 𝓝 x, Bounds p k M f y)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, Bounds p k M (g z.1) z.2) (i : ℤ) :
    TendsCAt k l (fun a y => solve (g a y) i) (fun y => solve (f y) i) x := by
  have stagewise (n : ℕ) (j : ℤ) :
      TendsCAt k l (fun a => stage (g a) n j) (stage f n j) x := by
    induction n generalizing j with
    | zero => exact tendsCAt_const tendsto_const_nhds
    | succ n ih =>
      have h : TendsCAt k l (fun a => input (g a) n j) (input f n j) x :=
        tendsCAt_id.prodMk ((ih _).prodMk ((ih _).prodMk (ih _)))
      exact h.andThen (ht j _ (hf.self_of_nhds.input_mem n j))
  obtain ⟨C, hC, h⟩ := control (E := E) p hM (le_refl (k + 1))
  have test (q : E → Update S) y (hb : Bounds p k M q y) :
      Interpolate.Test k (C * p.w i ^ (k+1)) (fun n => p.κ ^ n * p.R * p.w i)
        (fun n => stage q n i) (fun z => solve (q z) i) y := by
    refine ⟨fun n => ?_, fun n => ?_, fun n => hb.good.error hb.good.solves n i⟩
    · simpa using hb.stage_cd n i
    · exact jnorm_le_iff.mpr (fun j hj => (h q y hb n j hj i).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p.w_ge i) hj) (zero_le_one.trans hC)))
  exact .interpolate (fun n => stagewise n i) (Good.decay p i)
    (hf.mono fun y => test _ y) (hg.mono fun _ => test _ _)

end Stencil
end

/-!
# Bridge center and wing recurrence: estimates

We use the two-sided stencil solver (`Hb.Stencil`). Here we give sufficient
tests on the *pieces* driving the recurrence (`Parts`). They will amount
to compact open tests on the return map.

The state at index i will consist of:
* a point in BP = (a, p, q) (center),
* another point in BP and a scalar (wing offset including frame angle,
  divided by an exponential).

See the sequel for dynamics and interpretation. Here we show:
* The tests suffice for existence and uniqueness of solutions.
* The tests are open and solutions vary smoothly, assuming smooth variation
  (`Plot`) of pieces.
-/

open scoped FastInstances FastInstances.Normed

namespace Make
open Stencil

@[expose] public section

abbrev Offset := BP × ℝ
abbrev State := BP × Offset
abbrev Rest := (Side × Side) × Offset
abbrev T := Tray State
abbrev Scale := ℝ × ℝ

/-- Pieces of update:
* `fw` is the longitudinal step;
* `rev` will be twice the longitudinal coordinate minus `fw`;
* `pack` updates remaining coordinates.
`pack` is passed auxiliary scales (the exponential factors).
-/
structure Parts where
  fw : BP → ℝ
  rev : BP → ℝ
  pack : End → Scale → T → Rest

def box (R : ℝ) : Set BP :=
  (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 1) ×ˢ Metric.closedBall 0 1

def cube (R : ℝ) : Set State :=
  box R ×ˢ Metric.closedBall 0 1

def cubes : Set T :=
  cube 3 ×ˢ cube 3 ×ˢ cube 3

def scales : Set Scale :=
  Icc 0 1 ×ˢ Icc 0 1

structure Margins (P : Parts) (ρ L : ℝ) : Prop where
  fw : ∀ x ∈ box 3, DifferentiableAt ℝ P.fw x ∧ ‖fderiv ℝ P.fw x‖ < L
  rev : ∀ x ∈ box 3, DifferentiableAt ℝ P.rev x ∧ ‖fderiv ℝ P.rev x‖ < L
  pack s : ∀ a ∈ scales, ∀ z ∈ cubes,
    DifferentiableAt ℝ (P.pack s a) z ∧
    ‖fderiv ℝ (P.pack s a) z‖ < ρ ∧ ‖P.pack s a z‖ < 1

structure Tests (P : Parts) (ρ L : ℝ) : Prop extends Margins P ρ L where
  in_fw : ∀ x ∈ box 2, ‖P.fw x‖ < 2
  in_rev : ∀ x ∈ box 3, ‖P.rev x‖ < 3

/-- Numerical parameters for stencil contraction (`k` is a smoothness budget). -/
structure Control where
  k : ℕ
  ρ : ℝ
  L : ℝ
  τ : ℝ
  κ : ℝ
  ρpos : 0 < ρ
  ρlt : ρ < 1
  large : 1 < L
  τgt : 1 < τ
  κpos : 0 < κ
  κlt : κ < 1
  rest : ρ * τ ^ (k + 1) ≤ κ
  fw : L * τ⁻¹ ≤ κ
  rev : (L + τ⁻¹) / 2 ≤ κ

set_option backward.isDefEq.respectTransparency.types false in
inductive Zone | before | seam | after
  deriving Fintype

def zone (i : ℤ) : Zone :=
  if i < 0 then .before else if i = 0 then .seam else .after

def limitA (i : ℤ) : ℝ := if i < 0 then 3 else 2

/-- Keep the wing only on its tail (nonnegative or nonpositive indices).
At the seam 0 set the prescribed side component. -/
def trim (s : End) (g : Zone) (v : Side) (o : Offset) : Offset :=
  match s, g with
  | .stable, .before => 0
  | .stable, .seam => (bp o.1.1.1 v o.1.2, o.2)
  | .stable, .after => o
  | .unstable, .before => o
  | .unstable, .seam => (bp o.1.1.1 o.1.1.2 v, o.2)
  | .unstable, .after => 0

/-- Center longitudinal update (prescribed at seam 0). -/
def along (P : Parts) (g : Zone) (t : ℝ) (z : T) : ℝ :=
  match g with
  | .before => 2⁻¹ * (P.rev z.2.1.1 + z.2.2.1.1.1)
  | .seam => t
  | .after => P.fw z.1.1

def row (P : Parts) (s : End) (t : ℝ) (v : Side) (g : Zone) (a : Scale) (z : T) : State :=
  let d := P.pack s a z
  (bp (along P g t z) d.1.1 d.1.2, trim s g v d.2)

def expn (r : ℝ) (i : ℤ) : ℝ := r ^ i.natAbs

def atRow (r : ℝ) (i : ℤ) : Scale := (expn r (i-1), expn r i)

def update (P : Parts) (r : ℝ) (s : End) (t : ℝ) (v : Side) : Update State :=
  fun i => row P s t v (zone i) (atRow r i)

def path (P : Parts) (r : ℝ) (s : End) (t : ℝ) (v : Side) : ℤ → State :=
  solve (update P r s t v)

end

variable {P : Parts} {r t : ℝ} {s : End} {i : ℤ} {v : Side} {c : Control}

/-! ## Domains -/

public section

lemma expn_mem (hr : r ∈ Ioo (0 : ℝ) 1) (i : ℤ) : expn r i ∈ Icc 0 1 :=
  ⟨pow_nonneg hr.1.le _, pow_le_one₀ hr.1.le hr.2.le⟩

lemma atRow_mem (hr : r ∈ Ioo (0 : ℝ) 1) (i : ℤ) : atRow r i ∈ scales :=
  ⟨expn_mem hr _, expn_mem hr _⟩

lemma box_compact (R : ℝ) : IsCompact (box R) :=
  ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..)

lemma box_convex (R : ℝ) : Convex ℝ (box R) :=
  ((convex_closedBall ..).prod (convex_closedBall ..)).prod (convex_closedBall ..)

lemma cube_compact (R : ℝ) : IsCompact (cube R) :=
  (box_compact R).prod (isCompact_closedBall ..)

lemma cube_convex (R : ℝ) : Convex ℝ (cube R) :=
  (box_convex R).prod (convex_closedBall ..)

lemma cubes_compact : IsCompact cubes :=
  (cube_compact _).prod ((cube_compact _).prod (cube_compact _))

lemma scales_compact : IsCompact scales :=
  isCompact_Icc.prod isCompact_Icc

variable {R S : ℝ} {x : BP}

lemma mem_box : x ∈ box R ↔ (‖x.1.1‖ ≤ R ∧ ‖x.1.2‖ ≤ 1) ∧ ‖x.2‖ ≤ 1 := by
  simp [box, Metric.mem_closedBall]

lemma mem_cube {y : State} : y ∈ cube R ↔ y.1 ∈ box R ∧ ‖y.2‖ ≤ 1 := by
  simp [cube, Metric.mem_closedBall]

lemma box_mono (h : R ≤ S) : box R ⊆ box S :=
  prod_mono (prod_mono (Metric.closedBall_subset_closedBall h) Subset.rfl) Subset.rfl

lemma cube_mono (h : R ≤ S) : cube R ⊆ cube S :=
  prod_mono (box_mono h) Subset.rfl

lemma box_norm (hx : x ∈ box 3) : ‖x‖ ≤ 3 := by
  obtain ⟨⟨ha, hp⟩, hq⟩ := mem_box.mp hx
  exact max_le (max_le ha (hp.trans (by norm_num))) (hq.trans (by norm_num))

lemma limitA_ge (i : ℤ) : 2 ≤ limitA i := by unfold limitA; split <;> norm_num

lemma limitA_le (i : ℤ) : limitA i ≤ 3 := by unfold limitA; split <;> norm_num

@[expose]
def Control.frame (c : Control) : Frame State where
  K i := cube (limitA i)
  closed i := (cube_compact _).isClosed
  convex i := cube_convex _
  zero i := by
    simp [mem_cube, mem_box]
    exact (show (0 : ℝ) ≤ 2 by norm_num).trans (limitA_ge i)
  R := 3
  bound {i} _ hy := by
    obtain ⟨hx, h⟩ := mem_cube.mp (cube_mono (limitA_le i) hy)
    exact max_le (box_norm hx) (h.trans (by norm_num))
  τ := c.τ
  τ_ge := c.τgt.le
  κ := c.κ
  κ_nn := c.κpos.le
  κ_lt := c.κlt

lemma domain_subset : c.frame.domain i ⊆ cubes :=
  prod_mono (cube_mono (limitA_le _)) (prod_mono
    (cube_mono (limitA_le _)) (cube_mono (limitA_le _)))

lemma norm_trim (s : End) (g : Zone) {o} (hv : ‖v‖ ≤ R) (ho : ‖o‖ ≤ R) :
    ‖trim s g v o‖ ≤ R := by
  have h0 : (0 : ℝ) ≤ R := (norm_nonneg _).trans hv
  simp only [Prod.norm_def, max_le_iff] at ho
  rcases ho with ⟨⟨⟨ha, hp⟩, hq⟩, hz⟩
  rw [Real.norm_eq_abs] at ha hz
  cases s <;> cases g <;>
    simp [trim, Prod.norm_def, bp, h0, ha, hp, hq, hz, hv]

@[expose]
def trimL (s : End) (g : Zone) : Side × Offset →L[ℝ] Offset :=
  let L : Side × Offset →ₗ[ℝ] Offset :=
    { toFun := fun p => trim s g p.1 p.2
      map_add' := by
        intro x y; cases s <;> cases g <;> first | rfl | exact (zero_add _).symm
      map_smul' := by
        intro a x; cases s <;> cases g <;> first | rfl | exact (smul_zero _).symm }
  L.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact norm_trim _ _ (le_max_left ..) (le_max_right ..))

end

/-! ## Contraction

For neighbor towards the seam we gain at least factor τ⁻¹ (`gain`).
Thus longitudinal derivative strengths are `L/τ` (positive rows)
and `(L + 1/τ)/2` (negative rows). Everything else can afford the worst
neighbor-factor `τ^d` (`cost`).
-/

namespace Tests

private lemma barrier (h : Tests P c.ρ c.L) (ht : ‖t‖ ≤ 1)
    {z} (hz : z ∈ c.frame.domain i) :
    ‖along P (zone i) t z‖ ≤ limitA i := by
  have hz' := domain_subset hz
  unfold zone limitA
  split
  · have hm := h.in_rev z.2.1.1 hz'.2.1.1
    have hn := (mem_box.mp hz'.2.2.1).1.1
    rw [along, inv_mul_eq_div, norm_div]
    rw [show ‖(2 : ℝ)‖ = 2 by norm_num]
    linarith only [hm, hn, norm_add_le (P.rev z.2.1.1) z.2.2.1.1.1]
  · split
    · exact ht.trans (by norm_num)
    · have hl : z.1.1 ∈ box (limitA (i-1)) := hz.1.1
      rw [limitA, ite_eq_right (by omega)] at hl
      exact (h.in_fw z.1.1 hl).le

variable {d : ℕ} {C : ℝ}

private lemma gain (c : Control) (hd : 0 < d) (hC : 0 ≤ C) {i j : ℤ}
    (h : i.natAbs = j.natAbs + 1) :
    C * c.frame.w j ^ d ≤ c.τ⁻¹ * (C * c.frame.w i ^ d) := by
  have hp := (c.frame.w_pos j).le
  rw [inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans c.τgt)]
  have he : c.frame.w i = c.frame.w j * c.τ := by
    rw [Frame.w, h, pow_succ]; rfl
  rw [he, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ c.τgt.le hd.ne') (by positivity)

private lemma along_bound (h : Tests P c.ρ c.L) (hd : 0 < d) (hC : 0 ≤ C)
    (t : ℝ) {z} (hz : z ∈ cubes) {u} (hu : c.frame.Fits d C i u) :
    ∃ D : T →L[ℝ] ℝ, HasFDerivAt (along P (zone i) t) D z ∧
      ‖D u‖ ≤ c.κ * (C * c.frame.w i ^ d) := by
  let B := C * c.frame.w i ^ d
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg (c.frame.w_pos i).le _)
  have hL : 0 ≤ c.L := zero_le_one.trans c.large.le
  have hi := hasFDerivAt_id (𝕜 := ℝ) z
  unfold zone
  split
  · obtain ⟨dh, bh⟩ := h.rev z.2.1.1 hz.2.1.1
    have hd' := dh.hasFDerivAt
    have hf : HasFDerivAt (fun y : T => P.rev y.2.1.1) _ z :=
      hd'.comp z hi.snd.fst.fst
    refine ⟨_, (hf.add hi.snd.snd.fst.fst.fst).const_smul ((2:ℝ)⁻¹), ?_⟩
    change ‖2⁻¹ * (fderiv ℝ P.rev _ u.2.1.1 + u.2.2.1.1.1)‖ ≤ c.κ * B
    rw [inv_mul_eq_div, norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hp : ‖u.2.1.1‖ ≤ B := le_trans (le_max_left ..) hu.2.1
    have hq : ‖u.2.2.1.1.1‖ ≤ c.τ⁻¹ * B :=
      (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans
        (hu.2.2.trans (gain c hd hC (by omega)))))
    calc
      _ ≤ (c.L * B + c.τ⁻¹ * B) / 2 := by
        refine div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add ?_ hq)) (by norm_num)
        exact ((fderiv ℝ P.rev _).le_of_opNorm_le bh.le _).trans
          (mul_le_mul_of_nonneg_left hp hL)
      _ = ((c.L + c.τ⁻¹) / 2) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c.rev hB
  · split
    · refine ⟨_, hasFDerivAt_const .., ?_⟩
      exact (norm_zero (E := ℝ)).trans_le (mul_nonneg c.κpos.le hB)
    · obtain ⟨dh, bh⟩ := h.fw z.1.1 hz.1.1
      refine ⟨_, dh.hasFDerivAt.comp z hi.fst.fst, ?_⟩
      have hu' : ‖u.1.1‖ ≤ c.τ⁻¹ * B :=
        (norm_fst_le _).trans (hu.1.trans (gain c hd hC (by omega)))
      calc
        ‖fderiv ℝ P.fw z.1.1 u.1.1‖ ≤ c.L * ‖u.1.1‖ := (fderiv ℝ P.fw _).le_of_opNorm_le bh.le _
        _ ≤ c.L * (c.τ⁻¹ * B) := mul_le_mul_of_nonneg_left hu' hL
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c.fw hB

private lemma cost (hC : 0 ≤ C) {u} (hu : c.frame.Fits d C i u) :
    ‖u‖ ≤ c.τ ^ d * (C * c.frame.w i ^ d) := by
  have h (j) (hj : c.frame.w j ≤ c.τ * c.frame.w i) :
      C * c.frame.w j ^ d ≤ c.τ ^ d * (C * c.frame.w i ^ d) := by
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (c.frame.w_pos _).le hj _) hC
  have hi := le_mul_of_one_le_left (c.frame.w_pos i).le c.τgt.le
  exact max_le (hu.1.trans (h _ (c.frame.w_sub_le i))) (max_le
    (hu.2.1.trans (h _ hi)) (hu.2.2.trans (h _ (c.frame.w_add_le i))))

private lemma row_bound (h : Tests P c.ρ c.L) (hd : 0 < d) (hd' : d ≤ c.k + 1)
    (hC : 0 ≤ C) (s : End) (t : ℝ) (v : Side) {a z} (ha : a ∈ scales) (hz : z ∈ cubes)
    {u} (hu : c.frame.Fits d C i u) :
    ∃ D : T →L[ℝ] State, HasFDerivAt (row P s t v (zone i) a) D z ∧
      ‖D u‖ ≤ c.κ * (C * c.frame.w i ^ d) := by
  obtain ⟨A, hA, bA⟩ := h.along_bound hd hC t hz hu
  obtain ⟨dh, bh, -⟩ := h.pack s a ha z hz
  have hP := dh.hasFDerivAt
  have ho : HasFDerivAt (fun y => trim s (zone i) v (P.pack s a y).2) _ z :=
    (trimL s (zone i)).hasFDerivAt.comp z ((hasFDerivAt_const ..).prodMk hP.snd)
  refine ⟨_, ((hA.prodMk hP.fst.fst).prodMk hP.fst.snd).prodMk ho, ?_⟩
  let w := fderiv ℝ (P.pack s a) z u
  let B := C * c.frame.w i ^ d
  have bw : ‖w‖ ≤ c.κ * B := by
    refine ((fderiv ℝ (P.pack s a) z).le_of_opNorm_le bh.le _).trans ?_
    calc
      _ ≤ c.ρ * (c.τ ^ d * B) := mul_le_mul_of_nonneg_left (cost hC hu) c.ρpos.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ c.τgt.le hd') c.ρpos.le).trans c.rest)
          (mul_nonneg hC (pow_nonneg (c.frame.w_pos _).le _))
  change ‖(bp (A u) w.1.1 w.1.2, trim s (zone i) 0 w.2)‖ ≤ c.κ * B
  have bw₁ := (norm_fst_le w).trans bw
  exact max_le (max_le (max_le bA ((norm_fst_le w.1).trans bw₁)) ((norm_snd_le w.1).trans bw₁))
    (norm_trim _ _ (by rw [norm_zero]; exact (norm_nonneg _).trans bw) ((norm_snd_le w).trans bw))

public lemma good (h : Tests P c.ρ c.L) (hr : r ∈ Ioo (0 : ℝ) 1) (s : End)
    (ht : ‖t‖ ≤ 1) (hv : ‖v‖ ≤ 1) {k : ℕ} (hk : k ≤ c.k) :
    Good c.frame k (update P r s t v) where
  maps i z hz := by
    let w := P.pack s (atRow r i) z
    have bw : ‖w‖ ≤ 1 := (h.pack s _ (atRow_mem hr i) z (domain_subset hz)).2.2.le
    have bw₁ := (norm_fst_le w).trans bw
    exact mem_cube.mpr ⟨mem_box.mpr ⟨⟨h.barrier ht hz, (norm_fst_le w.1).trans bw₁⟩,
      (norm_snd_le w.1).trans bw₁⟩, norm_trim _ _ hv ((norm_snd_le w).trans bw)⟩
  diff i z hz := by
    have hfit : c.frame.Fits 1 0 i 0 := by simp [Frame.Fits]
    obtain ⟨_, hd, -⟩ := h.row_bound Nat.one_pos (Nat.succ_pos _) le_rfl s t v
      (atRow_mem hr i) (domain_subset hz) hfit
    exact hd.differentiableAt
  contracts := by
    intro d hd hd' C hC i z hz u hu
    obtain ⟨D, hD, bD⟩ := h.row_bound hd (hd'.trans (Nat.succ_le_succ hk)) hC s t v
      (atRow_mem hr i) (domain_subset hz) hu
    rw [update, hD.fderiv]
    exact bD

end Tests

/-! ## Variation -/

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter I} {Q : I → E → Parts} {Q₀ : E → Parts} {e : E} {m : ℕ}

/-- Smooth variation of pieces. -/
public structure Plot (m : ℕ) (l : Filter I) (Q : I → E → Parts) (Q₀ : E → Parts) (e : E) :
    Prop where
  fw : ∀ x ∈ box 3, TendsCAt m l (fun j y => (Q j y.1).fw y.2)
    (fun y => (Q₀ y.1).fw y.2) (e, x)
  rev : ∀ x ∈ box 3, TendsCAt m l (fun j y => (Q j y.1).rev y.2)
    (fun y => (Q₀ y.1).rev y.2) (e, x)
  pack s : ∀ a ∈ scales, ∀ z ∈ cubes, TendsCAt m l
    (fun j y => (Q j y.1).pack s y.2.1 y.2.2) (fun y => (Q₀ y.1).pack s y.2.1 y.2.2) (e, a, z)

/-- Freeze a parameter to get ordinary convergence. -/
public lemma freeze {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E × F → G} {f₀ : E × F → G} {x : F} {k : ℕ∞ω}
    (h : TendsCAt k l f f₀ (e, x)) :
    TendsCAt k (l ×ˢ 𝓝 e) (fun j y => f j.1 (j.2, y)) (fun y => f₀ (e, y)) x :=
  ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen (h.reindex tendsto_fst)

namespace Plot
open SmoothBranching.Extensions

private lemma long {f : I → E × BP → ℝ} {f₀ : E × BP → ℝ} {L : ℝ}
    (hm : 1 ≤ (m : ℕ∞ω)) (h : ∀ x ∈ box 3, TendsCAt m l f f₀ (e, x))
    (h₀ : ∀ x ∈ box 3, DifferentiableAt ℝ (fun y => f₀ (e, y)) x ∧
      ‖fderiv ℝ (fun y => f₀ (e, y)) x‖ < L) :
    ∀ᶠ j in l ×ˢ 𝓝 e, ∀ x ∈ box 3,
      DifferentiableAt ℝ (fun y => f j.1 (j.2, y)) x ∧
      ‖fderiv ℝ (fun y => f j.1 (j.2, y)) x‖ < L := by
  refine (box_compact _).eventually_all (fun x hx => ?_)
  have t := freeze (h x hx)
  exact (t.eventually_differentiableAt hm).and
    ((t.tendsto_fderiv hm).norm.eventually (gt_mem_nhds (h₀ x hx).2))

variable {ρ L : ℝ}

public lemma margins (h : Plot m l Q Q₀ e) (hm : 1 ≤ m) (h₀ : Margins (Q₀ e) ρ L) :
    ∀ᶠ j in l ×ˢ 𝓝 e, Margins (Q j.1 j.2) ρ L := by
  have hm' : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hp (s) : ∀ᶠ j in l ×ˢ 𝓝 e, ∀ a ∈ scales, ∀ z ∈ cubes,
      DifferentiableAt ℝ ((Q j.1 j.2).pack s a) z ∧
      ‖fderiv ℝ ((Q j.1 j.2).pack s a) z‖ < ρ ∧ ‖(Q j.1 j.2).pack s a z‖ < 1 := by
    refine scales_compact.eventually_all (fun a ha =>
      cubes_compact.eventually_all (fun z hz => ?_))
    have ht := freeze (freeze (h.pack s a ha z hz))
    obtain ⟨hd, hv⟩ := (h₀.pack s a ha z hz).2
    exact (ht.eventually_differentiableAt hm').and
      (((ht.tendsto_fderiv hm').norm.eventually (gt_mem_nhds hd)).and
        (ht.tendsto.norm.eventually (gt_mem_nhds hv)))
  filter_upwards [long hm' h.fw h₀.fw, long hm' h.rev h₀.rev, hp .stable, hp .unstable]
    with j hf hr hs hu
  exact ⟨hf, hr, fun s => by cases s; exact hs; exact hu⟩

public lemma tests (h : Plot m l Q Q₀ e) (hm : 1 ≤ m) (h₀ : Tests (Q₀ e) ρ L) :
    ∀ᶠ j in l ×ˢ 𝓝 e, Tests (Q j.1 j.2) ρ L := by
  have hf : ∀ᶠ j in l ×ˢ 𝓝 e, ∀ x ∈ box 2, ‖(Q j.1 j.2).fw x‖ < 2 :=
    (box_compact _).eventually_all fun x hx =>
      (freeze (h.fw x (box_mono (by norm_num) hx))).tendsto.norm.eventually
        (gt_mem_nhds (h₀.in_fw x hx))
  have hr : ∀ᶠ j in l ×ˢ 𝓝 e, ∀ x ∈ box 3, ‖(Q j.1 j.2).rev x‖ < 3 :=
    (box_compact _).eventually_all fun x hx =>
      (freeze (h.rev x hx)).tendsto.norm.eventually (gt_mem_nhds (h₀.in_rev x hx))
  filter_upwards [h.margins hm h₀.toMargins, hf, hr] with j hj hjf hjr using ⟨hj, hjf, hjr⟩

variable {t' : I → E → ℝ} {t₀ : E → ℝ} {v' : I → E → Side} {v₀ : E → Side}

private lemma rows (h : Plot m l Q Q₀ e)
    (ht : TendsCAt m l t' t₀ e) (hv : TendsCAt m l v' v₀ e)
    (s : End) (g : Zone) {a z} (ha : a ∈ scales) (hz : z ∈ cubes) :
    TendsCAt m l
      (fun j y => row (Q j y.2.1) s (t' j y.2.1) (v' j y.2.1) g y.1 y.2.2)
      (fun y => row (Q₀ y.2.1) s (t₀ y.2.1) (v₀ y.2.1) g y.1 y.2.2) (a, e, z) := by
  have id := tendsCAt_id (l := l) (n := (m : ℕ∞ω)) (x := (a, e, z))
  have he := id.snd.fst
  have hy := id.snd.snd
  have hp := (he.prodMk (id.fst.prodMk hy)).andThen (h.pack s a ha z hz)
  have ho := ((he.andThen hv).prodMk hp.snd).clm (trimL s g)
  have hf : TendsCAt m l
      (fun j y => along (Q j y.2.1) g (t' j y.2.1) y.2.2)
      (fun y => along (Q₀ y.2.1) g (t₀ y.2.1) y.2.2) (a, e, z) := by
    cases g with
    | seam => exact he.andThen ht
    | after => exact (he.prodMk hy.fst.fst).andThen (h.fw _ hz.1.1)
    | before =>
      have hr := (he.prodMk hy.snd.fst.fst).andThen (h.rev _ hz.2.1.1)
      exact tendsCAt_fixed.mul (hr.add hy.snd.snd.fst.fst.fst)
  exact ((hf.prodMk hp.fst.fst).prodMk hp.fst.snd).prodMk ho

-- For uniformity over the infinite set of rows, tracks of indices reduce to the
-- finite zone codes and the two scale parameters varying over a compact square.

private lemma uniform_rows (h : Plot m l Q Q₀ e)
    (ht : TendsCAt m l t' t₀ e) (hv : TendsCAt m l v' v₀ e) (s : End) :
    ∀ᶠ b : ℝ × I × E in atTop ×ˢ l ×ˢ 𝓝 e,
      ∀ g, ∀ a ∈ scales, ∀ z ∈ cubes,
        let f := fun y : E × T =>
          row (Q b.2.1 y.1) s (t' b.2.1 y.1) (v' b.2.1 y.1) g a y.2
        ContDiffAt ℝ m f (b.2.2, z) ∧ jnorm m f (b.2.2, z) ≤ b.1 := by
  refine eventually_all.mpr fun g =>
    scales_compact.eventually_all fun a ha =>
      cubes_compact.eventually_all fun z hz => ?_
  let L := ((atTop (α := ℝ) ×ˢ l ×ˢ 𝓝 e) ×ˢ 𝓝 a) ×ˢ 𝓝 z
  have hM : Tendsto (fun y => y.1.1.1) L atTop := (tendsto_fst.comp tendsto_fst).comp tendsto_fst
  have he : Tendsto (fun y => y.1.1.2) L (l ×ˢ 𝓝 e) :=
    (tendsto_snd.comp tendsto_fst).comp tendsto_fst
  have hmap : Tendsto (fun y => ((y.1.1.2.1, y.1.2), y.1.1.2.2, y.2))
      L ((l ×ˢ 𝓝 a) ×ˢ 𝓝 (e, z)) :=
    ((tendsto_fst.comp he).prodMk (tendsto_snd.comp tendsto_fst)).prodMk
      ((tendsto_snd.comp he).prodMk_nhds tendsto_snd)
  have hr := freeze (h.rows ht hv s g ha hz)
  refine (hmap.eventually (hr.eventually_contDiffAt le_rfl (by simp))).and ?_
  obtain ⟨C, hC⟩ := ((hr.tendsto_jnorm le_rfl).comp hmap).isBoundedUnder_le
  filter_upwards [hC, hM (eventually_ge_atTop C)] with _ hh hh' using le_trans hh hh'

private lemma bounds (h : Plot (m+1) l Q Q₀ e)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hm : m ≤ c.k) (h₀ : Tests (Q₀ e) c.ρ c.L)
    (ht : TendsCAt (↑(m+1 : ℕ)) l t' t₀ e) (hv : TendsCAt (↑(m+1 : ℕ)) l v' v₀ e)
    (ht₀ : ‖t₀ e‖ < 1) (hv₀ : ‖v₀ e‖ < 1) (s : End) :
    ∀ᶠ M in atTop, ∀ᶠ z in l ×ˢ 𝓝 e, Bounds c.frame m M
      (fun y => update (Q z.1 y) r s (t' z.1 y) (v' z.1 y)) z.2 := by
  filter_upwards [(h.uniform_rows ht hv s).curry] with M hM
  filter_upwards [hM, h.tests (Nat.succ_pos m) h₀,
    ht.tendsto.norm.eventually_le_const ht₀, hv.tendsto.norm.eventually_le_const hv₀]
    with z hz hq ht' hv'
  exact ⟨hq.good hr s ht' hv' hm,
    fun i y hy => (hz (zone i) _ (atRow_mem hr i) y (domain_subset hy)).1,
    fun i y hy => (hz (zone i) _ (atRow_mem hr i) y (domain_subset hy)).2⟩

public lemma limit (h : Plot m l Q Q₀ e) :
    Plot m (pure ()) (fun _ => Q₀) Q₀ e where
  fw x hx := (h.fw x hx).contDiffAt.tendsCAt
  rev x hx := (h.rev x hx).contDiffAt.tendsCAt
  pack s a ha z hz := (h.pack s a ha z hz).contDiffAt.tendsCAt

public lemma path_tends (h : Plot (m+1) l Q Q₀ e)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hm : m ≤ c.k) (h₀ : Tests (Q₀ e) c.ρ c.L)
    (ht : TendsCAt (↑(m+1 : ℕ)) l t' t₀ e) (hv : TendsCAt (↑(m+1 : ℕ)) l v' v₀ e)
    (ht₀ : ‖t₀ e‖ < 1) (hv₀ : ‖v₀ e‖ < 1) (s : End) (i : ℤ) :
    TendsCAt m l (fun j y => path (Q j y) r s (t' j y) (v' j y) i)
      (fun y => path (Q₀ y) r s (t₀ y) (v₀ y) i) e := by
  have hb := h.bounds hr hm h₀ ht hv ht₀ hv₀ s
  have hb₀ := h.limit.bounds hr hm h₀ ht.contDiffAt.tendsCAt hv.contDiffAt.tendsCAt ht₀ hv₀ s
  obtain ⟨M, hM, h₁, h₂⟩ := ((eventually_ge_atTop 0).and (hb₀.and hb)).exists
  refine tends_solve ?_ hM (mem_pure.mp h₁.curry) h₂ i
  intro j z hz
  have hr' := h.rows ht hv s (zone j) (atRow_mem hr j) (domain_subset hz)
  exact (((tendsCAt_fixed (c := atRow r j) (x := (e, z))).prodMk tendsCAt_id).andThen hr').of_le
    (Nat.cast_le.mpr (Nat.le_succ _))

end Plot

/-! ## Lipschitz in wing offsets -/

private lemma cubes_convex : Convex ℝ cubes :=
  (cube_convex _).prod ((cube_convex _).prod (cube_convex _))

public lemma Tests.offsets (h : Tests P c.ρ c.L) (hr : r ∈ Ioo (0 : ℝ) 1)
    {x y : ℤ → State} {v' : Side}
    (hx : Solves c.frame (update P r s t v) x)
    (hy : Solves c.frame (update P r s t v') y)
    (he : ∀ i, (x i).1 = (y i).1) (i : ℤ) :
    ‖(x i).2 - (y i).2‖ ≤ ‖v - v'‖ := by
  let M := ⨆ j, ‖(x j).2 - (y j).2‖
  have hb j : ‖(x j).2 - (y j).2‖ ≤ M := by
    refine le_ciSup (f := fun j => ‖(x j).2 - (y j).2‖) ?_ j
    refine ⟨1 + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (norm_sub_le ..).trans (add_le_add
      (mem_cube.mp (hx.mem k)).2 (mem_cube.mp (hy.mem k)).2)
  have hb' j : ‖x j - y j‖ ≤ M := by
    rw [Prod.norm_def, Prod.fst_sub, he, sub_self, norm_zero]
    exact max_le ((norm_nonneg _).trans (hb j)) (hb j)
  have hM : M ≤ max ‖v - v'‖ (c.ρ * M) := by
    refine ciSup_le (fun j => ?_)
    let f := P.pack s (atRow r j)
    have hd := h.pack s _ (atRow_mem hr j)
    have hpack : ‖f (tray x j) - f (tray y j)‖ ≤ c.ρ * M := by
      refine (cubes_convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).1)
        (fun z hz => (hd z hz).2.1.le) (domain_subset (c.frame.tray_mem hy.mem j))
        (domain_subset (c.frame.tray_mem hx.mem j))).trans (mul_le_mul_of_nonneg_left ?_ c.ρpos.le)
      exact max_le (hb' _) (max_le (hb' _) (hb' _))
    rw [← hx.eqn, ← hy.eqn]
    change ‖trimL s (zone j) (v, (f (tray x j)).2) - trimL s (zone j) (v', (f (tray y j)).2)‖ ≤ _
    rw [← map_sub]
    exact norm_trim _ _ (le_max_left ..)
      (((norm_snd_le _).trans hpack).trans (le_max_right ..))
  refine (hb i).trans ?_
  by_contra! h'
  exact (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt h') c.ρlt).not_ge
    ((le_max_iff.mp hM).resolve_left h'.not_ge)

public lemma control_exists (k : ℕ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ c : Control, c.k = k ∧ c.ρ = ρ := by
  have ht : ContinuousAt (fun t : ℝ => ρ * t ^ (k+1)) 1 := by fun_prop
  obtain ⟨τ, hτ, hτ'⟩ := ((eventually_mem_nhdsWithin (a := 1) (s := Ioi 1)).and
    ((ht.eventually (gt_mem_nhds (show ρ * 1 ^ (k+1) < 1 by simpa using hρ.2))).filter_mono
      nhdsWithin_le_nhds)).exists
  replace hτ : 1 < τ := hτ
  replace hτ' : ρ * τ ^ (k+1) < 1 := hτ'
  obtain ⟨L, hL, hL'⟩ := exists_between (lt_min hτ
    (show 1 < 2 - τ⁻¹ by linarith only [inv_lt_one_of_one_lt₀ hτ]))
  have h1 : L * τ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (zero_lt_one.trans hτ)]
    exact (lt_min_iff.mp hL').1
  have h2 : (L + τ⁻¹) / 2 < 1 := by linarith only [(lt_min_iff.mp hL').2]
  obtain ⟨κ, hk, hk'⟩ := exists_between (max_lt hτ' (max_lt h1 h2))
  simp only [max_lt_iff] at hk
  have hk0 := (mul_pos hρ.1 (pow_pos (zero_lt_one.trans hτ) _)).trans hk.1
  exact ⟨⟨k, ρ, L, τ, κ, hρ.1, hρ.2, hL, hτ, hk0, hk', hk.1.le, hk.2.1.le, hk.2.2.le⟩, rfl, rfl⟩

end Make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
