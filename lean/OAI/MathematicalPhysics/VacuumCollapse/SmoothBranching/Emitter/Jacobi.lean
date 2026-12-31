module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Collapse of Jacobi volumes (Theorem A(2))

Implements the stopped-slice estimates of Gd1.2 / Ih1.3.
Here is the argument, in a slightly different order than the code:

* Under `GoodBasic p s g ρ`, take any `Lift` of a `Track`, so we are in coordinates around
  an emitter with the tracked window limits. Slice
  times `t` correspond to affine parameters `T.param t`; write `w` for the
  derivative of param. The normalized-by-time velocity `v` has time component 1.
* Any Jacobi field `J` (from a geodesic variation) has, modulo multiples of
  `v`, the simple description of a slice-stopped variation: insert the spatial
  displacement of a linearized slope trajectory with fixed infinitesimal data
  at one initial slice. To see this, between any two fixed affine parameters
  on the emitter, the varied geodesics (small variation parameter) stay in
  our chart and move forward through slices. Their final position is thus given
  by slope flow to the *end slice time of the varied geodesic*, from data
  normalized back to the fixed initial slice (`normalize_initial`); differentiate
  (`coordinate_stopped`, `ambient_stopped`).
* In period `n` the linearized slope displacements are little-o of `r = s.R ^ n`,
  by convergence of derivative transfers through a period (`Y_seam`, `Y_window`).
  So `J` at the final endpoint equals `r • X` modulo `v` for bounded `X`.
* Elementary volume algebra (`gram_formula`): physical volumes for normal Jacobi
  fields therefore involve
  * scale `(Lr)^k` for screen k-volumes in the null case
    (`L` = window length unit);
  * scale `(Lr)^k * L/w` for spatial k-volumes in the unit timelike case.

  More precisely: their squares (Gram determinants) are the scale squared times
  a continuous function of the window metric (physical metric divided by
  `L^2`), `v`, and the `X`'s. In the null case one simply drops the multiples
  of `v`. In the timelike case we include `v` in the Gram matrix, costing a
  factor `-w^2`; its determinant is unchanged on adding multiples of `v`.
  This gives directly the loss only once from boosting.
* Both scales (respectively k≥1, k≥2) go to zero by the station inequalities
  `slow`, `jac` and the one-period ratio estimates. Thus the volumes go to zero (`volume`, `collapse`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix

section
namespace Jacobi

section Gram
open Matrix

variable {n : ℕ} {ι : Type}

/-- Gram matrix. -/
def gm (g : Mat n n) (J : ι → V n) : Matrix ι ι ℝ :=
  .of fun i j => bil g (J i) (J j)

/-- Scale factor passing from stopped bounded data to physical volumes, with
extra (length scale)/(affine scale) in the massive case: one Lorentz factor. -/
def factor (massive : Bool) (k : ℕ) (L r w : ℝ) : ℝ :=
  if massive then L ^ (k + 1) * r ^ k / w else (L * r) ^ k

def extendV (v : V n) (X : ι → V n) : Unit ⊕ ι → V n :=
  Sum.elim (fun _ => v) X

/-- Continuous coefficient left after extracting `factor ^ 2`. The timelike case
wedges the tangent into the frame so we can use invariance under adding it. -/
def shape [Fintype ι] [DecidableEq ι] (massive : Bool) (m : Mat n n) (v : V n)
    (X : ι → V n) : ℝ :=
  if massive then -(gm m (extendV v X)).det else (gm m X).det

def colsMat (X : ι → V n) : Matrix (Fin n) ι ℝ :=
  .of fun i j => X j i

variable {g m : Mat n n} {v : V n} {X J : ι → V n}
variable {c : ι → ℝ} {r L w : ℝ}

lemma gm_cols (g : Mat n n) (X : ι → V n) :
    gm g X = (colsMat X)ᵀ * (g * colsMat X) := rfl

lemma continuous_gm {A : Type} [TopologicalSpace A]
    {g : A → Mat n n} {X : A → ι → V n}
    (hg : Continuous g) (hX : Continuous X) :
    Continuous fun a => gm (g a) (X a) := by
  have h i : Continuous fun a => X a i := (continuous_apply i).comp hX
  exact continuous_matrix fun i j => (h i).dotProduct (hg.matrix_mulVec (h j))

lemma gm_null (hg : g = L ^ 2 • m) (hJ : ∀ i, J i = c i • v + r • X i)
    (h1 : ∀ i, bil g v (J i) = 0) (h2 : ∀ i, bil g (J i) v = 0)
    (hn : bil g v v = 0) :
    gm g J = (L * r) ^ 2 • gm m X := by
  have hs i : J i - c i • v = r • X i := by rw [hJ, add_sub_cancel_left]
  ext i j
  change bil g (J i) (J j) = _ * bil m (X i) (X j)
  calc
    _ = bil g (J i - c i • v) (J j - c j • v) := by
      simp only [bil_sub_left, bil_sub_right, bil_smul_right, bil_smul_left,
        h1, h2, hn, mul_zero, sub_zero]
    _ = _ := by rw [hs, hs, hg, smul_bil, bil_smul_smul, mul_pow, mul_assoc]

variable [Fintype ι] [DecidableEq ι]

lemma continuous_shape (massive : Bool) :
    Continuous (fun a : Mat n n × V n × (ι → V n) => shape massive a.1 a.2.1 a.2.2) := by
  cases massive
  · exact (continuous_gm continuous_fst continuous_snd.snd).matrix_det
  · refine (continuous_gm continuous_fst ?_).matrix_det.neg
    refine continuous_pi ?_
    rintro (_ | j)
    · exact continuous_snd.fst
    · exact (continuous_apply j).comp continuous_snd.snd

lemma det_extend (h1 : ∀ i, bil g v (J i) = 0) (h2 : ∀ i, bil g (J i) v = 0) :
    (gm g (extendV v J)).det = bil g v v * (gm g J).det := by
  have : gm g (extendV v J) =
      fromBlocks (.of fun _ _ => bil g v v) 0 0 (gm g J) := by
    apply Matrix.ext
    rintro (_ | i) (_ | j)
    · rfl
    · exact h1 j
    · exact h2 i
    · rfl
  rw [this, det_fromBlocks_zero₂₁, det_unique]
  rfl

lemma det_gm_transform {D : Matrix ι ι ℝ} (hg : g = L ^ 2 • m)
    (h : colsMat J = colsMat X * D) :
    (gm g J).det = (L ^ Fintype.card ι * D.det) ^ 2 * (gm m X).det := by
  have : gm g J = L ^ 2 • (Dᵀ * (gm m X * D)) := by
    rw [gm_cols, h, transpose_mul, hg, smul_mul, Matrix.mul_smul, gm_cols]
    simp only [Matrix.mul_assoc]
  rw [this, det_smul, det_mul, det_mul, det_transpose, pow_right_comm]
  rw [mul_pow, sq D.det, mul_assoc, mul_assoc, mul_comm D.det (gm m X).det]

lemma det_extend_transform (hg : g = L ^ 2 • m)
    (hJ : ∀ i, J i = c i • v + r • X i) :
    (gm g (extendV v J)).det =
      (L ^ (Fintype.card ι + 1) * r ^ Fintype.card ι) ^ 2 * (gm m (extendV v X)).det := by
  let D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
    fromBlocks 1 (.of fun _ j => c j) 0 (r • 1)
  have hcols : colsMat (extendV v J) = colsMat (extendV v X) * D := by
    apply Matrix.ext
    rintro i (_ | j) <;> rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    · change v i = v i * 1 + ∑ j, X j i * 0
      rw [mul_one]
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
    · change J j i = v i * c j + ∑ k, X k i * (r * (1 : Matrix ι ι ℝ) k j)
      rw [hJ, mul_comm]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [mul_comm _ r]
      rfl
  have hd : D.det = r ^ Fintype.card ι := by
    unfold D
    rw [det_fromBlocks_zero₂₁, det_smul, det_one, det_one, one_mul, mul_one]
  have hc : Fintype.card (Unit ⊕ ι) = Fintype.card ι + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, add_comm]
  rw [det_gm_transform hg hcols, hd, hc]

/-- Gram-volume scaling for a normal frame given modulo longitudinal terms. -/
lemma gram_formula (massive : Bool)
    (hg : g = L ^ 2 • m) (hJ : ∀ i, J i = c i • v + r • X i)
    (h1 : ∀ i, bil g v (J i) = 0) (h2 : ∀ i, bil g (J i) v = 0)
    (hw : w ≠ 0) (hn : -bil g v v = if massive then w ^ 2 else 0) :
    (gm g J).det = (factor massive (Fintype.card ι) L r w) ^ 2 * shape massive m v X := by
  cases massive
  · change -bil g v v = 0 at hn
    rw [gm_null hg hJ h1 h2 (neg_eq_zero.mp hn), det_smul, pow_right_comm]
    rfl
  · change -bil g v v = w ^ 2 at hn
    change _ = (_ / w) ^ 2 * -(gm m (extendV v X)).det
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hw), mul_neg,
      ← det_extend_transform hg hJ, det_extend h1 h2, ← hn, mul_comm _ (-_), neg_mul]

end Gram

section Auxiliary
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fderiv_left_apply {f : E × ℝ → F} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x, t)) (v : E) :
    fderiv ℝ (fun y => f (y, t)) x v = fderiv ℝ f (x, t) (v, 0) := by
  exact DFunLike.congr_fun (HasFDerivAt.comp x (f := fun y => (y, t)) hf.hasFDerivAt
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv v

lemma deriv_along {f : E × ℝ → F} {x : ℝ → E} {t : ℝ → ℝ}
    {a : E} {b : ℝ} (hx₀ : x 0 = a) (ht₀ : t 0 = b)
    {x' : E} {t' : ℝ} {v : F}
    (hf : DifferentiableAt ℝ f (a, b))
    (hv : HasDerivAt (fun s => f (a, s)) v b)
    (hx : HasDerivAt x x' 0) (ht : HasDerivAt t t' 0) :
    HasDerivAt (fun u => f (x u, t u)) (t' • v + fderiv ℝ (fun y => f (y, b)) a x') 0 := by
  subst a b
  have hd : t' • v = fderiv ℝ f (x 0, t 0) (0, t') :=
    (hv.scomp 0 ht).unique (HasFDerivAt.comp_hasDerivAt 0 (f := fun s => (x 0, t s))
      hf.hasFDerivAt ((hasDerivAt_const _ _).prodMk ht))
  have hsum : ((0 : E), t') + (x', 0) = (x', t') := Prod.ext (zero_add _) (add_zero _)
  rw [hd, fderiv_left_apply hf, ← map_add, hsum]
  exact HasFDerivAt.comp_hasDerivAt 0 (f := fun s => (x s, t s)) hf.hasFDerivAt (hx.prodMk ht)

/-- Growth of eventual linear recurrences below a slightly inflated rate. -/
lemma decay [CompleteSpace E] (y : ℕ → E) {A : ℕ → E →L[ℝ] E}
    {B : E →L[ℝ] E} {R : ℝ} (hA : Tendsto A atTop (𝓝 B)) (hB : ‖B‖ < R)
    (h : ∀ᶠ n in atTop, y (n + 1) = A n (y n)) :
    Tendsto (fun n => (R ^ n)⁻¹ • y n) atTop (𝓝 0) := by
  have hR : 0 < R := (norm_nonneg B).trans_lt hB
  obtain ⟨q, hq, hq'⟩ := exists_between hB
  refine (summable_of_ratio_norm_eventually_le ((div_lt_one hR).mpr hq') ?_).tendsto_atTop_zero
  filter_upwards [h, hA.norm.eventually (gt_mem_nhds hq)] with n hn hn'
  have hnorm : ‖R⁻¹ • A n‖ ≤ q / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hn'.le (inv_nonneg.mpr hR.le)
  rw [hn, pow_succ, mul_inv_rev, mul_smul, ← (A n).map_smul]
  exact (R⁻¹ • A n).le_of_opNorm_le hnorm _

end Auxiliary

open Slope

variable {p : Profile} {s : Station p} {g : MatField} {massive : Bool} {T : Track}

section Window

/- We prove decay locally in the phase of the final period. Compactness of the
phase interval (in GoodBasic.tendsto) then gives the unrestricted limit. -/

variable {u : ℝ}

abbrev windowFilter (p : Profile) (u : ℝ) : Filter (ℕ × ℝ) :=
  atTop ×ˢ 𝓝[uIcc 0 p.P] u

def finalTime (p : Profile) (w : ℕ × ℝ) := p.a w.1 + w.2

lemma window_snd : Tendsto Prod.snd (windowFilter p u) (𝓝 u) :=
  tendsto_snd.mono_right nhdsWithin_le_nhds

lemma dom_ev (T : Track) : ∀ᶠ t in atTop, t ∈ T.dom :=
  eventually_ge_atTop _

variable {ρ : ℝ} (hg : GoodBasic p s g ρ) (h : Tracks p s g massive T)

include hg in
lemma finalTime_tendsto : Tendsto (finalTime p) (windowFilter p u) atTop :=
  (hg.a_tendsto.comp tendsto_fst).atTop_add window_snd

include h in
lemma track_window (hu : u ∈ uIcc 0 p.P) :
    Tendsto (fun w => T.η (finalTime p w)) (windowFilter p u) (𝓝 (s.red u)) :=
  (h.track _ hu).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end Window

section Growth

/-- A variation in slope data propagated from a fixed time. -/
def Y (g : MatField) (T : Track) (a : ℝ) (v : Z) (t : ℝ) : Z :=
  Dflow g a (T.η a) t v

variable {ρ : ℝ} (hg : GoodBasic p s g ρ) (h : Tracks p s g massive T) {a t u : ℝ}

include h in
lemma Y_apply [Slope.API] (ha : a ∈ T.dom) (ht : t ∈ T.dom) (hu : u ∈ T.dom) (v : Z) :
    Y g T a v u = Dflow g t (T.η t) u (Y g T a v t) := by
  rw [← h.flow_eq a ha t ht]
  exact DFunLike.congr_fun ((h.lives a ha t ht).Dflow_flow (h.lives a ha u hu)).symm v

include hg h

lemma Y_seam [Slope.API] (ha : a ∈ T.dom) (v : Z) :
    Tendsto (fun n => (s.R ^ n)⁻¹ • Y g T a v (p.a n)) atTop (𝓝 0) := by
  have hd := ((hg.tends_step hg.stays).fderiv_right (zero_add 1).le).tendsto_apply h.track_seam
  apply decay _ hd hg.D_lt
  have he := hg.a_tendsto.eventually (dom_ev T)
  filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with n h₁ h₂
  exact Y_apply h ha h₁ h₂ v

lemma tendsto_Dflow_window [Slope.API] (hu : u ∈ uIcc 0 p.P) :
    Tendsto (fun w => Dflow g (p.a w.1) (T.η (p.a w.1)) (finalTime p w))
      (windowFilter p u) (𝓝 (Dflow s.g 0 s.z u)) := by
  have ht := (hg.stays.lives.sub hu).tendsto_Dflow
    (((hg.stays.along hg.conv).sub hu).reindex tendsto_fst)
    tendsto_const_nhds (h.track_seam.comp tendsto_fst)
    (window_snd (p := p) (u := u))
  refine ht.congr fun w => ?_
  rw [Station.window, Dflow_window (hg.scale _).ne', add_zero]
  rfl

/-- Through an arbitrary last partial period the same inflated rate works. -/
lemma Y_window [Slope.API] (ha : a ∈ T.dom) (hu : u ∈ uIcc 0 p.P) (v : Z) :
    Tendsto (fun w => (s.R ^ w.1)⁻¹ • Y g T a v (finalTime p w)) (windowFilter p u) (𝓝 0) := by
  rw [← (Dflow s.g 0 s.z u).map_zero]
  have hc : Continuous (fun w : (Z →L[ℝ] Z) × Z => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((hc.tendsto _).comp
    ((tendsto_Dflow_window hg h hu).prodMk_nhds ((Y_seam hg h ha v).comp tendsto_fst))).congr' ?_
  filter_upwards [(hg.a_tendsto.comp tendsto_fst).eventually (dom_ev T),
    (finalTime_tendsto hg).eventually (dom_ev T)] with w h₁ h₂
  rw [Y_apply h ha h₁ h₂]
  exact (Dflow g _ _ _).map_smul _ _

end Growth

section Volume

/-- Insert the spatial part of a variation in the slope state. -/
def insertX : Z →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((0 : Z →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ..))

/-- Position variation agrees with stopped variation modulo the tangent. -/
def Stopped (T : Track) (t : ℝ) (J : V 4) (y : Z) : Prop :=
  J = J 0 • vec (T.η t) + insertX y

variable {ρ : ℝ} (hg : GoodBasic p s g ρ) (h : Tracks p s g massive T) {u : ℝ}

def winMat {p : Profile} (g : MatField) (s : Station p) (T : Track) (w : ℕ × ℝ) : Mat 4 4 :=
  s.window g w.1 (pos w.2 (T.η (finalTime p w)))

include hg in
lemma winMat_scale (T : Track) (w : ℕ × ℝ) :
    g (T.pos (finalTime p w)) = s.L w.1 ^ 2 • winMat g s T w := by
  unfold winMat Station.window Coord.window
  rw [smul_inv_smul₀ (pow_ne_zero _ (hg.scale _).ne')]
  congr 1
  let x := (T.η (finalTime p w)).1
  have he : (finalTime p w, x) = (p.a w.1, 0) + (w.2, x) := Prod.ext rfl (zero_add _).symm
  exact (congrArg (txCLE 3) he).trans (map_add ..)

include hg h

open scoped Matrix.Norms.Elementwise in
lemma winMat_tendsto (hu : u ∈ uIcc 0 p.P) :
    Tendsto (winMat g s T) (windowFilter p u) (𝓝 (s.g (s.pos u))) := by
  have hp : Tendsto (fun w => pos w.2 (T.η (finalTime p w))) (windowFilter p u) (𝓝 (s.pos u)) :=
    ((txCLE 3).continuous.tendsto (u, (s.red u).1)).comp
      (window_snd.prodMk_nhds (track_window h hu).fst_nhds)
  have hc := (hg.conv u hu (s.red u).1 (hg.stays.mem _ hu)).tends.tendsto
  have hresult := hc.comp (tendsto_fst.prodMk hp)
  exact hresult

lemma factor_tendsto {k : ℕ} (hk : (if massive then 2 else 1) ≤ k) :
    Tendsto (fun w => factor massive k (s.L w.1)
      (s.R ^ w.1) (T.speed (finalTime p w))) (windowFilter p u) (𝓝 0) := by
  have hr := Ratio.geom (zero_lt_one.trans hg.R_one)
  cases massive
  · have h0 := ((hg.ratio_L.mul hr).tendsto_zero hg.slow).pow k
    rw [zero_pow (by exact Nat.ne_zero_of_lt hk)] at h0
    exact h0.comp tendsto_fst
  · have hR := zero_lt_one.trans hg.R_one
    have hj : ρ ^ (k+1) * s.R ^ k < s.θ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k from hk)
      rw [show 2 + j + 1 = 3 + j by omega, pow_add, pow_add, mul_mul_mul_comm,
        ← mul_pow]
      exact (mul_le_of_le_one_right
        (mul_nonneg (pow_nonneg hg.ρ_pos.le _) (pow_nonneg hR.le _))
        (pow_le_one₀ (mul_nonneg hg.ρ_pos.le hR.le) hg.slow.le)).trans_lt hg.jac
    have h0 := (((hg.ratio_L.pow (k+1)).mul (hr.pow k)).div h.speed_ratio).tendsto_zero
      ((div_lt_one hg.θ_pos).mpr hj)
    have hp : ∀ᶠ w in windowFilter p u, 0 < T.speed (p.a w.1) :=
      tendsto_fst.eventually h.speed_ratio.pos
    let b (w : ℕ × ℝ) := T.speed (p.a w.1) / T.speed (finalTime p w)
    have hb : IsBoundedUnder (· ≤ ·) (windowFilter p u) (Norm.norm ∘ b) := by
      obtain ⟨C, _, hC⟩ := h.speed_track
      refine ⟨C, ?_⟩
      change ∀ᶠ w in windowFilter p u, ‖b w‖ ≤ C
      filter_upwards [hp, (finalTime_tendsto hg).eventually (dom_ev T),
        tendsto_fst.eventually hC, tendsto_snd self_mem_nhdsWithin] with w hw ht hCw hu
      have hpos := h.speed_pos _ ht
      rw [Real.norm_of_nonneg (div_nonneg hw.le hpos.le)]
      exact (div_le_iff₀ hpos).mpr (hCw _ hu)
    refine ((h0.comp tendsto_fst).zero_mul_isBoundedUnder_le hb).congr' ?_
    filter_upwards [hp] with w hw
    exact div_mul_div_cancel₀ hw.ne'

/-- Normal volumes vanish, given agreement modulo the tangent with linearized
slope flow from a fixed time. -/
lemma volume [Slope.API] {a : ℝ} (ha : a ∈ T.dom)
    {k : ℕ} (hk : (if massive then 2 else 1) ≤ k)
    (J : ℝ → Fin k → V 4)
    (v : Fin k → Z)
    (hJ : ∀ᶠ t in atTop, ∀ i, Stopped T t (J t i) (Y g T a (v i) t) ∧
      bil (g (T.pos t)) (vec (T.η t)) (J t i) = 0 ∧
      bil (g (T.pos t)) (J t i) (vec (T.η t)) = 0) :
    Tendsto (fun t => (gm (g (T.pos t)) (J t)).det) atTop (𝓝 0) := by
  refine hg.tendsto ?_
  intro u hu
  have hvec : Tendsto (fun w => vec (T.η (finalTime p w)))
      (windowFilter p u) (𝓝 (vec (s.red u))) :=
    ((txCLE 3).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (track_window h hu).snd_nhds)
  let X (w : ℕ × ℝ) i := insertX ((s.R ^ w.1)⁻¹ • Y g T a (v i) (finalTime p w))
  have hX : Tendsto X (windowFilter p u) (𝓝 (fun _ => insertX 0)) :=
    tendsto_pi_nhds.mpr fun i => (insertX.continuous.tendsto _).comp (Y_window hg h ha hu (v i))
  have hdata := (winMat_tendsto hg h hu).prodMk_nhds (hvec.prodMk_nhds hX)
  have hs := ((continuous_shape massive).tendsto _).comp hdata
  have hf := ((factor_tendsto (u := u) hg h hk).pow 2).mul hs
  rw [sq (0 : ℝ), zero_mul, zero_mul] at hf
  refine hf.congr' ?_
  filter_upwards [(finalTime_tendsto hg).eventually ((dom_ev T).and hJ)] with w hw
  let t := finalTime p w
  have hx (i) : J t i = J t i 0 • vec (T.η t) + s.R ^ w.1 • X w i := by
    unfold X
    rw [← map_smul, smul_inv_smul₀ (pow_ne_zero _ (zero_lt_one.trans hg.R_one).ne')]
    exact (hw.2 i).1
  have he := gram_formula massive (winMat_scale hg T w) hx
    (fun i => (hw.2 i).2.1) (fun i => (hw.2 i).2.2)
    (h.speed_pos t hw.1).ne' (h.norm t hw.1)
  rw [Fintype.card_fin] at he
  exact he.symm

end Volume

section Flow

variable [Slope.API] {a : ℝ} {z : Z} {t : ℝ}

/-- Nearby existence with moving start. -/
lemma eventually_lives {α : Type} {l : Filter α} {a' t' : α → ℝ} {z' : α → Z}
    (h : Lives g a z t) (ha : Tendsto a' l (𝓝 a)) (hz : Tendsto z' l (𝓝 z))
    (ht : Tendsto t' l (𝓝 t)) :
    ∀ᶠ i in l, Lives g (a' i) (z' i) (t' i) :=
  (ha.prodMk_nhds (hz.prodMk_nhds ht)) ((evol_good g).isOpen_flowSet.mem_nhds h)

lemma diff_flowMap (h : Lives g a z t) :
    DifferentiableAt ℝ (evol g).flowMap (a, z, t) :=
  h.contDiffAt.differentiableAt one_ne_zero

lemma diff_flow (h : Lives g a z t) :
    DifferentiableAt ℝ (fun w : Z × ℝ => flow g a w.1 w.2) (z, t) :=
  DifferentiableAt.comp (z, t) (f := fun w => (a, w)) (diff_flowMap h)
    ((differentiableAt_const _).prodMk differentiableAt_id)

end Flow

section Variation

def posCL : ℝ × Z →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.fst ..))

variable (h : Tracks p s g massive T) {a t : ℝ}

include h in
lemma deriv_position [Slope.API] (ha : a ∈ T.dom) (ht : t ∈ T.dom)
    {z : ℝ → Z} {b : ℝ → ℝ} {v : Z} {c : ℝ}
    (hz : z 0 = T.η a) (hb : b 0 = t)
    (hz' : HasDerivAt z v 0) (hb' : HasDerivAt b c 0) :
    HasDerivAt (fun u => pos (b u) (flow g a (z u) (b u)))
      (c • vec (T.η t) + insertX (Y g T a v t)) 0 := by
  have hl := h.lives _ ha _ ht
  have hd := deriv_along hz hb (diff_flow hl) hl.deriv hz' hb'
  rw [h.flow_eq a ha t ht] at hd
  let d := rhs g (t, T.η t)
  let y := Y g T a v t
  have hp : posCL (c, c • d + y) = c • vec (T.η t) + insertX y := by
    have he : (c, c • d + y) = c • ((1 : ℝ), d) + (0, y) :=
      Prod.ext ((mul_one c).symm.trans (add_zero _).symm) rfl
    rw [he, map_add, map_smul]
    rfl
  rw [← hp]
  have hd' := posCL.hasFDerivAt.comp_hasDerivAt 0 (hb'.prodMk hd)
  exact hd'

lemma vel_time (T : Track) (a : ℝ) : T.vel a 0 = (T.speed a)⁻¹ :=
  mul_one _

include h in
lemma state_track (ha : a ∈ T.dom) : state (T.pos a) (T.vel a) = T.η a := by
  have he : sp (T.vel a) = (T.speed a)⁻¹ • (T.η a).2 := by
    change (T.speed a)⁻¹ • sp (tx 1 (T.η a).2) = _
    rw [sp_tx]
  unfold state Track.pos pos
  rw [vel_time, inv_inv, he, smul_inv_smul₀ (h.speed_pos a ha).ne', sp_tx]

lemma Geo_position [Slope.API] [Slope.GeoAPI] {x v : ℝ → V 4} {σ τ : ℝ}
    (hgeo : Geo g x v (uIcc σ τ)) (hp : ∀ r ∈ uIcc σ τ, 0 < v r 0)
    (hl : Lives g (x σ 0) (state (x σ) (v σ)) a) :
    x τ = pos (x τ 0)
      (flow g a (flow g (x σ 0) (state (x σ) (v σ)) a) (x τ 0)) := by
  obtain ⟨hu, he, _⟩ := hgeo.toSlope (Subset.refl _) hp
  rw [hl.flow_flow hu, he, pos_state]

include h in
lemma normalize_initial [Slope.API] [Slope.GeoAPI] (ha : a ∈ T.dom)
    {x v : ℝ → V 4} {J : V 4}
    (hx : x 0 = T.pos a) (hv : v 0 = T.vel a)
    (hx' : HasDerivAt x J 0) (hv' : DifferentiableAt ℝ v 0) :
    let z := fun u => flow g (x u 0) (state (x u) (v u)) a
    z 0 = T.η a ∧ DifferentiableAt ℝ z 0 ∧
      ∀ᶠ u in 𝓝 0, Lives g (x u 0) (state (x u) (v u)) a := by
  have ha₀ : x 0 0 = a := by rw [hx]; rfl
  have hs : state (x 0) (v 0) = T.η a := by rw [hx, hv, state_track h ha]
  have hl : Lives g (x 0 0) (state (x 0) (v 0)) a := by
    rw [ha₀, hs]
    exact h.lives _ ha _ ha
  have ha' := (hasDerivAt_pi.mp hx' 0).differentiableAt
  have hp : v 0 0 ≠ 0 := by
    rw [hv, vel_time]
    exact inv_ne_zero (h.speed_pos _ ha).ne'
  have hs' := ((contDiffAt_state (k := 1) hp).differentiableAt one_ne_zero).comp 0
    (hx'.differentiableAt.prodMk hv')
  refine ⟨?_, ?_, eventually_lives hl ha'.continuousAt hs'.continuousAt tendsto_const_nhds⟩
  · dsimp only
    rw [ha₀, hs]
    exact Evolution.flow_self ..
  · exact DifferentiableAt.comp 0 (f := fun u => (x u 0, state (x u) (v u), a))
      (diff_flowMap hl) (ha'.prodMk (hs'.prodMk (differentiableAt_const _)))

include h in
/-- Differentiating a variation, with the endpoint represented as slope
evolution from the *fixed-time* slice at `a`. The endpoint-time derivative
contributes only longitudinally. -/
lemma coordinate_stopped [Slope.API] [Slope.GeoAPI] {S : Set ℝ} (hS : S ⊆ T.dom)
    (ha : a ∈ S) (x v : ℝ → ℝ → V 4) (J : ℝ → V 4)
    (hdata : ∀ t ∈ S, x 0 (T.param t) = T.pos t ∧ v 0 (T.param t) = T.vel t ∧
      HasDerivAt (fun u => x u (T.param t)) (J t) 0 ∧
      DifferentiableAt ℝ (fun u => v u (T.param t)) 0)
    (hgeo : ∀ t ∈ S, ∀ᶠ u in 𝓝 0,
      Geo g (x u) (v u) (uIcc (T.param a) (T.param t)) ∧
      ∀ r ∈ uIcc (T.param a) (T.param t), 0 < v u r 0) :
    ∃ k : Z, ∀ t ∈ S, Stopped T t (J t) (Y g T a k t) := by
  obtain ⟨hx, hv, hx', hv'⟩ := hdata _ ha
  obtain ⟨hz, hz', hl⟩ := normalize_initial h (hS ha)
    (x := fun u => x u (T.param a)) (v := fun u => v u (T.param a)) hx hv hx' hv'
  let z := fun u => flow g (x u (T.param a) 0)
    (state (x u (T.param a)) (v u (T.param a))) a
  refine ⟨deriv z 0, ?_⟩
  intro t ht
  obtain ⟨hx, _, hx', _⟩ := hdata _ ht
  let b := fun u => x u (T.param t) 0
  have hb : b 0 = t := by unfold b; rw [hx]; rfl
  have hd := deriv_position h (hS ha) (hS ht) (z := z) (b := b) hz hb
    hz'.hasDerivAt (hasDerivAt_pi.mp hx' 0)
  have he : (fun u => x u (T.param t)) =ᶠ[𝓝 0]
      fun u => pos (b u) (flow g a (z u) (b u)) := by
    filter_upwards [hgeo t ht, hl] with u hgeo hl
    exact Geo_position hgeo.1 hgeo.2 hl
  exact hx'.unique (hd.congr_of_eventuallyEq he)

end Variation

section Ambient

variable {M : Mfd 4} {e : OpenPartialHomeomorph M (V 4)}
  {G : Lor M} {U : Set M} {γ : ℝ → Tangent M}
  (h : Lift p s g massive T e G U γ)

/-- Sending field vectors to chart coordinates at slice times. -/
def push (T : Track) (e : OpenPartialHomeomorph M (V 4)) (γ : ℝ → Tangent M)
    (J : ℝ → V 4) (t : ℝ) : V 4 :=
  jac M (flat 4) e (γ (T.param t)).base *ᵥ J (T.param t)

include h

lemma ambient_stopped [Slope.API] [Slope.GeoAPI] [ConnectAPI]
    {I : Set ℝ} (hI : I.OrdConnected) (hsub : I ⊆ T.param '' T.dom)
    {a : ℝ} (ha : a ∈ T.dom ∩ T.param ⁻¹' I)
    {J : ℝ → V 4} (hJ : G.IsJacobiOn γ J I) :
    ∃ k : Z, ∀ t ∈ T.dom ∩ T.param ⁻¹' I,
      Stopped T t (push T e γ J t) (Y g T a k t) := by
  obtain ⟨D, F, hD, hF, hcont, hgeo, hchart⟩ := hJ
  obtain ⟨hd, hdJ⟩ := hchart e (h.chart.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide))
  let x (q : ℝ × ℝ) := e (F q).base
  let v (q : ℝ × ℝ) := jac M (flat 4) e (F q).base *ᵥ (F q).vec
  have data (t) (ht : t ∈ T.dom ∩ T.param ⁻¹' I) :
      x (0, T.param t) = T.pos t ∧ v (0, T.param t) = T.vel t ∧
      HasDerivAt (fun u => x (u, T.param t)) (push T e γ J t) 0 ∧
      DifferentiableAt ℝ v (0, T.param t) := by
    obtain ⟨hdm, hf⟩ := hF _ ht.2
    have hs := h.source ht.1
    refine ⟨?_, ?_, hdJ _ ht.2 hs, ?_⟩
    · unfold x
      rw [hf]
      exact h.base ht.1
    · unfold v
      rw [hf]
      exact h.vel ht.1
    · exact ((hd _ hdm (hf.symm ▸ hs)).differentiableAt one_ne_zero).snd
  refine coordinate_stopped h.toTracks inter_subset_left ha
    (fun u r => x (u, r)) (fun u r => v (u, r)) (push T e γ J) ?_ ?_
  · intro t ht
    obtain ⟨hx, hv, hx', hv'⟩ := data _ ht
    exact ⟨hx, hv, hx', DifferentiableAt.comp (f := fun u => (u, T.param t)) 0 hv'
      (differentiableAt_id.prodMk (differentiableAt_const _))⟩
  intro t ht
  -- On the compact affine segment we can work uniformly in this chart.
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ r ∈ uIcc (T.param a) (T.param t),
      (u, r) ∈ D ∧ 0 < v (u, r) 0 ∧ (F (u, r)).base ∈ U ∧
      (F (u, r)).base ∈ e.source ∧ (G.inChart e).mat =ᶠ[𝓝 (x (u, r))] g := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro r hr
    have hrI := hI.uIcc_subset ha.2 ht.2 hr
    obtain ⟨b, hb, rfl⟩ := hsub hrI
    obtain ⟨hdm, hf⟩ := hF _ hrI
    obtain ⟨hx0, hv, _, hv'⟩ := data b ⟨hb, hrI⟩
    have hu := hf.symm ▸ h.inU hb
    have hs := hf.symm ▸ h.source hb
    have hm := hx0.symm ▸ h.metric hb
    have hp : 0 < v (0, T.param b) 0 := by
      rw [hv, vel_time]
      exact inv_pos.mpr (h.speed_pos _ hb)
    have hn := hD.mem_nhds hdm
    have hc := hcont.continuousAt hn
    have hx : ContinuousAt x (0, T.param b) :=
      ContinuousAt.comp (f := fun q => (F q).base) (e.continuousAt hs) hc
    filter_upwards [hn, (tendsto_pi_nhds.mp hv'.continuousAt 0).eventually (lt_mem_nhds hp),
      hc (h.regular.isOpen.mem_nhds hu), hc (e.open_source.mem_nhds hs),
      hx.eventually hm.eventuallyEq_nhds] with q h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  filter_upwards [he] with u hu
  refine ⟨?_, fun r hr => (hu r hr).2.1⟩
  have hg := (hgeo u).mono (fun r hr => (hu r hr).1)
  exact (geoOn_iff h.chart
    (fun r hr => (hu r hr).2.2.2.1)
    (fun r hr => h.regular.isMetricAt (hu r hr).2.2.1)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r hr => (hu r hr).2.2.2.2)).mp hg

lemma push_bil (J K : ℝ → V 4) {t} (ht : t ∈ T.dom) :
    bil (g (T.pos t)) (push T e γ J t) (push T e γ K t) =
    bil (G.mat (γ (T.param t)).base) (J (T.param t)) (K (T.param t)) :=
  h.bil ht _ _

lemma push_normal (J : ℝ → V 4) {t} (ht : t ∈ T.dom)
    (hn : bil (G.mat (γ (T.param t)).base) (γ (T.param t)).vec (J (T.param t)) = 0 ∧
      bil (G.mat (γ (T.param t)).base) (J (T.param t)) (γ (T.param t)).vec = 0) :
    bil (g (T.pos t)) (vec (T.η t)) (push T e γ J t) = 0 ∧
      bil (g (T.pos t)) (push T e γ J t) (vec (T.η t)) = 0 := by
  let K := fun s => (γ s).vec
  have hv : T.speed t • push T e γ K t = vec (T.η t) := by
    have he : push T e γ K t = T.vel t := h.vel ht
    rw [he]
    exact smul_inv_smul₀ (h.speed_pos _ ht).ne' _
  have h₁ := (push_bil h K J ht).trans hn.1
  have h₂ := (push_bil h J K ht).trans hn.2
  rw [← hv, bil_smul_left, bil_smul_right, h₁, h₂, mul_zero]
  exact ⟨rfl, rfl⟩

lemma collapse [Slope.API] [Slope.GeoAPI] [ConnectAPI] {ρ : ℝ} (hg : GoodBasic p s g ρ) :
    G.JacobiCollapse massive (T.param T.t₀) γ := by
  intro b hb hb0 d hd J hJ hn
  have hsub : Ioo b 0 ⊆ T.param '' T.dom := by
    rw [h.image]
    exact fun r hr => ⟨hb.trans hr.1.le, hr.2⟩
  have hev : ∀ᶠ t in atTop, t ∈ T.dom ∩ T.param ⁻¹' Ioo b 0 :=
    (dom_ev T).and (h.limit (Ioo_mem_nhdsLT hb0))
  obtain ⟨a, ha⟩ := hev.exists
  choose k hk using fun i => ambient_stopped h ordConnected_Ioo hsub ha (hJ i)
  let X (t) (i : Fin d) := push T e γ (J i) t
  have hv := volume hg h.toTracks ha.1 hd X k (hev.mono fun t ht i =>
    ⟨hk i t ht, push_normal h (J i) ht.1 (hn i _ ht.2)⟩)
  rw [← h.map, tendsto_map'_iff]
  refine hv.congr' ?_
  filter_upwards [dom_ev T] with t ht
  exact congrArg Matrix.det (Matrix.ext fun i j => push_bil h (J i) (J j) ht)

end Ambient
end Jacobi
end

public theorem mkJacobiAPI [Slope.API] [Slope.GeoAPI] [ConnectAPI] :
    Emitter.JacobiAPI where
  jacobiCollapse h := Emitter.Jacobi.collapse h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.mkJacobiAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
