module

public import OAI.MathematicalPhysics.NewtonianGravity.Analytic
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import OAI.MathematicalPhysics.NewtonianGravity.Integral

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Filter Set Asymptotics
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι κ : Type}

/-! ## The power scale and reindexing -/

structure Batch (ι : Type) where
  l : Filter ι
  T : ι → ℝ
  ge (i) : 1 ≤ T i
  large : Tendsto T l atTop

namespace Batch

variable (b : Batch ι)

/-- Pull back along a family tending to this one. -/
def pull {l' : Filter κ} {a : κ → ι} (ha : Tendsto a l' b.l) : Batch κ :=
  ⟨l', fun j => b.T (a j), fun _ => b.ge _, b.large.comp ha⟩

def wide (s : ι → Set κ) : Batch (ι × κ) :=
  b.pull (OAI.MathematicalPhysics.NewtonianGravity.wide_fst (s := s))

def around (E : Type) [TopologicalSpace E] [Zero E] : Batch (ι × E) :=
  b.pull (tendsto_fst (g := 𝓝 (0 : E)))

def restrict (l : Filter ι) (hl : l ≤ b.l) : Batch ι :=
  b.pull (tendsto_id'.mpr hl)

/-- Power scale. -/
def p (k : ℤ) (i : ι) : ℝ := b.T i ^ k

lemma T_pos (i) : 0 < b.T i := one_pos.trans_le (b.ge _)
lemma pos (k i) : 0 < b.p k i := zpow_pos (b.T_pos _) _
lemma p_zero (i) : b.p 0 i = 1 := zpow_zero _
lemma p_zero' : b.p 0 = fun _ => 1 := funext b.p_zero
lemma p_one (i) : b.p 1 i = b.T i := zpow_one _
lemma p_add (k m i) : b.p (k + m) i = b.p k i * b.p m i :=
  zpow_add₀ (b.T_pos _).ne' _ _
lemma p_neg (k i) : b.p (-k) i = (b.p k i)⁻¹ := zpow_neg _ _
lemma p_sub (k m i) : b.p (k - m) i = b.p k i / b.p m i :=
  zpow_sub₀ (b.T_pos _).ne' _ _
lemma norm (k i) : ‖b.p k i‖ = b.p k i := Real.norm_of_nonneg (b.pos _ _).le
lemma le {k m} (h : k ≤ m) (i) : b.p k i ≤ b.p m i := zpow_right_mono₀ (b.ge _) h

lemma big {k m} (h : k ≤ m) : b.p k =O[b.l] b.p m :=
  isBigO_of_le _ fun i => by rw [b.norm, b.norm]; exact b.le h i

lemma vanish {k} (h : k < 0) : Tendsto (b.p k) b.l (𝓝 0) :=
  (b.big (show k ≤ -1 from Int.le_sub_one_of_lt h)).trans_tendsto <|
    b.large.inv_tendsto_atTop.congr (fun _ => (zpow_neg_one _).symm)

lemma little {k m} (h : k < m) : b.p k =o[b.l] b.p m :=
  (isLittleO_iff_tendsto' (Eventually.of_forall fun _ e => ((b.pos _ _).ne' e).elim)).mpr
    ((b.vanish (sub_neg.mpr h)).congr (b.p_sub k m))

lemma eventually_lt {E : Type} [Norm E] {f : ι → E} {k} (hf : f =o[b.l] b.p k) :
    ∀ᶠ i in b.l, ‖f i‖ < b.p k i :=
  (lt_of_littleO hf (.of_forall (b.pos k)) one_pos).mono
    fun _ h => h.trans_eq (one_mul _)

lemma absorb {E : Type} [Norm E] {f : ι → E} {k m} (hf : f =O[b.l] b.p k) (h : k < m) :
    ∀ᶠ i in b.l, ‖f i‖ < b.p m i :=
  b.eventually_lt (hf.trans_isLittleO (b.little h))

lemma absorb_const {k m} (C : ℝ) (h : k < m) :
    ∀ᶠ i in b.l, C * b.p k i < b.p m i :=
  (b.absorb ((isBigO_refl _ _).const_mul_left C) h).mono fun _ hi =>
    (le_abs_self _).trans_lt hi

lemma absorb_small {k m C} (hC : 0 < C) (h : k < m) :
    ∀ᶠ i in b.l, b.p k i < C * b.p m i :=
  (b.absorb_const _ h).mono fun _ hi => (inv_mul_lt_iff₀ hC).mp hi

lemma negligible {k} (h : k < 0) : b.p k =o[b.l] (1 : ι → ℝ) := by
  have := b.little h
  rw [b.p_zero'] at this
  exact this

lemma big_of_le {E : Type} [Norm E] {f : ι → E} {k}
    (hf : ∀ᶠ i in b.l, ‖f i‖ ≤ b.p k i) : f =O[b.l] b.p k :=
  isBigO_iff.mpr ⟨1, hf.mono (by intro i hi; rw [one_mul, b.norm]; exact hi)⟩

/-! ## Radius-one analytic estimates -/

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Analytic bound in power units. -/
def Est (k : ℤ) (f : ι → E → F) : Prop :=
  AEst b.l (fun _ => 0) (fun _ => 1) f (b.p k)

namespace Est

variable {b} {k m : ℤ} {f f' : ι → E → F}

lemma raw (h : b.Est k f) : AEst b.l (fun _ => 0) (fun _ => 1) f (b.p k) := h

lemma raise (h : b.Est k f) (hm : k ≤ m) : b.Est m f :=
  h.raw.mono (b.big hm)

lemma congr (h : b.Est k f)
    (he : ∀ᶠ z in b.l ×ˢ 𝓝 0, f' z.1 z.2 = f z.1 z.2) : b.Est k f' :=
  h.raw.congr (by rwa [near_const])

lemma congr' (h : b.Est k f)
    (he : ∀ᶠ i in b.l, ∀ y, f' i y = f i y) : b.Est k f' :=
  h.congr ((tendsto_fst.eventually he).mono fun _ hi => hi _)

lemma reindex (h : b.Est k f) {a : κ → ι} {l' : Filter κ} (ha : Tendsto a l' b.l) :
    (b.pull ha).Est k (fun j => f (a j)) :=
  h.raw.reindex ha

lemma ultra (h : ∀ u : Ultrafilter ι, ∀ hu : ↑u ≤ b.l,
    (b.restrict u hu).Est k f) : b.Est k f :=
  AEst.ultra h

lemma big (h : b.Est k f) : (fun i => f i 0) =O[b.l] b.p k :=
  h.raw.isBigO

lemma lt (h : b.Est k f) (hm : k < m) :
    ∀ᶠ i in b.l, ‖f i 0‖ < b.p m i := b.absorb h.big hm

lemma vanish (h : b.Est k f) (hk : k < 0) : Tendsto (fun i => f i 0) b.l (𝓝 0) :=
  h.big.trans_tendsto (b.vanish hk)

lemma analytic (h : b.Est k f) :
    ∀ᶠ z in b.l ×ˢ 𝓝 0, AnalyticAt ℝ (f z.1) z.2 := by
  rw [← near_const]
  exact h.raw.analyticAt

lemma analytic_center (h : b.Est k f) :
    ∀ᶠ i in b.l, AnalyticAt ℝ (f i) 0 :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h.analytic

lemma around (h : b.Est k f) :
    (b.around E).Est k (fun z y => f z.1 (z.2 + y)) := by
  have hn := h.raw.near
  rw [near_const] at hn
  apply AEst.translate
  simp only [add_zero]
  exact hn

lemma small_move (h : b.Est 0 f) :
    Tendsto (fun z => f z.1 z.2 - f z.1 0) (b.l ×ˢ 𝓝 0) (𝓝 0) := by
  have hm := h.raw.littleO
  rw [near_const, p_zero'] at hm
  exact (isLittleO_one_iff ℝ).mp hm

lemma neg (h : b.Est k f) :
    b.Est k (fun i y => -f i y) :=
  h.raw.neg

lemma add (h : b.Est k f) (h' : b.Est k f') :
    b.Est k (fun i y => f i y + f' i y) :=
  h.raw.add h'

lemma add_max (h : b.Est k f) (h' : b.Est m f') :
    b.Est (max k m) (fun i y => f i y + f' i y) :=
  (h.raise (le_max_left ..)).add (h'.raise (le_max_right ..))

lemma sub (h : b.Est k f) (h' : b.Est k f') :
    b.Est k (fun i y => f i y - f' i y) :=
  h.raw.sub h'

lemma sub_max (h : b.Est k f) (h' : b.Est m f') :
    b.Est (max k m) (fun i y => f i y - f' i y) :=
  (h.raise (le_max_left ..)).sub (h'.raise (le_max_right ..))

lemma pair {g : ι → E → G} (h : b.Est k f) (h' : b.Est k g) :
    b.Est k (fun i y => (f i y, g i y)) :=
  h.raw.prodMk h'

lemma pair_max {g : ι → E → G} (h : b.Est k f) (h' : b.Est m g) :
    b.Est (max k m) (fun i y => (f i y, g i y)) :=
  (h.raise (le_max_left ..)).pair (h'.raise (le_max_right ..))

lemma fst {f : ι → E → F × G} (h : b.Est k f) :
    b.Est k (fun i y => (f i y).1) :=
  h.raw.fst

lemma snd {f : ι → E → F × G} (h : b.Est k f) :
    b.Est k (fun i y => (f i y).2) :=
  h.raw.snd

lemma clm (h : b.Est k f) (A : F →L[ℝ] G) :
    b.Est k (fun i y => A (f i y)) := h.raw.clm A

lemma bilin {g : ι → E → G} (h : b.Est k f) (B : F →L[ℝ] G →L[ℝ] H)
    (h' : b.Est m g) :
    b.Est (k + m) (fun i y => B (f i y) (g i y)) := by
  rw [Est, funext (b.p_add k m)]
  exact h.raw.bilin B h'

lemma apply {A : ι → E → F →L[ℝ] G} (ha : b.Est k A) (h : b.Est m f) :
    b.Est (k + m) (fun i y => A i y (f i y)) := by
  rw [Est, funext (b.p_add k m)]
  exact ha.raw.clm_apply h

lemma smul {s : ι → E → ℝ} (hs : b.Est k s) (h : b.Est m f) :
    b.Est (k + m) (fun i y => s i y • f i y) := by
  rw [Est, funext (b.p_add k m)]
  exact hs.raw.smul h

lemma mul {f g : ι → E → ℝ} (hf : b.Est k f) (hg : b.Est m g) :
    b.Est (k + m) (fun i y => f i y * g i y) := hf.smul hg

lemma comp {g : ι → G → E} (h : b.Est k f) (hg : b.Est 0 g)
    (h0 : Tendsto (fun i => g i 0) b.l (𝓝 0)) :
    b.Est k (fun i y => f i (g i y)) := by
  rw [Est, p_zero'] at hg
  refine (h.raw.move ?_).comp hg
  simpa only [sub_zero] using ((isLittleO_one_iff ℝ).mpr h0)

protected lemma fderiv (h : b.Est k f) :
    b.Est k (fun i => fderiv ℝ (f i)) := by
  simpa only [Est, div_one] using h.raw.fderiv

end Est

lemma e_zero (k : ℤ) : b.Est k (fun _ (_ : E) => (0 : F)) :=
  AEst.zero (.of_forall fun _ => one_pos)

lemma e_const {k} {x : ι → F} (hx : x =O[b.l] b.p k) :
    b.Est k (fun i (_ : E) => x i) :=
  AEst.const (.of_forall fun _ => one_pos) hx

lemma e_fixed (z : F) : b.Est 0 (fun _ (_ : E) => z) := by
  apply b.e_const
  rw [p_zero']
  exact isBigO_const_const z one_ne_zero _

lemma e_p (k : ℤ) : b.Est k (fun i (_ : E) => b.p k i) :=
  b.e_const (isBigO_refl ..)

lemma e_id : b.Est 0 (fun _ (y : E) => y) := by
  rw [Est, p_zero']
  exact AEst.id (.of_forall fun _ => one_pos) (isBigO_zero ..)

namespace Est

variable {b} {k m : ℤ} {f : ι → E → F}

lemma pre (h : b.Est k f) (A : G →L[ℝ] E) : b.Est k (fun i y => f i (A y)) :=
  h.comp (b.e_id.clm A) (by simpa only [map_zero] using tendsto_const_nhds)

lemma first (h : b.Est k f) : b.Est k (fun i (z : E × G) => f i z.1) :=
  (h.pre (.fst ℝ E G) :)

lemma second (h : b.Est k f) : b.Est k (fun i (z : G × E) => f i z.2) :=
  (h.pre (.snd ℝ G E) :)

lemma scale (h : b.Est k f) (m : ℤ) : b.Est (m + k) (fun i y => b.p m i • f i y) :=
  (b.e_p m).smul h

lemma clm_comp {A : ι → E → G →L[ℝ] H} {B : ι → E → F →L[ℝ] G}
    (h : b.Est k A) (h' : b.Est m B) :
    b.Est (k + m) (fun i y => (A i y).comp (B i y)) :=
  h.bilin (ContinuousLinearMap.compL ℝ F G H) h'

lemma clm_flip {A : ι → E → F →L[ℝ] G →L[ℝ] H}
    (h : b.Est k A) : b.Est k (fun i y => (A i y).flip) :=
  (h.clm (G := G →L[ℝ] F →L[ℝ] H)
    (ContinuousLinearMap.flipₗᵢ ℝ F G H).toContinuousLinearEquiv.toContinuousLinearMap :)

lemma clm_prod {A : ι → E → F →L[ℝ] G} {B : ι → E → F →L[ℝ] H}
    (h : b.Est k A) (h' : b.Est k B) :
    b.Est k (fun i y => (A i y).prod (B i y)) :=
  ((h.pair h').clm (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap :)

lemma range_sum {s : ι → ℕ} {f : ι → ℕ → E → F}
    (h : (b.wide fun i => ↑(Finset.range (s i))).Est k (fun z => f z.1 z.2))
    (hs : ∀ᶠ i in b.l, s i ≤ b.p m i) :
    b.Est (m + k) (fun i y => ∑ j ∈ Finset.range (s i), f i j y) := by
  refine (AEst.sum_wide (l := b.l) (x := fun _ => (0 : E)) (w := fun i _ => b.p k i)
    (S := fun i => Finset.range (s i)) (f := f)
    (r := fun _ => 1) (.of_forall fun _ => one_pos) h).mono ?_
  apply b.big_of_le
  filter_upwards [hs] with i hi
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_pos (b.pos _ _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (b.pos _ _).le), p_add]
  exact mul_le_mul_of_nonneg_right hi (b.pos _ _).le

/-! Extract partial derivatives in narrow directions by testing with an extra input. -/

open ContinuousLinearMap

lemma partial_right {g : ι → E × G → F} (h : b.Est k g) :
    b.Est k (fun i z => fderiv ℝ (fun w => g i (z, w)) 0) := by
  let l := inl ℝ E G
  let r := inr ℝ E G
  have he := (h.fderiv.pre l).clm_comp (b.e_fixed r)
  rw [add_zero] at he
  apply he.congr
  have hl : Tendsto (fun z : ι × E => (z.1, l z.2)) (b.l ×ˢ 𝓝 0) (b.l ×ˢ 𝓝 0) :=
    tendsto_fst.prodMk ((by simpa only [map_zero] using l.continuous.tendsto 0 :
      Tendsto l (𝓝 0) (𝓝 0)).comp tendsto_snd)
  filter_upwards [hl.eventually h.analytic] with z hz
  have hd : HasFDerivAt (fun w => (z.2, w)) r 0 :=
    (hasFDerivAt_const z.2 (0 : G)).prodMk (hasFDerivAt_id _)
  exact (hz.differentiableAt.hasFDerivAt.comp 0 hd).fderiv

/-- Derivative estimate from rescaled test. -/
lemma partial_cost {g : ι → E → G → F}
    (h : b.Est k (fun i (z : E × G) => g i z.1 (b.p (-m) i • z.2))) :
    b.Est (m + k) (fun i z => fderiv ℝ (g i z) 0) := by
  apply (h.partial_right.scale m).congr'
  -- derivative under a scalar linear equivalence (no regularity assumed)
  refine Eventually.of_forall fun i z => ?_
  dsimp only
  rw [fderiv_comp_smul, smul_zero, p_neg, smul_inv_smul₀ (b.pos _ _).ne']

/-- Gain for radial vanishing. -/
lemma radial [CompleteSpace F] {g : ι → E × ℝ → F} {n : ℕ}
    (h : b.Est k g)
    (hz : ∀ᶠ z in b.l ×ˢ 𝓝 0,
      ∀ j < n, deriv^[j] (fun t => g z.1 (z.2, t)) 0 = 0)
    (hm : m < 0) :
    b.Est (k + m * n) (fun i y => g i (y, b.p m i)) := by
  have e : b.p (k + m * n) = fun i => b.p k i * b.p m i ^ n := by
    funext i
    rw [b.p_add]
    congr 1
    exact (zpow_mul _ _ _).trans (zpow_natCast ..)
  rw [Est, e]
  refine AEst.radial h ?_ (b.vanish hm)
  simp only [near_const, iteratedDeriv_eq_iterate]
  exact hz

lemma variation [CompleteSpace F] {g : ι → E × ℝ → F} (h : b.Est k g) (hm : m < 0) :
    b.Est (k + m) (fun i y => g i (y, b.p m i) - g i (y, 0)) := by
  have h' : b.Est k (fun i (z : E × ℝ) => g i (z.1, 0)) :=
    (h.pre ((inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)) :)
  refine ((h.sub h').radial (n := 1) ?_ hm).raise (by omega)
  refine Eventually.of_forall fun z j hj => ?_
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  exact sub_self _

/-- Variation under a small change of input. The outer function is
estimated at the unperturbed centers with radius `T^a`. -/
lemma change_input {a : ℤ} {ϕ ψ : ι → E → G} {g : ι → G → F}
    (hg : AEst b.l (fun i => ϕ i 0) (b.p a) g (b.p k))
    (hϕ : b.Est a (fun i y => ϕ i y - ϕ i 0))
    (hψ : b.Est m (fun i y => ψ i y - ϕ i y)) (hm : m < a) :
    b.Est (k + (m - a)) (fun i y => g i (ψ i y) - g i (ϕ i y)) := by
  rw [← add_sub_assoc, Est, funext (b.p_sub _ a), funext (b.p_add k m)]
  exact hg.mov.comp_sub hϕ hψ (b.little hm)

end Est
end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
