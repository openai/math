module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Smooth secant calculus

`SecantAt`: families of *pairs* of fields `(f i, g i)` converging to a field `h`,
with convergence of `(g i - f i)/(t i)` to another field `d`. Convergence is local
`TendsCAt` at a point in the field domain. This represents a first variation `d` of `h`,
without needing a smooth parameter space.

See the `SecantAt` namespace for rules propagating this property, e.g. `pre`, `post`,
`andThen`, `fderiv_right`, and `path` (secants from paths).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*} {l : Filter ι} {t : ι → ℝ} {k m : ℕ∞ω}

/-- A nonvanishing step tending to zero (recorded for convenient passing around). -/
structure SecantStep (l : Filter ι) (t : ι → ℝ) : Prop where
  ne : ∀ᶠ i in l, t i ≠ 0
  small : Tendsto t l (𝓝 0)

/-- Local convergence of fields and their difference quotients.

`d` represents the first variation. This is a *field*; `x` is a point in the field
domain (not in the parameter space). As for `TendsCAt`, for order ≤ ∞, testing at a
single `x` determines the jets of `h` and `d` there (to that order, if the filter
is nontrivial), but says nothing of convergence next door; for convergence on a
region test at every point. -/
structure SecantAt (k : ℕ∞ω) (l : Filter ι) (t : ι → ℝ)
    (f g : ι → E → F) (h d : E → F) (x : E) : Prop where
  step : SecantStep l t
  base : TendsCAt k l f h x
  slope : TendsCAt k l (fun i y => (t i)⁻¹ • (g i y - f i y)) d x

lemma SecantStep.reindex {ι' : Type*} {l' : Filter ι'} {a : ι' → ι}
    (ht : SecantStep l t) (ha : Tendsto a l' l) :
    SecantStep l' (fun i => t (a i)) :=
  ⟨ha.eventually ht.ne, ht.small.comp ha⟩

namespace SecantAt
open Extensions

variable {f g f' g' : ι → E → F} {h d h' d' : E → F} {x : E}

lemma ne (hf : SecantAt k l t f g h d x) : ∀ᶠ i in l, t i ≠ 0 := hf.step.ne

lemma small (hf : SecantAt k l t f g h d x) : Tendsto t l (𝓝 0) := hf.step.small

lemma right (hf : SecantAt k l t f g h d x) : TendsCAt k l g h x := by
  refine (((tendsCAt_const hf.small).smul hf.slope).add hf.base).congr ?_ ?_
  · exact (tendsto_fst.eventually hf.ne).mono fun _ hn => by
      rw [smul_inv_smul₀ hn, sub_add_cancel]
  · exact .of_forall fun y => by simp only [zero_smul, zero_add]

lemma of_slope {δ : ι → E → F} (ht : SecantStep l t)
    (hf : TendsCAt k l f h x) (hd : TendsCAt k l δ d x)
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 z.2 - f z.1 z.2 = t z.1 • δ z.1 z.2) :
    SecantAt k l t f g h d x := by
  refine ⟨ht, hf, hd.congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually ht.ne, he] with z hn hz
  rw [hz, inv_smul_smul₀ hn]

lemma congr (hf : SecantAt k l t f g h d x)
    (hf' : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = f' z.1 z.2)
    (hg' : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 z.2 = g' z.1 z.2)
    (hh' : h =ᶠ[𝓝 x] h') (hd' : d =ᶠ[𝓝 x] d') :
    SecantAt k l t f' g' h' d' x := by
  refine ⟨hf.step, hf.base.congr hf' hh', hf.slope.congr ?_ hd'⟩
  filter_upwards [hf', hg'] with z hfz hgz
  rw [hfz, hgz]

lemma congr_eventually (hf : SecantAt k l t f g h d x)
    (hf' : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = f' z.1 z.2)
    (hg' : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 z.2 = g' z.1 z.2) :
    SecantAt k l t f' g' h d x :=
  hf.congr hf' hg' .rfl .rfl

lemma congr_lim (hf : SecantAt k l t f g h d x)
    (hh' : h =ᶠ[𝓝 x] h') (hd' : d =ᶠ[𝓝 x] d') :
    SecantAt k l t f g h' d' x :=
  hf.congr (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) hh' hd'

lemma of_le (hf : SecantAt k l t f g h d x) (hm : m ≤ k) : SecantAt m l t f g h d x :=
  ⟨hf.step, hf.base.of_le hm, hf.slope.of_le hm⟩

lemma congr_step {t' : ι → ℝ} (hf : SecantAt k l t f g h d x)
    (ht : t =ᶠ[l] t') : SecantAt k l t' f g h d x := by
  refine ⟨⟨?_, hf.small.congr' ht⟩, hf.base, hf.slope.congr ?_ .rfl⟩
  · filter_upwards [hf.ne, ht] with i hi he
    exact he ▸ hi
  · filter_upwards [tendsto_fst.eventually ht] with z hz
    rw [hz]

lemma reindex {ι' : Type*} {l' : Filter ι'} {a : ι' → ι}
    (hf : SecantAt k l t f g h d x) (ha : Tendsto a l' l) :
    SecantAt k l' (fun i => t (a i)) (fun i => f (a i)) (fun i => g (a i)) h d x :=
  ⟨hf.step.reindex ha, hf.base.reindex ha, hf.slope.reindex ha⟩

lemma filter_mono {l' : Filter ι} (hf : SecantAt k l t f g h d x) (hl : l' ≤ l) :
    SecantAt k l' t f g h d x :=
  hf.reindex (tendsto_id.mono_left hl)

lemma infty (hf : ∀ N : ℕ, SecantAt N l t f g h d x) : SecantAt ∞ l t f g h d x :=
  ⟨(hf 0).step, .infty fun n => (hf n).base, .infty fun n => (hf n).slope⟩

lemma unique [NeBot l] (hf : SecantAt k l t f g h d x)
    (hf' : SecantAt m l t f g h' d' x) : d x = d' x :=
  tendsto_nhds_unique hf.slope.tendsto hf'.slope.tendsto

lemma tendsto_slope (hf : SecantAt k l t f g h d x) :
    Tendsto (fun i => (t i)⁻¹ • (g i x - f i x)) l (𝓝 (d x)) :=
  hf.slope.tendsto_apply tendsto_const_nhds

lemma eq_zero [NeBot l] (hf : SecantAt k l t f g h d x)
    (he : ∀ᶠ i in l, f i x = g i x) : d x = 0 :=
  tendsto_nhds_unique hf.tendsto_slope
    (tendsto_const_nhds.congr' (he.mono fun i hi => by simp only [hi, sub_self, smul_zero]))

/-! ## Elementary constructions -/

lemma diagonal (ht : SecantStep l t) (hf : TendsCAt k l f h x) :
    SecantAt k l t f f h (fun _ => 0) x :=
  of_slope ht hf tendsCAt_fixed (.of_forall fun _ => by rw [sub_self, smul_zero])

lemma fixed (ht : SecantStep l t) (hh : ContDiffAt ℝ k h x) :
    SecantAt k l t (fun _ => h) (fun _ => h) h (fun _ => 0) x :=
  diagonal ht hh.tendsCAt

lemma id (ht : SecantStep l t) :
    SecantAt k l t (fun _ y => y) (fun _ y => y) (fun y => y) (fun _ => 0) x :=
  diagonal ht tendsCAt_id

lemma const {a b : ι → F} {c v : F} (ht : SecantStep l t)
    (ha : Tendsto a l (𝓝 c)) (hv : Tendsto (fun i => (t i)⁻¹ • (b i - a i)) l (𝓝 v)) :
    SecantAt k l t (fun i _ => a i) (fun i _ => b i) (fun _ => c) (fun _ => v) x :=
  ⟨ht, tendsCAt_const ha, tendsCAt_const hv⟩

lemma swap (hf : SecantAt k l t f g h d x) :
    SecantAt k l t g f h (fun y => -d y) x := by
  refine ⟨hf.step, hf.right, hf.slope.neg.congr (.of_forall fun z => ?_) .rfl⟩
  rw [← smul_neg, neg_sub]

lemma prodMk {p q : ι → E → G} {r s : E → G}
    (hf : SecantAt k l t f g h d x) (hp : SecantAt k l t p q r s x) :
    SecantAt k l t (fun i y => (f i y, p i y)) (fun i y => (g i y, q i y))
      (fun y => (h y, r y)) (fun y => (d y, s y)) x :=
  ⟨hf.step, hf.base.prodMk hp.base, hf.slope.prodMk hp.slope⟩

lemma fst {p q : ι → E → F × G} {r s : E → F × G} (hp : SecantAt k l t p q r s x) :
    SecantAt k l t (fun i y => (p i y).1) (fun i y => (q i y).1)
      (fun y => (r y).1) (fun y => (s y).1) x :=
  ⟨hp.step, hp.base.fst, hp.slope.fst⟩

lemma snd {p q : ι → E → F × G} {r s : E → F × G} (hp : SecantAt k l t p q r s x) :
    SecantAt k l t (fun i y => (p i y).2) (fun i y => (q i y).2)
      (fun y => (r y).2) (fun y => (s y).2) x :=
  ⟨hp.step, hp.base.snd, hp.slope.snd⟩

lemma add (hf : SecantAt k l t f g h d x) (hf' : SecantAt k l t f' g' h' d' x) :
    SecantAt k l t (fun i y => f i y + f' i y) (fun i y => g i y + g' i y)
      (fun y => h y + h' y) (fun y => d y + d' y) x := by
  refine ⟨hf.step, hf.base.add hf'.base, (hf.slope.add hf'.slope).congr ?_ .rfl⟩
  exact .of_forall fun _ => by rw [← smul_add, add_sub_add_comm]

lemma neg (hf : SecantAt k l t f g h d x) :
    SecantAt k l t (fun i y => -f i y) (fun i y => -g i y)
      (fun y => -h y) (fun y => -d y) x := by
  refine ⟨hf.step, hf.base.neg, hf.slope.neg.congr ?_ .rfl⟩
  exact .of_forall fun _ => by rw [← smul_neg, neg_sub, neg_sub_neg]

lemma sub (hf : SecantAt k l t f g h d x) (hf' : SecantAt k l t f' g' h' d' x) :
    SecantAt k l t (fun i y => f i y - f' i y) (fun i y => g i y - g' i y)
      (fun y => h y - h' y) (fun y => d y - d' y) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hf'.neg

lemma sum {α : Type*} {p q : α → ι → E → F} {r s : α → E → F} {S : Finset α}
    (ht : SecantStep l t) (hp : ∀ j ∈ S, SecantAt k l t (p j) (q j) (r j) (s j) x) :
    SecantAt k l t (fun i y => ∑ j ∈ S, p j i y) (fun i y => ∑ j ∈ S, q j i y)
      (fun y => ∑ j ∈ S, r j y) (fun y => ∑ j ∈ S, s j y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact diagonal ht tendsCAt_fixed
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hp _ (Finset.mem_insert_self ..)).add
      (ih fun _ hk => hp _ (Finset.mem_insert_of_mem hk))

lemma clm (hf : SecantAt k l t f g h d x) (L : F →L[ℝ] G) :
    SecantAt k l t (fun i y => L (f i y)) (fun i y => L (g i y))
      (fun y => L (h y)) (fun y => L (d y)) x := by
  refine ⟨hf.step, hf.base.clm L, (hf.slope.clm L).congr ?_ .rfl⟩
  exact .of_forall fun _ => by rw [map_smul, map_sub]

section

variable {α : Type*} [Fintype α] {Y : α → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  {p q : ι → E → ∀ j, Y j} {r s : E → ∀ j, Y j}

lemma apply (hp : SecantAt k l t p q r s x) (j : α) :
    SecantAt k l t (fun i y => p i y j) (fun i y => q i y j)
      (fun y => r y j) (fun y => s y j) x :=
  hp.clm (ContinuousLinearMap.proj j)

lemma pi (ht : SecantStep l t)
    (hp : ∀ j, SecantAt k l t (fun i y => p i y j) (fun i y => q i y j)
      (fun y => r y j) (fun y => s y j) x) :
    SecantAt k l t p q r s x :=
  ⟨ht, .pi fun j => (hp j).base, .pi fun j => (hp j).slope⟩

end

/-! Bilinear rules: order of terms as in `HasFDerivAt.clm_apply`. -/

lemma clm_apply {p q : ι → E → F →L[ℝ] G} {r s : E → F →L[ℝ] G}
    (hp : SecantAt k l t p q r s x) (hf : SecantAt k l t f g h d x) :
    SecantAt k l t (fun i y => p i y (f i y)) (fun i y => q i y (g i y))
      (fun y => r y (h y)) (fun y => r y (d y) + s y (h y)) x := by
  refine ⟨hp.step, hp.base.clm_apply hf.base,
    ((hp.right.clm_apply hf.slope).add (hp.slope.clm_apply hf.base)).congr ?_ .rfl⟩
  refine .of_forall fun z => ?_
  rw [smul_apply, sub_apply, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

lemma bilinear {p q : ι → E → G} {r s : E → G}
    (hf : SecantAt k l t f g h d x) (hp : SecantAt k l t p q r s x) (B : F →L[ℝ] G →L[ℝ] H) :
    SecantAt k l t (fun i y => B (f i y) (p i y)) (fun i y => B (g i y) (q i y))
      (fun y => B (h y) (r y)) (fun y => B (h y) (s y) + B (d y) (r y)) x :=
  (hf.clm B).clm_apply hp

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {p q p' q' : ι → E → A} {r s r' s' : E → A}

lemma smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hp : SecantAt k l t p q r s x) (hf : SecantAt k l t f g h d x) :
    SecantAt k l t (fun i y => p i y • f i y) (fun i y => q i y • g i y)
      (fun y => r y • h y) (fun y => r y • d y + s y • h y) x :=
  hp.bilinear hf (ContinuousLinearMap.lsmul ℝ A)

lemma mul (hp : SecantAt k l t p q r s x) (hp' : SecantAt k l t p' q' r' s' x) :
    SecantAt k l t (fun i y => p i y * p' i y) (fun i y => q i y * q' i y)
      (fun y => r y * r' y) (fun y => r y * s' y + s y * r' y) x :=
  hp.bilinear hp' (ContinuousLinearMap.mul ℝ A)

end

/-! ## Differentiating -/

lemma fderiv_right (hf : SecantAt k l t f g h d x) (hm : m + 1 ≤ k) :
    SecantAt m l t (fun i => fderiv ℝ (f i)) (fun i => fderiv ℝ (g i))
      (fderiv ℝ h) (fderiv ℝ d) x := by
  refine ⟨hf.step, hf.base.fderiv_right hm, (hf.slope.fderiv_right hm).congr ?_ .rfl⟩
  have hk : 1 ≤ k := le_add_self.trans hm
  filter_upwards [hf.base.eventually_differentiableAt hk, hf.right.eventually_differentiableAt hk]
    with z hfz hgz
  rw [← fderiv_sub hgz hfz]
  exact fderiv_const_smul (hgz.sub hfz) _

lemma deriv_right {p q : ι → ℝ → F} {r s : ℝ → F} {u : ℝ}
    (hp : SecantAt k l t p q r s u) (hm : m + 1 ≤ k) :
    SecantAt m l t (fun i => deriv (p i)) (fun i => deriv (q i)) (deriv r) (deriv s) u :=
  (hp.fderiv_right hm).clm (ContinuousLinearMap.apply ℝ F 1)

lemma iteratedFDeriv_right {n : ℕ} (hf : SecantAt k l t f g h d x) (hm : m + n ≤ k) :
    SecantAt m l t (fun i => iteratedFDeriv ℝ n (f i)) (fun i => iteratedFDeriv ℝ n (g i))
      (iteratedFDeriv ℝ n h) (iteratedFDeriv ℝ n d) x := by
  induction n generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    simp only [Nat.cast_zero, add_zero] at hm
    let L := continuousMultilinearCurryFin0 ℝ E F
    exact (hf.of_le hm).clm L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left]
    rw [Nat.cast_succ, add_comm (n : ℕ∞ω), ← add_assoc] at hm
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin n.succ => E) F
    exact ((ih hm).fderiv_right le_rfl).clm L.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-! ## Composition -/

/-- Common, possibly varying, precomposition. -/
@[elab_without_expected_type]
lemma pre {p : ι → G → E} {r : G → E} {y : G}
    (hp : TendsCAt k l p r y) (hf : SecantAt k l t f g h d (r y)) :
    SecantAt k l t (fun i z => f i (p i z)) (fun i z => g i (p i z))
      (fun z => h (r z)) (fun z => d (r z)) y :=
  ⟨hf.step, hp.andThen hf.base, hp.andThen hf.slope⟩

lemma fst' {y : G} (hf : SecantAt k l t f g h d x) :
    SecantAt k l t (fun i z => f i z.1) (fun i z => g i z.1)
      (fun z => h z.1) (fun z => d z.1) (x, y) :=
  hf.pre (tendsCAt_fst (p := (x, y)))

lemma snd' {y : G} (hf : SecantAt k l t f g h d x) :
    SecantAt k l t (fun i z => f i z.2) (fun i z => g i z.2)
      (fun z => h z.2) (fun z => d z.2) (y, x) :=
  hf.pre (tendsCAt_snd (p := (y, x)))

section

variable {p q : ι → F → G} {r s : F → G}
  [CompleteSpace G]

/-- Common, possibly varying, postcomposition. -/
@[elab_without_expected_type]
lemma post_varying (hf : SecantAt k l t f g h d x) (hp : TendsCAt m l p r (h x))
    (hm : k + 1 ≤ m) (hk : k ≠ ω) :
    SecantAt k l t (fun i y => p i (f i y)) (fun i y => p i (g i y))
      (fun y => r (h y)) (fun y => fderiv ℝ r (h y) (d y)) x :=
  ⟨hf.step, hf.base.andThen (hp.of_le (le_self_add.trans hm)),
    hf.base.smul_sub_post hf.right hf.slope hp hm hk⟩

@[elab_without_expected_type]
lemma post (hf : SecantAt k l t f g h d x) (hr : ContDiffAt ℝ m r (h x))
    (hm : k + 1 ≤ m) (hk : k ≠ ω) :
    SecantAt k l t (fun i y => r (f i y)) (fun i y => r (g i y))
      (fun y => r (h y)) (fun y => fderiv ℝ r (h y) (d y)) x :=
  hf.post_varying hr.tendsCAt hm hk

/-- Composition, in order of evaluation. Stronger version with an extra
derivative only for the `base` part of the outer convergence. -/
@[elab_without_expected_type]
lemma andThen_of_base (hf : SecantAt k l t f g h d x)
    (hp : SecantAt k l t p q r s (h x)) (hr : TendsCAt m l p r (h x))
    (hm : k + 1 ≤ m) (hk : k ≠ ω) :
    SecantAt k l t (fun i y => p i (f i y)) (fun i y => q i (g i y))
      (fun y => r (h y)) (fun y => fderiv ℝ r (h y) (d y) + s (h y)) x := by
  have h₁ := hf.post_varying hr hm hk
  have h₂ := hp.pre hf.right
  refine ⟨hf.step, h₁.base, (h₁.slope.add h₂.slope).congr ?_ .rfl⟩
  exact .of_forall fun _ => by rw [add_comm, ← smul_add, sub_add_sub_cancel]

@[elab_without_expected_type]
lemma andThen (hf : SecantAt k l t f g h d x) (hp : SecantAt m l t p q r s (h x))
    (hm : k + 1 ≤ m) (hk : k ≠ ω) :
    SecantAt k l t (fun i y => p i (f i y)) (fun i y => q i (g i y))
      (fun y => r (h y)) (fun y => fderiv ℝ r (h y) (d y) + s (h y)) x :=
  hf.andThen_of_base (hp.of_le (le_self_add.trans hm)) hp.base hm hk

end

/-- Secants from converging smooth paths. -/
lemma path [CompleteSpace F] {p : ι → ℝ × E → F} {r : ℝ × E → F}
    (ht : SecantStep l t) (hp : TendsCAt m l p r (0, x)) (hm : k + 1 ≤ m) (hk : k ≠ ω) :
    SecantAt k l t (fun i y => p i (0, y)) (fun i y => p i (t i, y))
      (fun y => r (0, y)) (fun y => fderiv ℝ r (0, y) (1, 0)) x := by
  have hu : SecantAt k l t (fun _ _ => 0) (fun i _ => t i) (fun _ => 0) (fun _ => 1) x :=
    of_slope ht tendsCAt_fixed tendsCAt_fixed (.of_forall fun _ => by
      rw [sub_zero, smul_eq_mul, mul_one])
  exact (hu.prodMk (id ht)).post_varying hp hm hk

/-- Conversely, paths interpolating the secant data (at 0 and, eventually, at `t i`). -/
lemma tendsCAt_line (hf : SecantAt k l t f g h d x) (s : ℝ) :
    TendsCAt k l (fun i z => f i z.2 + z.1 • ((t i)⁻¹ • (g i z.2 - f i z.2)))
      (fun z => h z.2 + z.1 • d z.2) (s, x) :=
  hf.base.snd'.add (tendsCAt_fst.smul hf.slope.snd')

end SecantAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
