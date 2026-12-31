module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.OK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding

/-!
# Nonlinear operations on Sobolev balls

Main results (all for finite-dimensional target spaces):
* `mul_estimate`: Bilinear product to order `m` from orders `a,b`, for
  `a,b ≥ m` and `a+b ≥ m+3`.
* `comp_estimate`, `comp_compact_estimate`: Composition with a C^m map
  for `m ≥ 4`.
* `comp_lip_estimate`, `comp_strict_estimate`: Lipschitz and strict
  derivative estimates for composition.

Also wrappers in `OK` notation (`OK.h_mul`, `OK.h_comp`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

universe u v w
local notation "X" => Fin 3 → ℝ

variable {ι : Type*} {l : Filter ι} {d e : ι → ℝ}
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m a b : ℕ}
  {f : ι → X → E} {g : ι → X → F}

/-! ## Filter-wise wrappers for the basic operations -/

public instance : AddBallLike (HBall (E := E) m) where
  mono := fun hx => hx.mono
  nonneg := HBall.nonneg
  zero := HBall.zero
  add := HBall.add
  neg := HBall.neg

namespace OK

public theorem h_lower (hf : OK (HBall m) l f d) (ha : a ≤ m) :
    OK (HBall a) l f d :=
  hf.imp (Eventually.of_forall fun _ _ hi => hi.lower ha)

public theorem h_clm (hf : OK (HBall m) l f d) (L : E →L[ℝ] F) :
    OK (HBall m) l (fun i x => L (f i x)) d :=
  hf.imp_mul (add_pos_of_nonneg_of_pos (norm_nonneg L) zero_lt_one)
    (Eventually.of_forall fun _ _ hi => hi.clm_of_le L (le_add_of_nonneg_right zero_le_one))

public theorem h_prodMk (hf : OK (HBall m) l f d) (hg : OK (HBall m) l g d) :
    OK (HBall m) l (fun i x => (f i x, g i x)) d :=
  hf.imp₂ hg (Eventually.of_forall fun _ _ h => h.prodMk_same)

public theorem h_fst {f : ι → X → E × F} (hf : OK (HBall m) l f d) :
    OK (HBall m) l (fun i x => (f i x).1) d :=
  hf.imp (Eventually.of_forall fun _ _ => HBall.fst)

public theorem h_snd {f : ι → X → E × F} (hf : OK (HBall m) l f d) :
    OK (HBall m) l (fun i x => (f i x).2) d :=
  hf.imp (Eventually.of_forall fun _ _ => HBall.snd)

public theorem h_const {v : ι → E} (hv : OK NormBall l v d) (m : ℕ) :
    OK (HBall m) l (fun i _ => v i) d :=
  hv.imp (Eventually.of_forall fun _ _ hi => (HBall.const _ _).mono hi)

section

variable {κ : Type*} [Fintype κ] {H : κ → Type*} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, NormedSpace ℝ (H j)] {u : ι → X → ∀ j, H j}

public theorem h_pi [Nonempty κ]
    (h : ∀ j, OK (HBall m) l (fun i x => u i x j) d) :
    OK (HBall m) l u d := by
  obtain ⟨C, hC, hu⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.mpr fun j => (h j).large)).exists
  exact ⟨C, hC, (eventually_all.mpr hu).mono fun _ hi => HBall.pi hi⟩

public theorem h_apply (h : OK (HBall m) l u d) (j : κ) :
    OK (HBall m) l (fun i x => u i x j) d :=
  h.imp (Eventually.of_forall fun _ _ hi => hi.apply j)

end

public theorem h_succ (hf : OK (HBall m) l f d)
    (hc : ∀ᶠ i in l, ContDiff ℝ 1 (f i))
    (hp : ∀ j, OK (HBall m) l (fun i => pd j (f i)) d) :
    OK (HBall (m + 1)) l f d := by
  obtain ⟨C, hC, hf', hp'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hf.large.and (eventually_all.mpr fun j => (hp j).large))).exists
  refine ⟨2 * C, mul_pos zero_lt_two hC, ?_⟩
  filter_upwards [hc, hf', eventually_all.mpr hp'] with i hc' hf'' hp''
  rw [mul_assoc]
  exact hf''.succ hc' hp''

variable [FiniteDimensional ℝ E]

public theorem h_pd (hf : OK (HBall m) l f d) (hm : 3 ≤ m) (ha : a + 1 ≤ m) (j : Fin 3) :
    OK (HBall a) l (fun i => pd j (f i)) d :=
  hf.imp (Eventually.of_forall fun _ _ hi => hi.pd hm ha _)

public theorem h_contDiff (hf : OK (HBall m) l f d) (ha : a + 2 ≤ m) :
    ∀ᶠ i in l, ContDiff ℝ a (f i) := by
  obtain ⟨_, _, h⟩ := hf
  exact h.mono fun _ hi => hi.contDiff ha

omit [FiniteDimensional ℝ E] in
public theorem h_norm (hf : OK (HBall m) l f d) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ C * d i := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨embConst * C, mul_pos embConst_pos hC, h.mono fun _ hi x => by
    rw [mul_assoc]
    exact hi.norm_le hm x⟩

end OK

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-! ## Bilinear products -/

open MeasureTheory in
omit [FiniteDimensional ℝ E] in
private theorem mul_base (L : E →L[ℝ] F →L[ℝ] G) (ha : 2 ≤ a) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : X → E⦄ ⦃g : X → F⦄ ⦃r s : ℝ⦄,
      HBall a f r → HBall b g s → HBall 0 (fun x => L (f x) (g x)) (C * r * s) := by
  obtain ⟨C, hC, h⟩ := HBall.exists_bound_integral_norm_sq (E := F)
  let A := (‖L‖ + 1) * embConst
  have hA : 0 < A := mul_pos (by positivity) embConst_pos
  refine ⟨A * C, mul_pos hA hC, fun f g r s hf hg => ?_⟩
  rw [mul_right_comm A C, mul_assoc _ C]
  have hc : Continuous (fun x => L (f x) (g x)) :=
    (L.continuous.comp hf.continuous).clm_apply hg.continuous
  refine HBall.of_integral_norm_sq_le
    ((hf.periodic.prodMk hg.periodic).comp (fun p => L p.1 p.2)) hc
    (mul_nonneg (mul_nonneg hA.le hf.nonneg) (mul_nonneg hC.le hg.nonneg)) ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (hg.lower (Nat.zero_le _))) (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono (integrable_vol (hc.norm.pow 2))
    ((integrable_vol (hg.continuous.norm.pow 2)).const_mul _) (fun x => ?_)
  change ‖L (f x) (g x)‖ ^ 2 ≤ (A * r) ^ 2 * ‖g x‖ ^ 2
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm₂ _ _).trans ?_) _
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show A * r = (‖L‖ + 1) * (embConst * r) from mul_assoc ..]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (hf.norm_le ha x)
    (norm_nonneg _) (by positivity)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem pd_leibniz (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin 3) :
    pd j (fun x => L (f x) (g x)) =
      fun x => L (f x) (pd j g x) + L (pd j f x) (g x) := by
  funext x
  have h := (L.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).clm_apply
    (hg.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun p : X →L[ℝ] G => p (Pi.single j 1)) h.fderiv

private theorem mul_truncate (L : E →L[ℝ] F →L[ℝ] G) {C : ℝ}
    (h : ∀ ⦃f : X → E⦄ ⦃g : X → F⦄ ⦃r s : ℝ⦄,
      HBall a f r → HBall b g s → HBall m (fun x => L (f x) (g x)) (C * r * s))
    {f : X → E} {g : X → F} {r s : ℝ} (hf : HBall a f r) (hg : HBall b g s)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, HBall 0 (fun x =>
      L (truncate N f x) (truncate N g x) - L (f x) (g x)) ε := by
  have ht : Continuous (fun δ => C * δ * s + C * r * δ) := by fun_prop
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ C * δ * s + C * r * δ ≤ ε :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((ht.continuousAt (x := 0)).continuousWithinAt.eventually
        (ge_mem_nhds (by simpa using hε)))).exists
  filter_upwards [hf.eventually_truncate hδ, hg.eventually_truncate hδ] with N hf' hg'
  rw [show (fun x => L (truncate N f x) (truncate N g x) - L (f x) (g x)) = fun x =>
    L (truncate N f x - f x) (truncate N g x) + L (f x) (truncate N g x - g x) by
      funext x
      rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]]
  exact (((h hf' (hg.trunc N)).add (h hf hg')).mono hδε).lower (Nat.zero_le _)

/-- Product estimate with one integer to spare. The convenient exponents
let us use only H²→C⁰ embedding and elementary induction (Leibniz plus
approximation by Fourier truncations). Includes low-order inputs and
outputs on the domain of continuous functions. -/
public theorem mul_estimate (L : E →L[ℝ] F →L[ℝ] G)
    (ha : m ≤ a) (hb : m ≤ b) (hab : m + 3 ≤ a + b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : X → E⦄ ⦃g : X → F⦄ ⦃r s : ℝ⦄,
      HBall a f r → HBall b g s → HBall m (fun x => L (f x) (g x)) (C * r * s) := by
  induction m generalizing a b with
  | zero =>
    by_cases h : 2 ≤ a
    · exact mul_base L h b
    obtain ⟨C, hC, q⟩ := mul_base L.flip (show 2 ≤ b by omega) a
    refine ⟨C, hC, fun f g r s hf hg => ?_⟩
    rw [mul_right_comm]
    exact q hg hf
  | succ m ih =>
    obtain _|a := a; · omega
    obtain _|b := b; · omega
    obtain ⟨A, hA, u⟩ := ih (a := a + 1) (b := b) (by omega) (by omega) (by omega)
    obtain ⟨B, hB, v⟩ := ih (a := a) (b := b + 1) (by omega) (by omega) (by omega)
    refine ⟨2 * (A + B), by positivity, fun f g r s hf hg => ?_⟩
    -- Pass to trigonometric truncations; convergence in H^0 by induction.
    refine HBall.of_tendsto_H0 ?_ (mul_truncate L u hf (hg.lower b.le_succ)) tendsto_const_nhds
    refine Eventually.of_forall fun N => ?_
    have pf := hf.trunc N
    have pg := hg.trunc N
    have hinf : (1 : ℕ∞ω) ≤ ∞ := by simp
    have cf := (contDiff_truncate N f).of_le hinf
    have cg := (contDiff_truncate N g).of_le hinf
    -- H^{m + 1} estimate for truncations by Leibniz.
    rw [mul_assoc 2 (A + B), mul_assoc 2, add_mul, add_mul]
    refine HBall.succ ((u pf (pg.lower b.le_succ)).mono (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hB.le hf.nonneg) hg.nonneg)))
      ((L.contDiff.comp cf).clm_apply cg) (fun j => ?_)
    rw [pd_leibniz L cf cg]
    exact (u pf (pg.pd_of_contDiff cg j)).add (v (pf.pd_of_contDiff cf j) pg)

public theorem OK.h_mul (hf : OK (HBall a) l f d) (hg : OK (HBall b) l g e)
    (L : E →L[ℝ] F →L[ℝ] G) (ha : m ≤ a) (hb : m ≤ b) (hab : m + 3 ≤ a + b) :
    OK (HBall m) l (fun i x => L (f i x) (g i x)) (fun i => d i * e i) := by
  obtain ⟨_, hC, h⟩ := mul_estimate L ha hb hab
  exact hf.imp_prod hg hC (Eventually.of_forall fun _ _ _ hi => h hi)

public theorem OK.h_mul_good (hf : OK (HBall m) l f d) (hg : Good (HBall m) l g)
    (L : E →L[ℝ] F →L[ℝ] G) (hm : 3 ≤ m) :
    OK (HBall m) l (fun i x => L (f i x) (g i x)) d := by
  simpa only [mul_one] using hf.h_mul hg L le_rfl le_rfl (by omega)

public theorem OK.h_good_mul (hf : Good (HBall m) l f) (hg : OK (HBall m) l g d)
    (L : E →L[ℝ] F →L[ℝ] G) (hm : 3 ≤ m) :
    OK (HBall m) l (fun i x => L (f i x) (g i x)) d := by
  simpa only [one_mul] using hf.h_mul hg L le_rfl le_rfl (by omega)

/-! ## Composition -/

variable {Φ : E → F} {K : Set E}

private def CS (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] (s k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃Φ : E → F⦄ ⦃f : X → E⦄ ⦃r M : ℝ⦄, HBall s f r →
    (∀ x, ContDiffAt ℝ k Φ (f x)) →
    (∀ x i, i ≤ k → ‖iteratedFDeriv ℝ i Φ (f x)‖ ≤ M) →
    HBall k (Φ ∘ f) (C * M * (1 + r) ^ k)

variable {s k : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem cs_zero : CS E F s 0 := by
  refine ⟨1, zero_lt_one, fun Φ f r M hf hc h => ?_⟩
  rw [pow_zero, one_mul, mul_one]
  refine HBall.of_norm_le (hf.periodic.comp Φ) (continuous_iff_continuousAt.mpr fun x =>
    (hc x).continuousAt.comp hf.continuous.continuousAt) (fun x => ?_)
  simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using h x 0 le_rfl

-- Differentiate once and use induction on both Φ and DΦ.
-- Only the differentiated factor needs the high-order input bound.

private theorem cs_tame (ih : CS E F s k) (ihD : CS E (E →L[ℝ] F) s k)
    (hb : 4 ≤ b) (hk : k + 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃Φ : E → F⦄ ⦃f : X → E⦄ ⦃r R M : ℝ⦄, HBall s f r → HBall b f R →
      (∀ x, ContDiffAt ℝ ((k : ℕ∞ω) + 1) Φ (f x)) →
      (∀ x i, i ≤ k + 1 → ‖iteratedFDeriv ℝ i Φ (f x)‖ ≤ M) →
      HBall (k + 1) (Φ ∘ f) (C * M * (1 + r) ^ k * (1 + R)) := by
  obtain ⟨A, hA, hΦ⟩ := ih
  obtain ⟨B, hB, hD⟩ := ihD
  obtain ⟨C, hC, hmul⟩ := mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (le_refl k) (show k ≤ b - 1 by omega) (by omega)
  let D := max A (C * B)
  refine ⟨2 * D, mul_pos zero_lt_two (hA.trans_le (le_max_left ..)),
    fun Φ f r R M hf hf' hc h => ?_⟩
  have low := hΦ hf (fun x => (hc x).of_le (le_add_of_nonneg_right zero_le_one))
    (fun x i hi => h x i (hi.trans k.le_succ))
  have high := hD hf (fun x => (hc x).fderiv_right le_rfl)
    (fun x i hi => by rw [norm_iteratedFDeriv_fderiv]; exact h x _ (Nat.succ_le_succ hi))
  have M0 := (norm_nonneg _).trans (h 0 (k + 1) le_rfl)
  have scale {u v : ℝ} (huv : u ≤ v) :
      u * M * (1 + r) ^ k ≤ v * M * (1 + r) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huv M0)
      (pow_nonneg (add_nonneg zero_le_one hf.nonneg) _)
  have lowD := low.mono (scale (show A ≤ D from le_max_left ..))
  have cf : ContDiff ℝ 1 f := by
    simpa only [Nat.cast_one] using hf'.contDiff (show 1 + 2 ≤ b by omega)
  have cΦ (x) : ContDiffAt ℝ 1 Φ (f x) :=
    (hc x).of_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [mul_assoc 2 D, mul_assoc 2, mul_assoc 2]
  refine HBall.succ (lowD.mono (le_mul_of_one_le_right lowD.nonneg
    (le_add_of_nonneg_right hf'.nonneg)))
    (contDiff_iff_contDiffAt.mpr fun x => (cΦ x).comp x cf.contDiffAt) fun j => ?_
  have eq : pd j (Φ ∘ f) = fun x => fderiv ℝ Φ (f x) (pd j f x) := by
    funext x
    rw [pd, fderiv_comp x ((cΦ x).differentiableAt one_ne_zero)
      (cf.differentiable one_ne_zero x)]
    rfl
  rw [eq]
  refine (hmul high (hf'.pd (by omega) (by omega) j)).mono ?_
  rw [← mul_assoc C, ← mul_assoc C]
  exact mul_le_mul (scale (le_max_right ..)) (le_add_of_nonneg_left zero_le_one)
    hf'.nonneg lowD.nonneg

private theorem cs_succ (ih : CS E F s k) (ihD : CS E (E →L[ℝ] F) s k)
    (hs : 4 ≤ s) (hk : k + 1 ≤ s) : CS E F s (k + 1) := by
  obtain ⟨C, hC, h⟩ := cs_tame ih ihD hs hk
  refine ⟨C, hC, fun _ _ _ _ hf hc hb => ?_⟩
  rw [pow_succ, ← mul_assoc]
  exact h hf hf (by simpa using hc) hb

-- Induct simultaneously for target F and all targets in a universe
-- closed under the CLM-space construction and including E →L[ℝ] F.

private theorem cs (hs : 4 ≤ s) (hk : k ≤ s) : CS E F s k := by
  suffices CS E F s k ∧ ∀ (G : Type (max u v)) [NormedAddCommGroup G]
      [NormedSpace ℝ G] [FiniteDimensional ℝ G], CS E G s k from this.1
  induction k with
  | zero => exact ⟨cs_zero, fun _ _ _ _ => cs_zero⟩
  | succ k ih =>
    obtain ⟨hF, h⟩ := ih (k.le_succ.trans hk)
    exact ⟨cs_succ hF (h _) hs hk, fun _ _ _ _ => cs_succ (h _) (h _) hs hk⟩

/-- Composition estimate in terms of a bound on jets of the outer function,
uniform without fixing a compact set. -/
public theorem comp_estimate (hm : 4 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃Φ : E → F⦄ ⦃f : X → E⦄ ⦃r M : ℝ⦄, HBall m f r →
      (∀ x, ContDiffAt ℝ m Φ (f x)) →
      (∀ x k, k ≤ m → ‖iteratedFDeriv ℝ k Φ (f x)‖ ≤ M) →
      HBall m (fun x => Φ (f x)) (C * M * (1 + r) ^ m) := by
  exact cs hm le_rfl

/-- A variant linear in the final high-order bound `1 + R`, given control at
one order lower. -/
public theorem comp_tame_estimate (hm : 4 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃Φ : E → F⦄ ⦃f : X → E⦄ ⦃r R M : ℝ⦄, HBall m f r → HBall (m + 1) f R →
      (∀ x, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ (f x)) →
      (∀ x k, k ≤ m + 1 → ‖iteratedFDeriv ℝ k Φ (f x)‖ ≤ M) →
      HBall (m + 1) (Φ ∘ f) (C * M * (1 + r) ^ m * (1 + R)) :=
  cs_tame (cs hm le_rfl) (cs hm le_rfl) (hm.trans m.le_succ) le_rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
public theorem compact_jets_bound (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ k ≤ m, ‖iteratedFDeriv ℝ k Φ x‖ ≤ M := by
  have h : ∀ᶠ M : ℝ in atTop, ∀ k ∈ Finset.Iic m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k Φ x‖ ≤ M := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    have hc : ContinuousOn (iteratedFDeriv ℝ k Φ) K := fun x hx =>
      ((hΦ x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast Finset.mem_Iic.mp hk)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact (eventually_ge_atTop C).mono fun _ h x hx => (hC x hx).trans h
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨M, hM, fun x hx k hk => h k (Finset.mem_Iic.mpr hk) x hx⟩

omit [FiniteDimensional ℝ E] in
public theorem IsPeriodic.exists_hBall {f : X → E} (hp : IsPeriodic f) (hc : ContDiff ℝ m f) :
    ∃ b, HBall m f b := by
  obtain ⟨M, _, hM⟩ := compact_jets_bound isCompact_cube (fun _ _ => hc.contDiffAt)
  refine ⟨2 ^ m * M, hBall_of_iteratedFDeriv hp hc (fun k hk x => ?_)⟩
  obtain ⟨n, hn⟩ := exists_mem_cube_add x
  have h := hM _ hn k hk
  rwa [← iteratedFDeriv_comp_add_right,
    show (fun z => f (z + fun i => (n i : ℝ))) = f from funext fun z => hp z n] at h

public theorem comp_compact_poly_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : X → E⦄ ⦃r : ℝ⦄, HBall m f r → (∀ x, f x ∈ K) →
      HBall m (fun x => Φ (f x)) (C * (1 + r) ^ m) := by
  obtain ⟨M, hM, h⟩ := compact_jets_bound hK hΦ
  obtain ⟨C, hC, hc⟩ := comp_estimate (E := E) (F := F) hm
  exact ⟨C * M, mul_pos hC hM, fun _ _ hf hKf =>
    hc hf (fun x => hΦ _ (hKf x)) (fun x => h _ (hKf x))⟩

public theorem comp_compact_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : X → E⦄, HBall m f r → (∀ x, f x ∈ K) →
      HBall m (fun x => Φ (f x)) C := by
  obtain ⟨C, _, h⟩ := comp_compact_poly_estimate hm hK hΦ
  exact ⟨max _ 1, zero_lt_one.trans_le (le_max_right ..), fun _ hf hKf =>
    (h hf hKf).mono (le_max_left ..)⟩

public theorem OK.h_comp (hf : Good (HBall m) l f) (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) (hr : ∀ᶠ i in l, ∀ x, f i x ∈ K) :
    Good (HBall m) l (fun i x => Φ (f i x)) := by
  obtain ⟨r, _, hf⟩ := hf.bound
  obtain ⟨_, _, h⟩ := comp_compact_estimate hm hK hΦ r
  exact of_bound ((hf.and hr).mono fun _ hi => h hi.1 hi.2)

/-! ## Differences -/

/-- Composition is Lipschitz on bounded sets with range in a fixed compact
subset of the domain. We do not assume convexity: we use a smooth secant
map valid on all compact pairs. -/
public theorem comp_lip_poly_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f g : X → E⦄ ⦃r d : ℝ⦄, HBall m f r → HBall m g r →
      (∀ x, f x ∈ K) → (∀ x, g x ∈ K) → HBall m (f - g) d →
      HBall m (fun x => Φ (f x) - Φ (g x)) (C * (1 + r) ^ m * d) := by
  obtain ⟨S, hS, hs, -⟩ := exists_secant m hK hΦ
  obtain ⟨A, hA, h⟩ := comp_compact_poly_estimate hm (hK.prod hK)
    (fun _ _ => hS.contDiffAt)
  obtain ⟨B, hB, hb⟩ := mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (le_refl m) le_rfl (by omega)
  refine ⟨B * A, mul_pos hB hA, fun f g r _ hf hg hf' hg' hd => ?_⟩
  rw [show (fun x => Φ (f x) - Φ (g x)) = (fun x => S (f x, g x) (f x - g x)) from
    funext fun x => hs _ (hf' x) _ (hg' x)]
  rw [mul_assoc B A]
  exact hb (h (hf.prodMk_same hg) fun x => ⟨hf' x, hg' x⟩) hd

public theorem comp_lip_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ x) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f g : X → E⦄ ⦃d : ℝ⦄, HBall m f r → HBall m g r →
      (∀ x, f x ∈ K) → (∀ x, g x ∈ K) → HBall m (f - g) d →
      HBall m (fun x => Φ (f x) - Φ (g x)) (C * d) := by
  obtain ⟨_, _, h⟩ := comp_lip_poly_estimate hm hK hΦ
  exact ⟨max _ 1, zero_lt_one.trans_le (le_max_right ..), fun _ _ _ hf hg hKf hKg hd =>
    (h hf hg hKf hKg hd).mono (mul_le_mul_of_nonneg_right (le_max_left ..) hd.nonneg)⟩

public theorem OK.h_comp_sub {g : ι → X → E}
    (hf : Good (HBall m) l f) (hg : Good (HBall m) l g)
    (hd : OK (HBall m) l (fun i => f i - g i) d) (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ x)
    (hf' : ∀ᶠ i in l, ∀ x, f i x ∈ K) (hg' : ∀ᶠ i in l, ∀ x, g i x ∈ K) :
    OK (HBall m) l (fun i x => Φ (f i x) - Φ (g i x)) d := by
  obtain ⟨r, _, h⟩ := hf.bound₂ hg
  simp only [mul_one] at h
  obtain ⟨_, hC, h'⟩ := comp_lip_estimate hm hK hΦ r
  exact hd.imp_mul hC (by
    filter_upwards [h, hf', hg'] with i hi hf' hg'
    exact fun _ => h' hi.1 hi.2 hf' hg')

/-- Strict differentiability estimate for composition, uniform on bounded
sets with range in a fixed compact subset of the domain. -/
public theorem comp_strict_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1 + 1) Φ x) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f g z : X → E⦄ ⦃r a : ℝ⦄,
      HBall m f b → HBall m g b → HBall m z b →
      (∀ x, f x ∈ K) → (∀ x, g x ∈ K) → (∀ x, z x ∈ K) →
      HBall m (f - z) r → HBall m (g - z) r → HBall m (f - g) a →
      HBall m (fun x => Φ (f x) - Φ (g x) - fderiv ℝ Φ (z x) (f x - g x)) (C * r * a) := by
  obtain ⟨S, hS, hs, hd⟩ := exists_secant (m + 1) hK (by simpa using hΦ)
  rw [Nat.cast_add, Nat.cast_one] at hS
  obtain ⟨A, hA, h⟩ := comp_lip_estimate hm (hK.prod hK)
    (fun _ _ => hS.contDiffAt) b
  obtain ⟨B, hB, hb⟩ := mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (le_refl m) le_rfl (by omega)
  refine ⟨B * A, mul_pos hB hA, fun f g z _ _ hf hg hz hf' hg' hz' hfz hgz hfg => ?_⟩
  have eq : (fun x => Φ (f x) - Φ (g x) - fderiv ℝ Φ (z x) (f x - g x)) =
      (fun x => (S (f x, g x) - S (z x, z x)) (f x - g x)) := by
    funext x
    rw [sub_apply, hs _ (hf' x) _ (hg' x), hd _ (hz' x)]
  rw [eq, mul_assoc B A]
  exact hb (h (hf.prodMk_same hg) (hz.prodMk_same hz)
    (fun x => ⟨hf' x, hg' x⟩) (fun x => ⟨hz' x, hz' x⟩) (hfz.prodMk_same hgz)) hfg

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
