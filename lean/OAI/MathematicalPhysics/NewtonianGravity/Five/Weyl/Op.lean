module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Packet
public import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl

open MeasureTheory Filter Function Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate FastNormed FastWave

set_option maxSynthPendingDepth 3

/-! ## Operators defined by kernels, via Schur's test -/

section Schur

section General

variable {X : Type} [MeasureSpace X]

/-- Cost bound for one row. -/
def Cost (M : ℝ) (f : X → ℝ) : Prop := Integrable f ∧ (∫ x, f x) ≤ M

/-- A bounded kernel satisfying the Schur test. Row and column costs both at most M. -/
structure Schur (K : X × X → ℂ) (M : ℝ) : Prop where
  meas : Measurable K
  bdd : ∃ C : ℝ, ∀ z, ‖K z‖ ≤ C
  nonneg : 0 ≤ M
  row (x) : Cost M (fun y => ‖K (x, y)‖)
  col (y) : Cost M (fun x => ‖K (x, y)‖)

def IsKernel (K : X × X → ℂ) : Prop := ∃ M, Schur K M

variable {M N : ℝ} {K L : X × X → ℂ}

lemma Cost.add {f g : X → ℝ} (hf : Cost M f) (hg : Cost N g) :
    Cost (M + N) (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).le.trans (add_le_add hf.2 hg.2)⟩

lemma Cost.mul {f : X → ℝ} (hf : Cost M f) (hn : 0 ≤ N) :
    Cost (N * M) (fun x => N * f x) :=
  ⟨hf.1.const_mul N, (integral_const_mul N f).le.trans
    (mul_le_mul_of_nonneg_left hf.2 hn)⟩

lemma Cost.mono {f g : X → ℝ} (hg : Cost M g) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Cost M f := by
  have hi := hg.1.mono' hf.aestronglyMeasurable (.of_forall fun x =>
    (Real.norm_of_nonneg (hf0 x)).le.trans (hle x))
  exact ⟨hi, (integral_mono hi hg.1 hle).trans hg.2⟩

lemma Cost.mono_norm {f : X → ℂ} {g : X → ℝ} (hg : Cost M g) (hf : Measurable f)
    (hle : ∀ x, ‖f x‖ ≤ g x) : Cost M (fun x => ‖f x‖) :=
  hg.mono hf.norm (fun _ => norm_nonneg _) hle

lemma Schur.isKernel (hk : Schur K M) : IsKernel K := ⟨M, hk⟩

lemma IsKernel.add (hk : IsKernel K) (hl : IsKernel L) : IsKernel (K + L) := by
  obtain ⟨M, hk⟩ := hk
  obtain ⟨N, hl⟩ := hl
  have h := hk.meas.add hl.meas
  refine ⟨M + N, h, ?_, add_nonneg hk.nonneg hl.nonneg, fun x => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ := hk.bdd
    obtain ⟨b, hb⟩ := hl.bdd
    exact ⟨a+b, fun z => (norm_add_le _ _).trans (add_le_add (ha z) (hb z))⟩
  · exact ((hk.row x).add (hl.row x)).mono_norm
      (h.comp measurable_prodMk_left) (fun _ => norm_add_le _ _)
  · exact ((hk.col y).add (hl.col y)).mono_norm
      (h.comp measurable_prodMk_right) (fun _ => norm_add_le _ _)

lemma IsKernel.smul (hk : IsKernel K) (a : ℂ) : IsKernel (a • K) := by
  obtain ⟨M, hk⟩ := hk
  refine ⟨‖a‖ * M, measurable_const.smul hk.meas, ?_, mul_nonneg (norm_nonneg _) hk.nonneg,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := hk.bdd
    exact ⟨‖a‖ * c, fun z =>
      (norm_smul a _).le.trans (mul_le_mul_of_nonneg_left (hc z) (norm_nonneg _))⟩
  · simp only [Pi.smul_apply, norm_smul]; exact (hk.row x).mul (norm_nonneg a)
  · simp only [Pi.smul_apply, norm_smul]; exact (hk.col y).mul (norm_nonneg a)

lemma IsKernel.neg (hk : IsKernel K) : IsKernel (-K) := by
  rw [← neg_one_smul ℂ K]
  exact hk.smul (-1)

lemma IsKernel.sub (hk : IsKernel K) (hl : IsKernel L) : IsKernel (K - L) := by
  rw [sub_eq_add_neg]
  exact hk.add hl.neg

def adj (K : X × X → ℂ) (p : X × X) : ℂ := conj (K p.swap)

lemma Schur.adj (hk : Schur K M) : Schur (adj K) M := by
  refine ⟨continuous_star.measurable.comp (hk.meas.comp measurable_swap), ?_, hk.nonneg,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := hk.bdd
    exact ⟨c, fun z => (RCLike.norm_conj _).le.trans (hc z.swap)⟩
  · simp only [Weyl.adj, RCLike.norm_conj]; exact hk.col x
  · simp only [Weyl.adj, RCLike.norm_conj]; exact hk.row y

lemma IsKernel.adj (hk : IsKernel K) : IsKernel (adj K) := by
  obtain ⟨M, hk⟩ := hk
  exact hk.adj.isKernel

lemma IsKernel.rowLp (hk : IsKernel K) (x : X) : MemLp (fun y => K (x, y)) 2 := by
  obtain ⟨M, hk⟩ := hk
  obtain ⟨C, hC⟩ := hk.bdd
  have h := (hk.meas.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable
    (μ := volume)
  apply (memLp_two_iff_integrable_sq_norm h).mpr
  refine ((hk.row x).1.const_mul C).mono' (h.norm.pow 2) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

lemma IsKernel.int (hk : IsKernel K) (x : X) (v : Wave X) :
    Integrable (fun y => K (x, y) * v y) :=
  (hk.rowLp x).integrable_mul (Lp.memLp v)

/-- Weighted Cauchy-Schwarz on one row. -/
private lemma weighted {w f : X → ℝ} (hw : Cost M w) (hw0 : ∀ x, 0 ≤ w x)
    (h1 : Integrable (fun x => w x * f x))
    (h2 : Integrable (fun x => w x * f x ^ 2)) :
    (∫ x, w x * f x) ^ 2 ≤ M * ∫ x, w x * f x ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.2
    (integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)))
  suffices discrim (∫ x, w x) (2 * ∫ x, w x * f x) (∫ x, w x * f x ^ 2) ≤ 0 by
    unfold discrim at this
    linear_combination this / 4
  apply discrim_le_zero
  intro t
  rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
    ← integral_add (hw.1.mul_const _) ((h1.const_mul _).mul_const _),
    ← integral_add _ h2]
  · apply integral_nonneg
    intro x
    rw [Pi.zero_apply]
    linear_combination mul_nonneg (hw0 x) (sq_nonneg (t + f x))
  · exact (hw.1.mul_const _).add ((h1.const_mul _).mul_const _)

variable [SFinite (volume : Measure X)]

/-- Cost bound from integrating in the first variable; integrate in the other order. -/
private lemma cost_fubini {f : X × X → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    {g : X → ℝ} (hf' : ∀ y, Cost (g y) (fun x => f (x, y))) (hg : Cost M g) :
    Integrable f (volume.prod volume) ∧ Cost M (fun x => ∫ y, f (x, y)) := by
  have he := hg.mono (hf.stronglyMeasurable.integral_prod_left'.measurable)
    (fun y => integral_nonneg fun x => hf0 _) (fun y => (hf' y).2)
  have hi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (hf0 _)]
    exact ⟨.of_forall fun y => (hf' y).1, he.1⟩
  exact ⟨hi, hi.integral_prod_left, ((integral_prod f hi).symm.trans
    (integral_prod_symm f hi)).le.trans he.2⟩

private lemma Schur.row_bound (hk : Schur K M) (v : Wave X) :
    Cost ((M * ‖v‖)^2) (fun x => (∫ y, ‖K (x, y) * v y‖) ^ 2) := by
  have hv : Cost (‖v‖ ^ 2) (fun y => ‖v y‖ ^ 2) :=
    ⟨v.integrable_sq, v.norm_sq.symm.le⟩
  have hcol (y) : Cost (M * ‖v y‖ ^ 2) (fun x => ‖K (x, y)‖ * ‖v y‖ ^ 2) := by
    simp_rw [mul_comm _ (‖v y‖ ^ 2)]
    exact (hk.col y).mul (sq_nonneg _)
  have hm : Measurable (fun p => ‖K p‖ * ‖v p.2‖ ^ 2) :=
    hk.meas.norm.mul ((v.measurable.comp measurable_snd).norm.pow_const _)
  obtain ⟨_, hr⟩ := cost_fubini hm (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    hcol (hv.mul hk.nonneg)
  rw [mul_pow, sq M, mul_assoc]
  refine (hr.mul hk.nonneg).mono ?_ (fun _ => sq_nonneg _) (fun x => ?_)
  · exact (hk.meas.mul (v.measurable.comp measurable_snd)).norm.stronglyMeasurable
      |>.integral_prod_right'.measurable.pow_const 2
  · have h1 := (hk.isKernel.int x v).norm
    simp only [norm_mul] at h1 ⊢
    refine weighted (hk.row x) (fun _ => norm_nonneg _) h1 ?_
    obtain ⟨C, hC⟩ := hk.bdd
    refine (hv.1.const_mul C).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => ?_)
    change ‖‖K _‖ * ‖v y‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)

def Rep (K : X × X → ℂ) (v w : Wave X) : Prop :=
  w =ᵐ[volume] fun x => ∫ y, K (x, y) * v y

private lemma Schur.exists_rep (hk : Schur K M) (v : Wave X) :
    ∃ w, Rep K v w ∧ ‖w‖ ≤ M * ‖v‖ := by
  have hm : Measurable (fun x => ∫ y, K (x, y) * v y) :=
    (hk.meas.mul (v.measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have h := (hk.row_bound v).mono (hm.norm.pow_const 2) (fun _ => sq_nonneg _) fun _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _
  have hl := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h.1
  refine ⟨hl.toLp _, hl.coeFn_toLp, ?_⟩
  exact le_of_sq_le_sq ((Wave.norm_sq_of_ae _ hl.coeFn_toLp).le.trans h.2)
    (mul_nonneg hk.nonneg (norm_nonneg _))

/-- A totalized kernel operator; see `IsKernel.ae` for its action. -/
def kernelOp (K : X × X → ℂ) : Wave X →L[ℂ] Wave X :=
  Classical.epsilon (fun A => ∀ v, Rep K v (A v))

lemma IsKernel.ae (hk : IsKernel K) (v : Wave X) :
    kernelOp K v =ᵐ[volume] fun x => ∫ y, K (x, y) * v y := by
  change Rep K v (kernelOp K v)
  refine Classical.epsilon_spec (p := fun A : Wave X →L[ℂ] Wave X => ∀ u, Rep K u (A u)) ?_ v
  obtain ⟨M, hM⟩ := hk
  choose f hf h using hM.exists_rep
  unfold Rep at hf
  have ha (u v) : f (u + v) = f u + f v := by
    refine Lp.ext ((hf _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [hf u, hf v] with x hu hv
    rw [Pi.add_apply, hu, hv, ← integral_add (hM.isKernel.int _ _) (hM.isKernel.int _ _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y hy
    rw [hy, Pi.add_apply, mul_add]
  have hs (a : ℂ) (u) : f (a • u) = a • f u := by
    refine Lp.ext ((hf _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm))
    filter_upwards [hf u] with x hu
    rw [Pi.smul_apply, hu, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a u] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  let g : Wave X →ₗ[ℂ] Wave X := { toFun := f, map_add' := ha, map_smul' := hs }
  exact ⟨g.mkContinuous M h, hf⟩

lemma Schur.norm_le (hk : Schur K M) : ‖kernelOp K‖ ≤ M := by
  refine (kernelOp K).opNorm_le_bound hk.nonneg fun v => ?_
  obtain ⟨w, hw, h⟩ := hk.exists_rep v
  have : kernelOp K v = w := Lp.ext ((hk.isKernel.ae v).trans (EventuallyEq.symm hw))
  rwa [this]

lemma kernelOp_add (hk : IsKernel K) (hl : IsKernel L) :
    kernelOp (K + L) = kernelOp K + kernelOp L := by
  refine ContinuousLinearMap.ext fun v => Lp.ext (((hk.add hl).ae v).trans
    (EventuallyEq.trans ?_ (Lp.coeFn_add (kernelOp K v) (kernelOp L v)).symm))
  filter_upwards [hk.ae v, hl.ae v] with x h1 h2
  simp only [Pi.add_apply, add_mul, h1, h2]
  exact integral_add (hk.int x v) (hl.int x v)

lemma kernelOp_smul (hk : IsKernel K) (a : ℂ) :
    kernelOp (a • K) = a • kernelOp K := by
  refine ContinuousLinearMap.ext fun v => Lp.ext (((hk.smul a).ae v).trans
    (EventuallyEq.trans ?_ (Lp.coeFn_smul a (kernelOp K v)).symm))
  filter_upwards [hk.ae v] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hx]
  exact integral_const_mul _ _

lemma kernelOp_sub (hk : IsKernel K) (hl : IsKernel L) :
    kernelOp (K - L) = kernelOp K - kernelOp L := by
  rw [eq_sub_iff_add_eq, ← kernelOp_add (hk.sub hl) hl, sub_add_cancel]

private lemma IsKernel.pair_int (hk : IsKernel K) (u v : Wave X) :
    Integrable (fun p => conj (u p.1) * (K p * v p.2)) (volume.prod volume) := by
  obtain ⟨M, hk⟩ := hk
  have hf := hk.meas.mul (v.measurable.comp measurable_snd)
  rw [integrable_prod_iff]
  · refine ⟨.of_forall fun x => (hk.isKernel.int x v).const_mul (conj (u x)), ?_⟩
    have hl := (memLp_two_iff_integrable_sq
      hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).mpr
      (hk.row_bound v).1
    simpa only [Function.comp_apply, Pi.mul_apply, norm_mul, RCLike.norm_conj,
      integral_const_mul] using! (Lp.memLp u).norm.integrable_mul hl
  · exact ((continuous_star.measurable.comp (u.measurable.comp measurable_fst)).mul
      hf).aestronglyMeasurable

lemma IsKernel.inner (hk : IsKernel K) (u v : Wave X) :
    ⟪u, kernelOp K v⟫_ℂ = ⟪kernelOp (Weyl.adj K) u, v⟫_ℂ := by
  calc
    _ = ∫ x, ∫ y, conj (u x) * (K (x, y) * v y) := by
      simp_rw [Wave.inner_eq, integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hk.ae v] with x hx
      rw [hx]
    _ = _ := by
      rw [integral_integral_swap (hk.pair_int u v), Wave.inner_eq]
      apply integral_congr_ae
      filter_upwards [hk.adj.ae u] with y hy
      rw [hy, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      simp only [Weyl.adj, map_mul, starRingEnd_self_apply, Prod.swap_prod_mk]
      ring

open scoped ENNReal in
lemma kernelOp_cut (hk : IsKernel K) {χ : X → ℂ} (hi : MemLp χ ∞)
    (h : ∀ x y, K (x, y) ≠ 0 → χ x = 1 ∧ χ y = 1) :
    mult χ ∘L kernelOp K ∘L mult χ = kernelOp K := by
  refine ContinuousLinearMap.ext fun v => Lp.ext ((mult_ae hi (kernelOp K (mult χ v))).trans
    (EventuallyEq.trans ?_ (hk.ae v).symm))
  filter_upwards [hk.ae (mult χ v)] with x hx
  rw [hx, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [mult_ae hi v] with y hy
  by_cases he : K (x, y) = 0
  · rw [he, zero_mul, mul_zero, zero_mul]
  rw [hy, (h x y he).1, (h x y he).2, one_mul, one_mul]

end General

/-! ### Schur bounds with compact support -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integral estimate by volume of a compact set. -/
lemma norm_integral_le_volume {B : Set E} (hb : IsCompact B) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hs : support f ⊆ B)
    {C : ℝ} (hc : ∀ x ∈ B, ‖f x‖ ≤ C) : ‖∫ x, f x‖ ≤ C * volume.real B := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x h => notMem_support.mp (mt (@hs x) h))]
  exact norm_setIntegral_le_of_norm_le_const hb.measure_lt_top hc

private lemma cost_volume {B : Set E} (hb : IsCompact B) {f : E → ℂ} (hf : Measurable f)
    (hs : support f ⊆ B) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    Cost (C * volume.real B) (fun x => ‖f x‖) := by
  have : Cost (C * volume.real B) (B.indicator (fun _ => C)) := by
    refine ⟨(integrable_indicator_iff hb.measurableSet).mpr
      (integrableOn_const hb.measure_lt_top.ne), ?_⟩
    rw [integral_indicator hb.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  refine this.mono_norm hf (fun x => ?_)
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]; exact hc x
  · rw [notMem_support.mp (mt (@hs x) hx), indicator_of_notMem hx, norm_zero]

private lemma schur_volume {B : Set E} (hb : IsCompact B) {K : E × E → ℂ} (hk : Measurable K)
    (hs : support K ⊆ B ×ˢ B) {C : ℝ} (hc : ∀ z, ‖K z‖ ≤ C) :
    Schur K (C * volume.real B) :=
  ⟨hk, ⟨C, hc⟩, mul_nonneg ((norm_nonneg _).trans (hc 0)) measureReal_nonneg,
    fun x => cost_volume hb (hk.comp measurable_prodMk_left)
      (fun y hy => (@hs (x, y) hy).2) (fun _ => hc _),
    fun y => cost_volume hb (hk.comp measurable_prodMk_right)
      (fun x hx => (@hs (x, y) hx).1) (fun _ => hc _)⟩

private lemma square {X : Type} [TopologicalSpace X] {C : Set (X × X)} (hc : IsCompact C) :
    ∃ B, IsCompact B ∧ C ⊆ B ×ˢ B :=
  ⟨_, (hc.image continuous_fst).union (hc.image continuous_snd),
    fun _ hz => ⟨.inl (mem_image_of_mem _ hz), .inr (mem_image_of_mem _ hz)⟩⟩

lemma compact_kernel {K : E × E → ℂ} (hk : Continuous K) (hs : HasCompactSupport K) :
    IsKernel K := by
  obtain ⟨B, hb, h⟩ := square hs
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuous hk
  exact (schur_volume hb hk.measurable ((subset_tsupport K).trans h) hc).isKernel

/-! ### Kernels rapid on scale h away from diagonal -/

open Module

/-- Semiclassical Schur bounds. Uniform in any family parameters. -/
structure Rapid {ι : Type} (K : ι → ℝ → E × E → ℂ) : Prop where
  cont (i h) : Continuous (K i h)
  decay (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i h, 0 < h → ∀ x y,
    (1 + ‖x-y‖/h)^N * (h ^ finrank ℝ E * ‖K i h (x, y)‖) ≤ C

/-- The weighted seminorm of order n+1 controls Schur cost, n=dimension. -/
private lemma exists_schur_cost :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ C : ℝ, 0 ≤ C → ∀ h, 0 < h → ∀ K : E × E → ℂ, Continuous K →
      (∀ x y, (1 + ‖x-y‖/h)^(finrank ℝ E + 1) * (h^finrank ℝ E * ‖K (x, y)‖) ≤ C) →
      Schur K (C * J) := by
  let n := finrank ℝ E
  let f := fun x : E => ((1 + ‖x‖)^(n+1))⁻¹
  have fi : Integrable f := by
    have hr : (finrank ℝ E : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using
      integrable_one_add_norm (μ := (volume : Measure E)) hr
  have hf : 0 ≤ ∫ x, f x := integral_nonneg fun x =>
    inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
  refine ⟨_, hf, fun C hC h hh K hk H => ?_⟩
  have hn := pow_pos hh n
  let g := fun x => C / h^n * f (h⁻¹ • x)
  have gi : Integrable g := (fi.comp_smul (inv_ne_zero hh.ne')).const_mul _
  have ge : (∫ x, g x) = C * ∫ x, f x := by
    dsimp only [g]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hh.le,
      smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  have hg x y : ‖K (x, y)‖ ≤ g (x-y) := by
    dsimp only [g, f]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, ← div_eq_inv_mul, ← div_eq_mul_inv]
    rw [le_div_iff₀' (by positivity), le_div_iff₀' hn, mul_left_comm]
    exact H x y
  refine ⟨hk.measurable, ⟨C / h^n, ?_⟩, mul_nonneg hC hf, fun x => ?_, fun y => ?_⟩
  · rintro ⟨x, y⟩
    exact (hg x y).trans (mul_le_of_le_one_right (div_nonneg hC hn.le)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))))
  · refine Cost.mono_norm ⟨gi.comp_sub_right x, ((integral_sub_right_eq_self g x).trans ge).le⟩
      (hk.measurable.comp measurable_prodMk_left) (fun y => (hg x y).trans ?_)
    simp only [g, f, norm_smul, norm_sub_rev y x, le_refl]
  · exact Cost.mono_norm ⟨gi.comp_sub_right y, ((integral_sub_right_eq_self g y).trans ge).le⟩
      (hk.measurable.comp measurable_prodMk_right) (fun x => hg x y)

variable {ι : Type} {K L : ι → ℝ → E × E → ℂ}

lemma Rapid.schur (hk : Rapid K) : ∃ C, 0 ≤ C ∧ ∀ i h, 0 < h → Schur (K i h) C := by
  obtain ⟨J, hJ, H⟩ := exists_schur_cost (E := E)
  obtain ⟨C, hC, h⟩ := hk.decay (finrank ℝ E + 1)
  exact ⟨_, mul_nonneg hC hJ, fun i _ hh => H C hC _ hh _ (hk.cont i _) (h i _ hh)⟩

lemma Rapid.norm_le (hk : Rapid K) :
    ∃ C, 0 ≤ C ∧ ∀ i h, 0 < h → ‖kernelOp (K i h)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hk.schur
  exact ⟨C, hC, fun i _ hh => (h i _ hh).norm_le⟩

lemma Rapid.isKernel (hk : Rapid K) (i) {h : ℝ} (hh : 0 < h) : IsKernel (K i h) := by
  obtain ⟨_, _, h⟩ := hk.schur
  exact (h i _ hh).isKernel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Rapid.sub (hk : Rapid K) (hl : Rapid L) : Rapid (fun i h => K i h - L i h) := by
  refine ⟨fun i h => (hk.cont i h).sub (hl.cont i h), fun N => ?_⟩
  obtain ⟨C, hC, HC⟩ := hk.decay N
  obtain ⟨D, hD, HD⟩ := hl.decay N
  refine ⟨_, add_nonneg hC hD, fun i h hh x y => le_trans ?_
    (add_le_add (HC i h hh x y) (HD i h hh x y))⟩
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hh.le _)) (by positivity)

/-- Off diagonal, trade decay for powers of h. -/
private lemma decay_trade {r h x s C : ℝ} {m n : ℕ}
    (hr : 0 < r) (hh : 0 < h) (hx : r ≤ x) (hs : 0 ≤ s)
    (H : (1+x/h)^(m+n) * s ≤ C) :
    (1+x/h)^n * s ≤ C / r^m * h^m := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hr m)]
  have hw : 0 ≤ 1+x/h := add_nonneg zero_le_one (div_nonneg (hr.le.trans hx) hh.le)
  have ha : r ≤ (1+x/h)*h := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hh.ne']
    exact hx.trans (le_add_of_nonneg_left hh.le)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ha m)
    (mul_nonneg (pow_nonneg hw n) hs)) ?_
  rw [mul_pow, mul_right_comm, ← mul_assoc ((1+x/h)^m), ← pow_add]
  exact mul_le_mul_of_nonneg_right H (pow_nonneg hh.le m)

lemma Rapid.norm_sub (hk : Rapid K) (hl : Rapid L) {r : ℝ} (hr : 0 < r)
    (heq : ∀ i h x y, ‖x-y‖ < r → K i h (x, y) = L i h (x, y)) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i h, 0 < h →
      ‖kernelOp (K i h) - kernelOp (L i h)‖ ≤ C * h^N := by
  obtain ⟨J, hJ, H⟩ := exists_schur_cost (E := E)
  have hd := hk.sub hl
  obtain ⟨C, hC, HC⟩ := hd.decay (N + (finrank ℝ E + 1))
  have hdC := div_nonneg hC (pow_nonneg hr.le N)
  refine ⟨_, mul_nonneg hdC hJ, fun i h hh => ?_⟩
  have hD := mul_nonneg hdC (pow_nonneg hh.le N)
  rw [← kernelOp_sub (hk.isKernel i hh) (hl.isKernel i hh), mul_right_comm]
  refine (H _ hD _ hh _ (hd.cont i h) (fun x y => ?_)).norm_le
  rcases lt_or_ge ‖x-y‖ r with hxy | hxy
  · rw [Pi.sub_apply, heq i h x y hxy, sub_self, norm_zero, mul_zero, mul_zero]
    exact hD
  · exact decay_trade hr hh hxy (mul_nonneg (pow_nonneg hh.le _) (norm_nonneg _))
      (HC i h hh x y)

end Schur

/-! ## Smooth compact functions -/

section Smooth

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth and compactly supported on the whole space. -/
structure Nice (f : X → Y) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f g : X → Y}

lemma Nice.cont (hf : Nice f) : Continuous f := hf.smooth.continuous

lemma Nice.sub (hf : Nice f) (hg : Nice g) : Nice (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact⟩

lemma Nice.mul_left {f g : X → ℂ} (hf : Nice f) (hg : ContDiff ℝ ∞ g) :
    Nice (fun x => g x * f x) :=
  ⟨hg.mul hf.smooth, hf.compact.mul_left⟩

lemma Nice.D (hf : Nice f) (v : X) : Nice (fun x => fderiv ℝ f x v) :=
  ⟨by cd [hf.smooth], hf.compact.fderiv_apply ℝ v⟩

lemma Nice.star {f : X → ℂ} (hf : Nice f) : Nice (fun x => conj (f x)) :=
  ⟨by cd [hf.smooth], hf.compact.comp_left (map_zero _)⟩

lemma Nice.integrable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] (hf : Nice f) : Integrable f μ :=
  hf.cont.integrable_of_hasCompactSupport hf.compact

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma Nice.comp (hf : Nice f) {p : W → X} (hp : ContDiff ℝ ∞ p)
    (q : X → W) (hq : Continuous q) (he : ∀ w, q (p w) = w) :
    Nice (fun w => f (p w)) :=
  ⟨hf.smooth.comp hp, .of_support_subset_isCompact (hf.compact.image hq)
    (fun w hw => ⟨p w, subset_tsupport f hw, he w⟩)⟩

lemma Nice.slice {f : X × W → Y} (hf : Nice f) (x) : Nice (fun w => f (x, w)) :=
  hf.comp (by cd) Prod.snd continuous_snd (fun _ => rfl)

lemma Nice.sep {f : X → ℂ} {g : W → ℂ} (hf : Nice f) (hg : Nice g) :
    Nice (fun p : X × W => g p.2 * f p.1) := by
  refine ⟨by cd [hf.smooth, hg.smooth],
    .of_support_subset_isCompact (hf.compact.prod hg.compact) (fun p hp => ?_)⟩
  exact ⟨subset_tsupport f (right_ne_zero_of_mul hp), subset_tsupport g (left_ne_zero_of_mul hp)⟩

lemma Nice.zero : Nice (fun _ : X => (0 : ℂ)) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

lemma Nice.add {f : X → ℂ} (hf : Nice f) {g : X → ℂ} (hg : Nice g) : Nice (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

lemma Nice.sum {ι : Type} {f : ι → X → ℂ} (hf : ∀ i, Nice (f i)) (s : Finset ι) :
    Nice (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Nice.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

end Smooth

lemma d_mem {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    {x v : X} (h : fderiv ℝ f x v ≠ 0) : x ∈ tsupport f :=
  tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ h)

/-! ### Integration with parameters -/

section Param

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiate under a linear operation `T` bounded in terms of the sup norm
on a compact set `B`. We use it both for integration and for the passage from
kernels to bounded operators. Lift to a map into continuous functions on B.
Here `P` is any sufficient condition for linearity. -/
private lemma bounded_param {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {B : Set Y} (hb : IsCompact B) {T : (Y → ℂ) → Z} {P : (Y → ℂ) → Prop}
    (ha : ∀ {u v}, P u → P v → T (u + v) = T u + T v)
    (hm : ∀ {u}, P u → ∀ c : ℝ, T (c • u) = c • T u) (M : ℝ)
    (bd : ∀ {u}, Measurable u → support u ⊆ B → ∀ {C : ℝ}, (∀ y, ‖u y‖ ≤ C) →
      P u ∧ ‖T u‖ ≤ M * C)
    {f : X × Y → ℂ} (hf : ContDiff ℝ ∞ f) (hs : ∀ x y, f (x, y) ≠ 0 → y ∈ B) :
    ContDiff ℝ ∞ (fun x => T (fun y => f (x, y))) ∧
    ∀ x v, fderiv ℝ (fun x => T (fun y => f (x, y))) x v =
      T (fun y => fderiv ℝ f (x, y) (v, 0)) := by
  classical
  let := isCompact_iff_compactSpace.mp hb
  -- Extend by zero (measurable, not necessarily continuous).
  let lift : C(B, ℂ) →ₗ[ℝ] (Y → ℂ) :=
    { toFun := fun u y => if h : y ∈ B then u ⟨y, h⟩ else 0
      map_add' := fun u v => funext fun y => by rw [Pi.add_apply]; split <;> simp
      map_smul' := fun c u => funext fun y => by rw [Pi.smul_apply]; split <;> simp }
  have bl (u) : P (lift u) ∧ ‖T (lift u)‖ ≤ M * ‖u‖ := by
    refine bd (u.continuous.measurable.dite measurable_const hb.measurableSet)
      (fun y hy => by_contra fun h => hy (dite_eq_right h)) (fun y => ?_)
    split
    · exact u.norm_coe_le_norm _
    · exact norm_zero.le.trans (norm_nonneg _)
  let l : C(B, ℂ) →ₗ[ℝ] Z :=
    { toFun := fun u => T (lift u)
      map_add' := fun u v => (congrArg T (lift.map_add u v)).trans (ha (bl u).1 (bl v).1)
      map_smul' := fun c u => (congrArg T (lift.map_smul c u)).trans (hm (bl u).1 c) }
  let L := l.mkContinuous M fun u => (bl u).2
  have aux (g : Y → ℂ) (u : C(B, ℂ)) (hu : ∀ y, u y = g y) (hs : ∀ y, g y ≠ 0 → y ∈ B) :
      T g = L u := by
    change T g = T (lift u)
    refine congrArg T (funext (fun y => ?_))
    simp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
    split
    · exact (hu ⟨y, _⟩).symm
    · exact not_ne_iff.mp (mt (hs y) (by assumption))
  let F (x) : C(B, ℂ) := ⟨fun y => f (x, y), hf.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)⟩
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    let i : C(B, Y) := ⟨_, continuous_subtype_val⟩
    obtain ⟨g, hg, he⟩ := Superpose.exists_param (f := f) (u := i) (a := x)
      (fun _ => hf.contDiffAt)
    exact hg.congr_of_eventuallyEq (he.mono fun _ h => (ContinuousMap.ext h).symm)
  rw [show (fun x => T fun y => f (x, y)) = fun x => L (F x) from
    funext fun x => aux _ _ (fun _ => rfl) (hs x)]
  refine ⟨L.contDiff.comp hF, fun x v => ?_⟩
  have d (y) : fderiv ℝ f (x, y) (v, 0) = fderiv ℝ (fun x => f (x, y)) x v := by
    fd rhs [hf]
  fd lhs [hF]
  simp_rw [d]
  refine (aux _ _ ?_ ?_).symm
  · intro y
    change _ = fderiv ℝ (fun x => ContinuousMap.evalCLM ℝ y (F x)) x v
    fd rhs [hF]
    rfl
  · intro y
    contrapose!
    intro hy
    rw [show (fun x => f (x, y)) = fun _ => 0 from
      funext fun x => not_ne_iff.mp (mt (hs x y) hy)]
    fd

variable {f : X × E → ℂ}

private lemma param {B : Set E} (hb : IsCompact B) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x y, f (x, y) ≠ 0 → y ∈ B) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x, y)) ∧
    ∀ x v, fderiv ℝ (fun x => ∫ y, f (x, y)) x v = ∫ y, fderiv ℝ f (x, y) (v, 0) := by
  refine bounded_param hb (T := fun f => ∫ y, f y) integral_add
    (fun {u} _ c => integral_smul c u) (volume.real B) ?_ hf hs
  intro u hu us C ub
  have h := cost_volume hb hu us ub
  rw [mul_comm]
  exact ⟨(integrable_norm_iff hu.aestronglyMeasurable).mp h.1,
    (norm_integral_le_integral_norm _).trans h.2⟩

lemma integral_ne {g : E → ℂ} (h : (∫ y, g y) ≠ 0) : ∃ y, g y ≠ 0 := by
  by_contra! h0
  apply h
  simp only [h0, integral_zero]

lemma Nice.integral (hf : Nice f) : Nice (fun x => ∫ y, f (x, y)) :=
  ⟨(param (hf.compact.image continuous_snd) hf.smooth
    (fun x y h => ⟨(x, y), subset_tsupport f h, rfl⟩)).1,
    .of_support_subset_isCompact (hf.compact.image continuous_fst) (fun x hx => by
      obtain ⟨y, hy⟩ := integral_ne hx
      exact ⟨(x, y), subset_tsupport f hy, rfl⟩)⟩

lemma Nice.D_integral (hf : Nice f) (x v) :
    fderiv ℝ (fun x => ∫ y, f (x, y)) x v = ∫ y, fderiv ℝ f (x, y) (v, 0) :=
  (param (hf.compact.image continuous_snd) hf.smooth
    (fun x y h => ⟨(x, y), subset_tsupport f h, rfl⟩)).2 x v

lemma kernelOp_time {K : ℝ × E × E → ℂ} (hk : Nice K) (t : ℝ) :
    HasDerivAt (fun s => kernelOp (fun z => K (s, z)))
      (kernelOp (fun z => fderiv ℝ K (t, z) (1, 0))) t := by
  obtain ⟨B, hb, h⟩ := square (hk.compact.image continuous_snd)
  have hm {K : E × E → ℂ} (hk : IsKernel K) (c : ℝ) : kernelOp (c • K) = c • kernelOp K := by
    simpa only [algebraMap_smul] using kernelOp_smul hk (algebraMap ℝ ℂ c)
  obtain ⟨hd, he⟩ := bounded_param (hb.prod hb) kernelOp_add hm (volume.real B)
    (fun hu us _ ub => by
      have H := schur_volume hb hu us ub
      rw [mul_comm]
      exact ⟨H.isKernel, H.norm_le⟩)
    hk.smooth (fun t z hn => h ⟨(t, z), subset_tsupport K hn, rfl⟩)
  rw [← he]
  exact (hd.differentiable (by simp) t).hasFDerivAt.hasDerivAt

end Param

/-! ## Oscillatory integrals -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
open Complex (I)

lemma phase_cancel {h : ℝ} (hh : 0 < h) : I * h * (I / h) = -1 := by
  rw [mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'), Complex.I_mul_I]

lemma smooth_cisH (h : ℝ) : ContDiff ℝ ∞ (cisH h) := by
  change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM (t / h) * Complex.I))
  fun_prop

lemma deriv_cisH (h t : ℝ) :
    HasDerivAt (cisH h) (Complex.I / h * cisH h t) t := by
  convert ((((hasDerivAt_id' t).div_const h).ofReal_comp).mul_const Complex.I).cexp using 1
  · rfl
  simp only [cisH, Complex.ofReal_div, Complex.ofReal_one]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma cisH_ibp {h : ℝ} {f : E → ℂ} (hh : 0 < h) (hf : Nice f) (ξ v : E) :
    (⟪ξ, v⟫_ℝ : ℂ) * (∫ x, cisH h ⟪ξ, x⟫_ℝ * f x) =
      (I * h) * ∫ x, cisH h ⟪ξ, x⟫_ℝ * fderiv ℝ f x v := by
  have hp : ContDiff ℝ ∞ (fun x : E => cisH h ⟪ξ, x⟫_ℝ) := by cd [smooth_cisH h]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
  · rw [mul_neg, ← neg_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have d : fderiv ℝ (fun x => cisH h ⟪ξ, x⟫_ℝ) x v =
        ⟪ξ, v⟫_ℝ • (I / h * cisH h ⟪ξ, x⟫_ℝ) := by
      fd lhs [deriv_cisH h]
      rw [inner_zero_left, zero_add]
    dsimp only
    rw [d, Complex.real_smul, mul_left_comm _ (I / h), mul_assoc (I / h),
      ← mul_assoc _ (I / h), neg_mul (I * _), phase_cancel hh, neg_neg, one_mul, mul_assoc]
  · have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ (fun x => cisH h ⟪ξ, x⟫_ℝ) x v) := by cd [hp]
    exact (hf.mul_left hd).integrable
  · exact ((hf.D v).mul_left hp).integrable
  · exact (hf.mul_left hp).integrable
  · exact fun x _ => hp.differentiable (by simp) x
  · exact fun x _ => hf.smooth.differentiable (by simp) x

end

/-! ### Decay by nonstationary phase

In preparation for the packet localization argument we include an optional
quadratic modulation. The linear oscillation at frequency `ξ/w` still gives
rapid decay for `‖ξ‖ ≫ δ`, since a derivative falling on this modulation costs
`O(δ/w)` (we're estimating on compact sets with `0 < w ≤ δ`).
-/

namespace Quadratic

open Complex (I)
open scoped RealInnerProductSpace

def quad (σ δ w : ℝ) (Y : E) := cisH w (-(σ * δ) / 2 * ‖Y‖ ^ 2)

variable {w : ℝ}

lemma smooth_quad (σ δ w : ℝ) : ContDiff ℝ ∞ (quad (E := E) σ δ w) :=
  (smooth_cisH w).comp (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ)))

private lemma d_quad (σ δ : ℝ) (hw : 0 < w) (e Y : E) :
    (I * w) * fderiv ℝ (quad σ δ w) Y e =
      δ * (σ * (⟪Y, e⟫ : ℂ)) * quad σ δ w Y := by
  let c := -(σ * δ) / 2
  have hd := ((deriv_cisH w _).hasFDerivAt.comp Y
    ((hasStrictFDerivAt_norm_sq Y).hasFDerivAt.const_mul c)).fderiv
  change fderiv ℝ (quad σ δ w) Y = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply, smul_apply,
    smul_apply, two_smul, ← two_mul]
  change _ * ((c * (2 * ⟪Y, e⟫)) • (I / w * quad σ δ w Y)) = _
  rw [Complex.real_smul, mul_left_comm (I * _), ← mul_assoc (I * _)]
  rw [phase_cancel hw, neg_one_mul, ← neg_mul_comm, ← Complex.ofReal_neg]
  unfold c
  push_cast
  ring

/-- New amplitude after one integration by parts; `c = ω/δ`. -/
private def advance (σ c : ℝ) (e : E) (a : E → ℂ) (Y : E) : ℂ :=
  I * c * fderiv ℝ a Y e + σ * (⟪Y, e⟫ : ℂ) * a Y

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma smooth_advance {c : U → ℝ} {e : U → E} {a : U → E → ℂ}
    (σ : ℝ) (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (ha : ContDiff ℝ ∞ (uncurry a)) :
    ContDiff ℝ ∞ (uncurry fun u => advance σ (c u) (e u) (a u)) := by
  unfold uncurry advance
  cd [hc, he, ha]

private lemma advance_support (σ c : ℝ) (e : E) {a : E → ℂ} :
    support (advance σ c e a) ⊆ tsupport a := by
  intro Y h
  by_cases ha : a Y = 0
  · change advance σ c e a Y ≠ 0 at h
    rw [advance, ha, mul_zero, add_zero] at h
    exact d_mem (right_ne_zero_of_mul h)
  · exact subset_tsupport a ha

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def chirped (σ δ w : ℝ) (ξ : E) (a : E → ℂ) : ℂ :=
  ∫ Y, cisH w ⟪ξ, Y⟫ * (quad σ δ w Y * a Y)

private lemma recursion (σ : ℝ) {δ c : ℝ} (hw : 0 < w) (hc : w = δ * c) (ξ e : E)
    {a : E → ℂ} (ha : Nice a) :
    (⟪ξ, e⟫ : ℂ) * chirped σ δ w ξ a = δ * chirped σ δ w ξ (advance σ c e a) := by
  have hq := smooth_quad (E := E) σ δ w
  rw [chirped, cisH_ibp hw (ha.mul_left hq), ← integral_const_mul,
    chirped, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  dsimp only
  rw [mul_left_comm (I * _), mul_left_comm (δ : ℂ)]
  congr 1
  rw [fderiv_fun_mul (hq.differentiable (by simp) _) (ha.smooth.differentiable (by simp) _),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_add, mul_left_comm (I * _) (a Y), d_quad σ δ hw, advance, hc, Complex.ofReal_mul]
  ring

/-- Induction along a fixed direction; include both `c = w/δ` and the direction
in the smooth parameter family. -/
private lemma chirped_pow {c : U → ℝ} {e : U → E} (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    {K : Set U} (hK : IsCompact K) {B : Set E} (hB : IsCompact B) (σ : ℝ) (k : ℕ)
    {a : U → E → ℂ} (ha : ContDiff ℝ ∞ (uncurry a)) (hs : ∀ u, support (a u) ⊆ B) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ K, ∀ δ w, 0 < δ → 0 < w → w = δ * c u → ∀ ξ,
      (1 + |⟪ξ, e u⟫| / δ)^k * ‖chirped σ δ w ξ (a u)‖ ≤ C := by
  induction k generalizing a with
  | zero =>
    obtain ⟨C, hC⟩ := (hK.prod hB).exists_bound_of_continuousOn ha.continuous.continuousOn
    refine ⟨|C| * volume.real B, by positivity, ?_⟩
    intro u hu δ w _ _ _ ξ
    rw [pow_zero, one_mul, chirped]
    refine norm_integral_le_volume hB (fun _ h =>
      hs u (right_ne_zero_of_mul (right_ne_zero_of_mul h))) (fun Y hY => ?_)
    rw [norm_mul, norm_cisH, norm_mul, quad, norm_cisH, one_mul, one_mul]
    exact (hC (u, Y) ⟨hu, hY⟩).trans (le_abs_self C)
  | succ k ih =>
    obtain ⟨C, hC, hm⟩ := ih ha hs
    obtain ⟨D, hD, hn⟩ := ih (smooth_advance σ hc he ha)
      (fun u => (advance_support ..).trans (closure_minimal (hs u) hB.isClosed))
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro u hu δ w hδ hw hc' ξ
    have nice : Nice (a u) := ⟨ha.comp (contDiff_const.prodMk contDiff_id),
      .of_support_subset_isCompact hB (hs u)⟩
    have hr := congrArg norm (recursion σ hw hc' ξ (e u) nice)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le] at hr
    rw [pow_succ, mul_assoc, add_mul, one_mul, div_mul_eq_mul_div, hr,
      mul_div_cancel_left₀ _ hδ.ne', mul_add]
    exact add_le_add (hm u hu δ w hδ hw hc' ξ) (hn u hu δ w hδ hw hc' ξ)

open Metric

lemma chirped_bound {K : Set U} (hK : IsCompact K) {B : Set E} (hB : IsCompact B)
    (σ : ℝ) (k : ℕ)
    {a : U → E → ℂ} (ha : ContDiff ℝ ∞ (uncurry a)) (hs : ∀ u, support (a u) ⊆ B) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ K, ∀ δ w, 0 < w → w ≤ δ → ∀ ξ,
      (1 + ‖ξ‖ / δ)^k * ‖chirped σ δ w ξ (a u)‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (uncurry fun z : (ℝ × E) × U => a z.2) :=
    ha.comp (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨C, hC, hm⟩ := chirped_pow contDiff_fst.fst contDiff_fst.snd
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall 0 1)).prod hK)
    hB σ k hd (fun z => hs z.2)
  refine ⟨C, hC, fun u hu δ w hw hw' ξ => ?_⟩
  have hδ := hw.trans_le hw'
  have he : ‖ξ‖⁻¹ • ξ ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hn := hm ((w/δ, ‖ξ‖⁻¹ • ξ), u)
    ⟨⟨⟨div_nonneg hw.le hδ.le, (div_le_one hδ).mpr hw'⟩, he⟩, hu⟩ δ w hδ hw
    (mul_div_cancel₀ w hδ.ne').symm ξ
  dsimp only at hn
  rwa [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, mul_comm ‖ξ‖⁻¹ ‖ξ‖,
    mul_inv_mul_cancel, abs_norm] at hn

end Quadratic

/-! ### With Weyl prefactor -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section
open Module Quadratic
open scoped Real

variable (E) in
def factor (h : ℝ) : ℝ := ((2 * π * h)^finrank ℝ E)⁻¹

/-- Integral in the momentum variable, including Weyl prefactor. -/
def osc (h : ℝ) (d : E) (a : E → ℂ) : ℂ :=
  factor E h * ∫ p, cisH h ⟪d, p⟫_ℝ * a p

variable {a b : E → ℂ} {h : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Nice.withPhase (ha : Nice a) (h : ℝ) (d : E) :
    Nice (fun p => cisH h ⟪d, p⟫_ℝ * a p) :=
  ha.mul_left (by cd [smooth_cisH h])

lemma osc_add (ha : Nice a) (hb : Nice b) (h : ℝ) (d : E) :
    osc h d (fun p => a p + b p) = osc h d a + osc h d b := by
  simp_rw [osc, mul_add,
    integral_add (ha.withPhase h d).integrable (hb.withPhase h d).integrable, mul_add]

lemma osc_sub (ha : Nice a) (hb : Nice b) (h : ℝ) (d : E) :
    osc h d (fun p => a p - b p) = osc h d a - osc h d b := by
  rw [eq_sub_iff_add_eq, ← osc_add (ha.sub hb) hb]
  simp only [sub_add_cancel]

lemma osc_mul (c : ℂ) (a : E → ℂ) (h : ℝ) (d : E) :
    osc h d (fun p => c * a p) = c * osc h d a := by
  simp_rw [osc, mul_left_comm _ c, integral_const_mul]
  exact mul_left_comm _ _ _

lemma osc_sum {ι : Type} [Fintype ι] {a : ι → E → ℂ} (ha : ∀ i, Nice (a i)) (h : ℝ) (d : E) :
    osc h d (fun p => ∑ i, a i p) = ∑ i, osc h d (a i) := by
  simp_rw [osc, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => ((ha i).withPhase h d).integrable), Finset.mul_sum]

lemma osc_ibp (ha : Nice a) (hh : 0 < h) (d v : E) :
    (⟪d, v⟫_ℝ : ℂ) * osc h d a =
      (Complex.I * h) * osc h d (fun p => fderiv ℝ a p v) := by
  unfold osc
  rw [mul_left_comm, cisH_ibp hh ha, mul_left_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma factor_norm (hh : 0 < h) : h ^ finrank ℝ E * ‖factor E h‖ ≤ 1 := by
  rw [factor, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_inv_rev, mul_inv_cancel_left₀ (pow_pos hh _).ne']
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    one_le_two (one_le_two.trans Real.two_le_pi)))

lemma osc_ne {f : E → ℂ} {h : ℝ} {d : E} (hn : osc h d f ≠ 0) : ∃ p, f p ≠ 0 := by
  unfold osc at hn
  obtain ⟨p, hp⟩ := integral_ne (right_ne_zero_of_mul hn)
  exact ⟨p, right_ne_zero_of_mul hp⟩

section Uniform
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a : X × E → ℂ}

private lemma osc_decay (ha : Nice a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h, 0 < h → ∀ d,
      (1 + ‖d‖/h)^N * (h ^ finrank ℝ E * ‖osc h d (fun p => a (x, p))‖) ≤ C := by
  obtain ⟨C, hC, H⟩ := chirped_bound (a := curry a)
    (ha.compact.image continuous_fst) (ha.compact.image continuous_snd) 0 N ha.smooth
    (fun x p hp => ⟨(x, p), subset_tsupport a hp, rfl⟩)
  refine ⟨C, hC, fun x h hh d => ?_⟩
  by_cases hz : osc h d (fun p => a (x,p)) = 0
  · rwa [hz, norm_zero, mul_zero, mul_zero]
  obtain ⟨p, hp⟩ := osc_ne hz
  rw [osc, norm_mul, Complex.norm_real, ← mul_assoc (h ^ _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (factor_norm hh)) (by positivity)) ?_
  have hq (Y : E) : quad 0 h h Y = 1 := by simp [quad, cisH]
  simpa only [chirped, hq, one_mul] using!
    H x ⟨(x,p), subset_tsupport a hp, rfl⟩ h h hh le_rfl d

lemma rapid_osc {ι : Type} (ha : Nice a) (g : ι → E × E → X)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    Rapid (fun i h z => osc h (z.1-z.2) (fun p => a (g i z, p))) := by
  refine ⟨fun i h => continuous_const.mul (param (ha.compact.image continuous_snd)
    (f := fun (q : (E × E) × E) =>
      cisH h ⟪q.1.1-q.1.2, q.2⟫_ℝ * a (g i q.1, q.2)) ?_ ?_).1.continuous, ?_⟩
  · cd [smooth_cisH h, ha.smooth, hg i]
  · exact fun z p hp => ⟨(g i z, p), subset_tsupport a (right_ne_zero_of_mul hp), rfl⟩
  · intro N
    obtain ⟨C, hC, H⟩ := osc_decay ha N
    exact ⟨C, hC, fun i h hh x y => H (g i (x, y)) h hh (x-y)⟩

end Uniform

end

/-! ## Weyl quantization -/

variable (E) in
abbrev OpSpace := Wave E →L[ℂ] Wave E

def mid (x y : E) : E := (2:ℝ)⁻¹ • (x+y)

/-- The Weyl kernel as in the paper. -/
def kernel (h : ℝ) (a : E × E → ℂ) (z : E × E) : ℂ :=
  osc h (z.1-z.2) (fun p => a (mid z.1 z.2, p))

/-- Weyl quantization on complex L²; see `Op_ae`. -/
def Op (h : ℝ) (a : E × E → ℂ) : OpSpace E :=
  kernelOp (kernel h a)

/-- Spatially cut off Weyl operator, with a chosen position cutoff; cf. `C_h` in the
paper. -/
def OpLocal (h : ℝ) (a : E × E → ℂ) (χ : E → ℝ) : OpSpace E :=
  mult (fun x => (χ x : ℂ)) ∘L Op h a ∘L mult (fun x => (χ x : ℂ))

lemma Nice.multLp {χ : E → ℝ} (hx : Nice χ) : MemLp (fun x => (χ x : ℂ)) ⊤ :=
  (hx.cont.memLp_of_hasCompactSupport hx.compact).ofReal

section Static
variable {a b : E × E → ℂ} {h : ℝ}

lemma rapid_kernel (ha : Nice a) : Rapid (fun (_ : Unit) h => kernel h a) :=
  rapid_osc ha (fun _ z => mid z.1 z.2) (by intro; unfold mid; cd)

/-- The Weyl action and convergence of all the integrals involved (the phase is
`cisH h s = exp(i s / h)` and `mid x y = (x+y)/2`). -/
lemma Op_ae (ha : Nice a) (hh : 0 < h) (v : Wave E) :
    (∀ x y, Integrable (fun p => cisH h ⟪x-y, p⟫_ℝ * a (mid x y, p))) ∧
    (∀ x, Integrable (fun y => kernel h a (x, y) * v y)) ∧
    Op h a v =ᵐ[volume] fun x => ∫ y, kernel h a (x, y) * v y := by
  have hk := (rapid_kernel ha).isKernel () hh
  exact ⟨fun _ _ => ((ha.slice _).withPhase ..).integrable,
    fun x => hk.int x v, hk.ae v⟩

lemma norm_Op (ha : Nice a) : ∃ C : ℝ, ∀ h, 0 < h → ‖Op h a‖ ≤ C := by
  obtain ⟨C, _, H⟩ := (rapid_kernel ha).norm_le
  exact ⟨C, H ()⟩

lemma Op_sub (ha : Nice a) (hb : Nice b) (hh : 0 < h) :
    Op h (fun z => a z - b z) = Op h a - Op h b := by
  unfold Op
  rw [← kernelOp_sub ((rapid_kernel ha).isKernel () hh) ((rapid_kernel hb).isKernel () hh)]
  congr 1
  funext z
  exact osc_sub (ha.slice _) (hb.slice _) h _

lemma Op_inner (ha : Nice a) (hh : 0 < h) (u v : Wave E) :
    ⟪u, Op h a v⟫_ℂ = ⟪Op h (fun z => conj (a z)) u, v⟫_ℂ := by
  have e : adj (kernel h a) = kernel h (fun z => conj (a z)) := by
    funext ⟨x, y⟩
    simp only [adj, kernel, osc, Prod.swap_prod_mk, map_mul, Complex.conj_ofReal,
      ← integral_conj]
    rw [show mid y x = mid x y by unfold mid; rw [add_comm]]
    simp only [← cisH_neg, ← inner_neg_left, neg_sub]
  unfold Op
  rw [((rapid_kernel ha).isKernel () hh).inner, e]

end Static

/-! ### Spacetime and amplitudes -/

/-- Time with either phase-space or two position variables. -/
abbrev ST (E : Type) := ℝ × E × E

/-- Amplitude variables ((time, position, momentum), displacement). -/
abbrev More (E : Type) := ST E × E

def slice {X Y : Type} (f : ℝ × X → Y) (t : ℝ) (x : X) := f (t, x)

variable {b : ST E → ℂ} {A : More E → ℂ}

lemma rapid_slices (hb : Nice b) : Rapid (fun t h => kernel h (slice b t)) :=
  rapid_osc
    (hb.comp (p := fun q : (ℝ × E) × E => (q.1.1, q.1.2, q.2)) (by cd)
      (fun z => ((z.1, z.2.1), z.2.2)) (by fun_prop) (fun _ => rfl))
    (fun t z => (t, mid z.1 z.2)) (by intro; unfold mid; cd)

/-- Change to midpoint and displacement. -/
def center (z : ST E) : ST E := (z.1, mid z.2.1 z.2.2, z.2.1-z.2.2)

def endpoints (w : ST E) : ST E :=
  (w.1, w.2.1 + (2:ℝ)⁻¹ • w.2.2, w.2.1 - (2:ℝ)⁻¹ • w.2.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma endpoints_center (z : ST E) : endpoints (center z) = z := by
  simp only [endpoints, center, mid]
  exact Prod.ext rfl (Prod.ext (by dsimp; module) (by dsimp; module))

/-- Amplitude evaluation at time, midpoint and displacement, then momentum p. -/
def atMid (A : More E → ℂ) (w : ST E) (p : E) : ℂ :=
  A ((w.1, w.2.1, p), w.2.2)

/-- Kernel with compact double symbol, in centered coordinates. -/
def ampMid (h : ℝ) (A : More E → ℂ) (w : ST E) : ℂ :=
  osc h w.2.2 (atMid A w)

def ampK (h : ℝ) (A : More E → ℂ) (z : ST E) : ℂ :=
  ampMid h A (center z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nice_atMid (ha : Nice A) : Nice (fun q : ST E × E => atMid A q.1 q.2) := by
  unfold atMid
  exact ha.comp (by cd) (fun z => ((z.1.1, z.1.2.1, z.2), z.1.2.2))
    (by unfold More ST; fun_prop) (fun _ => rfl)

lemma rapid_ampK (ha : Nice A) : Rapid (fun t h => slice (ampK h A) t) :=
  rapid_osc (nice_atMid ha) (fun t z => center (t, z)) (by intro; unfold center mid; cd)

/-- The integrand for a centered kernel, with prefactor. -/
def integrand (h : ℝ) (A : More E → ℂ) (z : ST E × E) : ℂ :=
  factor E h * (cisH h ⟪z.1.2.2, z.2⟫_ℝ * atMid A z.1 z.2)

lemma ampMid_eq (h : ℝ) (A : More E → ℂ) :
    ampMid h A = fun w => ∫ p, integrand h A (w, p) := by
  funext w
  exact (integral_const_mul _ _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nice_integrand (ha : Nice A) (h : ℝ) : Nice (integrand h A) :=
  ((nice_atMid ha).mul_left (by cd [smooth_cisH h])).mul_left (by cd)

lemma nice_ampMid (ha : Nice A) (h : ℝ) : Nice (ampMid h A) := by
  rw [ampMid_eq]
  exact (nice_integrand ha h).integral

lemma nice_ampK (ha : Nice A) (h : ℝ) : Nice (ampK h A) :=
  (nice_ampMid ha h).comp (by unfold center mid; cd) endpoints
    (by unfold endpoints; fun_prop) endpoints_center

/-! ### Cutting off close to the diagonal -/

structure IsCutoff (c : E → ℂ) : Prop where
  nice : Nice c
  one : ∀ᶠ x in 𝓝 0, c x = 1
  even (x) : c (-x) = c x

/-- The double symbol c(displacement)b. -/
def cut (c : E → ℂ) (b : ST E → ℂ) (z : More E) : ℂ :=
  c z.2 * b z.1

variable {c : E → ℂ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma IsCutoff.cut (hc : IsCutoff c) (hb : Nice b) : Nice (cut c b) :=
  hb.sep hc.nice

lemma ampK_cut (h : ℝ) (c : E → ℂ) (b : ST E → ℂ) (t : ℝ) (z : E × E) :
    ampK h (cut c b) (t, z) = c (z.1-z.2) * kernel h (slice b t) z :=
  osc_mul (c (z.1-z.2)) (fun p => b (t, mid z.1 z.2, p)) h (z.1-z.2)

lemma norm_cut (hb : Nice b) (hc : IsCutoff c) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h, 0 < h →
      ‖kernelOp (slice (ampK h (cut c b)) t) - Op h (slice b t)‖ ≤ C * h^N := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hc.one
  refine (rapid_ampK (hc.cut hb)).norm_sub (rapid_slices hb) hr ?_ N
  intro t ht x y hxy
  rw [slice, ampK_cut, h (by simpa only [dist_zero_right] using hxy), one_mul]

open Metric

omit [MeasurableSpace E] [BorelSpace E] in
lemma exists_cutoff {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ c : E → ℂ, IsCutoff c ∧ tsupport c ⊆ closedBall 0 R ∧
      ∀ x ∈ closedBall (0 : E) r, c x = 1 := by
  let f : ContDiffBump (0 : E) := ⟨r, R, hr, hR⟩
  have e x (hx : x ∈ closedBall (0 : E) r) : (f x : ℂ) = 1 :=
    Complex.ofReal_eq_one.mpr (f.one_of_mem_closedBall hx)
  have sub : tsupport (fun x => (f x : ℂ)) ⊆ tsupport f :=
    closure_mono (fun x hx => Complex.ofReal_ne_zero.mp hx)
  exact ⟨fun x => (f x : ℂ),
    ⟨⟨by cd [f.contDiff (n := ⊤)],
      f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) sub⟩,
      mem_of_superset (closedBall_mem_nhds _ hr) e, fun x => congrArg Complex.ofReal (f.neg x)⟩,
    sub.trans f.tsupport_eq.subset, e⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma exists_cutoff_small {V : Set E} (hv : V ∈ 𝓝 0) :
    ∃ c, IsCutoff c ∧ tsupport c ⊆ V := by
  obtain ⟨R, hR, h⟩ := nhds_basis_closedBall.mem_iff.mp hv
  obtain ⟨c, hc, hs, _⟩ := exists_cutoff (E := E) (half_pos hR) (half_lt_self hR)
  exact ⟨c, hc, hs.trans h⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma exists_margin {C O : Set (E × E)} (hc : IsCompact C) (ho : IsOpen O) (hi : C ⊆ O) :
    ∃ c, IsCutoff c ∧ ∀ x y p : E, (mid x y, p) ∈ C → x-y ∈ tsupport c →
      (x, p) ∈ O ∧ (y, p) ∈ O := by
  let U := {z : (E × E) × E |
    (z.1.1 + (2:ℝ)⁻¹ • z.2, z.1.2) ∈ O} ∩ {z | (z.1.1 - (2:ℝ)⁻¹ • z.2, z.1.2) ∈ O}
  have hu : IsOpen U := (ho.preimage (by fun_prop)).inter (ho.preimage (by fun_prop))
  have hs : C ×ˢ {0} ⊆ U := by
    rintro ⟨⟨x, p⟩, d⟩ ⟨hx, hd⟩
    change d = 0 at hd
    simp only [U, mem_inter_iff, mem_ofPred_eq, hd, smul_zero, add_zero, sub_zero]
    exact ⟨hi hx, hi hx⟩
  obtain ⟨_, V, _, hv, hc', hv', h⟩ := generalized_tube_lemma hc isCompact_singleton hu hs
  obtain ⟨c, hcut, hsub⟩ := exists_cutoff_small (hv.mem_nhds (hv' rfl))
  refine ⟨c, hcut, fun x y p hm hd => ?_⟩
  let z : ST E := (0, x, y)
  suffices ((endpoints (center z)).2.1, p) ∈ O ∧ ((endpoints (center z)).2.2, p) ∈ O by
    rwa [endpoints_center] at this
  exact @h ((mid x y, p), x-y) ⟨hc' hm, hsub hd⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl
