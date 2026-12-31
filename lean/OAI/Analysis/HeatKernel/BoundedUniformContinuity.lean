module

public import OAI.Analysis.HeatKernel.Action
public import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-! # Heat on bounded uniformly C^k functions

`k` is always the input order; `l` the output order.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel

open RCLike (re)
open scoped FastNormed FastVector FastLp FastVorticity

section
variable {d : ℕ} {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- For `re z > 0`, or `z = 0` and `l ≤ k`: the heat operator on BUC. -/
def heatBUC (k l : ℕ) (z : 𝕜) : BUC k (V d) E →L[𝕜] BUC l (V d) E :=
  Classical.epsilon fun L => ∀ f, ⇑(L f) = heat z f

end

/-! ## Convolution by translation on BUC -/

namespace KernelOperators

section

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E]

section

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {U : α → E →ₗᵢ[𝕜] E}
  (h : ∀ f, AEStronglyMeasurable (fun y => U y f) μ)

include h in
omit [NormedSpace ℝ E] in
lemma integrable_action {k : α → 𝕜} (hk : Integrable k μ) (f : E) :
    Integrable (fun y => k y • U y f) μ :=
  (hk.norm.mul_const ‖f‖).mono' (hk.1.smul (h f))
    (Eventually.of_forall fun _ => by rw [norm_smul, LinearIsometry.norm_map])

def action : CBilin 𝕜 (Lp 𝕜 1 μ) E E := by
  have hi (k : Lp 𝕜 1 μ) := integrable_action h (L1.integrable_coeFn k)
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (k : Lp 𝕜 1 μ) f => ∫ y, k y • U y f ∂μ) ?_ ?_ ?_ ?_) 1 ?_
  · intro k l f
    rw [← integral_add (hi k f) (hi l f)]
    refine integral_congr_ae ((Lp.coeFn_add k l).mono fun y he => ?_)
    dsimp only
    rw [he, Pi.add_apply, add_smul]
  · intro c k f
    rw [← integral_smul]
    refine integral_congr_ae ((Lp.coeFn_smul c k).mono fun y he => ?_)
    dsimp only
    rw [he, Pi.smul_apply, smul_assoc]
  · intro k f g
    simp_rw [map_add, smul_add]
    exact integral_add (hi k f) (hi k g)
  · intro c k f
    simp_rw [map_smul, ← integral_smul, smul_comm c]
  · intro k f
    change ‖∫ y, k y • U y f ∂μ‖ ≤ _
    rw [one_mul, L1.norm_eq_integral_norm, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [norm_smul]

lemma action_le (k : Lp 𝕜 1 μ) : ‖action h k‖ ≤ ‖k‖ := by
  have hn : ‖action h‖ ≤ 1 := by
    unfold action
    exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  exact ((action h).le_opNorm k).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

lemma action_apply (k : Lp 𝕜 1 μ) (f : E) :
    action h k f = ∫ y, k y • U y f ∂μ := rfl

end

variable {d k : ℕ}

lemma shift_meas (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] (f : BUC k (V d) E) :
    AEStronglyMeasurable (fun y => BUC.shiftLI 𝕜 (-y) f) volume :=
  (f.continuous_shift.comp continuous_neg).aestronglyMeasurable

def convOperator (k : ℕ) : CBilin 𝕜 (Space d 1 𝕜) (BUC k (V d) E) (BUC k (V d) E) :=
  action (U := fun y => BUC.shiftLI 𝕜 (-y)) (shift_meas 𝕜)

def convBUC (k : ℕ) (g : V d → 𝕜) : BUC k (V d) E →L[𝕜] BUC k (V d) E :=
  convOperator k (asLp 1 g)

lemma convBUC_le (k : ℕ) (g : V d → 𝕜) :
    ‖convBUC (E := E) k g‖ ≤ ‖asLp 1 g‖ :=
  action_le _ _

variable {g : V d → 𝕜}

lemma convBUC_apply (hg : MemLp g 1 volume) (f : BUC k (V d) E) :
    convBUC k g f = ∫ y, g y • f.shift (-y) := by
  rw [convBUC, convOperator, action_apply]
  refine integral_congr_ae ((asLp_ae hg).mono fun _ he => ?_)
  dsimp only
  rw [he, BUC.shiftLI_apply]

variable [CompleteSpace E]

lemma convBUC_coe (hg : MemLp g 1 volume) (f : BUC k (V d) E) :
    ⇑(convBUC k g f) = convolution g f (scale 𝕜 E) volume := by
  have hi := integrable_action (E := BUC k (V d) E) (U := fun y => BUC.shiftLI 𝕜 (-y))
      (μ := volume) (shift_meas 𝕜)
      (memLp_one_iff_integrable.mp hg) f
  simp only [BUC.shiftLI_apply] at hi
  rw [convBUC_apply hg]
  funext x
  refine ((BUC.evalCLM 𝕜 x).integral_comp_comm hi).symm.trans ?_
  simp only [convolution_def, sub_eq_neg_add]
  rfl

/-- Lift a continuous linear map along an injective one; boundedness is automatic. -/
lemma lift_injective {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z]
    [CompleteSpace X] [CompleteSpace Y]
    (a : X →L[𝕜] Z) (b : Y →L[𝕜] Z) (hb : Function.Injective b)
    (f : X → Y) (h : ∀ x, b (f x) = a x) :
    ∃ L : X →L[𝕜] Y, ⇑L = f := by
  let g : X →ₗ[𝕜] Y := {
    toFun := f
    map_add' := fun x y => hb (by simp only [map_add, h])
    map_smul' := fun c x => hb (by simp [h]) }
  refine ⟨⟨g, g.continuous_of_isClosed_graph ?_⟩, rfl⟩
  have he : (g.graph : Set (X × Y)) = {p | a p.1 = b p.2} := by
    ext p
    refine ((g.mem_graph_iff p).trans eq_comm).trans ?_
    change f p.1 = p.2 ↔ a p.1 = b p.2
    rw [← h, hb.eq_iff]
  rw [he]
  exact isClosed_eq (a.continuous.comp continuous_fst) (b.continuous.comp continuous_snd)

variable {l : ℕ} {z : 𝕜}

lemma convBUC_gaussianKernel (hz : 0 < re z) (f : BUC k (V d) E) :
    ⇑(convBUC k (gaussianKernel z) f) = heat z f := by
  rw [convBUC_coe ((solution_gaussianKernel d).memLp hz le_rfl)]
  exact (evolutionOperator_heat.eq hz _).symm

lemma coe_heatBUC (l : ℕ) (hz : 0 < re z) :
    ∀ f : BUC k (V d) E, ⇑(heatBUC k l z f) = heat z f := by
  refine Classical.epsilon_spec (p := fun L : BUC k (V d) E →L[𝕜] BUC l (V d) E =>
    ∀ f, ⇑(L f) = heat z f) ?_
  let a := (BUC.orderCLM 𝕜 (Nat.zero_le k)).comp
    (convBUC (E := E) (d := d) k (gaussianKernel z))
  let b := BUC.orderCLM (E := V d) (F := E) 𝕜 (Nat.zero_le l)
  have hb : Function.Injective b := fun _ _ h => BUC.ext (fun x => DFunLike.congr_fun h x)
  let T (f : BUC k (V d) E) : BUC l (V d) E :=
    BUC.ofBC (evolutionOperator_heat.bc hz le_top (bc_memLp f.bc) _)
  have he (f) : b (T f) = a f := BUC.ext (congrFun (convBUC_gaussianKernel hz f).symm)
  obtain ⟨L, hL⟩ := lift_injective a b hb T he
  exact ⟨L, by rw [hL]; exact fun _ => rfl⟩

lemma heatBUC_eq (k : ℕ) (hz : 0 < re z) :
    heatBUC (E := E) (d := d) k k z = convBUC k (gaussianKernel z) :=
  ContinuousLinearMap.ext fun f => BUC.ext
    (congrFun ((coe_heatBUC k hz f).trans (convBUC_gaussianKernel hz f).symm))

omit [CompleteSpace E] in
lemma heatBUC_zero_le (h : l ≤ k) (f : BUC k (V d) E) :
    heatBUC k l (0 : 𝕜) f = f.order h := by
  have he : ∀ g : BUC k (V d) E, ⇑(heatBUC k l (0 : 𝕜) g) = heat (0 : 𝕜) g :=
    Classical.epsilon_spec (p := fun L : BUC k (V d) E →L[𝕜] BUC l (V d) E =>
        ∀ g, ⇑(L g) = heat (0 : 𝕜) g)
      ⟨BUC.orderCLM 𝕜 h, fun _ => by rw [heat_zero]; rfl⟩
  exact BUC.ext (congrFun ((he f).trans (heat_zero _)))

lemma convBUC_partialDeriv (i : Fin d) (hz : 0 < re z) (f : BUC k (V d) E) :
    ⇑(convBUC k (partialDeriv i (gaussianKernel z)) f) = partialDeriv i (heat z f) := by
  rw [convBUC_coe]
  · exact (evolutionOperator_heat.iteratedPartialDeriv_eq hz le_top (bc_memLp f.bc) [i]).symm
  · exact ((solution_gaussianKernel d).solution_diff [i]).memLp hz le_rfl

end

section

open Metric

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {C : ℝ}

lemma perturb_sector {z w : 𝕜} (hs : z ∈ heatSector 1) (hw : ‖w - z‖ ≤ re z / 2) :
    re z / 2 ≤ re w ∧ w ∈ heatSector 3 := by
  have hl : re z / 2 ≤ re w := by
    have h := RCLike.re_le_norm (z - w)
    rw [map_sub, norm_sub_rev] at h
    linarith only [h, hw]
  refine ⟨hl, (div_nonneg hs.1 (by norm_num)).trans hl, (norm_le_norm_sub_add w z).trans ?_⟩
  linarith only [hw, hl, hs.2]

lemma sector_mvt (hC : 0 ≤ C) (hf : ∀ z, 0 < re z → HasDerivAt f (g z) z)
    (hg : ∀ z, 0 < re z → z ∈ heatSector 3 → ‖g z‖ ≤ C / re z)
    {z w : 𝕜} (hz : z ∈ heatSector 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hw : ‖w - z‖ ≤ δ * re z) :
    ‖f w - f z‖ ≤ 2 * C * δ := by
  rcases hz.1.eq_or_lt with he | hp
  · have he' : w = z := by simpa [← he, sub_eq_zero] using hw
    rw [he', sub_self, norm_zero]; positivity
  have hv {v} (h : v ∈ closedBall z (re z / 2)) :=
    perturb_sector hz (w := v) (by rwa [← dist_eq_norm])
  have hd v (h : v ∈ closedBall z (re z / 2)) :=
    hf v ((half_pos hp).trans_le (hv h).1)
  have hm : w ∈ closedBall z (re z / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    refine hw.trans ((mul_le_mul_of_nonneg_right hδ' hp.le).trans_eq ?_)
    ring
  refine ((convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
    (C := C / (re z / 2)) (fun v h => (hd v h).differentiableAt) (fun v h => ?_)
    (mem_closedBall_self (half_pos hp).le) hm).trans ?_
  · rw [(hd v h).deriv]
    exact (hg v ((half_pos hp).trans_le (hv h).1) (hv h).2).trans
      (div_le_div_of_nonneg_left hC (half_pos hp) (hv h).1)
  · refine (mul_le_mul_of_nonneg_left hw (div_nonneg hC (half_pos hp).le)).trans_eq ?_
    field_simp

end

/-! ## Semigroup, differentiability, strong continuity -/

variable {d : ℕ} {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {k l : ℕ} {z w : 𝕜}

lemma heatBUC_add (m l : ℕ) (hz : 0 < re z) (hw : 0 < re w) (f : BUC k (V d) E) :
    heatBUC k l (z + w) f = heatBUC m l z (heatBUC k m w f) := by
  apply BUC.ext
  rw [coe_heatBUC _ (pos_re_add hz hw), coe_heatBUC _ hz, coe_heatBUC _ hw,
      evolutionOperator_heat.shift hz hw le_top (bc_memLp f.bc)]
  exact fun _ => rfl

lemma deriv_same (k : ℕ) (hz : 0 < re z) :
    HasDerivAt (heatBUC (d := d) (E := E) k k) (convBUC k (coordLaplacian (gaussianKernel z))) z :=
  ((convOperator (𝕜 := 𝕜) (d := d) (E := E) k).hasFDerivAt.comp_hasDerivAt z
    ((solution_gaussianKernel d).deriv_lp hz)).congr_of_eventuallyEq
    ((eventually_re_pos hz).mono fun _ hw => heatBUC_eq k hw)

private lemma diff_by_split {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    (S : 𝕜 → X →L[𝕜] X) (T : 𝕜 → X →L[𝕜] Y)
    (hs : ∀ z, 0 < re z → DifferentiableAt 𝕜 S z)
    (ht : ∀ z w, 0 < re z → 0 < re w → ∀ f, T (z + w) f = T z (S w f)) (hz : 0 < re z) :
    DifferentiableAt 𝕜 T z := by
  let a : 𝕜 := (re z / 2 : ℝ)
  have ha : 0 < re a := by simpa only [a, RCLike.ofReal_re] using half_pos hz
  have h : 0 < re (z - a) := by rw [map_sub, RCLike.ofReal_re]; linarith only [hz]
  have hd : DifferentiableAt 𝕜 (fun w => w - a) z := differentiableAt_id.sub_const a
  refine ((ContinuousLinearMap.compL 𝕜 X X Y (T a)).differentiableAt.comp z
    ((hs _ h).comp z hd)).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (eventually_re_pos h)] with w hw
  exact ContinuousLinearMap.ext fun f => by simpa using ht a (w - a) ha hw f

lemma differentiableAt_heatBUC (k l : ℕ) (hz : 0 < re z) :
    DifferentiableAt 𝕜 (heatBUC (d := d) (E := E) k l) z :=
  diff_by_split (heatBUC (𝕜 := 𝕜) (d := d) (E := E) k k) (heatBUC (𝕜 := 𝕜) (d := d) (E := E) k l)
    (fun _ hw => (deriv_same (d := d) (E := E) k hw).differentiableAt)
    (fun _ _ => heatBUC_add (d := d) (𝕜 := 𝕜) (E := E) (k := k) k l) hz

lemma deriv_heatBUC (hz : 0 < re z)
    {f g : BUC k (V d) E} (hf : BoundedContDiff 2 (⇑f)) (hg : ⇑g = coordLaplacian f) :
    deriv (heatBUC k k) z f = heatBUC k k z g := by
  apply BUC.ext
  rw [(deriv_same (d := d) (E := E) k hz).deriv, coe_heatBUC _ hz, hg,
    ← evolutionOperator_heat.coordLaplacian_comm hz hf,
      evolutionOperator_heat.coordLaplacian_eq hz le_top (bc_memLp hf),
    convBUC_coe ((solution_gaussianKernel d).solution_coordLaplacian.memLp hz le_rfl)]
  exact fun _ => rfl

lemma continuousOn_heatBUC (A : ℝ) (f : BUC k (V d) E) :
    ContinuousOn (fun z : 𝕜 => heatBUC k k z f) (heatSector A) := by
  have hc : Continuous (fun y => f.shift (-y)) := f.continuous_shift.comp continuous_neg
  refine continuousOn_sector (U := fun z : 𝕜 => heatBUC k k z f)
    (fun _ hz => (deriv_same (d := d) (E := E) k hz).continuousAt.clm_apply
      continuousAt_const) hc (fun _ => (f.norm_shift _).le)
    ?_ (fun z hz => ?_) A
  · rw [heatBUC_zero_le le_rfl, neg_zero, BUC.shift_zero]; rfl
  · rw [heatBUC_eq _ hz, convBUC_apply ((solution_gaussianKernel d).memLp hz le_rfl)]

/-! ## Bounds -/

omit [CompleteSpace E] in
private lemma estimate {m : ℝ} {g : 𝕜 → V d → 𝕜} (hg : IntegrableProfile m g) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, 0 < re z → z ∈ heatSector A → ∀ k,
      ‖convBUC (E := E) k (g z)‖ ≤ C * re z ^ (-(m / 2)) := by
  obtain ⟨C, hC, hb⟩ := hg.lp_le 1 A
  refine ⟨C, hC, fun {z} hz hs k => (convBUC_le ..).trans ?_⟩
  have e : decayPower d m 1 = -(m / 2) := by simp [decayPower, neg_div]
  rw [← e]
  exact hb hz hs

lemma norm_heatBUC_ofReal_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖heatBUC (d := d) (E := E) k k (t : 𝕜)‖ ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [RCLike.ofReal_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
    rw [heatBUC_zero_le le_rfl, one_mul]
    exact le_rfl
  · rw [heatBUC_eq _ (by simpa)]
    exact (convBUC_le ..).trans_eq (norm_gaussianKernel_lp ht)

lemma norm_heatBUC_le (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, z ∈ heatSector A → ∀ k, ‖heatBUC (d := d) (E := E) k k z‖ ≤ C := by
  obtain ⟨C, -, hb⟩ := estimate (E := E) (solution_gaussianKernel (𝕜 := 𝕜) d) A
  refine ⟨max 1 C, by positivity, fun {z} hs k => ?_⟩
  rcases eq_or_ne z 0 with rfl | hn
  · rw [← RCLike.ofReal_zero]
    exact (norm_heatBUC_ofReal_le k le_rfl).trans (le_max_left ..)
  · have hz := sector_re_pos hs hn
    rw [heatBUC_eq _ hz]
    exact le_max_of_le_right (by simpa using hb hz hs k)

omit [CompleteSpace E] in
lemma norm_convBUC_partialDeriv (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      ∀ k (i : Fin d), ‖convBUC (E := E) k
        (partialDeriv i (gaussianKernel z))‖ ≤ C * (√(re z))⁻¹ := by
  choose C _ hb using fun i =>
    estimate (E := E) ((solution_gaussianKernel (𝕜 := 𝕜) d).solution_diff [i]) A
  obtain ⟨M, hM⟩ := Finite.exists_le C
  refine ⟨max 1 M, by positivity, fun {z} hz hs k i => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hM i).trans (le_max_right 1 M))
    (by positivity : 0 ≤ (√(re z))⁻¹))
  simpa [iteratedPartialDeriv_cons, Real.sqrt_eq_rpow, Real.rpow_neg hz.le] using hb i hz hs k

lemma norm_heatBUC_near_real : ∃ C : ℝ, 0 < C ∧
    ∀ {t : ℝ}, 0 ≤ t → ∀ {w : 𝕜} {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 2 → ‖w - t‖ ≤ δ * t →
      ∀ k, ‖heatBUC (d := d) (E := E) k k w‖ ≤ 1 + C * δ := by
  obtain ⟨C, hC, hb⟩ := estimate (E := E)
    (solution_gaussianKernel (𝕜 := 𝕜) d).solution_coordLaplacian 3
  refine ⟨2 * C, by positivity, fun {t} ht {w δ} hδ hδ' hw k => ?_⟩
  rw [add_comm]
  refine (norm_le_norm_sub_add ..).trans
    (add_le_add ?_ (norm_heatBUC_ofReal_le (d := d) (E := E) (𝕜 := 𝕜) k ht))
  refine sector_mvt (f := heatBUC (d := d) (E := E) k k)
    (g := fun v : 𝕜 => convBUC k (coordLaplacian (gaussianKernel v))) hC.le
    (fun v => deriv_same (d := d) (E := E) (z := v) k)
    (fun v hv hs => ?_) (sector_ofReal ht) hδ hδ' (by rwa [RCLike.ofReal_re])
  simpa [div_eq_mul_inv, Real.rpow_neg hv.le] using hb hv hs k

omit [CompleteSpace E] in
lemma buc_succ (u : BUC (k + 1) (V d) E) {A B : ℝ} (hu : ∀ x, ‖u x‖ ≤ A)
    (hb : ∀ i x, JetBoundAt k 1 1 (partialDeriv i u) x B) :
    ‖u‖ ≤ A + d * B := by
  refine BUC.norm_le_iff.mpr fun x _ => ?_
  refine ((JetBoundAt.d_of_partialDeriv (fun i => hb i x)).of_fderiv u.contDiff.contDiffAt).weaken ?_
  simpa using hu x

lemma norm_heatBUC_succ_le (A : ℝ) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      ‖heatBUC (d := d) (E := E) k (k + 1) z‖ ≤ C * (1 + (√(re z))⁻¹) := by
  obtain ⟨B, hB, hb⟩ := norm_heatBUC_le (d := d) (𝕜 := 𝕜) (E := E) A
  obtain ⟨D, hD, hd⟩ := norm_convBUC_partialDeriv (d := d) (𝕜 := 𝕜) (E := E) A
  refine ⟨max B (d * D), by positivity, fun {z} hz hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
  let r := (√(re z))⁻¹
  refine (buc_succ _ (A := B * ‖f‖) (B := D * r * ‖f‖) (fun x => ?_) (fun i x => ?_)).trans ?_
  · rw [coe_heatBUC _ hz, ← coe_heatBUC k hz f]
    refine (BUC.norm_apply_le ..).trans (((heatBUC k k z).le_opNorm f).trans ?_)
    exact mul_le_mul_of_nonneg_right (hb hs k) (norm_nonneg _)
  · rw [coe_heatBUC _ hz, ← convBUC_partialDeriv _ hz f]
    refine (BUC.jetAt ..).weaken
      (((convBUC k (partialDeriv i (gaussianKernel z))).le_opNorm f).trans ?_)
    exact mul_le_mul_of_nonneg_right (hd hz hs k i) (norm_nonneg _)
  · unfold r
    rw [← mul_assoc, ← mul_assoc (d : ℝ), ← add_mul, mul_add, mul_one]
    gcongr
    · exact le_max_left ..
    · exact le_max_right ..

end KernelOperators

export KernelOperators (heatBUC_zero_le coe_heatBUC heatBUC_add deriv_heatBUC
  differentiableAt_heatBUC continuousOn_heatBUC
  norm_heatBUC_ofReal_le norm_heatBUC_le norm_heatBUC_near_real norm_heatBUC_succ_le)

variable {d : ℕ} {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

@[simp] theorem heatBUC_zero {k : ℕ} (f : BUC k (V d) E) :
    heatBUC k k (0 : 𝕜) f = f :=
  heatBUC_zero_le le_rfl f

end HeatKernel

end

end OAI.Analysis
