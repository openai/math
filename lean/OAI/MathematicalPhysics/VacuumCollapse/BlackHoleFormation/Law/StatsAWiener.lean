module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAAPI
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Brownian paths and existence
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

/-!
## Path

Continuous paths, Wiener uniqueness and elementary transformations.
-/

section

open Set Function
namespace WPath

public lemma measurable_eval (t : ℝ≥0) : Measurable fun w : WPath => w t :=
  (show Continuous _ from by fun_prop).measurable

public lemma measurable_coe : Measurable fun w : WPath => (w : ℝ≥0 → ℝ) :=
  Measurable.of_eval measurable_eval

/-- Paths can be recovered measurably from their values. -/
public lemma recover :
    ∃ f : (ℝ≥0 → ℝ) → WPath, Measurable f ∧ ∀ w : WPath, f w = w := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have e : MeasurableEmbedding fun w : WPath => w ∘ d :=
    (Measurable.of_eval fun i => measurable_eval (d i)).measurableEmbedding fun w u h =>
      DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq _).equalizer
        w.continuous u.continuous h)
  obtain ⟨f, mf, h⟩ := e.exists_measurable_extend measurable_id fun _ => inferInstance
  exact ⟨fun g => f (g ∘ d),
    mf.comp (Measurable.of_eval fun i => measurable_pi_apply (d i)),
    congrFun h⟩

public lemma measurable_of_eval {α : Type} [MeasurableSpace α]
    {f : α → WPath} (h : ∀ t, Measurable fun x => f x t) : Measurable f := by
  obtain ⟨g, mg, hg⟩ := recover
  have e : g ∘ (fun x => (f x : ℝ≥0 → ℝ)) = f := funext fun x => hg _
  exact e ▸ mg.comp (Measurable.of_eval h)

end WPath

namespace Wiener
variable {μ ν : Measure WPath}

public lemma pre (h : Wiener μ) : IsPreBrownianReal (fun t w => w t) μ :=
  h.toIsPreBrownianReal

public lemma prob (h : Wiener μ) : IsProbabilityMeasure μ :=
  (h.pre.hasLaw ∅).isProbabilityMeasure

public lemma zero (h : Wiener μ) : ∀ᵐ w ∂μ, w 0 = 0 :=
  h.pre.eval_zero_ae_eq_zero

private lemma limit (h : Wiener μ) :
    IsProjectiveLimit (μ.map fun w : WPath => (w : ℝ≥0 → ℝ)) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map (Finset.measurable_restrict _) WPath.measurable_coe]
  exact (h.pre.hasLaw I).map_eq

public lemma unique (hμ : Wiener μ) (hν : Wiener ν) : μ = ν := by
  obtain ⟨f, mf, hf⟩ := WPath.recover
  have e := congrArg (Measure.map f) (hμ.limit.unique hν.limit)
  have hi : f ∘ (fun w : WPath => (w : ℝ≥0 → ℝ)) = id := funext hf
  rwa [Measure.map_map mf WPath.measurable_coe, Measure.map_map mf WPath.measurable_coe,
    hi, Measure.map_id, Measure.map_id] at e

public lemma of_pre {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → WPath} (mX : Measurable X)
    (h : IsPreBrownianReal (fun t ω => X ω t) P) :
    Wiener (P.map X) := by
  refine ⟨⟨fun I => ?_⟩, Eventually.of_forall fun w => w.continuous⟩
  have mr : Measurable fun w : WPath => I.restrict w :=
    (Finset.measurable_restrict _).comp WPath.measurable_coe
  exact ⟨mr.aemeasurable, by rw [Measure.map_map mr mX]; exact (h.hasLaw I).map_eq⟩

end Wiener

namespace WPath

@[expose] public section

def shift (t : ℝ≥0) (w : WPath) : WPath :=
  ⟨fun s => w (t + s) - w t, by fun_prop⟩

def stop (t : ℝ≥0) (w : WPath) : WPath :=
  ⟨fun s => w (min t s), by fun_prop⟩

lemma shift_add (u t : ℝ≥0) (w : WPath) :
    shift (u + t) w = shift t (shift u w) := by
  ext s
  simp [shift, add_assoc]

lemma shift_zero {w : WPath} (h : w 0 = 0) : shift 0 w = w := by
  ext s
  simp [shift, h]

lemma continuous_shift : Continuous (uncurry shift) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : (ℝ≥0 × WPath) × ℝ≥0 => p.1.2 (p.1.1 + p.2) - p.1.2 p.1.1
  fun_prop

lemma continuous_stop : Continuous (uncurry stop) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : (ℝ≥0 × WPath) × ℝ≥0 => p.1.2 (min p.1.1 p.2)
  fun_prop

lemma measurable_shift (t : ℝ≥0) : Measurable (shift t) :=
  continuous_shift.measurable.comp (measurable_const.prodMk measurable_id)

lemma measurable_stop (t : ℝ≥0) : Measurable (stop t) :=
  continuous_stop.measurable.comp (measurable_const.prodMk measurable_id)

lemma measurable_scale (c : ℝ) : Measurable fun w : WPath => w.scale c :=
  measurable_of_eval fun _ => (measurable_eval _).div_const _

end

end WPath
namespace Wiener

open WPath
variable {μ : Measure WPath}

public lemma map_shift (h : Wiener μ) (t : ℝ≥0) : μ.map (shift t) = μ :=
  (of_pre (measurable_shift _) (h.pre.shift _)).unique h

/-- Weak Markov property on path space. -/
public lemma indep (h : Wiener μ) (t : ℝ≥0) : IndepFun (stop t) (shift t) μ := by
  obtain ⟨f, mf, hf⟩ := recover
  let g (x : Iic t → ℝ) := f (fun s => x ⟨min t s, min_le_left t s⟩)
  have mg : Measurable g :=
    mf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  convert (h.pre.indepFun_shift t).symm.comp mg mf using 1
  · exact (funext fun w => hf (stop t w)).symm
  · exact (funext fun w => hf (shift t w)).symm

public lemma map_scale (h : Wiener μ) {c : ℝ} (hc : c ≠ 0) :
    μ.map (fun w : WPath => w.scale c) = μ := by
  apply unique _ h
  apply of_pre (measurable_scale c)
  have hs := h.pre.smul (c := (c^2).toNNReal) (by positivity)
  rw [Real.coe_toNNReal _ (sq_nonneg c), Real.sqrt_sq_eq_abs] at hs
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · rw [abs_of_neg hc', inv_neg] at hs
    simpa [scale, div_eq_inv_mul, Pi.neg_def] using hs.neg
  · rw [abs_of_pos hc'] at hs
    simpa [scale, div_eq_inv_mul] using hs

end Wiener

/-- Push an arbitrary a.e. statement through a Borel map. (With both spaces
standard Borel, there is no need for measurability of the predicate.) -/
public lemma ae_forward {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} {p : β → Prop}
    (mf : Measurable f) (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  let := upgradeStandardBorel α
  let := upgradeStandardBorel β
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let G := {z : α × β | z.1 ∉ N ∧ f z.1 = z.2}
  have mG : MeasurableSet G :=
    (mN.compl.preimage measurable_fst).inter
      (measurableSet_eq_fun (mf.comp measurable_fst) measurable_snd)
  let g (x) := (x, f x)
  have mg : Measurable g := measurable_id.prodMk mf
  rw [ae_iff]
  by_contra hpos
  obtain ⟨K, hK, ck, lt⟩ :=
    mG.exists_isCompact_sdiff_lt (measure_ne_top (μ.map g) _) hpos
  let B := (Prod.snd '' K)ᶜ
  have mB : MeasurableSet B := (ck.image continuous_snd).measurableSet.compl
  have sub : {y | ¬p y} ⊆ B := by
    rintro _ hy ⟨⟨x,y⟩, hxy, rfl⟩
    obtain ⟨hx, rfl⟩ : x ∉ N ∧ f x = y := hK hxy
    exact hx (hN hy)
  apply not_le.mpr lt
  refine (measure_mono sub).trans ?_
  rw [Measure.map_apply mf mB, Measure.map_apply mg (mG.diff ck.measurableSet)]
  apply measure_mono_ae
  have : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff]
  filter_upwards [this] with x hx hB
  exact ⟨⟨hx, rfl⟩, fun h => hB ⟨_, h, rfl⟩⟩

public lemma Coupling.make {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [StandardBorelSpace Ω]
    {μ : Measure α} {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {W : Ω → WPath} {G : α → WPath → Prop}
    (mX : Measurable X) (mW : Measurable W)
    (hX : P.map X = μ) (hW : Wiener (P.map W))
    (h : ∀ᵐ ω ∂P, G (X ω) (W ω)) :
    Coupling μ G := by
  refine ⟨_, ?_, ?_, ae_forward (mX.prodMk mW) h⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (mX.prodMk mW)]
    exact hX
  · rw [Measure.snd, Measure.map_map measurable_snd (mX.prodMk mW)]
    exact hW

public lemma wienerAPI_of_good
    (good : ∀ {μ}, Wiener μ → ∀ᵐ w ∂μ, PathGood w) : WienerAPI where
  good := good
  consequence := by
    rintro α _ _ _ G P ⟨ν, rfl, hw, hg⟩ h
    have : IsProbabilityMeasure ν :=
      ⟨Measure.snd_univ.symm.trans hw.prob.measure_univ⟩
    apply ae_forward measurable_fst
    filter_upwards [hg, ae_of_ae_map measurable_snd.aemeasurable (good hw)] with p hg hp
    exact h _ _ hp hg
  transport := by
    rintro α β _ _ _ _ _ G f H ⟨ν, rfl, hw, hg⟩ c hc mf h
    have : IsProbabilityMeasure ν :=
      ⟨Measure.snd_univ.symm.trans hw.prob.measure_univ⟩

    refine Coupling.make (P := ν) (mf.comp measurable_fst)
      ((WPath.measurable_scale c).comp measurable_snd)
      (Measure.map_map mf measurable_fst).symm ?_ ?_
    · rw [← Measure.map_map (WPath.measurable_scale c) measurable_snd, ← Measure.snd,
        hw.map_scale hc]
      exact hw
    · filter_upwards [hg, ae_of_ae_map measurable_snd.aemeasurable (good hw),
        ae_of_ae_map measurable_fst.aemeasurable h] with p hg hp hx
      exact hx _ hp hg

end

/-!
## Pre

A compactness proof of the projective-limit step for pre-Brownian motion.
-/

section
namespace Wiener

open BrownianReal

public theorem exists_pre : ∃ (Ω : Type) (_ : MeasurableSpace Ω)
    (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (X : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (X t)) ∧ IsPreBrownianReal X P := by
  classical
  let K := ℝ≥0 → EReal
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let eval (I : Finset ℝ≥0) (x : K) : I → EReal := fun t => x t
  have ce (I) : Continuous (eval I) := continuous_pi fun t => continuous_apply _
  let inc (I : Finset ℝ≥0) (x : I → ℝ) : I → EReal := fun t => ↑(x t)
  have ci (I) : Continuous (inc I) := continuous_pi fun _ =>
    continuous_coe_real_ereal.comp (continuous_apply _)
  let m (I : Finset ℝ≥0) : ProbabilityMeasure (I → ℝ) :=
    ⟨projectiveFamily I, inferInstance⟩
  let constraints (I) :=
    {P : ProbabilityMeasure K |
      P.map (eval I) = (m I).map (inc I)}
  have cc (I) : IsClosed (constraints I) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (ce I)) continuous_const
  have stage (batch : Finset (Finset ℝ≥0)) :
      (Set.univ ∩ ⋂ I ∈ batch, constraints I).Nonempty := by
    let J := batch.biUnion id
    let extend (x : J → ℝ) : K := fun t => if h : t ∈ J then ↑(x ⟨t, h⟩) else 0
    have cx : Continuous extend := by
      refine continuous_pi fun t => ?_
      by_cases h : t ∈ J
      · simp only [extend, dite_eq_left h]
        exact continuous_coe_real_ereal.comp (continuous_apply _)
      · simp [extend, h, continuous_const]

    refine ⟨(m J).map extend, trivial,
      Set.mem_iInter₂.mpr fun I hI => ?_⟩
    have h : I ⊆ J := fun _ h => Finset.mem_biUnion.mpr ⟨I, hI, h⟩
    have he : eval I ∘ extend = inc I ∘ Finset.restrict₂ (π := fun _ => ℝ) h := by
      ext x t
      exact dite_eq_left (h t.property)
    apply Subtype.ext
    change Measure.map (eval I) ((projectiveFamily J).map extend) =
      (projectiveFamily I).map (inc I)
    rw [isProjectiveMeasureFamily_projectiveFamily J I h,
      Measure.map_map (ce I).measurable cx.measurable,
      Measure.map_map (ci I).measurable (Finset.measurable_restrict₂ h), he]
  obtain ⟨P, -, hP⟩ := isCompact_univ.inter_iInter_nonempty constraints cc stage
  let X (t) (x : K) := (x t).toReal
  have mX (t) : Measurable (X t) := measurable_ereal_toReal.comp (continuous_apply _).measurable
  refine ⟨K, inferInstance, P, inferInstance, X, mX, ⟨fun I => ?_⟩⟩
  let d (x : I → EReal) (t : I) := (x t).toReal
  have md : Measurable d := by unfold d; fun_prop
  change HasLaw (d ∘ eval I) (projectiveFamily I) P
  have hm : (P : Measure K).map (eval I) = (projectiveFamily I).map (inc I) :=
    congrArg Subtype.val (Set.mem_iInter.mp hP I)
  have hd : d ∘ inc I = id := by ext; simp [d, inc]
  exact ⟨(md.comp (ce I).measurable).aemeasurable, by
    rw [← Measure.map_map md (ce I).measurable, hm, Measure.map_map md (ci I).measurable,
      hd, Measure.map_id]⟩

end Wiener
end

/-!
## Kolmogorov

Dyadic Hölder modification on [0,1]. We sum high moments of scaled
increments over adjacent dyadics at all levels.
-/

section

namespace Dyadic

/-- A moment variant of Borel-Cantelli. -/
public lemma ae_bound {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    {f : ι → Ω → ℝ} {w M : ι → ℝ} {p : ℕ} (hp : p ≠ 0)
    (mf : ∀ i, Measurable (f i)) (hw : ∀ i, 0 < w i) (hM : ∀ i, 0 ≤ M i)
    (sumM : Summable M)
    (h : ∀ i, (∫⁻ ω, ENNReal.ofReal ((|f i ω| / w i)^p) ∂P) ≤ ENNReal.ofReal (M i)) :
    ∀ᵐ ω ∂P, ∃ C, 0 ≤ C ∧ ∀ i, |f i ω| ≤ C * w i := by
  let g i ω := ENNReal.ofReal ((|f i ω| / w i)^p)
  have mg i : Measurable (g i) := by unfold g; fun_prop
  have : ∀ᵐ ω ∂P, (∑' i, g i ω) < ∞ := by
    refine ae_lt_top (Measurable.tsum mg) (ne_of_lt ?_)
    rw [lintegral_tsum fun i => (mg i).aemeasurable]
    apply (ENNReal.tsum_le_tsum h).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg hM sumM]
    exact ENNReal.ofReal_lt_top
  filter_upwards [this] with ω hω
  refine ⟨max 1 (∑' i, g i ω).toReal, by positivity, fun i => (div_le_iff₀ (hw i)).mp ?_⟩
  rcases le_total (|f i ω| / w i) 1 with hlo|hi
  · exact le_max_of_le_left hlo
  exact le_max_of_le_right ((le_self_pow₀ hi hp).trans
    ((ENNReal.ofReal_le_iff_le_toReal hω.ne).mp (ENNReal.le_tsum (f := fun k => g k ω) i)))

def moment := ∫ x, |x| ^ 200 ∂(gaussianReal 0 1)
lemma moment_nn : 0 ≤ moment := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

lemma scaled_moment {Y : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P)
    (w : ℝ) :
    (∫⁻ ω, ENNReal.ofReal ((|Y ω| / w)^200) ∂P) =
      ENNReal.ofReal ((Real.sqrt v / w)^200 * moment) := by
  let c := Real.sqrt v
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : NNReal.mk (c^2) (sq_nonneg _) = v := Subtype.ext (Real.sq_sqrt v.2)
  have hc' : HasLaw (fun x => c * x) (gaussianReal 0 v) (gaussianReal 0 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_const_mul, hc2, mul_one, mul_zero]⟩
  have m : Measurable fun x : ℝ => ENNReal.ofReal ((|x| / w)^200) := by fun_prop
  have im : Integrable (fun x => |x|^200) (gaussianReal 0 1) := by
    apply MemLp.integrable_norm_pow (f := id) _ (by decide)
    exact_mod_cast memLp_id_gaussianReal 200
  have hn : 0 ≤ (c / w)^200 := by positivity
  rw [h.lintegral_comp m.aemeasurable, ← hc'.lintegral_comp m.aemeasurable,
    ENNReal.ofReal_mul hn, moment,
    ofReal_integral_eq_lintegral_ofReal im
      (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr fun x => ?_
  rw [abs_mul, abs_of_nonneg hc, mul_div_right_comm, mul_pow, ENNReal.ofReal_mul hn]

def r : ℝ := (1/2 : ℝ) ^ (0.49 : ℝ)

lemma r_pos : 0 < r := by unfold r; positivity

lemma r_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

lemma r_pow (n : ℕ) : r^n = ((1/2 : ℝ)^n) ^ (0.49 : ℝ) := by
  rw [r, ← Real.rpow_mul_natCast (by norm_num), mul_comm,
    Real.rpow_natCast_mul (by norm_num)]

lemma target (n : ℕ) {v : ℝ} (hv : v ≤ (1/2)^n) :
    (Real.sqrt v / r^n)^200 ≤ (1/4)^n := by
  let a : ℝ := (1/2)^n
  have ha : 0 < a := by unfold a; positivity
  rw [r_pow]
  calc
    _ ≤ (Real.sqrt a / a ^ (0.49 : ℝ))^200 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv) (by positivity)) _
    _ = a ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ha, ← Real.rpow_mul_natCast ha.le]
      norm_num
    _ = (1/4)^n := by unfold a; rw [pow_right_comm]; norm_num

abbrev Grid := (n : ℕ) × Fin (2^n)

lemma increments (mX : ∀ t, Measurable (X t)) (h : IsPreBrownianReal X P)
    (s t : Grid → ℝ≥0)
    (hst : ∀ i, |(s i : ℝ) - (t i : ℝ)| ≤ (1/2)^i.1) :
    ∀ᵐ ω ∂P, ∃ C, 0 ≤ C ∧ ∀ i, |X (s i) ω - X (t i) ω| ≤ C * r^i.1 := by
  have Mnn (i : Grid) : 0 ≤ (1/4)^i.1 * moment :=
    mul_nonneg (by positivity) moment_nn
  apply ae_bound (p := 200) (by decide) (by fun_prop)
    (fun i => pow_pos r_pos _) Mnn
  · rw [summable_sigma_of_nonneg Mnn]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, ← mul_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  · intro i
    change (∫⁻ ω, ENNReal.ofReal ((|(X (s i) - X (t i)) ω| / r^i.1)^200) ∂P) ≤ _
    rw [scaled_moment (h.hasLaw_sub _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (target _ (hst i)) moment_nn

def pt (n i : ℕ) : ℝ≥0 := i / 2^n
def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t : ℝ) * 2^n⌋₊
def approx (n : ℕ) (t : ℝ≥0) : ℝ≥0 := pt n (idx n t)

lemma pt_gap (n i : ℕ) :
    |(pt n i : ℝ) - pt n (i+1)| ≤ (1/2)^n := by
  unfold pt
  push_cast
  rw [← sub_div, sub_add_cancel_left, abs_div, abs_neg (1:ℝ), abs_one,
    abs_of_pos (show (0:ℝ) < 2^n by positivity), one_div, one_div, inv_pow]

lemma pt_next (n i : ℕ) : pt (n+1) (2*i) = pt n i := by
  ext
  unfold pt
  push_cast
  rw [pow_succ']
  field_simp

lemma floor_lo (n) (t : ℝ≥0) : (idx n t : ℝ) ≤ (t : ℝ) * 2^n :=
  Nat.floor_le (by positivity)

lemma floor_hi (n) (t : ℝ≥0) : (t : ℝ) * 2^n < (idx n t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma approx_gap (n) (t : ℝ≥0) : |(approx n t : ℝ) - t| ≤ (1/2)^n := by
  unfold approx pt
  push_cast
  rw [div_sub' (by positivity), abs_div,
    abs_of_pos (show (0:ℝ) < 2^n by positivity), one_div, inv_pow, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [floor_hi n t], by linarith [floor_lo n t]⟩

lemma idx_end (n) {t : ℝ≥0} (ht : t ≤ 1) : idx n t ≤ 2^n := by
  have := (floor_lo n t).trans (mul_le_of_le_one_left (by positivity) ht)
  exact_mod_cast this

lemma idx_next (n) (t : ℝ≥0) :
    2 * idx n t ≤ idx (n+1) t ∧ idx (n+1) t ≤ 2 * idx n t + 1 := by
  have e : (t : ℝ) * 2^(n+1) = t * 2^n * 2 := by rw [pow_succ, mul_assoc]
  constructor
  · apply Nat.le_floor
    push_cast
    rw [e]
    linarith only [floor_lo n t]
  · apply Nat.le_of_lt_succ
    apply Nat.floor_lt (by positivity) |>.mpr
    push_cast
    rw [e]
    linarith only [floor_hi n t]

lemma idx_adj (n) {s t : ℝ≥0} (hst : (t : ℝ) - s ≤ (1/2)^n) :
    idx n t ≤ idx n s + 1 := by
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)] at hst
  apply Nat.le_of_lt_succ
  apply Nat.floor_lt (by positivity) |>.mpr
  push_cast
  linarith only [hst, floor_hi n s]

structure Bound (f : ℝ≥0 → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  adj : ∀ n i, i < 2^n → dist (f (pt n i)) (f (pt n (i+1))) ≤ C * r^n

namespace Bound

variable {f : ℝ≥0 → ℝ} {C : ℝ} {s t : ℝ≥0}

lemma edge (h : Bound f C) {n i j : ℕ} (hlo : i ≤ j) (hhi : j ≤ i+1) (hj : j ≤ 2^n) :
    dist (f (pt n i)) (f (pt n j)) ≤ C * r^n := by
  rcases eq_or_lt_of_le hlo with rfl | hi
  · rw [dist_self]
    exact mul_nonneg h.nn (pow_nonneg r_pos.le _)
  · rw [le_antisymm hhi hi]
    exact h.adj n i (hi.trans_le hj)

lemma cross (h : Bound f C) (ht : t ≤ 1) (n : ℕ) :
    dist (f (approx n t)) (f (approx (n+1) t)) ≤ C * r^n := by
  rw [approx, ← pt_next]
  exact (h.edge (idx_next n t).1 (idx_next n t).2 (idx_end _ ht)).trans
    (mul_le_mul_of_nonneg_left
      (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg r_pos.le _) r_lt.le) h.nn)

lemma conv (h : Bound f C) (ht : t ≤ 1) :
    ∃ y, Tendsto (fun n => f (approx n t)) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ r_lt (f := fun n => f (approx n t)) (h.cross ht))

lemma holder (h : Bound f C) {g : ℝ≥0 → ℝ}
    (hg : ∀ t, t ≤ 1 → Tendsto (fun n => f (approx n t)) atTop (𝓝 (g t))) :
    ∃ K, 0 ≤ K ∧ ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 →
      dist (g s) (g t) ≤ K * dist s t ^ (0.49 : ℝ) := by
  have err u hu n := dist_le_of_le_geometric_of_tendsto _ _ r_lt (h.cross hu) (hg u hu) n
  let A := C / (1-r) + C + C / (1-r)
  have ha : 0 ≤ A := by
    have := h.nn
    have := sub_pos.mpr r_lt
    unfold A
    positivity
  refine ⟨A / r, div_nonneg ha r_pos.le, fun s t hs ht => ?_⟩
  by_cases he : s = t
  · subst t
    rw [dist_self]
    exact mul_nonneg (div_nonneg ha r_pos.le) (by positivity)
  have hd : dist s t ≤ 1 := by
    change |(s : ℝ) - t| ≤ 1
    exact abs_le.mpr ⟨neg_le_sub_iff_le_add.mpr
      (le_add_of_nonneg_of_le s.2 ht), (sub_le_self _ t.2).trans hs⟩
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near_of_lt_one (y := 1/2)
    (dist_pos.mpr he) hd (by norm_num) (by norm_num)
  have mid : dist (f (approx n s)) (f (approx n t)) ≤ C * r^n := by
    rcases le_total (idx n s) (idx n t) with hst|hts
    · rw [dist_comm] at hi
      exact h.edge hst (idx_adj n ((le_abs_self _).trans hi)) (idx_end _ ht)
    · rw [dist_comm]
      exact h.edge hts (idx_adj n ((le_abs_self _).trans hi)) (idx_end _ hs)
  calc
    _ ≤ C*r^n/(1-r) + C*r^n + C*r^n/(1-r) :=
      (dist_triangle4 _ _ _ _).trans (add_le_add
        (add_le_add ((dist_comm ..).trans_le (err s hs n)) mid)
        (err t ht n))
    _ = A * r^n := by unfold A; ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ r_pos, mul_assoc, ← pow_succ, r_pow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) lo.le (by norm_num)) ha

end Bound

lemma good_replace (mX : ∀ t, Measurable (X t)) (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsPreBrownianReal Y P ∧
      ∀ ω, ∃ C, Bound (fun t => Y t ω) C := by
  have good : ∀ᵐ ω ∂P, ∃ C, Bound (fun t => X t ω) C := by
    filter_upwards [increments mX h (fun i => pt i.1 i.2) (fun i => pt i.1 (i.2+1))
      (fun i => pt_gap ..)] with ω hω
    obtain ⟨C, Cnn, b⟩ := hω
    exact ⟨C, Cnn, fun n i hi => b ⟨n, i, hi⟩⟩
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  have : ∀ᵐ ω ∂P, ω ∉ N := by simpa [ae_iff]
  classical
  refine ⟨fun t ω => if ω ∈ N then 0 else X t ω,
    fun t => measurable_const.ite mN (mX t),
    h.congr (fun t => this.mono fun ω hn => (ite_eq_right hn).symm), fun ω => ?_⟩
  by_cases hn : ω ∈ N
  · simp only [hn, ite_true]
    exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
  · simp only [hn, ite_false]
    exact not_not.mp fun hb => hn (hN hb)

lemma ae_lim (mX : ∀ t, Measurable (X t)) (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (approx n t) ω) atTop (𝓝 (X t ω)) := by
  filter_upwards [increments mX h (fun i => approx i.1 t) (fun _ => t)
    (fun _ => approx_gap ..)] with ω hω
  obtain ⟨C, -, b⟩ := hω
  have : Tendsto (fun n : ℕ => C * r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one r_pos.le r_lt).const_mul C
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => b ⟨n,0⟩) this)

public theorem unit_holder (mX : ∀ t, Measurable (X t)) (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsPreBrownianReal Y P ∧
      ∀ ω, ∃ K, 0 ≤ K ∧ ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 →
        dist (Y s ω) (Y t ω) ≤ K * dist s t ^ (0.49 : ℝ) := by
  obtain ⟨Z, mZ, hZ, hB⟩ := good_replace mX h
  let Y (t : ℝ≥0) (ω : Ω) :=
    if t ≤ 1 then limUnder atTop (fun n => Z (approx n t) ω) else Z t ω

  have hlim ω (t : ℝ≥0) (ht : t ≤ 1) :
      Tendsto (fun n => Z (approx n t) ω) atTop (𝓝 (Y t ω)) := by
    obtain ⟨_, b⟩ := hB ω
    rw [show Y t ω = _ from ite_eq_left ht]
    exact tendsto_nhds_limUnder (b.conv ht)
  refine ⟨Y, fun t => ?_, hZ.congr (fun t => ?_), fun ω => ?_⟩
  · by_cases ht : t ≤ 1
    · exact measurable_of_tendsto_metrizable (fun n => mZ (approx n t))
        (tendsto_pi_nhds.mpr fun ω => hlim ω t ht)
    · simpa only [Y, ite_eq_right ht] using mZ t
  · by_cases ht : t ≤ 1
    · exact (ae_lim mZ hZ t).mono fun ω hl => tendsto_nhds_unique hl (hlim ω t ht)
    · exact Eventually.of_forall fun _ => (ite_eq_right ht).symm
  · obtain ⟨_, b⟩ := hB ω
    exact b.holder (g := fun t => Y t ω) (hlim ω)

end Dyadic

end

/-!
## Existence

Wiener measure and growth via time inversion: the Hölder modification
on [0,1] suffices.
-/

namespace Wiener

def H (K : ℝ) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ s t, s ≤ 1 → t ≤ 1 → dist (f s) (f t) ≤ K * dist s t ^ (0.49 : ℝ)

def back (f : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := u * f (1/u)

def path (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := back f (1+t) - back f 1

variable {f : ℝ≥0 → ℝ} {K : ℝ}

lemma path_cont (h : H K f) : Continuous (path f) := by
  let g (t : ℝ≥0) := 1/(1+t)
  have cg : Continuous g := by unfold g; fun_prop (disch := intro; positivity)
  have gb (t) : g t ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ 1+t from le_self_add) |>.trans (by simp)
  have cf : Continuous (f ∘ g) := by
    apply continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr ?_
    have cc : Continuous fun s => K * dist (g s) (g t) ^ (0.49 : ℝ) := by
      fun_prop (disch := norm_num)
    apply squeeze_zero (fun _ => dist_nonneg) (fun s => h _ _ (gb s) (gb t))
    simpa [Real.zero_rpow (by norm_num : (0.49 : ℝ) ≠ 0)] using cc.tendsto t
  exact ((show Continuous (fun t : ℝ≥0 => ((1+t : ℝ≥0) : ℝ)) by fun_prop).mul cf).sub
    continuous_const

lemma split_pow {x : ℝ} (hx : 0 ≤ x) : x = x^(0.49 : ℝ) * x^(0.51 : ℝ) := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

lemma algebra {d u v : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hu : 0 < u)
    (huv : u ≤ v) (hdv : d ≤ v) :
    u * (K * (d/(u*v))^(0.49 : ℝ)) + d * (K * (1/v)^(0.49 : ℝ)) ≤
      2 * K * d^(0.49 : ℝ) * v^(0.02 : ℝ) := by
  have hv := hu.trans_le huv
  rw [Real.div_rpow hd (by positivity), Real.mul_rpow hu.le hv.le,
    Real.div_rpow zero_le_one hv.le, Real.one_rpow]
  calc
    _ = K * d^(0.49 : ℝ) * ((u^(0.51 : ℝ) + d^(0.51 : ℝ)) / v^(0.49 : ℝ)) := by
      have uh : u^(0.49 : ℝ) ≠ 0 := by positivity
      nth_rw 1 [split_pow hu.le]
      nth_rw 2 [split_pow hd]
      field_simp
    _ ≤ K * d^(0.49 : ℝ) * ((v^(0.51 : ℝ) + v^(0.51 : ℝ)) / v^(0.49 : ℝ)) := by
      gcongr
    _ = _ := by
      rw [← two_mul, mul_div_assoc, ← Real.rpow_sub hv,
        show (0.51 : ℝ) - 0.49 = 0.02 by norm_num]
      ring

lemma back_bound (hK : 0 ≤ K) (h : H K f) (hz : f 0 = 0)
    {u v : ℝ≥0} {T : ℝ} (ulo : 1 ≤ u) (vlo : 1 ≤ v) (uhi : (u : ℝ) ≤ T) (vhi : (v : ℝ) ≤ T) :
    |back f u - back f v| ≤ 2 * K * dist u v ^ (0.49 : ℝ) * T^(0.02 : ℝ) := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, dist_comm]
    exact this vlo ulo vhi uhi (le_of_not_ge huv)
  let d := dist u v
  have du : 1/u ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one ulo
  have dv : 1/v ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one vlo
  have pu : (0:ℝ) < u := zero_lt_one.trans_le ulo
  have pv := pu.trans_le (show (u : ℝ) ≤ v from huv)
  have hi : dist (1/u) (1/v) = d / ((u:ℝ)*v) := by
    change |((1/u : ℝ≥0) : ℝ) - ((1/v : ℝ≥0) : ℝ)| = _
    push_cast
    rw [div_sub_div _ _ pu.ne' pv.ne', one_mul, mul_one, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos pu pv)]
    rfl
  have hdv : d ≤ v := by
    change |(u : ℝ) - v| ≤ v
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (u : ℝ) ≤ v from huv))]
    exact sub_le_self _ u.2

  calc
    _ = |(u : ℝ) * (f (1/u) - f (1/v)) + ((u : ℝ) - v) * f (1/v)| := by
      unfold back
      congr 1
      ring
    _ ≤ (u : ℝ) * (K * (d/((u:ℝ)*v))^(0.49 : ℝ)) + d * (K * (1/(v : ℝ))^(0.49 : ℝ)) := by
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul, abs_of_pos pu, ← hi]
      apply add_le_add (mul_le_mul_of_nonneg_left (h _ _ du dv) pu.le)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have dz (x : ℝ≥0) : dist x 0 = x := by
        change |(x : ℝ) - 0| = _
        simp
      simpa [hz, dz] using h _ _ dv (show (0:ℝ≥0) ≤ 1 from zero_le_one)
    _ ≤ _ := (algebra hK dist_nonneg pu huv hdv).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow v.2 vhi (by norm_num)) (by positivity))

public lemma eventual_gain (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, C * t^a ≤ t^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C)] with t ht h
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le a)).trans
    (by rw [← Real.rpow_add ht, sub_add_cancel])

lemma path_mod (hK : 0 ≤ K) (h : H K f) (hz : f 0 = 0)
    {a b : ℝ} (ha : a ≤ 1) (hb : a*0.49 + 0.02 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s - t| ≤ t^a →
      |path f s.toNNReal - path f t.toNNReal| ≤ t^b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventual_gain (2*K*3^(0.02 : ℝ)) hb] with t ht hgain
  intro s hd
  have pos := zero_lt_one.trans_le ht
  have ht' : |s - t| ≤ t := hd.trans (by simpa using Real.rpow_le_rpow_of_exponent_le ht ha)
  have hs : 0 ≤ s := by linarith only [(abs_le.mp ht').1]
  have hs' : ((1+s.toNNReal : ℝ≥0) : ℝ) ≤ 3*t := by
    rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal s hs]
    linarith only [(abs_le.mp ht').2, ht]
  have ht'' : ((1+t.toNNReal : ℝ≥0) : ℝ) ≤ 3*t := by
    rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal t pos.le]
    linarith only [ht]

  rw [path, path, sub_sub_sub_cancel_right]
  apply (back_bound hK h hz le_self_add le_self_add hs' ht'').trans
  have hdist : dist (1+s.toNNReal) (1+t.toNNReal) ≤ t^a := by
    change |((1+s.toNNReal : ℝ≥0) : ℝ) - ((1+t.toNNReal : ℝ≥0) : ℝ)| ≤ _
    simpa [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ pos.le]
  calc
    _ ≤ 2*K*(t^a)^(0.49 : ℝ)*(3*t)^(0.02 : ℝ) := by gcongr
    _ = 2*K*3^(0.02 : ℝ)*t^(a*0.49 + 0.02) := by
      rw [Real.mul_rpow (by norm_num) pos.le, Real.rpow_add pos, Real.rpow_mul pos.le]
      ring
    _ ≤ _ := hgain

lemma path_good (hK : 0 ≤ K) (h : H K f) (hz : f 0 = 0) :
    PathGood ⟨path f, path_cont h⟩ where
  modulus := path_mod hK h hz (by norm_num) (by norm_num)
  growth := by
    filter_upwards [path_mod hK h hz (b := 0.52) le_rfl (by norm_num),
      eventually_ge_atTop (0:ℝ)] with t hm ht
    have e := hm 0 (by simp [abs_of_nonneg ht])
    rw [abs_sub_comm] at e
    simpa [path, WPath.val] using e

lemma build {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (mX : ∀ t, Measurable (X t)) (h : IsPreBrownianReal X P) :
    ∃ F : Ω → WPath, Measurable F ∧ Wiener (P.map F) ∧ ∀ᵐ ω ∂P, PathGood (F ω) := by
  obtain ⟨Y, mY, hY, holder⟩ := Dyadic.unit_holder mX h
  let F (ω) : WPath := ⟨path (fun t => Y t ω), by
    obtain ⟨_, -, hy⟩ := holder ω
    exact path_cont hy⟩
  have mF : Measurable F := WPath.measurable_of_eval fun _ =>
    (measurable_const.mul (mY _)).sub (measurable_const.mul (mY _))
  refine ⟨F, mF, of_pre mF (hY.inv.shift 1), ?_⟩
  filter_upwards [hY.eval_zero_ae_eq_zero] with ω hz
  obtain ⟨_, hk, hy⟩ := holder ω
  exact path_good hk hy hz

public theorem exists_wiener : ∃ μ, Wiener μ := by
  obtain ⟨_, _, _, -, _, mX, h⟩ := exists_pre
  obtain ⟨_, -, hw, -⟩ := build mX h
  exact ⟨_, hw⟩

public theorem good {μ} (h : Wiener μ) : ∀ᵐ w ∂μ, PathGood w := by
  have := h.prob
  obtain ⟨_, mF, hF, hg⟩ := build WPath.measurable_eval h.pre
  rw [h.unique hF]
  exact ae_forward mF hg

/-- Canonical Wiener measure. -/
public def W : Measure WPath := exists_wiener.choose

public lemma isW : Wiener W := exists_wiener.choose_spec

public instance : IsProbabilityMeasure W := isW.prob

public lemma api : WienerAPI := wienerAPI_of_good good

end Wiener

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
