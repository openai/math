module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A scalar regularity criterion for weak pairings on charts.

Suppose a linear functional on smooth scalar functions has a bound in sup
norm on a fixed compact subset. If its exponential moments decay rapidly then
it has a smooth density on test functions. We include a convergence version,
for the compactness part of the PDE argument.

The functional can be given on all functions (only behavior on smooth
functions matters). This is convenient when the functional on scalar
functions comes from applying a distribution to a test form times the
scalar in chart coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace FourierTransform

namespace BSD.Plate.VK

/-- Hahn–Banach in factorization form. -/
public lemma factor_bound
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (l : E →ₗ[ℂ] ℂ) (m : E →ₗ[ℂ] F) {C : ℝ}
    (h0 : 0 ≤ C) (h : ∀ x, ‖l x‖ ≤ C * ‖m x‖) :
    ∃ L : F →L[ℂ] ℂ, (∀ x, L (m x) = l x) ∧ (∀ y, ‖L y‖ ≤ C * ‖y‖) := by
  obtain ⟨g,hg⟩ := m.rangeRestrict.exists_rightInverse_of_surjective m.range_rangeRestrict
  have mg (x) : m (g x) = x.1 := congrArg Subtype.val (DFunLike.congr_fun hg x)
  have bd (x) : ‖(l.comp g) x‖ ≤ C * ‖x‖ := by
    simpa only [mg, LinearMap.comp_apply, Submodule.norm_coe] using h (g x)
  let u := (l.comp g).mkContinuous C bd
  obtain ⟨L,ext,hL⟩ := exists_extension_norm_eq m.range u
  refine ⟨L,fun x ↦ ?_,fun y ↦ ?_⟩
  · let a := m.rangeRestrict x
    refine (ext a).trans ?_
    change l (g a) = l x
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    rw [← map_sub]
    refine (h _).trans ?_
    rw [map_sub,mg,show a.val = m x from rfl, sub_self, norm_zero, mul_zero]
  · apply (L.le_opNorm y).trans
    rw [hL]
    exact mul_le_mul_of_nonneg_right (u.opNorm_le_bound h0 bd) (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] public def phase (ξ x : E) : ℂ :=
  Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I)

public lemma norm_phase (ξ x : E) : ‖phase ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

public lemma smooth_phase (ξ : E) : ContDiff ℝ ∞ (phase ξ) := by
  change ContDiff ℝ ∞ (fun x ↦ Complex.exp (Complex.ofRealCLM (2 * Real.pi * ⟪ξ,x⟫) * Complex.I))
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((innerSL ℝ ξ).contDiff))

/-- Bounded by the sup norm on a compact, tested on smooth functions. -/
@[expose] public def CompactBound (U : (E → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (K : Set E), IsCompact K ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E → ℂ), ContDiff ℝ ∞ f →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, ‖f x‖ ≤ M) → ‖U f‖ ≤ C * M

private def smoothSub (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ ↦ (0:ℂ)) from contDiff_const
  add_mem' {x y} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) := hx.add hy
  smul_mem' c _ (hx : ContDiff ℝ ∞ _) := (contDiff_const (c := c)).smul hx

private def cut (K : Set E) (f : E → ℂ) (hf : ContDiff ℝ ∞ f) : C(K, ℂ) :=
  ⟨fun x ↦ f x, hf.continuous.comp continuous_subtype_val⟩

private def waveK (K : Set E) : C(E, C(K, ℂ)) :=
  ContinuousMap.curry ⟨fun p ↦ phase p.1 p.2.val, by
    apply Continuous.cexp
    apply Continuous.mul _ continuous_const
    exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner
      (continuous_subtype_val.comp continuous_snd)))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U : (E → ℂ) →ₗ[ℂ] ℂ}

/-- Exponential moment formula. -/
private lemma CompactBound.formula (h : CompactBound U) :
    Continuous (fun ξ ↦ U (phase ξ)) ∧
      ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
        U f = ∫ ξ, (𝓕 f ξ) * U (phase ξ) := by
  obtain ⟨K,hK,C,h0,h⟩ := h
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q : smoothSub E →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun f ↦ cut K f.val f.property
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  obtain ⟨L,hL,-⟩ := factor_bound (U.comp (smoothSub E).subtype) q h0
    (fun f ↦ h _ f.property _ (norm_nonneg _) (fun x hx ↦ (q f).norm_coe_le_norm ⟨x,hx⟩))
  have key (ξ) : U (phase ξ) = L (waveK K ξ) := (hL ⟨_,smooth_phase ξ⟩).symm
  simp_rw [key]
  refine ⟨L.continuous.comp (waveK K).continuous, fun f hf hc ↦ ?_⟩
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have ht : Integrable (𝓕 f) := by
    let g := hc.toSchwartzMap hf
    change Integrable (𝓕 (g : E → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 g).integrable
  have hint : Integrable (fun ξ ↦ 𝓕 f ξ • waveK K ξ) :=
    ht.smul_bdd 1 (waveK K).continuous.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [ContinuousMap.norm_le _ zero_le_one]
      exact fun x ↦ (norm_phase _ _).le)
  have inv : (∫ ξ, (𝓕 f ξ) • waveK K ξ) = q ⟨f,hf⟩ := by
    ext x
    rw [ContinuousMap.integral_apply hint]
    change (∫ ξ, (𝓕 f ξ) * phase ξ x.val) = f x.val
    simp_rw [mul_comm _ (phase _ _)]
    rw [show (∫ ξ, phase ξ x.val * 𝓕 f ξ) = 𝓕⁻ (𝓕 f) x.val from (Real.fourierInv_eq' _ _).symm]
    rw [hf.continuous.fourierInv_fourier_eq hi ht]
  calc
    _ = L (q ⟨f,hf⟩) := (hL _).symm
    _ = _ := by rw [← inv, ← L.integral_comp_comm hint]; simp only [map_smul, smul_eq_mul]

/-- A concrete choice of density in `moment_density`. -/
public def density (U : (E → ℂ) →ₗ[ℂ] ℂ) : E → ℂ :=
  𝓕 (fun ξ ↦ U (phase ξ))

private lemma decay_dom {ι : Type*} {f : ι → E → ℂ}
    (h : ∀ k : ℕ, ∃ C, ∀ i ξ, (1 + ‖ξ‖)^k * ‖f i ξ‖ ≤ C)
    (k : ℕ) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ i ξ, ‖ξ‖^k * ‖f i ξ‖ ≤ g ξ := by
  let n := Module.finrank ℝ E + 1
  obtain ⟨C,hC⟩ := h (k+n)
  refine ⟨fun ξ ↦ C * ((1 + ‖ξ‖)^n)⁻¹, Integrable.const_mul ?_ _, fun i ξ ↦ ?_⟩
  · simpa only [fun x : E ↦ Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),Real.rpow_natCast] using
      (integrable_one_add_norm (E := E) (μ := volume) (r := (n:ℝ)) (by simp [n]))
  beta_reduce
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm]
  refine le_trans ?_ (hC i ξ)
  rw [pow_add _ k]
  gcongr
  exact le_add_of_nonneg_left (zero_le_one' ℝ)

public lemma moment_density (h : CompactBound U)
    (rapid : ∀ k : ℕ, ∃ C, ∀ ξ, (1 + ‖ξ‖)^k * ‖U (phase ξ)‖ ≤ C) :
    ContDiff ℝ ∞ (density U) ∧
    (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → U f = ∫ x, f x * density U x) := by
  obtain ⟨hc,he⟩ := h.formula
  have hi (k : ℕ) : Integrable (fun ξ ↦ ‖ξ‖^k * ‖U (phase ξ)‖) := by
    obtain ⟨g,hg,hg'⟩ := decay_dom (f := fun _ : Unit ↦ fun ξ ↦ U (phase ξ))
      (fun j ↦ (rapid j).imp fun _ h ↦ fun _ ↦ h) k
    exact hg.mono' (((continuous_norm.pow k).mul hc.norm).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖^k * ‖U (phase ξ)‖)]
        exact hg' () ξ)
  refine ⟨Real.contDiff_fourier fun k _ ↦ hi k, fun f hf hfc ↦ ?_⟩
  rw [he _ hf hfc]
  have hint : Integrable (fun ξ ↦ U (phase ξ)) :=
    (integrable_norm_iff hc.aestronglyMeasurable).mp (by simpa using hi 0)
  have hf' := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfc
  have e := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ E) Real.continuous_fourierChar continuous_inner hf' hint
  have hl : (innerₗ E).flip = innerₗ E := by
    ext
    exact real_inner_comm _ _
  rw [hl] at e
  exact e

public lemma density_uniform {V : ℕ → (E → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ n, CompactBound (V n))
    (rapid : ∀ k : ℕ, ∃ C, ∀ n ξ, (1 + ‖ξ‖)^k * ‖V n (phase ξ)‖ ≤ C)
    (hlim : ∀ ξ, Tendsto (fun n ↦ V n (phase ξ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖density (V n) x‖ < ε := by
  obtain ⟨g,hg,hg'⟩ := decay_dom (f := fun n ξ ↦ V n (phase ξ)) rapid 0
  have hl : Tendsto (fun n ↦ ∫ ξ, ‖V n (phase ξ)‖) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (F := fun n ξ ↦ ‖V n (phase ξ)‖) (f := fun _ => 0)
      g (fun n ↦ (h n).formula.left.norm.aestronglyMeasurable) hg
      (fun n ↦ Eventually.of_forall fun ξ ↦ by simpa using hg' n ξ)
      (Eventually.of_forall fun ξ ↦ by simpa using (hlim ξ).norm)
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn x
  exact lt_of_le_of_lt (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) hn

end BSD.Plate.VK

/-!
### WKB step

A convenient algebraic formulation which needs no estimates in
derivative norms. Think of T as test forms supported in a chart
(and in fact a fixed compact subset of that chart). D is first order;
commutator against an exponential has frequency-linear symbol S.
S² pointwise scalar and uniformly invertible at unit frequency. Then
a power A of S² has `[A,[A,D]]=0`, an identity
letting us clear denominators in amplitudes.

If functionals and all their iterated formal D-derivatives are bounded,
we get rapid decay. This proof only uses the (e.g. L²) norm on test
forms, not completeness.
-/

namespace BSD.Plate.VK

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric

private abbrev UnitDir (E : Type*) [NormedAddCommGroup E] := ↥(sphere (0:E) 1)

private def Poly (v : UnitDir E → T) : Prop :=
  ∀ A : Module.End ℝ T, Continuous fun t ↦ A (v t)

omit [NormedSpace ℝ E] in
private lemma Poly.map {v : UnitDir E → T} (h : Poly v) (A : Module.End ℝ T) :
    Poly (fun t ↦ A (v t)) := fun B ↦ h (B*A)

variable [FiniteDimensional ℝ E] (S : E →ₗ[ℝ] Module.End ℝ T)

private lemma Poly.sym {v : UnitDir E → T} (h : Poly v) :
    Poly (fun t ↦ S t (v t)) := by
  intro A
  let b := Module.finBasis ℝ E
  have e (t : UnitDir E) :
      A (S t (v t)) = ∑ i, b.repr t i • A (S (b i) (v t)) := by
    conv_lhs => rw [← b.sum_repr (t:E), map_sum, LinearMap.sum_apply, map_sum]
    simp only [map_smul,LinearMap.smul_apply]
  simp_rw [e]
  apply continuous_finsetSum
  intro i _
  exact ((b.coord i).continuous_of_finiteDimensional.comp
    continuous_subtype_val).smul (h (A * S (b i)))

private lemma Poly.pow {v : UnitDir E → T} (h : Poly v) (m : ℕ) :
    Poly (fun t ↦ (S t ^ m) (v t)) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.sym S

private def Amp (v : UnitDir E → T) : Prop :=
  ∃ m : ℕ, Poly (fun t ↦ (S t ^ (2*m)) (v t))

variable {S}

private lemma Amp.inv
    (hsur : ∀ ξ, ‖ξ‖ = 1 → Function.Surjective (S ξ))
    {v : UnitDir E → T} (h : Amp S v) :
    ∃ w : UnitDir E → T, Amp S w ∧ ∀ t : UnitDir E, S t (w t) = v t := by
  choose w hw using fun t : UnitDir E ↦ hsur t (mem_sphere_zero_iff_norm.mp t.property) (v t)
  obtain ⟨m,h⟩ := h
  refine ⟨w,⟨m+1,?_⟩,hw⟩
  rw [show 2*(m+1) = 2*m+1+1 from by omega]
  simp only [pow_succ _ (2*m+1),pow_succ' _ (2*m),Module.End.mul_apply,hw]
  exact h.sym S

variable {D : Module.End ℝ T}
private lemma Amp.deriv
    (hm : ∀ ξ (m : ℕ) x,
      (S ξ ^ (2*m)) ((S ξ ^ (2*m)) (D x)) =
        (2:ℝ) • (S ξ ^ (2*m)) (D ((S ξ ^ (2*m)) x)) - D ((S ξ ^ (2*m)) ((S ξ ^ (2*m)) x)))
    {v : UnitDir E → T} (h : Amp S v) :
    Amp S (fun t ↦ D (v t)) := by
  obtain ⟨m,h⟩ := h
  refine ⟨m+m,fun A ↦ ?_⟩
  simp only [mul_add,pow_add,Module.End.mul_apply,hm,map_sub,map_smul]
  exact (continuous_const.smul (((h.map D).pow S (2*m)) A)).sub
    (((h.pow S (2*m)).map D) A)

private lemma Amp.bound {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ ξ, ‖ξ‖ = 1 → ∀ x, ‖x‖ ≤ C * ‖S ξ x‖)
    {v : UnitDir E → T} (h : Amp S v) :
    ∃ B, ∀ t, ‖v t‖ ≤ B := by
  obtain ⟨m,h⟩ := h
  have bd := (isCompact_range (h 1).norm).bddAbove
  obtain ⟨B,hB⟩ := bd
  refine ⟨C^(2*m)*B,fun t ↦ ?_⟩
  have unit := hC t (mem_sphere_zero_iff_norm.mp t.property)
  have aux (n : ℕ) : ‖v t‖ ≤ C^n*‖(S t ^ n) (v t)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', Module.End.mul_apply,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (unit _) (pow_nonneg h0 _))
  refine (aux _).trans <| mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 _)
  exact hB ⟨t,rfl⟩

/-- Rapid decay by WKB. -/
public lemma rapid_of_symbol {ι : Type*}
    (D : Module.End ℝ T)
    (p : E → Module.End ℝ T)
    (S : E →ₗ[ℝ] Module.End ℝ T)
    (hP : ∀ ξ x, ‖p ξ x‖ ≤ ‖x‖)
    (sym : ∀ ξ x, D (p ξ x) = p ξ (D x) + p ξ (S ξ x))
    (comm : ∀ ξ (m : ℕ) x,
      (S ξ ^ (2*m)) ((S ξ ^ (2*m)) (D x)) =
        (2:ℝ) • (S ξ ^ (2*m)) (D ((S ξ ^ (2*m)) x)) - D ((S ξ ^ (2*m)) ((S ξ ^ (2*m)) x)))
    (sur : ∀ ξ, ‖ξ‖ = 1 → Function.Surjective (S ξ))
    (inv : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖ξ‖ = 1 → ∀ x, ‖x‖ ≤ C * ‖S ξ x‖)
    (U : ι → T →ₗ[ℝ] ℂ)
    (bd : ∀ n : ℕ, ∃ C, ∀ i x, ‖U i ((D ^ n) x)‖ ≤ C * ‖x‖)
    (x : T) (k : ℕ) :
    ∃ B, ∀ i ξ, (1 + ‖ξ‖)^k * ‖U i (p ξ x)‖ ≤ B := by
  obtain ⟨C,h0,hC⟩ := inv
  have aux (m n : ℕ) (v : UnitDir E → T) (h : Amp S v) :
      ∃ B, ∀ i (t : UnitDir E) (r : ℝ), 0 ≤ r →
        (1+r)^m * ‖U i ((D ^ n) (p (r • t.val) (v t)))‖ ≤ B := by
    induction m generalizing n v with
    | zero =>
      obtain ⟨R,hR⟩ := bd n
      obtain ⟨B,hB⟩ := h.bound h0 hC
      refine ⟨|R| * B,fun i t r _ ↦ ?_⟩
      rw [pow_zero,one_mul]
      exact (hR _ _).trans <| mul_le_mul (le_abs_self _) ((hP _ _).trans (hB t))
        (norm_nonneg _) (abs_nonneg _)
    | succ m ih =>
      obtain ⟨w,hw,he⟩ := h.inv sur
      obtain ⟨B0,hB0⟩ := ih n v h
      obtain ⟨B1,hB1⟩ := ih (n+1) w hw
      obtain ⟨B2,hB2⟩ := ih n _ (hw.deriv comm)
      refine ⟨B0 + (B1 + B2),fun i t r hr ↦ ?_⟩
      let ξ := r • t.val
      let f := U i ∘ₗ (D ^ n)
      have e : r • f (p ξ (v t)) = f (D (p ξ (w t))) - f (p ξ (D (w t))) := by
        rw [sym, map_add, add_sub_cancel_left,
          show S ξ = r • S t from map_smul _ _ _, LinearMap.smul_apply, he, map_smul, map_smul]

      rw [pow_succ, mul_assoc, add_mul, one_mul, mul_add]
      refine add_le_add (hB0 _ _ _ hr) ?_
      change _ * (r * ‖f (p ξ (v t))‖) ≤ _
      rw [← Real.norm_of_nonneg hr, ← norm_smul, e, Real.norm_of_nonneg hr]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      have h1 := hB1 i t r hr
      rw [pow_succ D,Module.End.mul_apply] at h1
      exact add_le_add h1 (hB2 i t r hr)
  obtain ⟨B,hB⟩ := aux k 0 (fun _ ↦ x) ⟨0,by simp; exact fun _ ↦ continuous_const⟩
  obtain ⟨R,hR⟩ := bd 0
  simp only [pow_zero,Module.End.one_apply] at hB hR
  refine ⟨max B (R * ‖p 0 x‖),fun i ξ ↦ ?_⟩
  by_cases hz : ξ = 0
  · subst ξ
    simp only [norm_zero,add_zero,one_pow,one_mul]
    exact le_max_of_le_right (hR _ _)
  · let t : UnitDir E := ⟨‖ξ‖⁻¹ • ξ, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg ξ),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
    have h := hB i t _ (norm_nonneg ξ)
    rw [show ‖ξ‖ • t.val = ξ from smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _] at h
    exact le_max_of_le_left h

end BSD.Plate.VK

end OAI.NumberTheory.BirchSwinnertonDyer
