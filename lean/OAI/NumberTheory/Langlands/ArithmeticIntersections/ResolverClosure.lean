module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResolverTheory.ResolverSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve.ResolveEnergy
import OAI.NumberTheory.Langlands.ShortGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.GroupTheory.Langlands.FejerExist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Resolvent probabilities

Apply positivity to finite equations on Fejér kernels, pass to a limit.
-/

noncomputable section

open OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve

open GroupTheory.Langlands
open Complex
open _root_.MeasureTheory Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma trivial_weight (k : FejerKernel G) : k.weight 1 = 1 := by
  simp [k.weight_eq]

lemma trivial_mem (k : FejerKernel G) : 1 ∈ k.indices := by
  by_contra h
  exact one_ne_zero ((trivial_weight k).symm.trans (k.weight_off h))

variable {D : UDual G → ℝ} {a : ℝ} (hc : Contracts D) (hn : ∀ ρ, ρ ≠ 1 → 0 ≤ D ρ)
  {bar : Equiv.Perm (UDual G)}
  (bd : ∀ ρ, (bar ρ).dim = ρ.dim)
  (bb : ∀ ρ x, (bar ρ).char x = conj (ρ.char x))
  (bs : ∀ ρ, D (bar ρ) = D ρ)
  (ha : |D 1| < a)

include hn ha in
omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma den (ρ) : 0 < a + D ρ := by
  by_cases e : ρ = 1
  · rw [e]; linarith [neg_abs_le (D 1)]
  exact add_pos_of_pos_of_nonneg ((abs_nonneg _).trans_lt ha) (hn _ e)

def ratio (D : UDual G → ℝ) (a : ℝ) (ρ) := (a+D 1)/(a+D ρ)

include bd bb in
lemma weight_bar (k : FejerKernel G) (ρ) :
    k.weight (bar ρ) = k.weight ρ := by
  rw [k.weight_eq,k.weight_eq ρ]
  simp_rw [bb,integral_conj,conj_re,bd]

include bb in
lemma real_poly (k : FejerKernel G) {c : UDual G → ℝ}
    (off : ∀ ρ ∉ k.indices, c ρ = 0) (sym : ∀ ρ, c (bar ρ) = c ρ) :
    ∃ g : C(G,ℝ), ∀ x, (g x : ℂ) = ∑ ρ ∈ k.indices, c ρ * ρ.char x := by
  have h : Continuous (fun x => ∑ ρ ∈ k.indices, c ρ * ρ.char x) :=
    continuous_finsetSum _ fun ρ _ => continuous_const.mul ρ.urep.continuous_char
  refine ⟨⟨_,continuous_re.comp h⟩, fun x => (conj_eq_iff_re.mp ?_)⟩
  rw [← tsum_eq_sum (L := .unconditional _) (s := k.indices) (f := fun ρ => c ρ * ρ.char x)
    (fun ρ hρ => by rw [off ρ hρ, ofReal_zero, zero_mul]), conj_tsum]
  conv_rhs => rw [← bar.tsum_eq (fun ρ => c ρ * ρ.char x)]
  simp [sym,bb]

include hc hn bd bb bs ha in
lemma solved (k : FejerKernel G) :
    ∃ K : FejerKernel G, ∀ ρ, K.weight ρ = ratio D a ρ * k.weight ρ := by
  let c ρ := (ratio D a ρ * k.weight ρ) * ρ.dim
  have off ρ (h : ρ ∉ k.indices) : c ρ = 0 := by simp [c,k.weight_off h]
  have sym ρ : c (bar ρ) = c ρ := by simp [c,ratio,weight_bar bd bb,bd,bs]
  obtain ⟨g,hg⟩ := real_poly bb k off sym
  let f : C(G,ℝ) := ⟨k.density,k.continuous⟩
  let d ρ := k.weight ρ * ρ.dim
  have hf x : (f x : ℂ) = ∑ ρ ∈ k.indices, d ρ * ρ.char x := by
    simpa [d,f] using k.expansion x
  have hd := den hn ha
  have pos : 0 ≤ g := by
    refine hc.positive hn ha (hd 1).le (trivial_mem k)
      (expansion_of d hf) k.nonneg (expansion_of c hg) (fun ρ hρ => ?_)
    rw [cf_of_expansion c hg hρ, cf_of_expansion d hf hρ]
    have ne := (hd ρ).ne'
    unfold c d ratio
    field_simp
  have prob : (∫ x, g x ∂haarProb G) = 1 := by
    rw [← cf_one,cf_of_expansion c hg (trivial_mem k)]
    simp [c,ratio,trivial_weight,(hd 1).ne']
  exact ⟨{
    density := g
    continuous := g.continuous
    nonneg := pos
    prob := prob
    indices := k.indices
    weight := fun ρ => ratio D a ρ * k.weight ρ
    weight_nonneg := fun ρ => mul_nonneg (div_nonneg (hd _).le (hd _).le) (k.weight_nonneg ρ)
    weight_off := fun h => by rw [k.weight_off h, mul_zero]
    expansion := fun x => by simpa [c] using hg x
  }, fun _ => rfl⟩

/-- A determinant-free moment realization criterion, via finite kernel probabilities. -/
lemma realization [T2Space G] [SecondCountableTopology G] {z : UDual G → ℝ}
    (h : ∀ k : FejerKernel G, ∃ K : FejerKernel G,
      ∀ ρ, K.weight ρ = z ρ * k.weight ρ) :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ IsCentralMeasure μ ∧
      μ.map (·⁻¹) = μ ∧ ∀ ρ, charMoment μ ρ = z ρ := by
  obtain ⟨k,hk⟩ := exists_fejerApprox G
  choose K hK using fun n => h (k n)
  let p n : ProbabilityMeasure G := ⟨(K n).measure, inferInstance⟩
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨ν,-,hn⟩ := isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)
  have lim : Tendsto p u (𝓝 ν) := hn
  let μ := centralize (ν : Measure G)
  have cen : IsCentralMeasure μ := isCentralMeasure_centralize _
  have moments (ρ) : charMoment μ ρ = z ρ := by
    have ht : Tendsto (fun n => (K n).weight ρ) u (𝓝 (z ρ)) := by
      simp_rw [hK]
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
      simpa using tendsto_const_nhds (x := z ρ) |>.mul (hk.tendsto_weight ρ)
    have e : Tendsto (fun n => ∫ x, ρ.char x ∂(K n).measure) u
        (𝓝 (∫ x, ρ.char x ∂(ν : Measure G))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp lim
        (BoundedContinuousFunction.mkOfCompact ⟨_,ρ.urep.continuous_char⟩)
    simp_rw [FejerKernel.integral_char] at e
    have ne : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
    unfold μ
    rw [charMoment_centralize, charMoment,
      tendsto_nhds_unique e (tendsto_const_nhds.mul ht.ofReal),
      mul_div_cancel_left₀ _ ne]
  exact ⟨μ, inferInstance, cen, cen.map_inv.ext cen
    (fun ρ => by rw [charMoment_map_inv,moments,conj_ofReal]), moments⟩

variable [T2Space G] [SecondCountableTopology G]
include hc hn bd bb bs

theorem resolvent : HasResolvent D (D 1) := by
  refine ⟨fun ρ => ?_, fun a ha => ?_⟩
  case refine_2 =>
    obtain ⟨μ, hp, hc', hi, he⟩ := realization (solved hc hn bd bb bs ha)
    exact ⟨μ, hp, hc', mapOrZero_eq_self_iff.mpr ⟨measurable_inv.aemeasurable, hi⟩, he⟩
  obtain ⟨a,ha⟩ := exists_gt |D 1|
  obtain ⟨μ,hμ,-,-,h⟩ := realization (solved hc hn bd bb bs ha)
  have e := norm_charMoment_le μ ρ
  rw [h,norm_real,Real.norm_eq_abs] at e
  have := (div_le_one (den hn ha ρ)).mp ((le_abs_self _).trans e)
  exact le_of_add_le_add_left this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open _root_.MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]

-- Use just the class operations to exhibit the conjugate permutation.
private lemma bars :
    ∃ bar : Equiv.Perm (UDual G), (∀ ρ, (bar ρ).dim = ρ.dim) ∧
      ∀ ρ x, (bar ρ).char x = conj (ρ.char x) := by
  let b (ρ : UDual G) : UDual G := ⟨ρ.val.dual, by
    rw [← URep.Class.simple_toClass, URep.Class.toClass_dual, FRep.Class.simple_dual,
      URep.Class.simple_toClass]
    exact ρ.simple⟩
  have hb : Function.Involutive b := fun ρ => UDual.ext ρ.val.dual_dual
  exact ⟨⟨b,b,hb,hb⟩, fun ρ => ρ.val.dim_dual,
    fun ρ x => (ρ.val.char_dual x).trans (ρ.val.char_inv x)⟩

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

public lemma shortCoeff_conj (B : ℝ → ℝ) {ρ σ : UDual G}
    (hc : ∀ g, conj (ρ.char g) = σ.char g)
    (he : (modeMeasure S h ρ).map (fun x => -x) = modeMeasure S h σ) :
    shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B =
      shortCoeff (modeMeasure S h σ) (poleCoeff σ) B := by
  classical
  have one (τ : UDual G) :
      (∫ g, τ.char g ∂haarProb G) = poleCoeff τ := by
    rw [poleCoeff_ite]
    simpa [apply_ite Complex.ofReal] using τ.char_orthonormal 1
  have hp : poleCoeff ρ = poleCoeff σ := by
    have k := one σ
    simp_rw [← hc, integral_conj,one, Complex.conj_ofReal] at k
    exact Complex.ofReal_injective k
  rw [hp,← he,shortCoeff_eq,shortCoeff_eq,shortCost,shortCost,
    integral_map measurable_neg.aemeasurable (shortPower_continuous B).aestronglyMeasurable]
  simp_rw [shortPower_neg]

universe u

public theorem resolverTheory : ResolverTheory.{u} where
  resolve {G} _ _ _ _ _ _ _ _ {E S h} he eq sc pair refl := by
    obtain ⟨bar,d,c⟩ := bars (G := G)
    have res (B) (hb : ShortTest B) :
        HasResolvent (fun ρ => shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B)
          (shortCoeff (spectralMeasure S 1 1) 1 B) := by
      rw [← modeMeasure_one S he.prob,
        ← poleCoeff_one (G := G)]
      apply Resolve.resolvent (bar := bar)
      · exact Resolve.contracts hb (fun ρ => hb.power_integrable (pair ρ).growth) he eq
      · intro ρ hρ
        classical
        rw [poleCoeff_ite,ite_eq_right hρ,shortCoeff_eq,zero_mul,sub_zero]
        exact shortCost_nonneg ..
      · exact d
      · exact c
      · intro ρ
        have hc := fun x => (c ρ x).symm
        exact (shortCoeff_conj B hc (refl _ _ hc)).symm
    refine ⟨res, fun ρ hz => ?_⟩
    obtain ⟨B,hb,pos⟩ := sc.exists_positive_short he.sparse
    have gap := pos.trans_le ((res B hb).le ρ)
    rw [hz,shortCoeff_eq,shortCost, integral_zero_measure, zero_div] at gap
    exact gap.not_ge (sub_nonpos.mpr (mul_nonneg (by unfold poleCoeff; split <;> norm_num)
      hb.pole_nonneg))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
