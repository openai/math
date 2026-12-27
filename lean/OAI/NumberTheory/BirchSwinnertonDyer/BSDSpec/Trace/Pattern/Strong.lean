module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic

/-!
# Reduction to uniform character estimates on a total class

`Strong`: smooth discrepancies, uniformly for bounded-exponent twists,
at all sufficiently large X in a suitable cost range. If such estimates
hold on any spanning class of tests, the pattern conclusion follows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Filter Abelian MeasureTheory TopologicalSpace
open scoped Classical ContDiff

/-- Outer asymptotic filter. Uniform quantifiers go inside eventuality. -/
def regions : Filter (ℝ × Finset Nat.Primes) where
  sets := {s | ∃ b > (0:ℝ), ∀ᶠ X in atTop, ∀ R, cost R ≤ X^b → (X,R) ∈ s}
  univ_sets := ⟨1, one_pos, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨b, hb, h⟩ sub
    exact ⟨b, hb, h.mono fun X hs R hc => sub (hs R hc)⟩
  inter_sets := by
    rintro s t ⟨a, ha, hs⟩ ⟨b, hb, ht⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    filter_upwards [hs, ht, eventually_ge_atTop 1] with X hx hy hz R hc
    exact ⟨hx R (hc.trans (Real.rpow_le_rpow_of_exponent_le hz (min_le_left _ _))),
      hy R (hc.trans (Real.rpow_le_rpow_of_exponent_le hz (min_le_right _ _)))⟩

lemma eventually_regions {P : ℝ × Finset Nat.Primes → Prop} :
    (∀ᶠ z in regions, P z) ↔
      ∃ b > (0:ℝ), ∀ᶠ X in atTop, ∀ R, cost R ≤ X^b → P (X,R) :=
  Iff.rfl

lemma eventually_cost {b : ℝ} (hb : 0 < b) : ∀ᶠ z in regions, cost z.2 ≤ z.1^b :=
  eventually_regions.mpr ⟨b, hb, Eventually.of_forall fun _ _ h => h⟩

lemma eventually_base {P : ℝ → Prop} (h : ∀ᶠ X in atTop, P X) :
    ∀ᶠ z in regions, P z.1 :=
  eventually_regions.mpr ⟨1, one_pos, h.mono fun _ hX _ _ => hX⟩

lemma eventually_pos : ∀ᶠ z in regions, 0 < z.1 := eventually_base (eventually_gt_atTop 0)

lemma absorb (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions, C * z.1 ^ (-1/2 + ε/2) ≤ z.1 ^ (-1/2 + ε) := by
  apply eventually_base (P := fun X => C * X ^ (-1/2 + ε/2) ≤ X ^ (-1/2 + ε))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (half_pos hε)).eventually (eventually_ge_atTop C)] with X hx h
  rw [show -1/2 + ε = ε/2 + (-1/2 + ε/2) by ring, Real.rpow_add hx (ε/2)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

section Smooth

variable {V : Type} {q : V → ℕ} {X : ℝ} {ψ : ℝ → ℂ}

def smooth (q : V → ℕ) (X : ℝ) (ψ : ℝ → ℂ) (c : V → ℂ) :=
  Sums.test (Sums.aggregate q c) X ψ

def smoothLM (hq : Sums.GoodQ q) (hx : 0 < X) (hψ : HasCompactSupport ψ) :
    (V → ℂ) →ₗ[ℂ] ℂ where
  toFun := smooth q X ψ
  map_add' f g := by
    unfold smooth
    rw [show f+g = fun v => f v + g v by rfl, funext (hq.aggregate_add f g),
      Sums.test_add _ _ hx hψ]
  map_smul' z f := by
    unfold smooth
    rw [show z • f = fun v => z * f v by rfl, funext (Sums.aggregate_smul (q := q) f z),
      Sums.test_smul]
    rfl

lemma smooth_eq (hq : Sums.GoodQ q) (hx : 0 < X) (hψ : HasCompactSupport ψ)
    (c : V → ℂ) :
    smooth q X ψ c = ∑ᶠ v, atom X ψ (q v) * c v := by
  rw [smooth, hq.test hx hψ]
  simp_rw [atom, mul_right_comm _ (c _)]

lemma smooth_eq_sum (hq : Sums.GoodQ q) (hx : 0 < X) (hψ : HasCompactSupport ψ)
    (c : V → ℂ) (I : Finset V)
    (h : ∀ v, ψ (Sums.logAt X (q v)) ≠ 0 → c v ≠ 0 → v ∈ I) :
    smooth q X ψ c = ∑ v ∈ I, atom X ψ (q v) * c v := by
  rw [smooth_eq hq hx hψ]
  apply finsum_eq_sum_of_support_subset
  intro v hv
  simp [Function.mem_support, atom] at hv
  exact h v hv.1.2 hv.2

end Smooth

variable {K : Type} [Field K] [NumberField K] {S : Type} [TopologicalSpace S] [MeasurableSpace S]

def twistMask (F : Frame K) (R : Finset Nat.Primes) (θ : Galois K →* ℂ)
    (c : F.V → ℂ) (v : F.V) : ℂ :=
  if F.p v ∈ R then 0 else c v * θ (F.frob v)

section Strong

variable (F : Frame K) (kc : IntermediateField K (AlgebraicClosure K))
    (x : F.V → S) (μ : Measure S) (m : ℕ)

/-- Generic finite-character hypotheses for strong tests. Works as well for π. -/
structure Valid (R : Finset Nat.Primes) {H : Type} [Monoid H] (θ : Galois K →* H) :
    Prop where
  exponent (g) : θ g ^ m = 1
  isOpen : IsOpen (θ.ker : Set (Galois K))
  disjoint : kc ⊓ IntermediateField.fixedField θ.ker = ⊥
  unram (v) : F.p v ∉ R → F.inertia v ≤ θ.ker

def err (z : ℝ × Finset Nat.Primes) (θ : Galois K →* ℂ) (ψ : ℝ → ℂ)
    (f : C(S, ℂ)) : ℂ :=
  smooth F.q z.1 ψ (twistMask F z.2 θ (f ∘ x)) -
    if θ = 1 then principal μ f ψ else 0

def Strong (f : C(S, ℂ)) : Prop :=
  ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
  ∀ ε > (0:ℝ), ∀ᶠ z in regions, ∀ θ, Valid F kc m z.2 θ →
    ‖err F x μ z θ ψ f‖ ≤ z.1 ^ (-1/2 + ε)

variable [CompactSpace S] [BorelSpace S] [IsProbabilityMeasure μ]

private def errLM (hq : Sums.GoodQ F.q)
    {z : ℝ × Finset Nat.Primes} (hz : 0 < z.1)
    (θ : Galois K →* ℂ) {ψ : ℝ → ℂ} (hψ : HasCompactSupport ψ) :
    C(S, ℂ) →ₗ[ℂ] ℂ := by
  have int (f : C(S, ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a : C(S, ℂ) →ₗ[ℂ] (F.V → ℂ) :=
    { toFun f := twistMask F z.2 θ (f ∘ x)
      map_add' f g := by funext v; simp [twistMask, add_mul, ite_add_ite]
      map_smul' c f := by funext v; simp [twistMask, mul_assoc] }
  let b : C(S, ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := if θ = 1 then principal μ f ψ else 0
      map_add' f g := by
        simp [principal, integral_add (int f) (int g), add_mul, ite_add_ite]
      map_smul' c f := by simp [principal, integral_const_mul, mul_assoc] }
  exact (smoothLM hq hz hψ).comp a - b

lemma strong_span (hq : Sums.GoodQ F.q) {P : Set C(S, ℂ)}
    (h : ∀ f ∈ P, Strong F kc x μ m f)
    (f : C(S, ℂ)) (hf : f ∈ Submodule.span ℂ P) :
    Strong F kc x μ m f := by
  induction hf using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero =>
      intro ψ _ hψ ε _
      filter_upwards [eventually_pos] with z hz θ _
      change ‖errLM F x μ hq hz θ hψ 0‖ ≤ _
      rw [map_zero, norm_zero]; positivity
  | add f g _ _ hf hg =>
      intro ψ hs hψ ε hε
      filter_upwards [hf ψ hs hψ _ (half_pos hε), hg ψ hs hψ _ (half_pos hε),
        eventually_pos, absorb 2 hε] with z hf hg hz abs θ ok
      change ‖errLM F x μ hq hz θ hψ (f+g)‖ ≤ _
      rw [map_add]
      refine (norm_add_le _ _).trans ((add_le_add (hf θ ok) (hg θ ok)).trans ?_)
      rwa [← two_mul]
  | smul c f _ hf =>
      intro ψ hs hψ ε hε
      filter_upwards [hf ψ hs hψ _ (half_pos hε), eventually_pos, absorb ‖c‖ hε]
        with z hf hz abs θ ok
      change ‖errLM F x μ hq hz θ hψ (c • f)‖ ≤ _
      rw [map_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hf θ ok) (norm_nonneg c)).trans abs

end Strong

section Fibers

variable (F : Frame K) (x : F.V → S)
    {H : Type} [CommGroup H] (π : Galois K →* H)

private def fiber (f : C(S, ℂ)) (R : Finset Nat.Primes) (a : H) (v : F.V) : ℂ :=
  if F.p v ∉ R ∧ π (F.frob v) = a then f (x v) else 0

private def fiberSum (f : C(S, ℂ)) (ψ : ℝ → ℂ)
    (z : ℝ × Finset Nat.Primes) (a : H) : ℂ :=
  smooth F.q z.1 ψ (fiber F x π f z.2 a)

omit [MeasurableSpace S] in
private lemma sandwich_count (hq : Sums.GoodQ F.q)
    (U : Set S) (f g : C(S, ℂ)) (ψ φ : ℝ → ℂ)
    (z : ℝ × Finset Nat.Primes) (hz : 0 < z.1)
    (hψ : HasCompactSupport ψ) (hφ : HasCompactSupport φ)
    (up : ∀ n : ℕ, 2 ≤ n → ∀ s,
      target U z.1 n s ≤ (atom z.1 ψ n * f s).re)
    (low : ∀ n : ℕ, 2 ≤ n → ∀ s,
      (atom z.1 φ n * g s).re ≤ target U z.1 n s)
    (a : H) :
    Real.log z.1 / z.1 * count F x U z.1 z.2 π a ≤ (fiberSum F x π f ψ z a).re ∧
    (fiberSum F x π g φ z a).re ≤ Real.log z.1 / z.1 * count F x U z.1 z.2 π a := by
  let A := {v ∈ sample F x U z.1 z.2 | π (F.frob v) = a}
  have fin : A.Finite := (hq.preimage (Sums.finite_initial (2*z.1))).subset
    (fun v hv => ⟨hq.ge v, hv.1.1.2⟩)
  let I := fin.toFinset ∪ ((hq.fin_test hz hψ).toFinset ∪ (hq.fin_test hz hφ).toFinset)
  have eq : Real.log z.1 / z.1 * count F x U z.1 z.2 π a =
      ∑ v ∈ I, if F.p v ∉ z.2 ∧ π (F.frob v) = a then target U z.1 (F.q v) (x v) else 0 := by
    have filt : I.filter (fun v => F.p v ∉ z.2 ∧ π (F.frob v) = a ∧
        (F.q v : ℝ) ∈ Set.Icc z.1 (2*z.1) ∧ x v ∈ U) = fin.toFinset := by
      ext v
      rw [Finset.mem_filter, fin.mem_toFinset]
      constructor
      · rintro ⟨_, h1,h2,h3,h4⟩
        exact ⟨⟨h3,h1,h4⟩,h2⟩
      · intro hv
        exact ⟨Finset.mem_union_left _ (fin.mem_toFinset.mpr hv), hv.1.2.1,
          hv.2, hv.1.1, hv.1.2.2⟩
    change _ * (A.ncard : ℝ) = _
    simp_rw [target, ← ite_and, and_assoc]
    rw [← Finset.sum_filter, filt, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card A fin, mul_comm]
  rw [eq, fiberSum, fiberSum, smooth_eq_sum hq hz hψ _ I,
    smooth_eq_sum hq hz hφ _ I, Complex.re_sum, Complex.re_sum]
  · constructor
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [fiber]
      split
      · exact up _ (hq.ge v) _
      · simp
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [fiber]
      split
      · exact low _ (hq.ge v) _
      · simp
  · intro v hv _
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      ((hq.fin_test hz hφ).mem_toFinset.mpr hv))
  · intro v hv _
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      ((hq.fin_test hz hψ).mem_toFinset.mpr hv))

private lemma valid_comp
    {kc : IntermediateField K (AlgebraicClosure K)} {m : ℕ} {R : Finset Nat.Primes}
    (h : Valid F kc m R π) (χ : H →* ℂ) :
    Valid F kc m R (χ.comp π) := by
  have le : π.ker ≤ (χ.comp π).ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at *
    rw [MonoidHom.comp_apply, hg, map_one]
  exact {
    exponent g := by rw [MonoidHom.comp_apply, ← map_pow, h.exponent, map_one]
    isOpen := Subgroup.isOpen_of_mem_nhds _
      (mem_of_superset (h.isOpen.mem_nhds π.ker.one_mem) le)
    disjoint := bot_unique (le_trans
      (inf_le_inf_left _ (IntermediateField.fixedField_antitone le)) h.disjoint.le)
    unram v hv := (h.unram v hv).trans le
  }

private lemma coeff_bound [Fintype H] (hq : Sums.GoodQ F.q)
    {kc : IntermediateField K (AlgebraicClosure K)} {m : ℕ} {μ : Measure S}
    (z : ℝ × Finset Nat.Primes) (hz : 0 < z.1)
    (surj : Function.Surjective π) (valid : Valid F kc m z.2 π)
    {B : ℝ} (f : C(S, ℂ)) (ψ : ℝ → ℂ) (hψ : HasCompactSupport ψ)
    (strong : ∀ θ, Valid F kc m z.2 θ → ‖err F x μ z θ ψ f‖ ≤ B)
    (χ : PatternChar H) :
    ‖coeff (fiberSum F x π f ψ z) (principal μ f ψ) χ‖ ≤ B := by
  let η : H →* ℂ :=
    ⟨⟨fun a => χ (Additive.ofMul a), χ.map_zero_eq_one⟩, χ.map_add_eq_mul⟩
  let θ := η.comp π
  have trivial : χ = 0 ↔ θ = 1 := by
    constructor
    · intro h
      ext g : 1
      exact DFunLike.congr_fun h _
    · intro h
      ext a : 1
      obtain ⟨g, hg⟩ := surj a.toMul
      change η a.toMul = 1
      rw [← hg]
      exact DFunLike.congr_fun h g
  have split : ∑ a, η a • fiber F x π f z.2 a = twistMask F z.2 θ (f ∘ x) := by
    funext v
    by_cases hv : F.p v ∈ z.2
    · simp [fiber, twistMask, hv]
    · simp [fiber, twistMask, hv, θ, mul_comm]
  let L := smoothLM hq hz hψ
  simp only [coeff, trivial]
  change ‖(∑ a, η a • L (fiber F x π f z.2 a)) - _‖ ≤ _
  simp_rw [← map_smul]
  rw [← map_sum, split]
  exact strong θ (valid_comp F π valid η)

end Fibers

private lemma of_regions {P : ℝ → Finset Nat.Primes → Prop}
    (h : ∀ᶠ z in regions, P z.1 z.2) :
    ∃ b > (0:ℝ), ∀ᶠ X in atTop, ∀ R, cost R ≤ X^b → P X R :=
  eventually_regions.mp h

lemma simultaneous_of_strong
    [CompactSpace S] [BorelSpace S] [MetrizableSpace S]
    (F : Frame K) (hq : Sums.GoodQ F.q)
    (kc : IntermediateField K (AlgebraicClosure K))
    (x : F.V → S) (μ : Measure S) [IsProbabilityMeasure μ]
    (P : Set C(S, ℂ)) (total : Dense (Submodule.span ℂ P : Set C(S, ℂ)))
    (strong : ∀ m, 0 < m → ∀ f ∈ P, Strong F kc x μ m f) :
    Simultaneous F kc x μ := by
  intro U pos null m hm δ hd τ ht
  have hd0 := hd.1
  have ht0 := ht.1
  have pos' : 0 < μ.real U := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  let κ := τ/4 * μ.real U
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨f,hf,ψ,sf,sp,mu,hup⟩ := sandwich_upper total null hk
  obtain ⟨g,hg,φ,sg,sq,ml,hlo⟩ := sandwich_lower total null pos' hk
  have onSpan := strong_span F kc x μ m hq (strong m hm)
  have bf := onSpan f hf ψ sf sp (δ/32) (by positivity)
  have bg := onSpan g hg φ sg sq (δ/32) (by positivity)
  apply of_regions
  have big (c r : ℝ) (hr : 0 < r) : ∀ᶠ X : ℝ in atTop, c ≤ X ^ r :=
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop c)
  filter_upwards [bf, bg, eventually_base (eventually_gt_atTop 1),
    eventually_base hup, eventually_base hlo,
    eventually_base (big 2 (τ * δ / 16) (by positivity)),
    eventually_base (big (4 / κ^2) (δ/16) (by positivity))]
    with z bf bg hx up low hb hX
  intro H _ _ hH expH π surj op disj unr
  have valid : Valid F kc m z.2 π := ⟨fun _ => expH _, op, disj, unr⟩
  have hx0 : 0 < z.1 := by linarith
  have bound := coeff_bound F x π hq (μ := μ) z hx0 surj valid
    (B := z.1 ^ (-1/2 + δ/32))
  have both := sandwich_count F x π hq U f g ψ φ z hx0 sp sq up low
  exact estimates_of_sandwich hx hd0 ht pos' rfl hb hX hm expH hH _ _ _ _
    mu ml (bound _ _ sp bf) (bound _ _ sq bg)
    (fun a => (both a).1) (fun a => (both a).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
