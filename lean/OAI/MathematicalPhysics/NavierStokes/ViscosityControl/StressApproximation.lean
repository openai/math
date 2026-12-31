module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Cost
public import OAI.Analysis.Fourier.WeightedSobolev.Density
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Phase

/-!
# Approximation lemmas for preparation (Paper V §§2,4,17)

* `moment_cancellation` (Lemma 2.2)
* `odd_approximation` (Lemma 4.4)
* `stress_approx` (Lemma 4.2)
* The three-wave identity and stress factorization vanishing
  on the boundary.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

/-!
## Linear approximation; moment cancellation (Paper V §§2,4)

We have a single-field density lemma with arbitrary vanishing moments
(`HartleySpace.mem_closure_solenoidal`). Here we extend to continuous families.
Use linear approximation on compact sets, which preserves all zeros
and will also be useful for approximating by stresses (Lemma 4.2).
-/

section

open scoped ContDiff
open ContinuousMap _root_.MeasureTheory

section

variable {k : ℕ} {H E I : Type} [NormedAddCommGroup H]

theorem linear_approx [InnerProductSpace ℝ H] (v : I → H)
    {K : Set H} (hK : IsCompact K) (hd : K ⊆ closure (range v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset I) (a : H →L[ℝ] s → ℝ), ∀ x ∈ K, dist x (∑ i : s, a x i • v i) < ε := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i => Metric.ball (v i) ε)
    (fun _ => Metric.isOpen_ball) fun x hx => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hd hx) ε hε
      exact mem_iUnion.mpr ⟨i, hi⟩
  -- Project onto the span, then linearly choose coefficients.
  let L := Fintype.linearCombination ℝ (fun i : s => v i)
  obtain ⟨R, hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let a := R.toContinuousLinearMap.comp L.range.orthogonalProjectionOnto
  refine ⟨s, a, fun x hx => ?_⟩
  change dist x (L (a x)) < ε
  have e : L (a x) = L.range.starProjection x :=
    congrArg Subtype.val (LinearMap.congr_fun hR (L.range.orthogonalProjectionOnto x))
  rw [e, dist_eq_norm, Submodule.starProjection_minimal]
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs hx)
  have : v i ∈ L.range :=
    ⟨fun j => if j = ⟨i, hi⟩ then 1 else 0, by simp [L, Fintype.linearCombination_apply]⟩
  refine lt_of_le_of_lt (ciInf_le ?_ (⟨v i, this⟩ : L.range)) ((dist_eq_norm x _).symm.trans_lt h)
  exact ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩

variable [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear operator producing test functions, all supported in the same compact
set, bounded into every Sobolev order. -/
structure TestOperator (L : H →L[ℝ] Sobolev k E) : Prop where
  smooth (v) : ContDiff ℝ ∞ (L v)
  support : ∃ K : Set R3, IsCompact K ∧ ∀ v, Function.support (L v) ⊆ K
  higher (l : ℕ) : ∃ F : H →L[ℝ] Sobolev l E, ∀ v x, F v x = L v x

variable [Fintype I] (a : H →L[ℝ] I → ℝ)

def synth (v : I → Sobolev k E) : H →L[ℝ] Sobolev k E :=
  (Fintype.linearCombination ℝ v).toContinuousLinearMap.comp a

theorem synth_apply (v : I → Sobolev k E) (b : H) :
    synth a v b = ∑ i, a b i • v i := rfl

variable [FiniteDimensional ℝ E] {v : I → Sobolev k E}

theorem synth_eval (hk : 2 ≤ (Weight.polynomial k).order) (b : H) :
    (synth a v b : R3 → E) = fun x => ∑ i, a b i • v i x := by
  funext x
  simp only [synth_apply, HartleySpace.sum_apply hk, HartleySpace.smul_apply hk]

theorem testOperator_synth (hk : 2 ≤ (Weight.polynomial k).order)
    (hv : ∀ i, HartleySpace.Test (v i)) :
    TestOperator (synth a v) where
  smooth b := by
    rw [synth_eval a hk]
    exact ContDiff.sum (fun i _ => (contDiff_const (c := a b i)).smul (hv i).1)
  support := by
    refine ⟨_, isCompact_iUnion fun i => (hv i).2.isCompact, fun b => ?_⟩
    rw [synth_eval a hk]
    intro x hx
    by_contra h
    apply hx
    exact Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => h (mem_iUnion.mpr ⟨i, h'⟩)), smul_zero]
  higher l := by
    choose g hg using fun i => (hv i).exists_sob (l + 2)
    have hl : Weight.polynomial l ≤ Weight.polynomial (l + 2) := Weight.polynomial_mono (by omega)
    refine ⟨(HartleySpace.toWeight _).comp (synth a g), fun b x => ?_⟩
    rw [ContinuousLinearMap.comp_apply, HartleySpace.coe_toWeight hl, synth_eval a (polynomial_order (by omega)),
      synth_eval a hk]
    simp only [hg]

end

section

theorem moment_sum {ι : Type} (s : Finset ι) (a : ι → ℝ) {f : ι → R3 → R3}
    {N} (h : ∀ i, HasVanishingMoments N (f i)) :
    HasVanishingMoments N (fun x => ∑ i ∈ s, a i • f i x) := by
  intro α hα
  simp_rw [Finset.smul_sum, smul_comm _ (a _)]
  have hi i := (h i α hα).1.smul (a i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _]
  · exact Finset.sum_eq_zero (fun i _ => by rw [integral_smul, (h i α hα).2, smul_zero])
  · exact fun i _ => hi i

variable {k N : ℕ} {Q : Type} [TopologicalSpace Q]

/-- The data constraints apart from the size and the target. -/
structure GoodFamily (N : ℕ) (f : C(Q, Sobolev k R3)) : Prop extends SmoothFamily f where
  solenoidal : ∀ q, Solenoidal (f q)
  moments : ∀ q, HasVanishingMoments N (f q)

variable [CompactSpace Q]

/-- Density of good families. Arbitrary moment order; preservation of all zeros. -/
theorem mem_closure_goodFamily (hk : 2 ≤ (Weight.polynomial k).order)
    (N : ℕ) (f : C(Q, Sobolev k R3)) (hf : ∀ q, Solenoidal (f q)) :
    f ∈ closure {g | GoodFamily N g ∧ ∀ q, f q = 0 → g q = 0} := by
  let S := {u : Sobolev k R3 | Solenoidal u ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    HasVanishingMoments N u}
  have hd : range f ⊆ closure (range fun u : S => u.val) := by
    rw [Subtype.range_val]
    rintro _ ⟨q, rfl⟩
    exact HartleySpace.mem_closure_solenoidal N (hf q)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, a, ha⟩ := linear_approx _ (isCompact_range f.continuous) hd hε
  let v (i : s) := i.val.val
  let L := synth a v
  have hL : TestOperator L := testOperator_synth a hk
    (fun i => ⟨i.val.property.2.1, i.val.property.2.2.1⟩)
  let g : C(Q, Sobolev k R3) := ⟨_, L.continuous.comp f.continuous⟩
  have eg (q) : g q = synth a v (f q) := rfl
  obtain ⟨K, hK, h⟩ := hL.support
  have : GoodFamily N g := {
    smooth := fun q => hL.smooth _
    support := ⟨K, hK, fun q => h _⟩
    higher := fun l => by
      obtain ⟨F, hF⟩ := hL.higher l
      exact ⟨⟨_, F.continuous.comp f.continuous⟩, fun q => hF _⟩
    solenoidal := fun q => by
      rw [HartleySpace.solenoidal_iff, eg, synth_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, (HartleySpace.solenoidal_iff _).mp i.val.property.1]
    moments := fun q => by
      rw [eg, synth_eval a hk]
      exact moment_sum _ _ (fun i => i.val.property.2.2.2)
  }
  exact ⟨g, ⟨this, fun q e => by rw [eg, e, map_zero]⟩,
    (dist_lt_iff hε).mpr fun q => ha _ (mem_range_self _)⟩

/-- Paper V Lemma 2.2 (moment cancellation), including the uniform control of
the dyadic sizes. As usual take order at least 2 (the Sobolev error then
also controls those of lower orders by the contractive inclusions). -/
theorem moment_cancellation (hk : 2 ≤ k)
    (N : ℕ) (χ : Dyadic) (f : C(Q, Sobolev k R3)) (hf : ∀ q, Solenoidal (f q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, GoodFamily N g ∧ dist f g < ε ∧
      ∀ q h, 2 ≤ h → χ.besovLorentzQuasinorm h (f q - g q : Sobolev k R3) < ε := by
  have hp : 0 < 2 * χ.bound := mul_pos (by norm_num) χ.bound_pos
  obtain ⟨g, ⟨hg, -⟩, he⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_goodFamily (polynomial_order hk) N f hf)
      _ (lt_min hε (div_pos hε hp))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp he
  refine ⟨g, hg, h₁, fun q h hh => (χ.besovLorentzQuasinorm_bound (polynomial_order hk) hh _).trans_lt ?_⟩
  rw [← dist_eq_norm, mul_comm]
  exact (lt_div_iff₀ hp).mp ((dist_apply_le_dist q).trans_lt h₂)

end

end

/-!
## Odd polynomial approximation (Paper V Lemma 4.4)

We allow any compact set of nonnegative inverse viscosities. First
approximate a velocity family by a linear combination of its slices
times c times partition of unity coefficients. By Stone-Weierstrass we can
replace these coefficients by polynomials in c². This preserves zeros as
required for the boundary condition in relative preparation (§17).
Smooth approximation by the moment cancellation lemma also preserves zeros.
-/

section

open ContinuousMap

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Glue pointwise approximants by a partition of unity. -/
private theorem glue (f : C(X, E)) (g : X → C(X, E))
    (h : ∀ x, g x x = f x)
    {A : Set C(X, E)} (hA : ∀ s : Finset X, ∀ a : X → C(X, ℝ), ∑ i ∈ s, a i • g i ∈ A) :
    f ∈ closure A := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => {x | dist (g i x) (f x) < ε})
    (fun i => isOpen_lt ((g i).continuous.dist f.continuous) continuous_const)
    (fun x _ => mem_iUnion.mpr ⟨x, by simpa [h x]⟩)
  have fin := a.locallyFinite.finite_nonempty_of_compact
  refine ⟨_, hA fin.toFinset a, (dist_comm ..).trans_lt ((dist_lt_iff hε).mpr fun x => ?_)⟩
  simp only [ContinuousMap.sum_apply, smul_apply']
  rw [← finsum_eq_sum_of_support_subset]
  · exact a.finsum_smul_mem_convex (mem_univ x) (g := fun i => g i)
      (fun i hi => ha i (subset_closure hi)) (convex_ball (f x) ε)
  · intro i hi
    exact fin.mem_toFinset.mpr ⟨x, fun he => hi (by simp [he])⟩

/-- Odd approximation by linear combinations of slices. -/
private theorem mem_of_slices (c : C(X, ℝ)) (hc : ∀ x, 0 ≤ c x) (hi : Function.Injective c)
    (A : AddSubmonoid C(X, E)) (hA : IsClosed (A : Set C(X, E)))
    (f : C(X, E)) (hf : ∀ x, c x = 0 → f x = 0)
    (h : ∀ (n : ℕ) (x) (r : ℝ), c ^ (2 * n + 1) • const X (r • f x) ∈ A) :
    f ∈ A := by
  let g x := c • const X ((c x)⁻¹ • f x)
  apply hA.closure_subset
  refine glue f g ?_ fun s a => A.sum_mem fun x _ => ?_
  · intro x
    by_cases hx : c x = 0
    · simp [g, hf x hx]
    · exact smul_inv_smul₀ hx _
  · -- Each coefficient can be approximated by even polynomials.
    let P := Algebra.adjoin ℝ {c ^ 2}
    have sep : P.SeparatesPoints := fun y z ne =>
      ⟨_, ⟨_, Algebra.subset_adjoin rfl, rfl⟩, fun e =>
        ne (hi ((sq_eq_sq₀ (hc y) (hc z)).mp e))⟩
    have close : IsClosed {z : C(X, ℝ) | z • g x ∈ A} :=
      hA.preimage (continuous_of_continuous_uncurry _ (continuous_eval.smul
        ((g x).continuous.comp continuous_snd)))
    apply closure_minimal _ close (continuousMap_mem_subalgebra_closure_of_separatesPoints P sep (a x))
    intro z hz
    change z • g x ∈ A
    rw [show P = _ from Algebra.adjoin_singleton_eq_range_aeval ℝ (c ^ 2)] at hz
    obtain ⟨p, rfl⟩ := hz
    change (Polynomial.aeval (c ^ 2) p) • g x ∈ A
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_smul]; exact A.add_mem hp hq
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      refine Eq.mpr (congrArg (· ∈ A) ?_) (h n x (r * (c x)⁻¹))
      exact ContinuousMap.ext fun y => by
        change (r * ((c y) ^ 2) ^ n) • c y • (c x)⁻¹ • f x =
          (c y) ^ (2 * n + 1) • (r * (c x)⁻¹) • f x
        rw [pow_succ _ (2 * n), pow_mul, mul_comm r (((c y) ^ 2) ^ n), mul_smul, smul_comm r]
        simp only [mul_smul]

variable {k : ℕ} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]

/-- Paper V Lemma 4.4. Written in C(X;C(Q;...)), with its uniform norm as usual;
apply to `w.curry` to approximate a jointly continuous family. Odd polynomials
are finite sums of monomials (additive submonoid closure); approximation
is membership in the topological closure. Can specify all parameters
on which coefficients should vanish, and even a vanishing moment condition.
-/
theorem odd_approximation (hk : 2 ≤ k) (c : C(X, ℝ))
    (hc : ∀ x, 0 ≤ c x) (hi : Function.Injective c)
    (A : Set Q) (w : C(X, C(Q, Sobolev k R3))) (hw : ∀ x q, Solenoidal (w x q))
    (hz : ∀ x q, c x = 0 ∨ q ∈ A → w x q = 0) (N : ℕ) :
    w ∈ (AddSubmonoid.closure
      {p | ∃ (n : ℕ) (v : C(Q, Sobolev k R3)), GoodFamily N v ∧
        (∀ q ∈ A, v q = 0) ∧ c ^ (2 * n + 1) • const X v = p}).topologicalClosure := by
  refine mem_of_slices c hc hi _ (AddSubmonoid.isClosed_topologicalClosure _) w
    (fun x h => ContinuousMap.ext fun q => hz x q (.inl h)) fun n x r => ?_
  have h (q) : Solenoidal ((r • w x) q) := by
    rw [HartleySpace.solenoidal_iff, ContinuousMap.smul_apply, map_smul,
      (HartleySpace.solenoidal_iff _).mp (hw x q)]
  refine MapsTo.closure (f := fun v => c ^ (2 * n + 1) • const X v) ?_ ?_
    (mem_closure_goodFamily (polynomial_order hk) N _ h)
  · rintro v ⟨hv, h'⟩
    exact AddSubmonoid.subset_closure
      ⟨n, v, hv, fun q hq => h' q (by rw [ContinuousMap.smul_apply, hz x q (.inr hq), smul_zero]), rfl⟩
  · exact continuous_of_continuous_uncurry _
      (((c ^ (2 * n + 1)).continuous.comp continuous_snd).smul continuous_fst)

end

/-!
## Linear approximation by stresses and the three-wave trick (Paper V §§4,17)

Paper V Lemma 4.2 with *three* directions. As in the paper, use an approximate
inverse in frequency, then finite-dimensional linearity or compactness for
uniform approximation. We can use just the three axial polarizations: each
axial derivative has dense range (exceptional frequency plane negligible).

The diagonal stresses suffice even to generate *relative* velocity increments
(velocity prescribed as a function of parameters; all stress factors should
vanish for parameters on the boundary).
-/

open Pulse _root_.MeasureTheory
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}

private theorem dense_of_cut {A : Set (HartleySpace w E)}
    (s : ℕ → Set R3)
    (hs : ∀ᵐ ξ ∂volume, ∀ᶠ n in atTop, ξ ∈ s n)
    (cut : ∀ (f : HartleySpace w E) n, ∃ u ∈ A,
      HartleySpace.HasHartleyTransform u ((s n).indicator f.hartleyTransform)) :
    Dense A := by
  intro f
  choose u hu e using cut f
  refine mem_closure_of_tendsto (f := u) (b := atTop) ?_ (Eventually.of_forall hu)
  refine HartleySpace.tendsto_of_hartleyTransform _ (fun ξ => ‖f.hartleyTransform ξ‖)
    (Eventually.of_forall fun n => (e n).ae)
    ?_ (Eventually.of_forall fun n => Eventually.of_forall fun ξ =>
      norm_indicator_le_norm_self ..) ?_
  · simpa only [HartleySpace.norm_weight] using f.hasHart.memLp.norm
  · refine hs.mono fun _ h => tendsto_const_nhds.congr' ?_
    exact h.mono fun _ hn => (indicator_of_mem hn _).symm

private theorem ae_coord (i : Fin 3) : ∀ᵐ ξ : R3 ∂volume, ξ i ≠ 0 := by
  let s : Submodule ℝ R3 := LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  rw [ae_iff]
  simp only [not_not]
  refine Measure.addHaar_submodule _ s fun h => ?_
  have : (unitVec i : R3) i = 0 := show unitVec i ∈ s from h.symm ▸ Submodule.mem_top
  simp at this

/-- Invert the derivative away from an exceptional frequency plane. -/
private theorem denseRange_pd {v : Weight} (hvw : w.up 1 ≤ v) (i : Fin 3) :
    DenseRange (HartleySpace.partialDeriv w i : HartleySpace v ℝ →L[ℝ] HartleySpace w ℝ) := by
  let q := HartleySpace.Derivative.q i
  have cq : Continuous q := by unfold q HartleySpace.Derivative.q; fun_prop
  have hq : ∀ᵐ ξ ∂volume, q ξ ≠ 0 :=
    (ae_coord i).mono fun _ h => mul_ne_zero (neg_ne_zero.mpr (by positivity)) h
  let s (n : ℕ) := {ξ | v ξ ≤ n * w ξ * |q ξ|}
  apply dense_of_cut s
  · filter_upwards [hq] with ξ h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (v ξ / |q ξ| / w ξ))] with n hn
    exact (div_le_iff₀ (abs_pos.mpr h)).mp ((div_le_iff₀ (w.pos ξ)).mp hn)
  · intro f n
    let m := (s n).indicator (fun ξ => (q ξ)⁻¹)
    have g : HartleySpace.HasHartleyTransform (HartleySpace.scalar v m f)
      (fun ξ => m ξ • f.hartleyTransform ξ) := by
      have hs : MeasurableSet (s n) := measurableSet_le (by fun_prop) (by fun_prop)
      refine f.hasHart.scalar (cq.measurable.inv.indicator hs).aestronglyMeasurable
        (C := n) ?_
      filter_upwards [hq] with ξ h
      unfold m
      by_cases hx : ξ ∈ s n
      · rw [indicator_of_mem hx, abs_inv, ← div_eq_mul_inv]
        exact (div_le_iff₀ (abs_pos.mpr h)).mpr hx
      · rw [indicator_of_notMem hx, abs_zero, mul_zero]
        exact mul_nonneg (by positivity) (w.pos ξ).le
    refine ⟨_, ⟨_, rfl⟩, (g.reflect.partialDeriv hvw i).congr_ae ?_⟩
    filter_upwards [hq] with ξ h
    rw [neg_neg]
    change q ξ • m ξ • _ = _
    unfold m
    by_cases hx : ξ ∈ s n
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_inv_smul₀ h]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_smul, smul_zero]

variable {k : ℕ}

/-- The diagonal matrix divergence is the partial derivative along that axis. -/
theorem stress_axis (i : Fin 3) (f : Amp k) :
    stress (unitVec i) f = -HartleySpace.leray (HartleySpace.map (gradCoeff i) (HartleySpace.partialDeriv (.polynomial k) i f)) := by
  rw [stress_eq]
  refine congrArg (fun u => -HartleySpace.leray u) (((tensor_hart _ _ f.hasHart).matrixDivergence (w1 k)).eq
    ((f.hasHart.partialDeriv (w1 k) i).map _) ?_)
  intro ξ
  rw [HartleySpace.Vector.mat_eq, smul_apply, outer_apply, dot_unitVec_left, gradCoeff_apply]
  change _ • _ • ξ i • _ = _
  rw [smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

private theorem stress_dense {u : Vel k} (hu : Solenoidal u) :
    u ∈ closure (range fun f : Fin 3 → {d : Amp k // HartleySpace.Test d} =>
      ∑ i, stress (unitVec i) (f i).val) := by
  let A := {d : Amp k | HartleySpace.Test d}
  let D i := HartleySpace.partialDeriv (.polynomial k) i ∘ (Subtype.val : A → _)
  have ha : DenseRange (Subtype.val : A → _) := by
    rw [DenseRange, Subtype.range_val]
    exact HartleySpace.dense_compact _
  have hd : DenseRange (Pi.map D) :=
    DenseRange.piMap (fun i => (denseRange_pd (w1 k) i).comp ha (HartleySpace.partialDeriv _ i).continuous)
  -- Compose with the projected negative sum of coordinates.
  let F (b : Fin 3 → Sobolev k ℝ) := ∑ i, -HartleySpace.leray (HartleySpace.map (gradCoeff i) (b i))
  let v := -u
  let b i := HartleySpace.map (EuclideanSpace.proj i) v
  have e : ∑ i, HartleySpace.map (gradCoeff i) (b i) = v :=
    (HartleySpace.HasHartleyTransform.sum (fun i _ =>
      (v.hasHart.map (EuclideanSpace.proj i)).map (gradCoeff i))).eq v.hasHart
        (fun ξ => sum_unitVec (v.hartleyTransform ξ))
  have ev : F b = u := by
    unfold F
    rw [Finset.sum_neg_distrib, ← map_sum, e]
    unfold v
    rw [map_neg, neg_neg, (HartleySpace.solenoidal_iff _).mp hu]
  rw [← ev]
  refine MapsTo.closure (f := F) ?_ (by unfold F; fun_prop) (hd b)
  rintro _ ⟨d, rfl⟩
  exact ⟨d, Finset.sum_congr rfl fun i _ => stress_axis i _⟩

/-- Paper V Lemma 4.2. Three (rather than six) unit vectors suffice.
Each operator `L i` has all outputs supported in a fixed compact set
(take the union of three such sets if desired). -/
theorem stress_approx {K : Set (Vel k)} (hK : IsCompact K)
    (hd : ∀ u ∈ K, Solenoidal u) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Fin 3 → Vel k →L[ℝ] Amp k, (∀ i, TestOperator (L i)) ∧
      ∀ u ∈ K, dist u (∑ i, stress (unitVec i) (L i u)) < ε := by
  obtain ⟨s, a, ha⟩ := linear_approx _ hK (fun u hu => stress_dense (hd u hu)) hε
  refine ⟨fun i => synth a (fun f => (f.val i).val),
    fun i => testOperator_synth a (ord k) (fun f => (f.val i).property), fun u hu => ?_⟩
  simp only [synth_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  simpa only [Finset.smul_sum] using ha u hu

/-! ## Vanishing wave amplitudes, as in §17 -/

private theorem continuous_root :
    Continuous fun v : Vel k => (√‖v‖)⁻¹ • v := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul,
      Real.div_sqrt]
    simpa using continuous_norm.sqrt.tendsto (0 : Vel k)
  · exact (continuous_norm.sqrt.continuousAt.inv₀ (by positivity)).smul continuousAt_id

/-- Factor L into two amplitudes, both vanishing at zero. -/
theorem TestOperator.factor {L : Vel k →L[ℝ] Amp k} (h : TestOperator L) :
    ∃ a b : C(Vel k, Amp k), a 0 = 0 ∧ b 0 = 0 ∧ ∀ v, times (a v) (b v) = L v := by
  -- Multiply on the left by a cutoff, then distribute the coefficient.
  obtain ⟨K, hK, hh⟩ := h.support
  obtain ⟨r, hr, hr'⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let bump : ContDiffBump (0 : R3) := ⟨r, r + 1, hr, by simp⟩
  obtain ⟨f, hf⟩ := HartleySpace.Test.exists_sob ⟨bump.contDiff, bump.hasCompactSupport⟩ (k + 2)
  have one v : times f (L v) = L v := HartleySpace.ext fun x => by
    rw [times_apply, hf]
    by_cases hx : L v x = 0
    · rw [hx, mul_zero]
    · rw [bump.one_of_mem_closedBall (hr' (hh v hx)), one_mul]
  refine ⟨⟨fun v => √‖v‖ • f, by fun_prop⟩, ⟨_, L.continuous.comp continuous_root⟩,
    by simp, by simp, fun v => ?_⟩
  change times (√‖v‖ • f) (L ((√‖v‖)⁻¹ • v)) = _
  rw [map_smul, smul_apply, one, ← map_smul]
  by_cases hv : v = 0
  · rw [hv, smul_zero, smul_zero]
  · rw [smul_inv_smul₀ (by positivity : √‖v‖ ≠ 0)]

/-! ## Signed products from three polarizations -/

/-- Trace stress is killed by pressure. -/
theorem trace_stress (f : Amp k) : ∑ i, stress (unitVec i) f = 0 := by
  have e : (∑ i, HartleySpace.map (gradCoeff i) (HartleySpace.partialDeriv (.polynomial k) i f)) =
    HartleySpace.grad (.polynomial k) f :=
    by rw [HartleySpace.grad, HartleySpace.pdSum, _root_.sum_apply]; rfl
  simp_rw [stress_axis]
  rw [Finset.sum_neg_distrib, ← map_sum, e, HartleySpace.leray_grad (w1 k), neg_zero]

/-- Three waves for a signed product. -/
theorem three_wave (i : Fin 3) (a b c : ℝ) (f g : Amp k) :
    response (unitVec i) c (a • f + b • g) +
        ∑ j ∈ Finset.univ.erase i, response (unitVec j) c (a • f + b • -g) =
      (c * (a * b)) • stress (unitVec i) (times f g) := by
  have e : (c * (a * b)) • times f g =
      deposit c (a • f + b • g) - deposit c (a • f + b • -g) := HartleySpace.ext fun x => by
    simp only [deposit, HartleySpace.sub_apply (ord k), times_apply, HartleySpace.smul_apply (ord k),
      HartleySpace.add_apply (ord k), HartleySpace.neg_apply (ord k), smul_eq_mul]
    ring
  unfold response
  rw [← map_smul, e, map_sub, sub_eq_add_neg, add_right_inj, eq_neg_iff_add_eq_zero,
    Finset.sum_erase_add _ _ (Finset.mem_univ i), trace_stress]

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl
