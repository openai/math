module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy.Diagonal
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Setup
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Comp.Turing
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Gaussian
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Four.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Five.FastWave

open MeasureTheory Filter
open scoped Topology

section Tensor

open Packet WithLp
open scoped Real ComplexConjugate

variable {ι : Type} [Fintype ι]

section ProductLaw

variable {X Y : Type} [MeasureSpace X] [MeasureSpace Y]

private def Amplitude (μ : Measure X) (f : X → ℂ) : Prop :=
  ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (∫ x in s, ‖f x‖ ^ 2)

private lemma sqLaw_amplitude (v : Wave X) {f : X → ℂ} (hf : v =ᵐ[volume] f) :
    Amplitude (sqLaw v) f := by
  intro s hs
  rw [← ofReal_measureReal (μ := sqLaw v) (s := s), sqLaw_real _ hs]
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae hf).mono fun _ hx ↦ congrArg (fun z ↦ ‖z‖ ^ 2) hx)

private lemma productLaw [SigmaFinite (volume : Measure X)]
    {e : (ι → X) ≃ᵐ Y} (he : MeasurePreserving e)
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {f : ι → X → ℂ} {g : Y → ℂ}
    (hμ : ∀ i, Amplitude (μ i) (f i)) (hν : Amplitude ν g)
    (h : ∀ x, g (e x) = ∏ i, f i (x i)) :
    ν = (ProbabilityMeasure.pi μ).map e := by
  suffices Measure.pi (fun i ↦ (μ i : Measure X)) = Measure.map e.symm ν by
    apply Subtype.ext
    change (ν : Measure Y) = Measure.map e (Measure.pi _)
    rw [this, Measure.map_map e.measurable e.symm.measurable,
      show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS := MeasurableSet.univ_pi hs
  rw [Measure.map_apply e.symm.measurable hS, hν _ (e.symm.measurable hS)]
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding,
    ← Set.preimage_comp, show e.symm ∘ e = id from funext e.symm_apply_apply, Set.preimage_id,
    volume_pi, Measure.restrict_pi_pi]
  simp only [h, norm_prod, ← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (fun i x ↦ ‖f i x‖ ^ 2), ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ ↦ (hμ i _ (hs i)).symm
  · exact fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

end ProductLaw

open Real Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "P" => PiLp 2 (fun _ : ι ↦ E)

private def kernel (h : ℝ) (x p y : E) : ℂ :=
  cisH h (inner ℝ p (y - x)) * gaussianFn h (y - x)

variable {h : ℝ}

private lemma amp_repr (hh : 0 < h) {v : Wave E} {f : E → ℂ} (hf : v =ᵐ[volume] f)
    (x p : E) :
    amp h (gaussian h) v (x, p) =
      fourierScale E h * ∫ y, conj (kernel h x p y) * f y := by
  rw [amp, Wave.inner_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [packet_rep h _ x p (gaussian_ae hh), hf] with y hy hy'
  rw [hy, hy', kernel]

section
omit [MeasurableSpace E] [BorelSpace E]

private lemma pow_finrank {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a ^ (-(finrank ℝ P : ℝ) / b) = ∏ _i : ι, a ^ (-(finrank ℝ E : ℝ) / b) := by
  rw [(WithLp.linearEquiv 2 ℝ (ι → E)).finrank_eq, finrank_pi_fintype, Nat.cast_sum,
    ← Finset.sum_neg_distrib, Finset.sum_div, Real.rpow_sum_of_pos ha]

private lemma kernel_prod (hh : 0 < h) (x p y : P) :
    kernel h x p y = ∏ i, kernel h (x i) (p i) (y i) := by
  unfold kernel
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold cisH
    rw [PiLp.inner_apply, Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rfl
  · unfold gaussianFn
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum,
      pow_finrank (mul_pos pi_pos hh), ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    rfl

end

lemma amp_tensor (hh : 0 < h) (v : ι → Wave E) (x p : P) :
    amp h (gaussian h) (tensor v) (x, p) =
      ∏ i, amp h (gaussian h) (v i) (x i, p i) := by
  rw [amp_repr hh (tensor_ae v)]
  simp only [amp_repr hh (v := v _) .rfl]
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold fourierScale dilateScale
    rw [pow_finrank (mul_pos (mul_pos two_pos pi_pos) hh), Complex.ofReal_prod]
  · rw [← (preserving_toLp ι E).integral_comp']
    simp only [kernel_prod hh (x := x), map_prod, ← Finset.prod_mul_distrib]
    exact integral_fintype_prod_volume_eq_prod (fun i y ↦ conj (kernel h (x i) (p i) y) * v i y)

/-- Assemble phase coordinates by particle. -/
def assemble : (ι → E × E) ≃ᵐ P × P :=
  (MeasurableEquiv.arrowProdEquivProdArrow E E ι).trans
    ((MeasurableEquiv.toLp 2 (ι → E)).prodCongr (MeasurableEquiv.toLp 2 (ι → E)))

private lemma preserving_assemble : MeasurePreserving (assemble (ι := ι) (E := E)) := by
  have h₁ := measurePreserving_arrowProdEquivProdArrow E E ι (fun _ ↦ volume) (fun _ ↦ volume)
  have h₂ := preserving_toLp ι E
  exact (h₂.prod h₂).comp h₁

def phaseProduct (μ : ι → ProbabilityMeasure (E × E)) : ProbabilityMeasure (P × P) :=
  (ProbabilityMeasure.pi μ).map assemble

lemma continuous_phaseProduct : Continuous (phaseProduct (ι := ι) (E := E)) := by
  have c : Continuous (assemble (ι := ι) (E := E)) := by
    change Continuous (fun z : ι → E × E ↦
      (toLp 2 (fun i ↦ (z i).1), toLp 2 (fun i ↦ (z i).2)))
    have c := PiLp.continuous_toLp 2 (fun _ : ι ↦ E)
    exact (c.comp (continuous_pi fun i ↦ (continuous_apply i).fst)).prodMk
      (c.comp (continuous_pi fun i ↦ (continuous_apply i).snd))
  exact (ProbabilityMeasure.continuous_map c).comp ProbabilityMeasure.continuous_pi

omit [BorelSpace E] in
/-- Independent position and velocity across particles; a coordinatewise
transformation gives another phase product. -/
lemma exists_phaseProduct
    (μ ν : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {L : (ι → E) × (ι → E) → P × P} (hL : Measurable L)
    (f : ι → E × E → E × E) (hf : ∀ i, Measurable (f i))
    (h : ∀ z i, ((L z).1 i, (L z).2 i) = f i (z.1 i, z.2 i)) :
    ∃ p, (phaseProduct p).toMeasure = Measure.map L ((Measure.pi μ).prod (Measure.pi ν)) := by
  let p i : ProbabilityMeasure (E × E) :=
    ⟨Measure.map (f i) ((μ i).prod (ν i)), inferInstance⟩
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ ν
  have hm : Measurable (fun (z : ι → _) i ↦ f i (z i)) :=
    Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)
  refine ⟨p, ?_⟩
  change Measure.map assemble (Measure.pi (fun i ↦ Measure.map (f i) ((μ i).prod (ν i)))) = _
  rw [← Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable), ← he.map_eq,
    Measure.map_map assemble.measurable hm, Measure.map_map hL he.measurable]
  refine Measure.map_congr (.of_forall fun z ↦ ?_)
  symm
  apply Prod.ext <;> apply PiLp.ext
  · exact fun i ↦ congrArg Prod.fst (h _ i)
  · exact fun i ↦ congrArg Prod.snd (h _ i)

private lemma husimi_amplitude (hh : 0 < h) (v : Wave E) (hv : ‖v‖ = 1) :
    Amplitude (husimi h (Ensemble.pure v hv)) (amp h (gaussian h) v) := by
  rw [husimi, packetLaw_pure]
  exact sqLaw_amplitude _ (transform_ae hh _ _)

/-- Exact factorization. -/
lemma husimi_tensor (hh : 0 < h) (v : ι → Wave E) (hv : ∀ i, ‖v i‖ = 1) :
    husimi h (Ensemble.pure (tensor v) (norm_tensor v hv)) =
      phaseProduct (fun i ↦ husimi h (Ensemble.pure (v i) (hv i))) := by
  unfold phaseProduct
  refine productLaw (e := assemble (ι := ι) (E := E)) preserving_assemble
    (fun i ↦ husimi_amplitude hh (v i) (hv i))
    (husimi_amplitude hh (tensor v) (norm_tensor v hv)) (fun x ↦ ?_)
  exact amp_tensor hh v (assemble x).1 (assemble x).2

lemma tensor_realization (p : ι → ProbabilityMeasure (E × E)) :
    ∃ v : ℝ → ι → Wave E, ∃ hv : ∀ h i, ‖v h i‖ = 1,
      Tendsto (fun h ↦ husimi h (Ensemble.pure (tensor (v h)) (norm_tensor (v h) (hv h))))
        (𝓝[>] (0 : ℝ)) (𝓝 (phaseProduct p)) := by
  choose v hv ht using fun i ↦ Packet.realization (p i)
  refine ⟨fun h i ↦ v i h, fun h i ↦ hv i h, ?_⟩
  refine ((continuous_phaseProduct.tendsto p).comp
    (tendsto_pi_nhds.mpr ht)).congr' ?_
  exact (eventually_mem_nhdsWithin.mono fun h hh ↦
    (husimi_tensor hh (fun i ↦ v i h) (fun i ↦ hv i h)).symm)

end Tensor

open Set Four Four.Information Real
open scoped ENNReal RealInnerProductSpace

/-!
## Shared labels at finite height

For block `j` take `T = 2^(4^j) + k(j)` and spread weight `2^(-j-1)` over
`T²` shared labels. `Labels` says that for each label the limiting sharp law
has at least `c` times its weight on an open set of positions forcing that
label. For any chosen block, open-set convergence gives the finite shared
witness `Shared` in the quantum law, using half the mass bound (`share`).
`high` estimates its score.
-/

section Signals

/-- A finite list of shared labels at height `T`. -/
def Shared {ι Z : Type*} [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z) (X : ι → Z → ℕ) (T : ℕ) (r : ℝ) : Prop :=
  0 < T ∧ 0 ≤ r ∧ ∃ A : Fin (T ^ 2) → Set ℕ,
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    ∀ i, r ≤ (μ : Measure Z).real {z | ∀ k, X k z ∈ A i}

variable {ι Z : Type*} [MeasurableSpace Z] {T : ℕ} {r : ℝ}

private def score (T r : ℝ) := T ^ 2 * (log T * r) / 4 - 2

private lemma card : (Fintype.card (Fin (T ^ 2)) : ℝ) = (T : ℝ) ^ 2 := by simp

private lemma Shared.info {μ : ProbabilityMeasure Z} {X : ι → Z → ℕ}
    (h : Shared μ X T r) (hX : ∀ k, Measurable (X k)) (k l : ι) :
    ENNReal.ofReal (score T r) ≤ mutualInfo μ (X k) (X l) := by
  obtain ⟨hT, hr, A, hd, hp⟩ := h
  have hm (i) : MeasurableSet (A i) := .of_discrete
  exact diagonal_mutual (hX k).aemeasurable (hX l).aemeasurable
    hm hm hd hd (by exact_mod_cast hT) hr card
    (fun i ↦ (hp i).trans (measureReal_mono (fun _ hz ↦ ⟨hz k, hz l⟩)))

private lemma Shared.bounds [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ProbabilityMeasure (PiLp 2 (fun _ : ι ↦ E))}
    {X : ι → PiLp 2 (fun _ : ι ↦ E) → ℕ} (h : Shared μ X T r)
    {ψ : Wave (PiLp 2 (fun _ : ι ↦ E))} (hn : ‖ψ‖ = 1) (hμ : (μ : Measure _) = sqLaw ψ)
    (f : ι → E → ℕ) (hf : ∀ k, Measurable (f k)) (hX : ∀ k z, X k z = f k (z k))
    {S : Set ι} (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    Bounds T r (entanglement S ψ) (HasRank S) ψ := by
  obtain ⟨hT, hr, A, hd, hp⟩ := h
  refine cutEntropy_diagonal S (preserving_toLp ι E).symm hn
    (fun k i ↦ f k ⁻¹' A i) (fun k _ ↦ hf k .of_discrete)
    (fun _ _ _ ne ↦ (hd ne).preimage _) (by exact_mod_cast hT) hr card ?_ hs hc
  simp only [hμ, hX] at hp
  exact hp

variable (k : ℕ → ℕ)

private def scale (j : ℕ) : ℕ := 2 ^ (4 ^ j : ℕ) + k j
private def block (j : ℕ) : ℝ := 1 / 2 / 2 ^ j
private def weight := spread block (fun j ↦ scale k j ^ 2)
private def share (c : ℝ) (j : ℕ) := c * (block j / scale k j ^ 2) / 2

private lemma block_pos (j : ℕ) : 0 < block j := by unfold block; positivity

private lemma scale_one (j : ℕ) : 1 < scale k j :=
  lt_of_lt_of_le (one_lt_pow₀ (by decide) (by positivity)) (Nat.le_add_right ..)

private lemma weight_spec (hk : Computable k) (o : Oracle) :
    Comp o (weight k) ∧ (∀ n, 0 ≤ weight k n) ∧ HasSum (weight k) 1 := by
  have hd j : 0 < scale k j ^ 2 := pow_pos (Nat.zero_lt_of_lt (scale_one k j)) _
  have hp j := (block_pos j).le
  refine ⟨?_, spread_nonneg hp, spread_sum hp hd (hasSum_geometric_two' 1)⟩
  have hk' : Comp o k :=
    (Comp.computable_iff.mpr hk).mono (by change Comp o (fun _ : ℕ ↦ (0 : ℕ)); effective)
  unfold weight spread block scale
  effective
  all_goals intro; positivity

private lemma high {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      M ≤ score (scale k j) (share k c j) ∧
      log (scale k j) * (2 / 2 ^ j) ^ 2 ≤ score (scale k j) (share k c j) := by
  have ht : Tendsto (fun j : ℕ ↦ c * log 2 * 2 ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
      (mul_pos hc (log_pos one_lt_two))
  have ht' : Tendsto (fun j : ℕ ↦ c * 2 ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc
  filter_upwards [ht.eventually (eventually_ge_atTop (16 * max (M + 2) 4)),
    ht'.eventually (eventually_ge_atTop 128)] with j hj hj'
  have hT : 1 < (scale k j : ℝ) := by exact_mod_cast scale_one k j
  have h : (2 ^ j : ℝ) ^ 2 * log 2 ≤ log (scale k j) := by
    rw [scale, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    refine le_trans ?_ (log_le_log (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    rw [log_pow, Nat.cast_pow, Nat.cast_ofNat, show (4:ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
  have he : score (scale k j) (share k c j) =
      c * log (scale k j) / (2 ^ j * 16) - 2 := by
    unfold score share block; est [hT]
  rw [he]
  constructor <;> est [hj, hj', hc, h, log_pos hT, show (0:ℝ) < 2 ^ j by positivity]

variable [TopologicalSpace Z]

private def Labels (μ : ProbabilityMeasure (OnePoint Z)) (X : ι → Z → ℕ) (c : ℝ) : Prop :=
  ∃ D : ℕ → ℕ, ∀ n, ∃ O : Set Z, IsOpen O ∧
    c * weight k n ≤ (μ : Measure _).real (OnePoint.some '' O) ∧
    ∀ z ∈ O, ∀ i, D (X i z) = n

variable [T2Space Z] [WeaklyLocallyCompactSpace Z] [SecondCountableTopology Z] [BorelSpace Z]

private lemma eventually_le_of_open
    {μ : ProbabilityMeasure (OnePoint Z)} {ν : ℕ → ProbabilityMeasure Z}
    (ht : Tendsto (fun i ↦ K.onePush (ν i)) atTop (𝓝 μ)) {O : Set Z} (hO : IsOpen O)
    {r : ℝ} (hr : 0 ≤ r) (h : r < (μ : Measure _).real (OnePoint.some '' O)) :
    ∀ᶠ i in atTop, r ≤ (ν i : Measure Z).real O := by
  have ho := OnePoint.isOpen_image_coe.mpr hO
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho
  have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h
  rw [ofReal_measureReal] at h'
  filter_upwards [eventually_lt_of_lt_liminf (h'.trans_le hl)] with i hi
  rw [K.onePush, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply OnePoint.continuous_coe.measurable ho.measurableSet,
    preimage_image_eq _ OnePoint.coe_injective] at hi
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hi.le

variable {k} {c : ℝ}

private lemma Labels.eventually_shared
    {μ : ProbabilityMeasure (OnePoint Z)} {X : ι → Z → ℕ} (h : Labels k μ X c) (hc : 0 < c)
    {ν : ℕ → ProbabilityMeasure Z}
    (ht : Tendsto (fun i ↦ K.onePush (ν i)) atTop (𝓝 μ)) (j : ℕ) :
    ∀ᶠ i in atTop, Shared (ν i) X (scale k j) (share k c j) := by
  obtain ⟨D, h⟩ := h
  let A (a : Fin (scale k j ^ 2)) := {n | D n = Nat.pair j a}
  have hT := Nat.zero_lt_of_lt (scale_one k j)
  have hp := mul_pos hc (div_pos (block_pos j) (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr hT) 2))
  have hr : 0 ≤ share k c j := (half_pos hp).le
  have hA (a : Fin (scale k j ^ 2)) :
      ∀ᶠ i in atTop, share k c j ≤ (ν i : Measure Z).real {z | ∀ l, X l z ∈ A a} := by
    obtain ⟨O, ho, hm, hs⟩ := h (Nat.pair j a)
    rw [weight, spread_pair (D := fun j ↦ scale k j ^ 2) a.isLt, Nat.cast_pow] at hm
    filter_upwards [eventually_le_of_open ht ho hr ((half_lt_self hp).trans_le hm)] with i hi
    exact hi.trans (measureReal_mono (fun z hz ↦ hs z hz))
  filter_upwards [eventually_all.mpr hA] with i hi
  refine ⟨hT, hr, A, ?_, hi⟩
  intro a b ne
  refine disjoint_left.mpr fun n hn hn' ↦ ne (Fin.ext ?_)
  exact (Nat.pair_eq_pair.mp ((show D n = _ from hn).symm.trans hn')).2

private lemma uniform_shared {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {ν : I → ℝ → ProbabilityMeasure Z}
    {μ : ℝ → ProbabilityMeasure (OnePoint Z)}
    {X : ι → Z → ℕ} {J : Set ℝ} (hJ : IsCompact J)
    (hlim : ∀ {u : ℕ → I} {t : ℕ → ℝ} {s}, Tendsto u atTop l → Tendsto t atTop (𝓝 s) →
      Tendsto (fun i ↦ K.onePush (ν (u i) (t i))) atTop (𝓝 (μ s)))
    (hc : 0 < c) (h : ∀ s ∈ J, Labels k (μ s) X c) (j : ℕ) :
    ∀ᶠ i in l, ∀ s ∈ J, Shared (ν i s) X (scale k j) (share k c j) := by
  by_contra! hf
  obtain ⟨u, hu, hh⟩ := exists_seq_forall_of_frequently hf
  choose t ht ht' using hh
  obtain ⟨s, hs, φ, hφ, ht⟩ := hJ.tendsto_subseq ht
  obtain ⟨n, hn⟩ := ((h s hs).eventually_shared hc (hlim (hu.comp hφ.tendsto_atTop) ht) j).exists
  exact ht' (φ n) hn

end Signals

/-! ## Entropy theorem: statements -/

variable {n d : ℕ} (P : Gravity (Fin n) d (Lab (Fin n) d))

local notation "E" => Lab (Fin n) d

/-- Laboratory gravity as in the theorem. -/
structure Laboratory : Prop where
  count : 6 ≤ n
  dim : d = 2 ∨ d = 3
  lab : P.frame = Frame.lab P.mass d P.frame.positive

/-- Initial law in normalized coordinates, strictly positive continuous
density for any laboratory level. -/
structure Initial (μ : ProbabilityMeasure (Phase (Fin n) d))
    (ψ : ℝ → State E) : Prop where
  density : ∃ l : Level d, l.isLab ∧
    PosDensity μ (P.normalized.vol l) (P.normalized.locus l)
  launch : Tendsto (fun h ↦ husimi h (ψ h)) (𝓝[>] 0) (𝓝 (P.embedLaw μ))

/-- Position reading, from a position outcome in mass coordinates. -/
def reading (dir : Fin n → V d) (i : Fin n) (x : E) : ℕ :=
  ⌊|⟪dir i, P.frame.pos x i⟫|⌋₊

def InfoDiverges (ψ : ℝ → State E) : Prop :=
  ∀ (dir : Fin n → V d), (∀ i, dir i ≠ 0) → ∀ (J : Set ℝ), IsCompact J → 0 ∉ J →
  ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ i k : Fin n,
    ENNReal.ofReal M ≤ mutualInfo (posLaw (P.system.evolve h t (ψ h)))
      (reading P dir i) (reading P dir k)

def EntropyDiverges (v : ℝ → Wave E) : Prop :=
  ∀ J : Set ℝ, IsCompact J → 0 ∉ J →
  ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin n),
    S.Nonempty → Sᶜ.Nonempty →
    ENNReal.ofReal M ≤ entanglement S (Hamilton.evolution P.system.pot h t (v h))

/-- For any computable number of products as a function of `j`, the asymptotic
error floor is above `1/2^j` for large `j`. We use an eventual bound of `2/2^j`
so the same bound holds taking infima and liminf. -/
def RankHard (v : ℝ → Wave E) : Prop :=
  ∀ J : Set ℝ, IsCompact J → 0 ∉ J →
  ∀ k : ℕ → ℕ, Computable k →
  ∀ᶠ j : ℕ in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin n),
    S.Nonempty → Sᶜ.Nonempty → ∀ χ, HasRank S (k j) χ →
    2 / 2 ^ j ≤ ‖Hamilton.evolution P.system.pot h t (v h) - χ‖

def gaussianLaw (n d : ℕ) : ProbabilityMeasure (Phase (Fin n) d) :=
  ⟨gaussianLaunch n d, inferInstance⟩

structure Results : Prop where
  information {μ ψ} : Initial P μ ψ → InfoDiverges P ψ
  entanglement {μ} {v : ℝ → Wave E} (hv : ∀ h, ‖v h‖ = 1) :
    Initial P μ (fun h ↦ Ensemble.pure (v h) (hv h)) → EntropyDiverges P v
  rank {μ} {v : ℝ → Wave E} (hv : ∀ h, ‖v h‖ = 1) :
    Initial P μ (fun h ↦ Ensemble.pure (v h) (hv h)) → RankHard P v
  product : ∃ u : ℝ → Fin n → Wave (V d), ∃ hu : ∀ h i, ‖u h i‖ = 1,
    Initial P (gaussianLaw n d)
      (fun h ↦ Ensemble.pure (tensor (u h)) (norm_tensor (u h) (hu h))) ∧
    (∀ S h, Entropy.entanglement S (tensor (u h)) = 0) ∧
    EntropyDiverges P (fun h ↦ tensor (u h))

/-- Shared information and particle entanglement, including
“Starting with zero entanglement”.

* `information`: for any nonzero time, a position measurement in the evolved
  state gives discrete random variables (floor of absolute coordinate, in
  ordinary lab positions; or absolute projection on any nonzero direction per
  particle, so this also allows arbitrary fixed bin widths via scaled directions)
  whose mutual information diverges as `h → 0⁺`.
* `entanglement`: for pure states, divergence of bipartite entanglement
  entropy across each cut after evolution for any nonzero time.
* `product`: in particular this entanglement conclusion can hold with pure
  product launches, standard Gaussian initial classical law (in the
  normalized position, velocity coordinates) and exactly zero initial
  entanglement.
* `rank`: lower bound on the asymptotic error of approximation by sums
  of product vectors.
Both entropy quantities in nats; both divergences uniform on any compact set of
nonzero times (and over pairs of particles / cuts). -/
def Theory : Prop :=
  ∀ {n d : ℕ} {P : Gravity (Fin n) d (Lab (Fin n) d)}, Laboratory P → Results P

/-! ## Proof -/

/-- Signals in a fixed compact set can be shifted slightly in launch time, with a
fixed loss bound. -/
private lemma density_shift {m : Mass (Fin n)} (hm : m.Pos) {l : Level d}
    {μ : Measure (Phase (Fin n) d)} [IsProbabilityMeasure μ]
    (hμ : PosDensity μ (m.vol l) (m.locus l))
    {K} (hK : IsCompact K) (hk : K ⊆ m.locus l) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S, MeasurableSet S → S ⊆ K → S ⊆ (m.vf d).source t →
      μ.real S / 2 ≤ μ.real ((m.vf d).flow t '' S) := by
  obtain ⟨f, hfm, hfc, hfp, he⟩ := hμ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : K, z ∈ univ →
      (1 / 2) * f z < f ((m.vf d).flow t z) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (fun z _ ↦ ?_)
    have ha : Continuous (fun p : ℝ × K ↦ f p.2) :=
      hfc.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p ↦ hk p.2.2)
    have hb : ContinuousAt (fun p : ℝ × K ↦ (m.vf d).flow p.1 p.2) (0, z) :=
      ContinuousAt.comp (f := fun p : ℝ × K ↦ (p.1, p.2.1))
        ((m.vf d).continuousAt_flow ((m.vf d).zero_mem_times.mpr (hk z.2).2))
        ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt)
    have mem (p : ℝ × K) := (hm.flow_mem_locus l p.1).mpr (hk p.2.2)
    have hb' : ContinuousAt (fun p : ℝ × K ↦ f ((m.vf d).flow p.1 p.2)) (0, z) :=
      (hfc _ (mem _)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall mem⟩)
    apply (continuousAt_const.mul ha.continuousAt).eventually_lt hb'
    rw [VF.flow_zero]
    change 1 / 2 * f z < f z
    est [hfp _ (hk z.2)]
  filter_upwards [hf] with t ht
  intro S hs hsk hst
  have h : ENNReal.ofReal (1 / 2) * μ S ≤ μ ((m.vf d).flow t '' S) := by
    have hc := (hm.carries_flow l t).mono hs hst
    rw [he, withDensity_apply _ hs, withDensity_apply _ hc.measurableSet_image,
      hc.lintegral_image, ← lintegral_const_mul _ hfm.ennreal_ofReal]
    refine setLIntegral_mono' hs fun z hz ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal (ht ⟨z, hsk hz⟩ trivial).le
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
  rw [measureReal_def, measureReal_def]
  est [h']

variable {P} {μ : ProbabilityMeasure (Phase (Fin n) d)}
  {ψ : ℝ → State (Lab (Fin n) d)}

private lemma Laboratory.setup (L : Laboratory P) : Setup P.normalized d :=
  ⟨(by decide : 2 ≤ 6).trans L.count, L.dim,
    P.reference_normalized.positive, P.reference_normalized.total⟩

variable (signals : SignedSignals) (physical : Gravity.PhysicalFinite)

include physical in
private lemma Initial.finite (L : Laboratory P) (H : Initial P μ ψ) :
    P.FiniteConclusion P.normalized μ ψ := by
  obtain ⟨l, hl, hμ⟩ := H.density
  apply physical (l := l)
  refine ⟨P.reference_normalized, L.dim, ?_, ?_, hμ.ac, H.launch⟩
  · rw [hl, L.lab, Frame.lab_centered]; rfl
  · apply Mass.admissible_of_three_le
    rw [Fintype.card_fin]
    exact le_trans (by decide) L.count

private lemma continuous_pos (dir : Fin n → V d) (i : Fin n) :
    Continuous (fun x ↦ ⟪dir i, P.frame.pos x i⟫) := by fun_prop

open Decoder in
include signals in
private lemma Initial.labels (L : Laboratory P) (H : Initial P μ ψ)
    (hc : P.FiniteConclusion P.normalized μ ψ)
    {dir : Fin n → V d} (hd : ∀ i, dir i ≠ 0)
    {k : ℕ → ℕ} (hk : Computable k) {J : Set ℝ} (hJ : IsCompact J) (hJ' : 0 ∉ J) :
    ∃ c > 0, ∀ t ∈ J, Labels k (K.fstLaw (P.limitLaw μ t)) (reading P dir) c := by
  obtain ⟨l, hl, hμ⟩ := H.density
  suffices hh : ∀ᶠ c in 𝓝 (0:ℝ), ∀ t ∈ J,
      Labels k (K.fstLaw (P.limitLaw μ t)) (reading P dir) c from
    (eventually_mem_nhdsWithin.and (hh.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  refine hJ.eventually_forall_of_forall_eventually fun t ht ↦ ?_
  obtain ⟨hw, hw₀, hws⟩ := weight_spec k hk (volumeOracle P.normalized l)
  obtain ⟨c, S, hc₀, hs, _, hS, hmass, _, hK, hK', hSK⟩ :=
    signals L.setup L.count (varying_of_isLab hl) hμ
      (fun _ ↦ mul_ne_zero P.speed_pos.ne' (show t ≠ 0 from fun e ↦ hJ' (e ▸ ht)))
      hd (word := fun a ↦ (a, a)) (by effective) hw hw₀ ⟨1, le_rfl, hws⟩
  have hlim : Tendsto (fun z : ℝ × ℝ ↦ P.speed * t - P.speed * z.2) (𝓝 (0, t)) (𝓝 0) := by
    have : Continuous (fun z : ℝ × ℝ ↦ P.speed * t - P.speed * z.2) := by fun_prop
    simpa using this.tendsto (0, t)
  filter_upwards [hlim.eventually (density_shift L.setup.pos hμ hK hK'),
    (continuous_fst.tendsto (0, t)).eventually
      (ge_mem_nhds (half_pos hc₀))] with ⟨a, s⟩ hshift ha
  change a ≤ c / 2 at ha
  change Labels k (K.fstLaw (P.limitLaw μ s)) (reading P dir) a
  refine ⟨fun n ↦ decode n, fun w ↦ ?_⟩
  -- Open set: each particle strictly inside a band with the label.
  let O := {x | ∀ i, ∃ b, label b = w ∧ ⟪dir i, P.frame.pos x i⟫ ∈ openBand b}
  have ho : IsOpen O := by
    simp only [O, ofPred_forall, ofPred_exists, ofPred_and]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iUnion fun b ↦
      isOpen_const.inter ((isOpen_openBand b).preimage (continuous_pos dir i))
  refine ⟨O, ho, ?_, fun x hx i ↦ ?_⟩
  case refine_2 =>
    obtain ⟨b, hb, hx⟩ := hx i
    exact (decode_floor _).trans ((decode_eq_of_open hx).trans hb)
  let τ := P.speed * t - P.speed * s
  have hall (z) (hz : z ∈ S w) (r) : r ∈ (P.normalized.vf d).times z :=
    completeEnds_subset_source r (normalEnds_subset_completeEnds (hS w hz).1)
  have ha' : a * weight k w ≤ (μ : Measure _).real (S w) / 2 := by
    est [ha, hmass w, hw₀ w]
  refine (ha'.trans (hshift _ (hs w) (hSK w) (fun z hz ↦ hall z hz τ))).trans ?_
  rw [K.fstLaw, ProbabilityMeasure.toMeasure_map, hc.law,
    Measure.map_map measurable_fst (hc.measurable_observe s), measureReal_def, measureReal_def,
    Measure.map_apply (measurable_fst.comp (hc.measurable_observe s))
      (OnePoint.isOpen_image_coe.mpr ho).measurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  have htz : P.speed * s ∈ (P.normalized.vf d).times ((P.normalized.vf d).flow τ z) :=
    (VF.mem_times_flow _ (hall z hz τ)).mpr (hall z hz _)
  rw [mem_preimage, Function.comp_apply, Gravity.observe, ite_eq_left htz,
    ← VF.flow_add _ (hall z hz τ) (hall z hz _),
    show P.speed * s + τ = P.speed * t from add_sub_cancel _ _]
  let y := (P.normalized.vf d).flow (P.speed * t) z
  refine ⟨P.frame.embed y.1, fun i ↦ ?_, rfl⟩
  obtain ⟨b, _, hb, hq⟩ := (hS w hz).2 i
  refine ⟨b, by simpa using hb, ?_⟩
  rw [P.frame.pos_embed, show P.frame.centered = false from L.lab ▸ Frame.lab_centered ..]
  exact (hq i).1

include signals physical

private lemma Initial.shared (L : Laboratory P) (H : Initial P μ ψ)
    {dir : Fin n → V d} (hd : ∀ i, dir i ≠ 0)
    {k : ℕ → ℕ} (hk : Computable k) {J : Set ℝ} (hJ : IsCompact J) (hJ' : 0 ∉ J) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∃ (T : ℕ) (r : ℝ), k j ≤ T ∧ 1 < (T : ℝ) ∧
      M ≤ score T r ∧ log T * (2 / 2 ^ j) ^ 2 ≤ score T r ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J,
        Shared (posLaw (P.system.evolve h t (ψ h))) (reading P dir) T r := by
  have hc := H.finite physical L
  obtain ⟨c, hc₀, h⟩ := H.labels signals L hc hd hk hJ hJ'
  filter_upwards [high k hc₀ M] with j hj
  refine ⟨scale k j, share k c j, Nat.le_add_left .., by exact_mod_cast scale_one k j, hj.1, hj.2,
    uniform_shared hJ ?_ hc₀ h j⟩
  exact fun hu ht ↦ (hc.tendsto hu ht).2.1

private lemma Initial.pure_bounds (L : Laboratory P)
    {v : ℝ → Wave E} (hv : ∀ h, ‖v h‖ = 1)
    (H : Initial P μ (fun h ↦ Ensemble.pure (v h) (hv h)))
    {k : ℕ → ℕ} (hk : Computable k) {J : Set ℝ} (hJ : IsCompact J) (hJ' : 0 ∉ J) (M : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin n),
      S.Nonempty → Sᶜ.Nonempty →
      let φ := Hamilton.evolution P.system.pot h t (v h)
      ENNReal.ofReal M ≤ entanglement S φ ∧
      ∀ χ, HasRank S (k j) χ → 2 / 2 ^ j ≤ ‖φ - χ‖ := by
  have : NeZero d := ⟨L.setup.dim_pos.ne'⟩
  obtain ⟨d₀, hd⟩ := exists_ne (0 : V d)
  filter_upwards [H.shared signals physical L (fun _ ↦ hd) hk hJ hJ' M]
    with j ⟨T, r, hkT, hT, hM, he, hs⟩
  filter_upwards [hs] with h hh
  intro t ht S hS hS' φ
  have hb : Bounds T r (entanglement S φ) (HasRank S) φ := by
    refine (hh t ht).bounds ?_ ?_
      (fun i x ↦ ⌊|⟪d₀, (√(P.mass i))⁻¹ • x⟫|⌋₊) ?_ ?_ hS hS'
    · unfold φ; rw [LinearIsometryEquiv.norm_map, hv]
    · rw [P.system.evolve_pure]
      exact Ensemble.law_pure ..
    · intro i
      exact (by fun_prop : Continuous _).measurable.nat_floor
    · intro i x
      rw [reading, L.lab, Frame.lab_pos_apply]
  refine ⟨(ENNReal.ofReal_le_ofReal hM).trans hb.entropy_lb, fun χ hχ ↦ ?_⟩
  have hl := he.trans (hb.error_lb (Nat.cast_le.mpr hkT) hχ)
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ (log_pos hT)).mp hl) (norm_nonneg _)

private lemma Initial.entropy (L : Laboratory P)
    {v : ℝ → Wave E} (hv : ∀ h, ‖v h‖ = 1)
    (H : Initial P μ (fun h ↦ Ensemble.pure (v h) (hv h))) :
    EntropyDiverges P v := by
  intro J hJ hJ' M
  obtain ⟨_, hh⟩ := (H.pure_bounds signals physical L hv Computable.id hJ hJ' M).exists
  exact hh.mono fun h hh t ht S hS hS' ↦ (hh t ht S hS hS').1

omit signals physical in
private lemma gaussian_product (L : Laboratory P) :
    ∃ p, phaseProduct p = P.embedLaw (gaussianLaw n d) := by
  let g (_ : Fin n) := ProbabilityTheory.stdGaussian (V d)
  let f i (z : V d × V d) := (√(P.mass i) • z.1, P.speed • √(P.mass i) • z.2)
  have : ∀ i, IsProbabilityMeasure (g i) := fun i ↦ by unfold g; infer_instance
  obtain ⟨p, hp⟩ := exists_phaseProduct g g P.embedPhase.continuous.measurable f
    (by unfold f; fun_prop) (by
      intro z i
      simp only [P.embedPhase_apply, PiLp.smul_apply, L.lab, Frame.lab_embed_apply, f])
  exact ⟨p, ProbabilityMeasure.toMeasure_injective hp⟩

theorem theory : Theory := by
  intro n d P L
  constructor
  · intro μ ψ H dir hd J hJ hJ' M
    obtain ⟨_, T, r, _, _, hM, _, hs⟩ :=
      (H.shared signals physical L hd Computable.id hJ hJ' M).exists
    filter_upwards [hs] with h hh
    intro t ht i k
    exact (ENNReal.ofReal_le_ofReal hM).trans
      ((hh t ht).info (fun i ↦ (continuous_pos dir i).abs.measurable.nat_floor) i k)
  · exact fun hv H ↦ H.entropy signals physical L hv
  · intro μ v hv H J hJ hJ' k hk
    filter_upwards [H.pure_bounds signals physical L hv hk hJ hJ' 0] with j hj
    exact hj.mono fun h hh t ht S hS hS' ↦ (hh t ht S hS hS').2
  · obtain ⟨p, hp⟩ := gaussian_product L
    obtain ⟨u, hu, hlim⟩ := tensor_realization p
    rw [hp] at hlim
    have hv h := norm_tensor _ (hu h)
    have H : Initial P (gaussianLaw n d) (fun h ↦ Ensemble.pure _ (hv h)) :=
      ⟨⟨.lab, rfl, L.setup.gaussianExperiment.density⟩, hlim⟩
    exact ⟨u, hu, H, fun S h ↦ entanglement_tensor S _ (hu h),
      H.entropy signals physical L hv⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy
