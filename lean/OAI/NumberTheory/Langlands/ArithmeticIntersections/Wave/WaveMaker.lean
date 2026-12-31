module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveGauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.WaveSlice
import OAI.NumberTheory.Langlands.LieAlg.LieProd

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open LieTheory.Langlands MeasureTheory.Langlands

/-! Adding wave distribution pieces. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev Functional (G : Type*) := (G → ℂ) → ℂ

variable {L L' D D' : Functional G} {C C' : Set G → ℝ}

/- Even real central distribution with explicit bound of order two. -/
structure EvenDist (L : Functional G) (C : Set G → ℝ) : Prop where
  add_f {f g} : IsGroupTest f → IsGroupTest g → L (f + g) = L f + L g
  smul (c : ℂ) {f} : IsGroupTest f → L (c • f) = c * L f
  central (k : G) {f} : IsGroupTest f → L (fun g => f (k * g * k⁻¹)) = L f
  real {f} : IsGroupTest f → L (fun g => conj (f g)) = conj (L f)
  inv {f} : IsGroupTest f → L (fun g => f g⁻¹) = L f
  bounded {K : Set G} : IsCompact K → ∀ ⦃f⦄, IsGroupTest f →
    Function.support f ⊆ K → ‖L f‖ ≤ smoothNorm 2 f * C K

lemma EvenDist.dist (h : EvenDist L C) : IsCentralDistribution L where
  add := h.add_f
  smul := h.smul
  central := h.central
  bounded {K} hK := ⟨2, C K, fun _ hf hs => (h.bounded hK hf hs).trans_eq (mul_comm _ _)⟩

lemma EvenDist.add (h : EvenDist L C) (h' : EvenDist L' C') :
    EvenDist (L + L') (C + C') where
  add_f hf hg := by simp only [Pi.add_apply, h.add_f hf hg, h'.add_f hf hg]; abel
  smul c _ hf := by simp only [Pi.add_apply, h.smul c hf, h'.smul c hf, mul_add]
  central k _ hf := by simp only [Pi.add_apply, h.central k hf, h'.central k hf]
  real hf := by simp only [Pi.add_apply, h.real hf, h'.real hf, map_add]
  inv hf := by simp only [Pi.add_apply, h.inv hf, h'.inv hf]
  bounded hk _ hf hs := by
    rw [Pi.add_apply, Pi.add_apply, mul_add]
    exact (norm_add_le ..).trans (add_le_add (h.bounded hk hf hs) (h'.bounded hk hf hs))

lemma EvenDist.limit [IsMatrixLie G] {M : ℕ → Functional G} (h : ∀ n, EvenDist (M n) C)
    (l : Filter ℕ) [l.NeBot]
    (t : ∀ ⦃f⦄, IsGroupTest f → Tendsto (fun n => M n f) l (𝓝 (L f))) :
    EvenDist L C where
  add_f hf hg := tendsto_nhds_unique_of_eventuallyEq (t (hf.add hg)) ((t hf).add (t hg))
    (.of_forall (fun n => (h n).add_f hf hg))
  smul c _ hf := tendsto_nhds_unique_of_eventuallyEq (t (hf.const_smul c)) ((t hf).const_mul c)
    (.of_forall (fun n => (h n).smul c hf))
  central k _ hf := tendsto_nhds_unique_of_eventuallyEq (t (hf.comp_conj k)) (t hf)
    (.of_forall (fun n => (h n).central k hf))
  real hf := tendsto_nhds_unique_of_eventuallyEq (t hf.conj) (t hf).star
    (.of_forall (fun n => (h n).real hf))
  inv hf := tendsto_nhds_unique_of_eventuallyEq (t hf.comp_inv) (t hf)
    (.of_forall (fun n => (h n).inv hf))
  bounded hk _ hf hs := le_of_tendsto' (t hf).norm (fun n => (h n).bounded hk hf hs)

variable [MeasurableSpace G] {μ μ' : Measure G} {a : G → ℝ}

/- Such a distribution plus a decomposition on even tests vanishing at 1
into a measure (required moment condition) and another functional (eventually
zero or diffusion). -/
structure Piece (a : G → ℝ) (L : Functional G) (μ : Measure G) (D : Functional G) : Prop where
  even : ∃ C, EvenDist L C
  moment {K} : IsCompact K → IntegrableOn a K μ
  zero : μ {1} = 0
  central : IsCentralMeasure μ
  inv : mapOrZero (·⁻¹) μ = μ
  decomp {f} : IsGroupTest f → (∀ g, f g⁻¹ = f g) → f 1 = 0 →
    Integrable f μ ∧ L f = (∫ g, f g ∂μ) + D f

def sym (μ : Measure G) := μ + mapOrZero (·⁻¹) μ

variable [IsMatrixLie G] [BorelSpace G]

lemma sym_eq_add_map (μ : Measure G) : sym μ = μ + μ.map (·⁻¹) := by
  rw [sym, mapOrZero_eq_map measurable_inv.aemeasurable]

lemma central_add (h : IsCentralMeasure μ) (h' : IsCentralMeasure μ') :
    IsCentralMeasure (μ + μ') := by
  rw [isCentralMeasure_iff] at h h' ⊢
  intro k
  rw [Measure.map_add _ _ (by fun_prop), h, h']

lemma central_sym (h : IsCentralMeasure μ) : IsCentralMeasure (sym μ) := by
  rw [sym_eq_add_map]
  apply central_add h
  rw [isCentralMeasure_iff] at h ⊢
  intro k
  conv => rhs; rw [← h k]
  rw [Measure.map_map (by fun_prop) measurable_inv,
    Measure.map_map measurable_inv (by fun_prop)]
  simp [Function.comp_def, mul_assoc]

lemma inv_sym (μ : Measure G) : (sym μ).map (·⁻¹) = sym μ := by
  rw [sym_eq_add_map, Measure.map_add _ _ measurable_inv, Measure.map_map measurable_inv measurable_inv]
  simpa [Function.comp_def] using add_comm (μ.map (·⁻¹)) μ

lemma zero_sym (h : μ {1} = 0) : sym μ {1} = 0 := by
  rw [sym_eq_add_map, Measure.add_apply, Measure.map_apply measurable_inv (measurableSet_singleton _)]
  simp [h]

lemma sym_add (μ μ' : Measure G) : sym (μ + μ') = sym μ + sym μ' := by
  simp only [sym_eq_add_map, Measure.map_add _ _ measurable_inv]; abel

lemma Piece.add (h : Piece a L μ D) (h' : Piece a L' μ' D') :
    Piece a (L + L') (μ + μ') (D + D') where
  even := by obtain ⟨_, x⟩ := h.even; obtain ⟨_, y⟩ := h'.even; exact ⟨_, x.add y⟩
  moment hk := (h.moment hk).add_measure (h'.moment hk)
  zero := by rw [Measure.add_apply, h.zero, h'.zero, add_zero]
  central := central_add h.central h'.central
  inv := by
    rw [mapOrZero_eq_map measurable_inv.aemeasurable, Measure.map_add _ _ measurable_inv,
      (mapOrZero_eq_self_iff.mp h.inv).2, (mapOrZero_eq_self_iff.mp h'.inv).2]
  decomp hf i z := by
    obtain ⟨i₁, e₁⟩ := h.decomp hf i z
    obtain ⟨i₂, e₂⟩ := h'.decomp hf i z
    refine ⟨i₁.add_measure i₂, ?_⟩
    rw [integral_add_measure i₁ i₂, Pi.add_apply, Pi.add_apply, e₁, e₂]; abel

end

/-! Pieces: locally finite measure as ordinary integration;
measure with gauge moment as compensated integration. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Ordinary symmetrized part with scalar counterterm. -/
def ord (π : Measure G) (r : ℝ) : Functional G :=
  fun f => (∫ g, f g ∂sym π) - r * f 1

/-- Compensated part. -/
def reg (μ : Measure G) : Functional G := fun f => ∫ g, second f g ∂μ

variable [IsMatrixLie G] [BorelSpace G] {a : G → ℝ} {π μ : Measure G}

private lemma compact_sym (π : Measure G) [IsFiniteMeasureOnCompacts π] :
    IsFiniteMeasureOnCompacts (sym π) := by
  constructor
  intro K hk
  rw [sym_eq_add_map, Measure.add_apply, Measure.map_apply measurable_inv hk.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨hk.measure_lt_top, ((Homeomorph.inv G).isCompact_preimage.mpr
    hk).measure_lt_top⟩

private lemma tint [IsFiniteMeasureOnCompacts μ] {f} (hf : IsGroupTest f) :
    Integrable (f : G → ℂ) μ :=
  hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport

lemma ord_eq [IsFiniteMeasureOnCompacts π] (r : ℝ) {f} (hf : IsGroupTest f) :
    ord π r f = (∫ g, f g + f g⁻¹ ∂π) - r * f 1 := by
  have i : Integrable f (π.map (·⁻¹)) :=
    (integrable_map_measure hf.continuous.aestronglyMeasurable measurable_inv.aemeasurable).mpr
      (tint hf.comp_inv)
  rw [ord, sym_eq_add_map, integral_add_measure (tint hf) i,
    integral_map measurable_inv.aemeasurable i.1, integral_add (tint hf) (tint hf.comp_inv)]

lemma ord_piece (ha : Gauge a) (r : ℝ) [IsFiniteMeasureOnCompacts π]
    (hc : IsCentralMeasure π) (hz : π {1} = 0) :
    Piece a (ord π r) (sym π) 0 := by
  have := compact_sym π
  refine ⟨⟨fun K => (sym π).real K + ‖(r : ℂ)‖, ?_⟩,
    fun hk => ha.continuous.continuousOn.integrableOn_compact hk,
    zero_sym hz, central_sym hc, mapOrZero_eq_self_iff.mpr
      ⟨measurable_inv.aemeasurable, inv_sym _⟩, fun hf _ z => ⟨tint hf, by simp [ord, z]⟩⟩
  constructor
  · intro f g hf hg
    simp only [ord, Pi.add_apply, integral_add (tint hf) (tint hg)]
    ring
  · intro c f hf
    simp only [ord, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  · intro k f hf
    simp only [ord, mul_one, mul_inv_cancel]
    conv => rhs; rw [← (central_sym hc).map_eq k]
    rw [integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
  · intros; simp [ord, integral_conj]
  · intro f hf
    simp only [ord, inv_one]
    conv => rhs; rw [← inv_sym π]
    rw [integral_map measurable_inv.aemeasurable hf.continuous.aestronglyMeasurable]
  · intro K hk f hf hs
    have b := norm_le_smoothNorm (hf.smooth.isC 2) hf.hasCompactSupport
    rw [mul_add]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun g hg => not_not.mp (mt (@hs g) hg))]
      exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun g _ => b g)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)

omit [MeasurableSpace G] [BorelSpace G] in
lemma second_continuous {f} (hf : IsGroupTest f) :
    Continuous (second (G := G) f) :=
  (hf.continuous.add (hf.continuous.comp continuous_inv)).sub continuous_const

/- Compensated integration against a central measure having gauge moment.
Uniform bound from gauge moment bound allows taking slice limit. -/
lemma even_reg (ha : Gauge a) (B : ℝ) :
    ∃ C, ∀ μ, IsCentralMeasure μ → Integrable a μ → (∫ g, a g ∂μ) ≤ B →
      EvenDist (reg μ) C := by
  obtain ⟨D, d, b⟩ := ha.bound
  refine ⟨fun _ => D * B, ?_⟩
  intro μ hc hi hb
  constructor
  · intro f g hf hg
    rw [reg, reg, reg, ← integral_add (ha.integrable_second hi hf) (ha.integrable_second hi hg)]
    simp only [second, Pi.add_apply]
    congr 1
    ext; ring
  · intro c f hf
    rw [reg, reg, ← integral_const_mul]
    congr 1
    funext x
    simp only [second, Pi.smul_apply, smul_eq_mul]
    ring
  · intro k f hf
    rw [reg, reg]
    conv => rhs; rw [← hc.map_eq k]
    rw [integral_map (by fun_prop) (second_continuous hf).aestronglyMeasurable]
    simp [second, mul_assoc]
  · intros
    rw [reg, reg, ← integral_conj]
    simp [second, map_ofNat]
  · intros
    simp [reg, second, add_comm]
  · intro K _ f hf _
    calc
      _ ≤ ∫ g, smoothNorm 2 f * (D * a g) ∂μ :=
        norm_integral_le_of_norm_le ((hi.const_mul _).const_mul _) (.of_forall (b hf))
      _ ≤ _ := by
        rw [integral_const_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb d)
          (smoothNorm_nonneg _ _)

/- Complete decomposition given distributional properties of regular plus
a correction; handy for the diffusion correction, where we get distributional
properties by passing to limit. -/
lemma reg_piece_add {D : Functional G} (ha : Gauge a)
    (hc : IsCentralMeasure μ) (hi : Integrable a μ) (hz : μ {1} = 0)
    (he : ∃ C, EvenDist (reg μ + D) C) :
    Piece a (reg μ + D) (sym μ) D := by
  refine ⟨he, ?_, zero_sym hz, central_sym hc, mapOrZero_eq_self_iff.mpr
      ⟨measurable_inv.aemeasurable, inv_sym _⟩, ?_⟩
  · intro K _
    have j : Integrable a (μ.map (·⁻¹)) := by
      rw [integrable_map_measure ha.continuous.aestronglyMeasurable measurable_inv.aemeasurable]
      simpa only [Function.comp_def, ha.inv]
    rw [sym_eq_add_map]
    exact (hi.add_measure j).integrableOn
  · intro f hf e z
    have b (g) : second f g = f g + f g := by simp [second, e, z]
    have i : Integrable f μ :=
      (ha.integrable_second hi hf).mono hf.continuous.aestronglyMeasurable
        (.of_forall fun g => by rw [b, ← two_mul, norm_mul]; norm_num; linarith [norm_nonneg (f g)])
    have j : Integrable f (μ.map (·⁻¹)) := by
      rw [integrable_map_measure hf.continuous.aestronglyMeasurable measurable_inv.aemeasurable]
      simpa only [Function.comp_def, e]
    rw [sym_eq_add_map]
    refine ⟨i.add_measure j, ?_⟩
    rw [Pi.add_apply, reg, integral_add_measure i j,
      integral_map measurable_inv.aemeasurable j.1]
    simp_rw [e, b]
    rw [integral_add i i]

lemma reg_piece (ha : Gauge a) (hc : IsCentralMeasure μ) (hi : Integrable a μ)
    (hz : μ {1} = 0) : Piece a (reg μ) (sym μ) 0 := by
  obtain ⟨C, e⟩ := even_reg ha (∫ g, a g ∂μ)
  rw [← add_zero (reg μ)]
  exact reg_piece_add ha hc hi hz ⟨C, by simpa using e μ hc hi le_rfl⟩

end

/-! Make a wave form from its approximating measures. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

variable {a : G → ℝ}

def onSlice (τ : Measure G) : Measure (TimeGroup G) := τ.map (fun g => (1, g))

private lemma central_slice {τ : Measure G} (hc : IsCentralMeasure τ) :
    IsCentralMeasure (onSlice τ) := by
  rw [isCentralMeasure_iff]
  intro k
  rw [onSlice]
  conv => rhs; rw [← hc.map_eq k.2]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext g
  ext <;> simp

private lemma zero_slice {τ : Measure G} (hz : τ {1} = 0) : onSlice τ {1} = 0 := by
  rw [onSlice, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  simpa [Prod.one_eq_mk, preimage]

private lemma int_slice (ha : Gauge a) {τ : Measure G} (hi : Integrable a τ) :
    Integrable (extend a) (onSlice τ) := by
  rw [onSlice, integrable_map_measure ha.extend.continuous.aestronglyMeasurable (by fun_prop)]
  simpa [Function.comp_def, extend]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma test_slice {f} (hf : IsGroupTest (f : TimeGroup G → ℂ)) :
    IsGroupTest (fun g => f (1, g)) := by
  let i := ContinuousMonoidHom.inr (Multiplicative ℝ) G
  exact hf.comp_hom i (i.continuous.isProperMap)

private lemma reg_slice {f} (hf : IsGroupTest (f : TimeGroup G → ℂ)) (τ : Measure G) :
    reg (onSlice τ) f = reg τ (fun g => f (1, g)) := by
  rw [reg, onSlice, integral_map (by fun_prop)
    (second_continuous hf).aestronglyMeasurable]
  simp [reg, second, Prod.one_eq_mk]

private lemma form (ha : Gauge a) (W : LieWave G)
    (h : Piece (extend a) W.L W.Ω W.diff) : IsWaveForm W := by
  obtain ⟨_, e⟩ := h.even
  exact ⟨e.dist, e.real, e.inv, ha.extend.finite (fun _ hk => h.moment hk) h.zero,
    ha.extend.integrable_log (fun _ hk => h.moment hk),
    h.central, h.inv, h.decomp⟩

/- Given positive-time measures π (ordinary) and μ (compensated) and compact
approximating measures σ, make a wave form. `Gauge.slice` gives the jumps/diffusion
on the slice and a functional expressed as limit. Even real central distribution
properties of this piece by passing to limit; then add the three pieces. The conclusion
retains just the jump measure and limit formula for identification. -/
lemma maker (ha : Gauge a) (U : Ultrafilter ℕ) (r : ℝ)
    (π : Measure (TimeGroup G)) [IsFiniteMeasureOnCompacts π] (pc : IsCentralMeasure π)
    (pz : π {1} = 0)
    (μ : Measure (TimeGroup G)) (mc : IsCentralMeasure μ) (mi : Integrable (extend a) μ)
    (mz : μ {1} = 0)
    (σ : ℕ → Measure G) (si : ∀ n, Integrable a (σ n)) (sc : ∀ n, IsCentralMeasure (σ n))
    (B : ℝ) (sb : ∀ n, (∫ g, a g ∂σ n) ≤ B) :
    ∃ (W : LieWave G) (τ : Measure G), IsWaveForm W ∧
      W.Ω = sym (π + μ + onSlice τ) ∧
      ∀ f, IsGroupTest f → Tendsto
        (fun n => ord π r f + reg μ f + reg (σ n) (fun g => f (1, g)))
        (U : Filter ℕ) (𝓝 (W.L f)) := by
  obtain ⟨τ, m, X, tc, tz, ti, t⟩ := ha.slice si sc B sb U
  let D : Functional (TimeGroup G) := fun f => ∑ i, quad (fun g => f (1, g)) 1 (X i)
  let L := reg (onSlice τ) + D
  have lim (f) (hf : IsGroupTest f) :
      Tendsto (fun n => reg (σ n) (fun g => f (1, g))) (U : Filter ℕ) (𝓝 (L f)) := by
    rw [show L f = reg (onSlice τ) f + D f from rfl, reg_slice hf]
    exact t _ (test_slice hf)
  obtain ⟨C, e⟩ := even_reg ha.extend B
  have es (n) : EvenDist (reg (onSlice (σ n))) C := by
    apply e _ (central_slice (sc n)) (int_slice ha (si n))
    rw [onSlice, integral_map (by fun_prop) ha.extend.continuous.aestronglyMeasurable]
    simpa [extend] using sb n
  have el : EvenDist L C := EvenDist.limit es (U : Filter ℕ)
    (fun f hf => by simp_rw [reg_slice hf]; exact lim f hf)
  refine ⟨⟨ord π r + reg μ + L, sym π + sym μ + sym (onSlice τ), m, X⟩, τ,
    form ha _ ?_, by rw [sym_add, sym_add], fun f hf => tendsto_const_nhds.add (lim f hf)⟩
  have p := ((ord_piece ha.extend r pc pz).add (reg_piece ha.extend mc mi mz)).add
    (reg_piece_add ha.extend (central_slice tc) (int_slice ha ti) (zero_slice tz)
      (D := D) ⟨C, el⟩)
  rw [zero_add, zero_add] at p
  exact p

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
