module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral.Spec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Normed.Module.WeakDual
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Hellinger affinity and regularity from a lifetime-cost bound

We use the variational characterization of affinity: test the two
measures against positive reciprocal weights, and take the infimum of
half the sum of the integrals. One gets the usual formula (integral of
the product of the square roots) by approximating the optimizer unless
already realized by a bounded test with bounded reciprocal.

* Upper semicontinuity for weak limits; data processing.
* A quadratic approach to 1 at small times for the remaining-lifetime
  affinity forces absolute continuity on finite lifetimes and an
  $H^1$ square root density for that part. As in the manuscript, this
  comes down to the $L^2$ difference quotient estimate. We use
  Lebesgue differentiation to express the conclusion directly in
  terms of a locally absolutely continuous representative.
* Sharp Dirichlet bound when supported in an interval; properties
  of the sine profile realizing equality.

More detail for `root` below (under the lower bound on remaining-lifetime affinity):
* Uncapping lifetime shifts at zero costs nothing since the initial
  law misses zero. In the capped test, set the test high at zero
  (`compare`, `root`). Also remove the atom at infinity. We get
  `Bound` on the affinity after ordinary translation.
* This implies absolute continuity: any null set is missed by almost
  all translates (Fubini); a binary test then bounds its mass by
  something that tends to zero with the shift (`Bound.ac`).
* `affinity_density` now gives the $L^2$ difference quotient estimate
  for the square root (`Bound.translation`).
* Take a weak limit; testing against interval indicators and using
  Lebesgue differentiation at endpoints recovers the square root
  as an indefinite integral (`primitive`).
-/

noncomputable section
open Filter MeasureTheory Set
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open scoped ENNReal InnerProductSpace Real Topology
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

namespace Test

public instance : Nonempty (Test X) :=
  ⟨⟨fun _ => 1, measurable_const, 1, 1, one_pos, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩

variable (b : Test X)

public lemma pos (x : X) : 0 < b.f x :=
  let ⟨_, _, hr, _, h⟩ := b.bounds
  hr.trans_le (h x).1

public lemma integrable (μ : Measure X) [IsFiniteMeasure μ] : Integrable b.f μ := by
  obtain ⟨_, _, _, _, h⟩ := b.bounds
  exact .of_bound b.meas.aestronglyMeasurable _
    (.of_forall fun x => (Real.norm_of_nonneg (b.pos x).le).trans_le (h x).2)

@[expose] public def reciprocal : Test X where
  f x := (b.f x)⁻¹
  meas := b.meas.inv
  bounds := by
    obtain ⟨r, R, hr, hR, h⟩ := b.bounds
    exact ⟨R⁻¹, r⁻¹, inv_pos.mpr (hr.trans_le hR), inv_anti₀ hr hR,
      fun x => ⟨inv_anti₀ (b.pos x) (h x).2, inv_anti₀ hr (h x).1⟩⟩

lemma cost_nonneg (μ ν : Measure X) : 0 ≤ b.cost μ ν :=
  div_nonneg (add_nonneg (integral_nonneg fun x => (b.pos x).le)
    (integral_nonneg fun x => (b.reciprocal.pos x).le)) zero_le_two

variable [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  [CompactSpace X] [BorelSpace X]

lemma approx_ae (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ g : ℕ → C(X, ℝ), ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (b.f x)) := by
  have hf : MemLp b.f 1 μ := memLp_one_iff_integrable.mpr (b.integrable μ)
  obtain ⟨w, hw, h⟩ := mem_closure_iff_seq_limit.mp
    (ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top (hf.toLp _))
  choose g hg using hw
  obtain ⟨k, -, ht⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hae (n) : (w n : X → ℝ) =ᵐ[μ] g n := hg n ▸ ContinuousMap.coeFn_toLp μ (g n)
  refine ⟨fun n => g (k n), ?_⟩
  filter_upwards [ht, ae_all_iff.mpr hae, hf.coeFn_toLp] with x ht hae h
  exact h ▸ ht.congr (fun _ => hae _)

lemma approx (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ c : ℕ → Test X, (∀ n, Continuous (c n).f) ∧
      Tendsto (fun n => (c n).cost μ ν) atTop (𝓝 (b.cost μ ν)) := by
  obtain ⟨r, R, hr, hR, h⟩ := b.bounds
  obtain ⟨g, hg⟩ := b.approx_ae (μ + ν)
  let f n x := min (max (g n x) r) R
  have hf n : Continuous (f n) := ((g n).continuous.max continuous_const).min continuous_const
  have hb n x : f n x ∈ Icc r R := ⟨le_min (le_max_right ..) hR, min_le_right ..⟩
  let c n : Test X := ⟨f n, (hf n).measurable, r, R, hr, hR, hb n⟩
  have hlim := ae_add_measure_iff.mp <| hg.mono fun x hx => show
      Tendsto (fun n => (c n).f x) atTop (𝓝 (b.f x)) by
    rw [← min_eq_left (h x).2, ← max_eq_left (h x).1]
    exact (hx.max tendsto_const_nhds).min tendsto_const_nhds
  refine ⟨c, hf, Tendsto.div_const (Tendsto.add ?_ ?_) _⟩
  · exact tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => (c n).meas.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => (Real.norm_of_nonneg ((c n).pos x).le).trans_le (hb n x).2)
      hlim.1
  · exact tendsto_integral_of_dominated_convergence (fun _ => r⁻¹)
      (fun n => (c n).reciprocal.meas.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => (Real.norm_of_nonneg ((c n).reciprocal.pos x).le).trans_le
        (inv_anti₀ hr (hb n x).1))
      (hlim.2.mono fun x hx => hx.inv₀ (b.pos x).ne')

end Test

public lemma affinity_le (μ ν : Measure X) (b : Test X) : affinity μ ν ≤ b.cost μ ν :=
  ciInf_le ⟨0, forall_mem_range.mpr fun c => c.cost_nonneg μ ν⟩ b

public lemma affinity_map (μ ν : Measure X) {f : X → Y} (hf : Measurable f) :
    affinity μ ν ≤ affinity (μ.map f) (ν.map f) := by
  refine le_ciInf fun b => ?_
  obtain ⟨_, _, hr, hR, h⟩ := b.bounds
  unfold Test.cost
  rw [integral_map hf.aemeasurable b.meas.aestronglyMeasurable,
      integral_map (f := fun x => (b.f x)⁻¹) hf.aemeasurable b.meas.inv.aestronglyMeasurable]
  exact affinity_le μ ν ⟨b.f ∘ f, b.meas.comp hf, _, _, hr, hR, fun x => h (f x)⟩

public lemma limsup_le_affinity [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [BorelSpace X] {ι : Type} {l : Filter ι} [l.NeBot]
    {u v : ι → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 ν)) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ affinity (u i).toMeasure (v i)) :
    limsup a l ≤ affinity μ.toMeasure ν := by
  refine le_ciInf fun b => ?_
  obtain ⟨c, hc, ht⟩ := b.approx μ ν
  refine ge_of_tendsto' ht fun n => ?_
  have hp : Tendsto (fun i => (c n).cost (u i) (v i)) l (𝓝 ((c n).cost μ ν)) :=
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu (.mkOfCompact ⟨_, hc n⟩)).add
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv
        (.mkOfCompact ⟨_, (hc n).inv₀ fun _ => ((c n).pos _).ne'⟩))).div_const 2
  exact (limsup_le_limsup (.of_forall fun i => (h i).trans (affinity_le _ _ (c n)))
    (l.isCoboundedUnder_le_of_le ha) hp.isBoundedUnder_le).trans_eq hp.limsup_eq

/-! ## Integral formula -/

lemma Test.mul {ρ : Measure X} (b : Test X) {f : X → ℝ} (hf : Integrable f ρ) :
    Integrable (fun x => f x * b.f x) ρ := by
  obtain ⟨_, _, _, _, h⟩ := b.bounds
  exact hf.mul_bdd b.meas.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_of_nonneg (b.pos x).le).trans_le (h x).2)

def ratio (ε u v : ℝ) : ℝ := if v ≤ ε * u then ε else if u ≤ ε * v then ε⁻¹ else v / u

lemma ratio_aux {ε u v : ℝ} (hε : ε ∈ Ioo 0 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let r := ratio ε u v
    r ∈ Icc ε ε⁻¹ ∧ ((u ^ 2 * r + v ^ 2 * r⁻¹) / 2 ≤ u * v + (u ^ 2 + v ^ 2) * ε) := by
  have he := hε.1
  have he' : ε ≤ ε⁻¹ := by est [he, hε.2]
  have hp : ratio ε u v ∈ Icc ε ε⁻¹ ∧
      u * ratio ε u v ≤ v + u * ε ∧ v * (ratio ε u v)⁻¹ ≤ u + v * ε := by
    unfold ratio
    split
    · next h => exact ⟨⟨le_rfl, he'⟩, by est [hv], by est [h, he, hv]⟩
    split
    · next h => exact ⟨⟨he', le_rfl⟩, by est [h, he, hu], by est [hu]⟩
    · next h₁ h₂ =>
        have up : 0 < u := by est [h₂, he, hv]
        have vp : 0 < v := by est [h₁, he, hu]
        exact ⟨⟨by est [h₁, up], by est [h₂, he, up]⟩,
          by est [up, he], by est [vp, he]⟩
  refine ⟨hp.1, ?_⟩
  est [mul_le_mul_of_nonneg_left hp.2.1 hu, mul_le_mul_of_nonneg_left hp.2.2 hv, he]

public lemma integral_squareDensity {ρ : Measure X} {g : X → ℝ}
    (hg : Measurable g) (f : X → ℝ) :
    ∫ x, f x ∂ρ.withDensity (fun x => ENNReal.ofReal (g x ^ 2)) =
      ∫ x, g x ^ 2 * f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hg.pow_const 2).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- Integral formula for measures given by densities against a common base. -/
public lemma affinity_density {ρ : Measure X} {g h : X → ℝ}
    (gm : Measurable g) (gp : ∀ x, 0 ≤ g x) (hg : MemLp g 2 ρ)
    (hm : Measurable h) (hp : ∀ x, 0 ≤ h x) (hh : MemLp h 2 ρ) :
    affinity (ρ.withDensity fun x => ENNReal.ofReal (g x ^ 2))
      (ρ.withDensity fun x => ENNReal.ofReal (h x ^ 2)) = ∫ x, g x * h x ∂ρ := by
  have gh : Integrable (fun x => g x * h x) ρ := hg.integrable_mul hh
  let μ := ρ.withDensity fun x => ENNReal.ofReal (g x ^ 2)
  let ν := ρ.withDensity fun x => ENNReal.ofReal (h x ^ 2)
  let C (b : Test X) (x) := (g x ^ 2 * b.f x + h x ^ 2 * b.reciprocal.f x) / 2
  have hc (b) : Integrable (C b) ρ :=
    ((b.mul hg.integrable_sq).add (b.reciprocal.mul hh.integrable_sq)).div_const 2
  have eq (b : Test X) : b.cost μ ν = ∫ x, C b x ∂ρ := by
    unfold Test.cost C μ ν
    rw [integral_squareDensity gm, integral_squareDensity hm, integral_div,
      integral_add (b.mul hg.integrable_sq) (b.reciprocal.mul hh.integrable_sq)]
    rfl
  change affinity μ ν = _
  refine le_antisymm ?_ (le_ciInf fun b => ?_)
  · let p x := g x ^ 2 + h x ^ 2
    have hp' : Integrable p ρ := hg.integrable_sq.add hh.integrable_sq
    obtain ⟨δ, -, hδ, ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from one_pos)
    have ht' := (ht.const_mul (∫ x, p x ∂ρ)).const_add (∫ x, g x * h x ∂ρ)
    rw [mul_zero, add_zero] at ht'
    refine ge_of_tendsto' ht' fun n => ?_
    have hr x := ratio_aux (hδ n) (gp x) (hp x)
    let b : Test X := {
      f := fun x => ratio (δ n) (g x) (h x)
      meas := Measurable.ite (measurableSet_le hm (measurable_const.mul gm)) measurable_const
        (Measurable.ite (measurableSet_le gm (measurable_const.mul hm)) measurable_const
          (hm.div gm))
      bounds := ⟨_, _, (hδ n).1, by est [(hδ n).1, (hδ n).2], fun x => (hr x).1⟩
    }
    refine (affinity_le μ ν b).trans ?_
    rw [eq, ← integral_mul_const, ← integral_add gh (hp'.mul_const _)]
    exact integral_mono (hc b) (gh.add (hp'.mul_const _)) fun x => (hr x).2
  · rw [eq]
    refine integral_mono gh (hc b) fun x => ?_
    change g x * h x ≤ (g x ^ 2 * b.f x + h x ^ 2 * (b.f x)⁻¹) / 2
    est [b.pos x, sq_nonneg (g x * b.f x - h x)]

lemma affinity_missing {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s} (hs : MeasurableSet s) (hν : ν s = 0) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    affinity μ ν ≤ (μ.real s * r + μ.real sᶜ * R + ν.real univ * R⁻¹) / 2 := by
  classical
  let b : Test X := {
    f := s.piecewise (fun _ => r) (fun _ => R)
    meas := measurable_const.piecewise hs measurable_const
    bounds := ⟨r, R, hr, hR, fun x => by
      by_cases hx : x ∈ s
      · rw [piecewise_eq_of_mem _ _ _ hx]
        exact ⟨le_rfl, hR⟩
      rw [piecewise_eq_of_notMem _ _ _ hx]
      exact ⟨hR, le_rfl⟩⟩
  }
  refine (affinity_le μ ν b).trans_eq ?_
  have hae : ∀ᵐ x ∂ν, x ∉ s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hν
  have hae' : ∀ᵐ x ∂ν, (b.f x)⁻¹ = R⁻¹ :=
    hae.mono fun _ hx => congrArg _ (piecewise_eq_of_notMem _ (fun _ => r) (fun _ => R) hx)
  unfold Test.cost
  rw [integral_congr_ae hae', integral_const]
  unfold b
  rw [integral_piecewise hs (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const]
  rfl

public lemma affinity_le_zero {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s} (hs : MeasurableSet s) (hμ : μ sᶜ = 0) (hν : ν s = 0) :
    affinity μ ν ≤ 0 := by
  obtain ⟨δ, -, h, ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from one_pos)
  have hμ' := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hμ
  refine ge_of_tendsto' ht fun n => ?_
  obtain ⟨hp, hq⟩ := h n
  refine (affinity_missing hs hν hp (show δ n ≤ (δ n)⁻¹ by est [hp, hq])).trans ?_
  est [hμ', measureReal_add_measureReal_compl (μ := μ) hs,
    probReal_univ (μ := μ), probReal_univ (μ := ν)]

def shift (μ : Measure ℝ) (t : ℝ) : Measure ℝ := μ.map (· - t)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] (t) : IsFiniteMeasure (shift μ t) :=
  Measure.isFiniteMeasure_map μ _

lemma shift_mass (μ : Measure ℝ) (t : ℝ) :
    (shift μ t).real univ = μ.real univ := by
  rw [shift, measureReal_def, Measure.map_apply _ MeasurableSet.univ]
  rfl
  exact measurable_id.sub_const t

/-- Lifetime-affinity bound after removing the atom at infinity and
restoring the full (untruncated) shift. -/
def Bound (μ : Measure ℝ) (d : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → μ.real univ - (d * t) ^ 2 / 2 ≤ affinity μ (shift μ t)

lemma Bound.ac {μ : Measure ℝ} [IsFiniteMeasure μ] {d} (h : Bound μ d) :
    μ ≪ volume := by
  refine .mk fun s hs hz => ?_
  have hae : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, x - t ∉ s :=
    (Measure.ae_ae_comm (p := fun t x => x - t ∉ s)
      (hs.compl.preimage (measurable_snd.sub measurable_fst))).mpr
      (.of_forall fun x => (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.mp hz))
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm ?_ measureReal_nonneg)
  by_contra! hp
  let U : Set ℝ := {t | 2 * (d * t) ^ 2 < μ.real s}
  have hU : IsOpen U :=
    isOpen_lt (continuous_const.mul ((continuous_const.mul continuous_id').pow 2)) continuous_const
  have hn : U ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (by simpa [U]))
  obtain ⟨t, ⟨ht, ht'⟩, hae⟩ := (Measure.dense_of_ae hae).inter_open_nonempty (U ∩ Ioi 0)
    (hU.inter isOpen_Ioi) (nonempty_of_mem (inter_mem hn self_mem_nhdsWithin))
  have h0 : shift μ t s = 0 := by
    rw [shift, Measure.map_apply _ hs]
    · exact measure_eq_zero_iff_ae_notMem.mpr hae
    · exact measurable_id.sub_const t
  change 2 * (d * t) ^ 2 < μ.real s at ht
  est [affinity_missing (μ := μ) hs h0 (by norm_num : (0:ℝ) < 1 / 2)
    (show (1:ℝ) / 2 ≤ 1 by norm_num),
    h t ht', ht, shift_mass μ t, measureReal_add_measureReal_compl (μ := μ) hs]

/-- Square root density from absolute continuity. -/
public lemma exists_squareDensity {μ ρ : Measure X} [IsFiniteMeasure μ] [SigmaFinite ρ]
    (h : μ ≪ ρ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ MemLp g 2 ρ ∧
      μ = ρ.withDensity (fun x => ENNReal.ofReal (g x ^ 2)) := by
  let g x := √((μ.rnDeriv ρ x).toReal)
  have gm : Measurable g := (μ.measurable_rnDeriv ρ).ennreal_toReal.sqrt
  have gs x : g x ^ 2 = (μ.rnDeriv ρ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨g, gm, fun x => Real.sqrt_nonneg _, ?_, (μ.withDensity_rnDeriv_eq ρ h).symm.trans ?_⟩
  · rw [memLp_two_iff_integrable_sq gm.aestronglyMeasurable]
    simp only [gs]
    exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ _))
  · refine withDensity_congr_ae ((μ.rnDeriv_lt_top ρ).mono fun x hx => ?_)
    simp only [gs, ENNReal.ofReal_toReal hx.ne]


lemma Bound.translation {μ : Measure ℝ} {d} (h : Bound μ d) {g : ℝ → ℝ}
    (gm : Measurable g) (gp : ∀ x, 0 ≤ g x) (hg : MemLp g 2)
    (eq : μ = volume.withDensity (fun x => ENNReal.ofReal (g x ^ 2)))
    (t : ℝ) (ht : 0 < t) :
    ∫ x, (g (x + t) - g x) ^ 2 ≤ (d * t) ^ 2 := by
  let u x := g (x + t)
  have um : Measurable u := gm.comp (measurable_id.add_const t)
  have hu : MemLp u 2 := hg.comp_measurePreserving (measurePreserving_add_right _ t)
  have es : shift μ t = volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)) := by
    have hs := measurePreserving_sub_right volume t
    ext s hm
    rw [shift, Measure.map_apply hs.measurable hm, eq, withDensity_apply _ (hs.measurable hm),
      withDensity_apply _ hm,
      ← hs.setLIntegral_comp_preimage hm (um.pow_const 2).ennreal_ofReal]
    simp only [u, sub_add_cancel]
  have e : ∫ x, g x ^ 2 = μ.real univ := by
    simpa only [← eq, integral_const, smul_eq_mul, mul_one] using
      (integral_squareDensity (ρ := volume) gm (fun _ => 1)).symm
  have hb := h t ht
  rw [es, eq, affinity_density gm gp hg um (fun _ => gp _) hu, ← eq] at hb
  have e' : ∫ x, u x ^ 2 = μ.real univ := (integral_add_right_eq_self (fun x => g x ^ 2) t).trans e
  have p x : (g (x + t) - g x) ^ 2 = (g x) ^ 2 + (u x) ^ 2 - 2 * (g x * u x) := by dsimp [u]; ring
  simp only [p]
  have hz : Integrable (fun x => g x * u x) := hg.integrable_mul hu
  have hp : Integrable (fun x => g x ^ 2 + u x ^ 2) := hg.integrable_sq.add hu.integrable_sq
  rw [integral_sub hp (hz.const_mul 2),
    integral_add hg.integrable_sq hu.integrable_sq, e, e', integral_const_mul]
  est [hb]

/-! ## Weak limit of the difference quotients -/

lemma weak {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {l : Ultrafilter ι} {f : ι → H} {d : ℝ} (h : ∀ᶠ i in (l : Filter ι), ‖f i‖ ≤ d) :
    ∃ x : H, ‖x‖ ≤ d ∧
      ∀ y, Tendsto (fun i => ⟪y, f i⟫_ℝ) (l : Filter ι) (𝓝 ⟪y, x⟫_ℝ) := by
  let D := InnerProductSpace.toDual ℝ H
  let w (x) := (D x).toWeakDual
  obtain ⟨z, hz, ht⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) d).ultrafilter_le_nhds
    (l.map (fun i => w (f i))) (le_principal_iff.mpr (h.mono fun i hi =>
      mem_closedBall_zero_iff.mpr ((D.norm_map _).trans_le hi)))
  obtain ⟨x, rfl⟩ := (show Function.Surjective w from
    StrongDual.toWeakDual.surjective.comp D.surjective) z
  refine ⟨x, (D.norm_map x).symm.trans_le (mem_closedBall_zero_iff.mp hz), fun y => ?_⟩
  simp_rw [← real_inner_comm y]
  exact (WeakDual.eval_continuous y).continuousAt.tendsto.comp ht

local notation "H₂" => Lp ℝ 2 (volume : Measure ℝ)

lemma sq_norm (v : H₂) : ∫ x, (v x) ^ 2 = ‖v‖ ^ 2 := by
  simpa only [L2.inner_def, Real.inner_apply, sq] using real_inner_self_eq_norm_sq v

lemma weak_interval {ι : Type} {l : Filter ι} {f : ι → H₂} {v : H₂}
    (h : ∀ y, Tendsto (fun i => ⟪y, f i⟫_ℝ) l (𝓝 ⟪y, v⟫_ℝ)) (a b : ℝ) :
    Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, v x)) := by
  have h' (a b : ℝ) : Tendsto (fun i => ∫ x in Ioc a b, f i x) l (𝓝 (∫ x in Ioc a b, v x)) := by
    have hfin : volume (Ioc a b) ≠ ∞ := by simp
    simpa only [L2.inner_indicatorConstLp_one] using h (indicatorConstLp 2 measurableSet_Ioc hfin 1)
  exact (h' a b).sub (h' b a)

public lemma intervalIntegrable {g : ℝ → ℝ} (hg : MemLp g 2) {a b : ℝ} :
    IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr <|
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc


lemma primitive {g : ℝ → ℝ} (hg : MemLp g 2) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → ∫ x, (g (x + t) - g x) ^ 2 ≤ (d * t) ^ 2) :
    ∃ (v : H₂) (a : ℝ), ‖v‖ ≤ d ∧ ∀ᵐ x, g x = g a + ∫ y in a..x, v y := by
  let u t x := g (x + t)
  have hu (t) : MemLp (u t) 2 := hg.comp_measurePreserving (measurePreserving_add_right _ t)
  let q t x := t⁻¹ * (u t x - g x)
  have hq (t) : MemLp (q t) 2 := ((hu t).sub hg).const_mul _
  let f t := (hq t).toLp (q t)
  have hnorm (t) (ht : 0 < t) : ‖f t‖ ≤ d := by
    refine (sq_le_sq₀ (norm_nonneg _) hd).mp ?_
    have e : (fun x => f t x ^ 2) =ᵐ[volume] (fun x => q t x ^ 2) :=
      (hq t).coeFn_toLp.pow_const 2
    rw [← sq_norm, integral_congr_ae e]
    simp only [q, mul_pow, integral_const_mul]
    dsimp [u]
    est [h t ht, ht]
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have pos : ∀ᶠ t in (l : Filter ℝ), 0 < t := hl self_mem_nhdsWithin
  obtain ⟨v, hv, hw⟩ := weak (pos.mono hnorm)
  have ha := LocallyIntegrable.ae_hasDerivAt_integral (hg.locallyIntegrable (by norm_num))
  obtain ⟨a, ha₀⟩ := ha.exists
  refine ⟨v, a, hv, ha.mono fun x hx => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine tendsto_nhds_unique ?_ (weak_interval hw a x)
  refine
    ((((hx a).tendsto_slope_zero_right).sub (ha₀ a).tendsto_slope_zero_right).mono_left hl).congr
      fun t => ?_
  have e : (∫ y in a..x, f t y) = ∫ y in a..x, q t y :=
    intervalIntegral.integral_congr_ae ((hq t).coeFn_toLp.mono fun _ hx _ => hx)
  rw [e]
  dsimp [q]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegrable (hu t)) (intervalIntegrable hg)]
  dsimp [u]
  rw [intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_interval_sub_left
    (a := a) (b := x + t) (c := a + t) (intervalIntegrable hg) (intervalIntegrable hg),
    intervalIntegral.integral_same]
  ring

public lemma ac_continuous {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x =>
    let ⟨a, ha⟩ := exists_lt x
    let ⟨b, hb⟩ := exists_gt x
    (hf a b).continuousOn.continuousAt (by
      rw [uIcc_of_le (ha.trans hb).le]; exact Icc_mem_nhds ha hb)

lemma Bound.root {μ : Measure ℝ} [IsFiniteMeasure μ] {d} (h : Bound μ d) (hd : 0 ≤ d) :
    ∃ g, Root μ d g := by
  obtain ⟨g, gm, gp, hg, eq⟩ := exists_squareDensity h.ac
  obtain ⟨v, a, hv, ae⟩ := primitive hg hd (h.translation gm gp hg eq)
  let f x := g a + ∫ y in a..x, v y
  have hv' := Lp.memLp v
  have hac (l r) : AbsolutelyContinuousOnInterval f l r := by
    have fe : f = (fun _ => f l) + fun x => ∫ y in l..x, v y := funext fun x => by
      dsimp [f]
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable hv') (intervalIntegrable hv')]
    rw [fe]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((intervalIntegrable hv').absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have eqv : deriv f =ᵐ[volume] v :=
    (LocallyIntegrable.ae_hasDerivAt_integral (hv'.locallyIntegrable (by norm_num))).mono
      (fun _ hx => ((hx a).const_add _).deriv)
  refine ⟨f, eq.trans ?_, ?_, hg.ae_eq ae, hac, hv'.ae_eq eqv.symm, ?_⟩
  · exact withDensity_congr_ae ((show g =ᵐ[volume] f from ae).mono fun x hx =>
      congrArg (fun y => ENNReal.ofReal (y ^ 2)) hx)
  · have h : Dense {x | 0 ≤ f x} :=
      Measure.dense_of_ae (ae.mono fun x hx => (gp x).trans_eq hx)
    exact fun x => (isClosed_le continuous_const (ac_continuous hac)).closure_subset (h x)
  · have e : (fun x => deriv f x ^ 2) =ᵐ[volume] (fun x => v x ^ 2) := eqv.pow_const _
    rw [integral_congr_ae e, sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hv _

/-! ## Restoring the untruncated shift -/

section

public instance (τ : Measure ℝ≥0∞) [IsFiniteMeasure τ] : IsFiniteMeasure (finitePart τ) :=
  inferInstanceAs <| IsFiniteMeasure (Measure.map _ _)

variable (τ : Measure ℝ≥0∞) [IsProbabilityMeasure τ]

def pull (b : Test X) {f : Y → X} (hf : Measurable f) : Test Y where
  f := b.f ∘ f
  meas := b.meas.comp hf
  bounds :=
    let ⟨_, _, hr, hR, h⟩ := b.bounds
    ⟨_, _, hr, hR, fun x => h (f x)⟩

lemma integral_pull (b : Test X) {f : Y → X} (hf : Measurable f) (μ : Measure Y) :
    ∫ x, (pull b hf).f x ∂μ = ∫ x, b.f x ∂μ.map f :=
  (integral_map hf.aemeasurable b.meas.aestronglyMeasurable).symm

lemma compare (hτ : ∀ᵐ x ∂τ, 0 < x) (f : Test ℝ≥0∞) (g : Test ℝ) (hf : f.f ∞ = 1)
    (h : ∀ x, 0 < x → x < ∞ → f.f x ≤ g.f x.toReal) :
    (∫ x, f.f x ∂τ) - 1 ≤
      (∫ x, g.f x ∂finitePart τ) - (finitePart τ).real univ := by
  have hh : (∫ x, f.f x - 1 ∂τ) ≤ (∫ x, g.f x - 1 ∂finitePart τ) := by
    have hm : Measurable ENNReal.toReal := measurable_id.ennreal_toReal
    rw [finitePart, integral_map (f := fun x => g.f x - 1) hm.aemeasurable
      ((g.integrable _).sub (integrable_const _)).aestronglyMeasurable,
      ← integral_indicator measurableSet_Iio]
    refine integral_mono_ae ((f.integrable _).sub (integrable_const _))
      ((((pull g hm).integrable _).sub (integrable_const _)).indicator
        measurableSet_Iio) ?_
    refine hτ.mono fun x hx => ?_
    change f.f x - 1 ≤ (Iio ∞).indicator (fun y => g.f y.toReal - 1) x
    rcases lt_or_eq_of_le (le_top (a := x)) with hx' | rfl
    · rw [indicator_of_mem (show x ∈ Iio ∞ from hx')]
      exact sub_le_sub_right (h x hx hx') _
    · rw [hf, sub_self, indicator_of_notMem (show (∞:ℝ≥0∞) ∉ Iio ∞ by simp)]
  rwa [integral_sub (f.integrable _) (integrable_const _),
    integral_sub (g.integrable _) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const, smul_eq_mul, mul_one] at hh

/-- Affinity with remaining lifetime: a short-time quadratic lower bound
gives an $H^1$ square root density for finite lifetimes. -/
public lemma root (hτ : ∀ᵐ x ∂τ, 0 < x) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t, 0 < t →
      1 - (d * t) ^ 2 / 2 ≤ affinity τ (τ.map (· - ENNReal.ofReal t))) :
    ∃ g, Root (finitePart τ) d g := by
  refine Bound.root (fun t ht => le_ciInf fun g => ?_) hd
  obtain ⟨r, R, hr, hR, hg⟩ := g.bounds
  let b : Test ℝ≥0∞ := {
    f x := if x = ∞ then 1 else if x = 0 then R else g.f x.toReal
    meas := Measurable.ite (measurableSet_singleton _) measurable_const <|
      Measurable.ite (measurableSet_singleton _) measurable_const <|
        g.meas.comp measurable_id.ennreal_toReal
    bounds := by
      refine ⟨min 1 r, max 1 R, lt_min one_pos hr, (min_le_left _ _).trans (le_max_left ..), ?_⟩
      have sub := Icc_subset_Icc (min_le_right 1 r) (le_max_right 1 R)
      intro x
      split
      · exact ⟨min_le_left .., le_max_left ..⟩
      split
      · exact sub ⟨hR, le_rfl⟩
      · exact sub (hg _)
  }
  have h₁ := compare τ hτ b g (by simp [b]) (fun x hx hx' => by
    simp only [b, ite_eq_right hx'.ne, ite_eq_right hx.ne', le_refl])
  have hm : Measurable (· - ENNReal.ofReal t) := measurable_id.sub measurable_const
  have hm' : Measurable (· - t) := measurable_id.sub measurable_const
  have hle x (_ : 0 < x) (hx : x < ∞) : (b.f (x - ENNReal.ofReal t))⁻¹ ≤
      (g.f (x.toReal - t))⁻¹ := by
    refine inv_anti₀ (g.pos _) ?_
    have he : x - ENNReal.ofReal t ≠ ∞ := ((tsub_le_self).trans_lt hx).ne
    simp only [b, ite_eq_right he]
    split
    · exact (hg _).2
    · next hn =>
        have hl := (tsub_pos_iff_not_le.mp (pos_iff_ne_zero.mpr hn))
        rw [ENNReal.toReal_sub_of_le (lt_of_not_ge hl).le hx.ne,
          ENNReal.toReal_ofReal ht.le]
  have he : (b.f (∞ - ENNReal.ofReal t))⁻¹ = 1 := by
    simp [b]
  have h₂ := compare τ hτ (pull b.reciprocal hm) (pull g.reciprocal hm') he hle
  rw [integral_pull, integral_pull] at h₂
  have hc := (h t ht).trans (affinity_le _ _ b)
  dsimp only [Test.reciprocal] at h₂
  unfold Test.cost at hc
  unfold Test.cost shift
  est [h₁, h₂, hc]

end

end OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

/-!
# Sine profile and Dirichlet inequality

For a probability measure supported in an interval with $H^1$ square root,
prove the optimal derivative-energy bound and characterize equality.
Use a ground-state transform (regularized division by the sine
profile); integration by parts and Fatou give the inequality with a
remainder. Vanishing remainder forces the sine profile.

Also basic properties of the profile, used for attainment.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

variable {a L x : ℝ}

/-- Convenience form of Fatou as ε tends to zero. -/
public theorem fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℝ → X → ℝ) {g : X → ℝ} {d : ℝ}
    (hf : ∀ ε, 0 < ε → Integrable (f ε) μ ∧ 0 ≤ᵐ[μ] f ε)
    (hd : Tendsto (fun ε => ∫ x, f ε x ∂μ) (𝓝[>] 0) (𝓝 d))
    (h : ∀ᵐ x ∂μ, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 (g x))) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ d := by
  obtain ⟨s, -, ps, hs⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, .of_forall ps⟩
  have hi n := (hf _ (ps n)).1
  have hp n := (hf _ (ps n)).2
  have gp : 0 ≤ᵐ[μ] g :=
    (h.and (ae_all_iff.mpr hp)).mono fun x hx => ge_of_tendsto' (hx.1.comp ht) hx.2
  have lt : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f (s n) x) ∂μ) atTop
      (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.tendsto_ofReal (hd.comp ht)).congr fun n =>
      ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)
  have le : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal d :=
    le_trans (lintegral_mono_ae (h.mono fun x hx =>
      (ENNReal.tendsto_ofReal (hx.comp ht)).liminf_eq.ge))
      ((lintegral_liminf_le' fun n => (hi n).aemeasurable.ennreal_ofReal).trans lt.liminf_eq.le)
  have hg : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) (h.mono fun _ hx => hx.comp ht),
      (hasFiniteIntegral_iff_ofReal gp).mpr (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have dp := ge_of_tendsto' (hd.comp ht) fun n => integral_nonneg_of_ae (hp n)
  rw [← ofReal_integral_eq_lintegral_ofReal hg gp, ENNReal.ofReal_le_ofReal_iff dp] at le
  exact ⟨hg, le⟩

/-! ## Sine profile -/

public theorem sine_left (a L : ℝ) : sine a L a = 0 := by
  simp [sine]

public theorem sine_right (a : ℝ) (hL : 0 < L) : sine a L (a + L) = 0 := by
  rw [sine, add_sub_cancel_left, div_mul_cancel₀ _ hL.ne', Real.sin_pi, mul_zero]

public theorem sine_pos (hL : 0 < L) (hx : x ∈ Ioo a (a + L)) :
    0 < sine a L x := by
  refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · est [Real.pi_pos, hL, hx.1]
  · est [Real.pi_pos, hL, hx.2]

theorem sine_nonneg (hL : 0 < L) (hx : x ∈ Icc a (a + L)) :
    0 ≤ sine a L x := by
  rcases hx.1.eq_or_lt with rfl | h
  · exact (sine_left ..).ge
  rcases hx.2.eq_or_lt with rfl | h'
  · exact (sine_right _ hL).ge
  exact (sine_pos hL ⟨h, h'⟩).le

@[expose] public def sine' (a L x : ℝ) :=
  √(2 / L) * (Real.cos (π / L * (x - a)) * (π / L))

theorem angle_deriv (a L x : ℝ) : HasDerivAt (fun x => π / L * (x - a)) (π / L) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul (π / L)

public theorem sine_deriv (a L x : ℝ) : HasDerivAt (sine a L) (sine' a L x) x :=
  (angle_deriv a L x).sin.const_mul _

theorem sine'_deriv (a L x : ℝ) :
    HasDerivAt (sine' a L) (-((π / L) ^ 2 * sine a L x)) x := by
  suffices √(2 / L) * ((-Real.sin (π / L * (x - a)) * (π / L)) * (π / L)) =
      -((π / L) ^ 2 * sine a L x) by
    rw [← this]
    exact ((angle_deriv a L x).cos.mul_const _).const_mul _
  unfold sine
  ring

theorem sine_C (a L : ℝ) : ContDiff ℝ 1 (sine a L) := by
  unfold sine
  fun_prop

theorem sine'_C (a L : ℝ) : ContDiff ℝ 1 (sine' a L) := by
  unfold sine'
  fun_prop

public theorem sine_continuous (a L : ℝ) : Continuous (sine a L) := (sine_C ..).continuous

public theorem sine'_continuous (a L : ℝ) : Continuous (sine' a L) := (sine'_C ..).continuous

theorem integral_angle (f : ℝ → ℝ) (hf : ∫ x in (0:ℝ)..π, f x = π / 2)
    (a : ℝ) (hL : 0 < L) :
    ∫ x in Ioo a (a + L), f (π / L * (x - a)) = L / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hL.le),
    intervalIntegral.integral_comp_sub_right (fun x => f (π / L * x)) a,
    intervalIntegral.integral_comp_mul_left f (by positivity : π / L ≠ 0),
    sub_self, add_sub_cancel_left, mul_zero, div_mul_cancel₀ _ hL.ne', hf, smul_eq_mul]
  est [hL, Real.pi_pos]

public theorem sine_normalized (a : ℝ) (hL : 0 < L) :
    ∫ x in Ioo a (a + L), sine a L x ^ 2 = 1 := by
  simp only [sine, mul_pow]
  rw [integral_const_mul, Real.sq_sqrt (by positivity),
    integral_angle (fun x => Real.sin x ^ 2) (by rw [integral_sin_sq]; simp) a hL]
  est [hL]

public theorem sine'_mass (a : ℝ) (hL : 0 < L) :
    ∫ x in Ioo a (a + L), sine' a L x ^ 2 = (π / L) ^ 2 := by
  simp only [sine', mul_pow]
  rw [integral_const_mul, Real.sq_sqrt (by positivity), integral_mul_const,
    integral_angle (fun x => Real.cos x ^ 2) (by rw [integral_cos_sq]; simp) a hL]
  est [hL]

public theorem profile_probability (a : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (profile a L) := by
  have hi : IntegrableOn (fun x => sine a L x ^ 2) (Ioo a (a + L)) :=
    (((sine_continuous ..).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  constructor
  rw [profile, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
    sine_normalized a hL, ENNReal.ofReal_one]

public theorem profile_ae (a L : ℝ) :
    ∀ᵐ x ∂profile a L, x ∈ Ioo a (a + L) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem integral_profile (a L : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂profile a L = ∫ x in Ioo a (a + L), sine a L x ^ 2 * f x :=
  integral_squareDensity (sine_continuous ..).measurable f

theorem interval_profile (a : ℝ) (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ x, f x ∂profile a L = ∫ x in a..a + L, sine a L x ^ 2 * f x := by
  rw [integral_profile, intervalIntegral.integral_of_le (le_add_of_nonneg_right hL.le),
    integral_Ioc_eq_integral_Ioo]

public theorem profile_reflect (a : ℝ) (hL : 0 < L) :
    (profile a L).map (a + L - ·) = profile 0 L := by
  have := profile_probability a hL
  have := profile_probability 0 hL
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hm : Measurable (a + L - ·) := measurable_const.sub measurable_id'
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    interval_profile a hL, interval_profile 0 hL, zero_add]
  have hs (x : ℝ) : sine a L x = sine 0 L (a + L - x) := by
    have he : π / L * (a + L - x - 0) = π - π / L * (x - a) := by est [hL]
    rw [sine, sine, he, Real.sin_pi_sub]
  simp_rw [hs]
  rw [intervalIntegral.integral_comp_sub_left (fun x => sine 0 L x ^ 2 * f x),
    sub_self, add_sub_cancel_left]

public theorem profile_scale (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ x, f x ∂profile 0 L = ∫ x, f (L * x) ∂profile 0 1 := by
  rw [interval_profile 0 hL, interval_profile 0 one_pos, zero_add, zero_add]
  have e := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => sine 0 L x ^ 2 * f x) hL.ne'
  rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hL.ne',
    ← intervalIntegral.integral_const_mul] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sine, sub_zero, mul_pow, div_one, Real.sq_sqrt (by positivity : 0 ≤ 2 / L),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show π / L * (L * x) = π * x by est [hL]]
  est [hL]

/-! ## Dirichlet bound -/

namespace Root

variable {d : ℝ} {τ : Measure ℝ} {g : ℝ → ℝ}

theorem density_Ioo (hg : Root τ d g) {b : ℝ} (hs : ∀ᵐ x ∂τ, x ∈ Icc a b) :
    τ = (volume.restrict (Ioo a b)).withDensity (fun x => ENNReal.ofReal (g x ^ 2)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← restrict_withDensity measurableSet_Icc,
    ← hg.density, Measure.restrict_eq_self_of_ae_mem hs]

theorem endpoints (hg : Root τ d g) {b : ℝ} (hs : ∀ᵐ x ∂τ, x ∈ Icc a b) :
    g a = 0 ∧ g b = 0 := by
  have hc := ac_continuous hg.ac
  rw [hg.density, ae_withDensity_iff (hc.measurable.pow_const 2).ennreal_ofReal] at hs
  have h : EqOn g (fun _ => 0) (Icc a b)ᶜ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isClosed_Icc.isOpen_compl
      hc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_Icc.compl]
      with x hx hx'
    exact Classical.byContradiction fun h =>
      hx' (hx (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero h)).ne')
  have h' := h.closure hc continuous_const
  rw [closure_compl, interior_Icc] at h'
  exact ⟨h' (fun hx => lt_irrefl a hx.1), h' (fun hx => lt_irrefl b hx.2)⟩

def r (a L ε x : ℝ) :=
  sine' a L x / (sine a L x + ε)

def q (a L ε x : ℝ) :=
  (π / L) ^ 2 * sine a L x / (sine a L x + ε)

def integrand (a L : ℝ) (g : ℝ → ℝ) (ε x : ℝ) :=
  q a L ε x * g x ^ 2 + (deriv g x - r a L ε x * g x) ^ 2

theorem r_deriv {ε : ℝ} (h : sine a L x + ε ≠ 0) :
    HasDerivAt (r a L ε) (-q a L ε x - (r a L ε x) ^ 2) x := by
  have hd := (sine'_deriv a L x).div ((sine_deriv a L x).add_const ε) h
  unfold r q
  convert! hd using 1
  est [h]

/-- Ground-state transform identity on the interval, dividing by sine + ε. -/
theorem ground (hg : Root τ d g) (hL : 0 < L) (hs : ∀ᵐ x ∂τ, x ∈ Icc a (a + L))
    (ε : ℝ) (hε : 0 < ε) :
    (IntegrableOn (integrand a L g ε) (Ioo a (a + L)) ∧
      0 ≤ᵐ[volume.restrict (Ioo a (a + L))] integrand a L g ε) ∧
    (∫ x in Ioo a (a + L), integrand a L g ε x) =
      ∫ x in Ioo a (a + L), deriv g x ^ 2 := by
  let b := a + L
  have hab : a ≤ b := le_add_of_nonneg_right hL.le
  let f x := r a L ε x * (g x * g x)
  have hga := hg.ac a b
  have hn x (hx : x ∈ uIcc a b) : sine a L x + ε ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sine_nonneg hL ((uIcc_of_le hab) ▸ hx)) hε).ne'
  have hr : ContDiffOn ℝ 1 (r a L ε) (uIcc a b) :=
    (sine'_C ..).contDiffOn.div ((sine_C ..).add contDiff_const).contDiffOn hn
  have hf : AbsolutelyContinuousOnInterval f a b :=
    hr.absolutelyContinuousOnInterval.fun_mul (hga.fun_mul hga)
  have he : integrand a L g ε =ᵐ[volume.restrict (Ioo a b)]
      (fun x => deriv g x ^ 2 - deriv f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hga.ae_differentiableAt]
      with x hx hd
    have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx
    have hdx := (hd hx').hasDerivAt
    have hdf : HasDerivAt f _ x := (r_deriv (hn x hx')).fun_mul (hdx.fun_mul hdx)
    rw [integrand, hdf.deriv]
    ring
  have h1 : Integrable (fun x => deriv g x ^ 2) (volume.restrict (Ioo a b)) :=
    hg.memLp_deriv.integrable_sq.restrict
  have h2 : IntegrableOn (deriv f) (Ioo a b) :=
    hf.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self
  refine ⟨⟨(h1.sub h2).congr he.symm, ?_⟩, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change 0 ≤ integrand a L g ε x
    have hx' := sine_pos hL hx
    unfold integrand q
    positivity
  · have he0 := hg.endpoints hs
    have hftc := hf.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc
    rw [integral_congr_ae he, integral_sub h1 h2, hftc]
    simp only [f, b, he0.1, he0.2, mul_zero, sub_zero]

def defect (a L : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (deriv g x - sine' a L x / sine a L x * g x) ^ 2

theorem integrand_limit (g : ℝ → ℝ) (hp : 0 < sine a L x) :
    Tendsto (fun ε => integrand a L g ε x) (𝓝[>] 0)
      (𝓝 ((π / L) ^ 2 * g x ^ 2 + defect a L g x)) := by
  have h : ContinuousAt (fun ε => integrand a L g ε x) 0 := by
    unfold integrand r q
    fun_prop (disch := positivity)
  have e : integrand a L g 0 x = (π / L) ^ 2 * g x ^ 2 + defect a L g x := by
    unfold integrand r q defect
    rw [add_zero, mul_div_cancel_right₀ _ hp.ne']
  rw [← e]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

variable [IsProbabilityMeasure τ]

theorem mass (hg : Root τ d g) {b : ℝ} (hs : ∀ᵐ x ∂τ, x ∈ Icc a b) :
    ∫ x in Ioo a b, g x ^ 2 = 1 := by
  have h : ∫ _x, (1 : ℝ) ∂τ = 1 := by simp
  rw [hg.density_Ioo hs, integral_squareDensity (ac_continuous hg.ac).measurable] at h
  simpa only [mul_one] using h

theorem defect_bound (hg : Root τ d g) (hL : 0 < L) (hs : ∀ᵐ x ∂τ, x ∈ Icc a (a + L)) :
    IntegrableOn (defect a L g) (Ioo a (a + L)) ∧
    (π / L) ^ 2 + ∫ x in Ioo a (a + L), defect a L g x ≤ d ^ 2 := by
  have hf := ground hg hL hs
  obtain ⟨hi, h⟩ := fatou (integrand a L g) (fun ε h => (hf ε h).1)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε h => (hf ε h).2.symm))
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => integrand_limit g (sine_pos hL hx))
  have hi1 : IntegrableOn (fun x => (π / L) ^ 2 * g x ^ 2) (Ioo a (a + L)) :=
    hg.memLp.integrable_sq.restrict.const_mul _
  have hi2 : IntegrableOn (defect a L g) (Ioo a (a + L)) := by
    simpa only [add_sub_cancel_left, IntegrableOn] using hi.sub' hi1
  rw [integral_add hi1 hi2, integral_const_mul, hg.mass hs, mul_one] at h
  exact ⟨hi2, h.trans ((setIntegral_le_integral hg.memLp_deriv.integrable_sq
    (.of_forall fun _ => sq_nonneg _)).trans hg.bound)⟩

omit [IsProbabilityMeasure τ] in
theorem optimizer (hg : Root τ d g) (hL : 0 < L)
    (h : defect a L g =ᵐ[volume.restrict (Ioo a (a + L))] 0) :
    ∃ c : ℝ, ∀ x ∈ Ioo a (a + L), g x = c * sine a L x := by
  let f x := g x * (sine a L x)⁻¹
  obtain ⟨y, hy⟩ : (Ioo a (a + L)).Nonempty := nonempty_Ioo.mpr (lt_add_of_pos_right a hL)
  refine ⟨f y, ?_⟩
  intro x hx
  have sub := ordConnected_Ioo.uIcc_subset hy hx
  have hn z (hz : z ∈ uIcc y x) := (sine_pos hL (sub hz)).ne'
  have hc : ContDiffOn ℝ 1 (fun x => (sine a L x)⁻¹) (uIcc y x) :=
    (sine_C a L).contDiffOn.inv hn
  have ha : AbsolutelyContinuousOnInterval f y x :=
    (hg.ac ..).fun_mul hc.absolutelyContinuousOnInterval
  have he : ∀ᵐ z, z ∈ uIcc y x → HasDerivAt f 0 z := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, (hg.ac y x).ae_differentiableAt]
      with z hz hd hm
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (hz (sub hm)))
    convert! (hd hm).hasDerivAt.fun_mul ((sine_deriv ..).inv (hn z hm)) using 1
    simp only [Pi.inv_apply, e]
    est [hn z hm]
  obtain ⟨c, hconst⟩ := ha.const_of_ae_hasDerivAt_zero he
  have e : f y = f x := (hconst _ left_mem_uIcc).trans (hconst _ right_mem_uIcc).symm
  rw [e]
  unfold f
  est [sine_pos hL hx]

/-- The Dirichlet bound. -/
public theorem dirichlet (hg : Root τ d g) (hd : 0 ≤ d) (hL : 0 < L)
    (hs : ∀ᵐ x ∂τ, x ∈ Icc a (a + L)) :
    π / L ≤ d ∧ (d = π / L → τ = profile a L) := by
  obtain ⟨hi, h⟩ := defect_bound hg hL hs
  have hp : 0 ≤ᵐ[volume.restrict (Ioo a (a + L))] defect a L g :=
    .of_forall fun _ => sq_nonneg _
  have hp' := integral_nonneg_of_ae hp
  refine ⟨le_of_sq_le_sq ((le_add_of_nonneg_right hp').trans h) hd, fun he => ?_⟩
  rw [he, add_le_iff_nonpos_right] at h
  obtain ⟨c, hc⟩ := optimizer hg hL ((integral_eq_zero_iff_of_nonneg_ae hp hi).mp (h.antisymm hp'))
  have hratio : (fun x => g x ^ 2) =ᵐ[volume.restrict (Ioo a (a + L))]
      fun x => c ^ 2 * sine a L x ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hc x hx, mul_pow]
  have hmass := hg.mass hs
  rw [integral_congr_ae hratio, integral_const_mul, sine_normalized a hL, mul_one] at hmass
  simp only [hmass, one_mul] at hratio
  rw [hg.density_Ioo hs, profile]
  exact withDensity_congr_ae (hratio.mono fun _ hx => congrArg ENNReal.ofReal hx)

end Root

end OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral
