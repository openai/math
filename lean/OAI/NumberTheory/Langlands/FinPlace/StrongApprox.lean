module

public import OAI.NumberTheory.Langlands.IntegralAction
public import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.Place.Approximation

/-!
# Strong approximation at the finite places

After weak approximation, clear unwanted denominators while moving
arbitrarily little at the specified places.
-/

public noncomputable section

open NumberField Filter Topology IsDedekindDomain

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K ι : Type} [Field K] [NumberField K]

lemma integral_of_forall (x : K) (hx : ∀ v : FinPlace K, v.toPlace.abv x ≤ 1) :
    ∃ y : 𝓞 K, (y : K) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v =>
    (abv_le_one_iff v x).mp (hx v)

variable [Finite ι] (v : ι → FinPlace K)

private lemma clear_denom (y : K) :
    ∃ b : 𝓞 K, (∀ i, b ∈ (v i).asIdeal) ∧
      ∀ w : FinPlace K, w ∉ Set.range v → w.toPlace.abv (1 - b) * w.toPlace.abv y ≤ 1 := by
  let := Fintype.ofFinite ι
  have hgood : ∀ᶠ w : FinPlace K in cofinite, w.toPlace.abv y ≤ 1 := by
    filter_upwards [Place.eventually_iff_finite.mp
      (Place.eventually_algebraMap_mem_ring y)] with w hw
    rwa [Place.mem_finite_ring, Place.norm_algebraMap] at hw
  let bad := {w : FinPlace K | ¬ w.toPlace.abv y ≤ 1} \ Set.range v
  have hf : bad.Finite := (eventually_cofinite.mp hgood).sdiff
  let s := hf.toFinset
  have hcop : IsCoprime (∏ w ∈ s, w.asIdeal) (∏ i, (v i).asIdeal) :=
    .prod_left fun w hw => .prod_right fun i _ =>
      HeightOneSpectrum.isCoprime_of_ne _ _ fun h =>
        (hf.mem_toFinset.mp hw).2 ⟨i, h.symm⟩
  obtain ⟨a, ha, b, hb, he⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have ht : ∀ᶠ n : ℕ in atTop,
      ∀ w ∈ s, w.toPlace.abv a ^ n * w.toPlace.abv y ≤ 1 := by
    refine s.eventually_all.mpr fun w hw => ?_
    have hl := (w.abv_int_lt_one_iff a).mpr
      (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun w => w.asIdeal) hw) ha)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (w.toPlace.abv.nonneg _) hl
    exact (ht.mul_const (w.toPlace.abv y)).eventually
      (ge_mem_nhds (by simp : 0 * w.toPlace.abv y < 1))
  obtain ⟨n, hn⟩ := ht.exists
  refine ⟨1 - a^n, fun i => ?_, fun w hw => ?_⟩
  · have hd : b ∣ 1 - a^n := by
      simpa [show 1 - a = b from by rw [← he]; abel] using sub_dvd_pow_sub_pow 1 a n
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun i => (v i).asIdeal) (Finset.mem_univ i))
      (Ideal.mem_of_dvd _ hd hb)
  · change w.toPlace.abv (1 - (1 - (a : K)^n)) * _ ≤ _
    rw [sub_sub_cancel]
    by_cases hg : w.toPlace.abv y ≤ 1
    · exact (mul_le_of_le_one_left (w.toPlace.abv.nonneg _) (w.abv_int_le_one (a^n))).trans hg
    · rw [map_pow]
      exact hn w (hf.mem_toFinset.mpr ⟨hg, hw⟩)

/-- Simultaneous approximation, integral outside the specified finite places. -/
lemma dense_strong (hv : Function.Injective v) :
    Dense (algebraMap K (Π i, (v i).Comp) '' {y | ∀ w : FinPlace K, w ∉ Set.range v →
      w.toPlace.abv y ≤ 1}) := by
  intro x
  refine (Place.denseRange_pi (fun i => (v i).toPlace)
    (fun _ _ h => hv (Place.finite.inj h))).induction_on x isClosed_closure (fun y => ?_)
  obtain ⟨b, hb, hc⟩ := clear_denom v y
  let f := algebraMap K (Π i, (v i).Comp)
  have ht : Tendsto (fun n : ℕ => f b ^ n) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [show f b i = algebraMap K _ b from rfl, Place.norm_algebraMap]
      exact ((v i).abv_int_lt_one_iff _).mpr (hb i))
  have ht' : Tendsto (fun n : ℕ => (1 - f b ^ n) * f y) atTop (𝓝 (f y)) := by
    simpa using (ht.const_sub 1).mul_const (f y)
  refine isClosed_closure.mem_of_tendsto ht' (Eventually.of_forall fun n =>
    subset_closure ⟨(1 - (b : K)^n) * y, fun w hw => ?_, by simp [f]⟩)
  obtain ⟨z, hz⟩ := show 1 - b ∣ 1 - b^n from by simpa using sub_dvd_pow_sub_pow 1 b n
  replace hz : 1 - (b : K)^n = (1 - b) * z := congrArg Subtype.val hz
  rw [hz, map_mul, map_mul, mul_right_comm]
  exact (mul_le_of_le_one_left (w.toPlace.abv.nonneg _) (hc w hw)).trans (w.abv_int_le_one z)

lemma exists_strong (hv : Function.Injective v)
    (U : ∀ i, Set (v i).Comp) (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ y : K, (∀ i, algebraMap K _ y ∈ U i) ∧
      ∀ w : FinPlace K, w ∉ Set.range v → w.toPlace.abv y ≤ 1 := by
  choose x hx using hne
  obtain ⟨_, h, y, hy, rfl⟩ := (dense_strong v hv).inter_open_nonempty (Set.univ.pi U)
    (isOpen_set_pi (Set.toFinite _) (fun i _ => ho i)) ⟨x, fun i _ => hx i⟩
  exact ⟨y, fun i => h i trivial, hy⟩

lemma denseRange_pi_int (hv : Function.Injective v) :
    DenseRange (algebraMap (𝓞 K) (Π i, integers (v i).Comp)) := by
  have ho := IsOpenEmbedding.piMap fun i =>
    (integers.isOpen (v i).Comp).isOpenEmbedding_subtypeVal
  refine ((dense_strong v hv).preimage ho.isOpenMap).mono ?_
  rintro x ⟨y, hy, h⟩
  have h' (i) : algebraMap K _ y = (x i : (v i).Comp) := congrFun h i
  obtain ⟨z, rfl⟩ := integral_of_forall y fun w => by
    by_cases hw : w ∈ Set.range v
    · obtain ⟨i, rfl⟩ := hw
      rw [← Place.norm_algebraMap, h']
      exact (x i).property
    · exact hy w hw
  exact ⟨z, funext fun i => Subtype.ext (h' i)⟩

lemma denseRange_int (v : FinPlace K) :
    DenseRange (algebraMap (𝓞 K) (integers v.Comp)) :=
  (show Function.Surjective (fun x : Unit → integers v.Comp => x ()) from
    fun y => ⟨fun _ => y, rfl⟩).denseRange.comp
    (denseRange_pi_int (fun _ : Unit => v) (fun _ _ _ => rfl)) (continuous_apply ())

end OAI.NumberTheory.Langlands.FinPlace
