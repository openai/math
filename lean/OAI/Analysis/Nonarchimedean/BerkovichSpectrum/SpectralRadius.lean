module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.Analysis.Nonarchimedean.BerkovichSpectrum.Basic
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SeminormFromConst

/-!
# Points of the Berkovich spectrum

A nonzero nonarchimedean seminormed ring with unit norm one admits a bounded
map to a nonarchimedean field. Moreover the map may be chosen to witness the
spectral radius of any one element.

We use smoothing (taking spectral radius) followed by
`seminormFromConst` to make finitely many elements multiplicative, then take a limit.
-/

open Filter
open scoped NNReal Topology

namespace OAI.Analysis.Nonarchimedean.BerkovichSpectrum
universe u

section Smoothing

variable {R : Type*} [CommRing R]

/-- A normalized nonarchimedean seminorm multiplicative on powers. -/
structure IsPowerMultiplicativeSeminorm (f : RingSeminorm R) : Prop where
  one : f 1 = 1
  nonarchimedean : IsNonarchimedean f
  powMul : IsPowMul f

def MultiplicativeAt (f : RingSeminorm R) (x : R) : Prop :=
  ∀ y, f (x * y) = f x * f y

variable {f : RingSeminorm R}

lemma exists_multiplicativeAt (hf : IsPowerMultiplicativeSeminorm f) (c : R) :
    ∃ g : RingSeminorm R, IsPowerMultiplicativeSeminorm g ∧ (∀ x, g x ≤ f x) ∧
      g c = f c ∧ MultiplicativeAt g c ∧
      ∀ x, MultiplicativeAt f x → g x = f x ∧ MultiplicativeAt g x := by
  by_cases hc : f c = 0
  · refine ⟨f, hf, fun _ ↦ le_rfl, rfl, fun y ↦ (map_mul_le_mul f c y).antisymm ?_,
      fun _ h ↦ ⟨rfl, h⟩⟩
    rw [hc, zero_mul]
    exact apply_nonneg f _
  have p := hf.powMul
  exact ⟨seminormFromConst hc p, ⟨seminormFromConst_one hc p,
      seminormFromConst_isNonarchimedean hc p hf.nonarchimedean,
      seminormFromConst_isPowMul hc p⟩, seminormFromConst_le_seminorm hc p,
    seminormFromConst_apply_c hc p, seminormFromConst_const_mul hc p,
    fun _ hx ↦ ⟨seminormFromConst_apply_of_isMul hc p hx,
      seminormFromConst_isMul_of_isMul hc p hx⟩⟩

lemma exists_multiplicativeAt_finset (hf : IsPowerMultiplicativeSeminorm f) (a : R) (s : Finset R) :
    ∃ g : RingSeminorm R, IsPowerMultiplicativeSeminorm g ∧ (∀ x, g x ≤ f x) ∧
      g a = f a ∧ MultiplicativeAt g a ∧
      ∀ x ∈ s, MultiplicativeAt g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg, h, ha, hm, -⟩ := exists_multiplicativeAt hf a
    exact ⟨g, hg, h, ha, hm, by simp⟩
  | @insert c s _ ih =>
    obtain ⟨g, hg, h, ha, hm, hms⟩ := ih
    obtain ⟨g', hg', h', -, hc, hp⟩ := exists_multiplicativeAt hg c
    refine ⟨g', hg', fun x ↦ (h' x).trans (h x), (hp a hm).1.trans ha, (hp a hm).2, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hc
    · exact (hp x (hms x hxs)).2

lemma exists_valuation (hf : IsPowerMultiplicativeSeminorm f) (a : R) :
    ∃ v : Valuation R ℝ≥0, (∀ x, (v x : ℝ) ≤ f x) ∧ (v a : ℝ) = f a := by
  choose g hg hle ha _ hm using exists_multiplicativeAt_finset hf a
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset R))
  have hU : (U : Filter (Finset R)) ≤ atTop := Ultrafilter.of_le atTop
  have hex (x : R) :
      ∃ r ∈ Set.Icc 0 (f x), Tendsto (fun s ↦ g s x) (U : Filter (Finset R)) (𝓝 r) :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map (fun s ↦ g s x))
      (show ∀ᶠ s in (U : Filter (Finset R)), g s x ∈ Set.Icc 0 (f x) from
        Eventually.of_forall fun s ↦ ⟨apply_nonneg (g s) x, hle s x⟩)
  choose v hv ht using hex
  refine ⟨{
    toFun x := ⟨v x, (hv x).1⟩
    map_zero' := NNReal.eq (tendsto_nhds_unique (ht 0) (by simp))
    map_one' := NNReal.eq (tendsto_nhds_unique (ht 1) (by simp [fun s ↦ (hg s).one]))
    map_mul' := ?_
    map_add_le_max' := ?_ }, fun x ↦ (hv x).2, tendsto_nhds_unique (ht a) (by simp [ha])⟩
  · intro x y
    apply NNReal.eq
    exact tendsto_nhds_unique_of_eventuallyEq (ht _) ((ht x).mul (ht y))
      (((eventually_finset_mem_atTop x).filter_mono hU).mono fun s hs ↦ hm s x hs y)
  · intro x y
    apply NNReal.coe_le_coe.mp
    change v (x + y) ≤ max (v x) (v y)
    exact le_of_tendsto_of_tendsto' (ht _) ((ht x).max (ht y)) (fun s ↦ (hg s).nonarchimedean _ _)

end Smoothing

/-- A contractive homomorphism to an ultrametric field realizes the spectral
radius of a prescribed element as its image norm. -/
public theorem exists_hom_attaining_spectralRadius {R : Type u} [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] (a : R) :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      (∀ x, ‖f x‖ ≤ ‖x‖) ∧ ‖f a‖ = ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (1 / (n : ℝ)) := by
  let μ := normRingSeminorm R
  have hu : μ 1 = 1 := norm_one
  have ha : IsNonarchimedean μ := IsUltrametricDist.isNonarchimedean_norm
  have hone : smoothingFun μ 1 = 1 :=
    (smoothingFun_of_powMul μ hu.le (x := 1) (by simp [hu])).trans hu
  have hg : IsPowerMultiplicativeSeminorm (smoothingSeminorm μ hu.le ha) :=
    ⟨hone, isNonarchimedean_smoothingFun μ hu.le ha, isPowMul_smoothingFun μ hu.le⟩
  obtain ⟨v, hv, hva⟩ := exists_valuation hg a
  obtain ⟨F, _, _, f, hf, -⟩ := exists_normedField_of_valuation v
  exact ⟨F, inferInstance, inferInstance, f,
    fun x ↦ (hf x).trans_le ((hv x).trans (smoothingFun_le_self _ _)), (hf a).trans hva⟩

public theorem exists_contractive_hom (R : Type u) [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      ∀ x, ‖f x‖ ≤ ‖x‖ := by
  obtain ⟨F, _, _, f, hf, -⟩ := exists_hom_attaining_spectralRadius (1 : R)
  exact ⟨F, inferInstance, inferInstance, f, hf⟩

variable {R : Type u} [SeminormedCommRing R]

variable [IsUltrametricDist R]

/-- Every spectral radius is attained at a point of the Berkovich spectrum. -/
public theorem exists_point_attaining_spectralRadius [NormOneClass R] (a : R) :
    ∃ v : BerkovichSpectrum R, (v.val a : ℝ) =
      ⨅ n : ℕ+, ‖a ^ (n : ℕ)‖ ^ (1 / (n : ℝ)) := by
  obtain ⟨F, _, _, f, hf, ha⟩ := exists_hom_attaining_spectralRadius a
  refine ⟨⟨{
    toFun := fun x ↦ ‖f x‖₊
    map_zero' := by simp
    map_one' := by simp
    map_mul' _ _ := by simp
    map_add_le_max' x y := by
      change ‖f (x + y)‖₊ ≤ max _ _
      rw [map_add]
      exact IsUltrametricDist.nnnorm_add_le_max _ _ },
    fun x ↦ NNReal.coe_le_coe.mp (hf x)⟩, ha⟩

/-- An element strictly smaller than one at every point is topologically nilpotent. -/
public theorem tendsto_pow_of_eval_lt_one (hn : ‖(1 : R)‖ ≤ 1) {a : R}
    (ha : ∀ v : BerkovichSpectrum R, v.val a < 1) :
    Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, ‖a ^ (m : ℕ)‖ < 1 := by
    rcases lt_or_eq_of_le hn with h | h
    · refine ⟨1, ?_⟩
      rw [PNat.one_coe, pow_one]
      by_contra! h'
      exact lt_irrefl ‖a‖ (calc
        ‖a‖ = ‖(1 : R) * a‖ := by simp
        _ ≤ _ := norm_mul_le _ _
        _ < ‖a‖ := mul_lt_of_lt_one_left (by linarith) h)

    let : NormOneClass R := ⟨h⟩
    obtain ⟨v, hv⟩ := exists_point_attaining_spectralRadius a
    by_contra! bad
    refine (NNReal.coe_lt_coe.mpr (ha v)).not_ge ?_
    rw [hv, NNReal.coe_one]
    exact le_ciInf fun m ↦ Real.one_le_rpow (bad m) (by positivity)
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm).comp
    (Nat.tendsto_div_const_atTop m.ne_zero)
  let C := ∑ i ∈ Finset.range (m : ℕ), ‖a ^ i‖
  have hh := (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_)
  change ‖a ^ n‖ ≤ ‖(a ^ (m : ℕ)) ^ (n / m)‖ * C
  nth_rw 1 [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun i ↦ ‖a ^ i‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n m.pos))

end OAI.Analysis.Nonarchimedean.BerkovichSpectrum
