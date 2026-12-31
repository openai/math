module

public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.AdeleStrongApproximation

/-!
# An adelic box lemma via compactness
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

variable {K : Type} [Field K] [NumberField K]

private theorem clear (x : FiniteIdele K) :
    ∃ a : Kˣ, algebraMap K _ a * x.val ∈ FiniteAdele.integral K := by
  by_cases h : (1 : FiniteAdele K) = 0
  · have he (z : FiniteAdele K) : z = 0 := by rw [← one_mul z, h, zero_mul]
    exact ⟨1, by rw [he (_ * _)]; exact zero_mem _⟩
  · have ho := ((FiniteAdele.isOpen_integral K).inter
      (isClosed_singleton (x := (0 : FiniteAdele K))).isOpen_compl).preimage
        (continuous_id.mul (continuous_const (y := x.val)))
    obtain ⟨_, ⟨ha, hn⟩, a, rfl⟩ := (FiniteAdele.denseRange_algebraMap K).inter_open_nonempty _
      ho ⟨x⁻¹.val, by simpa using h⟩
    exact ⟨Units.mk0 a (by rintro rfl; simp at hn), ha⟩

private def smallRep (K : Type) [Field K] [NumberField K] (R : ℝ) : Set (Idele K) :=
  {x | Adele.finPart K x.val ∈ FiniteAdele.integral K ∧ ‖Adele.archPart K x.val‖ < R}

open Langlands.IdeleClass

private theorem small_cover : ∃ R > (0 : ℝ), (modOne K : Set (IdeleClass K)) ⊆
    mk K '' smallRep K R := by
  let U R := mk K '' smallRep K R
  have hm : Monotone U :=
    fun _ _ h => Set.image_mono fun _ hx => ⟨hx.1, hx.2.trans_le h⟩
  have ho (R) : IsOpen (U R) :=
    (isOpenQuotientMap_mk K).isOpenMap _
      (((FiniteAdele.isOpen_integral K).preimage
        ((Adele.finPart K).continuous.comp Units.continuous_val)).inter
        (isOpen_lt (((Adele.archPart K).continuous.comp Units.continuous_val).norm)
          continuous_const))
  have hs (c : IdeleClass K) : c ∈ ⋃ R, U R := by
    obtain ⟨x, rfl⟩ := mk_surjective K c
    have he : (Idele.finPart K x).val = Adele.finPart K x.val := by ext v; simp
    obtain ⟨a, ha⟩ := clear (Idele.finPart K x)
    obtain ⟨R, hr⟩ := exists_gt ‖Adele.archPart K (Idele.principal K a * x).val‖
    refine Set.mem_iUnion.mpr ⟨R, _, ⟨?_, hr⟩, by simp⟩
    simpa [← he]
  obtain ⟨R, hR⟩ := (isCompact_modOne K).elim_directed_cover U ho
    (fun c _ => hs c) hm.directed_le
  exact ⟨max R 1, by positivity, hR.trans (hm (le_max_left _ _))⟩

private theorem realize (r : Place K → ℝ) (hr : r.HasFiniteSupport)
    (hf : ∀ v : FinPlace K, ∃ x, v.toPlace.abv x = Real.exp (r v.toPlace)) :
    ∃ x : Idele K, ∀ v, ‖(x v).val‖ = Real.exp (r v) := by
  have h (v : Place K) : ∃ z : v.Compˣ, ‖z.val‖ = Real.exp (r v) := by
    suffices ∃ z : v.Comp, ‖z‖ = Real.exp (r v) by
      obtain ⟨z, hz⟩ := this
      exact ⟨Units.mk0 z (norm_ne_zero_iff.mp (hz ▸ Real.exp_ne_zero _)), hz⟩
    cases v with
    | finite v =>
      obtain ⟨x, hx⟩ := hf v
      exact ⟨algebraMap K _ x, by rwa [Place.norm_algebraMap]⟩
    | infinite v =>
      exact ⟨algebraMap ℝ _ (Real.exp (r v.toPlace)), by
        rw [norm_algebraMap'', Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]⟩
  choose x hx using h
  refine ⟨RestrictedProduct.mkUnit x ?_, hx⟩
  have : ∀ᶠ v in cofinite, r v = 0 := hr
  apply Place.eventually_iff_finite.mpr
  filter_upwards [Place.eventually_iff_finite.mp this] with v hv
  exact (v.mem_ringUnits _).mpr ((hx _).trans (by rw [hv, Real.exp_zero]))

private theorem norm_split (r : Place K → ℝ) (x : Idele K)
    (hx : ∀ v, ‖(x v).val‖ = Real.exp (r v)) (v : InfinitePlace K) :
    ‖(Idele.split K (Idele.modulus K x) v.toPlace).val‖ =
      Real.exp (∑' v, v.weight * r v) := by
  have h := Idele.time_toAdd x
  rw [Idele.time_apply, negLogEquiv_apply, toAdd_ofAdd] at h
  simp only [localTime_norm, hx, Real.log_exp, tsum_neg, neg_inj] at h
  rw [Idele.split_apply, Idele.archScalar_infinite, Idele.scalarAt_val,
    norm_algebraMap'', Real.norm_eq_abs, abs_of_pos (Units.coe_nnreal_pos _),
    coe_rpowHom, Real.rpow_def_of_pos (Units.coe_nnreal_pos _), h, ← tsum_mul_right]
  exact congrArg _ (tsum_congr fun w => by rw [Place.weight]; ring)

variable (K)

private theorem scale_cover (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, ∀ r : Place K → ℝ, r.HasFiniteSupport →
      (∀ v : FinPlace K, ∃ x, v.toPlace.abv x = Real.exp (r v.toPlace)) →
      C ≤ ∑' v, v.weight * r v →
      ∃ a : Kˣ, ∀ y ∈ Adele.body K B, ∀ v,
        ‖algebraMap K _ a * y v‖ ≤ Real.exp (r v) := by
  obtain ⟨R, hR, hr⟩ := small_cover (K := K)
  refine ⟨Real.log (R * B), fun r hfin hf hh => ?_⟩
  obtain ⟨x, hx⟩ := realize r hfin hf
  let s := Idele.split K (Idele.modulus K x)
  have : mk K (s / x) ∈ modOne K := by
    simp [mem_modOne, s]
  obtain ⟨z, hz, he⟩ := hr this
  have he' : mk K (z / (s / x)) = 1 := by rw [map_div, he, div_self']
  obtain ⟨a, ha⟩ := (mk_eq_one _).mp he'
  have hrel (v : Place K) : ‖algebraMap K v.Comp a.val‖ * ‖(s v).val‖ =
      ‖(z v).val‖ * Real.exp (r v) := by
    have he'' : Idele.principal K a * s = z * x := by simp [ha, div_eq_mul_inv, mul_assoc]
    have := congrArg (fun b : Idele K => ‖(b v).val‖) he''
    simpa [hx] using this
  refine ⟨a, fun y hy v => ?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s v).ne_zero)
  rw [norm_mul, mul_right_comm, hrel, mul_comm _ (Real.exp _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hz' : z.val ∈ Adele.body K R := ⟨hz.1, hz.2.le⟩
  rw [Adele.mem_body K hB.le] at hy
  rw [Adele.mem_body K hR.le] at hz'
  cases v with
  | finite v =>
    simp only [s, Idele.split_finite, Units.val_one, norm_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz'.1 v)).trans (hy.1 v)
  | infinite v =>
    refine (mul_le_mul (hz'.2 v) (hy.2 v) (norm_nonneg _) hR.le).trans ?_
    rw [norm_split r x hx v]
    exact (Real.log_le_iff_le_exp (mul_pos hR hB)).mp hh

/-- Boxes of sufficiently large weighted log-volume both contain a non-zero
principal adele and suffice (via translation) to cover the adele classes. -/
theorem Place.exists_box_bound :
    ∃ C : ℝ, ∀ r : Place K → ℝ, r.HasFiniteSupport →
      (∀ v : FinPlace K, ∃ x, v.toPlace.abv x = Real.exp (r v.toPlace)) →
      C ≤ ∑' v, v.weight * r v →
      (∃ x ≠ 0, ∀ v : Place K, v.abv x ≤ Real.exp (r v)) ∧
      ∀ y : (v : Place K) → v.Comp, (∀ᶠ v in cofinite, y v ∈ v.ring) →
        ∃ x : K, ∀ v, ‖y v - algebraMap K _ x‖ ≤ Real.exp (r v) := by
  obtain ⟨B, hB, hc⟩ := Adele.exists_body_cover K
  obtain ⟨C, hC⟩ := scale_cover K (max B 1) (hB.trans_le (le_max_left ..))
  refine ⟨C, fun r hr hf hh => ?_⟩
  obtain ⟨a, ha⟩ := hC r hr hf hh
  constructor
  · refine ⟨a, a.ne_zero, fun v => ?_⟩
    have ho : 1 ∈ Adele.body K (max B 1) := by
      rw [Adele.mem_body K (by positivity)]
      simp
    simpa [Place.norm_algebraMap] using ha _ ho v
  · intro y hy
    let z : Adele K := ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hc (algebraMap K _ a.val⁻¹ * z)
    refine ⟨a * x, fun v => ?_⟩
    change ‖z v - _‖ ≤ _
    simpa [mul_sub, mul_inv_cancel_left₀ (show algebraMap K v.Comp a.val ≠ 0 from by simp)]
      using ha _ (Adele.body_mono K (le_max_left ..) hx) v

end OAI.NumberTheory.Langlands
