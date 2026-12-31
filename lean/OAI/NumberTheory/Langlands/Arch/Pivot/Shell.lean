module

public import OAI.NumberTheory.Langlands.Arch.Pivot
public import OAI.NumberTheory.Langlands.Arch.Bridge
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.LocalIwasawaIntegral

/-!
# Shell integrability via the pivot region
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Pivot

open MGL _root_.MeasureTheory

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Modulus pays for growth on sorted diagonals. -/
private lemma pays (a : Fin n → Kˣ) (m : Monotone (fun i => uvol (a i))) :
    borelDelta a ^ 2 * diagWeight a ≤
      max (detNorm (diag a)) (detNorm (diag a))⁻¹ := by
  let x i := uvol (a i)
  have xp (i) : 0 < x i := uvol_pos _
  let S i := Finset.univ.filter (fun j : Fin n => i < j)
  let D i := ∏ j ∈ S i, (x i / x j)
  have small i T (sub : T ⊆ S i) : (∏ j ∈ T, (x i / x j)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun j _ => (div_pos (xp i) (xp j)).le)
      (fun j hj => (div_le_one (xp j)).mpr (m (Finset.mem_filter.mp (sub hj)).2.le))
  have ds i : D i ≤ 1 := small i _ (fun _ h => h)
  have dp i : 0 < D i := Finset.prod_pos (fun j _ => div_pos (xp i) (xp j))
  have dt : detNorm (diag a) = ∏ i, x i := by
    change uvol (det (diag a)) = _
    rw [det_diag, map_prod]
  by_cases h : ∃ k, 1 ≤ x k
  · obtain ⟨k, hk⟩ := h
    refine le_trans ?_ (le_max_left ..)
    rw [dt, borelDelta_apply, diagWeight, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _) (le_trans (xp i).le (le_max_left ..))) ?_
    intro i _
    change D i ^ 2 * max (x i) (x i)⁻¹ ≤ x i
    rcases le_or_gt 1 (x i) with l | l
    · rw [max_eq_left ((inv_le_one_of_one_le₀ l).trans l)]
      exact mul_le_of_le_one_left (xp i).le (pow_le_one₀ (dp i).le (ds i))
    · have mem : k ∈ S i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (fun ge => l.not_ge (hk.trans (m ge)))⟩
      have d : D i ≤ x i := by
        unfold D
        rw [← Finset.mul_prod_erase _ _ mem]
        exact (mul_le_of_le_one_right (div_nonneg (xp i).le (xp k).le)
          (small i _ (Finset.erase_subset ..))).trans (div_le_self (xp i).le hk)
      rw [max_eq_right (l.le.trans ((one_le_inv₀ (xp i)).mpr l.le)),
        ← div_eq_mul_inv, div_le_iff₀ (xp i), ← pow_two]
      exact pow_le_pow_left₀ (dp i).le d _
  · push Not at h
    refine le_trans ?_ (le_max_right ..)
    have d : (∏ i, D i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (dp i).le) (fun i _ => ds i)
    refine (mul_le_of_le_one_left (diagWeight_pos a).le
      (pow_le_one₀ (borelDelta_pos a).le d)).trans ?_
    rw [dt, diagWeight, ← Finset.prod_inv_distrib]
    exact le_of_eq (Finset.prod_congr rfl (fun i _ =>
      max_eq_right ((h i).le.trans ((one_le_inv₀ (xp i)).mpr (h i).le))))

private lemma gain (a : Fin n → Kˣ) (m : Monotone (fun i => uvol (a i)))
    {B t p ε : ℝ} (hb : max (detNorm (diag a)) (detNorm (diag a))⁻¹ ≤ B)
    (ht : 0 < t) (eq : p/2 - 1 = 2 * t) (e : ε * p = t/2) :
    (borelDelta a)⁻¹ * majorant ε a ^ p ≤
      B ^ t * diagWeight a ^ (-(t/2)) := by
  have d := borelDelta_pos a
  have w := diagWeight_pos a
  have h := Real.rpow_le_rpow (by positivity) ((pays a m).trans hb) ht.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity))
  rw [majorant, Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul d.le, ← Real.rpow_mul w.le,
    ← Real.rpow_neg_one, ← Real.rpow_add d, Real.mul_rpow (sq_nonneg _) w.le,
    ← Real.rpow_natCast_mul d.le, mul_assoc, ← Real.rpow_add w]
  push_cast
  rw [show -1 + 1/2 * p = 2 * t by linarith, e, show t + -(t/2) = t/2 by ring]

private def zone (B : ℝ) : Set (MGL n K) :=
  {g | max (detNorm g) (detNorm g)⁻¹ ≤ B}

variable [MeasurableSpace K] [BorelSpace K]

private lemma integral_pivot (F : MGL n K → ℂ) (cont : Continuous F)
    (est : ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K), u ∈ box n K →
      ∀ a, Monotone (fun i => uvol (a i)) → ∀ k : maxK n K,
        ‖F (u.val * diag a * k.val)‖ ≤ C * majorant ε a)
    {p B : ℝ} (hp : 2 < p) (hb : 0 ≤ B) :
    IntegrableOn (fun g => ‖F g‖ ^ p) (region n K ∩ zone B) (localHaar n K) := by
  have s : MeasurableSet (region n K ∩ zone B) :=
    closed_region.measurableSet.inter
      (measurableSet_le (continuous_detNorm.measurable.max
        continuous_detNorm.measurable.inv) measurable_const)
  have hp' : 0 < p := by linarith
  let t := (p/2 - 1)/2
  have ht : 0 < t := by unfold t; linarith
  let ε := (t/2)/p
  obtain ⟨C, hC, H⟩ := est ε (by unfold ε; positivity)
  let du : Measure (unip n K) := Measure.haar
  let da : Measure (Fin n → Kˣ) := Measure.haar
  let dk : Measure (maxK n K) := Measure.haar
  obtain ⟨c, h⟩ := exists_borel_uak du da dk (localHaar n K)
  have hc := h.pos_c
  have E := h.equiv ((cont.norm.rpow_const (p := p) (fun _ => .inr hp'.le)).stronglyMeasurable.indicator s)
  rw [← integrable_indicator_iff s, E.integrable_iff]
  have ia := integrable_diagWeight_rpow da (half_pos ht)
  have iu : Integrable ((box n K).indicator (fun _ => (1:ℝ))) du :=
    (integrable_indicator_iff compact_box.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact compact_box)
  refine ((((ia.mul_prod iu).comp_snd dk).const_mul (c * C ^ p * B ^ t))).mono'
    E.right (.of_forall ?_)
  rintro ⟨k, a, u⟩
  simp only [Subgroup.coe_subtype, smul_eq_mul]
  have := diagWeight_pos a
  have := borelDelta_pos a
  by_cases mem : u.val * diag a * k.val ∈ region n K ∩ zone B
  swap
  · have z : 0 ≤ (box n K).indicator (fun _ => (1:ℝ)) u :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) u
    rw [Set.indicator_of_notMem mem, mul_zero, norm_zero]
    positivity
  obtain ⟨bu, m⟩ := pivot mem.1
  have b := mem.2
  have un : detNorm u.val = 1 := by
    change uvol (det u.val) = _
    rw [det_of_mem_unip u.property, map_one]
  simp only [zone, Set.mem_ofPred_eq, map_mul, un, detNorm_of_mem_maxK k.property, one_mul, mul_one] at b
  rw [Set.indicator_of_mem mem, Set.indicator_of_mem bu, mul_one,
    Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ c * (borelDelta a)⁻¹ * (C * majorant ε a) ^ p := by
      gcongr
      exact H u bu a m k
    _ = c * C ^ p * ((borelDelta a)⁻¹ * majorant ε a ^ p) := by
      rw [Real.mul_rpow hC (majorant_pos _ _).le]; ring
    _ ≤ _ := by
      rw [mul_assoc (c * C ^ p) (B ^ t)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact gain a m b ht (by unfold t; ring) (div_mul_cancel₀ _ hp'.ne')

public lemma integral_shell (F : MGL n K → ℂ) (cont : Continuous F)
    (est : ∀ ε > 0, ∀ H : Set (MGL n K), IsCompact H →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ H, ∀ a, Monotone (fun i => uvol (a i)) →
        ∀ k : maxK n K, ‖F (g * diag a * k.val)‖ ≤ C * majorant ε a)
    {p r : ℝ} (hp : 2 < p) (hr : 0 < r) :
    IntegrableOn (fun g => ‖F g‖ ^ p) {g | ‖(det g).val‖ ∈ Set.Ioc r 1} (localHaar n K) := by
  let B := max 1 (r ^ absDegree K)⁻¹
  let S (w) := (weyl K w * ·) ⁻¹' (region n K ∩ zone B)
  suffices i : IntegrableOn (fun g => ‖F g‖ ^ p) (⋃ w, S w) (localHaar n K) by
    refine i.mono_set (fun g hg => ?_)
    obtain ⟨w, m⟩ := cover g
    refine Set.mem_iUnion.mpr ⟨w, m, ?_⟩
    simp only [zone, Set.mem_ofPred_eq, map_mul, detNorm_of_mem_maxK (weyl_mem_maxK _), one_mul]
    have eq : detNorm g = ‖(det g).val‖ ^ absDegree K := by
      change uvol (det g) = _
      rw [uvol_eq_modulus, coe_modulus]
    rw [eq]
    exact max_le_max (pow_le_one₀ (norm_nonneg _) hg.2)
      (inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hg.1.le _))
  refine integrableOn_finite_iUnion.mpr (fun w => ?_)
  let l := weyl K w
  have i : IntegrableOn (fun g => ‖F (l⁻¹ * g)‖ ^ p) (region n K ∩ zone B) (localHaar n K) := by
    refine integral_pivot (fun g => F (l⁻¹ * g)) (cont.comp (continuous_const.mul continuous_id)) ?_ hp
      (le_trans zero_le_one (le_max_left ..))
    intro ε e
    have c : Continuous (fun u : unip n K => l⁻¹ * u.val) := by fun_prop
    obtain ⟨C, h, b⟩ := est ε e _ (compact_box.image c)
    refine ⟨C, h, fun u m a ma k => ?_⟩
    simpa only [mul_assoc] using b _ ⟨u, m, rfl⟩ a ma k
  simpa [S, l, Function.comp_def] using
    ((measurePreserving_mul_left (localHaar n K) l).integrableOn_comp_preimage
      (measurableEmbedding_mulLeft _)).mpr i

end OAI.NumberTheory.Langlands.Arch.Pivot
