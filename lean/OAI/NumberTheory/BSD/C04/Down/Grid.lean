module

public import OAI.NumberTheory.BSD.C04.Down.Project
import OAI.NumberTheory.BSD.C04.Indep
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Grid filling; triangle areas

A cut represented using a subset of age axes can be filled by a finite grid
of full tests, restricting each remaining axis to a prefix of relative
depth reciprocal to its grid size. See `DownRep.cut_eq_grid`.

Mass calculations `ageMeasure_yTriangle` and `ageMeasure_uTriangle`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

namespace OAI.NumberTheory.BSD.C04

variable {ι : Type} {h : ℝ} {a : ι → ℝ}

/-- A down-set dependent on `u` and only the axes in `S`. -/
def Age.DependsOn (s : LowerSet (Age ι)) (S : Set ι) : Prop :=
  ∀ ⦃x y : Age ι⦄, x.1 = y.1 → (∀ i ∈ S, x.2 i = y.2 i) → x ∈ s → y ∈ s

lemma Age.dependsOn_iff (s : LowerSet (Age ι)) (S : Set ι) :
    Age.DependsOn s S ↔
      ∃ s₀ : LowerSet (Age S), s = agePull Subtype.val s₀ := by
  classical
  constructor
  · intro hs
    let ext : Age S → Age ι := fun x =>
      (x.1, fun i => if h : i ∈ S then x.2 ⟨i,h⟩ else 0)
    have hm : Monotone ext := by
      intro x y h
      refine ⟨h.1, fun i => ?_⟩
      dsimp [ext]
      split
      · exact h.2 _
      exact le_rfl
    refine ⟨⟨ext ⁻¹' s.carrier, fun _ _ h => s.2 (hm h)⟩, ?_⟩
    apply SetLike.ext; intro x
    change _ ↔ ext (ageRes _ x) ∈ s
    constructor
    · refine hs rfl (fun i hi => ?_)
      simp [ext, hi]
    · refine hs rfl (fun i hi => ?_)
      simp [ext, hi]
  · rintro ⟨s₀, rfl⟩ x y h hxy
    have : ageRes (Subtype.val : S → ι) x = ageRes Subtype.val y :=
      Prod.ext h (funext fun i => hxy _ i.property)
    rw [mem_agePull, mem_agePull, this]
    exact id

private lemma grid_axis_univ {x : ℝ} (hx : 0 < x) : axisMeasure x univ = 1 := by
  rw [axisMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]

private lemma grid_axis_prefix {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hle : t ≤ x) :
    (axisMeasure x).real (Iio t) = x⁻¹ * t := by
  have : Iio t ∩ Ioo 0 x = Ioo 0 t :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hle⟩⟩
  rw [measureReal_def, axisMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iio, this, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le),
    ENNReal.toReal_ofReal ht]

def Age.gridClip (S : Set ι) (a : ι → ℝ) (m : ℕ) : LowerSet (Age ι) where
  carrier := {x | ∀ i, i ∉ S → x.2 i < a i / m}
  lower' := fun _ _ h hx i hi => lt_of_le_of_lt (h.2 i) (hx i hi)

lemma Age.mem_gridClip {S : Set ι} {m : ℕ} {x : Age ι} :
    x ∈ Age.gridClip S a m ↔ ∀ i, i ∉ S → x.2 i < a i / m := Iff.rfl

variable [Fintype ι]

lemma ageMeasure_gridClip (S : Set ι) (m : ℕ) (hm : 0 < m)
    (ha : ∀ i, 0 < a i) {s : LowerSet (Age ι)} (hs : Age.DependsOn s S) :
    (ageMeasure h a).real ((s ⊓ Age.gridClip S a m : LowerSet (Age ι)).carrier) =
    (ageMeasure h a).real s / (m : ℝ) ^ Nat.card ↥(Sᶜ) := by
  classical
  obtain ⟨s₀, rfl⟩ := (Age.dependsOn_iff ..).mp hs
  let e := Equiv.Set.sumCompl S
  let t := univ.pi (fun i : ↥(Sᶜ) => Iio (a i / m))
  have hc : (Age.gridClip S a m).carrier =
      {x : Age ι | (fun j => x.2 (e (Sum.inr j))) ∈ t} := by
    ext x
    exact ⟨fun h i _ => h i.1 i.2, fun h i hi => h (i := ⟨i,hi⟩) trivial⟩
  have ht (i : ↥(Sᶜ)) :
      (axisMeasure (a (e (Sum.inr i))) (Iio (a i / m))).toReal = (m : ℝ)⁻¹ := by
    change (axisMeasure (a i)).real _ = _
    rw [grid_axis_prefix (ha _) (div_nonneg (ha _).le (by positivity))
        (div_le_self (ha _).le (by exact_mod_cast hm)),
      div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (ha _).ne', one_mul]
  change _ = ((ageMeasure h a) (ageRes (Subtype.val : S → ι) ⁻¹' s₀.carrier)).toReal / _
  rw [ageMeasure_preimage_ageRes _ Subtype.val_injective (fun i _ => ha i)]
  change (ageMeasure h a (ageRes (e ∘ Sum.inl) ⁻¹' s₀.carrier ∩
    (Age.gridClip S a m).carrier)).toReal = _
  rw [hc, ageMeasure_split, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp_rw [ht]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card,
    inv_pow, div_eq_mul_inv]
  rfl

namespace DownRep

/-- Grid filling. `S` marks the fixed axes. Representation varies over
the grid on each remaining axis, assuming the cut at `s` is common (`C`).
(In our application this follows from dependence only on `S`.) Clip to relative-depth `1 / m` prefixes
on those remaining axes, each bounded by a cut depending only on the particular label
there, independent for the `m` label choices. Then `C` is filled exactly
by the clipped cuts as the grid point varies.

Thus, e.g., a simplex using only marked axes is covered by joined full
tests at cost in threshold tending to zero with large `m`. -/
theorem cut_eq_grid {L : Type*} [RankLat L]
    (S : Set ι) (m : ℕ) (hm : 0 < m) (ha : ∀ i, 0 < a i)
    {J : ↥(Sᶜ) → Type*} (hJ : ∀ i, Nat.card (J i) = m)
    (D : ((i : ↥(Sᶜ)) → J i) → DownRep h a L)
    {s : LowerSet (Age ι)} (hs : Age.DependsOn s S)
    {C : L} (hc : ∀ x, (D x).cut s = C)
    (hp : ∀ i : ↥(Sᶜ), ∃ p : J i → L, iSupIndep p ∧
      ∀ x, (D x).cut (Age.yPrefix i.1 (a i / m)) ≤ p (x i)) :
    C = ⨆ x, (D x).cut (s ⊓ Age.gridClip S a m) := by
  classical
  have : ∀ i, Finite (J i) := fun i =>
    (Nat.card_pos_iff.mp (by rw [hJ i]; exact hm)).2
  let := fun i => Fintype.ofFinite (J i)
  let f := fun x => (D x).cut (s ⊓ Age.gridClip S a m)
  have hf : iSupIndep f := by
    apply iSupIndep_of_separating
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! ee
      exact hxy (funext ee)
    obtain ⟨p, hpi, hx⟩ := hp i
    refine ⟨J i, fun z => z i, p, hi, hpi, fun z => le_trans ?_ (hx z)⟩
    unfold f
    rw [← inf_eq_left, ← cut_inf]
    congr 1
    rw [inf_eq_left]
    refine le_trans inf_le_right ?_
    intro v hv
    exact Age.mem_gridClip.mp hv _ i.2
  have hl (x) : len (f x) = len C / (m : ℝ) ^ Nat.card ↥(Sᶜ) := by
    rw [← hc x]
    unfold f
    rw [(D x).len_cut, (D x).len_cut s]
    exact (congrArg (_ * ·) (ageMeasure_gridClip S m hm ha hs)).trans
      (mul_div_assoc ..).symm
  symm
  refine hf.iSup_eq_of_len (fun x => ?_) ?_
  · unfold f
    rw [← hc x, cut_inf]
    exact inf_le_left
  have hcF : Fintype.card ((i : ↥(Sᶜ)) → J i) = m ^ Nat.card ↥(Sᶜ) := by
    rw [Fintype.card_pi]
    simp only [← Nat.card_eq_fintype_card, hJ, Finset.prod_const,
      Finset.card_univ]
  simp_rw [hl]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcF, Nat.cast_pow,
    mul_div_cancel₀ _ (by positivity)]

end DownRep

private lemma triangle_meas (t : ℝ) :
    MeasurableSet {x : ℝ × ℝ | x.1 + x.2 < t} :=
  measurableSet_lt (measurable_fst.add measurable_snd) measurable_const

lemma axisMeasure_triangle {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 0 ≤ t) (ha : t ≤ A) (hb : t ≤ B) :
    ((axisMeasure A).prod (axisMeasure B)).real {x | x.1 + x.2 < t} =
      t ^ 2 / (2 * A * B) := by
  let s := {x : ℝ × ℝ | x.1 + x.2 < t}
  have hm : MeasurableSet s := triangle_meas t
  let f := fun x => (axisMeasure B (Prod.mk x ⁻¹' s)).toReal
  have hf : EqOn f ((Ioo 0 t).indicator (fun x => B⁻¹ * (t - x))) (Ioo 0 A) := by
    intro x hx
    have hp : Prod.mk x ⁻¹' s = Iio (t - x) :=
      Set.ext (fun y => show x + y < t ↔ y < t - x from lt_sub_iff_add_lt'.symm)
    unfold f
    rw [hp]
    rcases lt_or_ge x t with h|h
    · rw [indicator_of_mem (show x ∈ Ioo 0 t from ⟨hx.1, h⟩)]
      exact grid_axis_prefix hB (sub_nonneg.mpr h.le)
        ((sub_le_self _ hx.1.le).trans hb)
    · have he : Iio (t - x) ∩ Ioo 0 B = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy =>
          (lt_trans hy.2.1 hy.1).not_ge (sub_nonpos.mpr h)
      rw [indicator_of_notMem (fun hh => h.not_gt hh.2), axisMeasure, Measure.smul_apply,
        Measure.restrict_apply measurableSet_Iio, he, measure_empty, smul_zero, ENNReal.toReal_zero]
  have hsub : Ioo 0 t ∩ Ioo 0 A = Ioo 0 t :=
    inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl ha)
  rw [measureReal_def, Measure.prod_apply hm,
    ← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  change ∫ x, f x ∂axisMeasure A = _
  rw [axisMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le),
    smul_eq_mul, setIntegral_congr_fun measurableSet_Ioo hf, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hsub, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

theorem ageMeasure_uTriangle {i : ι} {t : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 < a i)
    (ht : 0 ≤ t) (hu : t ≤ h) (hi : t ≤ a i) :
    (ageMeasure h a).real {x | x.1 + x.2 i < t} = t ^ 2 / (2 * h * a i) := by
  let : ∀ i, IsProbabilityMeasure (axisMeasure (a i)) := fun i => ⟨grid_axis_univ (ha i)⟩
  have hp : MeasurePreserving (fun x => (x.1, x.2 i)) (ageMeasure h a)
      ((axisMeasure h).prod (axisMeasure (a i))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval (fun i => axisMeasure (a i)) i)
  rw [← axisMeasure_triangle hh (ha i) ht hu hi]
  exact congrArg ENNReal.toReal (hp.measure_preimage (triangle_meas t).nullMeasurableSet)

theorem ageMeasure_yTriangle {i j : ι} {t : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 < a i)
    (hij : i ≠ j) (ht : 0 ≤ t) (hi : t ≤ a i) (hj : t ≤ a j) :
    (ageMeasure h a).real {x | x.2 i + x.2 j < t} = t ^ 2 / (2 * a i * a j) := by
  let e : Fin 2 → ι := ![i, j]
  have he : Function.Injective e := by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hij h).elim
    · exact (hij h.symm).elim
    · rfl
  let : IsProbabilityMeasure (axisMeasure h) := ⟨grid_axis_univ hh⟩
  let μ := fun k => axisMeasure (a (e k))
  have hs : MeasurePreserving Prod.snd (ageMeasure h (a ∘ e)) (Measure.pi μ) :=
    measurePreserving_snd
  have hp : MeasurePreserving (fun x => (x.2 i, x.2 j)) (ageMeasure h a)
      ((axisMeasure (a i)).prod (axisMeasure (a j))) :=
    (measurePreserving_piFinTwo μ).comp
      (hs.comp (measurePreserving_ageRes e he (fun k _ => ha k)))
  rw [← axisMeasure_triangle (ha i) (ha j) ht hi hj]
  exact congrArg ENNReal.toReal (hp.measure_preimage (triangle_meas t).nullMeasurableSet)

theorem ageMeasure_sum_le_two (hh : 0 < h) (ha : ∀ i, 0 < a i)
    (S : Finset ι) (hS : S.card ≤ 2)
    {t : ℝ} (ht : 0 < t) (hsa : ∀ i ∈ S, t ≤ a i) :
    (ageMeasure h a).real {x | ∑ i ∈ S, x.2 i < t} =
      t ^ S.card / S.card.factorial / ∏ i ∈ S, a i := by
  classical
  let : IsProbabilityMeasure (axisMeasure h) := ⟨grid_axis_univ hh⟩
  let : ∀ i, IsProbabilityMeasure (axisMeasure (a i)) := fun i => ⟨grid_axis_univ (ha i)⟩
  let : IsProbabilityMeasure (ageMeasure h a) := by unfold ageMeasure; infer_instance
  obtain hN | hN | hN : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · simp [Finset.card_eq_zero.mp hN, ht]
  · rw [hN]
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hN
    have hp : MeasurePreserving (fun x => x.2 i) (ageMeasure h a) (axisMeasure (a i)) :=
      (measurePreserving_eval (fun i => axisMeasure (a i)) i).comp measurePreserving_snd
    simp only [Finset.sum_singleton, Finset.prod_singleton, Nat.factorial_one, Nat.cast_one,
      pow_one, inv_one, one_mul, div_eq_inv_mul]
    rw [← grid_axis_prefix (ha i) ht.le (hsa i (by simp))]
    exact congrArg ENNReal.toReal (hp.measure_preimage measurableSet_Iio.nullMeasurableSet)
  · rw [hN]
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hN
    simp only [Finset.sum_pair hij, Finset.prod_pair hij]
    rw [ageMeasure_yTriangle hh ha hij ht.le (hsa i (by simp)) (hsa j (by simp))]
    norm_num [Nat.factorial]
    ring

end OAI.NumberTheory.BSD.C04
