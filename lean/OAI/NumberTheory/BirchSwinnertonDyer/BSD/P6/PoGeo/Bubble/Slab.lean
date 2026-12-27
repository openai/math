module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral

/-!
# Thin slabs cost quadratically little volume

Given a slab of complex thickness `r` in one chart-coordinate, find
a smooth nonnegative majorant of its indicator with integral `O(r²)`.
We work with Plate integrals, tested against arbitrary fixed forms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open Topology

namespace BSD.P6.PoGeo.Bubble

open Plate MeasureTheory Module

variable {X : Type} [TopologicalSpace X] {C : Scene X}

namespace Patch

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

lemma chart_le {e : OpenPartialHomeomorph E X}
    (he : (Salon E).Map C e)
    {n} {b : Basis (Fin n) ℝ E} (hb : (Turn.std E).axis = Axis.ofBasis b)
    {a : C.Form} (ha : C.Test a)
    {K : Set E} (hK : IsCompact K) (hs : K ⊆ e.source) (ht : C.supp a ⊆ e '' K)
    {B : ℝ} (hB : ∀ u ∈ K, ‖Blade.eval (List.ofFn b) ((Room E).pull C e a u)‖ ≤ B) :
    ‖C.integral a‖ ≤ B * b.addHaar.real K := by
  classical
  let d : (Room E).Form := fun u => if u ∈ e.source then (Room E).pull C e a u else 0
  have hd u (hu : u ∈ e.source) : d u = (Room E).pull C e a u := _root_.ite_eq_left hu
  have hz u (hu : u ∉ K) : d u = 0 := by
    by_cases h : u ∈ e.source
    · rw [hd u h, Stage.pull_apply, C.eq_zero_of_notMem_supp (a := a), map_zero]
      intro k
      obtain ⟨v, hv, hvu⟩ := ht k
      obtain rfl := e.injOn (hs hv) h hvu
      exact hu hv
    · exact _root_.ite_eq_right h
  have hdK : (Room E).supp d ⊆ K := (Room E).supp_subset hK.isClosed hz
  have htd : (Room E).Test d := by
    refine Stage.test_of_subset hK hdK fun u hu =>
      ((ha.good _).pull (he.hol (hs hu)).smooth).congr ?_
    filter_upwards [e.open_source.mem_nhds (hs hu)] with v hv using (hd _ hv).symm
  have hi : Stage.roomInt b d = C.integral a := by
    rw [← Stage.Orientation.integral_room b htd, ← hb]
    exact (Salon E).integral_change C e.open_source e.injOn
      (fun _ hu => he.hol hu) (fun _ hu => (he.localIso hu).toLocalIso.bijective)
      htd ha (hdK.trans hs) (ht.trans (image_mono hs)) hd
  rw [← hi, Stage.roomInt, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_
    intro u hu
    rw [hd u (hs hu)]
    exact hB u hu
  · intro u hu
    rw [hz u hu, map_zero]

lemma chart_weight {e : OpenPartialHomeomorph E X}
    (he : (Salon E).Map C e)
    {a : C.Form} (ha : C.Test a)
    {K : Set E} (hK : IsCompact K) (hs : K ⊆ e.source)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L, IsCompact L → L ⊆ K →
      ∀ w : X → ℝ, C.Smooth (Room ℝ) w → (∀ x, |w x| ≤ 1) →
      tsupport w ⊆ e '' L → ‖C.integral (w • a)‖ ≤ B * μ.real L := by
  obtain ⟨b, hb⟩ := (Turn.std E).axis.exists_ofBasis
  have h : ContinuousOn (fun u => Blade.eval (List.ofFn b) ((Room E).pull C e a u)) K := by
    intro u hu
    have hd := (Stage.good_room_iff.mp ((ha.good _).pull (he.hol (hs hu)).smooth)).continuousAt
    exact (Blade.eval (List.ofFn b)).continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
      hd.continuousWithinAt
  obtain ⟨B, hBp, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ u ∈ K, ‖Blade.eval (List.ofFn b) ((Room E).pull C e a u)‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn h
    exact ⟨max B 0, le_max_right .., fun u hu => (hB u hu).trans (le_max_left ..)⟩
  let r := Measure.addHaarScalarFactor b.addHaar μ
  refine ⟨B * r, by positivity, fun L hL hl w hw hw' hsupp => ?_⟩
  have hh : b.addHaar.real L = r * μ.real L := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul b.addHaar μ]
    simp [measureReal_def, Measure.smul_apply, r]
  rw [mul_assoc, ← hh]
  refine chart_le he hb (ha.weight hw) hL (hl.trans hs)
    ((C.supp_weight ..).trans (inter_subset_left.trans hsupp)) ?_
  intro u hu
  rw [Stage.pull_weight, Stage.weight_apply,
    show w (e u) • ((Room E).pull C e a u) =
      (w (e u) : ℂ) • ((Room E).pull C e a u) from rfl,
    map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw' _)).trans (hB u (hl hu))

end Chart

variable {ι : Type} [Fintype ι]

lemma thin_measure {K : Set (ι → ℂ)} (hK : IsCompact K) (i : ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r > (0 : ℝ),
      volume.real (K ∩ {u | ‖u i‖ ≤ r * 3}) ≤ B * r ^ 2 := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let T := ∏ _j ∈ Finset.univ.erase i, volume.real (closedBall (0 : ℂ) R)
  have hT : 0 ≤ T := Finset.prod_nonneg (fun _ _ => measureReal_nonneg)
  refine ⟨volume.real (closedBall (0 : ℂ) 3) * T, mul_nonneg measureReal_nonneg hT,
    fun r hr => ?_⟩
  let K' (j : ι) := closedBall (0 : ℂ) (if j = i then r * 3 else R)
  have hk : IsCompact (univ.pi K') := isCompact_univ_pi fun j => isCompact_closedBall ..
  have sub : K ∩ {u | ‖u i‖ ≤ r * 3} ⊆ univ.pi K' := by
    rintro u ⟨hu, hui⟩ j -
    unfold K'; rw [mem_closedBall, dist_zero_right]
    split
    · subst j; exact hui
    have e := hR hu
    rw [mem_closedBall, dist_zero_right] at e
    exact (norm_le_pi_norm ..).trans e
  refine (measureReal_mono sub hk.measure_lt_top.ne).trans_eq ?_
  rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : K' i = closedBall 0 (r * 3) := by simp [K']
  rw [hi, Measure.addHaar_closedBall_mul_of_pos _ _ hr, Complex.finrank_real_complex,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_comm _ (r^2), ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp [K', (Finset.mem_erase.mp hj).1, measureReal_def]

end Patch

/-- Families of thin sets admitting smooth majorants of integral `O(r²)`
against the fixed measure (form) `a`. -/
def Thin (C : Scene X) (a : C.Form) (S : ℝ → Set X) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r > (0 : ℝ),
    ∃ w : X → ℝ, C.Smooth (Room ℝ) w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x ∈ S r, 1 ≤ w x) ∧ ‖C.integral (w • a)‖ ≤ B * r ^ 2

namespace Thin

variable {a : C.Form} {ι : Type}

lemma empty : Thin C a (fun _ => ∅) :=
  ⟨0, le_rfl, fun _ _ =>
    ⟨0, C.smooth_const _, fun _ => le_rfl, fun _ h => h.elim, by simp⟩⟩

lemma union {S T : ℝ → Set X} (hs : Thin C a S) (ht : Thin C a T) :
    Thin C a (fun r => S r ∪ T r) := by
  obtain ⟨B₁, h₁, hB₁⟩ := hs
  obtain ⟨B₂, h₂, hB₂⟩ := ht
  refine ⟨B₁ + B₂, add_nonneg h₁ h₂, fun r hr => ?_⟩
  obtain ⟨u, hu, nu, eu, bu⟩ := hB₁ r hr
  obtain ⟨v, hv, nv, ev, bv⟩ := hB₂ r hr
  refine ⟨u+v, hu.add hv, fun x => add_nonneg (nu x) (nv x), ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (eu x hx).trans (le_add_of_nonneg_right (nv x))
    · exact (ev x hx).trans (le_add_of_nonneg_left (nu x))
  · rw [add_smul, map_add, add_mul]
    exact (norm_add_le ..).trans (add_le_add bu bv)

lemma finite {S : ι → ℝ → Set X} [Finite ι] (hs : ∀ i, Thin C a (S i)) :
    Thin C a (fun r => ⋃ i, S i r) := by
  classical
  have claim (s : Finset ι) : Thin C a (fun r => ⋃ i ∈ s, S i r) := by
    induction s using Finset.induction_on with
    | empty => simpa using (empty (a := a))
    | @insert i s _ ih =>
      simp only [Finset.set_biUnion_insert]
      exact union (hs i) ih
  let := Fintype.ofFinite ι
  simpa using claim Finset.univ

end Thin

namespace Patch
variable {ι : Type} [Fintype ι]

lemma thin_slab {P : Patch X ι}
    (he : (Salon (ι → ℂ)).Map C P.chart)
    {a : C.Form} (ha : C.Test a)
    (i : ι) : Thin C a (fun r => P.slab r i) := by
  obtain ⟨K, hK, hi, hk⟩ := exists_compact_between (isCompact_closedBall ..) P.chart.open_source P.sub
  obtain ⟨B₁, h₁, hB₁⟩ := chart_weight he ha hK hk volume
  obtain ⟨B₂, h₂, hB₂⟩ := thin_measure hK i
  refine ⟨B₁ * B₂, mul_nonneg h₁ h₂, fun r hr => ?_⟩
  let L := K ∩ {u | ‖u i‖ ≤ r * 3}
  have hL : IsCompact L := hK.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hh : ∀ x ∈ P.slab r i, P.chart '' L ∈ 𝓝 x := by
    rintro _ ⟨u, ⟨hu, (hui : ‖u i‖ ≤ _)⟩, rfl⟩
    rw [← P.chart.map_nhds_eq (P.sub hu)]
    apply image_mem_map
    exact inter_mem (mem_interior_iff_mem_nhds.mp (hi hu))
      (((continuous_apply i).norm.tendsto u) (ge_mem_nhds (by linarith)))
  obtain ⟨w, hw, bw, _, sw, ew⟩ := C.cutoff_compact (P.compact_slab ..) hh
  refine ⟨w, hw, fun x => (bw x).1, fun x hx => (ew x hx).self_of_nhds.ge, ?_⟩
  rw [mul_assoc]
  exact (hB₁ L hL inter_subset_left w hw
    (fun x => (abs_of_nonneg (bw x).1).le.trans (bw x).2) sw).trans
      (mul_le_mul_of_nonneg_left (hB₂ r hr) h₁)

end Patch

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
