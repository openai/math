module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tab
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Iris

/-!
# Splitting tabs and measures

Summing over a finite code. Tabs under mass normalization.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory Filter Set

variable {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [Fintype I] (c : Ω → I) (m : ∀ i, MeasurableSet (c ⁻¹' {i}))
    {f : Ω → ℝ}

omit [MeasurableSpace Ω] [Fintype I] in
lemma code_univ : ⋃ i, c ⁻¹' {i} = univ := by ext; simp

include m in
lemma split_integral (h : ∀ i, IntegrableOn f (c ⁻¹' {i}) ν) :
    ∫ z, f z ∂ν = ∑ i, ∫ z in c ⁻¹' {i}, f z ∂ν := by
  rw [← integral_iUnion_fintype m _ h, code_univ, setIntegral_univ]
  intro i j d
  exact Set.disjoint_left.mpr fun _ hi hj => d ((show _ = i from hi).symm.trans hj)

include m in
lemma split_tab {a : I → ℝ} (nn : ∀ z, 0 ≤ f z)
    (h : ∀ i, Tab (ν.restrict (c ⁻¹' {i})) (a i) f) :
    Tab ν (∑ i, a i) f := by
  have e : ∀ i, IntegrableOn f (c ⁻¹' {i}) ν := fun i => (h i).integrable
  exact {
    val := nn
    integrable := by simpa [code_univ] using integrableOn_finite_iUnion.mpr e
    pay := (split_integral c m e).trans_le (Finset.sum_le_sum fun i _ => (h i).pay)
  }

lemma frame_tab {w x : ℝ} (h : ν univ = ENNReal.ofReal x) (p : 0 < x)
    (e : Tab ν (w * x) f) :
    Tab (frame ν) w f where
  val := e.val
  pay := integral_frame_le h p e.pay
  integrable := e.integrable.smul_measure (by rw [h,ENNReal.inv_ne_top]; positivity)

lemma replace_tab {g : Ω → ℝ} {a} (h : Tab ν a f) (nn : ∀ z, 0 ≤ g z)
    (e : f =ᵐ[ν] g) : Tab ν a g where
  val := nn
  integrable := h.integrable.congr e
  pay := (integral_congr_ae e).symm.trans_le h.pay

include m in
/-- A code with large mass, meeting the target and affordable after selection. -/
lemma select_tab [IsFiniteMeasure ν] {s : Set Ω}
    {a b r : ℝ} (h : Tab ν a f) (p : 0 < b) (q : 0 ≤ r)
    (e : Fintype.card I * r + a/b < ν.real s) :
    ∃ i, (∃ z ∈ s, c z = i) ∧
      r < (ν.restrict (c ⁻¹' {i})).real univ ∧
      Tab (frame (ν.restrict (c ⁻¹' {i}))) b f := by
  have split :
      ν.real s = ∑ i, ν.real (s ∩ (c ⁻¹' {i})) := by
    simpa [setIntegral_const, measureReal_restrict_apply (m _),inter_comm]
      using split_integral c m (ν := ν.restrict s) (f := fun _ => (1:ℝ))
        (fun _ => (integrable_const _).integrableOn)
  have go : ∑ i, (r + (∫ z in c ⁻¹' {i}, f z ∂ν) / b)
      < ∑ i, ν.real (s ∩ (c ⁻¹' {i})) := by
    rw [← split,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.sum_div,← split_integral c m (fun _ => h.integrable.integrableOn)]
    exact lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right h.pay p.le)) e
  obtain ⟨i,_,g⟩ := Finset.exists_lt_of_sum_lt go
  have l : r < ν.real (s ∩ (c ⁻¹' {i})) :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (div_nonneg (integral_nonneg h.val) p.le)) g
  have u : ν.real (s ∩ (c ⁻¹' {i})) ≤ (ν.restrict (c ⁻¹' {i})).real univ := by
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact measureReal_mono inter_subset_right
  refine ⟨i,?_,l.trans_le u, frame_tab (ofReal_measureReal (measure_ne_top _ _)).symm
    (q.trans_lt (l.trans_le u)) ⟨h.val,h.integrable.integrableOn,?_⟩⟩
  · have d : (s ∩ (c ⁻¹' {i})).Nonempty := by
      refine nonempty_iff_ne_empty.mpr (fun hh => ?_)
      rw [hh,measureReal_empty] at l
      exact not_lt_of_ge q l
    obtain ⟨z,a,b⟩ := d
    exact ⟨_,a,b⟩
  · rw [← div_le_iff₀' p]
    exact (le_add_of_nonneg_left q).trans (g.le.trans u)


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
