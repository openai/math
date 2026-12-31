module

public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
public import OAI.NumberTheory.Langlands.Conjugate
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# More properties of the joint family of local factors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EulerData

open Filter

variable {F : Type} [Field F] [NumberField F]

variable (D E : EulerData F) (v : Place F)

@[simp] lemma localFactor_one : (1 : EulerData F).localFactor v = 1 := by cases v <;> simp

@[simp] lemma localFactor_mul :
    (D * E).localFactor v = D.localFactor v * E.localFactor v := by cases v <;> simp

lemma localFactor_prod {ι : Type*} (s : Finset ι) (d : ι → EulerData F) :
    (∏ i ∈ s, d i).localFactor v = ∏ i ∈ s, (d i).localFactor v := by
  cases v <;> simp [localFinite_prod, localInfinite_prod]

lemma localFactor_translate (w : ℂ) :
    (D.translate w).localFactor v = (D.localFactor v).translate w := by
  cases v <;> simp [localFinite_translate, localInfinite_translate]

lemma localFactor_bar :
    D.bar.localFactor v = (D.localFactor v).conjugate := by
  cases v <;> simp [localFinite_bar, localInfinite_bar]

lemma ord_localFactor_nonpos (s : ℂ) : (D.localFactor v).ord s ≤ 0 := by
  cases v
  · exact D.ord_localFinite_nonpos s _
  · exact MerUnits.ord_ofShifts_nonpos _ s

variable {D}

lemma HasContinuation.eventually_localFactor_ne_zero (h : D.HasContinuation) :
    ∀ᶠ s in comap Complex.re atTop, ∀ v, D.localFactor v s ≠ 0 := by
  obtain ⟨a, ha⟩ := h.exists_growth
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop a), D.eventually_pos_shifts]
    with s hs hs'
  rintro (w|w)
  · exact ha.localFinite_ne_zero w hs
  · apply (MerUnits.ord_eq_zero_iff ..).mp
    exact MerUnits.ord_ofShifts_eq_zero fun μ hμ => hs' μ (D.mem_shifts.mpr ⟨w, hμ⟩)

lemma HasContinuation.eventually_hasProd_localFactor (h : D.HasContinuation) :
    ∀ᶠ s in comap Complex.re atTop,
      HasProd (fun v => D.localFactor v s) ((D.archFactor * D.L) s) := by
  obtain ⟨a, ha⟩ := h.exists_growth
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a + 1)),
      h.eventually_localFactor_ne_zero, h.eventually_L_ne_zero] with s hs hv hl
  rw [MerUnits.mul_apply_right _ hl, mul_comm]
  apply Place.equivSum.symm.hasProd_iff.mp
  apply HasProd.sum
  · exact h.hasProd ha hs
  · rw [D.archFactor_eq_prod, MerUnits.prod_apply]
    · exact hasProd_fintype _
    · exact fun w _ => ((MerUnits.ord_eq_zero_iff ..).mpr (hv (.infinite w))).ge

end OAI.NumberTheory.Langlands.EulerData
