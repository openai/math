module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

/-!
# Indicator flags on rank lattices

Wrappers for the `OAI.NumberTheory.HeckeWeil.AR` API. These can help e.g. when rewriting,
avoiding some defeq issues with `Obj (F L)` versus `L`. For levels of flags,
`cut x t` still has type `Obj (F L)`. In particular if using
`indic (cut x t)`, it helps to specify `(L := L)` or to use `ind` directly.

No simp attributes, to avoid interference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] (U V : L)

lemma indic_inf : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf ..

lemma indic_sup : indic (U ⊔ V) = indic U ⊔ indic V := ind_sup ..

lemma indic_bot : indic (⊥ : L) = 0 := ind_bot

lemma indic_top : indic (⊤ : L) = anchor 1 := ind_top

lemma indic_inj : indic U = indic V ↔ U = V := ind_inj

lemma indic_mono : Monotone (indic (L := L)) := ind_mono

lemma indic_le_iff : indic U ≤ indic V ↔ U ≤ V := by
  rw [← inf_eq_left, ← indic_inf, indic_inj, inf_eq_left]

lemma indic_nonneg : 0 ≤ indic U := ind_nonneg _

lemma indic_le_one : indic U ≤ anchor 1 := ind_le_one _

lemma len_indic : len (indic U) = len U := len_ind _

lemma size_sq_indic : size (indic U) ^ 2 = len U := size_sq_ind _

lemma size_indic : size (indic U) = √(len U) := by
  rw [← size_sq_indic, Real.sqrt_sq (size_nonneg _)]

lemma size_indic_le : size (indic U) ≤ √(total L) := by
  rw [size_indic]
  exact Real.sqrt_le_sqrt (len_le_total _)

lemma dist_sq_indic : dist (indic U) (indic V) ^ 2 = dist U V := dist_sq_ind ..

lemma pair_indic : pair (indic U) (indic V) = len (U ⊓ V) := pair_ind ..

lemma gap_indic : gap (indic U) (indic V) = gap U V := gap_ind ..

lemma isInd_indic : IsInd (indic U) := isInd_ind _

@[fun_prop] lemma continuous_indic : Continuous (indic (L := L)) := continuous_ind

lemma cut_indic (t : ℝ) :
    (cut (indic U) t : L) = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ :=
  cut_ind ..

lemma cut_indic_of_mem {t : ℝ} (h : 0 < t) (h' : t ≤ 1) :
    (cut (indic U) t : L) = U :=
  cut_ind_of_mem _ h h'

end OAI.NumberTheory.BSD.RADCOM
