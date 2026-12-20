module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Integral scalars and arrows between columns

In a lawful chart, the scalars acting integrally on a given frame form
a subfield. In a column chart they act integrally on every column if so on
the single-column frame.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {C : Sheet} {K : Type*} [Field K] [C.Linear K]

section
variable {S : Shell C} {d : Chart S ℝ} {A : S.F}

private theorem sca_unit (X : C.Ob) {k : K} (hk : k ≠ 0) :
    (X.sca k).Iso ∧ (X.sca k).inv = X.sca k⁻¹ := by
  have l : X.sca k⁻¹ ⊚ X.sca k = X.id := by
    rw [← Ob.sca_mul, inv_mul_cancel₀ hk, Ob.sca_one]
  have r : X.sca k ⊚ X.sca k⁻¹ = X.id := by
    rw [← Ob.sca_mul, mul_inv_cancel₀ hk, Ob.sca_one]
  have h : (X.sca k).Iso :=
    ⟨Arr.mono_of_left_inv (by rw [(X.sca_on k).src]; exact l),
      Arr.epi_of_right_inv (by rw [(X.sca_on k).tgt]; exact r)⟩
  exact ⟨h, h.inv_eq_of_right (by simp) (by simpa using r)⟩

theorem Integral.isom_sca {k : K}
    (h : d.Integral A A ((S.η A).sca k)) (hd : d.Law) (hk : k ≠ 0) :
    d.Isom A A ((S.η A).sca k) :=
  h.isom hd (sca_unit _ hk).1 le_rfl

namespace Law

/-- The field of scalars acting integrally at a fixed frame. -/
@[expose] def integralScalars (hd : d.Law) (a : S.Ok A) (K : Type*) [Field K] [C.Linear K] :
    Subfield K where
  carrier := {k | d.Integral A A ((S.η A).sca k)}
  zero_mem' := by simpa using hd.integral_zero a a
  one_mem' := by simpa using hd.integral_id a
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro k l hk hl
    rw [Ob.sca_add]
    exact hk.add hd hl
  neg_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro k hk
    rw [Ob.sca_neg]
    exact hk.neg hd
  mul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro k l hk hl
    rw [Ob.sca_mul]
    exact hk.comp hd hl
  inv_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro k hk
    by_cases h : k = 0
    · subst k
      rwa [inv_zero]
    rw [← (sca_unit _ h).2]
    exact ((hk.isom_sca hd h).inv hd).toIntegral

theorem integral_sca_ratCast (hd : d.Law) (a : S.Ok A) (q : ℚ) :
    d.Integral A A ((S.η A).sca (q : K)) :=
  SubfieldClass.ratCast_mem (hd.integralScalars a K) q

theorem integral_sca_rat [C.Linear ℚ] (hd : d.Law) (a : S.Ok A) (q : ℚ) :
    d.Integral A A ((S.η A).sca q) := by
  simpa using hd.integral_sca_ratCast (K := ℚ) a q

end Law

namespace Stable

variable {ι : Type*} [Finite ι] {s : C.Stack ι} {a : ι → S.F}

theorem integral_sca_iff (hs : d.Stable s a A) (hd : d.Law) (k : K) :
    d.Integral A A ((S.η A).sca k) ↔
      ∀ i, d.Integral (a i) (a i) ((S.η (a i)).sca k) := by
  have h (i) :
      (S.η A).sca k ⊚ s.inc i = s.inc i ⊚ (S.η (a i)).sca k := by
    rw [Arr.sca_comp k (hs.inc i).on.tgt, Arr.comp_sca k (hs.inc i).on.src]
  rw [hs.integral_iff_inc hd hs.ok ((S.η A).sca_on k)]
  simp only [h]
  constructor
  · intro H i
    have he := (hs.pr i).comp hd (H i)
    rwa [← Arr.comp_assoc, s.pr_inc, hs.part, Arr.id_comp] at he
    simp
  · exact fun hh i => (hs.inc i).comp hd (hh i)

end Stable
end

namespace Columns
variable {W : C.Ob} {d : Chart W.columnShell ℝ} (hc : d.Columns)
include hc

theorem stable (a : W.Col) : d.Stable a.stack (fun _ => W.oneCol) a :=
  ⟨trivial, rfl, hc.inc a, hc.pr a⟩

variable (hd : d.Law)
include hd

theorem isom_compare (a b : W.Col) {ι : Type*} [Finite ι]
    (e : ι ≃ a.I) (e' : ι ≃ b.I) :
    d.Isom a b ((a.stack.reindex e).compare (b.stack.reindex e')) :=
  ((hc.stable a).reindex e).isom_compare hd ((hc.stable b).reindex e')

theorem integral_mat (a b : W.Col) {f : b.I → a.I → C.Arr}
    (h : ∀ j i, d.Integral W.oneCol W.oneCol (f j i)) :
    d.Integral a b (a.stack.mat b.stack f) :=
  (hc.stable a).integral_mat hd (hc.stable b) h

theorem integral_colsMap (ι : Type) [Finite ι] {x : C.Arr}
    (h : d.Integral W.oneCol W.oneCol x) :
    d.Integral (W.colsCol ι) (W.colsCol ι) (W.colsMap W ι x) :=
  (hc.stable (W.colsCol ι)).integral_diag hd (hc.stable (W.colsCol ι)) fun _ => h

theorem integral_sca (a : W.Col) {k : K}
    (h : d.Integral W.oneCol W.oneCol (W.sca k)) :
    d.Integral a a (a.total.sca k) :=
  ((hc.stable a).integral_sca_iff hd k).mpr fun _ => h

variable {ι κ : Type} [Finite ι] [Finite κ]
    (h : ∀ k : K, d.Integral W.oneCol W.oneCol (W.sca k))
include h

theorem integral_mtrx (M : Matrix κ ι K) :
    d.Integral (W.colsCol ι) (W.colsCol κ) (W.mtrx M) :=
  hc.integral_mat hd (W.colsCol ι) (W.colsCol κ) (fun _ _ => h _)

theorem integral_row (f : ι → K) :
    d.Integral (W.colsCol ι) W.oneCol (W.row f) :=
  (hc.stable (W.colsCol ι)).integral_desc hd trivial (fun _ => h _)

theorem integral_col (f : ι → K) :
    d.Integral W.oneCol (W.colsCol ι) (W.col f) :=
  (hc.stable (W.colsCol ι)).integral_lift hd trivial (fun _ => h _)

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart
