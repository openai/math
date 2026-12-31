module

public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Tw
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.DG.Induct
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Mass and phase estimates on twisted complexes

Exact functors preserve the filtration of a complex by cells. This gives
mass bounds in both directions, and phase bounds. Applies in particular to
`cpx`. We use `tw.single D (A.term i)` (defeq `cpx.single C (A.cell i)`).
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory Limits DG

universe u

variable {D : DGCat} {C : TriCat} {F : (tw D).Obj ⥤ C}

namespace TriCat

/-- Built by successively extending by the indicated finite family of cells,
in some order. -/
inductive FilteredBy : {I : Type u} → [Fintype I] → (I → C) → C → Prop
  | empty {I} [Fintype I] {A X} (h : IsEmpty I) (z : IsZero X) :
      FilteredBy (I := I) A X
  | step {I J} [Fintype I] [Fintype J] {A X Y} (i : I)
      (e : J ≃ {k // k ≠ i}) (t : C.ext Y X (A i))
      (rest : FilteredBy (fun j => A (e j)) Y) : FilteredBy A X

lemma Exact.filtered_tw (hf : @Exact (tw D).triCat C F) (A : (tw D).Obj) :
    FilteredBy (fun i => C.shift (F.obj (tw.single D (A.term i))) (A.shift i)) (F.obj A) := by
  classical
  induction A using (measure (fun B : (tw D).Obj ↦ Fintype.card B.idx)).wf.induction with
  | h A ih =>
    cases isEmpty_or_nonempty A.idx
    · exact .empty ‹_› (hf.isZero (tw.isZero_of_empty A))
    obtain ⟨x, B, e, t, s, f, c, hc⟩ := tw.peel A
    have lt : Fintype.card B.idx < Fintype.card A.idx := by
      rw [Fintype.card_congr e]
      exact Fintype.card_subtype_lt (x := x) (fun h ↦ h rfl)
    have k := (hf c.tri).ext
    rw [hc] at k
    apply FilteredBy.step x e (Y := F.obj B)
    · apply k.rot
      let g := tw.shift (tw.single D (A.term x)) (A.shift x - 1)
      exact (C.susp_shift' ..).of_iso
        (F.mapIso g.tri_iso.some ≪≫ (hf.shift ..).some).symm (Iso.refl _)
    · simpa only [t, s] using ih B lt

namespace FilteredBy

variable {I : Type u} [Fintype I] {A : I → C} {X : C}

lemma extends_cellwise (h : FilteredBy A X) (p : C → Prop) (zero : ∀ Y, IsZero Y → p Y)
    (ext : ∀ {Y Z W}, C.ext Y Z W → p Y → p W → p Z) (hp : ∀ i, p (A i)) : p X := by
  induction h with
  | empty _ z => exact zero _ z
  | step i e t _ ih => exact ext t (ih fun _ => hp _) (hp i)

private lemma split_sum (f : I → ℝ) (i : I) {J : Type u} [Fintype J] (e : J ≃ {k // k ≠ i}) :
    ∑ k, f k = (∑ j, f (e j)) + f i := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f i, add_comm]
  exact congrArg (· + _) (Fintype.sum_equiv e _ _ fun _ => rfl).symm

lemma subadd (h : FilteredBy A X) (f : C → ℝ) (zero : ∀ Y, IsZero Y → f Y = 0)
    (ext : ∀ {Y Z W}, C.ext Y Z W → f Z ≤ f Y + f W) :
    f X ≤ ∑ i, f (A i) := by
  induction h with
  | empty _ z => simp [zero _ z]
  | step i e t _ ih =>
    rw [split_sum _ i e]
    exact (ext t).trans (add_le_add_left ih _)

lemma mass (h : FilteredBy A X) (P : Price C) :
    P.mass X ≤ ∑ i, P.mass (A i) :=
  h.subadd _ (fun _ ↦ P.mass_of_isZero) P.mass_triangle

private lemma two_mass (h : FilteredBy A X) (P : Price C) (k : I) :
    2 * P.mass (A k) ≤ P.mass X + ∑ i, P.mass (A i) := by
  induction h with
  | empty _ => exact isEmptyElim k
  | step i e t rest ih =>
    rw [split_sum _ i e]
    by_cases h : k = i
    · rw [h]
      linarith [P.mass_triangle_right t, rest.mass P]
    obtain ⟨j, hj⟩ := e.surjective ⟨k, h⟩
    specialize ih j
    simp only [hj] at ih
    linarith [P.mass_triangle_left t]

lemma mass_cell [DecidableEq I] (h : FilteredBy A X) (P : Price C) (k : I) :
    P.mass (A k) ≤ P.mass X + ∑ i ∈ Finset.univ.erase k, P.mass (A i) := by
  have t := h.two_mass P k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at t
  linarith

end FilteredBy
end TriCat

namespace Price

variable (P : Price C)

lemma mass_intShift (X : C) (n : ℤ) : P.mass (C.shift X n) = P.mass X := by
  induction n using TriCat.shift_ind with
  | h => rw [TriCat.shift_zero]
  | step n => rw [P.mass_susp (C.susp_shift X n)]

lemma mass_tw (hf : @TriCat.Exact (tw D).triCat C F) (A : (tw D).Obj) :
    P.mass (F.obj A) ≤ ∑ i, P.mass (F.obj (tw.single D (A.term i))) := by
  simpa only [mass_intShift] using (hf.filtered_tw A).mass P

lemma mass_tw_cell (hf : @TriCat.Exact (tw D).triCat C F) (A : (tw D).Obj)
    [DecidableEq A.idx] (i : A.idx) :
    P.mass (F.obj (tw.single D (A.term i))) ≤
      P.mass (F.obj A) + ∑ j ∈ Finset.univ.erase i, P.mass (F.obj (tw.single D (A.term j))) := by
  simpa only [mass_intShift] using (hf.filtered_tw A).mass_cell P i

end Price

namespace Cuts

variable (P : Cuts C) {p : ℝ}

private lemma high_intShift (X : C) (n : ℤ) :
    P.High (p + n) (C.shift X n) ↔ P.High p X := by
  induction n using TriCat.shift_ind with
  | h => simp
  | step n => rw [Int.cast_add, Int.cast_one, ← add_assoc, P.high_susp (C.susp_shift _ _)]

lemma high_tw (hf : @TriCat.Exact (tw D).triCat C F) (A : (tw D).Obj)
    (h : ∀ i, P.High (p - A.shift i) (F.obj (tw.single D (A.term i)))) :
    P.High p (F.obj A) :=
  (hf.filtered_tw A).extends_cellwise _ (fun _ => P.high_zero _) P.high_ext fun i => by
    simpa only [sub_add_cancel] using (P.high_intShift _ (A.shift i)).mpr (h i)

private lemma low_intShift (X : C) (n : ℤ) :
    P.Low (p + n) (C.shift X n) ↔ P.Low p X := by
  induction n using TriCat.shift_ind with
  | h => simp
  | step n => rw [Int.cast_add, Int.cast_one, ← add_assoc, P.low_susp (C.susp_shift _ _)]

lemma low_tw (hf : @TriCat.Exact (tw D).triCat C F) (A : (tw D).Obj)
    (h : ∀ i, P.Low (p - A.shift i) (F.obj (tw.single D (A.term i)))) :
    P.Low p (F.obj A) :=
  (hf.filtered_tw A).extends_cellwise _ (fun _ => P.low_zero _) P.low_ext fun i => by
    simpa only [sub_add_cancel] using (P.low_intShift _ (A.shift i)).mpr (h i)

lemma ge_tw (hf : @TriCat.Exact (tw D).triCat C F) (A : (tw D).Obj)
    (h : ∀ i, P.Ge (p - A.shift i) (F.obj (tw.single D (A.term i)))) :
    P.Ge p (F.obj A) :=
  fun _ hp => P.high_tw hf A fun i => h i (sub_lt_sub_right hp _)

end Cuts

end OAI.NumberTheory.Langlands
