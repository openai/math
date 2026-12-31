module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Combining trials with scalars

In particular, splice whole legal trials according to a sector table.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement

open CategoryTheory.Langlands
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

section
variable {C : Ac.{0}} [Tensor C] {J : Type} [Finite J] {X Y : C}
  (e : J → Mor (tUnit C) (tUnit C))

def splice (f : J → Mor X Y) : Mor X Y :=
  ∑ᶠ j, (tLUnit X).inv ≫ₐ e j ⊗ₐ f j ≫ₐ (tLUnit Y).hom

theorem splice_legal [Nonempty J] {good : C → Prop} {S L I : Type}
    {A B : Ports C} {F : Tensor.Format S I} {s}
    {f : J → L → I → Mor A.obj B.obj}
    (h : ∀ j : J, Legal good A B F s (f j) (L := L)) :
    Legal good A B F s (fun l i => splice e (fun j => f j l i)) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨(h j).source, (h j).target, (h j).scores, fun l i => Runs.finsum fun k => ?_⟩
  have hs : Runs .one .one (e k) := .forward fun x => x.elim
  exact Runs.seq (.rewire (.symm (.lunit A)))
    (.seq (.tensor hs ((h k).runs _ _)) (.rewire (.lunit B)))

end

open Arith

variable {R : Arith} [SlopeTensor R] [Grouping R] {J : Type} [Finite J]
  {u : R.Place} [u.Central] {v : J → R.Place} [∀ j, (v j).Central]

set_option backward.isDefEq.respectTransparency.types false in
/-- Sector selectors through `resL`, for simultaneous use on all trial entries. -/
theorem sectorSelectors [DecidableEq J] (h : u.Groups v) :
    ∃ e : J → Mor (tUnit u.L) (tUnit u.L),
      (∀ i j, u.resL (v j) (e i) = if i = j then aid _ else 0) ∧
      ∀ (X Y : R.B) (f : J → Mor (u.atL X) (u.atL Y)) (j : J),
        u.resL (v j) (splice e f) = u.resL (v j) (f j) := by
  choose e he using fun i : J => h.exists_resL (X := tUnit _) (Y := tUnit _)
    (fun j => if i = j then aid _ else 0)
  refine ⟨e, he, fun X Y f j => ?_⟩
  let := Fintype.ofFinite J
  have H := h.sector j
  unfold splice
  rw [finsum_eq_sum_of_fintype]
  refine (H.resLFun.map_sum _ _).trans ?_
  rw [Finset.sum_eq_single j _ (by simp)]
  · dsimp only [Place.SectorOf.resLFun]
    rw [H.resL_seq, H.resL_seq, H.resL_tensor, he, ite_eq_left rfl, ← H.resL_aid,
      ← H.resL_tensor, ← H.resL_seq, ← H.resL_seq]
    erw [tLUnit_nat]
    simp
  · intro i _ hij
    dsimp only [Place.SectorOf.resLFun]
    rw [H.resL_seq, H.resL_seq, H.resL_tensor, he, ite_eq_right hij, zero_tMap]
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PlaceSupplement
