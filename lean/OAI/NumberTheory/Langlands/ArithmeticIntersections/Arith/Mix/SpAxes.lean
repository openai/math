module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpSheet
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Common model for all mixed cylinder estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {v : R.Place}

variable (s : Specialization v) (a b : ℝ) (C S : R.Bundle)
variable {W : R.C}

/-- Exhibit a pair of axes as transport of the standard ones by isomorphism. -/
structure Axes (c : C.Cut → Sb W) (r : Sb (v.reduce a b S.obj) → Sb W) where
  iso : IsoA (C.obj ⊗ₒ v.reduce a b S.obj) W
  col (Y) : c Y = iso.hom.push (s.spCol a b C S Y)
  row (U) : r U = iso.hom.push ((tLeft C.obj).sub U)

def stdAxes : Axes s a b C S (s.spCol a b C S) (tLeft C.obj).sub where
  iso := IsoA.refl _
  col _ := (Mor.aid_push _).symm
  row _ := (Mor.aid_push _).symm

variable {s a b C S}

theorem Sheet.column {D} (p : Sheet s C D) (h : width a b ≤ D) (S : R.Bundle) (Y) :
    s.spCol a b C S Y = model (p.lift Y) (v.reduce a b S.obj) := by
  rw [Specialization.spCol, Specialization.spTensor, ← Sb.tensor_top, ← p.tensor h,
    v.assoc_image a b C S, AF.sub_top, Sb.tensor_top]

def Sheets.left (h : Sheets s) (a b : ℝ) (C S : R.Bundle) :
    Axes s a b C S (fun Y => v.lft a b C S (s.sp a b C Y)) (v.rgt a b C S) where
  iso := (tAssoc _ _ _).symm
  col Y := by
    obtain ⟨p⟩ := h C (width a b)
    rw [← p.rep le_rfl, p.column le_rfl]
    simpa only [Sb.tensor_top] using! v.via_lft_image a b C S (p.lift Y)
  row _ := rfl

def Sheets.right (h : Sheets s) (a b : ℝ) (C S : R.Bundle) :
    Axes s a b C S (fun Y => v.rgt a b S C (s.sp a b C Y)) (v.lft a b S C) where
  iso := (tBraid ..).trans (tSwapRight ..)
  col Y := by
    obtain ⟨p⟩ := h C (width a b)
    rw [← p.rep le_rfl, p.column le_rfl]
    let R₀ := v.reduce a b S.obj
    change v.rgt a b S C ((v.reduce a b).sub (p.lift Y)) =
      ((tBraid C.obj R₀).hom ≫ₐ _).push ((tRight R₀).sub (p.lift Y))
    rw [v.via_rgt_image, Mor.seq_push, ← Sb.tensor_top, Sb.braid_push_tensor]
  row U := by
    change _ = ((tBraid ..).hom ≫ₐ _).push _
    rw [Mor.seq_push, ← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top]
    rfl

namespace Axes

variable {c : C.Cut → Sb W} {r : Sb (v.reduce a b S.obj) → Sb W}
  (f : Axes s a b C S c r)
include f

theorem is_local : v.IsLocal W :=
  ((v.isLocal_reduce a b S.obj).tensor_left _).of_epic f.iso.hom_epic

theorem mixed (e : v.Eval) (Y Z U V) :
    e.gap (c Y ⊓ r U) (c Z ⊔ r V) =
      e.gap (s.spCol a b C S Y ⊓ (tLeft C.obj).sub U)
        (s.spCol a b C S Z ⊔ (tLeft C.obj).sub V) := by
  rw [f.col, f.row, f.col, f.row, ← f.iso.hom_monic.push_inf, ← Mor.push_sup,
    e.gap_gc ((v.isLocal_reduce ..).tensor_left _) f.is_local, f.iso.hom_monic.pull_push]

theorem row_mono : Monotone r := by
  intro U V h
  rw [f.row, f.row]
  exact f.iso.hom.push_mono (AF.sub_mono _ h)

theorem row_bot : r ⊥ = ⊥ := by rw [f.row, AF.sub_bot, Mor.push_bot]

theorem row_top : r ⊤ = ⊤ := by rw [f.row, AF.sub_top, Mor.push_top, f.iso.hom_epic.range]

variable [s.Good]

theorem col_mono : Monotone c := by
  intro Y Z h
  rw [f.col, f.col]
  exact f.iso.hom.push_mono (Mor.push_mono _ (s.sp_mono _ _ _ (AF.sub_mono _ h)))

theorem col_bot : c ⊥ = ⊥ := by
  rw [f.col, Specialization.spCol, Specialization.spTensor, AF.sub_bot,
    Specialization.sp_bot, Mor.push_bot, Mor.push_bot]

theorem col_top : c ⊤ = ⊤ := by
  rw [f.col, Specialization.spCol, Specialization.spTensor, AF.sub_top,
    Specialization.sp_top, Mor.push_top, (tAssoc ..).hom_epic.range, Mor.push_top,
    f.iso.hom_epic.range]

variable [SlopeTensor R] [EvalRank]

theorem model_gap {D} (p : Sheet s C D) (hd : width a b < D) (e : v.Eval) (Y Z U V) :
    e.gap (c Y ⊓ r U) (c Z ⊔ r V) =
      e.gap (model (p.lift Y) (V.proj.push U).obj)
        (model (p.lift Z) (V.proj.push U).obj) := by
  rw [f.mixed, p.column hd.le, p.column hd.le]
  exact (p.pure Y hd).mixed e (p.pure Z hd) (v.killed_reduce ..) U V

end Axes

theorem Sheets.natural [s.Good] [SlopeTensor R] [EvalRank] (h : Sheets s)
    (C : R.Bundle) {a' b'} (S T : R.Bundle)
    (g : Mor (v.reduce a b S.obj) (v.reduce a' b' T.obj))
    (Y U) :
    (C.obj ◁ₐ g).push (s.spCol a b C S Y ⊓ (tLeft C.obj).sub U) =
      s.spCol a' b' C T Y ⊓ (tLeft C.obj).sub (g.push U) := by
  obtain ⟨D, hd⟩ := exists_gt (max (width a b) (width a' b'))
  obtain ⟨p⟩ := h C D

  rw [p.column ((le_max_left ..).trans hd.le), p.column ((le_max_right ..).trans hd.le)]
  exact (p.pure Y hd).natural
    ((v.killed_reduce ..).mono (le_max_left ..)) ((v.killed_reduce ..).mono (le_max_right ..))
    g U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix
