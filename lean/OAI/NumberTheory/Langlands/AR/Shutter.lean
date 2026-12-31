module

public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.Win.WinStrict

/-!
# Rectangle windows

Given a generic cut `U`, we use also the subwindow it defines by specialization.
This is a handy carrier for the jets in restriction diagrams. It gives us an
absolute object with the full cut and a number of arrows with various targets,
instead of having to encode the cut only by its images in different places.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} (R : AR n) (v : I) {X Y : R.C}

def shutter (U : Sb (R.gen X)) : Win (R.L v) :=
  (R.sp_strict v U).isSub.obj

def shutterIncl (U : Sb (R.gen X)) : Mor (R.shutter v U) (R.win v X) :=
  (R.sp_strict v U).isSub.incl

theorem shutterLaw (U : Sb (R.gen X)) : Win.Law (R.shutter v U) (rk U) :=
  (R.sp_strict v U).law_isSub_obj (R.win_law v X).toExact

theorem shutterMonic (U : Sb (R.gen X)) : (R.shutterIncl v U).Monic :=
  (R.sp_strict v U).isSub.short.monic

theorem shutterMono (U : Sb (R.gen X)) (a b) :
    ((R.shutterIncl v U).seg a b).Monic :=
  (R.sp v U a b).incl_monic

theorem shutterRange (U : Sb (R.gen X)) (a b) :
    ((R.shutterIncl v U).seg a b).range = R.sp v U a b :=
  (R.sp v U a b).range_incl

/-- The arrow for an emission with target `Y`. -/
def flash (U : Sb (R.gen X)) (f : Mor X Y) : Mor (R.shutter v U) (R.win v Y) :=
  R.shutterIncl v U ≫ₐ (R.win v).map f

theorem flash_range (U : Sb (R.gen X)) (f : Mor X Y) (a b) :
    ((R.flash v U f).seg a b).range = ((R.winAt v a b).map f).push (R.sp v U a b) := by
  rw [flash, Mor.seg_seq, Mor.range_seq, shutterRange]
  rfl

open Classical in
/-- A total assignment of induced arrows, to be used when U projects into V. -/
def beam (U : Sb (R.gen X)) (V : Sb (R.gen Y)) (f : Mor X Y) :
    Mor (R.shutter v U) (R.shutter v V) :=
  if h : (R.flash v U f).range ≤ (R.shutterIncl v V).range then
    (R.shutterMonic v V).lift _ h
  else 0

variable {U : Sb (R.gen X)} {V : Sb (R.gen Y)} {f : Mor X Y}

theorem beam_incl (h : (R.gen.map f).push U ≤ V) :
    R.beam v U V f ≫ₐ R.shutterIncl v V = R.flash v U f := by
  rw [beam, dite_eq_left _, Mor.Monic.lift_seq]
  rw [Sb.seg_le_iff]
  intro a b
  rw [Sb.seg_range, Sb.seg_range, shutterRange, flash_range]
  exact R.sp_naturalAt v f h a b

variable {Z : R.C} {g : Mor Y Z} {j : Mor X Z}

theorem flash_seq
    (he : (R.win v).map f ≫ₐ (R.win v).map g = (R.win v).map j) :
    R.flash v U f ≫ₐ (R.win v).map g = R.flash v U j := by
  rw [flash, flash, Mor.seq_assoc, he]

theorem beam_flash (h : (R.gen.map f).push U ≤ V)
    (he : (R.win v).map f ≫ₐ (R.win v).map g = (R.win v).map j) :
    R.beam v U V f ≫ₐ R.flash v V g = R.flash v U j := by
  rw [flash, ← Mor.seq_assoc, R.beam_incl v h]
  exact R.flash_seq v he

theorem beam_seq {W : Sb (R.gen Z)}
    (hf : (R.gen.map f).push U ≤ V)
    (hg : (R.gen.map g).push V ≤ W)
    (hj : (R.gen.map j).push U ≤ W)
    (he : (R.win v).map f ≫ₐ (R.win v).map g = (R.win v).map j) :
    R.beam v U V f ≫ₐ R.beam v V W g = R.beam v U W j := by
  apply (R.shutterMonic v W).cancel.mp
  rw [Mor.seq_assoc, R.beam_incl v hg, R.beam_flash v hf he, R.beam_incl v hj]

variable {W : Sb (R.gen X)} {i : Mor X X}

theorem beam_include (h : (R.gen.map i).push U ≤ W) (hi : (R.win v).map i = aid _) :
    R.beam v U W i ≫ₐ R.shutterIncl v W = R.shutterIncl v U := by
  rw [R.beam_incl v h, flash, hi, Mor.seq_aid]

theorem beam_aid (h : (R.gen.map i).push U ≤ U) (hi : (R.win v).map i = aid _) :
    R.beam v U U i = aid _ :=
  (R.shutterMonic v U).cancel.mp (by rw [R.beam_include v h hi, Mor.aid_seq])

theorem beam_monic (h : (R.gen.map i).push U ≤ W) (hi : (R.win v).map i = aid _) (a b) :
    ((R.beam v U W i).seg a b).Monic :=
  (Win.monic_iff _).mp (Mor.Monic.of_seq (g := R.shutterIncl v W) (by
    rw [R.beam_include v h hi]; exact R.shutterMonic v U)) a b

theorem beam_range (h : (R.gen.map i).push U ≤ W) (hi : (R.win v).map i = aid _) (a b) :
    ((R.shutterIncl v W).seg a b).push ((R.beam v U W i).seg a b).range = R.sp v U a b := by
  rw [← Mor.range_seq, ← Mor.seg_seq, R.beam_include v h hi, shutterRange]

open Classical in
/-- A total assignment of comparison arrows for coincident rectangles. -/
def hook (U W : Sb (R.gen X)) (a b) :
    Mor (R.shutter v U a b) (R.shutter v W a b) :=
  if h : ((R.shutterIncl v U).seg a b).range ≤ ((R.shutterIncl v W).seg a b).range then
    (R.shutterMono v W a b).lift _ h
  else 0

variable {a b : ℝ}

theorem hook_incl (h : R.sp v U a b ≤ R.sp v W a b) :
    R.hook v U W a b ≫ₐ (R.shutterIncl v W).seg a b = (R.shutterIncl v U).seg a b := by
  rw [hook, dite_eq_left _, Mor.Monic.lift_seq]
  rw [shutterRange, shutterRange]
  exact h

theorem hook_monic (h : R.sp v U a b ≤ R.sp v W a b) :
    (R.hook v U W a b).Monic :=
  Mor.Monic.of_seq (g := (R.shutterIncl v W).seg a b) (by
    rw [R.hook_incl v h]; exact R.shutterMono ..)

theorem hook_flash (h : R.sp v U a b ≤ R.sp v W a b) (f : Mor X Y) :
    R.hook v U W a b ≫ₐ (R.flash v W f).seg a b = (R.flash v U f).seg a b := by
  rw [flash, flash, Mor.seg_seq, Mor.seg_seq, ← Mor.seq_assoc, R.hook_incl v h]

end OAI.NumberTheory.Langlands.AR
