module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Frames on the full horizontal object

All coefficients sampled at any nonnegative shift. At base elliptic the
projection reads as the first coordinate (using the matching face frame).
At base Tate identify the frame with the Lie frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames

open _root_.CategoryTheory CategoryTheory Limits P4 Log Common SampleSeed Lambda Module

variable [HighOn] {C : Context} (P : Pool C)

section

variable (Y : SampleSeed) (n : ℕ)

omit [HighOn] in
lemma bc_det : (Y.bc n).det ≠ 0 := by
  intro h
  simpa [h] using Y.bc_norm n

def panelFrame : Frame (P.D (Y.primary n)) Y.coeff.ι where
  arch :=
    { col i := P.cCol (Y.primary n) ((Y.bc n).col i)
      row i := P.cRow (Y.primary n) ((Y.bc n)⁻¹ i)
      col_row_self i := (P.cCol_dual (Y.primary n) (Y.bc n) (bc_det Y n) i i).trans (ite_eq_left rfl)
      col_row_ne {i j} h :=
        (P.cCol_dual (Y.primary n) (Y.bc n) (bc_det Y n) i j).trans (ite_eq_right h)
      total := P.cCol_complete (Y.primary n) (Y.bc n) (bc_det Y n) }
  fin p := (P.jetD (Y.primary n) p).onBasis (Y.bp n p)

lemma panel_support : (panelFrame P Y n).Support P.supp where
  obj := P.overD _
  acol _ := P.cCol_over _ _
  arow _ := P.cRow_over _ _
  fcol p i := (P.jetD_over (Y.primary n) p).col (Y.bp n p i)
  frow p i := (P.jetD_over (Y.primary n) p).row ((Y.bp n p).coord i)

open P3.Vol in
/-- Supported frame on the full horizontal object. -/
def panel : Canvas (P.D (Y.primary n)) Y.coeff.ι P.supp where
  frame := panelFrame P Y n
  supp := panel_support P Y n
  mild :=
    { col i y x := ScaledWeight.tame
        (Pool.shows_cCol C (Y.primary n) ((Y.bc n).col i)).good.tame ⟨P, y, x⟩
      row i y x := ScaledWeight.tame
        (Pool.shows_cRow C (Y.primary n) ((Y.bc n)⁻¹ i)).good.tame ⟨P, y, x⟩ }

lemma panel_arch (i) :
    (panel P Y n).frame.arch.col i = P.cCol (Y.primary n) ((Y.bc n).col i) := rfl

lemma panel_fin (p i) :
    ((panel P Y n).frame.fin p).col i = (P.jetD (Y.primary n) p).col (Y.bp n p i) := rfl

end

section

omit [HighOn]

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

lemma cCol_projJ (u : Y.primary.obj.ι → ℂ) (w : Y.Lie)
    (h : Y.per u = Y.lieExtend ℂ w) :
    P.cCol Y.primary u ≫ (P.projJ _).real =
      (P.archLie Y.emptyMotive).col w := by
  apply (P.archLie Y.emptyMotive).row_ext
  intro l
  rw [Category.assoc, Pool.projJ_archLie_row, Columns.col_row, Pool.cCol,
    P.pathCol_period Y.emptyMotive _ l ((l w) • 1)]
  · rw [← Pool.thetaMap_apply, map_rat_smul, map_one]; rfl
  · intro γ
    change l w • (1 : ℂ) = Y.lieDualOver ℂ l (Y.per u)
    rw [h, GS.lieDualOver_lieExtend, Algebra.smul_def, mul_one]

lemma jetD_projJ (p : Nat.Primes) (u : Y.primary.dR p) (w : Y.Lie)
    (h : Y.cofLieChart p (Y.primary.tan p u) = Y.lieExtend ℚ_[p] w) :
    (P.jetD Y.primary p).col u ≫ (P.projJ _).finite p =
      (P.finLie Y.emptyMotive p).col w := by
  rw [Pool.jetD_projJ, Pool.finLie_col, OneMotive.cofLieChart_empty,
    ← h, LinearEquiv.symm_apply_apply]

lemma lie_support {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie) :
    (P.lieFrame Y b).Support P.supp where
  obj := P.overJ _
  acol i := P.archLie_col_over Y.emptyMotive (b i)
  arow i := P.archLie_row_over Y.emptyMotive (b.coord i)
  fcol p i := by
    rw [Pool.lieFrame_fin_col, Pool.finLie_col_basis]
    exact (P.jetJ_over Y.primary p).col _
  frow p i := by
    rw [Pool.lieFrame_fin_row, Pool.finLie_row_basis]
    exact (P.jetJ_over Y.primary p).row _

end

section Ell

variable (E : EC ℚ)

/-- Lie frame (supported on the same pool). -/
def face : Canvas (P.J ((ell E).primary 0)) Unit P.supp where
  frame := P.lieFrame E.toGS (frames.ellBase E).gen
  supp := lie_support P E.toGS _
  mild := P.mild_lieFrame E.toGS _

lemma proj_arch :
    (panel P (ell E) 0).frame.arch.col (idx E 0) ≫
      (P.projJ ((ell E).primary 0)).real = (face P E).frame.arch.col () :=
  cCol_projJ P E.toGS _ _ (frames.ellBase E).project_c

lemma proj_fin (p) :
    ((panel P (ell E) 0).frame.fin p).col (idx E 0) ≫
      (P.projJ ((ell E).primary 0)).finite p = ((face P E).frame.fin p).col () :=
  jetD_projJ P E.toGS p _ _ ((frames.ellBase E).project_p p)

lemma proj_arch_zero :
    (panel P (ell E) 0).frame.arch.col (idx E 1) ≫
      (P.projJ ((ell E).primary 0)).real = 0 :=
  (cCol_projJ P E.toGS _ 0
    ((frames.ellBase E).project_c_zero.trans (map_zero _).symm)).trans
      (Columns.col_zero _)

lemma proj_fin_zero (p) :
    ((panel P (ell E) 0).frame.fin p).col (idx E 1) ≫
      (P.projJ ((ell E).primary 0)).finite p = 0 :=
  (jetD_projJ P E.toGS p _ 0
    (((frames.ellBase E).project_p_zero p).trans (map_zero _).symm)).trans
      (Columns.col_zero _)

end Ell

section Tate

def unitIso : tate.primary 0 ≅ (GS.Gm ℚ).primary :=
  ObjectProperty.isoMk _ GS.Gm.cofIso

def toLie : P.D (tate.primary 0) ⟶ P.J (GS.Gm ℚ).primary :=
  P.mapD unitIso.hom ≫ P.projJ _

instance : IsIso (toLie P) := by
  rw [toLie, ← P.projJ_mapJ]
  have := proj_iso P (tate.primary 0) Coeff.DRWeights.tate
  change IsIso (P.projJ _ ≫ P.funJ.map unitIso.hom)
  infer_instance

lemma toLie_arch :
    (panel P tate 0).frame.arch.col () ≫ (toLie P).real =
      (P.lieFrame (GS.Gm ℚ) frames.tateBase.gen).arch.col () := by
  have decomp : (toLie P).real = (P.mapD unitIso.hom).real ≫ (P.projJ _).real :=
    (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ).map_comp ..
  rw [panel_arch, decomp, ← Category.assoc, Pool.cCol_mapD]
  exact cCol_projJ P _ _ _ frames.tateBase.project_c

lemma toLie_fin (p) :
    ((panel P tate 0).frame.fin p).col () ≫ (toLie P).finite p =
      ((P.lieFrame (GS.Gm ℚ) frames.tateBase.gen).fin p).col () := by
  have decomp : (toLie P).finite p = (P.mapD unitIso.hom).finite p ≫ (P.projJ _).finite p :=
    (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map_comp ..
  rw [panel_fin, decomp, Pool.jetD_mapD_assoc]
  exact jetD_projJ P _ p _ _ (frames.tateBase.project_p p)

end Tate

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
