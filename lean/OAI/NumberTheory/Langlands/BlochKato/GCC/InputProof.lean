module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.CurveProof
public import OAI.NumberTheory.Langlands.BlochKato.GCC.BookLaw
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Param.FactorMap
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-! # Reciprocity in one position by inflation to the fundamental curve -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

lemma arithmetic_iff (I : Isobar F) (w : ℤ) :
    Arithmetic ι X w I ↔ IsobarMatch ι X.dual (-w) I := by
  simp only [Arithmetic, IsobarMatch, normalizedRoots, FRep.gFrobRoots, FRep.aFrobRoots,
    FRep.roots_dual_eq, FinPlace.gFrob_eq, inv_inv, Int.cast_neg, neg_neg]

namespace Cover

variable {c : Cover K G} {A : Label p G} {D : Exchange G}

private lemma proj_response [PeriodRings]
    (cor : Corresponds ι A c) {Y : Param (KF G e)}
    (h : (A.row e X).Iso Y.rep) (hg : X.Geometric) (hs : X.Semisimple) :
    Y.comp (c.proj e) = response K ι e X := by
  ext x
  calc
    _ = Y.rep.char (c.map e x.2) := by rw [Param.char_rep]; rfl
    _ = (A.row e X).char (c.map e x.2) := by rw [h.char]
    _ = (curveType K ι e X).char x.2 := congrFun (cor e X hg hs).char _
    _ = _ := char_curveType ..

variable [HasCoeff K]


def Correct (c : Cover K G) (D : Exchange G) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} (Y : Param (KF G e)),
    (D.page Y).globalParam K e = Y.dual.comp (c.proj e)

omit [HasLoc K] in
private lemma exists_correct [Corr K] (c : Cover K G) : ∃ D, Correct c D := by
  have H {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} (Y : Param (KF G e)) :=
    Isobar.exists_globalParam (Y.dual.unitary_of_compact.comp (c.proj e))
  exact ⟨⟨fun Y => (H Y).choose⟩, fun Y => (H Y).choose_spec⟩

variable [Stabilizers K] [WeakCorr K] (hD : Correct c D)
include hD

omit [HasLoc K] in
private lemma coeff (Y : Param (KF G e)) :
    (D.page Y).dual.globalParam K e = Y.comp (c.proj e) := by
  rw [Isobar.globalParam_dual, hD, Param.dual_comp, Param.dual_dual]

variable [ParamCorr K]

private lemma phi (Y : Param (KF G e)) :
    D.phi Y = (Y.comp (c.proj e)).locFamily := by
  rw [Exchange.phi, ParamCorr.params K e, coeff hD]

private lemma adjacent [LocMackey K] {E : Type} [Field E] [NumberField E] {d : ClosureHom ℚ E}
    (a : MotionArc G e d) : Adjacent D a where
  res Y b := by rw [phi hD, phi hD, proj_res]; exact Param.locFamily_arc (c.upperArc a) b _
  ind Y b := by rw [phi hD, phi hD, proj_ind]; exact Param.locFamily_ind (c.upperArc a) b _

variable [PeriodRings] [LocalWDData] [Corr K] [LocSM1 K] [LocCompatible K]
  [GeoAPI] [Weak K] [LiftAPI K] [SatakeAPI K] [FinMatch K] [IsobarReciprocity]

private lemma manifest (cor : Corresponds ι A c) {w : ℤ} {Y : Param (KF G e)}
    (h : (A.row e X).Iso Y.rep) (hg : X.Geometric) (hs : X.Semisimple)
    (hw : X.HasWeight ι w) :
    Manifest ι X w (D.page Y) := by
  have hl := proj_response cor h hg hs
  have hp := (match_response K e hg hw).mpr ((coeff hD Y).trans hl)
  have hm : IsobarMatch ι X.dual (-w) (D.page Y) := by
    rw [match_response K e hg.dual hw.dual, hD, response_dual K ι e hg, ← hl, Param.dual_comp]
  refine ⟨fun J => ?_, hp.spec hg hw, hm⟩
  rw [arithmetic_iff]
  exact ⟨fun h => h.unique hm hg.dual hw.dual, fun h => h ▸ hm⟩

variable [FullLocal K] [HasPicard K] [TwistCorr K] [Pu K] [GeoWeightPurity]

private lemma book (ze : Ze K e) (cor : Corresponds ι A c) (full : Full A) :
    Book e ι A D where
  rank Y := by rw [← Isobar.dim K e, hD, Param.dim_comp, Param.dim_dual]
  cusp Y := by
    rw [← Isobar.simple_coeff K e, ← URep.Class.simple_toParam, ← Isobar.globalParam, hD,
      Param.simple_comp_of_denseRange _ _ (c.proj_surjective e).denseRange, Param.simple_dual]
  zero := by
    apply Isobar.globalParam_injective K e
    rw [hD, Isobar.globalParam_zero, Param.dual_zero]
    rfl
  add Y Z := by
    apply Isobar.globalParam_injective K e
    rw [hD, Isobar.globalParam_add, hD, hD, Param.dual_add]
    rfl
  exists_lift {Y} h := full.exists_iso e Y.rep Y.isContinuous_rep h
  pure := geometricWeight_spec ι
  manifest := manifest hD cor
  analytic h := bookLaw_of_ze c (ze.standard _) h (hD _)
  tempered := (Pu.ok (K := K) e).ramanujan
  phi_zero := by simp [phi hD]
  phi_add _ _ := by simp [phi hD]
  one := by simp [phi hD]
  dual _ := by rw [phi hD, ← Param.dual_comp, Param.locFamily_dual, phi hD]
  tensor _ _ := by simp [phi hD]
  schur _ _ := by
    constructor <;> intro v <;> simp [phi hD, Param.locFin, Param.locInf, Grades.comp_schur]
  sim_fin v := ⟨(c.proj e).comp (locFin K e v), fun Y => by rw [phi hD]; rfl⟩
  sim_inf v := ⟨(c.proj e).comp (locInf K e v), fun Y => by rw [phi hD]; rfl⟩

omit hD
theorem inputsLocal_of [LocMackey K]
    (ze : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F), Ze K e)
    (cor : Corresponds ι A c) (full : Full A) :
    InputsLocal ι A := by
  obtain ⟨D, hD⟩ := exists_correct c
  exact ⟨D, fun _ => book hD (ze _) cor full, adjacent hD⟩

end Cover
end OAI.NumberTheory.Langlands.BlochKato.GCC
