module

import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.BlochKato.CentralLaw
public import OAI.NumberTheory.Langlands.BlochKato.CentralParamBasic
public import OAI.NumberTheory.Langlands.PureAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Identifying central orders
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open GlobalLanglandsGroup GaloisReciprocity

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [LocCompatible K] [ParamFamily.EulerTheory]

section
variable {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    (P : Param (ZF K e))

private lemma twist (z : ℂ) :
    (P.twist z).locFamily.euler = P.locFamily.euler.translate z := by
  have f : (P.twist z).locFamily = P.locFamily.twist z := by
    refine ParamFamily.ext (P.dim_twist z) ?_ ?_
    · funext v; exact P.locFin_twist v z
    · funext v; exact P.locInf_twist v z
  rw [f]
  exact ParamFamily.eulerLaws.euler_twist _ (fun v => v.resCard_comp) z


omit [LocCompatible K] in
private lemma bar (h : P.Unitary) (a : P.locFamily.euler.HasContinuation) :
    P.dual.locFamily.euler.L.ord (1/2) = P.locFamily.euler.L.ord (1/2) := by
  have u : P.locFamily.Unitary := ⟨fun _ => h.comp _,fun _ => h.comp _⟩
  rw [P.locFamily_dual, ParamFamily.eulerLaws.euler_dual u,a.L_bar]
  simp [map_ofNat]

end

variable [PeriodRings] [LocalWDData] [PureAnalytic]
  [Weak K] [LiftAPI K] [SatakeAPI K]

theorem centralLaw
    (bridge : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
      {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)},
      X.Geometric → X.HasWeight ι (-1) →
        X.pureData ι (-1) = (aut K e ι X).locFamily.euler) :
    CentralLaw K := by
  constructor
  intro F _ _ e p _ ι X h w
  let A := centralParam K e ι X
  let D := X.pureData ι (-1)
  have c : D.HasContinuation := (h.pureLaw w).continuation
  have r : A.dual.locFamily.euler = D.translate (-1/2) := by
    dsimp [A,centralParam,D]
    rw [Param.dual_dual,twist,bridge e h w]
  have x : D.L = X.L ι ∅ := by
    rw [FRep.L,EulerData.omit_empty]
    exact c.L_eq_of_roots rfl
  have b : A.dual.locFamily.euler.L.ord (1/2) = X.ordL ι ∅ := by
    rw [r,c.L_translate,MerUnits.ord_translate,x,FRep.ordL]
    norm_num
  rintro _ (rfl|rfl)
  · have u : A.Unitary := centralParam.unitary K e h w
    have z := (bar _ u.dual (by rw [r]; exact c.translate _)).trans b
    rwa [Param.dual_dual] at z
  · exact b

end OAI.NumberTheory.Langlands.BlochKato
