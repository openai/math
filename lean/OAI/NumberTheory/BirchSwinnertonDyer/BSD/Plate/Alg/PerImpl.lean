module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DRCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheorySmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# Constructing algebraic periods
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Sing Theory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {C C' : Dia (SNC R)} {X Y Z : QP R} {P Q : SNC R}
variable {r s : R →+* ℂ}

namespace Alg

section Ghost

lemma J_ev (D : Dia (QP R)) (x) : (J R).ev D x = x := by
  obtain ⟨T,i,g,j,hi,hg,ei,eg⟩ := J_witness R
  apply (i.ev_bijective D (fun _ => hi _)).injective
  have sq := congrArg (fun f => f.ev D x) ei
  simp only [Hom.ev_comp, DG.Hom.comp_apply] at sq
  rw [sq]
  obtain ⟨y,hy⟩ := (g.ev_bijective D (fun _ => hg _)).surjective (i.ev D x)
  rw [← hy]
  have sq' := congrArg (fun f => f.ev D y) eg
  simpa using sq'

lemma toSmooth_ev_conj (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s) (x) :
    (D.nat (stageConj h)).ev Sm ((toSmooth s).ev D x) =
      Sm.bar.ev (D.map (stage r)) ((toSmooth r).ev D x) := by
  have u := congrArg (fun f => f.ev D x) (toSmooth_conj h)
  simp only [Hom.ev_comp, DG.Hom.comp_apply, J_ev] at u
  exact u

end Ghost

namespace Actual

private noncomputable opaque anchor (r : R →+* ℂ) :
    {p : (Alg R).Route ((Sing ℂ).pre (QP.ptFunctor r)) //
      p = (Sm.period.pre (stage r)).comp (toSmooth r).route} :=
  ⟨_,rfl⟩

/-- Period transformation: implementation for Per. -/
def period (r : R →+* ℂ) : (Alg R).Route ((Sing ℂ).pre (QP.ptFunctor r)) :=
  (anchor r).1

lemma period_eq (r : R →+* ℂ) :
    period r = (Sm.period.pre (stage r)).comp (toSmooth r).route :=
  (anchor r).2

theorem period_semilinear (r : R →+* ℂ) : (period r).Semilinear r := by
  rw [period_eq]
  exact without_expected_type Route.Semilinear.comp
    (Sm.period_linear.pre (stage r)) (toSmooth_semilinear r).route

theorem period_cup (r : R →+* ℂ) :
    (cup R).Transport ((tCup ℂ).pre (QP.ptFunctor r))
      (period r) (period r) (period r) := by
  rw [period_eq]
  exact without_expected_type
    (Sm.period_cup.pre (stage r)).comp (cup_toSmooth r).route

theorem period_comp (a : R →+* S) (b : S →+* ℂ) :
    period (b.comp a) = ((period b).pre (QP.baseChange a)).comp (bc a).route := by
  rw [period_eq, period_eq, toSmooth_comp]
  refine Route.ext fun D x => ?_
  have e := Hom.ev_comp ((toSmooth b).pre (QP.baseChange a)) (bc a) D
  exact congrArg (fun f => (Sm.period.pre (stage (b.comp a))).ev D (f x)) e

theorem period_one (r : R →+* ℂ) (X : QP R) :
    (period r).vertex X X.dOne = bOne (X.pt r) ℂ := by
  let Y := (stage r).obj X
  let M := Y.stage
  have e : ((toSmooth r).app X).H X.dOne =
      M.dRToRΓ.H (M.dR.cl 1 M.dR_cycle_one) := by
    rw [QP.dOne, DG.Hom.H_cl, DG.Hom.H_cl]
    exact DG.cl_congr (toSmooth_one r X)
  rw [period_eq]
  change M.smPer (((toSmooth r).app X).H X.dOne) = _
  rw [e, Stage.smPer_dRToRΓ]
  exact M.per_one

theorem period_conj (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s) (x) :
    (D.ptConj h).hom.B ℂ ((period s).ev D x) =
      (D.pt r).extB (starRingEnd ℂ) ((period r).ev D x) := by
  have e := Dia.smPer_natural (D.nat (stageConj h)) ((toSmooth s).ev D x)
  rw [toSmooth_ev_conj, Dia.smPer_bar] at e
  rw [period_eq, period_eq]
  exact e.symm

end Actual
end Alg
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
