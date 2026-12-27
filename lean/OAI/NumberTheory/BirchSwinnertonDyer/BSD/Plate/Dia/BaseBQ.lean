module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlongDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQCup

/-! # Betti base cup over the rationals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory


open Common
open scoped Common.Analytic

namespace Dia

variable {k R : Type} [CommRing k] [CommRing R]

variable {D E : Dia (QP R)} {i : ℤ}
variable (D) (a : k →+* R) (ha : a.Smooth)


/-- Diagram of total spaces lands over the base. -/
@[instance_reducible] def restrictLand :
    (D.restrict a ha).Land (QP.spec a ha) :=
  D.land (QP.projAlongNat (QP.paramSpec a ha))

/-- Realization of the base action by external cup and pullback along
the algebraic graph. -/
theorem restrict_baseCup (e : k →+* ℂ) (x y) :
    D.baseCup (Param.spec a e) x y =
      (((D.restrictLand a ha).graph.pt e).B ℚ)
        ((of (QP.spec a ha)).ptCup (D.restrict a ha) e ℚ x y) :=
  (D.restrictLand a ha).bAct_map (QP.ptFunctor e) x y

section
variable (a : ℚ →+* R) (ha : a.Smooth)

/-- Cup from base, base as left factor. -/
abbrev bqBaseCup :
    DG.Pair (QP.spec a ha).BQ (D.restrict a ha).BQ (D.restrict a ha).BQ :=
  D.baseCup (Param.spec a archQ)

/-- Restrict a class on the total diagram to a fiber. -/
abbrev bqToFiber (x : (QP.spec a ha).pt archQ) :
    (D.restrict a ha).BQ.Hom ((D.pt x.1).B ℚ) :=
  (D.ptIncl (Param.spec a archQ) x).B ℚ

variable {D} in
lemma Hom.bqBaseCup (f : D.Hom E i) (a : ℚ →+* R) (ha : a.Smooth) (x y) :
    (f.restrict a ha).BQ (E.bqBaseCup a ha x y) =
      D.bqBaseCup a ha ((QP.spec a ha).BQ.par i x) ((f.restrict a ha).BQ y) :=
  f.total_baseCup (Param.spec a archQ) x y

variable {D} in
lemma Hom.bqBaseCup₀ (f : D ⟶ᵈ E) (a : ℚ →+* R) (ha : a.Smooth) (x y) :
    (f.restrict a ha).BQ (E.bqBaseCup a ha x y) =
      D.bqBaseCup a ha x ((f.restrict a ha).BQ y) := by
  simpa using f.bqBaseCup a ha x y

lemma bqBaseCup_one (y) :
    D.bqBaseCup a ha (QP.spec a ha).bqOne y = y :=
  D.baseCup_one (Param.spec a archQ) y

lemma bqBaseCup_of (X : QP R) (x y) :
    (of X).bqBaseCup a ha x y = (X.restrict a ha).bqCup ((X.projRestrict a ha).BQ x) y :=
  baseCup_of X (Param.spec a archQ) x y

variable {D} in
lemma Hom.bqToFiber (f : D.Hom E i) (a : ℚ →+* R) (ha : a.Smooth)
    (x : (QP.spec a ha).pt archQ) (y) :
    (f.pt x.1).B ℚ (E.bqToFiber a ha x y) =
      D.bqToFiber a ha x ((f.restrict a ha).BQ y) := by
  have h := congrArg
    (fun g : (D.pt x.1).Hom (E.total (Param.spec a archQ)) i => g.ev (Sing ℚ) y)
    (ptIncl_natural f (Param.spec a archQ) x)
  rw [Hom.ev_post, Hom.ev_pre] at h
  exact h

lemma bqToFiber_baseCup (x : (QP.spec a ha).pt archQ) (s y) :
    D.bqToFiber a ha x (D.bqBaseCup a ha s y) =
      Sing.bAtPt x s • D.bqToFiber a ha x y :=
  D.ptIncl_baseCup (Param.spec a archQ) x s y

end
end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
