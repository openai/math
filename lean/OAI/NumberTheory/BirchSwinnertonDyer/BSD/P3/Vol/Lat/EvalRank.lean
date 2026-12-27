module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank

/-!
# Rank on evaluated matrices and rings
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

open Log

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} [P.Saturated]
variable {R : Type*} [Ring R] {W : Lat P} (ρ : R →+* End W)
variable {X Y : Raw R}

theorem rank_matrixPi (f : X ⟶ Y) :
    (matrixPi (f.matrix.map ρ)).rank = ((evalRaw ρ).map f).rank := by
  rw [← matrix_evalRaw_map]
  exact (rank_pre_retract _ _ (rawImage_incl_proj ρ X) _).trans
    (rank_post_retract _ _ _ (rawImage_incl_proj ρ Y))

variable {m n : Type} [Fintype m] [Fintype n]

theorem evalMatRank (A : Matrix m n R) :
    Ban.evalMatRank (archAct ρ) A = (matrixPi (A.map ρ)).rank := by
  classical
  let f : Raw.free R (Shape.of n) ⟶ Raw.free R (Shape.of m) :=
    Raw.hom A (Matrix.mul_one _) (Matrix.one_mul _)
  exact (Ban.evalMatRank_matrix (archAct ρ) W.finite f).trans (rank_matrixPi ρ f).symm

theorem rank_rawFrame (S : Raw.Frame ρ X) (T : Raw.Frame ρ Y) (f : X ⟶ Y) :
    (S.map T f).rank = ((evalRaw ρ).map f).rank := by
  rw [rank_eq]
  change Ban.arrowRank ((archFunctor P).map _) = _
  rw [← Raw.Frame.push_map]
  exact (Ban.evalMatRank_matrix_frame (archAct ρ) W.finite f
    (S.push (archFunctor P)) (T.push (archFunctor P))).symm.trans
    (Ban.evalMatRank_matrix (archAct ρ) W.finite f)

variable (hd : W.dim = 1) (inj : Function.Injective ρ)

/-- Log rank induced by faithful action on a lattice of dimension one. -/
def rankOf (hd : W.dim = 1) (inj : Function.Injective ρ) : Rank R :=
  Ban.evalRank (archAct ρ) W.finite hd (archAct_injective ρ inj)

theorem rankOf_mat (A : Matrix m n R) :
    (rankOf ρ hd inj).mat A = (matrixPi (A.map ρ)).rank :=
  evalMatRank ρ A

theorem rankOf_scalar (a : R) :
    (rankOf ρ hd inj).scalar a = (ρ a).coeHom.rank :=
  Ban.evalMatRank_scalar (archAct ρ) W.finite a

theorem rankOf_matrix (f : X ⟶ Y) :
    (rankOf ρ hd inj).mat f.matrix = ((evalRaw ρ).map f).rank :=
  Ban.evalMatRank_matrix (archAct ρ) W.finite f

theorem rankOf_proj (X : Raw R) :
    (rankOf ρ hd inj).mat X.proj = ((evalRaw ρ).obj X).dim :=
  Ban.evalMatRank_proj (archAct ρ) W.finite X

variable (W)

/-- Log rank on the tame rational endomorphism ring. -/
abbrev logRank (hd : W.dim = 1) : Rank W.Λ := rankOf W.act hd W.act_injective

/-- Log rank on the tame integral endomorphism ring. -/
abbrev logRankA (hd : W.dim = 1) : Rank W.A := rankOf W.actA hd W.actA_injective

theorem logRank_scalar (a : W.Λ) : (W.logRank hd).scalar a = (W.act a).coeHom.rank :=
  rankOf_scalar ..

theorem logRankA_scalar (a : W.A) : (W.logRankA hd).scalar a = (W.actA a).coeHom.rank :=
  rankOf_scalar ..

theorem logRank_toΛ (A : Matrix m n W.A) :
    (W.logRank hd).mat (A.map W.toΛ) = (W.logRankA hd).mat A :=
  (rankOf_mat ..).trans (rankOf_mat W.actA hd W.actA_injective A).symm

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
