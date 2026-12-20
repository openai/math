module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Error
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Atom
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block

/-!
# Geometry of installations and sections

Use `P.base` for bare precision, `P.floor` for covariance floor.
`R` a list of spread columns to be installed; residual `R.res X`
at prior covariance X; new covariance `R.after X`.
For atoms (which can include base pins too), `A.res a X` for
residual formed with center parameter a after eliminating base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I : Type}

namespace Pins

/-- Residual of pin columns. -/
def res (R : Pins I) (X : HMat I) : HMat R.J :=
  1 - X.pull R.mat

/-- Updated link column on installation. -/
def afterLink (R : Pins I) (X : HMat I) (z : QCol I) : QCol I :=
  z + X.mat * R.mat * (R.res X)⁻¹.mat * R.mat.adj * z

variable [Finite I]

/-- Covariance after installing `R`. -/
def after (R : Pins I) (X : HMat I) : HMat I :=
  (X⁻¹ - R.mat.cov)⁻¹

/-- Covariance prior to installing `R`. -/
def before (R : Pins I) (X : HMat I) : HMat I :=
  (X⁻¹ + R.mat.cov)⁻¹

/-- Covariance floor. -/
def floor (P : Pins I) : HMat I := P.base⁻¹

variable {P : Pins I} {X : HMat I}

lemma Legal.margin (h : P.Legal X) : (X - P.floor).PosDef := by
  obtain ⟨Y, hY, hpos⟩ := h.above
  have e : P.floor = Y := HMat.ext (QMat.inv_eq_of_mul_eq_one hY)
  exact e.symm ▸ hpos

lemma legal_iff :
    P.Legal X ↔ P.base.PosDef ∧ (X - P.floor).PosDef :=
  ⟨fun h => ⟨h.base_pos, h.margin⟩, fun h => ⟨h.1, P.floor, h.1.mul_inv, h.2⟩⟩

end Pins

namespace Atom

/-- Effective widths on individuals. -/
def eff (A : Atom I) (k : A.K) : ℝ :=
  (A.ind k).b - A.bg.fee k

/-- Individual diagonal block before elimination. -/
def indD (A : Atom I) (a : ℕ) : HMat A.K :=
  .diag fun k => A.eff k / a

variable [Finite I]

def asks (A : Atom I) : QMat I A.K :=
  .ofMatrix (Matrix.of fun i k => ((A.ind k).ask i).q)

/-- All query columns. -/
def cols (A : Atom I) : QMat I (A.spr.J ⊕ A.K) :=
  A.spr.mat.hcat A.asks

/-- Residual volume matrix, after anchors & any base hidden columns
are eliminated. -/
def res (A : Atom I) (a : ℕ) (X : HMat I) : HMat (A.spr.J ⊕ A.K) :=
  HMat.block 1 0 (A.indD a) - X.pull A.cols

/-- Raw matrix with anchors; overrides individual mixed columns. -/
def rawWith (A : Atom I) (a : ℕ) (Q : QMat I A.K) :
    HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  HMat.block (.block 1 A.spr.mat 1) (Q.vcat 0) (A.indD a)

/-- Raw matrix with anchors. -/
def raw (A : Atom I) (a : ℕ) : HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  A.rawWith a A.asks

end Atom

end OAI.NumberTheory.BSD.RADCOM.C10
