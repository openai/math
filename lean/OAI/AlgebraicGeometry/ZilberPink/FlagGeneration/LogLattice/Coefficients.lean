module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitBundles
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange

/-!
# Matching split bundles with coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

namespace SplitBundle

variable (K : SplitBundle P.A ι n) (s : P.Strip) (V : Coeff s.total.H n)

/-- Split coefficient (not necessarily adapted grading). -/
def split : Coeff s.total.H n :=
  V.basisChange (GeneralLinearGroup.map s.ringMap K.S)

structure Match (h : P.A[X]) : Prop where
  conn (a : Option ι) :
    s.ringMap s.poly • (K.split s V).omega.map (s.total.dx.coord a) =
      (K.num a).map s.ringMap
  pair :
    (K.split s V).J.val = s.ringMap h • K.Q.val.map s.ringMap

lemma conn_iff (a : Option ι) :
    s.ringMap s.poly • (K.split s V).omega.map (s.total.dx.coord a) =
      (K.num a).map s.ringMap ↔
    s.ringMap s.poly •
        (V.omega.map (s.total.dx.coord a) * K.S.val.map s.ringMap +
          (K.S.val.map s.ringMap).map (s.total.partialD a)) =
      K.S.val.map s.ringMap * (K.num a).map s.ringMap := by
  rw [← (GeneralLinearGroup.map s.ringMap K.S).mul_right_inj, Matrix.mul_smul]
  have e := V.basisChange_conn (GeneralLinearGroup.map s.ringMap K.S) (s.total.dx.coord a)
  change (GeneralLinearGroup.map s.ringMap K.S).val * (K.split s V).omega.map (s.total.dx.coord a) = _ at e
  rw [e]
  rfl

theorem match_iff (h : P.A[X]) : K.Match s V h ↔
    (∀ a : Option ι,
      s.ringMap s.poly •
        (V.omega.map (s.total.dx.coord a) * K.S.val.map s.ringMap +
          (K.S.val.map s.ringMap).map (s.total.partialD a)) =
      K.S.val.map s.ringMap * (K.num a).map s.ringMap) ∧
    (K.S.val.map s.ringMap)ᵀ * V.J.val * K.S.val.map s.ringMap =
      s.ringMap h • K.Q.val.map s.ringMap := by
  constructor
  · exact fun ⟨x,y⟩ ↦ ⟨fun a ↦ (K.conn_iff s V a).mp (x a),y⟩
  · exact fun ⟨x,y⟩ ↦ ⟨fun a ↦ (K.conn_iff s V a).mpr (x a),y⟩

lemma split_sound (h : V.Good) : (K.split s V).Sound :=
  h.sound.basisChange _
