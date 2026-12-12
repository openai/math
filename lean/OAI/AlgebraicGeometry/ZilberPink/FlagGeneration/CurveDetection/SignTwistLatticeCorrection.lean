module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistBoundarySection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PullbackEquation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineMap

/-!
# Correcting the coefficient lattice
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

lemma unit_ang : IsUnit (m.geo.ringMap m.A) := by
  have h : IsUnit (m.geo.ringMap m.g) := m.geo.unit
  rw [g,map_mul] at h
  exact isUnit_of_mul_isUnit_right h

def angle := m.unit_ang.unit

-- num correction.
def roll (j) := m.F * B.lineD j m.A * C (algebraMap ℚ _ 2⁻¹)

section
variable (K : SplitBundle B.A (BedIx ι) n)

def modulate : SplitBundle B.A (BedIx ι) n :=
  { K with
    δ := fun i => K.δ i - 3
    num := fun j => m.N • K.num j + m.roll j • 1 }

lemma mod_num (j) : (m.modulate K).num j = m.N • K.num j + m.roll j • 1 := rfl
lemma mod_δ (i) : (m.modulate K).δ i = K.δ i - 3 := rfl
lemma mod_S : (m.modulate K).S = K.S := rfl
lemma mod_T : (m.modulate K).T = K.T := rfl
lemma mod_Q : (m.modulate K).Q = K.Q := rfl

end

variable (L : CoefficientLattice D.out n)

def arm : CoefficientLattice m.geo.toStrip n := ⟨L.V.pull m.across, m.axis.rack L.K⟩

def hoist : CoefficientLattice m.geo.toStrip n :=
  ⟨((m.arm L).V.twist m.angle).plus, m.modulate (m.arm L).K⟩

lemma arm_K : (m.arm L).K = m.axis.rack L.K := rfl
lemma correctedLattice_K : (m.hoist L).K = m.modulate (m.arm L).K := rfl
lemma correctedLattice_V :
    (m.hoist L).V = ((L.V.pull m.across).twist m.angle).plus := rfl
lemma correctedLattice_grade : (m.hoist L).V.grade = fun i => L.V.grade i - 1 := rfl
lemma correctedLattice_w : (m.hoist L).V.w = L.V.w - 2 := rfl

variable {L}

lemma correctedLattice_good (h : L.V.Good) : (m.hoist L).V.Good :=
  ((h.pull _).twist _).plus

lemma arm_match (h : Done D.out L.V D.full.poly L.K) :
    Hold (m.arm L).V (m.arm L).K m.F0 m.F :=
  (match_iff.mp h.1).pull m.axis m.across_over

lemma arm_regular (h : Done D.out L.V D.full.poly L.K) :
    (m.arm L).K.Regular m.F0 m.F (fun j => B.lineD j m.F0) L.V.grade :=
  m.axis.regular (D.out_mon m.mon) m.mon
    (h.2 _ fun j => (D.out.partial_ringMap j _).symm)
