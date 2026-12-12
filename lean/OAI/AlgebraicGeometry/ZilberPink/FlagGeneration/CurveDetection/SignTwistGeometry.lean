module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary
public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair

/-!
# Geometry of the sign twist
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

abbrev FaceIx (ι : Type) := Option (Option ι)

abbrev BedIx (ι : Type) := Option (FaceIx ι)

def u : FaceIx ι := none

def t : FaceIx ι := some none

def i₀ (i : ι) : BedIx ι := some (some (some i))

def parts {R : Type} (x : ι → R) (y b : R) : FaceIx ι → R :=
  splice (splice x y) b

variable (D : MobiusBoundary P)

structure Pattern where
  mon : D.full.poly.Monic
  sep : D.out.poly.Separable
  p : ℚ
  q : ℚ
  c : ℚ
  ne : (p : ℂ) ≠ (q : ℂ)
  norm : (-p)*(-q)*(-c) = 1

namespace Pattern
variable {D} (m : Pattern D)

def Free (x : P.H.Pt) (r y : ℂ) : Prop :=
  D.out.Good x y ∧ y ≠ m.p ∧ y ≠ m.q ∧ y ≠ r

def Base (x : P.H.Pt) (r : ℂ) : Prop :=
  D.out.Good x m.p ∧ D.out.Good x m.q ∧ D.full.Good x r ∧ r ≠ m.p ∧ r ≠ m.q

def Allowed (x : P.H.Pt) (v : BedIx ι → ℂ) : Prop :=
  v (some u) ≠ 0 ∧
  m.Base x (v (some u)*v none) ∧ m.Free x (v (some u)*v none) (v (some t))

end Pattern

structure TwistGeometry (B : BoundaryPair E (FaceIx ι)) extends Pattern D where
  σ : Hom B.H P.H
  coord (s) : P.coord (σ.pt s) = B.coord s ∘ i₀
  good (v : BedIx ι → ℂ) (x) (e : P.coord x = v ∘ i₀) :
    v ∈ B.good ↔ toPattern.Allowed x v
  center : ∃ x : BedIx ι → E, (algebraMap E ℂ) ∘ x ∈ B.open.good ∧ x none = 1
  face : ∃ x : ι → ℂ, parts x c 1 ∈ B.face.good

namespace TwistGeometry
variable {D} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

def U (_ : TwistGeometry D B) : B.A := B.X (some u)

def T (_ : TwistGeometry D B) : B.A := B.X (some t)

def r : B.A := m.U * B.X none

lemma ok (s : B.H.Pt) :
    s m.U ≠ 0 ∧
    m.Base (m.σ.pt s) (s m.r) ∧ m.Free (m.σ.pt s) (s m.r) (s m.T) := by
  rw [r,map_mul]
  exact (m.good _ _ (m.coord s)).mp (B.good_coord s)

lemma unit_U : IsUnit m.U :=
  (Plain.unit_hall ..).mpr fun s => (m.ok s).1
