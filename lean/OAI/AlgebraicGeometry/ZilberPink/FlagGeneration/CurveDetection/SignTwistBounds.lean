module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientBounds

/-!
# Bounds for the corrected lattice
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

open LogLattice Coefficients Groups GrowthBounds

variable {n : ℕ → FI}

lemma mod_dry {K : ∀ l, SplitBundle B.A (BedIx ι) (n l)} (h : LatticeBounds n K) :
    LatticeBounds n (fun l => m.modulate (K l)) := by
  rw [dry_iff] at h ⊢
  start_ticket
  intro l
  have k := h.pay l
  apply WithinBound.rack
  · exact .pi (fun i => (k.rackδ.ap i).sub .fixed)
  · exact k.rackS
  · exact k.rackT
  · apply WithinBound.pi
    intro j
    apply WithinBound.mat
    intro x y
    rw [m.mod_num,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      one_apply]
    exact (WithinBound.fixed.mul ((k.rackNum.ap j).entry x y)).add
      (((WithinBound.fixed (x := m.roll)).ap j).mul (WithinBound.ite _ .fixed .fixed))
  · exact k.rackQ

lemma correctedLattice_familyBounds {S : ∀ l, CoefficientLattice D.out (n l)} (h : FamilyBounds n S) :
    FamilyBounds n (fun l => m.hoist (S l)) :=
  ⟨((h.1.pull m.across).twist m.angle).plus, m.mod_dry (m.axis.dry h.2)⟩
