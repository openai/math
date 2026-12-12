module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistEquation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# The corrected lattice under scaling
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

variable (L : CoefficientLattice D.out n)

lemma correctedLattice_S (s : B.H.Pt) :
    ((m.hoist L).K.map s.toRingHom).S = (L.K.map (m.σ.pt s).toRingHom).S := by
  change ((L.K.map m.σ.ψ).map s.toRingHom).S = _
  rw [SplitBundle.map_map]
  rfl

lemma arm_num (s : B.H.Pt) :
    ((m.arm L).K.num none).map (mapRingHom s.toRingHom) =
      (L.K.map (m.σ.pt s).toRingHom).num none := by
  rw [m.arm_K,m.axis.num_none, ← SplitBundle.map_num,SplitBundle.map_map]
  rfl

variable {s v : B.H.Pt}

lemma Same.roll (h : m.Same s v) :
    (m.roll none).map s.toRingHom = (m.roll none).map v.toRingHom := by
  rw [TwistGeometry.roll,Plain.lineD_none]
  simp only [Polynomial.map_mul,h.same_F,map_C,cast_q,← derivative_map,h.same_A]

lemma correctedLattice_static (h : m.geo.Scales s v) :
    ((m.hoist L).K.map s.toRingHom).num none = ((m.hoist L).K.map v.toRingHom).num none ∧
    ((m.hoist L).K.map s.toRingHom).S = ((m.hoist L).K.map v.toRingHom).S := by
  have e := m.same_of_scales h
  constructor
  · rw [SplitBundle.map_num,SplitBundle.map_num,m.correctedLattice_K,m.mod_num_map,m.mod_num_map,m.arm_num,m.arm_num]
    simp only [coe_mapRingHom,e.same_N,e.roll m,e.old]
  · rw [m.correctedLattice_S,m.correctedLattice_S,e.old]

lemma correctedLattice_speed (hs : Edge s) :
    ((m.hoist L).K.map s.toRingHom).num (some (some u)) = 0 := by
  have off : some (some u) ∉ Set.range (Option.map (i₀ (ι := ι))) := by
    rintro ⟨(_|_),h⟩ <;> cases h
  rw [SplitBundle.map_num,m.correctedLattice_K,m.mod_num_map,m.arm_K,m.axis.num_off _ off,
    roll,map_mul,map_mul]
  have z : mapRingHom s.toRingHom (B.lineD (some (some u)) m.A) = 0 := m.dA_edge hs
  rw [z,mul_zero,zero_mul,zero_smul,add_zero]
  simp
