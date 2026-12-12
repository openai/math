module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection

/-!
# Matching after correction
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

open Sign

private lemma twist_eqn {R : Type} [CommRing R]
    {g b x y : R} {w c s q : Matrix n n R}
    (h : g • (w*s+c) = s*q) (e : (g*b)*x = y) :
    (g*b) • ((w + x • (1 : Matrix n n R))*s+c) =
      s * (b • q + y • (1 : Matrix n n R)) := by
  rw [add_mul, add_right_comm, smul_add, mul_add, smul_mul_assoc, one_mul,
    ← mul_smul, e, mul_smul_comm, mul_smul_comm, mul_one, mul_comm g,
    mul_smul, h]

lemma roll_map (j) :
    m.geo.ringMap m.F0 * m.geo.ringMap m.N *
      (m.geo.total.dx.coord j (form (H := m.geo.H) m.angle)) =
    m.geo.ringMap (m.roll j) := by
  rw [← map_mul,← m.g_eq,g,map_mul,form,map_smul,smul_eq_mul,Plain.coord_D,
    show m.angle.val = m.geo.ringMap m.A from rfl,
    m.geo.partial_ringMap, roll, map_mul, map_mul,
    m.geo.ringMap_C, map_q, one_div]
  have h : (m.geo.ringMap m.A) * m.angle⁻¹.val = 1 := m.angle.mul_inv
  linear_combination
    m.geo.ringMap m.F * m.geo.ringMap (B.lineD j m.A) * algebraMap ℚ m.geo.total.A 2⁻¹ * h

lemma mod_num_map (K : SplitBundle B.A (BedIx ι) n) (j)
    {R : Type} [CommRing R] (f : B.A[X] →+* R) :
    ((m.modulate K).num j).map f = f m.N • (K.num j).map f + f (m.roll j) • 1 := by
  ext x y
  simp only [m.mod_num,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    map_add,smul_eq_mul,map_mul,one_apply,apply_ite f,map_one,map_zero]

lemma mod_match {K : SplitBundle B.A (BedIx ι) n} {V : Coeff m.geo.H n}
    (h : Hold (s := m.geo.toStrip) V K m.F0 m.F) :
    Hold (s := m.geo.toStrip) (V.twist m.angle).plus (m.modulate K) m.g m.g := by
  unfold Hold
  rw [m.mod_S,m.mod_Q,Coeff.plus_omega,Coeff.plus_J,Coeff.twist_J]
  constructor
  · intro j
    rw [m.mod_num_map,Coeff.twist_conn,m.g_eq,map_mul]
    exact twist_eqn (h.1 j) (m.roll_map j)
  · rw [mul_smul_comm,smul_mul_assoc,h.2,← mul_smul,g,map_mul,mul_comm m.angle.val]
    rfl

lemma correctedLattice_match {L : CoefficientLattice D.out n} (h : Done D.out L.V D.full.poly L.K) :
    (m.hoist L).K.Match m.geo.toStrip (m.hoist L).V m.geo.poly :=
  match_iff.mpr (m.mod_match (m.arm_match h))
