module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistEquation
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSpectra

/-!
# Spectrum at simple poles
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

variable {K : SplitBundle B.A (BedIx ι) n}
  {M : Matrix n n B.A[X]} {s : B.H.Pt} {z : ℂ}

def Interior (A : Matrix n n ℂ) : Prop :=
  ∀ z ∈ spectrum ℂ A, z.im = 0 ∧ 0 < z.re ∧ z.re < 1

private lemma interior {A : Matrix n n ℂ} (h : IsNilpotent A) :
    Interior (A + (2⁻¹ : ℂ) • 1) := by
  intro z hz
  have : z - 2⁻¹ = 0 := by
    apply (OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis.nil_iff_spectrum A).mp h
    rw [← spectrum.add_mem_add_iff (s := (2⁻¹ : ℂ)),sub_add_cancel,add_comm,
      Algebra.algebraMap_eq_smul_one]
    exact hz
  rw [sub_eq_zero.mp this]
  norm_num

lemma num_at (l : K.Log m.F0 (fun j => B.lineD j m.F0) M)
    (h : ev s z m.F0 = 0) :
    (K.num none).map (ev s z) =
      ev s z (derivative m.F0) • M.map (ev s z) := by
  ext i j
  have e := map_dvd (ev s z) (l none i j)
  dsimp only at e
  rw [h,zero_dvd_iff,Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,map_mul,
    sub_eq_zero] at e
  exact e

lemma roll_ev : ev s z (m.roll none) =
    ev s z m.F * ev s z (derivative m.A) * 2⁻¹ := by
  rw [roll,map_mul,map_mul,ev_C,cast_q,Rat.cast_inv,Rat.cast_ofNat]
  rfl

lemma dg_F0 (h : ev s z m.F0 = 0) :
    ev s z (derivative m.g) = ev s z m.N * ev s z (derivative m.F0) := by
  rw [m.g_eq,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero,mul_comm]

lemma roll_A (h : ev s z m.A = 0) :
    ev s z (m.roll none) = ev s z (derivative m.g) * 2⁻¹ := by
  rw [m.roll_ev,g,derivative_mul,map_add,map_mul,map_mul,h,mul_zero,zero_add]

lemma mod_simple (l : K.Log m.F0 (fun j => B.lineD j m.F0) M) (p : Spect m.F0 m.F M)
    (h : ev s z m.g = 0) (hs : ¬ Special s z) :
    Interior (((derivative (m.geo.eval s)).eval z)⁻¹ •
      ((m.modulate K).num none).map (ev s z)) := by
  have nz := m.simple s z h hs
  rw [m.eval,derivative_map,← ev_apply,m.mod_num_map]
  by_cases e : ev s z m.F0 = 0
  · rw [m.num_at l e,← mul_smul, ← m.dg_F0 e,smul_add, inv_smul_smul₀ nz]
    by_cases k : ev s z m.F = 0
    · rw [m.roll_ev,k,zero_mul,zero_mul,zero_smul,smul_zero,add_zero]
      exact p.clean _ e k
    · have a : ev s z m.A = 0 := by
        rw [g,map_mul] at h
        exact (mul_eq_zero.mp h).resolve_left k
      rw [m.roll_A a,mul_smul,inv_smul_smul₀ nz]
      exact interior (p.other _ e k)
  · rw [m.g_eq,map_mul] at h
    have r := (mul_eq_zero.mp h).resolve_left e
    have a : ev s z m.A = 0 := by rw [A,map_mul,r,mul_zero]
    rw [r,zero_smul,m.roll_A a,smul_add,smul_zero,mul_smul,inv_smul_smul₀ nz]
    exact interior IsNilpotent.zero
