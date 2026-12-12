module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistSimplePoles

/-!
# Residue at collision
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

private lemma N_edge (hs : Edge s) :
    m.N.map s.toRingHom = X * m.H.map s.toRingHom := by
  rw [N,Polynomial.map_mul,m.n_edge hs]

private lemma roll_edge (hs : Edge s) :
    ∃ v, (m.roll none).map s.toRingHom = X * v ∧ v.eval 0 = ev s 0 m.H0 := by
  rw [roll,Plain.lineD_none,Polynomial.map_mul, Polynomial.map_mul,map_C,cast_q,Rat.cast_inv,
    Rat.cast_ofNat,← derivative_map,A,Polynomial.map_mul,map_X,m.N_edge hs,
    derivative_mul,derivative_mul,derivative_X]
  let H := m.H.map s.toRingHom
  refine ⟨m.F.map s.toRingHom * (H + (H + X * derivative H)) * C 2⁻¹, ?_, ?_⟩
  · dsimp only [H]
    ring
  · dsimp only [H]
    rw [eval_mul,eval_C,eval_mul,eval_add,eval_add,eval_mul,eval_X,zero_mul,H0,map_mul,
      ev_apply,ev_apply]
    ring

private lemma F0_zero (s : B.H.Pt) : ev s 0 m.F0 = 0 := by
  rw [m.F0_eq,map_mul,ev_X,zero_mul]

private lemma dF0_zero (s : B.H.Pt) : ev s 0 (derivative m.F0) = ev s 0 m.F := by
  rw [m.F0_eq,derivative_mul,derivative_X,one_mul,map_add,map_mul,ev_X,zero_mul,add_zero]

private lemma double_entry (hs : Edge s) (l : K.Log m.F0 (fun j => B.lineD j m.F0) M) (i j) :
    let p := ((m.modulate K).num none i j).map s.toRingHom
    p.coeff 0 = 0 ∧ p.coeff 1 = (m.geo.eval s).coeff 2 *
      (ev s 0 (M i j) + (1 : Matrix n n ℂ) i j) := by
  have old : ev s 0 (K.num none i j) = ev s 0 m.F * ev s 0 (M i j) := by
    rw [← m.dF0_zero]
    exact congrArg (fun A => A i j) (m.num_at l (m.F0_zero s))
  obtain ⟨v,e,k⟩ := m.roll_edge hs
  dsimp only
  rw [m.mod_num,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    e,m.N_edge hs,mul_assoc,mul_assoc _ v, ← mul_add,
    coeff_X_mul_zero,coeff_X_mul,coeff_zero_eq_eval_zero, m.coeff_two hs,
    eval_add,eval_mul,eval_mul,k, ← ev_apply,← ev_apply,← ev_apply,old,
    H0,map_mul,one_apply,one_apply]
  refine ⟨rfl,?_⟩
  split
  · rw [map_one]; ring
  · rw [map_zero]; ring

lemma mod_double (l : K.Log m.F0 (fun j => B.lineD j m.F0) M) (p : Spect m.F0 m.F M)
    (hs : Edge s) :
    let b := ((m.modulate K).map s.toRingHom).num none
    b.map (·.coeff 0) = 0 ∧
      IsNilpotent (((m.geo.eval s).coeff 2)⁻¹ • b.map (·.coeff 1) - 1) := by
  intro b
  constructor
  · ext i j; exact (m.double_entry hs l i j).1
  · have hb : b.map (·.coeff 1) =
        (m.geo.eval s).coeff 2 • (M.map (ev s 0) + 1) := by
      ext i j; exact (m.double_entry hs l i j).2
    rw [hb,inv_smul_smul₀ (m.good_geo.double s hs).2,add_sub_cancel_right]
    apply p.other _ (m.F0_zero s)
    rw [F,ev_map]
    exact D.zero _
