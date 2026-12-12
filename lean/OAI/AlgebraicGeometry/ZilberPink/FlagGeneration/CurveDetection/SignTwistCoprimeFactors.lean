module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistGeometry
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineMap

/-!
# Degrees, separability and coprimality of the factors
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

def F : B.A[X] := D.full.poly.map m.σ.ψ
def F0 : B.A[X] := D.out.poly.map m.σ.ψ
def H : B.A[X] :=
  (X - C (algebraMap ℚ _ m.p)) * (X - C (algebraMap ℚ _ m.q)) * (X - C m.T)
def n₁ : B.A[X] := X - C m.r
def N : B.A[X] := m.n₁ * m.H
def A : B.A[X] := X * m.N

def H0 : B.A[X] := m.F * m.H
def J : B.A[X] := X * m.H0
def pair : B.A[X] := X * m.n₁
def g : B.A[X] := m.F * m.A
def d : ℕ := m.F.natDegree + 4

lemma F0_eq : m.F0 = X * m.F := by rw [F0,D.poly,Polynomial.map_mul,map_X,F]
lemma J_eq : m.J = m.F0 * m.H := by rw [J,H0,m.F0_eq,mul_assoc]
lemma A_eq : m.A = m.pair * m.H := by rw [A,N,pair,mul_assoc]
lemma g_eq : m.g = m.F0 * m.N := by rw [g,A,m.F0_eq]; ring
lemma g_pair : m.g = m.pair * m.H0 := by rw [g,m.A_eq,H0]; ring
lemma g_J : m.g = m.J * m.n₁ := by rw [m.g_pair,pair,J]; ring

lemma F_mon : m.F.Monic := m.mon.map _
lemma F0_mon : m.F0.Monic := (D.out_mon m.mon).map _
lemma H_mon : m.H.Monic :=
  ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
lemma n₁_mon : m.n₁.Monic := monic_X_sub_C _
lemma N_mon : m.N.Monic := m.n₁_mon.mul m.H_mon
lemma A_mon : m.A.Monic := monic_X.mul m.N_mon
lemma H0_mon : m.H0.Monic := m.F_mon.mul m.H_mon
lemma J_mon : m.J.Monic := monic_X.mul m.H0_mon
lemma pair_mon : m.pair.Monic := monic_X.mul m.n₁_mon
lemma g_mon : m.g.Monic := m.F_mon.mul m.A_mon

lemma H_deg : m.H.natDegree = 3 := by
  rw [H, ((monic_X_sub_C _).mul (monic_X_sub_C _)).natDegree_mul (monic_X_sub_C _),
    (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
  rw [natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C]

lemma N_deg : m.N.natDegree = 4 := by
  rw [N, m.n₁_mon.natDegree_mul m.H_mon, n₁, natDegree_X_sub_C, m.H_deg]

lemma A_deg : m.A.natDegree = 5 := by
  rw [A, monic_X.natDegree_mul m.N_mon, natDegree_X, m.N_deg]

lemma g_deg : m.g.natDegree = m.d+1 := by
  rw [g,m.F_mon.natDegree_mul m.A_mon,m.A_deg,d]

lemma H_eval (s : B.H.Pt) (z) :
    ev s z m.H = (z - m.p) * (z - m.q) * (z - s m.T) := by
  simp -index only [H,map_mul,map_sub,ev_X,ev_C,cast_q]

lemma H_root (s : B.H.Pt) (z) :
    ev s z m.H = 0 ↔ z = m.p ∨ z = m.q ∨ z = s m.T := by
  rw [m.H_eval]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

lemma H_clean (s : B.H.Pt) (z) (h : ev s z m.H = 0) : ev s z m.F0 ≠ 0 := by
  rw [F0, ev_map]
  obtain ⟨-,⟨p,q,-⟩,t,-⟩ := m.ok s
  rcases (m.H_root ..).mp h with rfl|rfl|rfl
  · exact p
  · exact q
  · exact t

lemma H_zero (s : B.H.Pt) : ev s 0 m.H ≠ 0 := fun h =>
  m.H_clean s 0 h (by rw [m.F0_eq,map_mul,ev_X,zero_mul])

lemma H0_zero (s : B.H.Pt) : ev s 0 m.H0 ≠ 0 := by
  rw [H0,map_mul,F,ev_map]
  exact mul_ne_zero (D.zero _) (m.H_zero s)

lemma H0_r (s : B.H.Pt) : ev s (s m.r) m.H0 ≠ 0 := by
  rw [H0,map_mul,F,ev_map,m.H_eval]
  obtain ⟨-,⟨-,-,r,p,q⟩,-,-,-,t⟩ := m.ok s
  exact mul_ne_zero r
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr p) (sub_ne_zero.mpr q)) (sub_ne_zero.mpr t.symm))

lemma H_sep : m.H.Separable := by
  unfold H
  refine sep_mul (S := B.H) (sep_mul separable_X_sub_C separable_X_sub_C ?_) separable_X_sub_C ?_
  all_goals
    intro s z
    simp -index only [map_mul,map_sub,ev_X,ev_C,cast_q,mul_eq_zero,sub_eq_zero,Ne]
  · rintro rfl; exact m.ne
  · obtain ⟨-,-,-,p,q,-⟩ := m.ok s
    rintro (rfl | rfl)
    · exact p.symm
    · exact q.symm

lemma J_sep : m.J.Separable := by
  rw [m.J_eq,mul_comm]
  exact sep_mul (S := B.H) m.H_sep m.sep.map m.H_clean

lemma H0_sep : m.H0.Separable :=
  m.J_sep.of_dvd (dvd_mul_left ..)

lemma pair_eval (s : B.H.Pt) (z) : ev s z m.pair = z*(z-s m.r) := by
  rw [pair,n₁,map_mul,map_sub,ev_X,ev_C]

lemma pair_coprime : IsCoprime m.pair m.H0 := by
  refine (coprime_iff (S := B.H) ..).mpr fun s z => ?_
  rw [m.pair_eval,mul_eq_zero,sub_eq_zero]
  rintro (rfl | rfl)
  · exact m.H0_zero s
  · exact m.H0_r s
