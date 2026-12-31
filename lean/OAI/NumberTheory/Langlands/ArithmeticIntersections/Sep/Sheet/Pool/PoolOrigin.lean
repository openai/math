module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Pool
import OAI.NumberTheory.Langlands.Charts.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Small

/-!
# Repetition and contextual bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type}
  {s : Assay F B} {p : B → ℕ+} {S : Sheet F} {A D E A' D' : Row s.C}


namespace Pool

/-- The origin in a row. -/
def O (A : Row s.C) : S.Pool s p := S.q (.base s p A)

section
variable [CharZero F]

lemma O_eq (a : A.Same D) (d : A.dim = D.dim) : (O A : S.Pool s p) = O D := by
  obtain ⟨e,_⟩ := s.exists_smallIso a d
  exact q_eq (e := e) ⟨S.witness_base_base a _,S.witness_base_base a.symm _⟩

lemma O_mul (A D : Row s.C) : (O A : S.Pool s p) * O D = O (A * D) :=
  q_eq (S.theory.mul_origin A D)

lemma O_add (a : A.Same D) : (O A : S.Pool s p) + O D = O a.sum := by
  rw [O,O,add_eq _ _ a]
  exact q_eq (S.theory.sum_origin a)

end

lemma exists_card (s : Assay F B) (n : ℕ+) :
    ∃ A : Row s.C, A.grade = 1 ∧ A.dim = (n.val : ℝ) := by
  induction n using PNat.recOn with
  | one => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨A,g,d⟩ := ih
    have a : A.Same 1 := g
    exact ⟨a.sum,g,by simp [d]⟩

def stack (s : Assay F B) (n : ℕ+) := (exists_card s n).choose

@[simp] lemma stack_grade (n) : (stack s n).grade = 1 :=
  (exists_card s n).choose_spec.1
@[simp] lemma stack_dim (n) : (stack s n).dim = (n.val : ℝ) :=
  (exists_card s n).choose_spec.2

/-- Plain n-ary repetition object. -/
def rep (n : ℕ+) : S.Pool s p := O (stack s n)

@[simp] lemma grade_rep (n) : (rep n : S.Pool s p).grade = 1 := stack_grade n
@[simp] lemma dim_rep (n) : (rep n : S.Pool s p).dim = (n.val : ℝ) := stack_dim n

variable [CharZero F]

lemma rep_add (m n) : (rep (m+n) : S.Pool s p) = rep m + rep n := by
  have h : (stack s m).Same (stack s n) := by simp [Row.Same]
  rw [rep,rep,rep,O_add h]
  apply O_eq <;> simp [Row.Same]

lemma rep_one : (rep 1 : S.Pool s p) = 1 := by
  change O (stack s 1) = (O 1 : S.Pool s p)
  apply O_eq <;> simp [Row.Same]

lemma rep_mul (m n) : (rep (m*n) : S.Pool s p) = rep m * rep n := by
  rw [rep,rep,rep,O_mul]
  apply O_eq <;> simp [Row.Same]

variable (P : S.Palette p)

lemma u_rep (n) : u P (rep n : S.Pool s p) = 0 :=
  P.vol_base_bare (by rw [stack_grade]; exact s.bare_one)

lemma u_repeat (n) (x : S.Pool s p) : u P (rep n * x) = u P x := by
  rw [u_mul, u_rep, zero_add]
  left; rw [grade_rep]; exact s.bare_one

/-- Equalize dimensions at no cost. -/
lemma O_equalize (a : A.Same D) :
    ∃ m n, rep m * O A = rep n * (O D : S.Pool s p) := by
  obtain ⟨n,hn⟩ := exists_nat (O A : S.Pool s p)
  obtain ⟨m,hm⟩ := exists_nat (O D : S.Pool s p)
  change A.dim = _ at hn
  change D.dim = _ at hm
  refine ⟨m,n,?_⟩
  rw [rep,rep,O_mul,O_mul]
  apply O_eq
  · simp [Row.Same,a.grade_eq]
  · simp [hn,hm,mul_comm]

lemma u_O (a : A.Same D) (z : S.Pool s p) :
    u P (O A * z) = u P (O D * z) := by
  obtain ⟨m,n,h⟩ := O_equalize (S := S) (p := p) a
  rw [← u_repeat P m, ← mul_assoc,h,mul_assoc,u_repeat]

lemma u_shift (x : s.Page p A) (d) (z : S.Pool s p) :
    u P (S.q (x.shift d) * z) = u P (S.q x * z) + d := by
  induction z using ind with | _ E y =>
  have h := q_match_id (S := S) (x.shiftMatch y d 0)
  rw [← mul_eq,q_match_id (Assay.Page.Match.shiftZero y),add_zero] at h
  rw [h,mul_eq]
  exact P.vol_shift ..

lemma u_mono {x : s.Page p A} {y : s.Page p D} {e : A.Iso D}
    (h : S.Witness x e.hom y) (z : S.Pool s p) :
    u P (S.q x * z) ≤ u P (S.q y * z) := by
  induction z using ind with | _ E z =>
  exact Witness.vol_le_of_iso P (e := e.mul (.refl E)) (h.mul Witness.aid)

lemma u_bounds (x : s.Page p A) :
    ∃ d, ∀ z : S.Pool s p, |u P (S.q x * z) - u P (O A * z)| ≤ d := by
  obtain ⟨d,hi,lo⟩ := S.bounds x
  refine ⟨d,fun z => ?_⟩
  have l := u_mono P (e := .refl _) lo z
  have r := u_mono P (e := .refl _) hi z
  rw [u_shift] at l r
  rw [abs_le,O]
  constructor <;> linarith

/-- Same-grade classes substitute for one another at bounded cost. -/
lemma substitution {x y : S.Pool s p} (a : x.grade = y.grade) :
    ∃ d, 0 ≤ d ∧ ∀ z, |u P (x*z) - u P (y*z)| ≤ d := by
  induction x using ind with | _ A x =>
  induction y using ind with | _ D y =>
  obtain ⟨b,hx⟩ := u_bounds P (S := S) x
  obtain ⟨c,hy⟩ := u_bounds P (S := S) y
  refine ⟨max (b+c) 0,le_max_right ..,fun z => ?_⟩
  have h := hx z
  rw [u_O P (show A.Same D from a) z] at h
  apply le_trans _ (le_max_left ..)
  exact (abs_sub_le _ _ _).trans (add_le_add h (by rw [abs_sub_comm]; exact hy z))

end Pool
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
