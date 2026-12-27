module
public import Mathlib.Tactic.NoncommRing

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Gadget

/-!
# Raising matrices

Elementary sl₂ algebra in an orthonormal basis, and nilpotent
exponential cons formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
namespace Ladder
open scoped _root_.Matrix Kronecker
open _root_.Matrix Matrix

variable {A B : Type} [Fintype A] [Fintype B]

abbrev Square (X : Type) := Matrix X X ℚ

def bracket (E F : Square A) := E*F-F*E
def weight (E : Square A) := bracket E Eᵀ
def casimir (E : Square A) :=
  let s := E*Eᵀ + Eᵀ*E
  s + s + weight E * weight E

def Raising (E : Square A) := bracket (weight E) E = E+E

theorem weight_symm (E : Square A) : (weight E)ᵀ = weight E := by
  simp [weight,bracket]

theorem Raising.comm {E : Square A} (h : Raising E) :
    casimir E * E = E * casimir E := by
  let H := weight E
  have hw : E*Eᵀ-Eᵀ*E = H := rfl
  have he : H*E-E*H = E+E := h
  change (_ + H*H)*E = E*(_ + H*H)
  linear_combination (norm := noncomm_ring)
    H*he + he*H - E*hw - hw*E - E*hw - hw*E

theorem Raising.trace_casimir {E : Square A} (h : Raising E) :
    trace (casimir E) = 6 * trace (E*Eᵀ) := by
  have e : trace (weight E * weight E) = trace ((E+E)*Eᵀ) := by
    change trace (weight E * (E*Eᵀ-Eᵀ*E)) = _
    rw [← h,bracket,mul_sub,sub_mul,trace_sub,trace_sub,mul_assoc,mul_assoc E,
      ← mul_assoc (weight E) Eᵀ, trace_mul_comm _ E]
  simp only [casimir,trace_add,e,add_mul]
  rw [trace_mul_comm Eᵀ]; ring

theorem Raising.trace_zero {E : Square A} (h : Raising E) : trace E = 0 := by
  have := congrArg trace h
  rw [bracket, trace_sub,trace_mul_comm,trace_add] at this
  linarith

structure Smooth (E : Square A) (n : ℕ) : Prop where
  raising : Raising E
  trace : 8 * trace (E*Eᵀ) = n * (Fintype.card A : ℚ)

theorem Smooth.trace_casimir_le {E : Square A} {n} (h : Smooth E n) :
    Matrix.trace (casimir E) ≤ n * (Fintype.card A : ℚ) := by
  rw [h.raising.trace_casimir]
  have : 0 ≤ n * (Fintype.card A : ℚ) := by positivity
  linarith [h.trace]

theorem Smooth.rename {E : Square A} {n} (h : Smooth E n) (e : B ≃ A) :
    Smooth (E.submatrix e e) n := by
  constructor
  · unfold Raising weight bracket
    have sub (X Y : Square A) : X.submatrix e e - Y.submatrix e e =
        (X-Y).submatrix e e := rfl
    simp only [transpose_submatrix, submatrix_mul_equiv, sub]
    exact congrArg (fun M => M.submatrix e e) h.raising
  · rw [transpose_submatrix, submatrix_mul_equiv,show Matrix.trace ((E*Eᵀ).submatrix e e) = Matrix.trace _ from
        e.sum_comp ((E*Eᵀ).diag),Fintype.card_congr e]
    exact h.trace

variable [DecidableEq A] [DecidableEq B]

def meet (E : Square A) (F : Square B) : Square (A × B) := E ⊗ₖ 1 + 1 ⊗ₖ F

theorem meet_bracket (E E' : Square A) (F F' : Square B) :
    bracket (meet E F) (meet E' F') = meet (bracket E E') (bracket F F') := by
  simp [bracket,meet,add_mul,mul_add,← mul_kronecker_mul]
  ext; simp; ring

omit [Fintype A] [Fintype B] in
theorem transpose_meet (E : Square A) (F : Square B) :
    (meet E F)ᵀ = meet Eᵀ Fᵀ := by
  ext; simp [meet,one_apply,eq_comm]

theorem Smooth.combine {E : Square A} {F : Square B} {m n}
    (h : Smooth E m) (k : Smooth F n) : Smooth (meet E F) (m+n) := by
  constructor
  · rw [Raising,weight,transpose_meet,meet_bracket,meet_bracket,← weight,← weight,
      h.raising,k.raising]
    ext; simp [meet]; ring
  · rw [transpose_meet]
    simp [meet,add_mul,mul_add,← mul_kronecker_mul,trace_kronecker,h.raising.trace_zero]
    linear_combination (Fintype.card B : ℚ)*h.trace + (Fintype.card A : ℚ)*k.trace

def rung (E : Square A) (j : ℕ) := (j.factorial : ℚ)⁻¹ • E^j

@[simp] theorem rung_zero (E : Square A) : rung E 0 = 1 := by simp [rung]
@[simp] theorem rung_one (E : Square A) : rung E 1 = E := by simp [rung]

theorem pow_meet {E : Square A} (h : E*E = 0) (F : Square B) (j : ℕ) :
    (meet E F)^(j+1) = 1 ⊗ₖ (F^(j+1)) + ((j:ℚ)+1) • (E ⊗ₖ (F^j)) := by
  induction j with
  | zero => simp [meet,add_comm]
  | succ j ih =>
    rw [pow_succ,ih,meet]
    simp [add_mul,mul_add,← mul_kronecker_mul,h,← pow_succ,add_smul]
    abel

theorem rung_meet {E : Square A} (h : E*E = 0) (F : Square B) (j : ℕ) :
    rung (meet E F) (j+1) = 1 ⊗ₖ rung F (j+1) + E ⊗ₖ rung F j := by
  rw [rung,pow_meet h]
  ext
  simp [rung,Nat.factorial_succ]
  have hp : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

def rungTerm (E : Square A) (z : ℂ) (j : ℕ) :=
  z^j • (rung E j).map cplx

def climb (E : Square A) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range (n+1), rungTerm E z j

theorem rungTerm_zero (E : Square A) (z : ℂ) : rungTerm E z 0 = 1 := by
  simp [rungTerm]

theorem climb_one (E : Square A) (z : ℂ) : climb E 1 z = 1 + z • (E.map cplx) := by
  simp [climb,Finset.sum_range_succ,rungTerm]

theorem climb_meet {E : Square A} (h : E*E = 0) {F : Square B} {n}
    (k : rung F (n+1) = 0) (z : ℂ) :
    climb (meet E F) (n+1) z = climb E 1 z ⊗ₖ climb F n z := by
  have c (j) : rungTerm (meet E F) z (j+1) =
      1 ⊗ₖ rungTerm F z (j+1) + (z • E.map cplx) ⊗ₖ rungTerm F z j := by
    rw [rungTerm, rung_meet h]
    ext x y; by_cases e : x.1=y.1 <;> simp [rungTerm,one_apply,pow_succ,e] <;> ring
  have m : ∑ j ∈ Finset.range (n+1), rungTerm F z (j+1) = climb F n z - 1 := by
    rw [eq_sub_iff_add_eq, ← rungTerm_zero F z, ← Finset.sum_range_succ',
      Finset.sum_range_succ,climb]
    have l : rungTerm F z (n+1) = 0 := by simp [rungTerm,k]
    rw [l,add_zero]
  rw [climb_one,climb,Finset.sum_range_succ',rungTerm_zero]
  simp_rw [c]
  rw [Finset.sum_add_distrib]
  rw [show (1 : Matrix (A×B) (A×B) ℂ) = 1 ⊗ₖ 1 by simp]
  ext
  simp only [Matrix.add_apply,Matrix.sum_apply,kroneckerMap_apply,← Finset.mul_sum]
  simp only [← Matrix.sum_apply]
  rw [m,Matrix.sub_apply,climb]
  ring

theorem climb_rename (E : Square A) (e : B ≃ A) (n) (z) :
    climb (E.submatrix e e) n z = (climb E n z).submatrix e e := by
  have k (j : ℕ) : (E.submatrix e e)^j = (E^j).submatrix e e := by
    induction j with
    | zero => ext; simp [one_apply]
    | succ j ih => rw [pow_succ,pow_succ,ih,submatrix_mul_equiv]
  ext; simp [climb,rungTerm,rung,k,Matrix.sum_apply]

end Ladder

open Ladder
open scoped Kronecker _root_.Matrix

variable {X O Y P : Type} [Fintype X] [Fintype O] [Fintype Y] [Fintype P]
variable [Nonempty X] [Nonempty O] [Nonempty Y] [Nonempty P]
variable [DecidableEq X] [DecidableEq O] [DecidableEq Y] [DecidableEq P]

@[instance_reducible] def squareFrame (X O : Type)
    [Fintype X] [Fintype O] [Nonempty X] [Nonempty O] : Frame where
  X := X
  O := O
  I := O

abbrev Strike (X O : Type) [Fintype X] [Fintype O] [Nonempty X] [Nonempty O] :=
  (squareFrame X O).Spark

structure Hammer (X O : Type) [Fintype X] [Fintype O] [Nonempty X] [Nonempty O]
    (n : ℕ) where
  s : Strike X O
  size : s.F.n = 2*n
  E : Square (X × O)
  emits : s.Emits E 2
  smooth : Smooth E n

namespace Hammer
variable {m n : ℕ}

theorem emits_one (s : Strike X O) : s.Emits (1 : Square (X × O)) 0 := by
  intro o a
  have : s.block (1 : Square (X × O)) o a = if o=a then 1 else 0 := by
    ext; split <;> simp_all [Frame.Spark.block,Matrix.one_apply]
  rw [this]; split
  · exact .one
  · exact .zero _

omit [DecidableEq X] [DecidableEq O] in
theorem emits_mul {s : Strike X O} {A B : Square (X × O)} {i j}
    (a : s.Emits A i) (b : s.Emits B j) : s.Emits (A*B) (i+j) := by
  intro o p
  have : s.block (A*B) o p = ∑ t, s.block A o t * s.block B t p := by
    ext; simp [Frame.Spark.block,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    exact (Equiv.sum_comp s.matchHot _).symm
  rw [this]
  exact (s.F.space (i+j)).sum_mem (fun _ _ => (a ..).mul (b ..))

theorem rung_emits (h : Hammer X O n) (i) : h.s.Emits (rung h.E i) (2*i) := by
  have p : h.s.Emits (h.E^i) (2*i) := by
    induction i with
    | zero => rw [pow_zero]; exact emits_one _
    | succ i ih =>
      rw [pow_succ,mul_add,mul_one]
      exact emits_mul ih h.emits
  exact fun o a => (p o a).smul _

theorem rung_stop (h : Hammer X O n) : rung h.E (n+1) = 0 := by
  apply Matrix.ext
  rintro ⟨x,o⟩ ⟨y,a⟩
  obtain ⟨x,rfl⟩ := h.s.matchHot.surjective x
  obtain ⟨y,rfl⟩ := h.s.matchHot.surjective y
  exact Matrix.ext_iff.mpr ((h.rung_emits (n+1) o a).eq_zero (by rw [h.size]; omega)) x y

@[instance_reducible] def rename (h : Hammer X O n) (e : Y ≃ X) (d : P ≃ O) :
    Hammer Y P n where
  s := ⟨h.s.F,h.s.full,h.s.pos,h.s.matchHot.trans e.symm⟩
  size := h.size
  E := h.E.submatrix (e.prodCongr d) (e.prodCongr d)
  emits := by
    intro p q
    convert h.emits (d p) (d q) using 1
    ext i j
    change h.E (e (e.symm _), d p) (e (e.symm _), d q) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    rfl
  smooth := h.smooth.rename _

@[instance_reducible] def pair (h : Hammer X O m) (k : Hammer Y P n) :
    Hammer (X × Y) (O × P) (n+m) where
  s := ⟨h.s.F.pair k.s.F, h.s.full.pair k.s.full,
    add_pos h.s.pos k.s.pos, h.s.matchHot.prodCongr k.s.matchHot⟩
  size := (show h.s.F.n + k.s.F.n = _ by rw [h.size,k.size]; omega)
  E := (meet h.E k.E).submatrix Gadget.swap Gadget.swap
  emits p q :=
    ((h.emits p.1 q.1).kron (e:=0) (emits_one k.s p.2 q.2)).add
      ((emits_one h.s p.1 q.1).kron (e:=1) (k.emits p.2 q.2))
  smooth := (add_comm m n ▸ h.smooth.combine k.smooth : Smooth _ (n+m)).rename _

end Hammer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
