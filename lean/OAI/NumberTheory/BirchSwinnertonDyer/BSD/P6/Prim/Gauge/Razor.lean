module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame

/-!
# A spreading criterion

An additive commutator in the matrix algebra detects spanning by four group elements.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge

open Nat (Primes)
open Common Patch
local notation "c" => qbarConj

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k]

private theorem pair {A : Type} [Ring A] [Nontrivial A] [Algebra k A] (C H : A)
    (u : IsUnit (H*C - C*H)) {x y : k} (e : x • (1 : A) + y • C = 0) :
    x = 0 ∧ y = 0 := by
  have ey : y = 0 := by
    have h : y • (H*C - C*H) = 0 := by
      calc
        _ = H * (x • 1 + y • C) - (x • 1 + y • C) * H := by
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            add_sub_add_left_eq_sub, smul_sub]
        _ = 0 := by simp [e]
    exact (smul_eq_zero.mp h).resolve_right u.ne_zero
  exact ⟨by simpa [ey] using e, ey⟩

private theorem four {A : Type} [Ring A] [Nontrivial A] [Algebra k A] (C H : A)
    (u : IsUnit (H*C - C*H)) : LinearIndependent k ![(1 : A), C, H, C*H] := by
  refine Fintype.linearIndependent_iff.mpr fun f e => ?_
  let P (x y : k) := x • (1 : A) + y • C
  have he : P (f 0) (f 1) + P (f 2) (f 3) * H = 0 := by
    simpa [P, Fin.sum_univ_succ, add_mul, add_assoc] using e
  have comm (x y : k) : C * P x y = P x y * C := by simp [P, mul_add, add_mul]
  have q : P (f 2) (f 3) = 0 := by
    apply u.mul_left_inj.mp
    rw [zero_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← comm _ _, mul_assoc C,
      eq_neg_of_add_eq_zero_right he, mul_neg, neg_mul, comm, sub_self]
  rw [q, zero_mul, add_zero] at he
  obtain ⟨h₀,h₁⟩ := pair C H u he
  obtain ⟨h₂,h₃⟩ := pair C H u q
  intro i
  fin_cases i <;> assumption

variable {p : Primes}

/-- A single commutator test suffices for both spreading and the conjugation condition. -/
theorem razor (o : Gauge) (ρ : RepMat Γ ι ℤ_[p]) (i : ℤ_[p] →+* k)
    (size : Fintype.card ι = 2)
    (sharp : i (1 - ρ o.σ).det ≠ 0) (a : ℤ_[p]) :
    Spread ρ a i := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [size]; decide)
  let R := pushM i ρ
  have u₀ : IsUnit (1 - R o.σ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [RingHom.map_det, map_sub, map_one] at sharp
    exact sharp
  have u : IsUnit (R o.loop * R c - R c * R o.loop) := by
    have e : o.σ * (o.loop * c) = c * o.loop := by
      rw [σ, mul_assoc, inv_mul_cancel_left, mul_assoc, show c * c = 1 from by simpa only [inv_qbarConj] using mul_inv_cancel c, mul_one]
    have hu := u₀.mul ((Group.isUnit (o.loop * c)).map R)
    rwa [sub_mul, one_mul, ← map_mul R o.σ, e, map_mul, map_mul] at hu
  constructor
  · apply top_unique
    rw [← (four _ _ u (k := k)).span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix, size])]
    refine Submodule.span_mono ?_
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ⟨1, map_one R⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_, map_mul R _ _⟩
  · intro e
    change i a • R c = 1 at e
    have h := (pair _ _ u (x := (-1 : k)) (y := i a) (by simp [e])).1
    exact neg_ne_zero.mpr one_ne_zero h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
