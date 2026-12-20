module
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

universe u

class RowContact : Prop where
  /-- Estimate for transition entries from contact.
  The fields and finite sets need not be the same. Only the
  system being inverted needs determinant unit at this prime. -/
  entry (E : Curve) {F G : NF} {S T : Finset Nat.Primes} {P Q : E.Point KB}
      (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational G)
      {p} (hp : E.Good p) (hT : p ∈ T) (v : Abs (some p))
      {n : ℕ} (i j : Fin n) :
      v.abs ((E.jetRows F P S n * (E.jetRows G Q T n)⁻¹) i j) ≤
        Real.exp (-E.contact v (P-Q) * ((j.val - i.val : ℕ) : ℝ))

  prefix_approx (E : Curve) {F : NF} {S : Finset Nat.Primes} {P Q : E.Point KB}
      (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational F)
      {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
      ∃ M : Matrix (Fin k) (Fin l) KB,
        (∀ i j, M i j ∈ F) ∧ (∀ i j, v.abs (M i j) ≤ 1) ∧
        ∀ i j, v.abs ((cutRows k (E.jetRows F P S n) -
          M * cutRows l (E.jetRows F Q S n)) i j) ≤
            Real.exp (-E.contact v (P-Q) * ((l+1-k : ℕ) : ℝ))

class RowLocal : Prop where
  stack {ι : Type u} [Fintype ι] [DecidableEq ι]
      (E : Curve) {F : NF} {S : Finset Nat.Primes}
      {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational F)
      {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      (hi : Function.Injective P)
      (hc : ∀ i j, i ≠ j → E.contact v (P i - P j) = 0)
      {n : ℕ} {k : ι → ℕ} (hk : ∑ i, k i < n) :
      ∃ B : Matrix (Fin n) ((i : ι) × Fin (k i)) KB,
        (∀ i j, B i j ∈ F) ∧ (∀ i j, v.abs (B i j) ≤ 1) ∧
        stackRows k (fun i => E.jetRows F (P i) S n) * B = 1

  interpolation {ι : Type u} [Fintype ι]
      (E : Curve) {F : NF} {S : Finset Nat.Primes}
      {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational F)
      {Q : E.Point KB} (hQ : Q ∈ E.rational F)
      {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p))
      {L : ℝ} (hL : 0 < L)
      (hc : ∀ i j, i ≠ j → E.contact v (P i - P j) = L)
      (hc' : ∀ i, E.contact v (Q - P i) = L)
      {a : KB} (ha : a ∈ F) (hv : v.abs a = Real.exp (-L))
      {n k e t : ℕ} (hk : k < n) (he : e < n) (ht : k ≤ t + 1) :
      ∃ M : ι → Matrix (Fin k) (Fin e) KB,
        (∀ z i j, M z i j ∈ F) ∧ (∀ z i j, v.abs (M z i j) ≤ 1) ∧
        ∀ i j, v.abs (((a^t) • cutRows k (E.jetRows F Q S n) -
          ∑ z, M z * cutRows e (E.jetRows F (P z) S n)) i j) ≤
            Real.exp (-L * Fintype.card ι * e)

end OAI.NumberTheory.BSD.RADCOM
