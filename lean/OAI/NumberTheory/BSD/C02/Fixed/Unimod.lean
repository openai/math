module

public import OAI.NumberTheory.BSD.C02.Fixed.Ops
public import OAI.NumberTheory.BSD.C02.Compare.Comb
import OAI.NumberTheory.BSD.C02.Fixed.ColumnBasis

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Matrix
open scoped Classical

variable {A B : Slot}

/-- Integral unimodular scored matrix as a comparison tensor on `A`
with extra alphabet `B`. -/
def Comb.toCT (x : Comb ℤ (A * B)) : CT A B where
  C := x.col
  coef := x.mat.map (Int.castRingHom ℚ)
  score := x.score
  full := by
    let y := x.map (Int.castRingHom ℚ)
    change Card.Wide y.mat
    exact Card.Wide.iff.mpr ⟨y.inv, y.right⟩

open ColumnBasis

private theorem clear {a : Type} [Fintype a] (f : a → ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∀ i, ∃ z : ℤ, (z:ℚ) = c * f i := by
  refine ⟨∏ i, (f i).den, Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => (f i).den_pos.ne'), fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (f := fun i => (f i).den)
    (Finset.mem_univ i)
  refine ⟨(f i).num * k, ?_⟩
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  simp

private theorem unimod_card (x : Card A B) (inv : Matrix x.C (A × B) ℚ)
    [DecidableEq x.C] (right : x.coef * inv = 1) (left : inv * x.coef = 1) :
    ∃ z : Comb ℤ (A*B), x ≤ z.toCT.toCard ∧ z.toCT.toCard ≤ x := by
  obtain ⟨c, hc, clears⟩ := clear <| Sum.elim
    (fun ij : (A × B) × x.C => x.coef ij.1 ij.2)
    (fun ij : x.C × (A × B) => inv ij.1 ij.2)
  obtain ⟨C, k, -, h⟩ := cleanup_square c hc
  obtain ⟨M, N, right', left', g⟩ := h x.score x.coef inv right left
    (fun i j => clears (.inl (i,j))) (fun i j => clears (.inr (i,j)))
  let : DecidableEq (A*B) := inferInstanceAs (DecidableEq (A × B))
  let z := Comb.of (A*B) x.C M N right' left' x.score
  let y : Card A B := ⟨x.C, M.map (Int.castRingHom ℚ), x.score⟩
  suffices x ≤ y ∧ y ≤ x from ⟨z, this⟩
  constructor
  · refine ⟨_, ?_, g.low'⟩
    change M.map _ * (N.map _ * x.coef) = _
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, right',
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · refine ⟨_, ?_, g.low⟩
    change x.coef * (inv * M.map _) = M.map _
    rw [← Matrix.mul_assoc, right, Matrix.one_mul]

theorem CT.unimod (x : CT A B) :
    ∃ z : Comb ℤ (A*B), x ≤ z.toCT ∧ z.toCT ≤ x := by
  obtain ⟨t, R, ind, eq, low⟩ := choose_matrix x.coef x.score
  obtain ⟨invMap, right⟩ := x.full _ (1 : Matrix (A × B) (A × B) ℚ)
  let V := R * invMap
  let U := x.coef.submatrix id (Subtype.val : t → _)
  have h : U * V = 1 := by
    unfold U V; rw [← Matrix.mul_assoc, eq, right]
  have : Nonempty t := by
    by_contra hne
    have := not_nonempty_iff.mp hne
    obtain ⟨i⟩ := (inferInstance : Nonempty (A × B))
    have := congrArg (fun M => M i i) h
    simp [Matrix.mul_apply] at this
  let y : Card A B := ⟨.of t, U, fun i => x.score i⟩
  have a : x.toCard ≤ y := ⟨R, eq, low⟩
  have b : y ≤ x.toCard := Card.le_of_match (Subtype.val : t → _) (fun _ _ => rfl) (fun _ => le_rfl)
  have h' : V * U = 1 := cancel (M := U) ind (by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one])
  let : DecidableEq y.C := inferInstanceAs (DecidableEq t)
  obtain ⟨z, hz, kz⟩ := unimod_card y V h h'
  exact ⟨z, a.trans hz, kz.trans b⟩

end OAI.NumberTheory.BSD.C02
