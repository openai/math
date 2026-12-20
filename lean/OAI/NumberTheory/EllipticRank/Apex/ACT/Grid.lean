module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Apex.Shape

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

/-- Mutable-axis alphabet. -/
abbrev Square (s : Spec ι) (m n : ℕ) := s.axes → Fin m × Fin n

omit [Fintype ι] in
@[simp] lemma card_square (s : Spec ι) (m n : ℕ) :
    Nat.card (Square s m n) = (m*n)^s.axes.card := by
  simp [Square,Nat.card_eq_fintype_card]

/-- Microscopic grid parameters and disjoint batches of columns (resp. rows)
indexed by axis labels. `U`, `V` knot counts on X, Z; `H` extra color
multiplicity; `l`, `m` batch sizes; `r` trim factor. -/
structure Grid (s : Spec ι) (B : Block G) where
  U : ℕ
  V : ℕ
  H : ℕ
  l : ℕ
  m : ℕ
  r : ℝ
  col : Square s H V × Fin l ↪ B.I
  row : Square s (H+U) U × Fin m ↪ B.R

/-- Target X/Y rate ratio per slot in the microscopic facets. -/
def Block.load (B : Block G) := (B.Ry/B.Rx)^(dim ι+1)/B.t^dim ι

/-- `yield` tracks the fraction of columns assigned; `size` and `rows`
are the two rectangular shape requirements in `Chunk.Wet`. -/
structure Grid.Good (L : Grid s B) : Prop where
  spec : s.Valid
  block : B.Valid s 1
  v : s.P ≤ L.V
  u : (1+B.t)*L.V ≤ L.U
  r_pos : 0 < L.r
  r_lt : L.r < 1
  trim : 1-s.q ≤ L.r ^ dim ι
  yield : 0 < Nat.card B.J →
    (1 - 200*s.q) * Nat.card B.I ≤ (L.H * (L.V : ℝ)) ^ s.axes.card * L.l
  size : Nat.card B.J ≤ s.q^2 * L.l
  rows : 0 < Nat.card B.J → (1+B.load)*L.l ≤ L.m

omit [Fintype ι] in
lemma Spec.Valid.cashbox (g : s.Valid) :
    0 < s.q ∧ s.q ≤ 1/10^6 ∧ 0 < s.h ∧ s.h ≤ s.q ∧
    0 < s.δ ∧ s.δ ≤ s.q*s.h ∧ 1/s.q ≤ s.P :=
  ⟨g.q_pos,g.q_le,g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.P_ge⟩

omit [Fintype ι] in
lemma Spec.Valid.P_big (g : s.Valid) : 10^6 ≤ s.P := by cash [g.cashbox]

omit [Fintype ι] in
lemma Spec.Valid.P_pos (g : s.Valid) : 0 < s.P := lt_of_lt_of_le (by norm_num) g.P_big

namespace Grid

/-- Choose batch sizes given column and row budgets `X`, `Y`, label counts
`D`, `F` and load `b`. -/
lemma round {D F X Y q b : ℝ} {J : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hD : 0 < D) (hF : 0 < F) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : 0 ≤ b)
    (hx : J*D ≤ q^3*X)
    (hy : 0 < J → (1-50*q)*(1+b)*(X/D) ≤ Y/F) :
    ∃ l m : ℕ, D*l ≤ X ∧ F*m ≤ Y ∧
      (0 < J → (1-200*q)*X ≤ D*l) ∧
      J ≤ q^2*l ∧
      (0 < J → (1+b)*l ≤ m) := by
  rcases J.eq_zero_or_pos with rfl | hJ
  · exact ⟨0,0,by simp [hX,hY]⟩
  specialize hy hJ
  rw [← le_div_iff₀ hD,mul_div_assoc] at hx
  simp_rw [← div_le_iff₀' hD,← le_div_iff₀' hD,← le_div_iff₀' hF,mul_div_assoc]
  generalize X/D = x, Y/F = y at *
  refine ⟨⌊(1-100*q)*x⌋₊,⌊y⌋₊,?_⟩
  have : 1 ≤ q*x := by cash
  simp only [hJ,true_implies]
  refine ⟨?_,?_,?_,?_,?_⟩
  · cash
  · cash
  · cash
  · cash
  · cash

lemma columns {P q D X J : ℝ}
    (hq : 0 < q) (hP : 1 ≤ P) (hbig : 1/q ≤ P)
    (hD : D ≤ P^100) (hJ : 0 ≤ J)
    (h : P^200 * J * 1 ≤ X) :
    J*D ≤ q^3*X := by
  rw [mul_one] at h
  calc
    _ ≤ (P*q)^3*(P^100*J) := by
      rw [mul_comm (P^100)]
      refine (mul_le_mul_of_nonneg_left hD hJ).trans ?_
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀ hq).mp hbig))
    _ = q^3 * (P^103 * J) := by ring
    _ ≤ q^3 * X := mul_le_mul_of_nonneg_left (le_trans (by gcongr; norm_num) h)
      (by positivity)

lemma fraction {q T d f : ℝ} {n : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hf : 0 < f) (hn : n ≤ 12)
    (h : (1 - 3*q)*f ≤ T*d) :
    (1 - 50*q)*f^n ≤ (1-q)*T^n*d^n := by
  have nstep : 1 - 36*q ≤ (1-3*q)^n := by
    rw [sub_eq_add_neg 1 (3*q)]
    exact le_trans (by cash) (one_add_mul_le_pow (by linarith) n)
  rw [mul_assoc, ← mul_pow]
  calc
    _ ≤ ((1-q)*(1-3*q)^n)*f^n := mul_le_mul_of_nonneg_right (by cash) (by positivity)
    _ ≤ (1-q)*(T*d)^n := by
      rw [mul_assoc, ← mul_pow]
      have hq1 : 0 ≤ 1-q := by cash
      have hq3 : 0 ≤ 1-3*q := by cash
      gcongr

lemma rows {q D F X Y b T : ℝ} (hD : 0 < D) (hF : 0 < F)
    (hx : 0 ≤ X) (hb : 0 ≤ b)
    (e : (1-50*q)*F ≤ (1-q)*T*D)
    (h : (1-q)*X*T*(1+b) ≤ Y) :
    (1-50*q)*(1+b)*(X/D) ≤ Y/F := by
  rw [← mul_div_assoc, div_le_div_iff₀ hD hF]
  calc
    _ = ((1-50*q)*F)*(X*(1+b)) := by ring
    _ ≤ ((1-q)*T*D)*(X*(1+b)) := by gcongr
    _ = ((1-q)*X*T*(1+b))*D := by ring
    _ ≤ Y*D := by gcongr

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
