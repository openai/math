module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Numerical estimates for homogenization
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

def K (ι : Type) [Fintype ι] (C : ℕ) := 2 + d ι * C

def bound (ι : Type) [Fintype ι] (C : ℕ) := d ι * K ι C + C

structure Params (ι : Type) [Fintype ι] where
  C : ℕ
  L : ℕ
  r : ℕ
  N : ℕ
  δ : ℝ
  L_pos : 0 < L
  δ_pos : 0 < δ
  big : L^2 ≤ N
  C_le : C ≤ L
  r_le : r ≤ L
  short : d ι * (1+d ι*r+d ι) * (C+1) ≤ L
  error : (L:ℝ)^2 ≤ N * (δ/2)

variable {ι : Type} [Fintype ι] (p : Params ι)

/-- Level clearing each atom. -/
def Params.h := 1 + d ι * p.r

/-- Level clearing each letter. -/
def Params.n := K ι p.C * p.N

/-- Level clearing a short relation. -/
def Params.b := (p.h + d ι) * p.C

theorem Exact.max {a m z} (e : Exact (ι := ι) a m z) (i) : exp a m z i ≤ d ι * a := by
  rw [← e.total]
  exact le_trans (Finset.single_le_sum (f := exp a m z) (by intros; omega)
    (Finset.mem_univ i)) (Nat.le_add_right _ _)

theorem Exact.nz {a z} (e : Exact (ι := ι) a 0 z) (ha : 0 < a) : exp a 0 z ≠ 0 := by
  intro h
  have eq := e.total
  have pos := Nat.mul_pos (show 0 < d ι from Nat.zero_lt_succ _) ha
  rw [← eq,h] at pos
  simp at pos

theorem Params.atom_short : d ι * p.h ≤ p.L := by
  refine le_trans ?_ p.short
  rw [← mul_one (d ι * p.h)]
  unfold h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (by omega)

theorem Params.b_short : d ι * p.b ≤ p.L := by
  refine le_trans ?_ p.short
  rw [b,h,← mul_assoc]
  gcongr; omega

theorem Params.h_le : p.h ≤ p.L :=
  le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)) p.atom_short

theorem Params.L_le : p.L ≤ p.N := by
  apply le_trans _ p.big
  rw [sq]; exact Nat.le_mul_of_pos_left _ p.L_pos

theorem Params.N_pos : 0 < p.N := p.L_pos.trans_le p.L_le

theorem Params.n_pos : 0 < p.n := Nat.mul_pos (by unfold K; omega) p.N_pos

theorem Params.offset {l k : ℕ} (hl : l ≤ k*p.L) :
    l*p.h ≤ k*p.L^2 := by
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul hl p.h_le

theorem Params.clear {l k} {z : ι → ℤ} (hl : l ≤ k*p.L) (hz : ∀ i, |z i| ≤ (k*p.C*p.N : ℕ)) :
    Exact (ι := ι) (k*p.n) (l*p.h) z := by
  apply exact_of hz
  have g := le_trans (p.offset hl) (Nat.mul_le_mul_left _ p.big)
  unfold n K
  ring_nf at g ⊢
  omega

theorem Params.slot {l k : ℕ} {z : ι → ℤ} {u v : ℝ} (hl : l ≤ k*p.L) (hk : 0 < k)
    (e : Exact (k*p.n) (l*p.h) z) (i)
    (hz : (z i : ℝ)/(k*p.N) ≤ u + p.δ/2 ∧ -(z i : ℝ)/(k*p.N) ≤ v + p.δ/2) :
    let y := (exp (k*p.n) (l*p.h) z (some i) : ℝ) / p.N / k;
    -v + K ι p.C - p.δ ≤ y ∧ y ≤ u + K ι p.C + p.δ := by
  have eq := congrArg (Int.cast (R := ℝ)) (e (some i))
  change _ = Int.cast (_ + z i - _) at eq
  push_cast at eq
  dsimp only
  rw [eq, div_div, mul_comm (p.N : ℝ)]
  have k' : (0:ℝ) < k := by exact_mod_cast hk
  have pos : 0 < (k : ℝ) * p.N := mul_pos k' (by exact_mod_cast p.N_pos)
  rw [le_div_iff₀ pos, div_le_iff₀ pos, n,Nat.cast_mul]
  rw [div_le_iff₀ pos,div_le_iff₀ pos] at hz
  have o : (l:ℝ) * p.h ≤ k * (p.N * (p.δ / 2)) :=
    le_trans (by exact_mod_cast p.offset hl) (mul_le_mul_of_nonneg_left p.error k'.le)
  have lo : (0:ℝ) ≤ (l:ℝ)*p.h := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor <;> linarith only [hz,o,lo]

theorem Params.size (k : ℕ) :
    d ι * (k*p.n) ≤ k*(bound ι p.C*p.N) := by
  rw [bound, n, add_mul, mul_add]
  apply le_trans _ (Nat.le_add_right _ _)
  exact le_of_eq (by ring)

theorem Params.b_le {w : ℕ} (hw : 0 < w) :
    p.b + d ι * (p.C*p.N) ≤ w*p.n := by
  apply le_trans _ (Nat.le_mul_of_pos_left p.n hw)
  have g : p.b ≤ p.N :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)) (le_trans p.b_short p.L_le)
  rw [n, K, add_mul, mul_assoc]
  omega

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
