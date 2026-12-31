module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Keys
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.Radio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.RadioSet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack

/-! # Expense ledger for marker operators -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
open Cap ED Scale
variable (D)

/-- Gauge on the generated leaves. -/
def penBall [Algebra K0 D.R] [Quartic] [Package]
    (m : ℕ) [NeZero m] (c : D.U) (r : ℝ) : Set (D.leaves (Coef.pair m)) :=
  {v | D.B.Gauge c r v.val}

abbrev size (c : D.U) := D.A.vol D.w c

/-- Uniform expense target on all tight pages. -/
def Gold : Prop :=
  ∀ (D : Desk) [D.Cursor] [D.Mobile] [D.Supply] [Algebra K0 D.R]
    [Quartic] [Package] [D.B.Scalar] [SMulCommClass K0 D.E.R D.R]
    (m : ℕ) [NeZero m] (i : ℕ) (a : ℝ) (L : ℕ) (c : D.U) (H t : ℝ),
    D.Bound c → 2 ≤ H → H^200 ≤ t →
    let d := c + D.fare i ((D.orb i).leverFee a L • Pin.H)
    Expense D.E (D.penBall m c) (D.penBall m d)
      (D.run i _ ((D.orb i).lever a L)) t (D.size d / H)

theorem size_nonneg (c) : 0 ≤ D.size c := D.A.vol_nonneg D.w c

theorem size_mono : Monotone D.size := by
  intro c d h
  obtain ⟨_,hc,hd⟩ := ((eventually_supported c).and (eventually_supported d)).exists
  unfold size
  rw [D.A.vol_display D.w hc,D.A.vol_display D.w hd]
  refine Finset.prod_le_prod₀ (fun _ _ => D.A.factor_nonneg ..) ?_
  intro i _
  exact div_le_div_of_nonneg_right
    (max_le_max (add_le_add le_rfl (D.A.gw_mono i h)) le_rfl) (D.w.pos i).le

variable [Algebra K0 D.R] [Quartic] [Package] [D.Cursor] [D.Supply] [D.Mobile]
variable (m : ℕ) [NeZero m] (i : ℕ)

/-- Expense in convenient units (cost units: output volume / (240 H);
expansion units: exponent to base H). -/
def Tab (A : D.keyboard i) (c d : D.U) (r : ℕ) (k : ℝ) :=
  ∀ H : ℝ, 2 ≤ H →
    Expense D.E (D.penBall m c) (D.penBall m d)
      (D.run i _ A) (H^r) (k * (D.size d / (240*H)))

/-- Ledger hypothesis needed for Gold. -/
structure Pearls : Prop where
  ball (c) : Expense.Ball D.E (D.penBall m c)
  nib (x n) {c} : D.Bound c →
    D.Tab m i ((D.orb i).op x n) c
      (c + D.fare i ((D.orb i).charge x n • Pin.H)) 21 1

variable {D m i} {c d : D.U} {A B : D.keyboard i} {r s : ℕ} {k l : ℝ}
variable (p : Pearls D m i)
include p

namespace Tab

theorem zero : D.Tab m i 0 c d r 0 := by
  intro H h
  rw [map_zero,zero_mul]
  exact (Expense.zero (p.ball c) (p.ball d)).mono (p.ball d) (one_le_pow₀ (by linarith)) le_rfl

theorem one : D.Tab m i 1 c c 0 0 := by
  intro H h
  rw [map_one,zero_mul,pow_zero]
  exact Expense.one (p.ball c)

theorem bigger (e : D.Tab m i A c d r k) (h : r ≤ s) :
    D.Tab m i A c d s k :=
  fun H hH => (e H hH).mono (p.ball d) (pow_le_pow_right₀ (by linarith) h) le_rfl

theorem add (e : D.Tab m i A c d r k) (f : D.Tab m i B c d r l) :
    D.Tab m i (A+B) c d (r+2) (k+l) := by
  intro H h
  rw [map_add,add_mul,pow_add,pow_two,mul_comm (H^r)]
  refine ((e H h).add (p.ball c) (p.ball d) (f H h)).mono (p.ball d) ?_ le_rfl
  rw [max_self]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) _)

theorem neg (e : D.Tab m i A c d r k) :
    D.Tab m i (-A) c d (r+2) k := by
  intro H h
  rw [map_neg,pow_add,pow_two,mul_comm (H^r)]
  exact ((e H h).neg (p.ball d)).mono (p.ball d)
    (mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) _)) le_rfl

theorem sub (e : D.Tab m i A c d r k) (f : D.Tab m i B c d r l) :
    D.Tab m i (A-B) c d (r+2+2) (k+l) := by
  rw [sub_eq_add_neg]
  exact add p (bigger p e (by omega)) (neg p f)

theorem mul {c'} (e : D.Tab m i A c' d r k) (f : D.Tab m i B c c' s l)
    (h : c' ≤ d) (hl : 0 ≤ l) :
    D.Tab m i (A*B) c d (r+s) (k+l) := by
  intro H hH
  rw [map_mul,add_mul,pow_add]
  exact (e H hH).comp (p.ball c) ((f H hH).mono (p.ball c') le_rfl
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (D.size_mono h) (by linarith)) hl))

theorem sum (n : ℕ) (A : ℕ → D.keyboard i) (e : ∀ j, D.Tab m i (A j) c d r k) :
    D.Tab m i (∑ j ∈ Finset.range n, A j) c d (r+n*2) (n*k) := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul k]
    exact zero p
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul,← add_assoc,
      Nat.cast_succ,add_mul,one_mul]
    exact add p ih (bigger p (e _) (by omega))

theorem say (hc : D.Bound c) (x w) :
    D.Tab m i ((D.orb i).say x w) c
      (c+D.fare i ((D.orb i).cost x w • Pin.H)) (w.length * 21) (w.length) := by
  induction w with
  | nil =>
    simp only [Globe.say,Globe.cost,List.map_nil,List.prod_nil,List.sum_nil,
      zero_smul,map_zero,add_zero,List.length_nil,zero_mul,Nat.cast_zero]
    exact one p
  | cons n w ih =>
    rw [Globe.say_cons,Globe.cost_cons,add_smul,map_add,add_left_comm,
      List.length_cons,Nat.succ_mul,Nat.cast_add,Nat.cast_one]
    rw [add_comm (D.fare _ ((D.orb i).charge x n • Pin.H)),
      add_comm (_*21),add_comm (_:ℝ) 1]
    exact mul p (p.nib x n (hc.add rfl)) ih
      (le_add_of_nonneg_right (D.fare_nonneg _ (smul_nonneg ((D.orb i).charge_nonneg ..)
        Pin.H_nonneg))) (Nat.cast_nonneg _)

theorem script (hc : D.Bound c) (a L j t) :
    D.Tab m i ((D.orb i).say (Lever.x a) (Globe.script a L j t)) c
      (c+D.fare i ((D.orb i).leverFee a L • Pin.H)) 126 6 := by
  have h := say p hc (Lever.x a) (Globe.script a L j t)
  rw [Globe.cost_script,show (Globe.script a L j t).length = 6 from rfl,Nat.cast_ofNat] at h
  exact h

theorem lever (hc : D.Bound c) (a L) :
    D.Tab m i ((D.orb i).lever a L) c
      (c+D.fare i ((D.orb i).leverFee a L • Pin.H)) 200 240 := by
  rw [Globe.lever_eq,show (240:ℝ)=((20:ℕ):ℝ)*(6+6) by norm_num]
  exact bigger p (sum p 20 _ (fun _ => sub p (script p hc a L _ _) (script p hc a L _ _))) (by decide)

end Tab

theorem Pearls.lever (hc : D.Bound c) (a L H t) (hH : 2 ≤ H) (ht : H^200 ≤ t) :
    let d := c + D.fare i ((D.orb i).leverFee a L • Pin.H)
    Expense D.E (D.penBall m c) (D.penBall m d)
      (D.run i _ ((D.orb i).lever a L)) t (D.size d / H) := by
  intro d
  rw [show D.size d / H = 240 * (D.size d / (240*H)) by simp [div_eq_mul_inv]; ring]
  exact (Tab.lever p hc a L H hH).mono (p.ball _) ht le_rfl

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
