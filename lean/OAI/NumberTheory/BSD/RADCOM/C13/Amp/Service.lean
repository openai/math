module
public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.OneStep
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Cost
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr

/-!
# Iterating amplification

At each step the vertical width roughly doubles, while consuming a
small amount of horizontal width. Use two mutually inverse geometric
progressions of slower growth to budget both adjustments.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

variable {d : ℕ} {C A : ℚ} {ν : ℝ}

def ε (d : ℕ) : ℚ := 1 / (20 * d)

structure Base (d : ℕ) (C A : ℚ) (ν : ℝ) : Prop where
  hd : 0 < d
  hA : 0 < A
  hν : 0 < ν
  lower : threshold d A ν ≤ C
  upper : C ≤ 2 * threshold d A ν

lemma threshold_pos (hd : 0 < d) (hA : 0 < A) (hν : 0 < ν) :
    0 < threshold d A ν := by unfold threshold; positivity

lemma start (hd : 0 < d) (hA : 0 < A) (hν : 0 < ν)
    {V : ℚ} (h : threshold d A ν ≤ V) :
    ∃ (C : ℚ) (n : ℕ), V = 2^n * C ∧ Base d C A ν := by
  have ht := threshold_pos hd hA hν
  obtain ⟨n,l,u⟩ := exists_nat_pow_near ((one_le_div ht).mpr h) one_lt_two
  refine ⟨V / 2^n, n, (mul_div_cancel₀ V (by positivity)).symm,
    hd, hA, hν, ?_, ?_⟩
  · push_cast
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ ht).mp l
  · push_cast
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ, div_lt_iff₀ ht] at u
    exact u.le.trans_eq (by ring)

namespace Base

variable (p : Base d C A ν)
include p

lemma hC : 0 < C := by exact_mod_cast (threshold_pos p.hd p.hA p.hν).trans_le p.lower

lemma hε : 0 < ε d := by unfold ε; have := p.hd; positivity

lemma small : ε d ≤ 1/2 := by
  have : 1 ≤ (d : ℚ) := by exact_mod_cast p.hd
  rw [ε, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma one : ε d ≤ 1 := p.small.trans (by norm_num)

lemma factor : ((1 : ℝ) + ε d)^(2*d) ≤ 2 := by
  have he : 0 < (ε d : ℝ) := by exact_mod_cast p.hε
  have hs : (ε d : ℝ) ≤ 1 := by exact_mod_cast p.one
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast p.hd.ne'
  have bern : 1/2 ≤ (1-(ε d : ℝ))^(2*d) := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -(ε d : ℝ)) (by linarith) (2*d))
    rw [ε]
    push_cast
    calc
      _ ≤ (9 : ℝ) / 10 := by norm_num
      _ = _ := by field_simp; ring
  rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 1/2 by norm_num)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left bern (by positivity)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith))
        (by nlinarith)
    _ = _ := by norm_num

lemma large : 200 * A < ν * C * (ε d : ℝ)^2 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast p.hd.ne'
  have hA : 0 < (A : ℝ) := by exact_mod_cast p.hA
  calc
    _ < 250000 * (A : ℝ) := by linarith
    _ = (10^8 * (d : ℝ)^2 * A) * (ε d : ℝ)^2 := by
      rw [ε]
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (((div_le_iff₀ p.hν).mp p.lower).trans_eq (mul_comm ..)) (sq_nonneg _)

-- Widths and comparison parameters along the iteration
def a (_p : Base d C A ν) (n : ℕ) : ℚ := 2^n*C + (3/2)^n*C*ε d
def w (_p : Base d C A ν) (n : ℕ) : ℚ := A + (2/3)^n*A*ε d
def b (_p : Base d C A ν) (n : ℕ) : ℚ := (3/2)^n*C*ε d / 2
def δ (_p : Base d C A ν) (n : ℕ) : ℚ := (2/3)^n*A*ε d / 18

variable (n : ℕ)

lemma a_zero : p.a 0 = (1+ε d)*C := by unfold a; ring
lemma w_zero : p.w 0 = (1+ε d)*A := by unfold w; ring

lemma v_le : 2^n*C ≤ p.a n :=
  le_add_of_nonneg_right (by have := p.hC; have := p.hε; positivity)

lemma w_ge : A ≤ p.w n :=
  le_add_of_nonneg_right (by have := p.hA; have := p.hε; positivity)

lemma w_le : p.w n ≤ 2*A := by
  rw [w, two_mul]
  refine add_le_add le_rfl ?_
  rw [mul_right_comm]
  apply mul_le_of_le_one_left p.hA.le
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) p.hε.le p.one

lemma a_eq : (p.a (n+1) + p.b n)/2 = p.a n := by unfold a b; ring

lemma w_eq : p.w (n+1) + 6 * p.δ n = p.w n := by unfold w δ; ring

lemma δ_pos : 0 < p.δ n := by unfold δ; have := p.hA; have := p.hε; positivity

lemma ineq :
    (p.w (n+1) : ℝ) * ((p.w (n+1) : ℝ) + p.δ n) < ν * p.b n * p.δ n := by
  have aw : p.w (n+1) + p.δ n ≤ 2*A := by
    linarith only [p.w_eq n, p.δ_pos n, p.w_le n]
  have hA : 0 < (A : ℝ) := by exact_mod_cast p.hA
  calc
    _ ≤ (2*(A : ℝ)) * (2*A) := by
      exact_mod_cast mul_le_mul (p.w_le (n+1)) aw
        (add_nonneg (p.hA.le.trans (p.w_ge _)) (p.δ_pos n).le)
        (mul_nonneg (by decide) p.hA.le)
    _ ≤ (200*A)*(A : ℝ)/36 := by nlinarith only [sq_nonneg (A : ℝ)]
    _ < (ν*C*(ε d : ℝ)^2)*A/36 := by gcongr 2; exact p.large
    _ = ((ν*C*(ε d : ℝ)^2)*A/36)*((3/2)^n*(2/3)^n) := by rw [← mul_pow]; norm_num
    _ = _ := by unfold b δ; push_cast; ring

lemma b_dom {ta : ℚ} (ht : (ta : ℝ) ≤ 2*A/ν) : ta < p.b n := by
  have hC : 0 < (C : ℝ) := by exact_mod_cast p.hC
  have he : 0 < (ε d : ℝ) := by exact_mod_cast p.hε
  have hA : 0 < (A : ℝ) := by exact_mod_cast p.hA
  rw [← Rat.cast_lt (K := ℝ), b]
  apply ht.trans_lt
  rw [div_lt_iff₀ p.hν]
  push_cast
  calc
    _ < ν*C*(ε d : ℝ)^2 / 2 := by linarith only [p.large, hA]
    _ ≤ ν*C*((ε d : ℝ)*(3/2)^n) / 2 := by
      rw [sq]
      have := p.hν
      gcongr
      exact (show (ε d : ℝ) ≤ 1 by exact_mod_cast p.one).trans
        (one_le_pow₀ (by norm_num))
    _ = _ := by ring

lemma b_le : p.b n ≤ 2^n*C := by
  have := p.hC
  rw [b, div_le_iff₀ (by decide)]
  have := p.hε
  gcongr
  · norm_num
  · exact p.one.trans (by decide)

lemma b_lt : p.b n < p.a (n+1) := by
  apply (p.b_le n).trans_lt
  refine lt_of_lt_of_le ?_ (p.v_le (n+1))
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide) (by omega)) p.hC

variable [Pen.Steps]

section

variable {T : Tower} [T.Laws] {W : Coh} [W.Metric] [W.Strict]
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut} {ta tw : ℚ} {ρ : ℝ}
variable (h : Context M B ta tw ν ρ N)
  (ht : (ta : ℝ) ≤ 2*A/ν) (hu : tw < A)
include h ht hu

lemma iterate : B.qdeg N (M.tail (p.a n) (p.w n)) ≤
    (2^n)^d * B.qdeg N (M.tail (p.a 0) (p.w 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h.all_pairs (p.b_dom n ht) (p.b_lt n) (hu.trans_le (p.w_ge (n+1)))
      (p.δ_pos n) (p.ineq n)
    rw [p.a_eq, p.w_eq] at hs
    rw [pow_succ', mul_pow, mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left ih (by positivity))

lemma compare : cost M B N (2^n*C) A ≤ 2 * cost M B N (p.a 0) (p.w 0) := by
  have v := (p.b_dom n ht).trans_le (p.b_le n)
  have ad k := ((p.b_dom k ht).trans_le (p.b_le k)).trans_le (p.v_le k)
  have wd k := hu.trans_le (p.w_ge k)
  have bound := p.iterate n h ht hu
  have le : B.qdeg N (M.tail (2^n*C) A) ≤ B.qdeg N (M.tail (p.a n) (p.w n)) :=
    h.lex.qdeg_le h.toLex.toSeparated h.reg
      (h.diag (fun _ => v) (fun _ => hu)) (h.diag (fun _ => ad n) (fun _ => wd n))
      (M.tail_mono (p.v_le n) (p.w_ge n))
      (h.put_diag (fun _ => ad n) (fun _ => wd n))
  let R (x y : ℚ) := W.r (B.obj (M.tail x y))
  have rank {x y} (hx : ta < x) (hy : tw < y) : R x y = ρ * (x : ℝ)^d * (y : ℝ)^d := by
    simpa [R, Marks.tail] using h.rank (fun _ => hx) (fun _ => hy)
  have rp {x y} (hx : ta < x) (hy : tw < y) : 0 < R x y := by
    rw [rank hx hy]
    have := h.ta_nonneg.trans_lt hx
    have := h.tw_nonneg.trans_lt hy
    have := h.pos
    positivity
  have pos : 0 ≤ B.qdeg N (M.tail (p.a 0) (p.w 0)) :=
    (h.reg (h.diag (fun _ => ad 0) (fun _ => wd 0))).qdeg_nonneg
      (h.put_diag (fun _ => ad 0) (fun _ => wd 0))
  unfold cost
  rw [← mul_div_assoc, div_le_div_iff₀ (rp v hu) (rp (ad 0) (wd 0))]
  apply (mul_le_mul_of_nonneg_right (le.trans bound) (rp (ad 0) (wd 0)).le).trans
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.factor pos) (rp v hu).le)
  rw [rank v hu, rank (ad 0) (wd 0), p.a_zero, p.w_zero]
  push_cast
  simp only [pow_mul, sq, mul_pow]
  exact le_of_eq (by ring)

end

lemma choice : Choice d ν (2^n*C) A (p.a 0) (p.w 0) where
  v_lo := p.lower.trans (by exact_mod_cast (show C ≤ p.a 0 by simpa using p.v_le 0))
  v_hi := by
    rw [p.a_zero]
    push_cast
    have hc : 0 < (C : ℝ) := by exact_mod_cast p.hC
    have he : (ε d : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.small
    nlinarith only [p.upper, hc, he]
  h_lo := p.w_ge _
  h_hi := p.w_zero.le
  compare hb ht hu hj hc := p.compare n ⟨hb,hj,hc⟩ ht hu

end Base

public theorem provide [Pen.Steps] : Service where
  exists_choice hd hν hA hv := by
    obtain ⟨C,n,rfl,p⟩ := start hd hA hν hv
    exact ⟨_, _, p.choice n⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Amp
