module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Vat

/-!
# Tokens in the binomial wallet

Table denominator M. Row tokens are principal writes of amount 1/M.
Amounts which are multiples can thus be paid up to twins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial MPoly

lemma pad_mul {ι : Type*} (a x : ℝ) :
    pad (ι := ι) (a*x) = a • pad x := rfl

lemma env_nonneg {ι : Type} {X : Label} (read : ι → Axis ℕ) (hX : 0 ≤ X) :
    0 ≤ env read X := by
  simpa only [map_zero] using env_mono read hX

structure Bench (g : Speed) (ι R : Type) [CommRing R] where
  D : ℝ
  M : ℕ
  frame : g.Frame D M
  read : ι → Axis ℕ
  r : Reactor ι R g.N
  v : Vat r D read

namespace Bench

variable {g : Speed} {ι R : Type} [CommRing R] (B : Bench g ι R)

abbrev shop : Shop ι R := house g B.r B.M

/-- Unit of amount. -/
def part : ℚ := 1 / B.M

lemma part_pos : 0 < B.part := one_div_pos.mpr (Nat.cast_pos.mpr B.frame.pos)

lemma part_pos' : 0 < (B.part:ℝ) := Rat.cast_pos.mpr B.part_pos

lemma part_eq : (B.part:ℝ) = 1 / B.M := by unfold part; push_cast; rfl

def token (f : Film) : R := B.v.write f B.part

def Match (a : ℚ) (k : ℕ) : Prop := a = k * B.part

lemma match_one : B.Match 1 B.M :=
  (mul_one_div_cancel (Nat.cast_pos.mpr B.frame.pos).ne').symm

lemma match_div {m : ℕ} (h : m ∣ B.M) : ∃ k, B.Match (1/m) k := by
  have hm : (0:ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos h B.frame.pos)
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [Match,div_eq_iff hm.ne',mul_comm _ (m:ℚ),← mul_assoc, ← Nat.cast_mul,← hk]
  exact B.match_one

lemma match_pulse : ∃ k, B.Match g.pulse k :=
  B.match_div ((dvd_mul_right _ _).trans B.frame.pulse)

variable {B} {a : ℚ} {k : ℕ}

lemma Match.cast (h : B.Match a k) : (a:ℝ) = k * (B.part:ℝ) := by
  rw [h, Rat.cast_mul, Rat.cast_natCast]

lemma Match.nonneg (h : B.Match a k) : 0 ≤ a := by
  rw [h]; exact mul_nonneg (Nat.cast_nonneg _) B.part_pos.le

lemma Match.pos (h : B.Match a k) (ha : 0 < a) : 0 < k := by
  by_contra! hn
  rw [h] at ha
  simp [Nat.eq_zero_of_le_zero hn] at ha

lemma Match.cost (h : B.Match a k) (c : Cost ι) :
    (a:ℝ) • c = k • ((B.part:ℝ) • c) := by
  rw [h.cast,mul_smul,Nat.cast_smul_eq_nsmul]

lemma Match.mul (h : B.Match a k) (n : ℕ) : B.Match (n*a) (n*k) := by
  rw [h,Match, Nat.cast_mul, mul_assoc]

lemma Match.le (h : B.Match a k) (ha : a ≤ 1) : k ≤ B.M := by
  rw [h,B.match_one,mul_le_mul_iff_left₀ B.part_pos] at ha; exact_mod_cast ha

variable (B) {f : Film}

lemma twin_amount (hf : Integral f) (ha : 0 ≤ a) (n : ℕ) :
    B.r.Twin (B.v.write f (n*a)) (B.v.write f a ^ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,B.v.at_zero f hf,pow_zero]
    exact .refl ..
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact (B.v.both _ hf _ _ (mul_nonneg (Nat.cast_nonneg _) ha) ha).trans
      (ih.mul (.refl ..))

lemma twin_pow (hf : Integral f) (ha : 0 ≤ a) (n : ℕ) :
    B.r.Twin (B.v.write (f^n) a) (B.v.write f a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact B.v.one _ ha
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (B.v.product _ _ (hf.pow n) hf _ ha).trans (ih.mul (.refl ..))

lemma Match.twin {B : Bench g ι R} (h : B.Match a k) (hf : Integral f) :
    B.r.Twin (B.v.write f a) (B.token f ^ k) := by
  rw [h]; exact B.twin_amount hf B.part_pos.le k

/-- Rate charge at phase b. X label, F degree, J bonus. -/
def tag (X : Label) (F J : ℝ) (b : Bool) : Cost ι :=
  (env B.read X,F,if b then -J else 0)

lemma tag_add (X X' : Label) (F F' J J' : ℝ) (b : Bool) :
    B.tag (X+X') (F+F') (J+J') b = B.tag X F J b + B.tag X' F' J' b := by
  cases b <;> simp [tag,add_comm]

lemma tag_smul (a : ℝ) (X : Label) (F J : ℝ) (b : Bool) :
    B.tag (a • X) (a*F) (a*J) b = a • B.tag X F J b := by
  cases b <;> simp [tag]

variable {X X' : Label} {F F' J J' : ℝ} {b : Bool}

lemma tag_mono (hx : X ≤ X') (hf : F ≤ F') (hj : J' ≤ J) :
    B.tag X F J b ≤ B.tag X' F' J' b :=
  ⟨env_mono _ hx,hf,by cases b <;> simp [tag,hj]⟩

lemma tag_nonneg (hx : 0 ≤ X) (hf : 0 ≤ F) (J : ℝ) :
    0 ≤ B.tag X F J false :=
  ⟨env_nonneg _ hx,hf,le_rfl⟩

lemma tag_plain (X : Label) (F J : ℝ) (b : Bool) :
    B.tag X F J false = B.tag X F 0 b := by simp [tag]

/-- Adding a correction driver to a payment. -/
lemma tag_pay {x : ℝ} (hx : x*F + 1 ≤ x*F') :
    x • B.tag X F J b + count 1 ≤ x • B.tag X F' J b :=
  ⟨le_of_eq (add_zero _),hx,le_of_eq (add_zero _)⟩

/-- Own a row token. -/
def row (f : Film) (X : Label) (F J : ℝ) : Goal ι R :=
  .buy (B.token f) (fun b => (B.part:ℝ) • B.tag X F J b)

variable {B}

lemma row_mono (hx : X ≤ X') (hf : F ≤ F') (hj : J' ≤ J) {W : Purse ι R}
    (h : B.row f X F J b W) : B.row f X' F' J' b W :=
  W.mono h (smul_le_smul_of_nonneg_left (B.tag_mono hx hf hj) B.part_pos'.le)

lemma row_plain {W : Purse ι R} :
    B.row f X F J false W ↔ B.row f X F 0 b W := by
  change W.has _ (_ • _) ↔ W.has _ (_ • _)
  rw [B.tag_plain X F J b]

lemma Match.paid (h : B.Match a k) {W : Purse ι R} (hr : B.row f X F J b W) :
    W.has (B.token f ^ k) ((a:ℝ) • B.tag X F J b) := by
  rw [h.cost]; exact W.pow hr k

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
