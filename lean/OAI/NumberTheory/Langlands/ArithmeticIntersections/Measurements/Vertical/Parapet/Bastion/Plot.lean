module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Polynomial data for root construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}

/-- The polynomial, with coefficients given by raw representatives at w. -/
structure Plot (M : Model D.rawData) (w : World D) (a : Apt N) (t : ℝ) where
  C : Cell Plane
  nc : ¬C.IsCentral
  n : ℕ
  pos : 0 < n
  z : ℕ → Raw p Ls
  val : ∀ i < n, w.Val t (z i) 0
  on_c : ∀ i < n, (M.cuts w t a).On (C.dilate ((n:ℝ)-(i:ℝ))) (M.val w t (z i))

namespace Plot

variable (G : Plot M w a t)

def raw (Y : Raw p Ls) : Raw p Ls :=
  Y^G.n + ∑ i ∈ Finset.range G.n, G.z i * Y^i
def value (y : M.A v t) : M.A v t :=
  y^G.n + ∑ i ∈ Finset.range G.n, M.val v t (G.z i) * y^i

lemma raw_diag (Y : ℕ → Raw p Ls) (g) :
    G.raw (splice g Y) = splice g (fun i => G.raw (Y i)) := by
  funext n
  simp [raw,splice,Finset.sum_apply]

def Healthy : Prop :=
  ∀ ⦃v⦄, w ≤ v → ∀ ⦃y : M.A v t⦄, (M.cuts v t a).On G.C y →
    (M.cuts v t a).On (G.C.dilate G.n) (G.value y)

structure Test (y : M.A v t) (b : ℝ) : Prop where
  grade : Grade y 0
  on_target : (M.cuts v t a).On G.C y
  good : Grade (G.value y) b

def Attempts : Prop :=
  ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r → ∃ v, w.Cost v r ∧ ∃ y : M.A v t, G.Test y b

lemma npos : 0 < (G.n : ℝ) := by exact_mod_cast G.pos
lemma share_le (h : 0 ≤ b) : b / G.n ≤ b :=
  div_le_self h (by exact_mod_cast G.pos)

variable {x y : M.A v t} {Y : Raw p Ls}
variable [Engine] [Nontrivial N] [Good M]

lemma val_pow (hy : v.Live t Y) (i : ℕ) : M.val v t (Y^i) = M.val v t Y ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,val_one]
  | succ i ih => rw [pow_succ,pow_succ,Good.val_mul (hy.pow i) hy,ih]

lemma val_raw (h : w ≤ v) (hy : v.Live t Y) :
    v.Live t (G.raw Y) ∧ M.val v t (G.raw Y) = G.value (M.val v t Y) := by
  have z i (hi : i ∈ Finset.range G.n) := (G.val i (Finset.mem_range.mp hi)).1.extend h
  obtain ⟨l,e⟩ := val_sum (M := M) (fun i hi => (z i hi).mul (hy.pow i))
  refine ⟨BaseLaw.live_add (d := D.rawData) (hy.pow _) l,?_⟩
  rw [raw,Good.val_add (hy.pow _) l,val_pow hy,e,value]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Good.val_mul (z i hi) (hy.pow _),val_pow hy]

lemma val_raw_iff (h : w ≤ v) (hy : v.Live t Y) (b) :
    v.Val t (G.raw Y) b ↔ Grade (G.value (M.val v t Y)) b := by
  obtain ⟨l,e⟩ := G.val_raw h hy
  rw [← grade_val (M := M) l,e]

lemma map {u} (h : w ≤ v) (k : v ≤ u) (y) :
    M.map k (G.value y) = G.value (M.map k y) := by
  rw [value,value,map_add,map_pow,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [map_mul,map_pow,Good.map_val k ((G.val i (Finset.mem_range.mp hi)).1.extend h)]

lemma coeff_grade (h : w ≤ v) {i} (hi : i < G.n) : Grade (M.val v t (G.z i)) 0 :=
  let k := (G.val i hi).extend h
  (grade_val k.1 _).mpr k

lemma pow_iff (y : M.A v t) (b : ℝ) {k : ℕ} (hk : 0 < k) :
    Grade (y^k) ((k:ℝ)*b) ↔ Grade y b := by
  rw [Grade, SpectrumLaw.spectral y hk.ne',← mul_neg,Real.exp_nat_mul,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hk.ne']
  rfl

lemma powers (hy : Grade y b) (k : ℕ) : Grade (y^k) ((k:ℝ)*b) := by
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [pow_zero,Nat.cast_zero,zero_mul,grade_zero_iff]
    exact SpectrumLaw.norm_one_le (M := M) v t
  · exact (pow_iff _ _ hk).mpr hy

lemma power (hy : Grade y 0) (k : ℕ) : Grade (y^k) 0 := by simpa using powers hy k


lemma pow_error (hx : Grade x 0) (hy : Grade y 0) (hxy : Grade (x-y) b)
    (k : ℕ) : Grade (x^k-y^k) b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    refine Grade.trans (y := x^k*y) ?_ ?_
    · simpa [mul_sub] using (power hx k).mul hxy
    · simpa [sub_mul] using ih.mul hy

lemma integral (h : w ≤ v) (hy : Grade y 0) :
    Grade (G.value y) 0 :=
  (power hy _).add (grade_sum fun i hi => by
    simpa using (G.coeff_grade h (Finset.mem_range.mp hi)).mul (power hy i))

lemma error (h : w ≤ v) (hx : Grade x 0) (hy : Grade y 0) (hxy : Grade (x-y) b) :
    Grade (G.value x - G.value y) b := by
  rw [value,value,add_sub_add_comm,← Finset.sum_sub_distrib]
  exact (pow_error hx hy hxy _).add (grade_sum fun i hi => by
    simpa [mul_sub] using (G.coeff_grade h (Finset.mem_range.mp hi)).mul
      (pow_error hx hy hxy i))


lemma boost (h : w ≤ v) {τ : ℝ} (hb : b ≤ -τ) (ht : τ ≤ 0) (hy : Grade y τ)
    (hg : Grade (G.value y) (b + G.n*τ)) : Grade y (b/G.n + τ) := by
  rw [← pow_iff _ _ G.pos, mul_add, mul_div_cancel₀ _ G.npos.ne']
  rw [value] at hg
  refine (add_sub_cancel_right (y^G.n) _) ▸ hg.sub (grade_sum fun i hi => ?_)
  have hi := Finset.mem_range.mp hi
  refine ((G.coeff_grade h hi).mul (powers hy i)).mono ?_
  have qi : (i:ℝ) + 1 ≤ G.n := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonpos_right qi ht]

end Plot

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
