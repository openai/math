module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.ArithmeticGeometry.Langlands.Depth
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Depth inequalities on the annulus rings
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open FF FF.B

variable [Theory] {p : ℕ} [Fact p.Prime] {I : Region}
local notation "B₀" => Bt p (Cp p) I
local notation "C♭" => Tilt p (Cp p)

def High (s : ℝ) (x : B₀) (d : ℝ) : Prop := gauss s x ≤ pRad p d
def Level (s : ℝ) (x : B₀) (d : ℝ) : Prop := gauss s x = pRad p d

variable {s d e : ℝ} {x y z : Bt p (Cp p) I}

lemma High.le (h : High s x d) : gauss s x ≤ pRad p d := h
lemma Level.eq (h : Level s x d) : gauss s x = pRad p d := h

lemma Level.high (h : Level s x d) : High s x d := h.eq.le

lemma High.mono (h : High s x d) (hle : e ≤ d) : High s x e :=
  h.le.trans (pRad_le_pRad.mpr hle)

lemma high_zero_iff : High s x 0 ↔ gauss s x ≤ 1 := by simp only [High, pRad_zero]

@[simp] lemma high_zero : High s (0 : B₀) d := by rw [High, gauss_zero]; exact pRad_nonneg ..

lemma High.add (hx : High s x d) (hy : High s y d) : High s (x + y) d :=
  (gauss_add ..).trans (max_le hx hy)

lemma High.sub (hx : High s x d) (hy : High s y d) : High s (x - y) d :=
  (gauss_sub ..).trans (max_le hx hy)

lemma High.neg (hx : High s x d) : High s (-x) d := by simpa [High] using hx

lemma High.symm (hx : High s (x - y) d) : High s (y - x) d := by simpa using hx.neg

lemma High.trans (hx : High s (x - y) d) (hy : High s (y - z) d) : High s (x - z) d := by
  simpa using hx.add hy

lemma high_sum {α : Type*} {t : Finset α} {f : α → B₀}
    (h : ∀ i ∈ t, High s (f i) d) : High s (∑ i ∈ t, f i) d :=
  t.sum_induction f (High s · d) (fun _ _ => High.add) high_zero h

lemma High.mul (hx : High s x d) (hy : High s y e) : High s (x * y) (d + e) := by
  rw [High, gauss_mul, pRad_add]
  exact mul_le_mul hx hy (gauss_nonneg ..) (pRad_nonneg ..)

lemma Level.high_mul_iff (hx : Level s x d) : High s (x * y) e ↔ High s y (e - d) := by
  rw [High, High, ← mul_le_mul_iff_right₀ (pRad_pos p d) (b := gauss s y),
    ← pRad_add, add_sub_cancel, gauss_mul, hx.eq]

lemma level_one : Level s (1 : B₀) 0 := by rw [Level, gauss_one, pRad_zero]

lemma High.pow (hx : High s x d) (n : ℕ) : High s (x ^ n) (n * d) := by
  induction n with
  | zero => simpa using level_one.high
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

section
omit [Theory]

lemma pRad_one (p : ℕ) : pRad p 1 = (p : ℝ)⁻¹ := by
  rw [pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]

lemma pRad_mul (p : ℕ) (a b : ℝ) : pRad p (a * b) = pRad p b ^ a := by
  rw [pRad, pRad, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm, neg_mul]

lemma pRad_nat (p n : ℕ) : pRad p n = (p : ℝ)⁻¹ ^ n := by
  simpa [pRad_one] using pRad_mul p n 1

end

lemma level_p : Level s (p : B₀) 1 := by rw [Level, gauss_p, pRad_one]

lemma level_teich (hs : s ∈ I) {a : C♭} (ha : I.plus → ‖a‖ ≤ 1) (hd : Depth p a d) :
    Level s (teich p I a) (s * d) := by
  rw [Level, gauss_teich hs _ ha, hd.norm_eq, pRad_mul]

lemma high_teich (hs : s ∈ I) {a : C♭} (ha : I.plus → ‖a‖ ≤ 1) (hd : Deep p a d) :
    High s (teich p I a) (s * d) := by
  rw [High, gauss_teich hs _ ha, pRad_mul]
  exact Real.rpow_le_rpow (norm_nonneg _) hd (I.pos hs).le

lemma high_teich_zero (hs : s ∈ I) {a : C♭} (ha : ‖a‖ ≤ 1) :
    High s (teich p I a) 0 := by
  simpa using high_teich hs (fun _ => ha) (deep_zero_iff.mpr ha)

lemma High.mix {t a b : ℝ} (h : High s x d) (h' : High t x e)
    (hs : s ∈ I) (ht : t ∈ I) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    High (a * s + b * t) x (a * d + b * e) := by
  rw [High, pRad_add, pRad_mul, pRad_mul]
  exact (gauss_logConvex x hs ht ha hb hab).trans
    (mul_le_mul (Real.rpow_le_rpow (gauss_nonneg ..) h ha)
      (Real.rpow_le_rpow (gauss_nonneg ..) h' hb)
      (Real.rpow_nonneg (gauss_nonneg ..) _) (Real.rpow_nonneg (pRad_nonneg ..) _))

lemma High.mirror (h : High s x d) {t} (h' : High t x e)
    (hs : s ∈ I) (ht : t ∈ I) {z} (hz : s + t = 2 * z) :
    High z x ((d + e)/2) := by
  convert h.mix (a := 1/2) (b := 1/2) h' hs ht (by norm_num) (by norm_num) (by norm_num)
    using 1
  · linarith
  · ring

lemma High.rising (h : High s x d) (hp : I.plus) (hs : s ∈ I) {t} (ht : t ∈ I) (hst : s ≤ t) :
    High t x d :=
  (gauss_antitone _ hp hs ht hst).trans h

lemma High.galois (h : High s x d) (hs : s ∈ I) (g : Gp p) : High s (g • x) d := by
  rw [High, gauss_smul_galois _ _ hs]; exact h

lemma High.map (h : High s x d) (hs : s ∈ I) (f : C♭ →+* C♭) (hf) :
    High s (B.map p I f hf x) d :=
  (gauss_map_le hs _).trans h

lemma high_res_iff {J : Region} {h : J ≤ I} (hs : s ∈ J) :
    High s (res p C♭ h x) d ↔ High s x d := by
  rw [High, High, gauss_res hs]

lemma deep_circle_iff (hs : s ∈ I) :
    Deep p (res p C♭ (Region.circle_le (ha := I.pos hs) hs) x) d ↔ High s x d := by
  rw [Deep, High, norm_circle, gauss_res (Region.mem_circle.mpr rfl)]

lemma High.pow_congr (h : High s (x - y) 1) (hs : s ∈ I) (hy : High s y 0) (n : ℕ) :
    High s (x ^ p ^ n - y ^ p ^ n) (n + 1) := by
  rw [← deep_circle_iff hs] at h hy ⊢
  rw [Deep, map_sub, pRad_one] at h
  rw [deep_zero_iff] at hy
  rw [Deep, map_sub, map_pow, map_pow, ← Nat.cast_add_one, pRad_nat]
  simpa using PadicAlg.norm_pow_pow_sub_le p n hy
    (h.trans_eq (mul_one _).symm)

end OAI.ArithmeticGeometry.Langlands.Adic
