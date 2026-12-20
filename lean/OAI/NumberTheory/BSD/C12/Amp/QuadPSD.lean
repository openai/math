module

public import OAI.NumberTheory.BSD.C12.Amp.Quad
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-! # Nonnegative real quadratic functions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.IsQuad

variable {G : Type*} [AddCommGroup G] {q : G → ℝ}
variable (h : IsQuad q) (h0 : ∀ x, 0 ≤ q x)
include h h0

theorem add_le (x y : G) : q (x+y) ≤ 2 * (q x + q y) := by
  have e := h.parallelogram x y
  simp only [two_smul] at e
  linarith [h0 (x-y)]

theorem sub_le (x y : G) : q (x-y) ≤ 2 * (q x + q y) := by
  simpa only [h.neg, sub_eq_add_neg] using h.add_le h0 x (-y)

/-- Cauchy-Schwarz, in unnormalized cross convention. -/
theorem cross_sq_le (x y : G) : cross q x y ^ 2 ≤ 4 * q x * q y := by
  apply sub_nonpos.mp
  change discrim (q x) (cross q x y) (q y) ≤ 0
  apply discrim_le_zero
  intro r
  have dense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  induction r using dense.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih r =>
    have hq := h0 (r.num • x + r.den • y)
    rw [apply_add q, h.zsmul, h.nsmul, h.cross_zsmul_left, h.cross_nsmul_right] at hq
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_pow, Nat.cast_pow] at hq
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    rw [Rat.cast_def]
    field_simp
    linarith only [hq]

theorem cross_eq_zero {x : G} (hx : q x = 0) (y : G) : cross q x y = 0 := by
  have hm := h.cross_sq_le h0 x y
  rw [hx, mul_zero, zero_mul] at hm
  exact sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))

theorem eq_of_sub_eq_zero {x y : G} (he : q (x-y) = 0) : q x = q y := by
  have hx := apply_add q (x-y) y
  rwa [sub_add_cancel, he, zero_add, h.cross_eq_zero h0 he, add_zero] at hx

end OAI.NumberTheory.BSD.IsQuad

/-! ## Translation budget: algebra for scaled-witness estimates -/

namespace OAI.NumberTheory.BSD.Amp

variable {S P : Type*} [AddCommGroup S] [AddCommGroup P]

def Budget (r : S → ℝ) (x : S) (b : ℝ) : Prop :=
  ∀ t, |r (t+x) - r t| ≤ b

namespace Budget
variable {r : S → ℝ} {x y : S} {b c : ℝ}

theorem zero : Budget r 0 0 := fun t => by simp

theorem mono (h : Budget r x b) (hle : b ≤ c) : Budget r x c :=
  fun t => (h t).trans hle

theorem nonneg (h : Budget r x b) : 0 ≤ b :=
  (abs_nonneg _).trans (h 0)

theorem add (h : Budget r x b) (h' : Budget r y c) : Budget r (x+y) (b+c) := by
  intro t
  rw [← add_assoc, add_comm b c]
  exact (abs_sub_le _ _ _).trans (add_le_add (h' _) (h t))

theorem neg (h : Budget r x b) : Budget r (-x) b := by
  intro t
  rw [abs_sub_comm]
  simpa using h (t + -x)

theorem sub (h : Budget r x b) (h' : Budget r y c) : Budget r (x-y) (b+c) :=
  sub_eq_add_neg x y ▸ h.add h'.neg

theorem congr (h : Budget r x b) (he : ∀ t, r (t+x) = r (t+y)) : Budget r y b := by
  intro t
  rw [← he]
  exact h _

theorem nsmul (h : Budget r x b) (n : ℕ) : Budget r (n • x) (n * b) := by
  induction n with
  | zero => simpa using (zero (r := r))
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact ih.add h

theorem zsmul (h : Budget r x b) (n : ℤ) : Budget r (n • x) (|(n : ℝ)| * b) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by rfl]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      neg_smul, natCast_zsmul]
    exact (h.nsmul _).neg

theorem vanishes (h : Budget r x 0) (t : S) : r (t+x) = r t := by
  simpa [sub_eq_zero] using h t

theorem of_all_mul (h : ∀ m : ℤ, 0 < m →
    ∃ c : ℝ, Budget r x c ∧ m * c ≤ b) : Budget r x 0 := by
  intro t
  by_contra! hc
  obtain ⟨m,hm⟩ := exists_int_gt (max 0 (b / |r (t+x)-r t|))
  obtain ⟨h0,hm'⟩ := max_lt_iff.mp hm
  obtain ⟨c,hc1,hc2⟩ := h m (by exact_mod_cast h0)
  exact ((div_lt_iff₀ hc).mp hm').not_ge
    ((mul_le_mul_of_nonneg_left (hc1 t) h0.le).trans hc2)

variable {G : Type*} [AddCommGroup G]
variable {q : G → ℝ} {f : G → S}
variable (hq : IsQuad q) (hq0 : ∀ z, 0 ≤ q z)
variable (π : S →+ P)
variable (hf : IsQuad (fun z => π (f z)))
variable (hr : ∀ u v, π u = π v → r u = r v)
variable (hb : ∀ z, Budget r (f z) (6 * q z))
include hq hq0 hf hr hb

theorem secant (x y : G) {m : ℤ} (hm : 0 < m) :
    Budget r (f x - m^2 • f y)
      (18 * m * (q (x - m • y) + q y)) := by
  let z := x - m • y
  have h := (((hb z).zsmul (1-m)).add ((hb (z+y)).zsmul m)).sub ((hb y).zsmul m)
  apply Budget.mono (h.congr ?_)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
    rw [abs_of_nonneg hm0, Int.cast_sub, Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr hm')]
    linarith only [hq0 z,
      mul_le_mul_of_nonneg_left (hq.add_le hq0 z y) hm0]
  · intro t
    apply hr
    simp only [map_add, map_sub, map_zsmul]
    exact congrArg (π t + ·) (hf.secant x y m).symm

theorem zero_of_divisible (x y : G) (hxy : q (x-y) = 0)
    (hy : ∀ m : ℤ, 0 < m → ∃ z : G, m • z = y) :
    Budget r (f x - f y) 0 := by
  apply of_all_mul (b := 18 * q y)
  intro m hm
  obtain ⟨z, rfl⟩ := hy m hm
  refine ⟨_, (secant hq hq0 π hf hr hb x z hm).congr ?_, ?_⟩
  · intro t
    apply hr
    simp only [map_add, map_sub, map_zsmul]
    rw [show π (f (m • z)) = m^2 • π (f z) from hf.zsmul m z]
  · rw [hxy, zero_add, hq.zsmul, zsmul_eq_mul, Int.cast_pow]
    exact le_of_eq (by ring)

end BSD.Amp.Budget
