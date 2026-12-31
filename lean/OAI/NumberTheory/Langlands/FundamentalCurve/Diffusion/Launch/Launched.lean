module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Lag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Initial
public import Mathlib.Topology.UnitInterval
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Launching relative triangles

Define the raw profile chains and the book that charges Dirichlet costs
minus volume penalties, all pointwise in relative coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup
open scoped unitInterval

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Launch (φ ψ : TimeGroup G → ℝ) (A B : ℝ) (n : ℕ) where
  p : Input A φ
  q : Input B ψ
  δ : ℝ
  tiny : n * δ ≤ 1
  L : Lag δ

namespace Launch

open LieTheory.Langlands

variable {φ ψ : TimeGroup G → ℝ} {A B : ℝ} {n : ℕ} (T : Launch φ ψ A B n)

theorem exists_launch (p : Input A φ) (q : Input B ψ) (n : ℕ) : Nonempty (Launch φ ψ A B n) := by
  let d : ℝ := 1/(n+1 : ℝ)
  obtain ⟨L⟩ := exists_lag (show 0 < d by unfold d; positivity)
  refine ⟨⟨p,q,d,?_,L⟩⟩
  unfold d
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def g (t : I) := T.L.raw φ t.val
def z (t : I) := T.L.raw ψ (1-t.val)
def f (t : I) := fun r => wt r * T.z t r

/-- Initial height before scale. -/
def H (_ : Launch φ ψ A B n) (x r) := max (φ x + ψ r - 1) 0

/-- Remaining height for volume credit. -/
def tail (t : I) (x r) := max (T.H x r - 3*T.δ - T.z t r) 0

/-- Remaining height for gradient debit. -/
def bank (t : I) (x r) := min (T.H x r) (T.g t x)

/-- Density whose difference pays each increment. -/
def book (F : Frame G) (t : I) (x r) :=
  n * wt r / 2 * T.tail t x r ^ 2 - scale x * T.bank t x r * ((wt r)^2 * F.dir ψ r)

theorem g_nonneg (t x) : 0 ≤ T.g t x := T.L.nonneg _
theorem z_nonneg (t r) : 0 ≤ T.z t r := T.L.nonneg _
theorem f_nonneg (t r) : 0 ≤ T.f t r :=
  mul_nonneg (inv_nonneg.mpr (scale_pos r).le) (T.z_nonneg t r)

theorem g_down {t v : I} (h : t ≤ v) (x) : T.g v x ≤ T.g t x :=
  T.L.mono (sub_le_sub le_rfl h)
theorem z_up {t v : I} (h : t ≤ v) (r) : T.z t r ≤ T.z v r :=
  T.L.mono (sub_le_sub le_rfl (sub_le_sub le_rfl h))
theorem f_up {t v : I} (h : t ≤ v) (r) : T.f t r ≤ T.f v r :=
  mul_le_mul_of_nonneg_left (T.z_up h r) (inv_nonneg.mpr (scale_pos r).le)

theorem g_stop (x) : T.g 1 x = 0 := by
  apply le_antisymm _ (T.g_nonneg ..)
  change T.L.fn (φ x - 1) ≤ 0
  apply (T.L.high _).trans
  exact max_le (by linarith [T.L.pos,(T.p.bounds x).2]) le_rfl

theorem z_start (r) : T.z 0 r = 0 := by
  apply le_antisymm _ (T.z_nonneg ..)
  change T.L.fn (ψ r - (1-0)) ≤ 0
  apply (T.L.high _).trans
  exact max_le (by linarith [T.L.pos,(T.q.bounds r).2]) le_rfl

theorem f_start (r) : T.f 0 r = 0 := by rw [f]; rw [T.z_start,mul_zero]

theorem H_nonneg (x r) : 0 ≤ T.H x r := le_max_right ..

theorem initial_eq (x r) : initial φ ψ (x,r*x) = scale x * T.H x r := by
  simp [initial,H]

private theorem inner_aux (t x r) (a : 0 < T.g t x) (b : 0 < T.z t r) :
    T.g t x + T.z t r + T.δ ≤ T.H x r := by
  have p : T.g t x ≤ φ x - t.val - T.δ/2 := T.L.lag a
  have q : T.z t r ≤ ψ r - (1-t.val) - T.δ/2 := T.L.lag b
  exact le_max_of_le_left (by linarith)

theorem inner (t x r) (a : 0 < T.g t x) (b : 0 < T.f t r) :
    T.g t x + scale r * T.f t r + T.δ ≤ initial φ ψ (x, r*x) / scale x := by
  rw [T.initial_eq,mul_div_cancel_left₀ _ (scale_ne_zero _)]
  have e : scale r * T.f t r = T.z t r := mul_inv_cancel_left₀ (scale_ne_zero _) _
  rw [e]
  exact T.inner_aux _ _ _ a (e ▸ mul_pos (scale_pos r) b)

private theorem height_low {t v : I} (l : v.val-t.val ≤ T.δ) (x r) :
    T.tail t x r ≤ T.g v x := by
  have p : φ x - v.val - T.δ ≤ T.g v x := T.L.low _
  have q : ψ r - (1-t.val) - T.δ ≤ T.z t r := T.L.low _
  refine max_le ?_ (T.g_nonneg ..)
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith [T.L.pos,T.g_nonneg v x,T.z_nonneg t r])

private theorem tail_sq {t v : I} (h : t ≤ v) (l : v.val-t.val ≤ T.δ) (x r) :
    wt r / 2 * (T.tail t x r ^ 2 - T.tail v x r ^ 2) ≤ T.g v x * (T.f v r - T.f t r) := by
  have m : T.tail v x r ≤ T.tail t x r := max_le_max (sub_le_sub le_rfl (T.z_up h r)) le_rfl
  have b := T.height_low l x r
  have d : T.tail t x r - T.tail v x r ≤ T.z v r - T.z t r := by
    rw [sub_le_iff_le_add]
    have lo : T.H x r - 3*T.δ - T.z v r ≤ T.tail v x r := le_max_left ..
    exact max_le (by linarith) (add_nonneg (sub_nonneg.mpr (T.z_up h r)) (le_max_right ..))
  calc
    _ = ((T.tail t x r + T.tail v x r)/2) * (wt r * (T.tail t x r - T.tail v x r)) := by ring
    _ ≤ _ := by
      unfold f; rw [← mul_sub]
      have p : 0 ≤ wt r := inv_nonneg.mpr (scale_pos r).le
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left d p)
        (mul_nonneg p (sub_nonneg.mpr m)) (T.g_nonneg ..)

private theorem tail_stop (x r) : T.tail 1 x r = 0 := by
  exact le_antisymm ((T.height_low (v := 1) (by simpa using T.L.pos.le) x r).trans_eq (T.g_stop x))
    (le_max_right ..)

private theorem tail_loss (x r) :
    n * (T.H x r ^ 2 - T.tail 0 x r ^ 2) ≤ 6 * (φ x * ψ r) := by
  have p := T.H_nonneg x r
  have lo : T.H x r - 3*T.δ ≤ T.tail 0 x r := by simp [tail,T.z_start]
  have e : T.H x r ^ 2 - T.tail 0 x r ^ 2 ≤ 6 * T.δ * T.H x r := by
    linarith only [sq_nonneg (T.H x r - T.tail 0 x r), mul_le_mul_of_nonneg_left lo p]
  have hi : T.H x r ≤ φ x * ψ r := max_le
    (by linarith [mul_nonneg (sub_nonneg.mpr (T.p.bounds x).2)
            (sub_nonneg.mpr (T.q.bounds r).2)])
    (mul_nonneg (T.p.bounds x).1 (T.q.bounds r).1)
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right T.tiny p, hi]

variable (F : Frame G)

theorem dir_nonneg (u x) : 0 ≤ F.dir u x :=
  mul_nonneg (div_nonneg (scale_pos _).le (by norm_num))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable [IsMatrixLie G]

omit [IsMatrixLie G] in
theorem smooth_g (t) : Smooth (T.g t) := T.L.smooth_raw T.p _

theorem smooth_f (t) : Smooth (T.f t) := smooth_wt.mul (T.L.smooth_raw T.q _)

private theorem dir_le (t r) :
    F.dir (T.f t) r ≤ (wt r)^2 * F.dir ψ r := by
  unfold Frame.dir
  rw [mul_left_comm _ (scale r/2)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (scale_pos _).le (by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have sz : Smooth (T.z t) := T.L.smooth_raw T.q _
  have d : F.left j (T.f t) r = wt r * F.left j (T.z t) r := by
    unfold Frame.left
    have e (s : ℝ) : T.f t (r * F.path j s) = wt r * T.z t (r * F.path j s) := by
      simp [f,wt,scale_mul]
    simp_rw [e]
    exact deriv_const_mul _ ((F.left_has sz j r).differentiableAt)
  rw [d,mul_pow,F.left_eq sz,F.left_eq T.q.smooth]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (T.L.diff_raw T.q ..)) (sq_nonneg _)

private theorem bank_step {t v : I} (l : t ≤ v) (x r) :
    (T.g t x - T.g v x) * F.dir (T.f t) r ≤
      (T.bank t x r - T.bank v x r) * ((wt r)^2 * F.dir ψ r) := by
  have d := T.g_down l x
  rcases (T.z_nonneg t r).eq_or_lt with a|a
  · have z : T.f t r = 0 := by simp [f,← a]
    have lo := differential.min_zero (T.smooth_f t)
      (fun y => z.trans_le (T.f_nonneg t y))
    have i : F.dir (T.f t) r = 0 := by simp [Frame.dir,F.left_eq (T.smooth_f t),lo]
    rw [i,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (min_le_min le_rfl d))
      (mul_nonneg (sq_nonneg _) (dir_nonneg ..))
  · have hi : T.g t x ≤ T.H x r := by
      rcases lt_or_ge 0 (T.g t x) with p|z
      · linarith [T.inner_aux t x r p a,T.L.pos]
      · exact z.trans (T.H_nonneg x r)
    unfold bank
    rw [min_eq_right hi,min_eq_right (d.trans hi)]
    exact mul_le_mul_of_nonneg_left (T.dir_le F t r) (sub_nonneg.mpr d)

theorem step {t v : I} (l : t ≤ v) (tiny : v.val-t.val ≤ T.δ) (x r) :
    scale x * (T.g t x - T.g v x) * F.dir (T.f t) r
      - n * T.g v x * (T.f v r - T.f t r) ≤ T.book F v x r - T.book F t x r := by
  unfold book
  linarith only [mul_le_mul_of_nonneg_left (T.bank_step F l x r) (scale_pos x).le,
    mul_le_mul_of_nonneg_left (T.tail_sq l tiny x r) (Nat.cast_nonneg (α := ℝ) n)]

theorem refund (x r) :
    T.book F 1 x r - T.book F 0 x r ≤
      F.bill .y (initial φ ψ) (x,r*x) - n * volumeDensity (initial φ ψ) (x,r*x)
      + 3 * φ x * (wt r * ψ r) := by
  have dx := scale_ne_zero x
  have dr := scale_ne_zero r
  have vol : volumeDensity (initial φ ψ) (x,r*x) = wt r / 2 * (T.H x r)^2 := by
    unfold volumeDensity wt
    rw [T.initial_eq]
    dsimp only
    rw [scale_mul]
    field_simp
  have bill : F.bill .y (initial φ ψ) (x,r*x) =
      scale x * T.H x r * ((wt r)^2 * F.dir ψ r) := by
    rw [F.bill_y_initial _ T.p.smooth T.q.smooth,T.initial_eq]
    unfold wt Frame.dir
    simp only [scale_mul,mul_inv_cancel_right,mul_pow,← Finset.mul_sum]
    field_simp
  have stop : T.bank 1 x r = 0 := by
    rw [bank,T.g_stop,min_eq_right (T.H_nonneg ..)]
  have k := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show T.bank 0 x r ≤ T.H x r from min_le_left ..) (scale_pos x).le)
    (mul_nonneg (sq_nonneg (wt r)) (dir_nonneg F ψ r))
  rw [bill,vol,book,book,stop,T.tail_stop]
  have p : 0 ≤ wt r := inv_nonneg.mpr (scale_pos _).le
  linarith only [k,mul_le_mul_of_nonneg_left (T.tail_loss x r) p]

end Launch
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
