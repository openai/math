module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Boundary

structure Rising (f : ℚ → ℝ) : Prop where
  mono : Monotone f
  cv (x : ℚ) {h : ℚ} (hh : 0 < h) :
      f x - f (x-h) ≤ f (x+h) - f x

namespace Rising

variable {f : ℚ → ℝ}

/-- A secant slope is bounded by any immediately following longer average
slope on the same grid. -/
theorem forward (hf : Rising f) (n : ℕ) (x : ℚ) {h : ℚ} (hh : 0 < h) :
    n * (f x - f (x-h)) ≤ f (x + n*h) - f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    specialize ih (x + h)
    rw [add_sub_cancel_right] at ih
    rw [Nat.cast_succ, Nat.cast_succ, show x + (n+1:ℚ)*h = x + h + n*h by ring]
    apply le_trans (mul_le_mul_of_nonneg_left (hf.cv x hh) (by positivity))
    linarith

theorem backward (hf : Rising f) (n : ℕ) (x : ℚ) {h : ℚ} (hh : 0 < h) :
    f x - f (x - n*h) ≤ n * (f (x+h) - f x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    specialize ih (x-h)
    rw [sub_add_cancel] at ih
    rw [Nat.cast_succ, Nat.cast_succ, show x - (n+1:ℚ)*h = x - h - n*h by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hf.cv x hh) (by positivity))
    linarith

end Rising

structure Single (L : ℚ → ℚ → ℝ) : Prop where
  nn (a b : ℚ) : 0 ≤ L a b
  first (b : ℚ) : Rising (fun a => L a b)
  second (a : ℚ) : Rising (L a)
  pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : L a b = a + (b : ℝ)

namespace Single

variable {L : ℚ → ℚ → ℝ}

theorem flip (hf : Single L) : Single (fun a b => L b a) :=
  ⟨fun _ _ => hf.nn _ _, hf.second, hf.first, fun ha hb => (hf.pos hb ha).trans (add_comm ..)⟩

theorem mono (hf : Single L) {a b a' b' : ℚ} (ha : a ≤ a') (hb : b ≤ b') :
    L a b ≤ L a' b' :=
  ((hf.first b).mono ha).trans ((hf.second a').mono hb)

theorem at_nonpos (hf : Single L) {a b : ℚ} (ha : a ≤ 0) (hb : b ≤ 0) : L a b = 0 := by
  apply le_antisymm _ (hf.nn ..)
  by_contra! h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (half_pos h)
  have hpos : (0 : ℚ) < q := by exact_mod_cast hq
  have h' := hf.mono (ha.trans hpos.le) (hb.trans hpos.le)
  rw [hf.pos hpos hpos] at h'
  linarith

theorem lower (hf : Single L) {a : ℚ} (ha : 0 < a) (b : ℚ) : a + (b : ℝ) ≤ L a b := by
  by_cases hb : 0 < b
  · exact (hf.pos ha hb).ge
  have h := (hf.second a).cv 1 (show 0 < 1-b by linarith)
  rw [show 1 - (1-b) = b by ring, hf.pos ha one_pos, hf.pos ha (show 0 < 1+(1-b) by linarith)] at h
  push_cast at h
  linarith

theorem from_zero (hf : Single L) {a b : ℚ} (ha : 0 < a) (hz : L a (-a) = 0)
    (hs : 0 < a+b) : L a b = a + (b : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-b / (a+b))
  have hpos : 0 < b + n * (a+b) := by linarith [(div_lt_iff₀ hs).mp hn]
  have h := (hf.second a).forward n b hs
  rw [show b - (a+b) = -a by ring, hz, hf.pos ha hpos] at h
  push_cast at h
  refine le_antisymm ?_ (hf.lower ha b)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
  linarith

/-- Gains a positive amount on the scale `1/n`. -/
theorem gain (hf : Single L) {r : ℚ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (t : ℚ), 0 < t → (n:ℚ) * t = r →
      c ≤ n * (L (r+t) (-r+t) - L r (-r)) := by
  rcases (hf.nn r (-r)).eq_or_lt with h | h
  · refine ⟨2 * (r:ℝ), by positivity, ?_⟩
    intro n t ht hnt
    rw [← h, sub_zero]
    have hntr : (n:ℝ) * t = (r:ℝ) := by exact_mod_cast hnt
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hf.lower (show 0 < r+t by positivity) (-r+t)) (Nat.cast_nonneg n))
    push_cast
    linarith
  · refine ⟨L r (-r), h, ?_⟩
    intro n t ht hnt
    have e := (hf.first (-r)).backward n r ht
    rw [hnt, sub_self, hf.at_nonpos le_rfl (neg_nonpos.mpr hr.le), sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((hf.second (r+t)).mono (by linarith)) _) (Nat.cast_nonneg n))

theorem zero (hf : Single L) {r : ℚ} (hr : 0 < r)
    (hJ : ∀ t : ℚ, 0 < t →
      L (r+t) (-r+t) * L (-r+t) (r+t) ≤ L r (-r) * L (-r) r + 24 * (t:ℝ)^2) :
    L r (-r) = 0 := by
  refine le_antisymm ?_ (hf.nn ..)
  by_contra! hpos
  obtain ⟨c,hc,g⟩ := hf.flip.gain hr
  obtain ⟨n,hn⟩ := exists_nat_gt (24 * (r:ℝ)^2 / (L r (-r) * c))
  have hnr : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hnq : (0:ℚ) < n := by exact_mod_cast hnr
  let t := r / (n:ℚ)
  have ht : 0 < t := by unfold t; positivity
  have nt : n * t = r := mul_div_cancel₀ _ hnq.ne'
  have m := hf.mono (show r ≤ r+t by linarith) (show -r ≤ -r+t by linarith)
  have m' := (mul_le_mul_of_nonneg_right m (hf.nn (-r+t) (r+t))).trans (hJ t ht)
  apply not_lt_of_ge _ ((div_lt_iff₀ (by positivity)).mp hn)
  calc
    n * (L r (-r) * c) ≤ n * (L r (-r) * (n * (L (-r+t) (r+t) - L (-r) r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (g n t ht nt) hpos.le) hnr.le
    _ = n^2 * (L r (-r) * L (-r+t) (r+t) - L r (-r) * L (-r) r) := by ring
    _ ≤ n^2 * (24 * (t:ℝ)^2) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 24 * (r:ℝ)^2 := by
          rw [← show (n:ℝ) * t = (r:ℝ) by exact_mod_cast nt]
          ring

end Single

/-- Gains for stepping by `h` in each of two variables. -/
theorem two_steps {f : ℚ → ℚ → ℝ}
    (m : ∀ y, Rising (fun x => f x y)) (m' : ∀ x, Rising (f x))
    (nn : ∀ x y, 0 ≤ f x y)
    (n : ℕ) {h : ℚ} (hh : 0 < h) :
    n * (f h h - f 0 0) ≤ 2 * f (h+n*h) (h+n*h) := by
  have a := (m 0).forward n h hh
  have b := (m' h).forward n h hh
  rw [sub_self] at a b
  have hn : h ≤ h+n*h := le_add_of_nonneg_right (by positivity)
  linarith [(m (h+n*h)).mono hn, (m' (h+n*h)).mono (hh.le.trans hn), nn h 0, nn h h]

/--
For fixed `r`, start at the split width `(r,-r); (-r,r)`.
The arguments are amounts to add along the following four squares:
* (1,1) in the first variables
* (1,1) in the second variables
* (1,-1) in the first variables
* (1,-1) in the second variables.

So adding `h` along all four moves by `t = 2*h` in all variables.
-/
structure Double (L : ℚ → ℚ → ℝ) (r : ℚ)
    (J : ℚ → ℚ → ℚ → ℚ → ℝ) : Prop where
  nn (x y z w : ℚ) : 0 ≤ J x y z w
  m₁ (y z w : ℚ) : Rising (fun x => J x y z w)
  m₂ (x z w : ℚ) : Rising (fun y => J x y z w)
  m₃ (x y w : ℚ) : Rising (fun z => J x y z w)
  m₄ (x y z : ℚ) : Rising (J x y z)
  diag (t : ℚ) : J (t/2) (t/2) (t/2) (t/2) = L (r+t) (-r+t) * L (-r+t) (r+t)
  swing (t : ℚ) (ht : 0 < t) : ∃ c : ℚ, ∀ N : ℚ, c < N →
    J (t/2+N) (t/2+N) (t/2) (t/2) = 4 * (t:ℝ)^2 + 8 * (N:ℝ) * t ∧
    J (t/2) (t/2) (t/2+N) (t/2+N) = 4 * (t:ℝ)^2 + 8 * (N:ℝ) * t

variable {L : ℚ → ℚ → ℝ}

theorem Double.growth {r : ℚ} {J} (g : Double L r J) (t : ℚ) (ht : 0 < t) :
    L (r+t) (-r+t) * L (-r+t) (r+t) ≤ L r (-r) * L (-r) r + 24 * (t:ℝ)^2 := by
  have hh := half_pos ht
  obtain ⟨c,hc⟩ := g.swing t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (c / (t/2)))
  have hn2 : (2:ℝ) < n := by exact_mod_cast (max_lt_iff.mp hn).1
  obtain ⟨sp,sm⟩ := hc _ ((div_lt_iff₀ hh).mp (max_lt_iff.mp hn).2)
  let z := t/2+n*(t/2)
  have a := two_steps (f := fun x y => J x y 0 0)
    (fun _ => g.m₁ ..) (fun _ => g.m₂ ..) (fun _ _ => g.nn ..) n hh
  have b := two_steps (f := J (t/2) (t/2))
    (g.m₃ _ _) (g.m₄ _ _) (g.nn _ _) n hh
  have m : J z z 0 0 ≤ J z z (t/2) (t/2) :=
    ((g.m₃ ..).mono hh.le).trans ((g.m₄ ..).mono hh.le)
  have d := g.diag 0
  rw [zero_div,add_zero,add_zero] at d
  rw [← g.diag, ← d]
  push_cast at sp sm
  unfold z at m
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
  linarith [mul_le_mul_of_nonneg_right hn2.le (sq_nonneg (t:ℝ))]

/-- Convexity argument extending the single-module length to the full diagonal
domain, via growth of lengths in its external square. -/
theorem continue_sum (h : Single L) (g : ∀ r, 0 < r → ∃ J, Double L r J)
    {a b : ℚ} (hs : 0 < a + b) :
    L a b = a + (b:ℝ) := by
  by_cases ha : 0 < a
  · obtain ⟨_,j⟩ := g a ha
    exact h.from_zero ha (h.zero ha j.growth) hs
  have hb : 0 < b := by linarith
  obtain ⟨_,j⟩ := g b hb
  rw [add_comm]
  apply h.flip.from_zero hb _ (by linarith)
  apply h.flip.zero hb
  intro t ht
  linarith [j.growth t ht]

end OAI.NumberTheory.BSD.C06.Boundary
