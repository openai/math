module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Lengths on frequency intervals -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Set

private theorem doubling {a : ℝ} (g : ℝ → ℝ)
    (hz : g a = 0)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ a → g (x+y) = g x + g y)
    (hb : BddAbove (g '' Icc 0 a)) {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ a) :
    g t = 0 := by
  have hn : (g '' Icc 0 a).Nonempty := ⟨_,t,⟨ht,hle⟩,rfl⟩
  let c := sSup (g '' Icc 0 a)
  have le {x} (hx : 0 ≤ x) (hx' : x ≤ a) : g x ≤ c := le_csSup hb ⟨x,⟨hx,hx'⟩,rfl⟩
  have sub {x} (hx : 0 ≤ x) (hx' : x ≤ a) : g (a-x) = -g x := by
    have e := add x (a-x) hx (by linarith) (by linarith)
    rw [add_sub_cancel,hz] at e
    linarith only [e]
  have hc : c ≤ c/2 := by
    apply csSup_le hn
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    by_cases h : x+x ≤ a
    · linarith only [add x x hx hx h, le (add_nonneg hx hx) h]
    · have e := add (a-x) (x+x-a) (by linarith) (by linarith) (by linarith)
      rw [show a-x + (x+x-a)=x by ring, sub hx hx'] at e
      have hle : g (x+x-a) ≤ c := le (by linarith) (by linarith)
      linarith only [e,hle]
  have hr : g (a-t) ≤ c := le (by linarith) (by linarith)
  rw [sub ht hle] at hr
  linarith only [le ht hle, hr, hc]

/-- An additive nonnegative function on a compact interval is linear there. -/
theorem interval_linear {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hn : ∀ x, 0 ≤ x → x ≤ a → 0 ≤ f x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ a → f (x+y) = f x + f y)
    {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ a) :
    f t = f a * (t / a) := by
  apply sub_eq_zero.mp
  refine doubling (fun x => f x - f a * (x / a)) ?_ ?_ ?_ ht hle
  · rw [div_self ha.ne', mul_one,sub_self]
  · intro x y hx hy h
    rw [add x y hx hy h]
    ring
  · refine ⟨f a,?_⟩
    rintro _ ⟨x,⟨hx,hxa⟩,rfl⟩
    have h := add x (a-x) hx (by linarith) (by linarith)
    rw [add_sub_cancel] at h
    exact (sub_le_self _ (mul_nonneg (hn a ha.le le_rfl)
      (div_nonneg hx ha.le))).trans ((le_add_of_nonneg_right
        (hn (a-x) (by linarith) (by linarith))).trans_eq h.symm)

/--
If a lower bound applies to the charge in any interval containing t in its
interior relative to [0,a], and the charge has constant rate, it is nonpositive.
-/
theorem interval_thin {a c d t : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (bound : ∀ l u, 0 ≤ l → l ≤ u → u ≤ a →
      (l = 0 ∨ l < t) → (u = a ∨ t < u) → d + c * (l / a) ≤ c * (u / a)) :
    d ≤ 0 := by
  rcases lt_or_ge t 0 with h|ht
  · linarith only [bound 0 0 le_rfl le_rfl ha.le (.inl rfl) (.inr h)]
  rcases lt_or_ge a t with h|hta
  · linarith only [bound a a ha.le le_rfl le_rfl (.inr h) (.inl rfl)]
  have r : 0 ≤ c/a := div_nonneg hc ha.le
  by_contra! hd
  have hp : 0 < 2 * (c/a) + 1 := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) r) zero_lt_one
  let e := d / (2 * (c/a) + 1)
  have he : 0 < e := div_pos hd hp
  let l := max (t-e) 0
  let u := min (t+e) a
  have hl : l ≤ t := max_le (sub_le_self _ he.le) ht
  have hu : t ≤ u := le_min (le_add_of_nonneg_right he.le) hta
  have hl' : l = 0 ∨ l < t :=
    (max_choice ..).symm.imp_right fun h => h.trans_lt (sub_lt_self _ he)
  have hu' : u = a ∨ t < u :=
    (min_choice ..).symm.imp_right fun h => (lt_add_of_pos_right _ he).trans_eq h.symm
  have hd' : d ≤ c/a * (u-l) := by
    rw [show c/a * (u-l) = c*(u/a)-c*(l/a) by ring, le_sub_iff_add_le]
    exact bound l u (le_max_right ..) (hl.trans hu) (min_le_right ..) hl' hu'
  have hlen : u-l ≤ 2*e :=
    (sub_le_sub (min_le_left ..) (le_max_left ..)).trans_eq (by ring)
  have h1 := hd'.trans (mul_le_mul_of_nonneg_left hlen r)
  have h2 : e * (2 * (c/a) + 1) = d := div_mul_cancel₀ _ hp.ne'
  linarith only [he,h1,h2]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
