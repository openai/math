module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.BSD.C13.CashRat

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

variable {X T : Type*}
variable (size : X → ℕ) (score : X → ℝ) (h : X → T → ℝ)
variable (cost : ℕ) (S : Finset T) (η : ℝ)

/-- Stability under splitting into two daughter states, with bounded loss in
size and nondecrease on average of score and each tested value. -/
def Stable (x : X) : Prop :=
  ∀ (y z : X) (a : ℝ), 0 ≤ a → a ≤ 1 →
    size x ≤ size y + cost → size x ≤ size z + cost →
    score x ≤ a * score y + (1 - a) * score z →
    (∀ t ∈ S, h x t ≤ a * h y t + (1 - a) * h z t) →
    ∀ t ∈ S, |a * (h y t - h x t)| ≤ η

private def energy (x : X) : ℝ := ∑ t ∈ S, h x t ^ 2

private lemma energy_bounds (x : X) (hb : ∀ t ∈ S, 0 ≤ h x t ∧ h x t ≤ 1) :
    0 ≤ energy h S x ∧ energy h S x ≤ S.card := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  exact (Finset.sum_le_card_nsmul _ _ (1 : ℝ) (fun t ht => by cash only [hb t ht])).trans
    (by simp)

private lemma sq_est {x y z a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (x0 : 0 ≤ x) (hx : x ≤ a * y + (1 - a) * z) :
    (a * (y - x))^2 ≤ a*y^2 + (1-a)*z^2 - x^2 := by
  have hy : 0 ≤ a * (1 - a) * (y - x)^2 := by cash
  have hz : 0 ≤ (1 - a) * (z - x)^2 := by cash
  have hx' : x * x ≤ x * (a * y + (1 - a) * z) := by cash
  cash only [hy,hz,hx']

private lemma energy_jump {x y z : X} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (h0 : ∀ t ∈ S, 0 ≤ h x t)
    (hb : ∀ t ∈ S, h x t ≤ a * h y t + (1 - a) * h z t)
    {t : T} (ht : t ∈ S) :
    (a * (h y t - h x t))^2 ≤ a * energy h S y + (1 - a) * energy h S z - energy h S x := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hv (s : T) (hs : s ∈ S) := sq_est a0 a1 (h0 s hs) (hb s hs)
  exact (hv t ht).trans (Finset.single_le_sum (fun s hs => (sq_nonneg _).trans (hv s hs)) ht)

private lemma local_max
    (f : X → ℝ) {ub goal δ : ℝ}
    (hδ : 0 < δ)
    (hub : ∀ x, f x ≤ ub)
    (hs : ∀ n, ∃ x, n ≤ size x ∧ goal ≤ f x)
    (n : ℕ) :
    ∃ x, n ≤ size x ∧ goal ≤ f x ∧ ∀ y, size x ≤ size y + cost → f y ≤ f x + δ := by
  by_contra! h
  have grow (k m : ℕ) : ∃ x, n + m ≤ size x ∧ goal + k * δ ≤ f x := by
    induction k generalizing m with
    | zero => simpa using hs (n + m)
    | succ k ih =>
      obtain ⟨x,hx,hf⟩ := ih (m + cost)
      obtain ⟨y,hy,hyf⟩ := h x (by omega) (by cash only [hf,hδ])
      exact ⟨y, by omega, by rw [Nat.cast_succ]; cash only [hf,hyf]⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((ub - goal) / δ)
  obtain ⟨x,_,hx⟩ := grow k 0
  cash only [hub x,hx,hk,hδ]

/-- Approximate stability without compactness of the state space. -/
theorem exists_stable (hη : 0 < η)
    (hb : ∀ x t, t ∈ S → 0 ≤ h x t ∧ h x t ≤ 1)
    {ub ε : ℝ} (hε : 0 < ε)
    (hub : ∀ x, score x ≤ ub)
    (seed : ∀ n, ∃ x, n ≤ size x ∧ ε ≤ score x)
    (n : ℕ) :
    ∃ x, n ≤ size x ∧ ε / 2 ≤ score x ∧ Stable size score h cost S η x := by
  obtain ⟨w,w0,w1⟩ : ∃ w : ℝ, 0 < w ∧ w * S.card ≤ ε / 2 :=
    ⟨(ε / 2) / (S.card + 1), by cash only [hε], by cash only [hε]⟩
  let f (x) := score x + w * energy h S x
  have hef (x) : score x ≤ f x ∧ f x ≤ score x + ε / 2 := by
    unfold f
    constructor <;> cash only [energy_bounds h S x (hb x), w0, w1]
  obtain ⟨x,hx,hgoal,hmax⟩ := local_max size cost f (δ := w * η^2)
    (ub := ub + ε / 2) (goal := ε)
    (mul_pos w0 (pow_pos hη _))
    (fun y => (hef y).2.trans (add_le_add_left (hub y) _))
    (fun k => by
      obtain ⟨y,hy,hs⟩ := seed k
      exact ⟨y,hy,hs.trans (hef y).1⟩)
    n
  refine ⟨x,hx,by cash -zeta only [hgoal, (hef x).2],?_⟩
  intro y z a a0 a1 hy hz hs hvals t ht
  have hav : a * f y + (1 - a) * f z ≤ f x + w * η^2 := by
    calc
      _ ≤ a * (f x + w * η^2) + (1 - a) * (f x + w * η^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hmax y hy) a0)
          (mul_le_mul_of_nonneg_left (hmax z hz) (sub_nonneg.mpr a1))
      _ = _ := by cash -zeta only
  unfold f at hav
  have he : a * energy h S y + (1 - a) * energy h S z - energy h S x ≤ η^2 :=
    (mul_le_mul_iff_right₀ w0).mp (by cash only [hav,hs])
  have hj := (energy_jump h S a0 a1 (fun s h' => (hb x s h').1) hvals ht).trans he
  exact (sq_le_sq.mp hj).trans (abs_of_pos hη).le

end OAI.NumberTheory.BSD.C05.Vol

namespace OAI.NumberTheory.BSD.C05.Vol

open scoped BSD.CashRat

/-- Candidate limiting profile. -/
structure IsProfile (h p : ℚ → ℝ) : Prop where
  eq (x) : p x = x * h x
  nn {x} : 0 < x → 0 ≤ h x
  le_one {x} : 0 < x → h x ≤ 1
  mono {x y} : 0 < x → x ≤ y → h x ≤ h y
  convex {s δ} : 0 < δ → 2 * δ < s → 0 ≤ p s - 2 * p (s-δ) + p (s-2*δ)
  rot {s δ} : 0 < δ → 40 * δ < s →
    (p s - 2 * p (s-δ) + p (s-2*δ)) * p (s-40*δ) = 0

namespace IsProfile

def slope (h : ℚ → ℝ) : ℝ := sSup (h '' Set.Ioi 0)

variable {h p : ℚ → ℝ} (H : IsProfile h p)
include H

lemma le_slope {x : ℚ} (hx : 0 < x) : h x ≤ slope h :=
  le_csSup (s := h '' Set.Ioi 0) ⟨1, by
    rintro _ ⟨y,hy,rfl⟩
    exact H.le_one hy⟩ ⟨x,hx,rfl⟩

lemma upper {x : ℚ} (hx : 0 < x) : p x ≤ x * slope h := by
  rw [H.eq]
  exact mul_le_mul_of_nonneg_left (H.le_slope hx) (Rat.cast_pos.mpr hx).le

lemma p_nonneg {x : ℚ} (hx : 0 < x) : 0 ≤ p x := by
  rw [H.eq]
  exact mul_nonneg (Rat.cast_pos.mpr hx).le (H.nn hx)

lemma p_mono {x y : ℚ} (hx : 0 < x) (hy : x ≤ y) : p x ≤ p y := by
  rw [H.eq, H.eq]
  exact mul_le_mul (Rat.cast_le.mpr hy) (H.mono hx hy) (H.nn hx)
    (Rat.cast_pos.mpr (hx.trans_le hy)).le

private def inc (p : ℚ → ℝ) (x δ : ℚ) : ℝ := p (x+δ) - p x

private lemma inc_le {x δ : ℚ} (hx : 0 < x) (hd : 0 < δ) :
    inc p x δ ≤ inc p (x+δ) δ := by
  have hh := H.convex (s := x+δ+δ) hd (by cash)
  rw [add_sub_cancel_right, show x+δ+δ - 2*δ = x by cash] at hh
  cash only [hh] unfold [inc]

private lemma inc_eq {x δ z : ℚ} (hd : 0 < δ)
    (hz : 0 < z) (hzx : z ≤ x - 40 * δ) (hpz : 0 < p z) :
    inc p x δ = inc p (x+δ) δ := by
  have hp : 0 < p (x+δ+δ - 40 * δ) := hpz.trans_le (H.p_mono hz (by cash only [hd,hzx]))
  have hh := (mul_eq_zero.mp (H.rot (s := x+δ+δ) hd (by cash))).resolve_right hp.ne'
  rw [add_sub_cancel_right, show x+δ+δ - 2*δ = x by cash] at hh
  cash only [hh] unfold [inc]

private lemma amplify_le {x δ : ℚ} (hx : 0 < x) (hd : 0 < δ) (n : ℕ) :
    p x + n * inc p x δ ≤ p (x+n*δ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x+(↑(n+1):ℚ)*δ = (x+δ)+n*δ by rw [Nat.cast_succ]; cash]
    apply le_trans _ (ih (add_pos hx hd))
    have hmul := mul_le_mul_of_nonneg_left (H.inc_le hx hd) (Nat.cast_nonneg' n)
    rw [Nat.cast_succ]
    cash only [hmul] unfold [inc]

private lemma amplify_eq {x δ z : ℚ} (hd : 0 < δ)
    (hz : 0 < z) (hzx : z ≤ x - 40 * δ) (hpz : 0 < p z) (n : ℕ) :
    p x + n * inc p x δ = p (x+n*δ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x+(↑(n+1):ℚ)*δ = (x+δ)+n*δ by rw [Nat.cast_succ]; cash,
      ← ih (show z ≤ (x+δ)-40*δ by cash), ← H.inc_eq hd hz hzx hpz, Nat.cast_succ]
    cash only [] unfold [inc]

private lemma inc_upper {x δ : ℚ} (hx : 0 < x) (hd : 0 < δ) :
    inc p x δ ≤ δ * slope h := by
  by_contra! hbad
  obtain ⟨n,hn⟩ := exists_nat_gt ((x * slope h - p x) / (inc p x δ - δ * slope h))
  rw [div_lt_iff₀ (sub_pos.mpr hbad)] at hn
  have hle := (H.amplify_le hx hd n).trans (H.upper (by cash))
  push_cast at hle
  cash only [hn,hle]

lemma change_upper {x y : ℚ} (hx : 0 < x) (hy : x ≤ y) :
    p y ≤ p x + ((y:ℝ) - x) * slope h := by
  rcases hy.eq_or_lt with rfl | hlt
  · simp
  have hi := H.inc_upper hx (sub_pos.mpr hlt)
  rw [inc, add_sub_cancel, Rat.cast_sub] at hi
  exact sub_le_iff_le_add'.mp hi

private lemma inc_exact {x δ z : ℚ} (hd : 0 < δ)
    (hz : 0 < z) (hzx : z ≤ x - 40 * δ) (hpz : 0 < p z) :
    inc p x δ = δ * slope h := by
  apply le_antisymm (H.inc_upper (by cash) hd)
  rw [mul_comm, ← le_div_iff₀ (Rat.cast_pos.mpr hd)]
  refine csSup_le ⟨h z,z,hz,rfl⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  change 0 < y at hy
  rw [le_div_iff₀ (Rat.cast_pos.mpr hd)]
  by_contra! hbad
  obtain ⟨n,hn⟩ := exists_nat_gt (max (((y:ℝ)-x)/δ)
    ((p x - x * h y) / (h y * δ - inc p x δ)))
  rw [max_lt_iff, div_lt_iff₀ (Rat.cast_pos.mpr hd), div_lt_iff₀ (sub_pos.mpr hbad)] at hn
  have hle : y ≤ x+n*δ := by cash only [hn.1] over ℝ
  have hlow := mul_le_mul_of_nonneg_left (H.mono hy hle)
    (Rat.cast_pos (K := ℝ) |>.mpr (lt_of_lt_of_le hy hle)).le
  rw [← H.eq, ← H.amplify_eq hd hz hzx hpz n] at hlow
  push_cast at hlow
  cash only [hn.2,hlow]

lemma slope_le_one : slope h ≤ 1 := by
  refine csSup_le ⟨h 1,1,Set.mem_Ioi.mpr one_pos,rfl⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact H.le_one hy

lemma change_exact {x y : ℚ} (hx : 0 < x) (hy : x ≤ y) (hp : 0 < p x) :
    p y = p x + ((y:ℝ) - x) * slope h := by
  rcases hy.eq_or_lt with rfl | hlt
  · simp
  have hx' : p x ≤ x := by cash only [H.eq x,H.le_one hx,hx]
  obtain ⟨n,hn⟩ := exists_nat_gt (40*((y:ℝ) - x)/p x)
  rw [div_lt_iff₀ hp] at hn
  have hnq : 0 < (n : ℚ) := by cash only [hn,hlt] over ℝ
  let δ : ℚ := (y-x)/n
  have hd : 0 < δ := div_pos (sub_pos.mpr hlt) hnq
  have hnd : (n:ℚ) * δ = y-x := mul_div_cancel₀ _ hnq.ne'
  have hshort : 40 * (δ:ℝ) < p x := by cash -zeta only [hn,hnd,hnq]
  have hz : 0 < x - 40 * δ := by cash -zeta only [hx',hshort] over ℝ
  have hpz : 0 < p (x - 40 * δ) := by
    have hle := H.change_upper hz (y := x) (by cash -zeta only [hd])
    cash -zeta only [hle,hshort,hd,H.slope_le_one]
  have ha := H.amplify_eq hd hz le_rfl hpz n
  rw [hnd, add_sub_cancel, H.inc_exact hd hz le_rfl hpz] at ha
  rw [← ha, ← mul_assoc]
  congr 2
  exact_mod_cast hnd

theorem shape {t : ℚ} (ht : 1 ≤ t) (gap : h 1 < h t) :
    ∃ k κ : ℝ, 0 < k ∧ 0 < κ ∧ ∀ x : ℚ, 0 < x → p x = k * max ((x:ℝ)-κ) 0 := by
  have ht0 := one_pos.trans_le ht
  have hht := (H.nn one_pos).trans_lt gap
  have hpt : 0 < p t := by rw [H.eq]; exact mul_pos (Rat.cast_pos.mpr ht0) hht
  have hk := hht.trans_le (H.le_slope ht0)
  let κ := t - p t / slope h
  have he : p t = slope h * ((t:ℝ) - κ) := by
    rw [show (t:ℝ) - κ = p t / slope h by dsimp [κ]; simp, mul_div_cancel₀ _ hk.ne']
  have hκ : 0 < κ := by
    -- Since p(1) < h(t) ≤ k, the supporting line at t has value < k at 1.
    have hle := H.change_upper one_pos ht
    cash -zeta only [hle,he,gap,H.eq 1,H.le_slope ht0,hk]
  refine ⟨slope h,κ,hk,hκ, fun x hx => ?_⟩
  rw [mul_max_of_nonneg _ _ hk.le, mul_zero]
  rcases le_total t x with htx | hxt
  · cash -zeta only [he,H.change_exact ht0 htx hpt,H.p_nonneg hx]
  rcases (H.p_nonneg hx).eq_or_lt with hz | hp
  · cash -zeta only [he,H.change_upper hx hxt,hz]
  cash -zeta only [he,H.change_exact hx hxt hp,hp]

end IsProfile

end OAI.NumberTheory.BSD.C05.Vol
