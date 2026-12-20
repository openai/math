module
public import OAI.NumberTheory.BSD.Prob.Penalty.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
namespace OAI.NumberTheory.BSD
open Penalty

def capCost {L : Type*} (r : L → ℝ) (W : ℝ → Penalty L → ℝ) (x : L) (t s : ℝ) : ℝ :=
  t * r x - W t (Penalty.one (t + s) x)

variable {L : Type*} [Min L] [Max L] [Bot L] [Top L]

/-- Laws of pressure. `r` is rank. -/
structure PressureAx (r : L → ℝ) (W : ℝ → Penalty L → ℝ) : Prop where
  r_bot : r ⊥ = 0
  r_inf_bot (x) : r (x ⊓ ⊥) = 0
  r_inf_top (x) : r (x ⊓ ⊤) = r x
  r_inf_comm (x y) : r (x ⊓ y) = r (y ⊓ x)
  r_val (x y) : r (x ⊓ y) + r (x ⊔ y) = r x + r y
  nonneg (t p) : 0 ≤ W t p
  swap (t p q s) : W t (p + q + s) = W t (q + p + s)
  merge (t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x p) :
    W t (one a x + (one b x + p)) = W t (one (a + b) x + p)
  top (t) {a : ℝ} (ha : 0 ≤ a) (p) : W t (one a ⊤ + p) = W t p
  bot (t) {a : ℝ} (ha : 0 ≤ a) (p) : W t (one a ⊥ + p) = W (t - a) p
  move (t) {a : ℝ} (ha : 0 ≤ a) (x y p) :
    W t (one a x + p) - W t (one a y + p) ≤ a * (r x - r (x ⊓ y))
  /-- Supermodularity in lists of targets. See also `sort` with arbitrary pushforwards. -/
  sort_pair (t) (p : Penalty (L × L)) (q) :
    W t (p.push Prod.fst + q) + W t (p.push Prod.snd + q) ≤
      W t (p.push (fun z => z.1 ⊓ z.2) + q) + W t (p.push (fun z => z.1 ⊔ z.2) + q)

/-- Normalized laws of pressure (slope distribution concentrated at 0). -/
structure PressureOK (r : L → ℝ) (W : ℝ → Penalty L → ℝ) : Prop extends PressureAx r W where
  base (t) : W t 0 = max t 0 * r ⊤

variable {r : L → ℝ} {W : ℝ → Penalty L → ℝ}

namespace PressureAx
variable (h : PressureAx r W)
include h

theorem comm (t p q) : W t (p + q) = W t (q + p) := by
  simpa using h.swap t p q 0

theorem top_one (t) {a : ℝ} (ha : 0 ≤ a) : W t (one a ⊤) = W t 0 := by
  simpa using h.top t ha 0

theorem bot_one (t) {a : ℝ} (ha : 0 ≤ a) : W t (one a ⊥) = W (t - a) 0 := by
  simpa using h.bot t ha 0

theorem move_one (t) {a : ℝ} (ha : 0 ≤ a) (x y) :
    W t (one a x) - W t (one a y) ≤ a * (r x - r (x ⊓ y)) := by
  simpa using h.move t ha x y 0

theorem cons_le (t) {a : ℝ} (ha : 0 ≤ a) (x p) : W t (one a x + p) ≤ W t p := by
  simpa only [h.top t ha, h.r_inf_top, sub_self, mul_zero, sub_nonpos] using h.move t ha x ⊤ p

theorem le_cons (t) {a : ℝ} (ha : 0 ≤ a) (x p) : W (t - a) p ≤ W t (one a x + p) := by
  simpa only [h.bot t ha, h.r_bot, h.r_inf_comm ⊥ x, h.r_inf_bot,
    sub_self, mul_zero, sub_nonpos] using h.move t ha ⊥ x p

theorem width (t) {a : ℝ} (ha : 0 ≤ a) (x p) :
    W t (one a x + p) - W (t - a) p ≤ a * r x := by
  simpa only [h.bot t ha, h.r_inf_bot, sub_zero] using h.move t ha x ⊥ p

theorem zero_charge (t x p) : W t (one 0 x + p) = W t p :=
  le_antisymm (h.cons_le t le_rfl ..) (by simpa using h.le_cons t le_rfl x p)

theorem r_nonneg (x) : 0 ≤ r x := by
  simpa only [one_mul] using (sub_nonneg.mpr (h.le_cons 0 zero_le_one x 0)).trans
    (h.width 0 zero_le_one x 0)

theorem r_le_top (x) : r x ≤ r ⊤ := by
  have e := h.move 0 zero_le_one ⊤ x 0
  rw [h.top 0 zero_le_one, h.r_inf_comm, h.r_inf_top, one_mul] at e
  exact sub_nonneg.mp ((sub_nonneg.mpr (h.cons_le _ zero_le_one ..)).trans e)

theorem mono (p) {s t : ℝ} (hst : s ≤ t) : W s p ≤ W t p := by
  have h' := h.le_cons t (sub_nonneg.mpr hst) ⊤ p
  rwa [h.top _ (sub_nonneg.mpr hst), sub_sub_cancel] at h'

theorem width_le (p) {s t : ℝ} (hst : s ≤ t) : W t p - W s p ≤ (t - s) * r ⊤ := by
  have h' := h.width t (sub_nonneg.mpr hst) ⊤ p
  rwa [h.top _ (sub_nonneg.mpr hst), sub_sub_cancel] at h'

theorem abs_sub_le (p s t) : |W s p - W t p| ≤ |s - t| * r ⊤ := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm s, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg (sub_nonneg.mpr (h.mono p hst))]
  exact h.width_le p hst

theorem lipschitz (p) : LipschitzWith ⟨r ⊤, h.r_nonneg _⟩ (fun t => W t p) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, mul_comm]
    exact h.abs_sub_le p s t

theorem add_le (t p q) : W t (p + q) ≤ W t q := by
  induction p using Penalty.induction with
  | zero => simp
  | cons a ha x p ih =>
    rw [add_assoc]
    exact (h.cons_le t ha x _).trans ih

theorem le_nil (t p) : W t p ≤ W t 0 := by simpa using h.add_le t p 0

theorem le_add (t p q) : W (t - p.mass) q ≤ W t (p + q) := by
  induction p using Penalty.induction generalizing t with
  | zero => simp
  | cons a ha x p ih =>
    rw [add_assoc, mass_add, mass_one, max_eq_left ha, ← sub_sub]
    exact (ih (t - a)).trans (h.le_cons t ha x _)

variable {α : Type*}

theorem merge_const (t) (p : Penalty α) (x q) :
    W t (p.push (fun _ => x) + q) = W t (one p.mass x + q) := by
  induction p using Penalty.induction generalizing q with
  | zero => simp [h.zero_charge]
  | cons a ha y p ih =>
    rw [mass_add, mass_one, max_eq_left ha, add_push, one_push,
      h.swap, add_assoc, ih, ← add_assoc, h.swap, add_assoc, h.merge t ha p.mass_nonneg]

theorem sort (t) (p : Penalty α) (f g : α → L) (q) :
    W t (p.push f + q) + W t (p.push g + q) ≤
      W t (p.push (fun i => f i ⊓ g i) + q) + W t (p.push (fun i => f i ⊔ g i) + q) := by
  simpa only [push_push] using h.sort_pair t (p.push fun i => (f i, g i)) q

theorem sort_one (t a x y q) :
    W t (one a x + q) + W t (one a y + q) ≤
      W t (one a (x ⊓ y) + q) + W t (one a (x ⊔ y) + q) :=
  h.sort_pair t (one a (x,y)) q

theorem move_push_add (t) (p : Penalty α) (f g : α → L) (q) :
    W t (p.push f + q) - W t (p.push g + q) ≤
      p.sum (fun i => r (f i) - r (f i ⊓ g i)) := by
  induction p using Penalty.induction generalizing q with
  | zero => simp
  | cons a ha i p ih =>
    rw [add_push, add_push, one_push, one_push, add_sum, one_sum, max_eq_left ha]
    rw [← sub_add_sub_cancel (W t _) (W t (one a (g i) + p.push f + q)) (W t _)]
    apply add_le_add
    · rw [add_assoc, add_assoc]
      exact h.move t ha ..
    · rw [h.swap, h.swap _ _ (p.push g), add_assoc, add_assoc]
      exact ih _

theorem move_push (t) (p : Penalty α) (f g : α → L) :
    W t (p.push f) - W t (p.push g) ≤
      p.sum (fun i => r (f i) - r (f i ⊓ g i)) := by
  simpa using h.move_push_add t p f g 0


theorem push_mono (t) (p : Penalty α) {f g : α → L}
    (he : ∀ i ∈ p, r (f i ⊓ g i) = r (f i)) :
    W t (p.push f) ≤ W t (p.push g) := by
  apply sub_nonpos.mp
  apply (h.move_push t p f g).trans
  rw [← p.sum_zero]
  exact p.sum_mono fun i hi => sub_nonpos.mpr (he i hi).ge

/-! ### Cap cost -/

theorem capCost_submod (x y t s) :
    capCost r W (x ⊓ y) t s + capCost r W (x ⊔ y) t s ≤
      capCost r W x t s + capCost r W y t s := by
  unfold capCost
  rw [sub_add_sub_comm, ← mul_add, h.r_val, mul_add]
  conv_rhs => rw [sub_add_sub_comm]
  exact sub_le_sub le_rfl (by simpa using h.sort_one t (t + s) x y 0)

theorem capCost_move (x y) {t s : ℝ} (h0 : 0 ≤ t + s) :
    capCost r W x t s - capCost r W y t s ≤
      t * (r x - r (x ⊓ y)) + s * (r y - r (x ⊓ y)) := by
  unfold capCost
  have h' := h.move_one t h0 y x
  rw [h.r_inf_comm y x] at h'
  linarith

theorem capCost_mono_left (x) {t t' s : ℝ} (h0 : 0 ≤ t + s) (ht : t ≤ t') :
    capCost r W x t s ≤ capCost r W x t' s := by
  unfold capCost
  have ha := sub_nonneg.mpr ht
  have h' := h.width t' ha x (one (t + s) x + 0)
  rw [h.merge t' ha h0, ← add_assoc, sub_add_cancel, sub_sub_cancel,
    add_zero, add_zero] at h'
  linarith

theorem capCost_mono_right (x) {t s s' : ℝ} (h0 : 0 ≤ t + s) (hs : s ≤ s') :
    capCost r W x t s ≤ capCost r W x t s' := by
  unfold capCost
  have ha := sub_nonneg.mpr hs
  have h' := h.cons_le t ha x (one (t + s) x + 0)
  rw [h.merge t ha h0, show s'-s+(t + s) = t + s' by ring, add_zero, add_zero] at h'
  exact sub_le_sub le_rfl h'

theorem capCost_mono (x) {t t' s s' : ℝ} (h0 : 0 ≤ t + s)
    (ht : t ≤ t') (hs : s ≤ s') :
    capCost r W x t s ≤ capCost r W x t' s' :=
  (h.capCost_mono_left x h0 ht).trans
    (h.capCost_mono_right x (add_le_add ht le_rfl |>.trans' h0) hs)

theorem capCost_le (x t s) : capCost r W x t s ≤ t * r x :=
  sub_le_self _ (h.nonneg ..)

theorem capCost_abs_sub_le (x y) {t : ℝ} (ht : 0 ≤ t) :
    |capCost r W x t t - capCost r W y t t| ≤
      t * ((r x - r (x ⊓ y)) + (r y - r (x ⊓ y))) := by
  rw [mul_add]
  exact abs_sub_le_iff.mpr ⟨h.capCost_move x y (add_nonneg ht ht),
    by rw [add_comm, h.r_inf_comm]; exact h.capCost_move y x (add_nonneg ht ht)⟩

end PressureAx

namespace PressureOK
variable (h : PressureOK r W)
include h

theorem le (t p) : W t p ≤ max t 0 * r ⊤ :=
  (h.toPressureAx.le_nil t p).trans_eq (h.base t)

theorem vanishes {t} (ht : t ≤ 0) (p) : W t p = 0 :=
  le_antisymm ((h.le t p).trans_eq (by rw [max_eq_right ht, zero_mul])) (h.nonneg t p)

theorem capCost_bot {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    capCost r W ⊥ t s = 0 := by
  unfold capCost
  rw [h.r_bot, h.bot_one t (add_nonneg ht hs), h.vanishes (by linarith)]
  simp

theorem capCost_top {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    capCost r W ⊤ t s = 0 := by
  unfold capCost
  rw [h.top_one t (add_nonneg ht hs), h.base, max_eq_left ht, sub_self]

theorem capCost_zero_left (x s) : capCost r W x 0 s = 0 := by
  unfold capCost
  rw [h.vanishes le_rfl, zero_mul, sub_zero]

theorem capCost_nonneg (x) {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ capCost r W x t s :=
  (h.capCost_zero_left x s).symm.trans_le
    (h.capCost_mono_left x (add_nonneg le_rfl hs) ht)

end PressureOK

/-! ### Exact pullbacks -/

section pullback

variable {M : Type*} [Min M] [Max M] [Bot M] [Top M]
variable {s : M → ℝ} {V : ℝ → Penalty M → ℝ}
variable (f : M → L) (fbot : f ⊥ = ⊥) (ftop : f ⊤ = ⊤)
  (finf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
  (fsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
  {c : ℝ} (hc : 0 ≤ c)
  (hs : ∀ x, s x = c * r (f x))
  (hV : ∀ t p, V t p = c * W t (p.push f))
include fbot ftop finf fsup hc hs hV

theorem PressureAx.pullback (h : PressureAx r W) : PressureAx s V where
  r_bot := by rw [hs, fbot, h.r_bot, mul_zero]
  r_inf_bot x := by rw [hs, finf, fbot, h.r_inf_bot, mul_zero]
  r_inf_top x := by rw [hs, hs, finf, ftop, h.r_inf_top]
  r_inf_comm x y := by rw [hs, hs, finf, finf, h.r_inf_comm]
  r_val x y := by rw [hs, hs, hs, hs, finf, fsup, ← mul_add, h.r_val, mul_add]
  nonneg t p := by rw [hV]; exact mul_nonneg hc (h.nonneg ..)
  swap t p q u := by simp only [hV, add_push]; rw [h.swap]
  merge t a b ha hb x p := by simp only [hV, add_push, one_push, h.merge t ha hb]
  top t a ha p := by simp only [hV, add_push, one_push, ftop, h.top t ha]
  bot t a ha p := by simp only [hV, add_push, one_push, fbot, h.bot t ha]
  move t a ha x y p := by
    simp only [hV, add_push, one_push, hs, finf, ← mul_sub]
    rw [mul_left_comm _ c]
    exact mul_le_mul_of_nonneg_left (h.move t ha ..) hc
  sort_pair t p q := by
    simp only [hV, add_push, push_push, finf, fsup, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (h.sort t p (fun z => f z.1) (fun z => f z.2) _) hc

theorem PressureOK.pullback (h : PressureOK r W) : PressureOK s V where
  toPressureAx := h.toPressureAx.pullback f fbot ftop finf fsup hc hs hV
  base t := by rw [hV, zero_push, h.base, hs, ftop, mul_left_comm]

end pullback
end OAI.NumberTheory.BSD
