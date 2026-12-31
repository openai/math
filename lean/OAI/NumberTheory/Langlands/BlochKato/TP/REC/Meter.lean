module

import Mathlib.Basic.ENNReal.Inv

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Axes
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Pole meters

We measure solutions by two possibly-infinite lengths (raw, observable).
A little projection calculus to derive the varying-widths law, including
the cancellation tests needed when lengths may be infinite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio.RR
open scoped ENNReal NNReal

lemma proportional_le (f : ℝ≥0 →+ ℝ≥0∞) (r x : ℝ≥0) :
    f (r*x) ≤ r * f x := by
  by_cases h : r = 0
  · simp [h]
  by_cases k : f x = ⊤
  · rw [k, ENNReal.mul_top (by simpa)]
    exact le_top
  by_contra! gt
  have gap := (tsub_pos_of_lt gt).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top k gap)
  rw [ENNReal.div_lt_iff (.inl gap) (.inr k), ENNReal.mul_sub (by simp)] at hn
  refine (not_le.mpr hn) (tsub_le_iff_left.mpr ?_)
  let m := ⌈(n:ℝ)*r⌉₊
  have lb : n*r ≤ m := by exact_mod_cast Nat.le_ceil ((n:ℝ)*r)
  have ub : (m:ℝ≥0) ≤ n*r+1 := by
    exact_mod_cast (Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*r by positivity)).le
  have mono : Monotone f := by
    intro a b hab
    rw [← add_tsub_cancel_of_le hab, map_add]
    exact le_self_add
  calc
    _ = f ((n*r)*x) := by rw [mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
    _ ≤ f (m*x) := mono (by gcongr)
    _ = m * f x := by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    _ ≤ (n*(r:ℝ≥0∞)+1) * f x := by
      have u := ENNReal.coe_le_coe.mpr ub
      push_cast at u
      gcongr
    _ = _ := by rw [add_mul, one_mul, mul_assoc]

lemma proportional (f : ℝ≥0 →+ ℝ≥0∞) (r x : ℝ≥0) :
    f (r*x) = r * f x := by
  by_cases h : r = 0
  · simp [h]
  have back := proportional_le f r⁻¹ (r*x)
  rw [inv_mul_cancel_left₀ h] at back
  refine le_antisymm (proportional_le ..) (le_trans (mul_le_mul_right back (r:ℝ≥0∞)) ?_)
  rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ h, ENNReal.coe_one, one_mul]

variable {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Fuel P] [Flowing P] {b : ℝ}

/-- A binary CRT split of `z` over a bottom corner of width zero. -/
structure Split (b : ℝ) (x y z : P) : Prop where
  apart : Apart (z-x) (z-y)
  zero : b + mass z = mass (z-x) + mass (z-y)
  left : 0 < b + mass x
  right : 0 < b + mass y

structure Meter (b : ℝ) (f : P → ℝ≥0∞) : Prop where
  split : ∀ {x y z}, Split b x y z → f z = f x + f y
  cancel : ∀ {x x' y z}, Split b x y z → Split b x' y z → f x = f x'

namespace Meter

variable {f : P → ℝ≥0∞} {x y : P}

omit [IsOrderedAddMonoid P] in
lemma have_width (b w : ℝ) : ∃ x : P, b + mass x = w := by
  rcases le_total b w with h|h
  · obtain ⟨x,-,hx⟩ := fresh (le_refl (0 : P)) (sub_nonneg.mpr h)
    exact ⟨x, by linarith⟩
  · obtain ⟨x,-,hx⟩ := fresh (le_refl (0 : P)) (sub_nonneg.mpr h)
    exact ⟨-x, by rw [map_neg]; linarith⟩

lemma eq (h : Meter b f) (hw : 0 < b + mass x) (hw' : b + mass x = b + mass y) :
    f x = f y := by
  obtain ⟨z, xz, yz, hz⟩ : ∃ z, x ≤ z ∧ y ≤ z ∧ mass x < mass z := by
    obtain ⟨t, ht, ht'⟩ := fresh (le_refl (0 : P)) (show (0:ℝ) ≤ 1 from zero_le_one)
    have xt : x ≤ x ⊔ y := le_sup_left
    have up : x ⊔ y ≤ x ⊔ y + t := by
      exact le_add_of_nonneg_right ht.right
    exact ⟨_, xt.trans up, le_sup_right.trans up, by rw [map_add]; linarith [mass_le xt]⟩
  obtain ⟨u, hu, hu'⟩ := fresh (show 0 ≤ (z-x) ⊔ (z-y) from
    (sub_nonneg.mpr xz).trans le_sup_left) hw.le
  have lx := hu.of_left (sub_nonneg.mpr xz) le_sup_left
  have ly := hu.of_left (sub_nonneg.mpr yz) le_sup_right
  have hy : 0 < b + mass (z-u) := by rw [map_sub]; linarith
  apply h.cancel (y := z-u) (z := z)
  · exact ⟨by rwa [sub_sub_cancel], by rw [sub_sub_cancel,map_sub]; linarith, hw, hy⟩
  · exact ⟨by rwa [sub_sub_cancel], by rw [sub_sub_cancel,map_sub]; linarith,
      hw'.symm ▸ hw, hy⟩

lemma ratio (h : Meter b f) (hx : 0 < b + mass x) (hy : 0 < b + mass y) :
    f x = ENNReal.ofReal ((b+mass x)/(b+mass y)) * f y := by
  choose p hp using have_width (P:=P) b
  let g (w : ℝ≥0) := if w = 0 then 0 else f (p w)
  have gz : g 0 = 0 := ite_eq_left rfl
  have ge (w : ℝ≥0) (z) (hw : 0 < w) (m : b + mass z = (w:ℝ)) :
      f z = g w := by
    rw [show g w = _ from ite_eq_right hw.ne']
    exact h.eq (by rw [m]; exact hw) (m.trans (hp _).symm)
  have add (r s : ℝ≥0) : g (r+s) = g r + g s := by
    rcases r.coe_nonneg.eq_or_lt with hr|hr
    · rw [show r = 0 from Subtype.ext hr.symm,gz,zero_add,zero_add]
    rcases s.coe_nonneg.eq_or_lt with hs|hs
    · rw [show s = 0 from Subtype.ext hs.symm,gz,add_zero,add_zero]
    obtain ⟨a, ha, ha'⟩ := fresh (le_refl (0 : P)) hs.le
    obtain ⟨d, hd, hd'⟩ := fresh ha.right hr.le
    let z := p (r+s)
    have z0 : b + mass z = r+s := hp _
    have x0 : b + mass (z-a) = r := by rw [map_sub]; linarith
    have y0 : b + mass (z-d) = s := by rw [map_sub]; linarith
    rw [← ge _ _ hr x0, ← ge _ _ hs y0, ← ge (r+s) z (add_pos hr hs) z0]
    apply h.split
    exact ⟨by rwa [sub_sub_cancel,sub_sub_cancel], by
      rw [sub_sub_cancel,sub_sub_cancel,z0,ha',hd',add_comm],
      by rwa [x0], by rwa [y0]⟩
  let G : ℝ≥0 →+ ℝ≥0∞ := ⟨⟨g,gz⟩,add⟩
  let s : ℝ≥0 := ⟨_, hy.le⟩
  let r : ℝ≥0 := ⟨_, (div_pos hx hy).le⟩
  have rs : b + mass x = ↑(r*s) := (div_mul_cancel₀ _ hy.ne').symm
  rw [ge (r*s) x (show (0:ℝ) < ↑(r*s) from rs ▸ hx) rs, ge s y hy rfl,
    show ENNReal.ofReal ((b+mass x)/(b+mass y)) = (r:ℝ≥0∞) from @ENNReal.ofReal_coe_nnreal r]
  exact proportional G r s

lemma product (b : ℕ → ℝ) (F : (ℕ →₀ P) → ℝ≥0∞) (V : Set ℕ)
    (meters : ∀ i ∈ V, ∀ d : ℕ →₀ P, (∀ j, 0 < b j + mass (d j)) →
      Meter (b i) (fun t => F (d.update i t)))
    (S : Finset ℕ) (hS : ∀ i ∈ S, i ∈ V) (d e : ℕ →₀ P)
    (same : ∀ i ∉ S, d i = e i)
    (hd : ∀ i, 0 < b i + mass (d i)) (he : ∀ i, 0 < b i + mass (e i)) :
    F d = (∏ i ∈ S, ENNReal.ofReal ((b i+mass (d i))/(b i+mass (e i)))) * F e := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact congrArg _ (Finsupp.ext (fun i => same i (by simp)))
  | @insert i S hi ih =>
    have step := (meters i (hS i (by simp)) d hd).ratio (hd i) (he i)
    rw [Finsupp.update_self] at step
    rw [step, Finset.prod_insert hi, mul_assoc,
      ih (fun j hj => hS _ (Finset.mem_insert_of_mem hj))]
    · congr 2
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Finsupp.update_apply, ite_eq_right (show j ≠ i from fun heq => hi (heq ▸ hj))]
    · intro j hj
      rw [Finsupp.update_apply]
      split
      · subst j; rfl
      · rename_i h; exact same j (by simp [h,hj])
    · intro j
      rw [Finsupp.update_apply]
      split
      · subst j; exact he i
      · exact hd j

lemma baseline (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (F : (ℕ →₀ P) → ℝ≥0∞) (V : Set ℕ)
    (meters : ∀ i ∈ V, ∀ d : ℕ →₀ P, (∀ j, 0 < b j + mass (d j)) →
      Meter (b i) (fun t => F (d.update i t)))
    (d : ℕ →₀ P) (hd : ∀ i, 0 < b i + mass (d i)) (hS : ∀ i ∈ d.support, i ∈ V) :
    F d = (∏ i ∈ d.support, ENNReal.ofReal ((b i+mass (d i))/(b i))) * F 0 := by
  simpa using product b F V meters _ hS d 0
    (fun _ => Finsupp.notMem_support_iff.mp) hd (by simpa)

end Meter

variable {x y z : P}

omit [Flowing P] in
lemma Split.le₁ (h : Split b x y z) : x ≤ z :=
  sub_nonneg.mp h.apart.left

omit [Flowing P] in
lemma Split.le₂ (h : Split b x y z) : y ≤ z :=
  sub_nonneg.mp h.apart.right

lemma Split.top (h : Split b x y z) : 0 < b + mass z :=
  h.left.trans_le (by gcongr; exact mass_le h.le₁)

lemma Meter.congr {f g : P → ℝ≥0∞} (h : Meter b f)
    (e : ∀ x, 0 < b + mass x → f x = g x) :
    Meter b g where
  split k := by rw [← e _ k.top, ← e _ k.left, ← e _ k.right, h.split k]
  cancel k k' := by rw [← e _ k.left, ← e _ k'.left, h.cancel k k']

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
