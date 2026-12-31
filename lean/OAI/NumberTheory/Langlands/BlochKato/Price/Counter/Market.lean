module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Separate
public import OAI.NumberTheory.Langlands.BlochKato.Price.Soft
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Exchange

/-!
# Market solver

Given a menu with exact multiplication, soft sum and free disposal
(monotonicity), there is a multiplicative gauge bounded above by this
menu. Moreover, monoids that already had exact prices can be kept at
those prices; a single target with a lower asymptotic bound across
this monoid can be witnessed by the gauge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {R : Type} [CommSemiring R] [Preorder R]


namespace Market
variable {C K : R → ℝ → Prop} {w : ℝ} (m : Market w C K)
open Real

def raise {S : Type} (w : ℝ) (C : S → ℝ → Prop) (x : S) (a : ℝ) :=
  ∃ b, C x b ∧ a = b ^ (w + 1)⁻¹

include m

lemma keeps {x a} (k : K x a) : 0 ≤ a := m.nn (m.upper k)

lemma menu : Menu (raise w C) := by
  have hw : 0 < w + 1 := add_pos_of_nonneg_of_pos m.width one_pos
  have hp := inv_pos.mpr hw
  refine ⟨?_, ?_, ?_, ⟨_, m.zero, (zero_rpow hp.ne').symm⟩,
    ⟨_, m.upper m.one, (one_rpow _).symm⟩, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, h⟩ := m.cover x
    exact ⟨_, _, h, rfl⟩
  · rintro x _ ⟨a, h, rfl⟩
    exact rpow_nonneg (m.nn h) _
  · rintro x y _ le ⟨a, h, rfl⟩
    exact ⟨_, ⟨_, m.drop le h, rfl⟩, le_rfl⟩
  · rintro _ ⟨a, h, rfl⟩
    exact one_le_rpow (m.lower m.one h) hp.le
  · rintro x y _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    exact ⟨_, ⟨_, m.times h k, rfl⟩, (mul_rpow (m.nn h) (m.nn k)).le⟩
  · rintro x y _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    refine ⟨_, ⟨_, m.plus h k, rfl⟩, ?_⟩
    rw [← soft_rpow hw.ne' (m.nn h) (m.nn k)]
    exact rpow_le_rpow (m.nn (m.plus h k))
      (soft_width_mono m.width (m.nn h) (m.nn k) (le_add_of_nonneg_right zero_le_one)) hp.le

lemma retained : Retained (Counter.floor (raise w C)) (raise w K) := by
  have hw : 0 < w + 1 := add_pos_of_nonneg_of_pos m.width one_pos
  refine ⟨⟨_, m.one, (one_rpow _).symm⟩, ?_, ?_⟩
  · rintro x _ y _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    obtain ⟨z, p, l⟩ := m.join h k
    exact ⟨_, ⟨_, p, (mul_rpow (m.keeps h) (m.keeps k)).symm⟩, l⟩
  · rintro x _ ⟨a, h, rfl⟩
    refine le_antisymm (m.menu.floor_le ⟨_, m.upper h, rfl⟩) (m.menu.le_floor ?_)
    rintro _ ⟨b, k, rfl⟩
    exact rpow_le_rpow (m.keeps h) (m.lower h k) (inv_pos.mpr hw).le

structure RateCard (g : R → ℝ) : Prop where
  nn (x) : 0 ≤ g x
  mono : Monotone g
  zero : g 0 = 0
  one : g 1 = 1
  times (x y) : g (x*y) = g x * g y
  plus : ∃ B : ℝ, ∀ x y, g (x+y) ≤ B * max (g x) (g y)

theorem solve (z) {d : ℝ} (hd : 0 ≤ d)
    (hyp : ∀ n : ℕ, 0 < n → ∀ x a, K x a → ∀ b, C (z^n * x) b → d^n*a ≤ b) :
    ∃ g, RateCard g ∧ (∀ x a, C x a → g x ≤ a) ∧
      (∀ x a, K x a → g x = a) ∧ d ≤ g z := by
  have hw : 0 < w + 1 := add_pos_of_nonneg_of_pos m.width one_pos
  have hp := inv_pos.mpr hw
  obtain ⟨f, h, t, k, e⟩ := m.retained.separate m.menu.tariff m.cm
    z _ (rpow_nonneg hd (w + 1)⁻¹) (by
      rintro n p x _ ⟨a, h, rfl⟩
      apply m.menu.le_floor
      rintro _ ⟨b, k, rfl⟩
      have H := rpow_le_rpow (mul_nonneg (pow_nonneg hd n) (m.keeps h)) (hyp n p x a h b k) hp.le
      rwa [mul_rpow (pow_nonneg hd n) (m.keeps h), ← rpow_natCast_mul hd,
        mul_comm (n:ℝ), rpow_mul_natCast hd] at H)
  let g := fun x => f x ^ (w+1)
  have nn x : 0 ≤ g x := rpow_nonneg (h.tariff.nn x) _
  refine ⟨g, ⟨nn, fun _ _ l => rpow_le_rpow (h.tariff.nn _) (h.tariff.mono l) hw.le,
    ?_, ?_, ?_, ⟨_, fun x y => le_trans ?_ (soft_le hw.le (nn x) (nn y))⟩⟩, ?_, ?_, ?_⟩
  · simp only [g, h.tariff.zero, zero_rpow hw.ne']
  · simp only [g, h.tariff.one, one_rpow]
  · intro x y
    simp only [g, t, mul_rpow (h.tariff.nn x) (h.tariff.nn y)]
  · simp only [g, soft, ite_eq_right hw.ne', rpow_rpow_inv (h.tariff.nn _) hw.ne']
    exact rpow_le_rpow (h.tariff.nn _) (h.tariff.plus x y) hw.le
  · intro x a H
    rw [← rpow_inv_rpow (m.nn H) hw.ne']
    exact rpow_le_rpow (h.tariff.nn _) ((h.le x).trans (m.menu.floor_le ⟨_, H, rfl⟩)) hw.le
  · intro x a H
    simp only [g, k x _ ⟨_, H, rfl⟩, rpow_inv_rpow (m.keeps H) hw.ne']
  · rw [← rpow_inv_rpow hd hw.ne']
    exact rpow_le_rpow (rpow_nonneg hd _) e hw.le

theorem clear (z) {d : ℝ} (hd : 0 ≤ d)
    (hyp : ∀ n : ℕ, 0 < n → ∀ x a, K x a → ∀ b, C (z^n * x) b → d^n*a ≤ b) :
    ∃ g, RateCard g ∧ (∀ x a, C x a → g x ≤ a) ∧
      (∀ x a, K x a → g x = a) ∧ d ≤ g z ∧
      ∀ x y, Can C x y → g x ≤ g y := by
  have imp {x y : R} (h : x ≤ y) : Can C x y := by
    intro t a
    rw [mul_comm _ t, mul_comm x t]
    exact fun c => m.drop (m.cm t h) c
  have j := @join _ _ _ _ _ _ m
  let q : Preorder R := {
    le := Can C
    lt := fun x y => Can C x y ∧ ¬ Can C y x
    le_refl := fun _ _ _ => id
    le_trans := fun _ _ _ h k t a => (h t a) ∘ (k t a) }
  have r : @Market R _ q w C K := {
    m with
    cm := by
      intro x y u h t a
      dsimp only
      rw [mul_comm x u, mul_assoc, mul_comm x y, mul_assoc y]
      exact h _ _
    drop := fun {x y a} h => by simpa using h 1 a
    join := by
      intro x y a b h k
      obtain ⟨z,v,l⟩ := j h k
      exact ⟨_,v,imp l⟩ }
  obtain ⟨g,p,h,k,l⟩ := @solve R _ q _ _ _ r _ _ hd hyp
  obtain ⟨nn, mo, zz, oo, ti, pl⟩ := p
  change ∀ ⦃x y⦄, Can C x y → g x ≤ g y at mo
  clear r q
  exact ⟨g, ⟨nn, fun _ _ t => mo (imp t), zz, oo, ti, pl⟩, h, k, l, fun _ _ t => mo t⟩

end Market

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
