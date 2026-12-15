module

public import OAI.NumberTheory.Beal.Mordell.Equations
import OAI.NumberTheory.Beal.Mordell.Axis
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Cubic enumeration key

We encode the necessary coefficient bounds as conditions on a mixed-radix key.
Each of its four digits depends only on the corresponding prefix of coefficients,
and is monotone in the current coefficient. This makes it easy to chunk a proof by
key interval, cutting each coefficient loop to just the necessary range.

The subtle digit is the last one, bounding `d` implicitly. The raw expression
for `4 disc` is quadratic in `d`, but normality forces `g ≥ 0`, i.e. we're in the
increasing part.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Beal.Mordell

namespace Enumeration

def limitB (a : ℤ) := if a = 0 then 14 else a
def digitB (a b : ℤ) := if a = 0 then b - 1 else b

def limitC (a b : ℤ) := if a = 0 then 2 * b else 445
def digitC (a b c : ℤ) := if a = 0 then c else 222 - (b ^ 2 - a * c)

def twiceB (a b c d : ℤ) := b * c - a * d
def raw (a b c d : ℤ) := twiceB a b c d ^ 2 - 4 * (b ^ 2 - a * c) * (c ^ 2 - b * d)
def slope (a b c d : ℤ) := 2 * b * (b ^ 2 - a * c) - a * twiceB a b c d

def offset (a b : ℤ) :=
  if a = 0 then min 148676 (816 * b ^ 2) else 148676

def limitD (a b : ℤ) := 2 * offset a b + 1

def digitD (a b c d : ℤ) :=
  if slope a b c d < 0 then -1 else max (-1) (offset a b + raw a b c d)

def suffixD (f : Cubic ℤ) := 4 * f.disc + offset f.a f.b
def suffixC (f : Cubic ℤ) := 300000 * digitC f.a f.b f.c + suffixD f
def suffixB (f : Cubic ℤ) := 150000000 * digitB f.a f.b + suffixC f
def key (f : Cubic ℤ) := 3750000000 * f.a + suffixB f

structure Step (weight limit : ℤ) (digit : ℤ → ℤ) (x s t : ℤ) : Prop where
  split : s = weight * digit x + t
  legal : 0 ≤ digit x ∧ digit x < limit
  tail : 0 ≤ t ∧ t < weight
  mono : Monotone digit

private theorem monoD (a b c : ℤ) : Monotone (digitD a b c) := by
  intro d e h
  have hs : slope a b c e - slope a b c d = (e - d) * a ^ 2 := by unfold slope twiceB; grobner
  have ht : slope a b c d ≤ slope a b c e := sub_nonneg.mp
    (hs.symm ▸ mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  have hr : raw a b c e - raw a b c d = (e - d) * (slope a b c d + slope a b c e) := by
    unfold raw slope twiceB
    grobner
  unfold digitD
  split
  · split
    · exact le_rfl
    · exact le_max_left ..
  · rw [ite_eq_right (by omega)]
    have : raw a b c d ≤ raw a b c e :=
      sub_nonneg.mp (hr.symm ▸ mul_nonneg (by omega) (by omega))
    omega

end Enumeration

open Enumeration

theorem Case.steps {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ} (h : Case f m t) :
    Step 3750000000 25 id f.a (key f) (suffixB f) ∧
    Step 150000000 (limitB f.a) (digitB f.a) f.b (suffixB f) (suffixC f) ∧
    Step 300000 (limitC f.a f.b) (digitC f.a f.b) f.c (suffixC f) (suffixD f) ∧
    Step 1 (limitD f.a f.b) (digitD f.a f.b f.c) f.d (suffixD f) 0 := by
  have hz : |f.disc| < 37170 := by
    by_contra! hn
    apply h.small.not_gt
    calc
      _ < (37170:ℤ) ^ 11 := by decide
      _ ≤ |f.disc| ^ 11 := pow_le_pow_left₀ (by decide) hn _
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by have := h.five; omega)
  have ha : f.a < 25 := by
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 4
    have := h.normal.shortF
    omega
  have hA : |f.A| < 223 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by decide) hn 2
    rw [sq_abs] at hsq
    have := h.normal.shortH
    omega
  rw [abs_lt] at hA hz
  have hb : f.a = 0 → f.b < 15 := by
    intro he
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 2
    rw [Cubic.A, he, zero_mul] at hA
    omega
  have shear := h.normal.shear
  have ha0 : 0 ≤ f.a := by omega
  have db : 0 ≤ digitB f.a f.b ∧ digitB f.a f.b < limitB f.a ∧ limitB f.a ≤ 24 := by
    unfold digitB limitB
    split <;> omega
  have dc : 0 ≤ digitC f.a f.b f.c ∧ digitC f.a f.b f.c < limitC f.a f.b ∧
      limitC f.a f.b ≤ 445 := by
    unfold digitC limitC
    unfold Cubic.A at hA
    split <;> omega
  have d : (0 ≤ suffixD f ∧ suffixD f < limitD f.a f.b) ∧ suffixD f < 297353 := by
    unfold suffixD limitD offset
    split
    · have := abs_le.mp (h.axis (by assumption))
      omega
    · omega
  refine ⟨⟨rfl, ⟨ha0, ha⟩, by unfold suffixB suffixC; omega, monotone_id⟩,
    ⟨rfl, ⟨db.1, db.2.1⟩, by unfold suffixC; omega, ?_⟩,
    ⟨rfl, ⟨dc.1, dc.2.1⟩, by omega, ?_⟩, ?_⟩
  · intro x y hxy
    unfold digitB
    split <;> omega
  · intro x y hxy
    have := mul_le_mul_of_nonneg_left hxy ha0
    unfold digitC
    split <;> omega
  · have eq : digitD f.a f.b f.c f.d = suffixD f := by
      have hv := h.valid
      unfold Cubic.Valid at hv
      have hg : slope f.a f.b f.c f.d = 2 * f.g := by
        unfold slope twiceB Cubic.g Cubic.A
        grobner
      have hd : raw f.a f.b f.c f.d = 4 * f.disc := by
        unfold raw twiceB Cubic.disc Cubic.A Cubic.C
        grobner
      have := h.normal.ga
      unfold digitD
      unfold suffixD at d ⊢
      split <;> omega
    exact ⟨by omega, by omega, by decide, monoD ..⟩

theorem Enumeration.Step.clip {w limit : ℤ} {digit : ℤ → ℤ} {x s t : ℤ}
    (hs : Step w limit digit x s t)
    {lo hi a b : ℤ} (inside : lo ≤ s ∧ s < hi)
    (left : digit a < 0 ∨ w * digit a + w ≤ lo)
    (right : limit ≤ digit b ∨ hi ≤ w * digit b) :
    (a < x ∧ x < b) ∧ (lo - w * digit x ≤ t ∧ t < hi - w * digit x) := by
  obtain ⟨he, hx, ht, hm⟩ := hs
  have hw : 0 ≤ w := by omega
  refine ⟨⟨?_, ?_⟩, by omega⟩
  · by_contra! hn
    have hd := hm hn
    have := mul_le_mul_of_nonneg_left hd hw
    omega
  · by_contra! hn
    have hd := hm hn
    have := mul_le_mul_of_nonneg_left hd hw
    omega

def Chunk (l r : ℕ) : Prop :=
  ∀ {f m t}, Case f m t → l ≤ key f ∧ key f < r → False

theorem Chunk.join {l mid r : ℕ} (hl : Chunk l mid) (hr : Chunk mid r) :
    Chunk l r := by
  intro f m t h inside
  rcases lt_or_ge (key f) mid with lt | ge
  · exact hl h ⟨inside.1, lt⟩
  · exact hr h ⟨ge, inside.2⟩

theorem Chunk.all (hc : Chunk 0 93750000000) : Exclusion := by
  intro f m t h
  apply hc h
  obtain ⟨he, hx, ht, _⟩ := h.steps.1
  omega

end OAI.NumberTheory.Beal.Mordell
