module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Linearity of hub axioms

Linearity under limits, amplification and binary sums all in one.
The Cut relation need not be closed under lattice operations; this avoids
proving closure under tightness here. We just need transfer of sup equations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Price

variable {I : Type} {R : I → Arith} {S : Arith}

abbrev meetLen {F} (A : Palette S F) (X : S.Bundle) (v : FinPlace F)
    (a b : ℝ) (x y : X.Cut) :=
  (A.place v).len (A.sp v a b X x ⊓ A.sp v a b X y).obj

structure TwoBounds (l : Filter I) (r : I → ℝ) (s : ℝ)
    (m : I → ℝ) (n : ℝ) : Prop where
  lo (c : ℝ) : (∀ᶠ i in l, r i * c ≤ m i) → s*c ≤ n
  hi (c : ℝ) : (∀ᶠ i in l, m i ≤ r i * c) → n ≤ s*c

structure Lane (l : Filter I) (r : I → ℝ) (s : ℝ)
    (A : ∀ i, Palettes (R i)) (B : Palettes S) (L : Set GField)
    (X : ∀ i, (R i).Bundle) (Y : S.Bundle) where
  Cut : (∀ i, (X i).Cut) → Y.Cut → Prop
  eq {x y z u} : Cut x y → Cut z u → (∀ᶠ i in l, x i = z i) → y = u
  sup {x y x₁ x₂ y₁ y₂} : Cut x y → Cut x₁ y₁ → Cut x₂ y₂ →
    (∀ᶠ i in l, x i = x₁ i ⊔ x₂ i) → y = y₁ ⊔ y₂
  rank {x y} {c : ℝ} : Cut x y →
    (∀ᶠ i in l, (R i).rank (x i).obj = r i * c) → S.rank y.obj = s*c
  lower {x y} (c : ℝ) : Cut x y →
    (∀ᶠ i in l, ((r i * c : ℝ) : EReal) ≤ (X i).d (x i)) → ((s*c : ℝ) : EReal) ≤ Y.d y
  meet {x y z u F} : Cut x y → Cut z u → F ∈ L → ∀ v a b,
    TwoBounds l r s (fun i => meetLen (A i F) (X i) v a b (x i) (z i))
      (meetLen (B F) Y v a b y u)
  sp {x y z u F} : Cut x y → Cut z u → F ∈ L → ∀ v a b,
    (∀ᶠ i in l, (A i F).sp v a b (X i) (x i) ≤ (A i F).sp v a b (X i) (z i)) →
    (B F).sp v a b Y y ≤ (B F).sp v a b Y u

namespace TwoBounds

variable {l : Filter I} {r : I → ℝ} {s : ℝ}
variable {F : GField} {L : ℝ} {c : ℤ → F.G → F.G → ℝ} {ok : Profile F.G → Prop}
  {m : I → ℝ → Profile F.G → Profile F.G → ℝ}
  {n : ℝ → Profile F.G → Profile F.G → ℝ}
  (h : ∀ H a b, TwoBounds l r s (fun i => m i H a b) (n H a b))

include h

theorem boundTest {a b B} (k : ∀ᶠ i in l, BoundTest (r i) ok (m i) a b B) :
    BoundTest s ok n a b B := by
  intro f hf ho H hH
  have e (t : ℝ) : H * (t * f.mass) + t * B = t * (H * f.mass + B) := by ring
  rw [e]
  apply (h ..).hi
  exact k.mono fun i hi => (hi f hf ho H hH).trans_eq (e _)

theorem matchTest {a b d} (k : ∀ᶠ i in l, MatchTest (r i) ok (m i) a b d) :
    MatchTest s ok n a b d := by
  intro f hf ha hb H hH hd
  rw [mul_left_comm]
  apply (h ..).lo
  exact k.mono fun i hi => by rw [mul_left_comm]; exact hi f hf ha hb H hH hd

theorem pair (k : ∀ᶠ i in l, PairApex (r i) L c ok (m i)) :
    PairApex s L c ok n where
  aligned x y g f j a b h₁ h₂ h₃ h₄ h₅ := boundTest h <|
    k.mono fun _ hi => hi.aligned x y g f j a b h₁ h₂ h₃ h₄ h₅
  separated x y z w g f a b p q t u v H K := boundTest h <|
    k.mono fun _ hi => hi.separated x y z w g f a b p q t u v H K
  depth x y g f j a b h₁ h₂ h₃ h₄ h₅ := matchTest h <|
    k.mono fun _ hi => hi.depth x y g f j a b h₁ h₂ h₃ h₄ h₅

theorem blocks (e : ∀ᶠ i in l, BlocksMatch (r i) L c ok (m i)) :
    BlocksMatch s L c ok n :=
  fun T x y A B j a b k p q t u v ha hb hw => matchTest h <|
    e.mono fun _ hi => hi T x y A B j a b k p q t u v ha hb hw

end TwoBounds

namespace Lane

variable {l : Filter I} {r : I → ℝ} {s w : ℝ}
  {A : ∀ i, Palettes (R i)} {B : Palettes S} {L : Set GField}
  {X : ∀ i, (R i).Bundle} {Y : S.Bundle}

lemma clear (d : Lane l r s A B L X Y)
    {x y} (hc : d.Cut x y) (hn : Y.Neutral)
    (h : ∀ᶠ i in l, (X i).Clear (x i)) : Y.Clear y := by
  apply le_antisymm (hn.nonpos y)
  simpa using d.lower 0 hc (h.mono fun i hi => by simp; exact ge_of_eq hi)

lemma cheap (d : Lane l r s A B L X Y)
    {F} {P : ∀ i, Profile F.G → (X i).Cut} {Q}
    (hc : ∀ f, d.Cut (fun i => P i f) (Q f))
    (h : ∀ᶠ i in l, Cheap F (X i) (r i) w (P i)) : Cheap F Y s w Q := by
  intro ℓ h₁ h₂ z c g h₃ h₄ f
  rw [EReal.neg_le, ← EReal.coe_neg, mul_assoc, ← mul_neg]
  apply d.lower _ (hc f)
  filter_upwards [h] with i hi
  rw [mul_neg, ← mul_assoc, EReal.coe_neg, ← EReal.neg_le]
  exact hi ℓ h₁ h₂ z c g h₃ h₄

theorem active (d : Lane l r s A B L X Y)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (hn : Y.Neutral) (hr : Y.rank = s*w)
    {F} (hF : F ∈ L) {P : ∀ i, Profile F.G → (X i).Cut} {Q}
    (hc : ∀ f, d.Cut (fun i => P i f) (Q f))
    (h : ∀ᶠ i in l, IsActive (A i F) (X i) (r i) w (P i)) : IsActive (B F) Y s w Q :=
  have hb v H a b : TwoBounds l r s (fun i => crossLen (A i F) (X i) (P i) v H a b)
      (crossLen (B F) Y Q v H a b) :=
    d.meet (hc a) (hc b) hF v 0 H
  { neutral := hn
    rank := hr
    mult_nonneg := hs
    width_nonneg := hw
    slot_rank f := d.rank (hc f) (h.mono fun _ hi => hi.slot_rank f)
    slot_sup f g := d.sup (hc _) (hc f) (hc g) (h.mono fun _ hi => hi.slot_sup f g)
    cheap := d.cheap hc (h.mono fun _ hi => hi.cheap)
    apex v := TwoBounds.pair (hb v) (h.mono fun _ hi => hi.apex v)
    blocks v := TwoBounds.blocks (hb v) (h.mono fun _ hi => hi.blocks v) }

theorem works [l.NeBot] {x : ∀ i, Hub (R i)} {y : Hub S} {K : I → Set GField}
    (d : Lane l r s A B L (fun i => (x i).X) y.X)
    (h : ∀ᶠ i in l, (x i).Works (A i) (K i) (r i) w)
    (hf : ∀ {F}, F ∈ L → ∀ᶠ i in l, F ∈ K i) (hb : ⊥ ∈ L)
    (hs : 0 ≤ s) (hn : y.X.Neutral) (hr : y.X.rank = s*w)
    (hL : ∀ {j}, 0 ≤ j → d.Cut (fun i => (x i).L j) (y.L j))
    (hc : ∀ {F}, F ∈ L → ∀ f, d.Cut (fun i => (x i).slot F f) (y.slot F f)) :
    y.Works B L s w :=
  have hw : 0 ≤ w := h.exists.choose_spec.width_nonneg
  { mult_nonneg := hs
    width_nonneg := hw
    neutral := hn
    rank := hr
    clear hj := d.clear (hL hj) hn (h.mono fun _ hi => hi.clear hj)
    rank_L hj := d.rank (hL hj) (h.mono fun _ hi => hi.rank_L hj)
    sup hj hk := d.sup (hL (le_sup_of_le_left hj)) (hL hj) (hL hk) <|
      h.mono fun _ hi => hi.sup hj hk
    active hF := d.active hs hw hn hr hF (hc hF) <|
      (h.and (hf hF)).mono fun _ hi => hi.1.active hi.2
    refine hF hG k f := d.eq (hc hG _) (hc hF f) <|
      (h.and ((hf hF).and (hf hG))).mono fun _ hi => hi.1.refine hi.2.1 hi.2.2 k f
    increment {p D t a b} h₁ h₂ h₃ h₄ :=
      have ht := ((mul_pos D.pos (logPrime_pos p)).trans h₁).le
      have hj : (0 : Ix) ≤ Finsupp.single p t := Finsupp.single_nonneg.mpr ht
      d.sp (hc hb D.profile) (hL hj) hb (botPrime p) a b
        (h.mono fun _ hi => hi.increment h₁ h₂ h₃ h₄) }

end Lane

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
