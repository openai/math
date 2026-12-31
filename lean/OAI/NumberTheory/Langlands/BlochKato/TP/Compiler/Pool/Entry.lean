module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paying for a letter

Power formulas by the funded wallet; direct formulas by putting one
symbol per piece.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
open Stock Spec

variable {ι R A T : Type} [CommRing R] [Ring A] {C : ℕ} {D δ : ℝ}

section power
variable (p : Pool R) (g : Speed) (S : Site ι R A g.N)

/-- A code paying for a high power of a letter. -/
structure Powered (b : Box ι) (x : R) (f : p.Code ι) : Prop where
  fine : p.Fine g.N f (g.power • b) (g.power*g.tick) 0
  reads : p.Reads S f (x^g.power)

/-- The wallet of representable actors. -/
def purse : Purse ι R where
  has x c := ∃ f, p.Fine g.N f c.1 c.2.1 0 ∧ p.Reads S f x
  zero _ := ⟨_,p.fine_zero _ _ _ _,p.reads_zero _⟩
  one := ⟨_,p.fine_one _,p.reads_one _⟩
  add := by
    rintro _ _ _ ⟨_,hf,hx⟩ ⟨_,hk,hy⟩; exact ⟨_,hf.add hk,hx.add hy⟩
  mul := by
    rintro _ _ _ _ ⟨_,hf,hx⟩ ⟨_,hk,hy⟩; exact ⟨_,hf.mul hk,hx.mul hy⟩
  mono := by
    rintro _ _ _ ⟨_,hf,hx⟩ h; exact ⟨_,hf.mono h.1 h.2.1 le_rfl,hx⟩

variable {p g S}

lemma free_purse {G : Finset R} (h : G ⊆ p.1) :
    free g S.toReactor G ≤ p.purse g S :=
  fun _ _ hx => hx _ (fun z => ⟨_,p.fine_zp _ z,p.reads_zp _ _⟩)
    (fun _ hy => ⟨_,p.fine_driver _ (h hy),p.reads_symbol _ (driver (h hy))⟩)

lemma can_power (guard : Guard g C D δ) {x : R} {b : Box ι}
    (hx : Funded g S.toReactor x b) :
    Can (Tiny g S) (chips g C) (fun p => ∃ f, p.Powered g S b x f) := by
  obtain ⟨G,hc,sm,h⟩ := hx.powers
  refine (Can.drivers (fun y hy => tiny_paid guard (sm y hy))
    (hc.trans (chips_drive _ C)) (chips_nonneg _ _).2).imp ?_
  intro p hp
  obtain ⟨_,hx⟩ := h g.power
  obtain ⟨_,hf,hr⟩ := free_purse hp hx
  exact ⟨_,hf.mono le_rfl guard.rate le_rfl,hr⟩

lemma Powered.valid {u : T → R} {F : T → p.Code ι} {B : T → Box ι} {t : T}
    (h : p.Powered g S (B t) (u t) (F t)) (guard : Guard g C D δ) (hb : B t ≤ pad (C/4)) :
    (p.script S u F).FormulaValid B C g.tick g.N δ t g.power := by
  refine formula guard g.power_pos hb (h.fine.mono ?_ le_rfl le_rfl) h.reads
  exact nsmul_le_nsmul_right
    (le_add_of_nonneg_right (pad_nonneg (div_nonneg guard.tol g.N_pos'.le))) _

end power

section direct

variable {g : Speed}

/-- The geometry of a stencil, uniformly in the price of its letter. -/
structure Trim (g : Speed) (S : Site ι R A g.N) (C : ℕ) (D : ℝ)
    (s : Stencil ι R) : Prop where
  piece (z) : S.shift (s z) (post g.N z + pad (D/g.N))
  half : s.Bounded (C*g.N/2)

variable {S : Site ι R A g.N} {b : Box ι} {s : Stencil ι R}

lemma trim (guard : Guard g C D δ) (hb : b ≤ pad (C/4)) (h : s.Fits S.shift g.N D b) :
    Trim g S C D s := by
  have small : (C:ℝ)/4*g.N+D ≤ C*g.N/2 := by
    have k := (div_le_iff₀ g.N_pos').mp guard.narrow
    linarith only [k,mul_le_mul_of_nonneg_right
      (show (4:ℝ) ≤ C by linarith only [guard.big]) g.N_pos'.le]
  exact ⟨h.piece,fun z hz i => (h.bounded g.N_pos hb z hz i).trans small⟩

lemma Trim.bound (h : Trim g S C D s) : s.Bounded (C*g.N) :=
  fun z hz i => (h.half z hz i).trans (half_le_self (by positivity))

variable (p : Pool R) {N : ℕ}

/-- De-anchor an actor. -/
def raw (S : Site ι R A N) (z) (x) := S.move (-z) * x

lemma raw_move (S : Site ι R A N) (z x) : S.move z * raw S z x = x := by
  rw [raw,← mul_assoc,S.move_neg,one_mul]

lemma raw_mul (S : Site ι R A N) (z z' x y) :
    raw S z x * raw S z' y = raw S (z+z') (x*y) := by
  rw [raw,raw,raw,neg_add,S.move_add,mul_mul_mul_comm]

/-- The piece atoms are available (as drivers if thin). -/
structure Has (S : Site ι R A N) (s : Stencil ι R) : Prop where
  actor : ∀ z ∈ s.support, raw S z (s z) ∈ p.actors
  thin : s.Thin → ∀ z ∈ s.support, raw S z (s z) ∈ p.1

lemma can_direct (guard : Guard g C D δ) (ht : Trim g S C D s) (hn : s.Narrow) :
    Can (Tiny g S) (chips g C) (fun p => p.Has S s) := by
  classical
  let G := s.support.image fun z => raw S z (s z)
  have mem z (hz : z ∈ s.support) : raw S z (s z) ∈ G := Finset.mem_image_of_mem _ hz
  have ok : ∀ x ∈ G, Tiny g S x := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    apply tiny_piece guard
    simpa only [raw,post_neg,neg_add_cancel_left] using
      S.laws.mul (S.move_shift (-z)) (ht.piece z)
  have card : (G.card:ℝ) ≤ s.support.card := Nat.cast_le.mpr Finset.card_image_le
  by_cases h : s.Thin
  · have c := (card.trans (h.card ht.bound (by positivity))).trans (chips_line ..)
    exact (Can.drivers ok c (chips_nonneg _ _).2).imp fun _ hp =>
      ⟨fun z hz => driver (hp (mem z hz)), fun _ z hz => hp (mem z hz)⟩
  · exact (Can.passengers ok (card.trans (hn.card ht.bound (by positivity))) (chips_nonneg _ _).1).imp
      fun _ hp => ⟨fun z hz => hp (mem z hz), fun hh => (h hh).elim⟩

def direct (S : Site ι R A N) (s : Stencil ι R) : p.Code ι :=
  ∑ z ∈ s.support, p.zp z * p.symbol (raw S z (s z))

variable {p}

lemma Has.reads {S : Site ι R A N} (h : p.Has S s) :
    p.Reads S (p.direct S s) s.total := by
  refine reads_sum (fun z hz => ?_)
  simpa only [raw_move] using (p.reads_zp S z).mul (p.reads_symbol S (h.actor z hz))

lemma Has.fine (h : p.Has S s) (hfit : s.Fits S.shift g.N D b) {m : ℕ}
    (hm : 1 ≤ m ∨ s.Thin) :
    p.Fine g.N (p.direct S s) (b + pad (D/g.N)) 1 m := by
  refine fine_sum (fun z hz => ?_)
  have hb : post g.N z + 0 ≤ b + pad (D/g.N) := by
    rw [add_zero]
    exact hfit.price z (Finsupp.mem_support_iff.mp hz)
  rcases hm with hm | ht
  · exact ((p.fine_zp _ _).mul (p.fine_symbol _ _)).mono hb (zero_add _).le hm
  · exact ((p.fine_zp _ _).mul (p.fine_driver _ (h.thin ht z hz))).mono hb
      (zero_add _).le m.zero_le

lemma Has.valid {u : T → R} {F : T → p.Code ι} {B : T → Box ι} {t : T}
    (h : p.Has S s) (guard : Guard g C D δ) (hb : B t ≤ pad (C/4))
    (hf : s.Fits S.shift g.N D (B t)) (he : u t = s.total) (hF : F t = p.direct S s) :
    (p.script S u F).FormulaValid B C C g.N δ t 1 := by
  refine formula (m := 1) guard zero_lt_one hb ?_ ?_
  · rw [one_nsmul,Nat.cast_one,one_mul,hF]
    exact (h.fine hf (.inl le_rfl)).mono le_rfl (Nat.one_le_cast.mpr guard.one) le_rfl
  · rw [pow_one,he,hF]
    exact h.reads

end direct
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
