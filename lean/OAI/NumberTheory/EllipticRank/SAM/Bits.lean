module
public import OAI.NumberTheory.EllipticRank.SAM.Deck
public import OAI.NumberTheory.EllipticRank.SAM.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

open scoped Clock
variable {I J : Obj.{0}} {n m : ℕˢ}

/-- Exactly b bits. -/
def Bits (I : Obj.{0}) (b : ℕˢ) := hcard I = 2^b

namespace Bits

theorem finite (x : Bits I n) : HFinite I := by
  unfold Bits at x
  standardize with x
  by_contra f
  have : Infinite I := not_finite_iff_infinite.mp f
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) (x.symm.trans (Nat.card_eq_zero_of_infinite))

theorem ne (x : Bits I n) : Nonempty I := by
  have := x.finite
  unfold Bits at x
  standardize with x this
  by_contra! h; simp at x
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) x.symm

theorem prod (x : Bits I n) (y : Bits J m) : Bits (I ×ᵢ J) (n+m) := by
  unfold Bits at *
  standardize with x y; rw [Nat.card_prod,x,y,pow_add]

theorem deck (x : Bits I n) (m : ℕˢ) : Bits (Deck m I) (n*m) := by
  unfold Bits at *; standardize with x; rw [Nat.card_fun,Nat.card_fin,x,pow_mul]

theorem bit : Bits Bit 1 := by unfold Bits; standardize; simp

theorem fin (n : ℕˢ) : Bits (HFin (2^n)) n := hcard_hFin _

theorem onto (x : Bits I n) (y : Bits J m) (le : m ≤ n) :
    ∃ g : I ⟶ᵢ J, Balanced g := by
  have a := x.finite; have b := y.finite
  unfold Bits at *
  standardize with x y a b le
  apply Std.Balanced.of_dvd
  rw [x,y]; exact pow_dvd_pow _ le

end Bits

/-- Dyadic, with O(R) bits. -/
def Budget (I : Obj.{0}) (R : ℝˢ) := ∃ n : ℕˢ, Bits I n ∧ (n:ℝˢ) ≼ R

variable {R S : ℝˢ}

namespace Budget

theorem finite (x : Budget I R) : HFinite I :=
  let ⟨_,h,_⟩ := x; h.finite

theorem ne (x : Budget I R) : Nonempty I :=
  let ⟨_,h,_⟩ := x; h.ne

theorem test (x : Budget I R) (c : Clock G) (h : R ≼ (c.q : ℝˢ)^10) : Testable I := by
  have := x.finite
  obtain ⟨n,b,u⟩ := x
  exact c.testable (n:=n) b.le (by trop)

theorem mono (x : Budget I R) (h : R ≼ S) : Budget I S := by
  obtain ⟨_,b,u⟩ := x; exact ⟨_,b,by trop⟩

theorem prod (x : Budget I R) (y : Budget J R) : Budget (I ×ᵢ J) R := by
  obtain ⟨_,b,u⟩ := x; obtain ⟨_,c,v⟩ := y
  exact ⟨_,b.prod c,by rw [hnatCast_add]; trop⟩

theorem deck (x : Budget I R) (h : R * m ≼ S) : Budget (Deck m I) S := by
  obtain ⟨_,b,u⟩ := x
  exact ⟨_,b.deck _,by rw [hnatCast_mul]; trop⟩

theorem bit (h : 1 ≼ R) : Budget Bit R :=
  ⟨_,Bits.bit,by xrtrop +cash⟩

end Budget

variable {c : Clock G}
abbrev Slim (c : Clock G) (I : Obj.{0}) := Budget I ((c.q : ℝˢ)^4)
abbrev Tiny (c : Clock G) (I : Obj.{0}) := Budget I (c.q : ℝˢ)

theorem slim_of (x : Budget I R) (h : R ≼ (c.q:ℝˢ)^4) : Slim c I := x.mono h

theorem Tiny.slim (x : Tiny c I) : Slim c I := x.mono (by trop)

theorem Slim.testable (x : Slim c I) : Testable I := x.test c (by trop)
theorem Tiny.testable (x : Tiny c I) : Testable I := x.test c (by trop)

theorem deck_test (x : Slim c I) (h : (n : ℝˢ) ≼ (c.q : ℝˢ)^6) :
    Testable (Deck n I) :=
  (x.deck (S := (c.q : ℝˢ)^10) (by trop)).test c (by trop)

theorem tiny_of_poly (x : ∃ n, Bits I n) (y : (hcard I:ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1) :
    Tiny c I := by
  obtain ⟨n,e⟩ := x
  refine ⟨n,e,?_⟩
  rw [e] at y
  by_contra h
  have hn : 1 ≺ (n:ℝˢ) := by trop
  trop only [y,h,hn,two_fast n hn]

variable (c)
theorem tiny_bit : Tiny c Bit := Budget.bit (by trop)
theorem tiny_q : Tiny c (HFin c.q) := ⟨_,Bits.fin _,by trop⟩
theorem tiny_N : Tiny c (HFin c.N) := ⟨_,Bits.fin _,by xrtrop +cash⟩

end OAI.NumberTheory.EllipticRank.SAM
