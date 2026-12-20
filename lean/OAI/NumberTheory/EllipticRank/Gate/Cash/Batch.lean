module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Tensor
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Pad
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Competition

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

open _root_.OAI.NumberTheory.EllipticRank.Inv Spectrum

namespace Pile

/-- Origins allowed for mask piles. -/
inductive Origin {t : Theater} {r : Shard} :
    {a : Shape (t.g r)} → Pile t r a → Prop
  | full {a} (x : Pile t r a) (h : x.e = a.vol) : Origin x
  | tag {A : t.Item} (p : A.Entry r) (hA : A.Initial) (h : p.Top) : Origin p.x

lemma Origin.copy [WAPI] {a : Shape (t.g r)} {x : Pile t r a}
    (h : x.Origin) (C : t.Rolling) (u : Shard.Lift r s) : (x.copy u).Origin := by
  cases h with
  | full x h => exact .full _ ((x.copy_e u).trans h)
  | tag p hA h => exact .tag (p.copy C u) hA (p.copy_top h C u)

end Pile

/-- Scope for admissible bills. -/
structure Bill.Scope (b : Bill t r R) (size : ℝ) : Prop where
  src : b.src.vol ≤ size
  len : Fintype.card b.I ≤ size
  dst (i) : (b.dst i).vol ≤ size
  fog (j) : (b.fog j).vol ≤ t.I.M
  origin (j) : (b.pile j).Origin

lemma Bill.Scope.lift [WAPI] {b : Bill t r R} {size} (h : b.Scope size)
    (C : t.Rolling) (u : Shard.Lift r s) : (b.lift u).Scope size :=
  ⟨h.src,h.len,h.dst,h.fog,fun j => (h.origin j).copy C u⟩

lemma Bill.Scope.mono {b : Bill t r R} {x y} (h : b.Scope x) (e : x ≤ y) :
    b.Scope y :=
  ⟨h.src.trans e,h.len.trans e,fun i => (h.dst i).trans e,h.fog,h.origin⟩

/-- Physical input for ordinary-cash tensorization. From House via
the hinge (Gate/Run.lean). -/
def Theater.Social (t : Theater) : Prop :=
  ∀ {r : Shard} {R : Roll} (b : Bill t r R), b.Scope (t.I.H^2) →
    ∀ x, b.receipt.Near x → x.Flat

namespace Supplier

variable {D : Catalog.{0,0} (t.g r)} (m : Supplier t r D)

lemma scope_many {J : Type} [Fintype J] (d : J → Coupon D R)
    (len : Fintype.card J ≤ t.I.H)
    (h : ∀ j, (m.bill (d j)).Scope t.I.M) :
    (m.bill (Coupon.pi d)).Scope (t.I.H^2) := by
  have M : Fintype.card J * (t.I.M:ℝ) ≤ t.I.H^2 := by gpay t [len]
  have sum (f : J → ℝ) (hf : ∀ j, f j ≤ t.I.M) : ∑ j, f j ≤ t.I.H^2 := by
    apply (Finset.sum_le_sum (fun j _ => hf j)).trans
    simpa using M
  refine ⟨?_, ?_, fun i => ?_, fun j => (h j.1).fog j.2, fun j => (h j.1).origin j.2⟩
  · change (Shape.pi (fun j => (m.bill (d j)).src)).vol ≤ _
    rw [Shape.vol_pi,finsum_eq_sum_of_fintype]
    exact sum _ (fun j => (h j).src)
  · change (Fintype.card (Σ j, (m.bill (d j)).I) : ℝ) ≤ _
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact sum _ (fun j => (h j).len)
  · change (Shape.pi (fun j => (m.bill (d j)).dst i)).vol ≤ _
    rw [Shape.vol_pi,finsum_eq_sum_of_fintype]
    exact sum _ (fun j => (h j).dst i)

def serves (q : Receipt t r R) : Prop :=
  ∃ d, (m.bill d).Scope t.I.M ∧ q = m.invoice d

variable [WAPI] (C : t.Rolling) (h : t.Social)
include C h

def Secure (q : Receipt t r R) : Prop := ∀ x, q.Near x → x.Flat

lemma secure (b : Bill t r R) (w : b.Scope (t.I.H^2)) (u : Shard.Lift r s) :
    Secure (b.receipt.lift u) := by
  intro x n
  have e := b.near_lift u C x n
  exact h _ (w.lift C u) _ e

omit C h [WAPI] in
private lemma sizeH (t : Theater) : (t.I.M : ℝ) ≤ t.I.H := by gpay t

lemma series : Receipt.Series (m.serves (R := R)) where
  basic _ := by
    rintro ⟨d,v,rfl⟩
    exact v.src.trans (sizeH t)
  flat q len good _ u := by
    choose d v e using good
    change Secure (Receipt.pi (fun j => (q j).lift u))
    have l : Receipt.pi q = (m.bill (Coupon.pi d)).receipt :=
      (congrArg Receipt.pi (funext e)).trans (m.invoice_pi d).symm
    rewrite [← Receipt.pi_lift q u, l]
    exact secure C h _ (m.scope_many d len v) u

/-- Within scope and posted score covers award. -/
def honors (d : Coupon D R) : Prop :=
  (m.bill d).Scope t.I.M ∧ (m.invoice d).award ≤ d.S

/-- Aggregate upper bound, using invoice composition and
tensorization. -/
lemma ledger {J : Type} [Fintype J] (d : J → Coupon D R)
    (len : Fintype.card J ≤ t.I.H) (good : ∀ j, m.honors (d j)) :
    ∀ x, (m.invoice (Coupon.pi d)).score x ≤
      (Coupon.pi d).S + ∑ j, t.I.fee (d j).src.vol := by
  rw [invoice_pi]
  intro x
  apply ((m.series C h).tensor C _ len (fun j => ⟨d j,(good j).1,rfl⟩) x).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add_left (Finset.sum_le_sum (fun j _ => (good j).2)) _

end Supplier

namespace Bill.Scope
variable {b : Bill t r R} (H : b.Scope t.I.M) (C : t.Rolling)
include H C

private lemma nil_toll : b.receipt.toll (Pile.nil ..) ≤ (t.I.M:ℝ)^2 := by
  unfold Receipt.toll
  have h : b.haze.ent / t.E r ≤ (t.I.M:ℝ)^2 := by
    rw [haze_entropy]
    apply (Finset.sum_le_sum (fun j _ => (C.cap _).trans (H.fog j))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right H.len (by positivity)
  calc
    _ ≤ 𝔼 _ : R.Ω, b.haze.ent / t.E r := by
      refine Finset.expect_le_expect fun i _ => ?_
      rw [Receipt.ask,Receipt.ray,Pile.nil_pile,Deck.zero_map,add_zero]
      exact div_le_div_of_nonneg_right (Deck.ent_map_le b.haze (b.spray i)) (t.E_pos r).le
    _ ≤ _ := by simpa using h

lemma price_bound : |b.receipt.award| ≤ (t.I.M:ℝ)^3 := by
  have lo := b.receipt.score_award C (H.src.trans (by gpay t)) (Pile.nil ..)
  rw [Receipt.score,Pile.nil_ht,Pile.nil_e] at lo
  apply abs_le.mpr
  constructor
  · have w : 2*t.I.L * b.receipt.toll (Pile.nil ..) + t.I.dust^5 ≤ (t.I.M:ℝ)^3 := by
      gpay t [H.nil_toll C,b.receipt.toll_nn (Pile.nil ..)]
    linarith only [w,lo]
  · apply (b.receipt.award_upper C).trans
    change t.I.L * b.src.vol ≤ _
    gpay t [H.src,b.src.vol_nonneg]

lemma winner_cost (x) (h : b.receipt.Near x) : x.ht ≤ (t.I.M:ℝ)^4 := by
  have l := h.trans (add_le_add_left ((b.receipt.merit_le_score x).trans
    (b.receipt.score_le C x)) _)
  have z : t.I.L * b.receipt.src.vol + t.I.dust^64 + (t.I.M:ℝ)^3 ≤ (t.I.M:ℝ)^4 := by
    change t.I.L * b.src.vol + _ + _ ≤ _
    gpay t [H.src,b.src.vol_nonneg]
  linarith only [l,z,(abs_le.mp (H.price_bound C)).1]
