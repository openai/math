module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Bill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

open _root_.OAI.NumberTheory.EllipticRank.Inv

variable {C : Catalog.{0,0} (t.g r)}

/-- Ordinary pile supply for primitives. -/
abbrev Supplier (t : Theater) (r : Shard) (C : Catalog.{0,0} (t.g r)) :=
  ∀ k, Pile t r (C.shape k)

namespace Supplier
variable (m : Supplier t r C) (d : Coupon C R)

-- Pull noise wiring into the beam interface.
abbrev adapt {g : Grid} (a : Shape g) {x y : Shape g} (e : x.Iso y) :
    (a.prod y).Hom (a.prod x) :=
  ((LinearEquiv.refl _ a.Sig).prodCongr e.symm).toLinearMap

/-- Realize coupon noise with independent piles. -/
abbrev bill : Bill t r R where
  src := d.src
  I := d.noise.l.I
  fog j := C.shape (d.noise.l.slot j)
  pile j := m (d.noise.l.slot j)
  dst := d.dst
  test i := (d.test i).comp (adapt d.src d.noise.coords)

/-- Receipt for this coupon. -/
abbrev invoice := (m.bill d).receipt

abbrev msg (x : (m.bill d).stack.Ω) : d.noise.ctx.Ω :=
  d.noise.ctx.symbols.symm (fun j => (m (d.noise.l.slot j)).packet.signal (x j))

lemma bill_eat (i) (x : d.src.Label) (z : (m.bill d).stack.Ω) :
    (m.bill d).eat i (x, (m.bill d).sign z) =
      fun r => d.test i (x r,m.msg d z r) := rfl

variable {J : Type} [Fintype J]

variable (d : J → Coupon C R)

lemma spray_pi (i) (x : (m.bill (Coupon.pi d)).fogs.Label) (r) (j) :
    ((m.bill (Coupon.pi d)).spray i x r) j =
      (m.bill (d j)).spray i (fun r k => x r ⟨j,k⟩) r := rfl

open Receipt

lemma plant_pi (i) (j) (k : (d j).noise.l.I) :
    ((m.bill (Coupon.pi d)).spray i).comp
      (plant (J := Σ j, (d j).noise.l.I) (m.bill (Coupon.pi d)).fog ⟨j,k⟩) =
    (plant (fun j => (d j).dst i) j).comp
      (((m.bill (d j)).spray i).comp (plant (m.bill (d j)).fog k)) := by
  apply AddMonoidHom.ext
  intro x
  funext r l
  rw [AddMonoidHom.comp_apply,spray_pi,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  obtain rfl|h := eq_or_ne l j
  · rw [plant_same]
    apply congrArg (fun y => (m.bill (d l)).spray i y r)
    funext s u
    obtain rfl|ne := eq_or_ne u k
    · rw [plant_same,plant_same]
    · rw [plant_off,plant_off _ _ _ _ ne]
      intro e; cases e; exact ne rfl
  · rw [plant_off _ _ _ _ h]
    have z : (fun s u => plant (J := Σ j, (d j).noise.l.I) (m.bill (Coupon.pi d)).fog ⟨j,k⟩ x s ⟨l,u⟩) = 0 :=
      funext fun s => funext fun u => plant_off _ _ _ _ (fun e => h (congrArg Sigma.fst e))
    rw [z,map_zero]
    rfl

lemma mist_pi (i) :
    (m.invoice (Coupon.pi d)).mist i = (pi (fun j => m.invoice (d j))).mist i := by
  rw [pi_mist]
  unfold invoice
  rw [Bill.mist_sum]
  let p := m.bill (Coupon.pi d)
  let a (j : Σ j, (d j).noise.l.I) :=
    (p.pile j).pile.map ((p.spray i).comp (plant (J := Σ j, (d j).noise.l.I) p.fog j))
  change ∑ j, a j = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bill.mist_sum,Deck.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [a,p]
  rw [plant_pi,Deck.map_map]
  rfl

/-- Receipts compose on coupon aggregation. -/
lemma invoice_pi :
    m.invoice (Coupon.pi d) = pi (fun j => m.invoice (d j)) := by
  have h := funext (m.mist_pi d)
  unfold invoice pi Bill.receipt
  congr 1
