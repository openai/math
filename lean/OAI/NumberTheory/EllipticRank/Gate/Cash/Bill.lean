module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

/-- Cash problem with actual noise piles and shape wiring. -/
structure Bill (t : Theater) (r : Shard) (R : Inv.Roll) where
  src : Shape (t.g r)
  I : Type
  [fintype : Fintype I]
  fog : I → Shape (t.g r)
  pile (j) : Pile t r (fog j)
  dst : R.Ω → Shape (t.g r)
  test (i) : (src.prod (Shape.pi fog)).Hom (dst i)

attribute [instance] Bill.fintype

namespace Bill
variable (b : Bill t r R)

abbrev fogs := Shape.pi b.fog

abbrev leftPort {g : Grid} (a x : Shape g) : a.Hom (a.prod x) := LinearMap.inl ..
abbrev rightPort {g : Grid} (a x : Shape g) : x.Hom (a.prod x) := LinearMap.inr ..

abbrev beam (i) : b.src.Hom (b.dst i) :=
  (b.test i).comp (leftPort _ _)

abbrev fan (i) : b.fogs.Hom (b.dst i) :=
  (b.test i).comp (rightPort _ _)

abbrev spray (i) : b.fogs.Label →+ (b.dst i).Label :=
  along (b.fan i).toAddMonoidHom

abbrev transpose : ((j : b.I) → (b.fog j).Label) ≃+ b.fogs.Label where
  toFun x k j := x j k
  invFun x j k := x k j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Joint noise deck. -/
abbrev haze : Deck t.P.flow b.fogs.Label :=
  (Deck.pi fun j => (b.pile j).pile).map b.transpose.toAddMonoidHom

/-- Forget noise details except noise on test output. -/
abbrev receipt : Receipt t r R where
  src := b.src
  dst := b.dst
  beam i := (b.beam i).toAddMonoidHom
  mist i := b.haze.map (b.spray i)

lemma test_add (i) (x : b.src.Sig) (y : b.fogs.Sig) :
    b.test i (x,y) = b.beam i x + b.fan i y := by
  change _ = b.test i (x,0) + b.test i (0,y)
  rw [← map_add]
  simp

abbrev eat (i) : b.src.Label × b.fogs.Label →+ (b.dst i).Label where
  toFun z r := b.test i (z.1 r,z.2 r)
  map_zero' := funext (fun _ => map_zero (b.test i))
  map_add' x y := funext fun r => map_add (b.test i) (x.1 r,x.2 r) (y.1 r,y.2 r)

lemma eat_deck (i) (x : b.receipt.Entry) :
    (x.pile.prod b.haze).map (b.eat i) = b.receipt.ray i x := by
  rw [Deck.prod_eq,Deck.add_map,Deck.map_map,Deck.map_map,add_comm]
  rfl

lemma haze_sum :
    b.haze = ∑ j, (b.pile j).pile.map (Receipt.plant b.fog j) := by
  classical
  rw [haze,Deck.pi_eq,Deck.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro x
  funext i k
  change (Pi.single j x : (k : b.I) → (b.fog k).Label) k i = _
  obtain rfl|h := eq_or_ne k j
  · rw [Pi.single_eq_same,Receipt.plant_same]
  · rw [Pi.single_eq_of_ne h,Receipt.plant_off _ _ _ _ h]; rfl

lemma mist_sum (i) :
    b.receipt.mist i = ∑ j, (b.pile j).pile.map ((b.spray i).comp (Receipt.plant b.fog j)) := by
  change b.haze.map _ = _
  rw [haze_sum,Deck.sum_map]
  exact Finset.sum_congr rfl fun _ _ => Deck.map_map ..

abbrev stack := company fun j => (b.pile j).packet

abbrev sign (x : b.stack.Ω) : b.fogs.Label :=
  b.transpose (fun j => (b.pile j).packet.signal (x j))

lemma haze_stack :
    b.haze = Deck.mk b.stack 0 b.sign := by
  have h := together_family (fun j => (b.pile j).packet)
  exact congrArg (fun d => d.map b.transpose.toAddMonoidHom) h.symm

lemma haze_entropy :
    b.haze.ent / t.E r = ∑ j, (b.pile j).e := by
  simp only [Pile.e_eq]
  rw [haze,Deck.ent_map_eq _ b.transpose.injective,Deck.ent_pi,Finset.sum_div]

variable (u : Shard.Lift r s)

/-- Repeat the noise piles (deck comparison to lift of receipt). -/
abbrev lift : Bill t s R where
  src := t.adjust s b.src
  I := b.I
  fog j := t.adjust s (b.fog j)
  pile j := (b.pile j).copy u
  dst i := t.adjust s (b.dst i)
  test := b.test

lemma haze_lift :
    (b.lift u).haze ≤ u.copy b.fogs b.haze ∧ u.copy b.fogs b.haze ≤ (b.lift u).haze := by
  rw [haze_sum,haze_sum,u.copy_fsum]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    unfold Receipt.plant
    rw [u.copy_along (b.fog j)]
    exact Deck.map_mono _ ((b.pile j).copy_pile u).1
  · refine Finset.sum_le_sum fun j _ => ?_
    unfold Receipt.plant
    rw [u.copy_along (b.fog j)]
    exact Deck.map_mono _ ((b.pile j).copy_pile u).2

lemma mist_lift (i) :
    (b.lift u).receipt.mist i ≤ (b.receipt.lift u).mist i ∧
    (b.receipt.lift u).mist i ≤ (b.lift u).receipt.mist i := by
  have e : (b.receipt.lift u).mist i = (u.copy b.fogs b.haze).map ((b.lift u).spray i) :=
    u.copy_along b.fogs (b.dst i) (b.fan i).toAddMonoidHom _
  rw [e]
  exact ⟨Deck.map_mono ((b.lift u).spray i) (b.haze_lift u).1,
    Deck.map_mono ((b.lift u).spray i) (b.haze_lift u).2⟩

lemma award_lift (C : t.Rolling) :
    (b.lift u).receipt.award ≤ (b.receipt.lift u).award :=
  (b.lift u).receipt.award_replace C (fun i => (b.mist_lift u i).2)

/-- Transfer near-win on lifted receipt to lifted bill. -/
lemma near_lift (C : t.Rolling) (x) (h : (b.receipt.lift u).Near x) :
    (b.lift u).receipt.Near x :=
  (b.award_lift u C).trans (h.trans (add_le_add_left
    ((b.receipt.lift u).merit_replace (fun i => (b.mist_lift u i).1) x) _))
