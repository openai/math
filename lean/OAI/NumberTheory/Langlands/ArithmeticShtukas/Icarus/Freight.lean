module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Face
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Locker

/-!
# Era shipments: the year Seller criterion lifted

For downstream use with Ketch Decks. We keep the contents of each
note together including its bud. The ambient tray for each old year is
a parameter; on good years literally the tray of the Deck. On new years
it is pulled along the base. Equating trays is straightforward in the annual
data if using the exact softraft ABI.

The dealer's merchantry criterion stays available for every angle reading.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

section patch

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {u t : Bead K}

open Carrier

namespace ParcelNote

/-- Crest a pair as a note. -/
abbrev label (j : x.Jacket r T) (m : Carrier.Pair x (sky E T).v u t) :
    ParcelNote x r T u t where
  peg := cash m
  bud := Carrier.bud m
  num := (hang j).claim m

variable (j : x.Jacket r T) (m : Carrier.Pair x (sky E T).v u t)

lemma label_mail : (label j m).mail = m := pair_bud m

lemma label_sound (d : ink x) (s : Still x d)
    (h : (hang j).Backed m) (hm : d.ok m) :
    (label j m).Sound j d :=
  ⟨d.seq hm (s.map _), d.seq hm (s.map _), h⟩

def Money (m : ParcelNote x r T u t) : Prop :=
  bank x m.peg ∧ bank x m.num.arr

lemma label_money (hm : bank x m) : (label j m).Money := by
  refine ⟨?_, claim_bank _ hm⟩
  exact hm.seq (x.B.s.supports_passive ..)

/-- Unfiltered note used on both actual sides. -/
abbrev echo (p : x.Msg u.aux u.aux) (f : x.entry r u t) :
    ParcelNote x r T u t :=
  ⟨p,f,(hang j).echo f⟩

lemma echo_hood (p : x.Msg u.aux u.aux) (f : x.entry r u t) :
    (hang j).Hood (echo j p f).num (echo j p f).bud :=
  Carrier.echo_hood ..

end ParcelNote

end patch

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I} {U : UFrame I}

abbrev Notes (x : Ketch.Deck E S U) (T : I → Tray) (u t : I → Bead K) :=
  (i : I) → ParcelNote (x.actor i) (x.recs i) (T i) (u i) (t i)

abbrev CoatRack (x : Ketch.Deck E S U) (T : I → Tray) :=
  (i : I) → (x.actor i).Jacket (x.recs i) (T i)

end

/-! Focused row restriction with named parameter. -/

open Supply PIT Carrier Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Atlas

variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {T : I → Tray} {u t : I → Bead B.N.op}
variable {i : I} {c : Cabin} {e : Bool}

abbrev carries (x : Atlas F B U V) (i : I) (j : J) := x.b.base j = i

abbrev Target (n : x.Fleet) (T : I → Tray) (u t : I → Bead B.N.op)
    (c : Cabin) :=
  Notes (x.ship n c) (T ∘ x.b.base) (u ∘ x.b.base) (t ∘ x.b.base)

abbrev Stamp (n : x.Fleet) (T : I → Tray) (u t : I → Bead B.N.op)
    (c : Cabin) (i : I) (j : J) :=
  ParcelNote (x.actor c j) (n c j) (T i) (u i) (t i)

abbrev tie (m : Target n T u t c) (j : J) (h : x.carries i j) :
    Stamp n T u t c i j := h ▸ m j

/-- Good year fixture. -/
structure Fuel (k : x.Voyages) (n : x.Fleet) (i : I) (R : Tray) extends Loft x i R where
  store : x.Store i
  ready : Atlas.Open k n store

structure Depot (k : x.Voyages) (n : x.Fleet) (T : I → Tray) where
  ports : x.Ports
  good : I → Prop
  ae : ∀ᶠ i in U.f, good i
  fuel (i : I) : good i → Fuel k n i (T i)
  tray (c j) : (n c j).tray = T (x.b.base j)
  sound (c j) : (n c j).Sound
  key (c j) : (x.tailor c j).Key x.s
  still (c j) : Still (x.actor c j) (x.dye c j)
  caps (c : Cabin) : CoatRack (x.ship n c) (T ∘ x.b.base)

namespace Depot

variable (z : Depot k n T)

abbrev bridge (c : Cabin) (i : I) : Rack n c i (T i) where
  tray j h := h ▸ z.tray c j
  sound j _ := z.sound c j
  key j _ := z.key c j
  coat j h := h ▸ z.caps c j

abbrev Sale (x : Atlas F B U V) (u t : I → Bead B.N.op) :=
  (i : I) → (x.old.rod i).entry (u i) (t i)

abbrev Paid (f : Sale x u t) (i) := bank (x.old.actor i) (f i).arr

variable [Horizon] (f : Sale x u t)

abbrev ask {i} (hi : z.good i) : Order n (z.fuel i hi).store where
  H := x.room (T i)
  src := (z.fuel i hi).toLoft.src
  u := u i
  w := t i
  f := f i

def seller {i} (hi : z.good i) (b : Paid f i) : (z.ask f hi).Seller k :=
  (Horizon.sell _ z.ports (z.fuel i hi).ready b).some

abbrev Wins {i} (hi : z.good i) (b : Paid f i)
    {j} (e : x.carries i j) (m : Stamp n T u t c i j) : Prop :=
  (z.seller f hi b).wins ((z.bridge c i).dst j e) m.mail

/-- Successfully rerouted through cabin years. -/
def Sold (m : Target n T u t c) :=
  ∀ᶠ j in V.f, ∃ hi b, z.Wins f hi b (j := j) rfl (m j)

set_option backward.isDefEq.respectTransparency.types false in
theorem sell (hb : ∀ᶠ i in U.f, Paid f i) (c : Cabin) :
    ∃ m : Target n T u t c, z.Sold f m ∧
      ∀ᶠ j in V.f, ((m j).Sound (z.caps c j) (x.dye c j)) ∧ (m j).Money := by
  let P (j) (m : Stamp n T u t c (x.b.base j) j) :=
    (∃ hi b, z.Wins f hi b (j := j) rfl m) ∧
      m.Sound (z.caps c j) (x.dye c j) ∧ m.Money
  have h (j) (hi : z.good (x.b.base j)) (b : Paid f (x.b.base j)) : ∃ m, P j m := by
    obtain ⟨m,g,r⟩ := (z.seller f hi b).deliver c j (hang (z.caps c j))
    refine ⟨ParcelNote.label (z.caps c j) m, ⟨hi,b,?_⟩,
      ParcelNote.label_sound _ _ _ (z.still c j) r.backed r.ok,
      ParcelNote.label_money _ _ r.money⟩
    unfold Wins
    rw [ParcelNote.label_mail]
    exact g
  let holes (j) : Nonempty (Stamp n T u t c (x.b.base j) j) := ⟨⟨0,0,0⟩⟩
  let m : Target n T u t c := fun j => @Classical.epsilon _ (holes j) (P j)
  have e : ∀ᶠ j in V.f, P j (m j) := by
    rw [x.b.eventually_iff]
    filter_upwards [z.ae, hb] with i hi b
    filter_upwards [x.b.back i] with j e
    subst i
    exact Classical.epsilon_spec (h j hi b)
  exact ⟨m,e.mono fun _ g => g.1, e.mono fun _ g => g.2⟩

lemma move {d : Cabin} (r : d.Reindex c) {m : Target n T u t c} {q : Target n T u t d}
    (hm : z.Sold f m)
    (go : ∀ᶠ j in V.f,
      x.MovesCut r j (X := load x.g.costumer (T (x.b.base j)) (u (x.b.base j)) (t (x.b.base j)))
        (Carrier.roof (x := x.actor c j) (x.weight j) (hang (z.caps c j))
          (u (x.b.base j)) (t (x.b.base j)))
        (Carrier.roof (x := x.actor d j) (x.weight j) (hang (z.caps d j))
          (u (x.b.base j)) (t (x.b.base j))) ∧
      x.MovesMail r j (m j).mail (q j).mail) :
    z.Sold f q := by
  unfold Sold at *
  filter_upwards [hm, go] with j h hg
  obtain ⟨hi,b,w⟩ := h
  exact ⟨hi,b,(z.seller f hi b).move r hg.1 hg.2 w⟩

end Depot
end Atlas
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
