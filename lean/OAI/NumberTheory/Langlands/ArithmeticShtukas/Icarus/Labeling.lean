module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Cache

/-!
# Normalized sale and stamp pairs (peg, numerator)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply

section
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I}
variable {U : UFrame I}

abbrev fine (K : Ac.{0}) [Tensor K] (a : Aglet I) :=
  a.bed (N := fun _ => K) (fun _ => tUnit _)

abbrev pearls (K : Ac.{0}) [Tensor K] (a : Aglet I) := (fine K a).atom



abbrev relay {J : Type} (π : J → I) (a : Aglet I) : Aglet J :=
  ⟨a.w ∘ π,a.width⟩

abbrev Ferry (y : Ketch.Deck E S U) := y.years.machine y.recs

abbrev Point (y : Ketch.Deck E S U) (a : Aglet I) :=
  a.root (Ferry y)

/-- A normalized entry, unit to unit. -/
abbrev Slip (y : Ketch.Deck E S U) (a b : Aglet I) :=
  Shoot (Ferry y) (Point y a) (Point y b)

structure Postmark (y : Ketch.Deck E S U) (a b : Aglet I) where
  peg : Slip y a a
  num : Slip y a b

variable {y : Ketch.Deck E S U} {T : I → Tray} {a b : Aglet I}

def Postmark.Same (p q : Postmark y a b) :=
  ∀ᶠ i in U.f, p.peg i = q.peg i ∧ p.num i = q.num i

abbrev issue (m : Notes y T (pearls K a) (pearls K b)) : Postmark y a b where
  peg i := (m i).first
  num i := (m i).second

end

namespace Atlas

open Depot
open Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}


abbrev Edge (x : Atlas F B U V) (a b : Aglet I) :=
  Sale x (pearls _ a) (pearls _ b)

abbrev onwards (x : Atlas F B U V) := relay x.b.base

abbrev DPost (n : x.Fleet) (c : Cabin) (a b : Aglet I) :=
  Postmark (x.ship n c) (x.onwards a) (x.onwards b)

abbrev APost (x : Atlas F B U V) (e : Bool) (a b : Aglet I) :=
  Postmark (x.finish e) (x.onwards a) (x.onwards b)

namespace Cache
variable (z : Cache k n T) {a b : Aglet I} {c : Cabin} {e : Bool}

abbrev MailD (n : x.Fleet) (T : I → Tray) (c : Cabin) (a b : Aglet I) :=
  Target n T (pearls _ a) (pearls _ b) c

abbrev issueD (m : MailD n T c a b) : DPost n c a b := issue m

abbrev PaidEdge (f : x.Edge a b) := ∀ᶠ i in U.f, Paid f i

variable [Horizon]

structure SendsD (f : x.Edge a b) (m : MailD n T c a b) : Prop where
  paid : PaidEdge f
  sold : z.Sold f m
  sound : ∀ᶠ j in V.f, (m j).Sound (z.caps c j) (x.dye c j)

def WrittenD (f : x.Edge a b) (p : DPost n c a b) : Prop :=
  ∃ m, z.SendsD f m ∧ p.Same (issueD m)

abbrev MailA (x : Atlas F B U V) (T : I → Tray) (e : Bool) (a b : Aglet I) :=
  Mail x e T (pearls _ a) (pearls _ b)

abbrev issueA (m : MailA x T e a b) : APost x e a b := issue m

/-- Actual echo syntax: exactly notes from their peg and num. -/
abbrev parrots (m : MailA x T e a b) : MailA x T e a b :=
  fun j => ParcelNote.echo (z.rack e j) (m j).peg (m j).num

structure SendsA (f : x.Edge a b) (m : MailA x T e a b) : Prop where
  paid : PaidEdge f
  echo : m = z.parrots m
  loads : (k e).Loads (pearls _ a) (pearls _ b) (fun _ => aid _) f
    (fun j => (m j).peg) (fun j => (m j).num)

def WrittenA (f : x.Edge a b) (p : APost x e a b) : Prop :=
  ∃ m, z.SendsA f m ∧ issueA m = p

omit [Horizon] in
lemma original_sound (f : x.Edge a b) {i} (h : z.good i) :
    (returnSlip f (z.original h)).Sound (z.original h).jacket (z.original h).ink :=
  ⟨trivial,trivial,ParcelNote.echo_hood ..⟩

variable {z} {f : x.Edge a b}

omit [Horizon] in
lemma SendsA.sound {m : MailA x T e a b} (h : z.SendsA f m) (j) :
    (m j).Sound (z.morning e j).jacket (z.morning e j).ink := by
  rw [h.echo]
  exact ⟨trivial,trivial,ParcelNote.echo_hood ..⟩

variable {w : Pass x e c} (s : Sight w)

omit [Horizon] in
lemma SendsA.posts {m : MailA x T e a b} (h : z.SendsA f m)
    (ep : ∀ j, RX.Endpoint (w.arm j)) :
    z.Posts s f (crestA s m) := by
  rw [h.echo]
  exact z.postsA _ _ _ (z.trayA e) ep (z.helix e) h.loads

lemma SendsD.posts {m : MailD n T c a b} (h : z.SendsD f m) :
    z.Posts s f (crestD s m) :=
  z.postsD _ _ h.paid h.sold

end Cache
end Atlas

namespace Wick
open _root_.CategoryTheory DG Emission

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I}
variable {U : UFrame I} [Serre.Available.{0}]

variable (y : Ketch.Deck E S U) (F : Face)

/-- Wired unit vertices grown. -/
abbrev grown (a : Aglet I) :=
  (y.lot F).hedge.Grown ((y.lot F).grain (fine K a))

abbrev W := {a // grown y F a}

abbrev vertex (a : W y F) : (y.lot F).core.V :=
  ⟨fine K a, a.property⟩

abbrev wick : Grove (Ferry y) where
  hedge := (y.lot F).hedge
  V := W y F
  grain a := (y.lot F).core.grain (vertex y F a)

abbrev seeds := (wick y F).seeds F.plainHead.eff

abbrev bed : Graph.Map (wick y F).graph (y.lot F).core.graph :=
  ⟨vertex y F, fun f => f⟩

abbrev gate := (bed y F).box (Graph.Map.id (relief F.plainHead.eff))

abbrev key (σ : Seal.Mode) :
    (seeds y F).Rep (y.venue σ F).C.Obj :=
  (y.key σ F).pre (gate y F)

abbrev dyed (a : W y F) :=
  (y.lot F).hedge.Grown (Point y a)

abbrev bend {a b : W y F} (f : (wick y F).edge a b) : Slip y a b :=
  fun i => Hem.tie (y.actor i) (f.shoot i)

structure Bleach : Prop where
  grown (a) : dyed y F a
  legal {a b} (f : (wick y F).edge a b) :
    (y.lot F).hedge.Legal (bend y F f)

namespace Bleach

variable {y F} (h : Bleach y F)

abbrev noon : Graph.Map (wick y F).graph (y.lot F).grove.graph where
  obj a := ⟨_,h.grown a⟩
  map f := ⟨_,h.legal f⟩

abbrev gate := h.noon.box (Graph.Map.id (relief F.plainHead.eff))

abbrev white (σ : Seal.Mode) :
    (seeds y F).Rep (y.venue σ F).C.Obj :=
  ((y.years.screen U F y.recs).gen σ).pre h.gate

end Bleach

def Bleaches (σ : Seal.Mode) :=
  ∃ h : Bleach y F, Nonempty (key y F σ ≅ h.white σ)

end Wick

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
