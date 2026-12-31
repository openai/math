module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Trice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Goffer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding

/-!
# Annual pricing criterion for the spinnaker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open scoped PalisadeTools
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard


namespace Pennant
variable (a : Pennant I) (rd : x.RawD s r)

abbrev tender (_ : x.RawD s r) (i : I) : Tender where
  B := (x.engine s r).bench i
  R := (x.engine s r).R i
  H := _
  e := (x.shell t i).armor.eye (a.width i)
  -- rd : data only



abbrev Sticker (D : Type) :=
  D → Bool → ∀ i, (a.tender rd i).Label

abbrev dues (l : a.Sticker rd D) : a.Forecast rd D :=
  fun y e i => (a.tender rd i).Due (l y e i)

end Pennant

open Season
lemma dues_sound (rd : x.RawD s r) {A : j.Vase s r U f D ι}
    {P : D → Bool → Plate (M := x.engine s r) (j.lamp t)}
    (h : A.Sound (Sounding.paid P)) :
    A.Sound (j.pennant.dues rd P) := by
  have : Sounding.paid P = j.pennant.dues rd P := by
    funext y e i p c
    exact propext (Tender.due_iff (M := x.engine s r) (j.lamp t) i (P y e) p c).symm
  exact Eq.mp (congrArg A.Sound this) h

namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]

variable (a : Pennant I)

abbrev sendRow (i) (A) : (a.tender b.rd i).Row A → (a.tender b.rd' i).Row A := by
  finish_typed ((b.courier i).row A).dye (a.width i)

abbrev stock (_ : x.Tack s v ρ r) (i) := (r.tray i).kit.tokens


lemma wet_price (i) :
    ∀ (l : (a.tender b.rd i).Label) (r : (a.tender b.rd' i).Label),
      (∀ A, A ⊆ b.stock i → A.Plain → b.sendRow a i A (l A) = r A) →
        ∀ p, b.Hotel (i := i) p → ∀ c, (a.tender b.rd i).Due l p c →
          (a.tender b.rd' i).Due r (b.repacket i p) (b.sendCut a p c) := by
  finish_typed @(b.courier i).wet_due (w := a.width i) (T := b.stock i)

def Streamer (l : a.Sticker b.rd D) (r : a.Sticker b.rd' D) : Prop :=
  ∀ y e i A, A ⊆ b.stock i → A.Plain → b.sendRow a i A (l y e i A) = r y e i A

variable {b a}

lemma Streamer.spinnaker {l : a.Sticker b.rd D} {r : a.Sticker b.rd' D}
    (s : b.Streamer a l r) :
    b.Spinnaker a (a.dues b.rd l) (a.dues b.rd' r) :=
  fun i y e => b.wet_price a i (l y e i) (r y e i) (s y e i)

end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
