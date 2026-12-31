module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Trinket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Goffer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.CourierFlint

/-!
# Recored stickers for a trinket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac

namespace Courier

open Cloud Passage Passage.Ribbon LatticeModifications PIT Supply

lemma tip [Wires.ExtensionKit.{0,0}] (q : Courier) (w : Height)
    (A : Tokens) (X : q.N) (f : Mor X (q.R.v (deg A)))
    (g : Mor (q.img X) (q.R'.v (deg A))) (p p')
    (h : q.F.map f ≫ₐ (q.gear _).hom = g)
    (r : q.redirect w X p = p') :
    (q.row A).dye w (((q.eye w).eval.map f).push p) = ((q.eye' w).eval.map g).push p' := by
  have m : (q.straight X).Lines (q.row A) f g := h.trans (Mor.aid_seq g).symm
  rw [← r, ← straight_dye]
  exact m.active.push w p

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open LatticeModifications
open scoped Ac
open Place Podium Yard Low Supply
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable (t : Timbral m) (v : t.Valid) (s : g.Shop) (x : Host l y)
variable {b : Cabin} (j : b.Reindex x.2)
variable {e : Size}

open Dust
open scoped PalisadeTools
variable (a : (t.script x).Record)
variable (d : (t.costume s x).Jacket a a.tray)
variable (d' : (t.costume s (x.swap b)).Jacket (t.recore v x j a) a.tray)
variable [JacketKit] (hc : m.toPodium.Charter s) (hr : a.Sound)

abbrev Purse (e : Size) (A) :=
  Sb (((t.here x).armor.eye e).eval ((t.issuer x).target s a A))

abbrev spot (w : Size) (u : t.Trinket g x e) (A) : t.Purse s x a e A :=
  (t.issuer x).stamp s a (t.gold x u w) A


abbrev transfer (d : (t.costume s x).Jacket a a.tray)
    (d' : (t.costume s (x.swap b)).Jacket (t.recore v x j a) a.tray)
    (hc : m.toPodium.Charter s) (hr : a.Sound) (e : Size) (A) :
    t.Purse s x a e A → t.Purse s (x.swap b) (t.recore v x j a) e A := by
  finish_typed ((t.courier v s x j a d d' hc hr).row A).dye e

lemma bauble [ChartKit] (w) (u : t.Trinket g x e) (h : cool (t.hereBack x) u) (A)
    (sA : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    t.transfer v s x j a d d' hc hr e A (t.spot s x a w u A) =
      t.spot s (x.swap b) (t.recore v x j a) w (t.snatch v x j u) A := by
  finish_typed (t.courier v s x j a d d' hc hr).tip e A
    ((t.here x).Coil g (locus a.tray A))
    ((t.costume s x).bill a A)
    ((t.costume s (x.swap b)).bill (t.recore v x j a) A)
    (t.gold x u w (locus a.tray A)) (t.gold (x.swap b) (t.snatch v x j u) w (locus a.tray A))
    (t.courier_bill v s x j a d d' hc hr sA p)
    (t.gold_snatch v x j u w h (locus a.tray A))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
