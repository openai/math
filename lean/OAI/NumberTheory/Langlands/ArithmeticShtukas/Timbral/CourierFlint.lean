module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Relay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.StampDD
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spring
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Issuer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Redisplay

/-!
# Recore issuances and sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable (t : Timbral m) (v : t.Valid) (s : g.Shop) (x : Host l y)
variable {b : Cabin} (j : b.Reindex x.2)

open Supply Dust

variable (a : (t.script x).Record)
variable (d : (t.costume s x).Jacket a a.tray)
variable (d' : (t.costume s (x.swap b)).Jacket (t.recore v x j a) a.tray)
variable [JacketKit] (hc : m.toPodium.Charter s) (hr : a.Sound)
variable [ChartKit] {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (plain : A.Plain)

include h plain

lemma courier_bill :
    (t.courier v s x j a d d' hc hr).F.map ((t.costume s x).bill a A) ≫ₐ
        ((t.courier v s x j a d d' hc hr).gear _).hom =
      (t.costume s (x.swap b)).bill (t.recore v x j a) A :=
  (t.courier v s x j a d d' hc hr).F_post (Icarus.coin ..) _ _
    (Icarus.coin_bill hc.ready.on (((t.charter x hc).key _).shiny.toReady) hr d h plain)
    (Icarus.coin_bill hc.ready.on (((t.charter (x.swap b) hc).key _).shiny.toReady)
      (t.sound_recore v x j hr) d' h plain)

lemma courier_issue (u : Spigot (g.costumer.currency a.tray A)) :
    (t.courier v s x j a d d' hc hr).enamel.MoverMate ((t.costume s x).issue a u)
      (fun _ => (t.costume s (x.swap b)).issue (t.recore v x j a) u) :=
  (t.courier v s x j a d d' hc hr).map_post_mate _ _ u
    (t.courier_bill v s x j a d d' hc hr h plain)

lemma courier_coin :
    (t.courier v s x j a d d' hc hr).enamel.MoverMate
      (((t.costume s x).issuer a).coin A)
      (fun _ => ((t.costume s (x.swap b)).issuer (t.recore v x j a)).coin A) :=
  t.courier_issue v s x j a d d' hc hr h plain (g.costumer.src _)

omit plain in
lemma courier_mint {u} (mints : (t.costume s x).mint a A u) :
    ∃ u', (t.costume s (x.swap b)).mint (t.recore v x j a) A u' ∧
      (t.courier v s x j a d d' hc hr).enamel.MoverMate u (fun _ => u') := by
  obtain ⟨p,z,i,rfl⟩ := mints
  exact ⟨_,⟨p,z,i,rfl⟩,t.courier_issue v s x j a d d' hc hr h p z⟩

lemma courier_post (u : Spigot ((t.costume s x).wire (g.costumer.currency a.tray A))) :
    (t.courier v s x j a d d' hc hr).enamel.MoverMate
      (u.post ((t.costume s x).bill a A))
      (fun _ => (Mitten.Carry.spin (X := (t.costume s x).wire _) (t.back x.1.a)
        (v.valid _) j u).post ((t.costume s (x.swap b)).bill (t.recore v x j a) A)) :=
  (t.courier v s x j a d d' hc hr).post_mate _ _ u
    (t.courier_bill v s x j a d d' hc hr h plain)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
