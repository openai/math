module

public import OAI.NumberTheory.Langlands.Tongs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Burnish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spring

/-!
# Issuances and posted sparks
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

open Supply Dust Cart.Enamel

variable [JacketKit] [ChartKit]
section
variable (w : ℝ) (a : (t.script x).Record) (J : (t.costume s x).Jacket a a.tray)
variable (hc : m.toPodium.Charter s) (hs : a.Sound)
variable {A : Tokens} (h : A ⊆ a.tray.kit.tokens) (plain : A.Plain)

include hc hs h plain

lemma legal_spot (u : Spigot ((t.costume s x).wire (g.costumer.currency a.tray A)))
    (hu : (t.medium v x.1.a x.2 w).ok ((t.here x).armor.B.F.map u.val)) :
    (t.ink v s x w J).Legal (moverCar (u.post ((t.costume s x).bill a A))) := by
  have e := Icarus.coin_bill hc.ready.on
    ((t.charter x hc).key _).shiny.toReady hs J h plain
  exact post_legal _ _ _ _ _ e hu (t.wire_ok _ _ _ _ (Icarus.coin ..))

lemma legal_post (u : Spigot ((t.costume s x).wire (g.costumer.currency a.tray A)))
    (guard : t.Guarded v x.1.a x.2 w u) :
    (t.ink v s x w J).Legal (moverCar (u.post ((t.costume s x).bill a A))) :=
  t.legal_spot v s x w a J hc hs h plain u (t.guarded_ok _ _ _ _ guard)

lemma legal_issue (u : Spigot (g.costumer.currency a.tray A)) :
    (t.ink v s x w J).Legal (moverCar ((t.costume s x).issue a u)) := by
  refine t.legal_spot v s x w a J hc hs h plain (u.map _) ?_
  change ((t.medium ..).ok ((t.here x).armor.B.F.map ((t.here x).wire.map u.val ≫ₐ _)))
  erw [AF.map_seq]
  exact (t.medium ..).seq (t.wire_ok _ _ _ _ _) (t.wire_mul_ok _ _ _ _ _ _).2

omit plain in
lemma legal_mint {u} (mints : (t.costume s x).mint a A u) :
    (t.ink v s x w J).Legal (moverCar u) := by
  obtain ⟨p,z,_,rfl⟩ := mints
  exact t.legal_issue v s x w a J hc hs h p z

end

namespace Twin

variable {t s x} (r : t.Twin s x) (w : Height) (e : r.Exact)
variable {A : Tokens} (h : A ⊆ r.T.kit.tokens) (plain : A.Plain)

include e h plain

lemma echo_spot (d : Spigot (r.castD.wire (g.costumer.currency r.T A)))
    (i : ∀ _ : x.2.J, Spigot (r.castA.wire (g.costumer.currency r.T A)))
    (hs : r.fleet.Sparks w _ d i) :
    (r.fleet.enamel w).MoverMate (d.post (r.castD.billAt r.d r.T A))
      (fun j => (i j).post (r.castA.billAt (r.n j) r.T A)) :=
  r.fleet.post_mate w (Icarus.coin ..) _ _
    (Icarus.coin_billAt e.charter.ready.on e.readyD e.soundD e.trayD r.JD h plain)
    (fun j => Icarus.coin_billAt e.charter.ready.on e.readyA
      (e.soundA j) (e.trayA j) (r.JA j) h plain)
    hs

lemma echo_post (d : Spigot (r.castD.wire (g.costumer.currency r.T A)))
    (i : ∀ _ : x.2.J, Spigot (r.castA.wire (g.costumer.currency r.T A)))
    (guard : r.Guarded w d) (mate : r.Glints w d i) :
    (r.fleet.enamel w).MoverMate (d.post (r.castD.billAt r.d r.T A))
      (fun j => (i j).post (r.castA.billAt (r.n j) r.T A)) :=
  r.echo_spot w e h plain d i (r.sparks w d i guard mate)

lemma echo_issueAt (u : Spigot (g.costumer.currency r.T A)) :
    (r.fleet.enamel w).MoverMate (r.castD.issueAt r.d r.T u)
      (fun j => r.castA.issueAt (r.n j) r.T u) :=
  r.echo_spot w e h plain (u.map _) (fun _ => u.map _) (r.fleet.sparks_map w u)

lemma echo_coin :
    (r.fleet.enamel w).MoverMate ((r.castD.issuer r.d).coin A)
      (fun j => (r.castA.issuer (r.n j)).coin A) := by
  erw [r.castD.issuer_at _ e.trayD,
    funext (fun j => r.castA.issuer_at _ (e.trayA j) A)]
  exact r.echo_issueAt w e h plain _

omit plain in
lemma echo_mint {u} (mints : r.castD.mint r.d A u) :
    ∃ u', (∀ j, r.castA.mint (r.n j) A (u' j)) ∧ (r.fleet.enamel w).MoverMate u u' := by
  obtain ⟨p,z,s,rfl⟩ := (r.castD.mint_at _ e.trayD _).mp mints
  exact ⟨_,fun j => (r.castA.mint_at _ (e.trayA j) _).mpr ⟨p,z,s,rfl⟩,
    r.echo_issueAt w e h p z⟩

open Mitten

abbrev Purse {S' : Script} (c : Costume g.costumer S') :=
  ∀ k, Spigot (purchaseWire g c.wire k)

omit e h plain [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit]
    [QLinear B.N] [JacketKit] [ChartKit] in
private lemma move_bill {S' : Script} {c : Costume g.costumer S'}
    (d : Purse c) {a : S'.Record} {T : Tray} (he : a.tray = T) :
    (d (Addr a.tray A)).post (c.bill a A) =
    (d (Addr T A)).post (c.billAt a T A) := by
  subst T
  rw [Costume.billAt_self]

lemma echo_award (d : Purse r.castD) (i : x.2.J → Purse r.castA)
    (guard : r.Guarded w (d (Addr r.T A)))
    (mate : r.Glints w (d (Addr r.T A)) (fun j => i j (Addr r.T A))) :
    (r.fleet.enamel w).MoverMate
      ((d (Addr r.d.tray A)).post (r.castD.bill r.d A))
      (fun j => (i j (Addr (r.n j).tray A)).post (r.castA.bill (r.n j) A)) := by
  erw [move_bill d e.trayD,
    funext (fun j => move_bill (A := A) (i j) (e.trayA j))]
  exact r.echo_post w e h plain _ _ guard mate

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
