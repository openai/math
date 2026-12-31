module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Address
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel

/-!
# Coin at posting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
variable (v : t.Valid) (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}

open scoped WindowOp
namespace Address
variable {t v a c z} {w : ℝ} {hw : 0 < w}

lemma coin (e : (t.root a c).Tuned g) (r : m.Tuned g) (x : Sigils) {u us}
    (h : t.Address v a c z hw (X := t.Demb a c (B.wire S x)) u us) :
    (t.post v a c z).wash.s.sp ((t.root a c).coin hw g x u) =
      sendSub m.A c.V w ((t.Demb a c).op (g.lib.v x)) (fun j => m.coin hw g x (us j)) := by
  let k := t.post v a c z
  refine (k.matches_pair_iff ?_ (k.pair hw ?_)).mp (h.stamp e r x)
  · exact (t.root a c).pair_coin (t.rootBack a c) e hw x u h.on
  · exact fun j => m.pair_coin (t.back a).raw r hw x (us j) ((t.theater a).bright.full hw _)

end Address
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
