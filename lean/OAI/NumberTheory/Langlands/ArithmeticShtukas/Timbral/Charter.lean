module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter
import OAI.NumberTheory.Langlands.SpoolSupply

/-!
# Timbral charter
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

variable (a : Band (chart p)) (c : Cabin)

theorem root_rent (r : m.toPodium.Rent) : (t.root a c).Rent where
  seeds := (c.V.store_bank (fun _ => m.A.S) (fun _ => m.seed)).mpr
    (.of_forall fun _ => r.seeds)
  tests := (c.V.store_bank (fun _ => m.A.S) (fun _ => m.test)).mpr
    (.of_forall fun _ => r.tests)
  separate := (c.V.cls_disjoint (fun _ => m.seed) (fun _ => m.test)).mpr
    (.of_forall fun _ => r.separate)
  room := (c.V.store_bank (fun _ => m.A.S) (fun _ => (m.seed ⊔ m.test)ᶜ)).mpr
    (.of_forall fun _ => r.room)
  supply :=
    have rank : Spigot.IsRank m.A.wireMass.op.mass :=
      ⟨m.A.W.rank_nonneg, fun f => (m.A.W.rank_iso f.unop).symm,
        m.A.W.rank_bip, m.A.R.rank_tensor⟩
    c.V.op_spool_supply (fun _ => m.A.wireMass) (fun _ => rank) (fun _ => r.supply)

theorem root_aligned {r} (h : m.toPodium.Aligned r) : (t.root a c).Aligned r :=
  fun X => (tendsto_nhds_unique
    (c.V.tendsto_brew_rank _ ((c.V.bconst m.A) (m.emb X.unop)))
    (tendsto_const_nhds (x := m.A.W.rank (m.emb X.unop)))).trans (h X)


variable {g : Foundry B S} {s : g.Shop}

theorem root_charter (h : m.toPodium.Charter s) : (t.root a c).Charter s where
  ready := h.ready
  official := h.official
  rent := t.root_rent a c h.rent
  aligned := t.root_aligned a c h.aligned

theorem charter (x : Host l y) (h : m.toPodium.Charter s) : (t.here x).Charter s :=
  t.root_charter _ _ h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
