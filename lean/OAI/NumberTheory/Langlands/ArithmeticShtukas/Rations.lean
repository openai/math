module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.Mine
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mineral
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-! Wage notation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open Filter _root_.Topology Epic

namespace Host
variable {Z : Finset ℕ} {σ : Type} (P : Legend.Patch l) (L : Legend l y Z σ)
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)
variable (z : I → Badge → ℕ) (A : Badges)

abbrev anchor (r : Host l y) := r.1.Anchor L.O L.loc Z
abbrev Palm := Vesper.Delight U f (env x)
  (fun g => Terrain.Fits f g ∧ P.OpenAt L g.venue)
  (fun i => anchor L (x i))

structure Wing (a : Posts x) (w : Venues x) (g : Terrain l y) : Prop
    extends Vesper.Welcomes (era U x) f (flat x) a w g where
  fits : Terrain.Fits f g
  opens : P.OpenAt L g.venue
  anchor : ∀ᶠ (j : Ix x) in (era U x).f, anchor L (x j.1) (a j) (w j)

abbrev pier (r : Host l y) {Z' : Finset ℕ} (b : r.Tenant Z') :=
  r.1.pier L.O L.loc r.2.V b

abbrev Tone (v : σ → ℝ) :=
  Tendsto (fun i => L.width (x i).1.base A) U.f (𝓝 v)

end Host

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
variable {Z : Finset ℕ} {σ : Type} (P : Legend.Patch l) (L : Legend l y Z σ)
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)
variable (z : I → Badge → ℕ) (A : Badges)

abbrev ore : Mine (t.cap x z A) L.O.S :=
  Shed.mine _ _ _ _ (fun i => (x i).pier L)

abbrev farmCap (d : Place.Actual B p) (x : I → Host l y)
    (z : I → Badge → ℕ) (A : Badges) (w : Host.Venues x) :=
  Shed.cap B.gears (fun j => ground d (Host.floors x w j)) (fun j => z j.1) A

abbrev farm (d : Place.Actual B p) (L : Legend l y Z σ) (x : I → Host l y)
    (z : I → Badge → ℕ) (A : Badges) (w : Host.Venues x) :
    Mine (farmCap d x z A w) L.O.S :=
  Shed.mine _ _ _ _ (fun _ => L.loc)

abbrev Visible {H : I → ℝ} (pos : ∀ i, 0 < H i) (p : Nugget (t.cap x z A) H) (i : I) : Prop :=
  (t.scene (x i).1.a (x i).2).act.door.On (X := t.baton _ _ (loc B S z A i)) (pos i) (p i)

open Mirror
structure Florin (H : I → ℝ) (a : L.O.Fee) : Prop where
  replays {m : I → Cabin} (j : ∀ i, (m i).Reindex (x i).2)
    {p : Nugget (t.cap x z A) H}
    {q : Nugget (t.cap (fun i => ((x i).1,m i)) z A) H} :
    (∀ᶠ i in U.f, t.Replays (x i) (j i) (L := loc B S z A i) (p i) (q i)) →
    (t.ore L x z A).Catches U H a p →
    (t.ore L (fun i => ((x i).1,m i)) z A).Catches U H a q
  ep (h : t.Valid) {b w g} (wing : Host.Wing P L U f x b w g)
    (pos : ∀ i, 0 < H i) {p : Nugget (t.cap x z A) H}
    {q : Nugget (farmCap d x z A w) (fun j => H j.1)} :
    (∀ᶠ i in U.f, t.Visible x z A pos p i) →
    (∀ᶠ i in U.f, washYear (x i) h (fun j => b ⟨i,j⟩) (pos i)
      (L := loc B S z A i) (p i) = t.pave (x i) (fun j => q ⟨i,j⟩)) →
    (t.ore L x z A).Catches U H a p →
    (farm d L x z A w).Catches (Host.era U x) (fun j => H j.1) a q
  reach {r} (reach : (t.ore L x z A).Reaches U H a r) (ε : ℝ) (pos : 0 < ε) :
    ∃ b w g, Host.Wing P L U f x b w g ∧
      (farm d L x z A w).Reaches (Host.era U x) (fun j => H j.1) a (r-ε)

structure Gold (v : σ → ℝ) : Prop where
  florin {H : I → ℝ} (pos : ∀ i, 0 < H i) {a} :
    L.O.Valid a → Admits U H a → t.Florin P L U f x z A H a
  mineral [U.CI] {g : I → Gear} {X} (s : Shipment g X (t.cap x z A)) :
    s.Mineral U L.O v (t.ore L x z A).store
  seen [U.CI] {g : I → Gear} {X} (s : Shipment g X (t.cap x z A)) {a}
    (room : (s.crate (t.ore L x z A).store U).Room a) :
    ∃ p : Nugget (t.cap x z A) (Shipment.depth g),
      (∀ i, t.Visible x z A (fun i => (g i).c.pos) p i) ∧
      (s.crate (t.ore L x z A).store U).Full a (s.coin p)

structure AmberGold (l : S.Scope p) (y : ℕ → S.QuakeShape) (P : Legend.Patch l) :
    Prop extends t.Amber l y where
  gold {I : Type} {Z σ} {L : Legend l y Z σ} {U : UFrame I} {f x z A} :
    Host.Palm P L U f x → Terrain.On U f A z → A.slots.card = 1 → A.slots = Z →
    ∃ v, Host.Tone L U x A v ∧ t.Gold P L U f x z A v

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
