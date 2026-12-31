module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-!
# Billing a cup: the era display agrees with aperture probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

abbrev Port.bill (p : Port x T) (m : T.Records) (F : Face) (L : Layout S) :=
  ((p.years L).stage U).bill F m

/-- Age somewhere in the deck. -/
def Port.Ripe (p : Port x T) (m : T.Records) (F : Face) (L : Layout S) : Prop :=
  ∃ btn h deck, (p.years L).Age U btn h deck F m

namespace Cup.Good
variable (g : a.Good L)
local notation "B" => p.bill m F L

theorem live (v : (B).seeds.Obj) (t : Line ℚ d) :
    (B).roll.live v (g.tick t) ↔ (a.aperture.rig L).live v t := by
  change F.White ((B).plate _ _).tag.width ↔ _
  change F.White ((0 + v.1.1.width) + (a.ruler.tag t).width) ↔ _
  rw [zero_add, g.width]
  rfl

open DG

variable [RoofLaw] (c : Seal.Mode) (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (p.bill m F L).reader.heart)
local notation "b" => p.dock m F L c

abbrev pencil : (B).test.Pencil d s := g.calibrated.pencil

/-- Probe on the era dock given by the canonical studio lamp. -/
abbrev lamp : Light (b).D Y.metal d :=
  (B).studio.lamp F.cone c Y g.pencil

/-- Canonical comparison on any tick, live or not. -/
abbrev peg (t : Line ℚ d) :
    Light.trace (g.lamp c Y) t ≅ (B).studio.seen F.cone c Y (g.tick t) :=
  (B).studio.lampTrace F.cone c Y g.pencil t

structure Steeped : Prop where
  shines {r} (h : Y.Good r) : Light.Shines (g.lamp c Y) F.cone s (b).price r
  frame (l : (B).studio.Sightline F.cone c Y) :
    ∃ w : Light.Frame (g.lamp c Y) ((a.aperture.rig L).roll.post Y.up) (b).gen,
      ∀ i t u, w.iso i t u =
        (g.peg c Y t).app _ ≪≫ l.iso i (g.tick t) ((g.live i t).mpr u)

end Cup.Good

open DG

/-- Full-face transport: both cover and entry of tubes.
The entry hypothesis supplies the positive high-line property. -/
structure Wash {σ : Type} [Finite σ] {F : Face} (s : Lab.Stencil σ F) : Prop where
  cover : s.Covers F.cone
  enters : s.route.Enters (Lab.orthant σ) F.cone

/-- Consequences of ripeness, including apertures from good cups opening. -/
structure Brewed (p : Port x T) (m : T.Records) (F : Face) (L : Layout S)
    (c : Seal.Mode) : Prop where
  ready : (p.dock m F L c).scene.Ready
  sightline {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (p.bill m F L).reader.heart} {r} (y : Y.Good r) :
    Nonempty ((p.bill m F L).studio.Sightline F.cone c Y)
  steeped [RoofLaw] {σ : Type} [Fintype σ] {s : _} {d : σ → ℕ} {a : Cup p m F s d} (g : a.Good L) (Y) :
    g.Steeped c Y
  opens {σ : Type} [Fintype σ] {s : _} {d : σ → ℕ} {a : Cup p m F s d} (g : a.Good L)
    (wash : Wash s) : a.aperture.Opens (p.dock m F L c)

class BrewLaw : Prop where
  brewed {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {T : Theme I} {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
    (age : p.Ripe m F L) (c) : Brewed p m F L c

variable [BrewLaw]

theorem Port.Ripe.brewed (age : p.Ripe m F L) (c) : Brewed p m F L c :=
  BrewLaw.brewed age c

theorem Cup.Good.opens (g : a.Good L) (age : p.Ripe m F L) (wash : Wash s) (c) :
    a.aperture.Opens (p.dock m F L c) :=
  (age.brewed c).opens g wash

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
