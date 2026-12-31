module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Brunch
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Routing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.Staging
public import OAI.NumberTheory.Langlands.LatticeModifications.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet

/-!
# Earthward lifts

One interface for a move of an Era ship through a real appointment to a staged
Actual. Movie moves Rates according to Booking. Lights and weathering hypotheses
not part of a lift. The `Landed` credential supplies all-epoch staging,
aligned actor information for an escrow and slot-route compatibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

open Emission Rush

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {d : Donor W.T.K}
  {x : Ship W.store (W.gsys S s).op}

structure Lift (y : s.Packet) (hd : d.p ∉ g.S₀) (x : Ship W.store (W.gsys S s).op)
    (v : I → x.View) (b : U.Branch V) where
  k : J → s.Packet → ℤ
  z : J → Cyc.Pt d.p
  w : J → ℝ
  jump : Shift (x.years W.shop v) (staged b) ((W.Q d hd).film.finalYears w)

namespace Lift

variable {y : s.Packet} {hd : d.p ∉ g.S₀} {v : I → x.View} {b : U.Branch V}
  (L : Lift y hd x v b)

abbrev terrain (p : Spark g) (j : J) :=
  g.coast (W.scope d hd) y (L.k j) (L.z j) p.colors

abbrev look (j : StageIdx J) := W.visa d (L.w j.1)

variable [(W.T.levelLock S).CanFold]

/-- The passive junction appropriate to the canoe with this lag/fog data, staged. -/
abbrev crossing (hs : d.p ∉ S) :=
  (W.mic d hd S hs).r.tides (staged b) y (L.k ∘ Sigma.fst) (L.z ∘ Sigma.fst)

/-- Crossing compatibility with an unstaged mission. -/
lemma rel {hs : d.p ∉ S} {i : I}
    {X} {p : (W.gsys S s).pred X} {q}
    (h : ((W.mic d hd S hs).r.tides b y L.k L.z i).rel p q) :
    (L.crossing hs i).rel p (q ∘ Sigma.fst) :=
  Tendsto.comp h ((stageStep V).tendsto_after _)

variable [Reamp.{0}]

structure Guided (hs : d.p ∉ S) : Prop where
  sound : Nub.SoundOver b y L.k L.z
  far : b.Far L.w
  lit : L.jump.Ignited (x.buttons W.shop v) (fun j => (W.Q d hd).dials (L.w j.1))
  goes {p : Spark g} {A : Face} :
    p.Short → p.face ⊆ A → L.jump.Goes ((W.G S s).workPatch p A)
      ((W.Q d hd).film.finalPatch (L.terrain p)) A (fun _ => 1)
  aligns : ∀ᶠ i in U.f,
    (L.crossing hs i).Valid ((staged b).over i) ∧ ∃ t,
    Tailor.Cursor W.shop x.tailor (v i) (fun j => (L.look j).y) (fun j => (L.look j).v)
      t (L.crossing hs i) ∧
    t.Open ((staged b).over i) ∧
    t.Permit ((staged b).over i) ∧
    L.jump.coil i = t.coil ((staged b).over i)
  adjusts (r : Routing x W.routes) :
    L.jump.Adjusts (fun _ => r.route) (fun _ => W.highway d.p d.eval)

structure Landed (hs : d.p ∉ S) : Prop extends L.Guided hs where
  finale {p : Spark g} {A : Face} :
    p.Short → p.face ⊆ A →
    (W.Q d hd).film.Finale ⊤ (fork b ⊤) (x.buttons W.shop v) (W.Q d hd).dials
      g.dimensions ((W.G S s).workPatch p A) A (L.terrain p) L.w L.jump (fun _ => 1)

end Lift

variable [Reamp.{0}]

/-- Era light at one ship. The second conclusion specializes to any supported
deck in order to supply Morning warranties, beyond age. -/
structure Lights (x : Ship W.store (W.gsys S s).op) (U : UFrame I) (v : I → x.View) :
    Prop where
  dawn {p : Spark g} {A : Face} : p.Short → p.face ⊆ A →
    (x.years W.shop v).Dawn U (x.buttons W.shop v) g.dimensions ((W.G S s).workPatch p A) A
  day {p : Spark g} {A : Face} : p.Short → p.face ⊆ A →
    ∀ {D : Deck U}, D.Under A →
      Lander.Sunlit (W.bg.fuel g.setup) (x.actors W.shop I) v D ((W.G S s).workPatch p A)
        (fun _ => Schedule.prefab 0 p.colors)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
