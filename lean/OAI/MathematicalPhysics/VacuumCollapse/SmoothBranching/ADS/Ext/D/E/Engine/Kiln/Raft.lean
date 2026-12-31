module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Truck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso

/-!
# Handling individual packets on the pilot

We will work on both positive and cutting steps here.
The outputs are squarefree coefficients on wave directions driving
the solve at zero background. We will have

* support and pitch addition rules (the solve is especially local
  with full macroscopic retention),
* how to trip the fee sensor,
* how to bring one leg through the release channels.

For F D7–10.

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped Classical

open Fuse

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {m : Menu}

/-- A pitch across all labels. -/
def Sings (f : Packet m) (ζ : K) : Prop :=
  ∀ (d) ⦃l⦄, CartInt l → ∀ t, f.seats (north d t) l = KC.phase (ζ*t) • f.seats d l

variable (o : Office b) (e : Age)

structure Skiff (f : Packet b.page) : Prop where
  wave : (o.hearth e).Wave f
  bd : ∃ r, Price r f
  low : Drafted o e f

section
variable {σ : Type} [Finite σ] (v : σ → Packet b.page) (I : Finset σ)

abbrev flotilla := mold o.rig (.mac none) 0 v I

structure Afloat : Prop where
  support {d l} : CartInt l →
    (Packet.seats (flotilla o v I).y d l ≠ 0 ∨ Packet.seats (flotilla o v I).F d l ≠ 0) →
    ∀ i ∈ I, ∃ᶠ X in nhdsZ d.2.2, ∃ k, CartInt k ∧ (v i).seats (d.1, d.2.1, X) k ≠ 0
  fee {p a} : (∀ i, b.Moving (v i)) → Walk b p →
    feeZ b (ticketJet o 0 v I) a p ≠ 0 →
    ∃ d : PixelSite, d.2.2 = b.ann.pocketChart p ∧ Flash o e 0 v I d 0
  mute : 2 ≤ I.card → Routed (fun _ l => l = 0) (flotilla o v I).y → (flotilla o v I).y = 0
  cabin : e.stage = .late → (∀ i, Cabin o e (v i)) →
    Cabin o e (flotilla o v I).y ∧ Cabin o e (flotilla o v I).F
  chord {ζ : σ → K} : e.stage = .late → (∀ i, Cabin o e (v i)) → (∀ i, Sings (v i) (ζ i)) →
    Sings (flotilla o v I).y (∑ i ∈ I, ζ i) ∧ Sings (flotilla o v I).F (∑ i ∈ I, ζ i)

end

structure Raft : Prop where
  afloat {σ : Type} [Finite σ] {v : σ → Packet b.page} {I : Finset σ} :
    (∀ i, Skiff o e (v i)) → I.Nonempty → Afloat o e v I
  fresh {f} : e.stage = .late → Chalet o e (.fresh e.j) f → Skiff o e f
  pulse {k f} : Prompt o e k f →
    (e.stage = .cut → k.r.node.kind = .star) → k.r.node.kind ≠ .cut →
    let g : Kick o.a := Pi.single k f
    let p := foam o e.j 0 g
    Issued o e (lot k) 0 p ∧ Skiff o e p ∧
    Routed (fun d l => (e.showing o.toJar).Speaks d k ∧ l = k.word) p ∧
    ∀ {σ : Type} [Finite σ] (v : σ → Packet b.page) (i), v i = p →
      let y := mold o.rig (.mac none) 0 v {i}
      (o.hearth e).Feedback (o.rig.furnace (.mac (some e.j))) (o.seed g) y.y y.F

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
