module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Packet closures at an axial office

The high contract providing the `Clasp` toolkit, plus `Awning`.

## Moving the observations

Some extensions of the clasp laws.

In particular, if we observe a booth value on two seats, a single
axial phase change will account for the difference in the readings.
Useful also for readings on arbitrary partial subsets of a transaction,
whose charges and labels need not even be eligible for the debt codec.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
namespace Kiln
open ZoomCalc Place Aurora

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} (o : Office b)

structure StepAt (p : Pod o.toJar)
    (d : PixelSite) (ξ : K) (k : KV 4) (d' : PixelSite) (ξ' : K) (k' : KV 4)
    (t : K) : Prop where
  bar :
    KC.phase (p.phase ξ' (b.fly d'.1 k')) =
      KC.phase (p.ζ * b.mz * t) * KC.phase (p.phase ξ (b.fly d.1 k))
  ray {r x} : p.Title r x →
    KC.phase (o.a.note p.c r x ξ' (b.fly d'.1 k')) =
      KC.phase (o.a.coin p.c r x * t) * KC.phase (o.a.note p.c r x ξ (b.fly d.1 k))
  measure {f} : Cabin o p.age f → ∀ (l) (χ),
    (∀ u z, f.seats (north u z) l = KC.phase (χ * z) • f.seats u l) →
    ∀ (g : Form),
    g.toGlass o.a p.c k' (f.seats d' l) =
      KC.phase (χ * t) • g.toGlass o.a p.c k (f.seats d l)

/-- Extending mobility and support through a calendar, and a decomposition
into label projections. -/
structure Awning : Prop where
  vault (X) : ∀ᶠ Y in nhdsZ X, Vault o Y ↔ Vault o X
  choke (X) : b.Lit X → ∀ {j}, j ≤ Rung.steps b.page →
    ∀ᶠ Y in nhdsZ X, Age.Choke o.a j Y ↔ Age.Choke o.a j X
  reaches {p : Pod o.toJar} : p.Right → ∀ X,
    ∀ᶠ Y in nhdsZ X, ∀ a θ, p.Reaches (a, θ, Y) ↔ p.Reaches (a, θ, X)
  steel {e : Age} : e.Valid b → e.stage = .late → ∀ X,
    ∀ᶠ Y in nhdsZ X, ∀ w, CartInt w →
      coin o Y (eh w) = coin o X (eh w) ∨
        ∀ f, Cabin o e f → ∀ a, Clock.mode (f a) w Y = 0
  north_reach {p : Pod o.toJar} : p.Right → ∀ {d ξ k}, p.Reach d ξ k → ∀ t,
    p.Reach (north d t) ξ k ∧ p.atBooth (north d t).1 ξ k = p.atBooth d.1 ξ k
  north_note {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x →
    ∀ {d ξ k}, p.Reach d ξ k →
    coin o d.2.2 (p.stem r x).code = o.a.coin p.c r x ∧
    KC.phase (o.a.note p.c r x ξ (b.fly d.1 k)) =
      KC.phase (o.a.note p.c r x ξ (o.toJar.here p.c d)) ∧
    ∀ t, KC.phase (o.a.note p.c r x ξ (b.fly (north d t).1 k)) =
      KC.phase (o.a.coin p.c r x * t) * KC.phase (o.a.note p.c r x ξ (b.fly d.1 k))
  speaks {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x → ∀ {d}, p.Reaches d →
    (p.age.showing o.toJar).Speaks d (p.stem r x)
  pane {p : Pod o.toJar} : p.Right → ∀ {r x}, p.Title r x → ∀ {d ξ k}, p.Reach d ξ k →
    (o.vignette.view d.2.2 (p.stem r x).code).jac = (o.a.paneJac p.c k).map KC.ofK
  label {s : Show o.toJar} : s.Sound → ∀ {d k}, s.Speaks d k → ∀ t,
    (o.vignette.view d.2.2 k.code).label ((o.vignette.view d.2.2 k.code).emit t) = t
  step {p : Pod o.toJar} : p.Right →
    ∀ {d ξ k d' ξ' k'}, p.Reach d ξ k → p.Reach d' ξ' k' →
    p.atBooth d.1 ξ k = p.atBooth d'.1 ξ' k' →
    ∃ t, StepAt o p d ξ k d' ξ' k' t
  picks {e : Age} {f} : e.Valid b → e.stage = .late → Cabin o e f →
    ∃ (t : Tablet) (l : t → Label b.page),
      Lifts l ∧ (∀ i, CartInt (l i)) ∧ f = packetSum (fun i => pick (l i) f)

end Kiln
end

open ZoomCalc

/-- Cabin laws, codec and geometry, for accredited eras. -/
class Kiln.ClaspTheory [Request] [Design] [Forecast] [Size] [Place.Socket] [Charter] : Prop where
  clasp [Zoom] {i z o} : Office.Honest i z o → Kiln.Clasp o
  awning [Zoom] {i z o} : Office.Honest i z o → Kiln.Awning o

namespace Office.Honest

export Kiln.ClaspTheory (clasp awning)

end Office.Honest

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
