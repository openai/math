module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil

/-!
# Macroscopic pressure laws

For use in F D8–9 on the active chamber of a wage.
These are the elementary calculus laws, together with rules depending on
the encoding:

* parity between host and fresh variations;
* behavior of the tangent solve at zero;
* launch of fresh waves, starting with their full response and retaining
  fresh TT only afterwards.

We also include a consequence for transactions at the pilot:
host receipts that actually pack.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

variable (o : Office b) (j : ℕ)

structure Plank (u : Packet b.page) : Prop where
  cabin : Cabin o (.wage j true) u
  met : u.Met (o.hearth (.wage j true))

structure Floorboard (u : Packet b.page) : Prop extends Plank o j u where
  price : Price b.f u

abbrev billJ (u : Packet b.page) := feeZ b (ticket o u)
abbrev forceJ (u v : Packet b.page) :=
  feeZ b (ticketJet o u (fun _ : Unit => v) Finset.univ)

section
variable {m : Menu}

def AtCart (X : K4) (u v : Packet m) : Prop :=
  ∀ a w, u a (w,X) = v a (w,X)

def ByCart (X : K4) (u v : Packet m) : Prop :=
  ∀ᶠ Y in nhdsZ X, AtCart Y u v

end

/-- First-order rules for pressure and optical bill together with
their linear responses. -/
structure LevelLaw {R : Type} [AddCommGroup R] [Module KC R] [Prices R]
    (P : Packet b.page → R) (L : Packet b.page → Packet b.page → R)
    (loss : ℝ := b.tiny) : Prop where
  zero : P 0 = 0
  add {u v w} : Floorboard o j u → Plank o j v → Plank o j w →
    L u (v+w) = L u v + L u w
  smul {u v} : Floorboard o j u → Plank o j v →
    ∀ c : KC, L u (c • v) = c • L u v
  price {u v q} : Floorboard o j u → Plank o j v → Price q v →
    Price (q - loss) (L u v)
  lip {u u' p} : Floorboard o j u → Floorboard o j u' → Price p (u-u') →
    Price (p - loss) (P u - P u')
  lipL {u u' v p q} : Floorboard o j u → Floorboard o j u' → Plank o j v →
    Price p (u-u') → Price q v →
    Price (q+p - loss) (L u v - L u' v)
  first {u v A p q} : Floorboard o j u → Floorboard o j v → Floorboard o j A →
    Price q v → Price p (u-A) →
    Price (min q p + q - loss) (P (u+v) - P u - L A v)

/-- Both the raw pressure and its projection have chamber properties. -/
structure FloorLaw (P : Packet b.page → Packet b.page)
    (L : Packet b.page → Packet b.page → Packet b.page)
    (loss : ℝ := b.tiny) : Prop extends LevelLaw o j P L loss where
  cabin {u} : Floorboard o j u → Cabin o (.wage j true) (P u)
  cabinL {u v} : Floorboard o j u → Plank o j v → Cabin o (.wage j true) (L u v)
  real {u} : Floorboard o j u → companion u = u → companion (P u) = P u
  realL {u v} : Floorboard o j u → Plank o j v → companion u = u → companion v = v →
    companion (L u v) = L u v
  germ {u u' X} : Floorboard o j u → Floorboard o j u' → ByCart X u u' →
    AtCart X (P u) (P u')
  germL {u u' v v' X} : Floorboard o j u → Floorboard o j u' → Plank o j v → Plank o j v' →
    ByCart X u u' → ByCart X v v' → AtCart X (L u v) (L u' v')
  rear {u u'} {d : PixelSite} : Floorboard o j u → Floorboard o j u' →
    center u = center u' →
    (∀ᶠ X in nhdsZ d.2.2, ∀ l, CartInt l → u.seats (d.1,d.2.1,X) l = u'.seats (d.1,d.2.1,X) l) →
    ∀ l, CartInt l → (P u).seats d l = (P u').seats d l

abbrev tremor (u v : Packet b.page) : Packet b.page :=
  (mold o.rig (.mac none) u (fun _ : Unit => v) Finset.univ).y

/-- Linearized solve of a retained variation. -/
structure Still (u v : Packet b.page) : Prop where
  plank : Plank o j (tremor o u v)
  center : center (tremor o u v) = 0
  tt : tt o (tremor o u v) = v - Kiln.center v
  feedback : (o.hearth (.wage j true)).Feedback (o.rig.furnace (.mac none))
    v.split.2 (tremor o u v) (force o.rig u v)

/-- At zero background, in particular the sound and fee projections. -/
structure Calm (v : Packet b.page) : Prop where
  force : force o.rig 0 v = libra o.rig (center v + tremor o 0 v)
  core : keep .core (forceP o 0 v) = libra o.rig (keep .core v)
  off : off o v = v → off o (forceP o 0 v) = forceP o 0 v

/-- Now release the fresh channel. `w` is what belongs in
the retained variables as the response at first order. -/
structure Ripcord (u seed w : Packet b.page) : Prop where
  fresh : Chalet o (.wage j true) (.fresh j) w
  wave : keep (.host j) (tremor o u w) = 0
  free (a) :
    tremor o u w a =
      seed a + o.rig.dock.horn.ops.C (tremor o u w a) -
      o.rig.dock.horn.ops.T (Clock.osc (force o.rig u w a))

structure Crossbar (u : Packet b.page) (n : ℕ) : Prop where
  past : keep (.host n) (pressure o u) = pressure o u
  pastL {v} : Plank o j v → keep (.host n) v = v →
    keep (.host n) (forceP o u v) = forceP o u v
  newL {v} : Plank o j v → keep (.fresh n) v = v →
    keep (.fresh n) (forceP o u v) = forceP o u v
  bill {v} : Plank o j v → keep (.fresh n) v = v →
    ∀ ⦃p⦄, Walk b p → ∀ a, forceJ o u v a p = 0

/-- Pressure kinematics at a positive choke. -/
structure Bridge : Prop where
  raw : FloorLaw o j (stress o.rig) (force o.rig)
  paid : FloorLaw o j (pressure o) (forceP o)
  bill {p} : Walk b p → ∀ a,
    LevelLaw o j (fun u => billJ o u a p) (fun u v => forceJ o u v a p)
  germ {u u' p} : Walk b p → Floorboard o j u → Floorboard o j u' →
    ByCart (b.ann.pocketChart p) u u' →
    ∀ a, billJ o u a p = billJ o u' a p
  germL {u u' v v' p} : Walk b p →
    Floorboard o j u → Floorboard o j u' → Plank o j v → Plank o j v' →
    ByCart (b.ann.pocketChart p) u u' → ByCart (b.ann.pocketChart p) v v' →
    ∀ a, forceJ o u v a p = forceJ o u' v' a p
  choke {u v} : Floorboard o j u → Plank o j v →
    (∀ ⦃a z⦄, v a z ≠ 0 → Age.Choke o.a j z.2) →
    ∀ ⦃a z⦄, force o.rig u v a z ≠ 0 → Age.Choke o.a j z.2
  parity {u n} : Floorboard o j u → keep (.host n) u = u → Crossbar o j u n
  still {u v} : Floorboard o j u → Plank o j v → tt o v = v → Still o j u v
  calm {v} : Plank o j v → Calm o v

  seed {f} : ((Age.wage j true).showing o.toJar).Contract f →
    (∀ k, f k ≠ 0 → j ≤ k.r.node.date.val) →
    Chalet o (.wage j true) (.fresh j) (o.seed f)
  release {u v} : Floorboard o j u → keep (.host j) u = u →
    Chalet o (.wage j true) (.fresh j) v →
    Ripcord o j u v (primary o.rig j u v)

  zero : Incumbent o j 0
  floor {u} : Incumbent o j u → Floorboard o j u
  cap {u} : Incumbent o j u → Captain o (.wage j true) u
  split {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} {s} :
    Floorboard o j u → (∀ i, Plank o j (v i)) → Finset.Nonempty s →
    Cabin o (.wage j true) (jet o.rig u v s)

/-- Reading the host receipts at pilot. -/
structure Parcel (n : Node b.page) (s : Session o.a) (t : Tags b) : Prop where
  loom {F} : n.kind = .loom → (∀ i, Tender b n.date.val (F i)) →
    ∀ e, Packs o (s.pod n) 0 (Trade.WS o 0 n s t e F)
  owed {f d} : n.kind = .loom → Tender b n.date.val f → Draft o.toJar n s d →
    ∀ i, Packs o (s.pod n) 0 (Trade.KS o 0 n s t i d f)
  feature {F e r arm} : n.kind = .pair → n.prev? = some (r,arm) →
    dims.Feature e → (∀ i, Tender b n.date.val (F i)) →
    Packs o (s.pod n) ((s.pod n).stem r s.parent).word (Trade.WS o 0 n s t e F)

structure Span : Prop where
  bridge {j : ℕ} : 0 < j → j ≤ Rung.steps b.page → Bridge o j
  parcel {n s} : Admitted o.toJar n s → ∀ t, Parcel o n s t

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
