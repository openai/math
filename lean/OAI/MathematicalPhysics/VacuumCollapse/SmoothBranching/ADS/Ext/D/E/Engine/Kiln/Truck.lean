module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Kettle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen

/-!
# Carrying solves through restricted chambers

In aperture calculations (F.D8–10) we restrict support and
need a solver that does not re-infect particular slots.

* A Mesh condition for routing the allowed support.
* A specific quarantine that suppresses pure G slots.
* Transfers with and into the wall experiment.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {m : Menu} {b : Book}

def Routed (ok : PixelSite → Label m → Prop) (f : Packet m) : Prop :=
  ∀ ⦃d l⦄, CartInt l → f.seats d l ≠ 0 → ok d l

namespace Routed

variable {ok : PixelSite → Label m → Prop} {f g : Packet m}

theorem zero : Routed ok 0 := fun _ _ _ h => (h (by rw [seats_zero]; rfl)).elim

theorem out (hf : Routed ok f) {d l} (hl : CartInt l) (h : ¬ ok d l) : f.seats d l = 0 :=
  by_contra fun hn => h (hf hl hn)

theorem add (hf : Routed ok f) (hg : Routed ok g) : Routed ok (f+g) := by
  intro d l hl ne
  by_contra h
  exact ne (by rw [linear_seats.map_add, Pi.add_apply, Pi.add_apply, hf.out hl h, hg.out hl h,
    add_zero])

theorem smul (hf : Routed ok f) (c : KC) : Routed ok (c • f) := by
  intro d l hl ne
  by_contra h
  exact ne (by rw [linear_seats.map_smul, Pi.smul_apply, Pi.smul_apply, hf.out hl h, smul_zero])

end Routed

variable (o : Office b) (e : Age)

/-- A quarantine. At a positive step it automatically holds for
Cabin waves; at a cutting step we specialize to untagged slots. -/
def penNib (d : PixelSite) (l : Label b.page) : Prop :=
  if e.stage = .cut then l.2 = 0 else l = 0 ∨ Vault o d.2.2

abbrev Drafted (f : Packet b.page) := Routed (penNib o e) f

section

variable (F : Batch o.a)

abbrev kilnWall (I : Finset Part) :=
  (F.moonPack o 0).grit o.rig I

/-- Can compare Moon experiments to a wall solve, provided we already
have a support rule (for higher coefficients) excluding slots where
the two types of retention act differently. -/
structure Thatch : Prop where
  one (i) :
    let y := kilnWall o F {i}
    (o.hearth e).Feedback (o.rig.furnace .wall) (o.seed (F i)) y.y y.F
  next {I} : 2 ≤ Finset.card I →
    let y := kilnWall o F I
    (∀ d {l : Label b.page}, CartInt l → (l.1 = 0 ∨ (I ≠ Finset.univ ∧ l.1.Single)) →
      Packet.seats y.y d l = 0 ∧ Packet.seats y.F d l = 0) →
    (∀ a ⦃k⦄, CartInt k → eh k = 0 →
      Clock.mode (y.y a) k = 0 ∧ Clock.mode (y.F a) k = 0) ∧
    (I ≠ Finset.univ → (o.hearth e).Feedback (o.rig.furnace .wall) 0 y.y y.F)

end

omit [Place.Socket] in
/-- A coefficient only sees the directions in its list. -/
theorem mold_on (r : Rig (Fin (G.dim m))) (t : Ret) (u : Packet m)
    {σ : Type} [Finite σ] {v v' : σ → Packet m} {I : Finset σ}
    (h : ∀ i ∈ I, v i = v' i) :
    mold r t u v I = mold r t u v' I := by
  unfold mold Furnace.response
  simp_rw [Butterfly.variation_congr_dir _ _
    (show ∀ i ∈ I, (v i).split = (v' i).split from fun i hi => congrArg Packet.split (h i hi))]

def Rigging (ok : PixelSite → Label b.page → Prop) (H : Air → OP (Fin (G.dim b.page))) :=
  ∀ ⦃d : PixelSite⦄ ⦃q l⦄, (d.2.2,q) ∈ o.oracle.Ω → CartInt l →
    seat (fun z => H z.1 (z.2.1,z.2.2,q)) d l ≠ 0 → ok d l

structure Carried (ok : PixelSite → Label b.page → Prop)
    (Y : Output (Fin (G.dim b.page))) : Prop where
  y : Routed ok Y.y
  den : Routed ok Y.F
  buzz : Routed ok (buzz o.rig (.mac none) Y.y)
  beam : Rigging o ok Y.H
  ray (ℓ) : Rigging o ok (Y.G ℓ)

/-- Screen for labels respecting transport along the relevant rails. -/
structure Mesh {j : Jar b} (s : Show j) (t : Ret) (ok : PixelSite → Label b.page → Prop) :
    Prop where
  zero (d) : ok d 0
  add {d l l'} : CartInt l → CartInt l' → s.Admits d l → s.Admits d l' →
    ok d l → ok d l' → ok d (l+l')
  fixed : ∃ r, ∀ ⦃x y⦄, Price r (y - x) → ∀ a θ, ok (a,θ,x) = ok (a,θ,y)
  band {x y} : Price (101*b.d) (y - x) → ∀ a θ θ' k, ok (a,θ,x) (0,k) ↔ ok (a,θ',y) (0,k)
  ride {d d' k} : Ride s t d d' k → CartInt k.word → s.Admits d k.word →
    s.Admits d' k.word → ok d' k.word → ok d k.word

/-- Quarantine through retention or release at the current date. -/
structure Oar : Prop where
  cabin {f} : e.stage = .late → Cabin o e f → Drafted o e f
  seed {F} : (e.showing o.toJar).Contract F →
    (∀ k, F k ≠ 0 → e.j ≤ k.r.node.date.val ∧ (e.stage = .cut → k.r.node.kind = .star)) →
    Drafted o e (o.seed F)
  primary {u v} : Kindling b (o.hearth e) u → MetB (o.hearth e) v →
    Drafted o e u → Drafted o e v → Drafted o e (primary o.rig e.j u v)
  filter {u} : Kindling b (o.hearth e) u → Drafted o e u →
    ∀ d, (d = none ∨ d = some e.j) →
      o.Filtered (e.showing o.toJar) .warm d (u.spill o.oracle.venue)
  y_hushed {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} :
    Kindling b (o.hearth e) u → (∀ i, MetB (o.hearth e) (v i)) →
    Drafted o e u → (∀ i, Drafted o e (v i)) →
    ∀ I, Hushed (mold o.rig (.mac (some e.j)) u v I).y

structure Truck : Prop where
  mesh {s : Show o.toJar} {t ok} : s.Valid → t ≠ .full → Mesh s t ok →
    ∀ {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} {I},
      Kindling b (o.house s .warm) u → (∀ i, MetB (o.house s .warm) (v i)) →
      Routed ok u → (∀ i ∈ I, Routed ok (v i)) →
      Carried o ok (mold o.rig t u v I)
  base {e : Age} : e.Valid b → e.stage ≠ .idle → Oar o e
  wall {e : Age} {F : Batch o.a} {d} : e.Valid b → e.stage = .cut →
    F.Good o.toJar e → F.Night d → Thatch o e F

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
