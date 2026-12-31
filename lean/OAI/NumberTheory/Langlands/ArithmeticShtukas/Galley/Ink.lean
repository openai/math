module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.Bight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Album

/-!
# Inking a dock

ABI for enhanced lights with declared readouts at every illuminated
tick. Works even for compressed-storage readouts: the print is taken
at any chosen bay. `InkLaw` is the seam asserting successful activation
for every aperture opening on a ready dock.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

open Brine

/-- Readiness for the year APIs. -/
structure Dock.Open (b : Dock z F L) : Prop where
  valid : L.Valid
  ready : b.scene.Ready
  watch : ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (a : Aperture z F d), a.Opens b

/-- Explicit seed graph. -/
@[instance_reducible] def Bow.names (z : Bow x) (F L) :
    (z.plate F L).graph.Map (z.seeds F L) :=
  ⟨z.name F L, fun e => e⟩

abbrev Dock.batch (b : Dock z F L) :=
  b.gen.pre (z.names F L)

variable [Db.Law]

namespace Brine

variable (x : Brine K S U)

@[instance_reducible] def heart : Heart where
  C := x.E

abbrev metal : Metal :=
  ⟨x.C, Db.price x.E⟩

@[instance_reducible] def mint : Mint x.heart where
  metal := x.metal
  lift := Db.unit x.E

/-- A return stroke: move detector arrows into the bay. -/
@[instance_reducible] def haul (m : S.Move) : Press.Recipe x.Ws x.Ws where
  obj V := V
  map := x.Ws.stored.move (U.std m)

omit [Db.Law] in
theorem lawful_haul (m : S.Move) : (x.haul m).Lawful :=
  ⟨fun _ => x.Ws.stored.move_aid .., fun _ _ => x.Ws.stored.move_seq ..,
    fun _ _ => x.Ws.stored.move_add ..⟩

abbrev draft (m : S.Move) : (x.haul m).Fit (x.haul m).stir :=
  (x.haul m).dye (x.lawful_haul m)

theorem shows_haul (m : S.Move) :
    (DMap.mk (x.haul m).stir).Shows x.metal.price x.metal.price 1 :=
  Press.Recipe.Fit.shows (x.draft m) one_pos (fun _ => (one_mul _).symm)

end Brine

namespace Aperture

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    (a : Aperture z F d) (b : Dock z F L)

structure Ray where
  j : Light b.D x.metal d
  mark (y : z.Y F L) (V : x.Spool) (t : Line ℚ d) :
    wearing (V ⊗ₒ a.page y t) ⟶ (j.eval t.level).obj (b.cell y V)

instance : Nonempty (Ray a b) :=
  ⟨⟨Classical.ofNonempty, fun _ _ _ => 0⟩⟩

variable (m : S.Move)

/-- Correct all the way out to the tick: the values of mark off the
declared domain do not matter. -/
structure Works (r : Ray a b) : Prop where
  shines : Light.Shines r.j (Lab.orthant F) a.stencil b.price 1
  iso (y V t) : a.Sees y t → IsIso (r.mark y V t)
  tick (y V) {t t'} (k : t ⟶ t') : a.Sees y t → a.Sees y t' →
    dye (x.Ws.F.map (V ◁ₐ a.tick y k)) ≫ r.mark y V t' =
      r.mark y V t ≫ (Probe.lines (r.j.h.obj (b.cell y V))).map k
  edge {u v} (e : z.Edge F L u v) (t) : a.Sees u.y t → a.Sees v.y t →
    dye (a.stroke m (Bow.read e) t) ≫ r.mark v.y v.X t =
      r.mark u.y u.X t ≫ (r.j.eval t.level).map (b.batch.map e)

def ray : Ray a b := Classical.epsilon (a.Works b m)

def light : Light b.D x.metal d := (a.ray b m).j

abbrev lamp : Enh b.D (Probe.cat ℚ d x.C) := (a.light b m).rep

def ink (y : z.Y F L) (V : x.Spool) (t : Line ℚ d) :
    wearing (V ⊗ₒ a.page y t) ⟶
      ((a.lamp b m).ob (b.cell y V)).ob (corner d t.level) :=
  (a.ray b m).mark y V t

structure Inked : Prop where
  opens : a.Opens b
  works : a.Works b m (a.ray b m)

abbrev snapshot (t : Line ℚ d) : b.D.Obj ⥤ x.C.Obj :=
  { (a.light b m).eval t.level with
    obj X := ((a.lamp b m).ob X).ob (corner d t.level) }

instance (t : Line ℚ d) : (a.snapshot b m t).Additive :=
  inferInstanceAs ((a.light b m).eval t.level).Additive

/-- A return ticket. -/
structure Ticket where
  iso : ((x.haul m).stir.post (shape ℚ d)).comp (a.lamp b m) ≅ a.lamp b 1
  pays (y V t) : a.Sees y t →
    ((x.draft m).cmp _).hom ≫ (x.haul m).stir.h.map (a.ink b m y V t) ≫
      atV (atV iso.hom (b.cell y V)) (corner d t.level) = a.ink b 1 y V t

namespace Inked
variable {a b m} (h : a.Inked b m)
include h

theorem shines : Light.Shines (a.light b m) (Lab.orthant F) a.stencil b.price 1 :=
  h.works.shines

theorem iso (y V t) : a.Sees y t → IsIso (a.ink b m y V t) := h.works.iso y V t

theorem tick (y V) {t t'} (k : t ⟶ t') : a.Sees y t → a.Sees y t' →
    dye (x.Ws.F.map (V ◁ₐ a.tick y k)) ≫ a.ink b m y V t' =
      a.ink b m y V t ≫ (Probe.lines ((a.lamp b m).ob (b.cell y V))).map k :=
  h.works.tick y V k

theorem edge {u v} (e : z.Edge F L u v) (t) : a.Sees u.y t → a.Sees v.y t →
    dye (a.stroke m (Bow.read e) t) ≫ a.ink b m v.y v.X t =
      a.ink b m u.y u.X t ≫ (a.snapshot b m t).map (b.batch.map e) :=
  h.works.edge e t

theorem send {y y' V V'} (f : z.Arrow F L ⟨y, V⟩ ⟨y', V'⟩) (t) :
    a.Sees y t → a.Sees y' t →
      dye (a.stroke m f t) ≫ a.ink b m y' V' t =
        a.ink b m y V t ≫ (a.snapshot b m t).map (b.send f) :=
  h.edge (z.write F L f) t

end Inked

abbrev canvas :=
  ((Press.soak x.Ws).probed d).pre (a.lamp b m).h

abbrev time :=
  ((Press.soak x.Ws).time d).pre (a.lamp b m).h

namespace Inked
variable {a b m} (h : a.Inked b m)
include h

/-- The frame on the whole plate. -/
@[instance_reducible] def frame :
    Press.Frame (a.canvas b m) (a.photo m L) b.batch where
  tag u := ⟨fun t => a.ink b m u.y u.X (bundle d t),
    (show ∀ᶠ t in atTop, a.Sees u.y (bundle d t) from h.opens.high u.y).mono
      fun _ => h.iso _ _ _⟩
  edge {u v} e :=
    (show ∀ᶠ t in atTop, a.Sees u.y (bundle d t) ∧ a.Sees v.y (bundle d t) from
      (h.opens.high u.y).and (h.opens.high v.y)).mono fun _ k => h.edge e _ k.1 k.2

theorem ticks : h.frame.Ticks (a.time b m) (a.clock m L) := by
  intro u
  have p : ∀ᶠ t in atTop, a.Sees u.y (bundle d t) := h.opens.high u.y
  exact ((Press.high_left p).and (Press.high_right p)).mono fun _ g f => h.tick u.y u.X f g.1 g.2

theorem lit (y V) : (a.light b m).Lit (b.cell y V) := by
  have p : ∀ᶠ t in atTop, a.Sees y (bundle d t) := h.opens.high y
  refine p.mono fun i hi => ?_
  have := h.iso y V _ hi
  let e := asIso (a.ink b m y V (bundle d i))
  have g := Db.lands x.E (x.Ws.F (V ⊗ₒ a.page y (bundle d i)))
  exact ⟨Cuts.high_iso _ g.1 e, Cuts.low_iso _ g.2 e⟩

theorem certain [PricingAPI] [PrismLaw] (good : x.metal.Good) :
    (a.canvas b m).Certain b.batch where
  checks u v := fun _ _ =>
    h.shines.detect good h.opens.cover (h.lit u.y u.X) (h.lit v.y v.X)
  reflects u v := fun {_} =>
    h.shines.iso good h.opens.cover (h.lit u.y u.X) (h.lit v.y v.X) _

end Inked
end Aperture

/-- The activation seam (conditional on the Db and Serre laws used
in signatures). No horizontal input. -/
class InkLaw : Prop where
  good {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [U.CI]
    [Serre.Available.{0}] [Db.Law] (x : Brine K S U) : x.mint.Good 1
  start {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [U.CI]
    [Serre.Available.{0}] [Db.Law] [S.Pulls] {x : Brine K S U} {z : Bow x}
    {F : Face} {L : Layout S} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {b : Dock z F L} {m : S.Move} :
    a.Opens b → b.scene.Ready → Bay L m → a.Inked b m ∧ Nonempty (a.Ticket b m)

variable [InkLaw] [U.CI]

theorem Brine.good (x : Brine K S U) : x.metal.Good :=
  (InkLaw.good x).metal

variable [S.Pulls] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {b : Dock z F L} {m : S.Move}

theorem Aperture.Opens.inked (o : a.Opens b) (r : b.scene.Ready)
    (hm : Bay L m) : a.Inked b m := (InkLaw.start o r hm).1

def Aperture.Opens.ticket (o : a.Opens b) (r : b.scene.Ready)
    (hm : Bay L m) : a.Ticket b m := (InkLaw.start o r hm).2.some

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
