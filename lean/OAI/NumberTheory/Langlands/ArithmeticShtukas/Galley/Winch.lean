module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel

/-!
# The winch

Insert a payload at the right, transporting cell arrows according to
`Wind`. Prices translate with the width of insertion.

`WinchLaw` is the vertical seam; it asserts activation when there are
opening apertures compatible with this insertion.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

namespace Winch

variable (w : Winch z F L N) (A : Dock z F L) (D : Dock z F N)
    {v u : z.Y F L} {X Y : x.Spool}

abbrev load (v) (X) := D.cell (w.word v) (w.wire X)

@[instance_reducible] def append (f : x.Ws.arr X Y) :
    x.Ws.arr (w.wire X) (w.wire Y) :=
  match w with
  | .boost .. => f
  | .lay _ P | .insert _ _ P => x.Ws.A.wr f P

def take (f : x.Ws.arr X Y) := w.append (x.Ws.stored.move (U.std w.wind.ν) f)

theorem stored {f : x.Ws.arr X Y} (hf : StoredHere L f) :
    StoredHere N (w.take f) := by
  have h : StoredHere N (x.Ws.stored.move (U.std w.wind.ν) f) :=
    (hf.move _).mono (U.std_le.mpr w.wind.holds)
  cases w with
  | boost => exact h
  | lay | insert => exact h.wr _

/-- Conditions for running the winch. -/
structure Clear : Prop where
  port : A.Open
  starboard : D.Open
  le : A.mode ≤ D.mode
  watch : ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (a : Aperture z F d),
    a.Opens D ∧ (w.inlet a).Opens A

theorem clear {w : Winch z F L N} {A D}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {a : Aperture z F d}
    (port : Dock.Open A) (star : Dock.Open D) (le : A.mode ≤ D.mode)
    (o : a.Opens D) (i : (w.inlet a).Opens A) :
    w.Clear A D :=
  ⟨port, star, le, _, _, _, _, o, i⟩

structure Raise where
  q : Enh A.D D.D
  line (v : z.Y F L) (X : x.Spool) : q.ob (A.cell v X) ⟶ w.load D v X

instance : Nonempty (w.Raise A D) :=
  ⟨⟨(Classical.ofNonempty : A.D ⟶ D.D).rep, fun _ _ => 0⟩⟩

structure Works (r : w.Raise A D) : Prop where
  shows : 0 < w.weight → A.scene.Runs A.mode (D.price ∘ w.forward) w.weight (DMap.mk r.q)
  zero : w.weight = 0 → ∀ C, Limits.IsZero (r.q.ob C)
  iso (v : z.Y F L) (X : x.Spool) : IsIso (r.line v X)
  edge {i j} (e : z.Edge F L i j) :
    r.q.h.map (A.batch.map e) ≫ r.line j.y j.X =
      r.line i.y i.X ≫ D.send (w.turn (Bow.read e))

def raise : w.Raise A D := Classical.epsilon (w.Works A D)

def send : Enh A.D D.D := (w.raise A D).q

def line (v) (X) : (w.send A D).ob (A.cell v X) ⟶ w.load D v X :=
  (w.raise A D).line v X

structure Tight : Prop where
  clear : w.Clear A D
  works : w.Works A D (w.raise A D)
  takes (v : z.Y F L) {X Y : x.Spool} {f : x.Ws.arr X Y} : StoredHere L f →
    (w.send A D).h.map (A.parcel v f) ≫ w.line A D v Y =
      w.line A D v X ≫ D.parcel (w.word v) (w.take f)

namespace Tight

variable {w A D} (h : w.Tight A D)
include h

theorem iso (v) (X) : IsIso (w.line A D v X) := h.works.iso v X

@[instance_reducible] def grip (v) (X) :
    (w.send A D).ob (A.cell v X) ≅ w.load D v X :=
  have := h.iso v X
  asIso (w.line A D v X)

theorem grip_hom (v) (X) : (h.grip v X).hom = w.line A D v X := rfl

theorem edge {i j} (e : z.Edge F L i j) :
    (w.send A D).h.map (A.batch.map e) ≫ w.line A D j.y j.X =
      w.line A D i.y i.X ≫ D.send (w.turn (Bow.read e)) :=
  h.works.edge e

theorem turns (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    (w.send A D).h.map (A.send f) ≫ w.line A D u Y =
      w.line A D v X ≫ D.send (w.turn f) :=
  h.edge (z.write F L f)

theorem shows (pos : 0 < w.weight) {p} (hp : p ∈ (Lab.orthant F).tube) :
    (DMap.mk (w.send A D)).Shows (A.price p) (D.price (w.forward p)) w.weight :=
  h.works.shows pos hp

theorem zero (e : w.weight = 0) (C) : Limits.IsZero ((w.send A D).ob C) :=
  h.works.zero e _

end Tight

variable {A D}

theorem clear_lay (o : A.Open) (P : x.Spool) :
    (lay (Wind.id L) P).Clear A A := by
  obtain ⟨_, _, _, _, i⟩ := o.watch
  exact clear o o le_rfl i i

end Winch

/-- Vertical winch seam. -/
class WinchLaw : Prop where
  holds {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    [S.Pulls] [U.CI] {x : Brine K S U} {z : Bow x} {F : Face} {L N : Layout S}
    {A : Dock z F L} {D : Dock z F N} {w : Winch z F L N} :
    w.Clear A D → w.Tight A D

theorem Winch.Clear.tight [WinchLaw] [S.Pulls] [U.CI]
    {w : Winch z F L N} : w.Clear A D → w.Tight A D :=
  WinchLaw.holds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
