module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Names for JD drawings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- JD layout. -/
abbrev yd (a : Room K r) := a.years (joint r)

abbrev Rigged (a : Room K r) (t : Twin) :=
  ∃ s, Tide.Ready (x := yd a) a.U a.btn s t a.recd


variable (a) (t : Twin)

abbrev book := Stand.bill (yd a) a.U t.face a.recd

abbrev MintHere := Stand.Gleaner (yd a) a.U a.recd

abbrev DrawHere (D : MintHere a) := Stand.Draw (yd a) a.U t.face a.recd D

variable {a t}

abbrev vertex (v : JointCell a t) := a.bow.name _ _ v

lemma plate_width (p : JointTest a t) (v : JointCell a t) :
    ((book a t).plate (vertex v) p.val).tag.width = price p v := by
  change 0 + v.y.width + p.val.tag.width = _
  rw [zero_add]

lemma day_iff (p : JointTest a t) (v : JointCell a t) :
    day p v ↔ (book a t).roll.live (vertex v) p := by
  change _ ↔ t.face.White ((book a t).plate (vertex v) p.val).tag.width
  rw [plate_width]

abbrev view (D : MintHere a) (p : JointTest a t) :
    (jointDock a t).D.Obj ⥤ D.metal.C.Obj :=
  Stand.see (yd a) a.U t.face a.recd D p

abbrev food (b : LotBatch a) := meal a.U (a.raw.lamp a.recd) b

abbrev see {D : MintHere a} (w : DrawHere a t D) {p : JointTest a t} {v}
    (h : day p v) :
    (view D p).obj (cell v) ≅ D.up.obj (food (lot (canon a t) p v)) :=
  Stand.take w (vertex v) p ((day_iff p v).mp h)

lemma see_map {D : MintHere a} (w : DrawHere a t D) {p : JointTest a t} {u v}
    (hu : day p u) (hv : day p v)
    (f : a.bow.Arrow _ _ u v) :
    (view D p).map ((jointDock a t).send f) ≫ (see w hv).hom =
    (see w hu).hom ≫ D.up.map (mealMap a.U (a.raw.lamp a.recd) (move (canon a t) p f)) :=
  w.naturality (a.bow.write _ _ f) p ((day_iff p u).mp hu) ((day_iff p v).mp hv)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
