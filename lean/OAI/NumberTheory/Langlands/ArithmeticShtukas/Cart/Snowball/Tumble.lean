module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball.Floats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Epic square: walking out onto the sample

The row arrows may follow a non-strict walk (through the destination).
Assume that this very walk works *locally*: for each vertex and edge
separately, it works on a large set of rows. Also, that the flat arrow
follows the same walk, *provided* its paths turn out well-defined.

Then via `Drifts.follows`, following the walk by whichever route gives
the same result on the source seeds. This gives the sample square.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Lab Venue

variable {I ι : Type} {L : Lab ι} {U : UFrame I}
  {A : Scene L} {B : Venue L} {G H : Graph}
  {X Y : I → Venue L}

variable {u : G.Map A.seed} {v : H.Rep B.C.Obj}
  {f : (center A).C ⟶ B.C} {g : ∀ i, (X i).C ⟶ (Y i).C}
  {s : (center A).C ⟶ (mix U X).C} {t : B.C ⟶ (mix U Y).C}
  {x : ∀ i, G.Rep (X i).C.Obj} {y : ∀ i, H.Rep (Y i).C.Obj}

variable [BookLaw] [SealLaw] [Price.InitialAPI]

theorem tumble
    (sx : (Catalog.family U X).Echoes (center A) ((gens A).pre u) x s)
    (ty : (Catalog.family U Y).Echoes B v y t)
    (left : Crew U X) (right : Crew U Y)
    (flat : Fare (center A) B f) (rows : ∀ᶠ i in U.f, Fare (X i) (Y i) (g i))
    (trim : Trim A) (bounded : ∃ n, B.P.Bench n)
    (dense : A.Dense .direct u) {w : Walk G H}
    (d : Drifts w (fun i => (x i).post (g i).h) y U)
    (snare : t.h.ReflectsIsomorphisms →
      (∃ z, w.Follows z (v.post t.h)) → w.Follows (((gens A).pre u).post f.h) v) :
    s ≫ mixMap U X Y g = f ≫ t := by
  have pool : PoolLeg U X Y (.id _) g 1 :=
    ⟨left,right,flat.safe,rows.mono fun _ h => fun _ => h.quotes⟩
  have pay : Fare (mix U X) (mix U Y) (mixMap U X Y g) :=
    ⟨flat.safe,fun {_} hz => pool.leg hz⟩
  have e := right.stock.inPrint
  have ride := d.follows e.valid e.thin (pool.via.issues sx.issues) ty.issues
  obtain ⟨n,bench⟩ := bounded
  have show_ := ty.toPassport.shows bench e.bench L.base_mem (.self L.base_mem)
  have ride₂ := (snare show_.reflectsIsomorphisms ⟨_,ride⟩).post t.h
  have seat : (mix U Y).Seated .direct := by
    intro z hz
    exact ⟨fun _ => (e.complete hz).directComplete,fun _ => (e.complete hz).inverseComplete⟩
  exact Fare.equal (Fare.trans sx.toPassport pay) (flat.trans ty.toPassport)
    trim e.bench seat dense
    ((ride.left (((gens A).pre u).postIso (s.hComp _))).compare
      (ride₂.left (((gens A).pre u).postIso (f.hComp _))))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
