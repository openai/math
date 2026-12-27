module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WalkAPI

/-!
# Scalar transport matrix (`walk`)

Main definition and API. Assumes `Walk`: seam, slot, and payment,
see `WalkData`. Scalar means `S.mat` (no word or leg).

The slot must be killed by the seam cut; the matrix is intrinsically
defined on the paying-axis completion of the slot on that cut,
and `walk` gives its action on the given slot. It lives in Sat via
naturality on the projective tests.

* `walk_res`: natural to further slots.
* `walk_restrict`: independent under decreasing seam.
* `walk_relax`: compatible payment.
* `spec`: all relevant commutations, glaze, shines.
* `glaze`: matching pair of local étale columns on density
  support. Gives signed transport equation on that event.
* `solid`: global étale matrix on a monochrome piece. This
  statement as well is on slots, not requiring cancellation
  in that slot.
* `shines`: crystalline columns matched on seam.
* The compatibility, matched support or otherwise,
  always gives an equality in Sat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open P3 P2 Surf Disk SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable {x y : I} {E E' : Cut Seam}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ps qs : List (Cut (SBase p I))} {j : Job p ι} {P P' : Cut (SBase p I)}

namespace Sense
variable [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Matrix on the bare scalar slot. x axis pays.
`j.o` specifies whether the matrix takes x columns to y or vice versa. -/
def walk (x y : I) (E : Cut Seam) (ps : List (Cut (SBase p I))) (j : Job p ι)
    (P : Cut (SBase p I)) :
    Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val) :=
  (S.walkOffice x y j).op E ps P

namespace Walk
variable {S}
section
variable (w : S.Walk x y E ps j P)
include w

lemma walk_res (r : QSlot.Restr S.mat ps qs) (i k) :
    (S.walk x y E ps j P i k).append (QSlot.res _ _ _ r) =
      (S.walk x y E qs j P i k).prepend (QSlot.res _ _ _ r) :=
  (S.walkOffice x y j).res w r i k

lemma walk_restrict (l : E' ≤ E) (k : QSlot.Killed (S.pond ps) (seamCut x y E')) :
    S.walk x y E ps j P = S.walk x y E' ps j P :=
  (S.walkOffice x y j).restrict w l k

lemma walk_relax (l : P ≤ P') (i k) :
    (S.walk x y E ps j P i k).relax (show P.val ≤ P'.val from l) =
      S.walk x y E ps j P' i k :=
  (S.walkOffice x y j).raise w l i k

lemma spec : w.Spec (S.walk x y E ps j P) :=
  (S.walkOffice x y j).spec w

lemma glaze {s} (m : MeasurableSet s) {ux uy} (g : j.Glaze E s ux uy) :
    w.Follows s (S.walk x y E ps j P) ux uy :=
  w.spec.glaze m g

lemma shines {D N} (k : QSlot.Killed (S.pond ps) (D • S.unet.c x))
    (h : E.val.Horizon p D N) {vx vy} {s} (m : MeasurableSet s)
    (u : s ⊆ j.X.sync E vx vy) {a b}
    (xa : j.X.Shines j.cx D vx a) (yb : j.X.Shines j.cy N vy b) :
    w.Follows s (S.walk x y E ps j P)
      (Mist.red p S.n ∘ a) (Mist.red p S.n ∘ b) :=
  w.spec.shines k h m u xa yb

variable {w} {M : Matrix ι ι (Sat (S.pond ps) (S.pond ps) P.val)}

lemma Follows.all {ux uy} (f : w.Follows Set.univ M ux uy) (i) :
    (∑ k, (M i k).prepend (j.o.src (S.pondAct x w.left (ux k))
      (S.pondAct y w.right (uy k)))) =
    (Sat.ofNat (j.o.dest (S.pondAct x w.left (ux i))
      (S.pondAct y w.right (uy i)))).relax P.2 := by
  have e : ∀ g : Sat (S.pond ps) (S.pond ps) P.val, g.append (1 : End _) = g :=
    fun _ => Sat.ext (fun _ _ _ => Category.comp_id _)
  simpa only [Events.univ,e] using f i

end

section
omit [LinearOrder I]

lemma src_live (w : S.Walk x y E ps j P) (o : Dir) :
    QSlot.Live S.mat [S.unet.c (o.src x y)] ps := by
  cases o
  · exact w.right
  · exact w.left

lemma dest_live (w : S.Walk x y E ps j P) (o : Dir) :
    QSlot.Live S.mat [S.unet.c (o.dest x y)] ps := by
  cases o
  · exact w.left
  · exact w.right
end

lemma solid {G : MatRep ℤ_[p] GQ ι} {o : Dir} {cx cy}
    (w : S.Walk x y E ps (G.surfJob o cx cy) P)
    {A : Matrix ι ι (Salt p S.n)} (h : G.Solid o E A) (i r) :
    (∑ k, (S.walk x y E ps (G.surfJob o cx cy) P i k).prepend
      (S.pondAct (o.src x y) (w.src_live o)
        (G.globalShoot S.n (o.src cx cy) k r))) =
    (Sat.ofNat (S.pondAct (o.dest x y) (w.dest_live o)
      ((G.globalShoot S.n (o.dest cx cy) * A.map (algebraMap _ (Spume p S.n))) i r))).relax P.2 := by
  have f := (w.glaze .univ (h.glaze cx cy _ r)).all i
  cases o <;> exact f

end Walk
end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
