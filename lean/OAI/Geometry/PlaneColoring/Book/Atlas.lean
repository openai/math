module

public import OAI.Geometry.PlaneColoring.Book.Bar

/-!
# Book / Band boundary (finite dictionaries)

An atlas collects all the initial tables, including the table `bar` of
incidences between squares and rays. Its semantic correctness conditions
are in `Book.Atlas.Coverage`.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Book
open SIMD

abbrev SqId := BitVec 18
abbrev RayId := BitVec 18
abbrev BarId := BitVec 20

/-- Incidence between a square and a ray. `(i,j)` selects one directed
edge at a reached corner. `o` is the orientation of this edge onto a spine;
`far` is the induced orientation at its other endpoint. -/
structure Bar where
  sq : SqId
  i : Ix
  j : Bool
  o : Orient
  far : Orient
  y : RayId
deriving DecidableEq, Repr, Inhabited, Codec

structure Atlas where
  ns : SqId
  square : SqId → Square
  nr : RayId
  ray : RayId → Ray
  nb : BarId
  bar : BarId → Bar
  pairOk : Pair → Bool

namespace Atlas

/-- The bars tabulate the finite square→ray operation exactly. -/
structure BarSpec (A : Atlas) (b : Bar) : Prop where
  sq : b.sq.ult A.ns
  reached : ((A.square b.sq).corner b.i).reached
  fits : Fits (((A.square b.sq).corner b.i).pipe b.j) b.o
  far : b.far = (A.square b.sq).barFar b.i b.j b.o
  y : b.y.ult A.nr
  ray : A.ray b.y = (A.square b.sq).bar b.i b.j b.o

class Correct (A : Atlas) : Prop where
  ray_inj {y z : RayId} :
    y.ult A.nr → z.ult A.nr → A.ray y = A.ray z → y = z
  bar_spec {t : BarId} :
    t.ult A.nb → A.BarSpec (A.bar t)
  has_bar {sq : SqId} {i : Ix} {j : Bool} {o : Orient} :
    sq.ult A.ns →
    ((A.square sq).corner i).reached →
    Fits (((A.square sq).corner i).pipe j) o →
    ∃ t : BarId, t.ult A.nb ∧
      (A.bar t).sq = sq ∧ (A.bar t).i = i ∧ (A.bar t).j = j ∧ (A.bar t).o = o

theorem bar_iff (A : Atlas) [Correct A] (b : Bar) :
    (∃ t : BarId, t.ult A.nb ∧ A.bar t = b) ↔ A.BarSpec b := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact Correct.bar_spec ht
  · rcases b with ⟨sq,i,j,o,far,y⟩
    intro h
    obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := Correct.has_bar h.sq h.reached h.fits
    change _ = sq at h₁
    change _ = i at h₂
    change _ = j at h₃
    change _ = o at h₄
    subst sq i j o
    have h' := Correct.bar_spec ht
    have fy : (A.bar t).y = y :=
      Correct.ray_inj h'.y h.y (h'.ray.trans h.ray.symm)
    have ff : (A.bar t).far = far := h'.far.trans h.far.symm
    subst far y
    exact ⟨t,ht,rfl⟩

end Atlas
end OAI.Geometry.PlaneColoring.Book
