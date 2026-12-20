module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Regular
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape

/-!
# Matrices from edges

Taking an edge at an evaluation, freeze its ends to get two carriers.
Moving the edge along with the evaluations gives a matrix between
these carriers.

In particular any wall gives a matrix into a shifted carrier.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C}
  {s t u : Finset ℕ} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}

namespace World.Active

theorem move (he : W.TestEdge s t e) (h : W.Test t u F A) :
    W.TestEdge s u (e.freeze F A) :=
  he.freeze_of_on h.above.sub fun _ _ g => by
    rw [Finset.union_comm, add_comm]
    exact g.trans h

theorem widen (he : W.TestEdge s t e) (hu : W.Above t u) :
    W.TestEdge s u e := by
  simpa using he.move (.zero hu)

end World.Active

namespace Post

variable [C.Tensor] [T.BasicLaws] [C.Linear KB] [C.Compatible KB] [C.Biexact]
  [C.Length] [hW : W.Good]
include hW

namespace Mat

variable {c : Carrier C} {p : Wall ℤ}


/-- Moving edge between frozen carriers. -/
theorem cross (hc : c.Valid W s) (he : W.TestEdge s t e) :
    Mat W t (c.freeze e.srcF e.srcA) (c.freeze e.tgtF e.tgtA)
      (fun u F A => (c.grid W u).arrow (e.freeze F A)) := by
  refine ofHom (hc.freeze he.src) (hc.freeze he.tgt) ?_ ?_
  · intro u hu
    rw [Carrier.grid_freeze, Carrier.grid_freeze]
    simpa only [Grid.freeze_arrow] using
      (hc.regular (he.above.trans hu)).cross (he.widen hu).edge
        (he.src.freeze hu) (he.tgt.freeze hu)
  · intro u v F G A B h k hd
    rw [Carrier.mul_freeze, Carrier.mul_freeze]
    have m := hc.comm_right (he.move h) k hd
    rw [Grid.Edge.freeze_srcF, Grid.Edge.freeze_srcA, Grid.Edge.freeze_tgtF,
      Grid.Edge.freeze_tgtA, Grid.Edge.freeze_freeze] at m
    rw [Finset.union_comm e.srcF, add_comm e.srcA, Finset.union_comm e.tgtF,
      add_comm e.tgtA, Finset.union_comm F G, add_comm A B]
    exact m.symm


theorem res (hc : c.Valid W s) (h : W.Test s t F A)
    (g : W.IsFace (t \ s) G) (r : G.Refines F) :
    Mat W t (c.freeze F A) (c.freeze G A)
      (fun u I B => (c.grid W u).res (F ∪ I) (G ∪ I) (A + B)) := by
  simpa [Finset.union_comm F, Finset.union_comm G, add_comm A] using
    cross hc (h.res g r)

theorem wall (hc : c.Valid W s) (hp : W.Step s p) :
    Mat W s c (c.shift p.wt) (fun t F A => (c.grid W t).d F p A) := by
  have h : W.Test s s ∅ 0 := .zero hc.has.refl
  simpa using cross hc (h.wall hp)

theorem wall_shift (hc : c.Valid W s) (hp : W.Step s p) (hb : W.Valid s B) :
    Mat W s (c.shift B) (c.shift (B + p.wt))
      (fun t F A => (c.grid W t).d F p (B + A)) := by
  simpa only [Carrier.shift_shift, Carrier.grid_shift, Grid.shift_d] using
    wall (hc.shift hb) hp

theorem mark (hc : c.Valid W s) (hb : W.k.Allows s B) {z} (hz : z ∈ T.H B) :
    Mat W s c (c.shift B) (fun t F A => (c.grid W t).mark F B A z) := by
  have h : W.Test s s ∅ 0 := .zero hc.has.refl
  simpa using cross hc (h.mark hb hz)


theorem lane_wall (X : C.Ob) (h : W.At s F A) (hp : W.Step s p) :
    Mat W s (Lane.mk X F A).single (Lane.mk X F (A + p.wt)).single
      (fun t G B => X.id * (W.grid t).d (F ∪ G) p (A + B)) := by
  have hl : (Lane.mk X F A).Valid W s := Lane.valid_iff.mpr h
  simpa only [Carrier.single_shift, Carrier.grid_single,
    Lane.grid_eq, Grid.tensorLeft_d, Grid.freeze_d, Lane.shift] using
    wall hl.single hp

theorem lane_res (X : C.Ob) (h : W.At s F A) (g : W.IsFace s G) (r : G.Refines F) :
    Mat W s (Lane.mk X F A).single (Lane.mk X G A).single
      (fun t I B => X.id * (W.grid t).res (F ∪ I) (G ∪ I) (A + B)) := by
  have hl : (Lane.mk X ∅ 0).Valid W ∅ :=
    Lane.valid_iff.mpr (.zero World.has_empty)
  simpa only [Carrier.single_freeze, Carrier.grid_single, Lane.grid_eq,
    Grid.tensorLeft_res, Grid.freeze_res, Lane.freeze, Finset.empty_union, zero_add] using
    res hl.single (World.test_empty_iff.mpr h) (by simpa) r

end Mat
end Post
end OAI.NumberTheory.BSD.RADCOM.C05
