module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
import OAI.NumberTheory.Langlands.DG.Graph.Rep.PadChange
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Cropping to a dense inventory then to unit seats
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut

open _root_.CategoryTheory DG

open LatticeModifications PIT Graph

variable {I D ι : Type} {M : Machine I}

private theorem planted {G : Grove M} {C : Type} [SmallCategory C] [Preadditive C]
    (c : Cut G) {X : G.graph.Rep C} (h : G.Plants X) :
    c.grove.Plants (X.pre c.graph) where
  same {i j} x y := h.same (i := c.vertex i) (j := c.vertex j) x y
  id {i} x := h.id (i := c.vertex i) x
  seq {i j k} x y z :=
    h.seq (i := c.vertex i) (j := c.vertex j) (k := c.vertex k) x y z
  sums {i j _ _} x y := h.sums (i := c.vertex i) (j := c.vertex j) x y

private theorem comp [SealLaw] {L : Lab ι} {A : Scene L}
    {G H : Graph} {u : G.Map A.seed} {v : H.Map G} {m}
    (r : A.Ready) (t : A.Tiny m) (d : A.Dense m u) (p : ((A.gen m).pre u).Padded v) :
    A.Dense m (v.comp u) := by
  refine d.comp (Scene.dense_of_pad (r.pre _) (t.pre _ r) ?_) r
  let f := A.crop m u
  have : IsIso f := d.iso
  refine (p.post (inv f).h).change ?_
  let g := (A.pre u).gen m
  let w : g.post f.h ≅ (A.gen m).pre u := (r.crop m u).gen.some
  refine Rep.isoPost w.symm _ ≪≫ g.postIso (f.hComp (inv f)).symm ≪≫ ?_
  rw [IsIso.hom_inv_id]
  exact g.postIso (DMap.hId _)

variable [AddCommGroup D] {P : Playbill M D ι} {L : Lab ι} {n : ℕ}
    [CanvasLaw] [CastLaw] {m : Seal.Mode}

-- Control projection unfolding for scene models.
set_option backward.isDefEq.lazyProjDelta false

lemma Seats.after_dense {c : Cut P.grove} {e : Cut c.grove} (s : e.Seats)
    (h : P.Production L n) (b : P.grove.hedge.Basic)
    (d : (P.scene L).Dense m (c.widen P)) :
    (P.scene L).Dense m ((e.widen (c.bill P)).comp (c.widen P)) := by
  exact comp h.valid.ready (h.valid.tiny m) d
    (padded s b (fun x => h.grown (c.vertex x))
      (Rep.Quiet.pre (h.quiet m) c.graph (.id _)) (fun i => planted c (h.plants m i)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
