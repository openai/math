module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.HubSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.MirrorBand

/-!
# Exact peeling of coordinates for ribbon bands

Our gauges make the spectator peel for band objects an exact
relabelling. In the scalar case the peel agrees with that for
explicit rectangles computed from the mirror, even as a knot.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.More
open Log P2
variable {C : Context} {X Y X' Y' : Ribbon} {D : C.R.Rect}

theorem BMoves.samePeel {v : Place ℚ} {h : More C X D Y} {h' : More C X' D Y'}
    {m : (X.wide C).band v ⟶ (X'.wide C).band v}
    {n : (Y.wide C).band v ⟶ (Y'.wide C).band v}
    (w : h.BMoves h' (𝟙 _) m n)
    (hm : m.StrictEq) (hn : n.StrictEq) (k l) :
    Knot.Same (X.peelB C D Y v k l) (X'.peelB C D Y' v k l) := by
  refine (h.tightB ..).same (h'.tightB ..) (hm.B k l) rfl (hn.B k l) ?_
  rw [← hm.app, ← hn.app]
  exact w.app _ _

theorem restrict_reset {U V : Ribbon} {v}
    (h : More C X D Y) (p : More C X' D Y') (q : More C U D V)
    (r : Restrict X X') (s : Reset X' U v) :
    h.Moves q (𝟙 _) (res C _ _) (res C _ _) := by
  rw [← (r.link h.src p.src).comp (s.link p.src q.src),
    ← ((r.more h p le_rfl).link h.tgt p.tgt).comp ((s.more p q).link p.tgt q.tgt)]
  exact (r.moves_same h p).comp_same (s.moves p q) (r.over h.src p.src)

variable (h : More C X D Y)
include h

theorem moves_mirror (v) :
    (h.mirror v).Moves h (𝟙 _) (res C _ _) (res C _ _) :=
  restrict_reset _ (h.adjust v.spare) _ (Restrict.pane _) (Reset.adjust ..).symm

theorem moves_ghost (v s) :
    (h.ghost v s).Moves h (𝟙 _) (res C _ _) (res C _ _) :=
  restrict_reset _ (h.patch v.spare s) _ (Restrict.keep ..) (Reset.patch ..).symm

theorem same_mirror (v k l) :
    Knot.Same ((X.mirror v).peelB C D (Y.mirror v) v k l)
      (X.peelB C D Y v k l) :=
  ((h.moves_mirror v).band v).samePeel (h.src.mirror_eq v) (h.tgt.mirror_eq v) k l

theorem same_ghost (v s k l) :
    Knot.Same ((X.ghost v s).peelB C D (Y.ghost v s) v k l)
      (X.peelB C D Y v k l) :=
  ((h.moves_ghost v s).band v).samePeel (h.src.ghost_eq v s) (h.tgt.ghost_eq v s) k l

theorem same_hub (v k l) :
    Knot.Same (X.peelB C D Y v k l)
      (Dress.peel ((X.mirror v).hubDress C v k l) (C.plain D)
        ((Y.mirror v).hubDress C v k l)) := by
  rw [← (h.mirror v).src.pane_dress (pane_mirror ..),
      ← (h.mirror v).tgt.pane_dress (pane_mirror ..)]
  exact (h.same_mirror v k l).symm

theorem same_scalar (hs : X.coeff = 1) (v k l) :
    Knot.Same (X.peelB C D Y v k l)
      (Dress.peel (C.plain ((X.mirror v).frameRect C v k l)) (C.plain D)
        (C.plain ((Y.mirror v).frameRect C v k l))) :=
  (h.same_hub v k l).trans ((h.mirror v).hub_scalar (leaves_mirror ..) hs v k l)

theorem split (v k l) :
    Dress.Split ((X.wire C).dressB v k l) (C.plain D) ((Y.wire C).dressB v k l) :=
  ⟨h.PeelB v k l, (h.same_hub v k l).labeled.mpr
    ((h.mirror v).hub_split (leaves_mirror ..) v k l).labeled⟩

/-- The peel respects labels. Unlike in `same_scalar`, no specific
labelling is claimed. -/
@[expose] noncomputable def label (v k l) : (X.peelB C D Y v k l).Label :=
  (h.split v k l).label

variable {h} {D' : C.R.Rect} {h' : More C X' D' Y'} {v : Place ℚ}
  {m : (X.wide C).band v ⟶ (X'.wide C).band v}
  {n : (Y.wide C).band v ⟶ (Y'.wide C).band v}

theorem BMoves.entry {f : C.specs.obj D ⟶ C.specs.obj D'}
    (w : h.BMoves h' f m n) (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live))
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C))) (of' : f.over (C.inBlock (D.live ∪ D'.live)))
    {k l k' l'} (hk : m.Allows k k') (hl : m.Allows l l') (p q) :
    (n.app (w.allows hk) (w.allows hl)).matrix ((h'.label v k' l').e p) ((h.label v k l).e q) =
      (m.app hk hl).matrix p.1 q.1 * f.matrix p.2 q.2 := by
  rw [← w.app hk hl]
  exact (h.label v k l).map (h'.label ..)
    ((h.src_block.union h'.src_block).cross (h.plain.block.union h'.plain.block) d)
    (fun i j => C.inBlock_mono Set.subset_union_left (h.src.over_B _ _ _ i j))
    (fun i j => C.inBlock_mono Set.subset_union_right (h'.over_specs i j))
    (om.app hk hl) of' p q

end BSD.P4.Ribbon.More

end OAI.NumberTheory.BirchSwinnertonDyer
