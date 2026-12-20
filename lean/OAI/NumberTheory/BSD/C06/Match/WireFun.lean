module

public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.LinkCoherence
public import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Transport of descent
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open HeckeWeil.AR

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {F : AddFun C D} [F.Monoidal]
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {W : (X ⊗ₒ Y).Cut} {w : (x ⊗ₒ y).Cut}

namespace Link.relCut

section
variable [F.RExact] (h : (l.tens m).relCut W w) (n)
include h

@[xfer] theorem edge12 : ((l.tens m).tens n).relCut (W.edge12 Z) (w.edge12 z) :=
  h.tens n.rel_top

@[xfer] theorem edge23 : ((n.tens l).tens m).relCut (W.edge23 Z) (w.edge23 z) :=
  (n.rel_assoc l m).symm.hom.map (n.rel_top.tens h)

@[xfer] theorem edge13 : ((l.tens n).tens m).relCut (W.edge13 Z) (w.edge13 z) :=
  ((n.rel_braid l).tens m.rel_refl).hom.map (edge23 n h)

end

section
variable [C.Full] [D.Full] [F.Exact] [F.Vol]

omit [C.Tensor] [D.Tensor] [F.Monoidal] in
private theorem distRel {U V : X.Cut} {u v : x.Cut} (hu : l.relCut U u) (hv : l.relCut V v) :
    dist u v = dist U V := by
  simp only [dist_eq_d1, d1_eq, hu.gap hv, hv.gap hu]

theorem scatter (h : (l.tens m).relCut W w) : w.scatter = W.scatter :=
  distRel (h.edge12 m) (h.edge13 m)

theorem hasDescent (h : (l.tens m).relCut W w) (hW : W.HasDescent) : w.HasDescent := by
  obtain ⟨U, hU⟩ := hW
  refine ⟨l.cut U, ?_⟩
  rwa [m.vol, h.scatter, distRel ((l.rel_cut U).tens m.rel_top) h]

end

end Link.relCut

private theorem isoRel {X' Y' : C.Obj} (e : X ≅ₒ X') (f : Y ≅ₒ Y')
    (W : (X ⊗ₒ Y).Cut) :
    (Link.tens (F := AddFun.id C) ⟨e⟩ ⟨f⟩).relCut W ((e.tens f).hom.map W) := by
  rw [Link.relCut, Link.cut]
  change (e.tens f).hom.map (W.incl.range) = _
  rw [W.range_incl]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

variable {C : Stage} [C.Tensor] [C.Full]
variable {X Y X' Y' : C.Obj} {W : (X ⊗ₒ Y).Cut}

theorem scatter_map_iso (e : X ≅ₒ X') (f : Y ≅ₒ Y') (W : (X ⊗ₒ Y).Cut) :
    ((e.tens f).hom.map W).scatter = W.scatter :=
  (AddFun.isoRel e f W).scatter

theorem HasDescent.iso (hW : W.HasDescent) (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    ((e.tens f).hom.map W).HasDescent :=
  (AddFun.isoRel e f W).hasDescent hW

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {X Y : C.Obj} {x y : D.Obj}
variable {W : (X ⊗ₒ Y).Cut}

/-- Local version of `Descends`, one cut at a time. -/
@[expose] def DescendsAt [D.Full] (F : AddFun C D) [F.Monoidal] (W : (X ⊗ₒ Y).Cut) : Prop :=
  (((F.root X).tens (F.root Y)).cut W).HasDescent

variable {F : AddFun C D} [F.Monoidal]

private theorem changeDesc [D.Full] {x' y' : D.Obj}
    (l : F.Link X x) (m : F.Link Y y) (l' : F.Link X x') (m' : F.Link Y y')
    (h : ((l.tens m).cut W).HasDescent) :
    ((l'.tens m').cut W).HasDescent := by
  have t := (l.rel_change l').tens (m.rel_change m')
  rw [Obj.Iso.refl_tens_refl] at t
  rw [← Link.change_cut (l.tens m), ← t.unique ((l.tens m).rel_change (l'.tens m'))]
  exact h.iso ..

section
variable [D.Full]

theorem descendsAt_iff (l : F.Link X x) (m : F.Link Y y) (W : (X ⊗ₒ Y).Cut) :
    F.DescendsAt W ↔ ((l.tens m).cut W).HasDescent :=
  ⟨changeDesc (F.root X) (F.root Y) l m, changeDesc l m (F.root X) (F.root Y)⟩

theorem Descends.at_cut (h : F.Descends) (W : (X ⊗ₒ Y).Cut) : F.DescendsAt W :=
  h X Y W

theorem DescendsAt.iso {X' Y' : C.Obj} (h : F.DescendsAt W)
    (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    F.DescendsAt ((e.tens f).hom.map W) := by
  let l := F.root X
  let l' := F.root X'
  let m := F.root Y
  let m' := F.root Y'
  have t := (l.rel_mapIso l' e).tens (m.rel_mapIso m' f)
  rw [DescendsAt, (t.hom.map_of_injective (e.tens f).injective ((l.tens m).rel_cut W)).eq]
  exact Obj.Cut.HasDescent.iso h ..

theorem Descends.exists_le [C.Full] [F.Exact] [F.Vol] (h : F.Descends)
    (l : F.Link X x) (m : F.Link Y y) (W : (X ⊗ₒ Y).Cut) :
    ∃ U : x.Cut, Y.vol * dist (U ⊗ₛ ⊤) ((l.tens m).cut W) ≤ W.scatter := by
  rw [← m.vol, ← ((l.tens m).rel_cut W).scatter]
  exact (descendsAt_iff l m W).mp (h.at_cut W)

end

section
variable [E.Full]
variable {G : AddFun D E} [G.Monoidal]

theorem descendsAt_comp [CompCut G F]
    (l : F.Link X x) (m : F.Link Y y) (W : (X ⊗ₒ Y).Cut) :
    (G.comp F).DescendsAt W ↔ G.DescendsAt ((l.tens m).cut W) := by
  rw [descendsAt_iff ((G.root x).comp l) ((G.root y).comp m),
    ← Link.tens_comp, Link.comp_cut]
  rfl

theorem DescendsAt.post [D.Full] (h : F.DescendsAt W)
    (G : AddFun D E) [G.Monoidal] [G.Exact] [G.Vol] :
    (G.comp F).DescendsAt W :=
  (descendsAt_comp (F.root X) (F.root Y) W).mpr
    ((((G.root _).tens (G.root _)).rel_cut _).hasDescent h)

theorem Descends.pre (h : G.Descends)
    (F : AddFun C D) [F.Monoidal] [CompCut G F] :
    (G.comp F).Descends :=
  fun X Y W => (descendsAt_comp (F.root X) (F.root Y) W).mpr (h.at_cut _)

theorem Descends.post [D.Full] (h : F.Descends)
    (G : AddFun D E) [G.Monoidal] [G.Exact] [G.Vol] :
    (G.comp F).Descends :=
  fun _ _ W => (h.at_cut W).post G

end

section
variable [D.Full] {F' : AddFun C D} [F'.Monoidal]

theorem descendsAt_congr (e : F.NatIso F') (he : e.IsMonoidal) (W : (X ⊗ₒ Y).Cut) :
    F.DescendsAt W ↔ F'.DescendsAt W := by
  rw [descendsAt_iff ((F'.root X).pull e) ((F'.root Y).pull e),
    ← Link.tens_pull _ _ he, Link.pull_cut]
  rfl

theorem Descends.congr (h : F.Descends)
    (e : F.NatIso F') (he : e.IsMonoidal) : F'.Descends :=
  fun _ _ W => (descendsAt_congr e he W).mp (h.at_cut W)

end

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
