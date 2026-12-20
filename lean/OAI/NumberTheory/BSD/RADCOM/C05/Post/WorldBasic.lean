module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.World
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.FaceLA
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs

/-!
# Validity in a world

Face geometry in the coordinate two-kind domain. Closure rules for
evaluations at full or fresh scope (At, Test).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open C05

variable {k : Kinds} {s t u : Finset ℕ} {rw : Bool} {F G : Face} {A B : HMat ℕ}
  {p : Wall ℤ}

theorem C05.Kinds.Valid.rowLE_diagId (h : k.Valid s rw A) :
    A.mat.RowLE (HMat.diagId s).mat :=
  QMat.rowLE_diagId.mpr h.on.cols

theorem WallDom.Step.kmono (h : (k.dom s rw).Step p) (sub : s ⊆ t) :
    (k.dom t rw).Step p := ⟨h.ray.mono sub, h.scalar, h.nonneg⟩

namespace WallDom.IsFace

theorem kmono (h : (k.dom s rw).IsFace F) (sub : s ⊆ t) :
    (k.dom t rw).IsFace F := h.mono (k.dom_mono rw sub)

theorem kreal (h : (k.dom s rw).IsFace F) :
    (k.dom s true).IsFace F := h.mono (k.dom_le_real ..)

theorem kofRat (rw) (h : (k.dom s false).IsFace F) :
    (k.dom s rw).IsFace F := h.mono (k.dom_rat_le ..)

theorem krat (h : (k.dom s rw).IsFace F) (r : F.Rational) :
    (k.dom s false).IsFace F :=
  h.of_steps fun _ hp => ⟨(h.step hp).ray, r hp, (h.step hp).nonneg⟩

theorem krational (h : (k.dom s false).IsFace F) : F.Rational :=
  fun _ hp => (h.step hp).scalar

theorem kvalid (h : (k.dom s rw).IsFace F) : k.Valid s rw F.cost :=
  .sum fun _ hp => Kinds.valid_wt (h.step hp)

theorem kcost (h : (k.dom s rw).IsFace F) :
    (HMat.diagId s).IsCost F.cost :=
  ⟨HMat.diagId_nonneg _, h.cost_nonneg, h.kvalid.rowLE_diagId⟩

theorem kcard (h : (k.dom s rw).IsFace F) : F.card ≤ s.card :=
  h.rank.ge.trans h.kvalid.on.cols.rank_le

theorem kapart (h : (k.dom s rw).IsFace F) (g : (k.dom t rw).IsFace G)
    (hd : Disjoint s t) :
    Disjoint F.cost.mat.rowSpace G.cost.mat.rowSpace :=
  h.kvalid.on.cols.disjoint_rowSpace g.kvalid.on.cols hd

theorem kdisjoint (h : (k.dom s rw).IsFace F) (g : (k.dom t rw).IsFace G)
    (hd : Disjoint s t) : Disjoint F G :=
  h.disjoint g (h.kapart g hd)

variable [DecidableEq (Wall ℤ)]

theorem kunion (h : (k.dom s rw).IsFace F) (g : (k.dom t rw).IsFace G)
    (hd : Disjoint s t) :
    (k.dom (s ∪ t) rw).IsFace (F ∪ G) :=
  (h.kmono Finset.subset_union_left).union (g.kmono Finset.subset_union_right)
    (h.kapart g hd)

theorem kplug (h : (k.dom s rw).IsFace F) (g : (k.dom (t \ s) rw).IsFace G)
    (sub : s ⊆ t) : (k.dom t rw).IsFace (F ∪ G) :=
  (h.kmono sub).union (g.kmono Finset.sdiff_subset)
    (h.kapart g Finset.disjoint_sdiff)

end WallDom.IsFace

namespace C05.World

open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {r : Scope}

theorem closed (W : World T C) (r : Scope) (t : Finset ℕ) :
    (W.domain r t).Closed where
  wall := W.k.dom_closed ..
  zero := Kinds.Allows.zero
  add := Kinds.Allows.add
  valid_add := Kinds.Valid.add_mark

theorem dom_closed (W : World T C) (t) : (W.dom t).Closed := W.closed ..

theorem fresh_closed (W : World T C) (s t) : (W.fresh s t).Closed := W.closed ..

namespace On

theorem empty (h : r.axes t) (v : W.Valid t A) : W.On r t ∅ A :=
  ⟨h, WallDom.isFace_empty _, v⟩

theorem zero (h : r.axes t) : W.On r t ∅ 0 :=
  empty h Kinds.Valid.zero

theorem base (h : W.Has s) (v : W.Valid s A) : W.Test s s ∅ A :=
  empty h.refl v

theorem withWidth (h : W.On r t F A) (v : W.Valid t B) : W.On r t F B :=
  ⟨h.axes, h.face, v⟩

theorem withFace (h : W.On r t F A) (g : W.IsFace (r.tail t) G) : W.On r t G A :=
  ⟨h.axes, g, h.valid⟩

theorem add (h : W.On r t F A) (v : W.Valid t B) : W.On r t F (A + B) :=
  h.withWidth (h.valid.add v)

theorem sub (h : W.On r t F A) (v : W.Valid t B) : W.On r t F (A - B) :=
  h.withWidth (h.valid.sub v)

theorem add_wt (h : W.On r t F A) (hp : W.Step t p) : W.On r t F (A + p.wt) :=
  h.withWidth (h.valid.add_wt hp)

theorem sub_wt (h : W.On r t F A) (hp : W.Step t p) : W.On r t F (A - p.wt) :=
  h.withWidth (h.valid.sub_wt hp)

theorem ambient (h : W.Test s t F A) : W.At t F A :=
  ⟨h.axes.has, h.face.kmono Finset.sdiff_subset, h.valid⟩

theorem weaken (h : W.Test t u F A) (hst : s ⊆ t) : W.Test s u F A :=
  ⟨h.axes.weaken hst, h.face.kmono (Finset.sdiff_subset_sdiff (by rfl) hst), h.valid⟩

theorem widen (h : W.Test s t F A) (htu : W.Above t u) : W.Test s u F A :=
  ⟨h.axes.trans htu, h.face.kmono (Finset.sdiff_subset_sdiff htu.sub (by rfl)),
    h.valid.mono htu.sub⟩

theorem union (h : W.At s F A) (g : W.At t G B) (hd : Disjoint s t) :
    W.At (s ∪ t) (F ∪ G) (A + B) :=
  ⟨h.axes.union g.axes, h.face.kunion g.face hd, h.valid.add_union g.valid⟩

theorem plug (h : W.At s F A) (g : W.Test s t G B) :
    W.At t (F ∪ G) (A + B) :=
  ⟨g.axes.has, h.face.kplug g.face g.axes.sub,
    (h.valid.mono g.axes.sub).add g.valid⟩

theorem trans (h : W.Test s t F A) (g : W.Test t u G B) :
    W.Test s u (F ∪ G) (A + B) := by
  have x := h.widen g.axes
  have y := g.weaken h.axes.sub
  exact ⟨x.axes, x.face.union y.face (h.ambient.face.kapart g.face Finset.disjoint_sdiff),
    x.valid.add y.valid⟩

theorem append (h : W.Has t) (g : W.At u G B) (hd : Disjoint t u) :
    W.Test t (t ∪ u) G B :=
  ⟨h.refl.union g.axes, g.face.kmono (fun _ hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, Finset.disjoint_left.mp hd.symm hx⟩),
    g.valid.mono Finset.subset_union_right⟩

theorem split (h : W.Test s t F A) (g : W.At u G B) (hd : Disjoint t u) :
    W.Test s (t ∪ u) (F ∪ G) (A + B) :=
  h.trans (append h.axes.has g hd)

end On

theorem test_empty_iff : W.Test ∅ t F A ↔ W.At t F A := by
  unfold Test
  rw [W.over_empty]

end C05.World
end OAI.NumberTheory.BSD.RADCOM
