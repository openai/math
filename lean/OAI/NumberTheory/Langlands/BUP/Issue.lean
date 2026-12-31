module

public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.DG.Glimmer
public import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Quiverwise assembly in a bounded ultraproduct -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open CategoryTheory Filter DG Graph.Rep
open scoped ZeroObject

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → DGCat.{0}} {D : J → DGCat.{0}}
  [∀ i, Stable (C i)] [∀ j, Stable (D j)]
  (K : BUP U C) {L : BUP V D}
  {G H : Graph}

/-- Assembly of a family of representations, up to isomorphism.
Uses a lift to the precategory matching *each* term. -/
def Issues (x : ∀ i, G.Rep (C i).Obj) (X : G.Rep K.cat.Obj) : Prop :=
  ∃ y : G.Rep K.pre.Obj, (∀ i, Nonempty (y.post (K.eval i).h ≅ x i)) ∧
    Nonempty (y.post K.q.h ≅ X)

def RepBulk (x : ∀ i, G.Rep (C i).Obj) : Prop :=
  ∀ v, K.Bulk (fun i => (x i).obj v)

variable {K} {x : ∀ i, G.Rep (C i).Obj}

/-- Assemble in the precategory, coordinatewise. -/
def RepBulk.load (a : K.RepBulk x) : G.Rep K.pre.Obj where
  obj v := ⟨_,a v⟩
  map e := K.hom (fun i => (x i).map e)

omit [∀ i, Stable (C i)] in
theorem RepBulk.iso (a : K.RepBulk x) (i) :
    Nonempty (a.load.post (K.eval i).h ≅ x i) :=
  ⟨isoMk (fun _ => .refl _) fun _ =>
    (Category.comp_id _).trans ((K.eval_hom _ i).trans (Category.id_comp _).symm)⟩

open Classical in
/-- Assemble in the quotient. Intended when `RepBulk`. -/
def issue (K : BUP U C) (x : ∀ i, G.Rep (C i).Obj) : G.Rep K.cat.Obj :=
  if a : K.RepBulk x then a.load.post K.q.h else ⟨fun _ => 0, fun _ => 0⟩

theorem RepBulk.issues (a : K.RepBulk x) : K.Issues x (K.issue x) := by
  rw [issue, dite_eq_left a]
  exact ⟨_, a.iso, ⟨.refl _⟩⟩

variable {y : ∀ i, G.Rep (C i).Obj} {X Y : G.Rep K.cat.Obj}

theorem Issues.pre (a : K.Issues x X) (f : Graph.Map H G) :
    K.Issues (fun i => (x i).pre f) (X.pre f) :=
  let ⟨w,g,h⟩ := a
  ⟨w.pre f, fun i => ⟨isoPre (g i).some f⟩, ⟨isoPre h.some f⟩⟩

theorem Issues.iso (a : K.Issues x X)
    (r : ∀ i, Nonempty (x i ≅ y i)) (s : Nonempty (X ≅ Y)) : K.Issues y Y :=
  let ⟨w,g,h⟩ := a
  ⟨w, fun i => ⟨(g i).some ≪≫ (r i).some⟩, ⟨h.some ≪≫ s.some⟩⟩

theorem Valid.evExact (v : K.Valid) (t : K.Thin) :
    K.EventuallyExact (D := K.cat.triCat) K.q.h := by
  have := v.pre_stable
  exact ⟨v.pre_stable,K.q.exact, fun _ h => v.verdier.isZero_iff.mpr (t _ h)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem EventuallyExact.glimmers {A : TriCat.{0}} {F : K.pre.Obj ⥤ A}
    (s : K.EventuallyExact F) {w z : G.Rep K.pre.Obj}
    (h : Glimmers U.f (fun i => w.post (K.eval i).h) (fun i => z.post (K.eval i).h)) :
    Nonempty (w.post F ≅ z.post F) := by
  obtain ⟨g⟩ := h
  let f v : w.obj v ⟶ z.obj v := K.hom (fun i => g.app i v)
  have inst (v) : IsIso (F.map (f v)) := s.map_isIso (by simpa [f] using g.iso v)
  refine ⟨isoMk (fun v => asIso (F.map (f v))) (fun e => ?_)⟩
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp]
  apply s.map_eq
  filter_upwards [g.nat e] with i n
  simpa [f] using n

theorem Issues.glimmers (a : K.Issues x X) (b : K.Issues y Y) (v : K.Valid) (t : K.Thin)
    (h : Glimmers U.f x y) : Nonempty (X ≅ Y) := by
  obtain ⟨_,wx,⟨u⟩⟩ := a
  obtain ⟨_,zy,⟨u'⟩⟩ := b
  refine ⟨u.symm ≪≫ ((v.evExact t).glimmers ?_).some ≪≫ u'⟩
  exact (Glimmers.of_iso wx).trans (h.trans (Glimmers.of_iso zy).symm)

theorem Issues.arr (K : BUP U C) (w : G.Rep K.pre.Obj) :
    K.Issues (fun i => w.post (K.small i).h) (w.post K.promote.h) :=
  ⟨w, fun i => ⟨postIso w (K.eval i).hArr.symm⟩, ⟨postIso w (DMap.hMk K.q).symm⟩⟩

theorem Issues.to_arr (a : K.Issues x X) :
    ∃ w : G.Rep K.pre.Obj, (∀ i, Nonempty (w.post (K.small i).h ≅ x i)) ∧
      Nonempty (w.post K.promote.h ≅ X) :=
  let ⟨w,g,h⟩ := a
  ⟨w, fun i => ⟨postIso w (K.eval i).hArr ≪≫ (g i).some⟩,
    ⟨postIso w (DMap.hMk K.q) ≪≫ h.some⟩⟩

theorem Exec.issues {E : DGCat.{0}} {f : ∀ i, E ⟶ C i} {F : E ⟶ K.cat}
    (a : K.Exec f F) (z : G.Rep E.Obj) :
    K.Issues (fun i => z.post (f i).h) (z.post F.h) := by
  obtain ⟨g,h,rfl⟩ := a
  refine (Issues.arr K (z.post g.h)).iso (fun i => ?_) ⟨postIso z (g.hComp _).symm⟩
  rw [← h i]
  exact ⟨postIso z (g.hComp _).symm⟩

theorem Via.issues {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F}
    (a : K.Via L p f F) (r : K.Issues x X) :
    L.Issues (fun j => (x (p j)).post (f j).h) (X.post F.h) := by
  obtain ⟨z,g,h⟩ := r.to_arr
  exact (Exec.issues a z).iso
    (fun j => ⟨postIso z (DMap.hComp ..) ≪≫ isoPost (g _).some (f j).h⟩)
    ⟨postIso z (DMap.hComp ..) ≪≫ isoPost h.some F.h⟩

end OAI.NumberTheory.Langlands.BUP
