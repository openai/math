module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox
import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend

/-!
# Transferring shifts for target gates

For matching marks through a sequence of moves we want to transfer the
presentation of a shift by a turnbill, starting at the final paid station.
For the strict move backwards this will use resolving spans to extend
naturality along a yaw shift, even viewed through the rest of the moves.
Indeed, given a boxed graph with horizontal and vertical edges, consider
a shift of the vertical graph. We want to see a guide at an additive post:
so on the representation after posting, a streak realizing the shift.
This asks, in particular, to realize the shift of every horizontal edge.

Given horizontal resolution by a subgraph (on currying with respect to
the vertical graph), it's enough to show such a shift on restriction to
that subgraph. We can extend the presentation by resolving spans:
naturality on any horizontal edge is certified by the span resolution,
using the same fractions in both shifted and original rows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications PIT Chord DG Graph.Rep _root_.CategoryTheory

section Guide

variable {G H : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {A B C : DGCat.{0}}

local instance (j : H.Map G) : (preF (C := A.Obj) j).Additive :=
  ⟨hom_ext (fun _ => rfl)⟩

local instance (F : A.Obj ⥤ B.Obj) [F.Additive] :
    (postF (G := G) F).Additive :=
  ⟨hom_ext (fun _ => F.map_add)⟩

variable {S : Streak C} {u : Tilt eff}

/-- Extend a guide from a horizontal crop. -/
private lemma extendGuide {y : (G.box (relief eff)).Rep B.Obj}
    {j : H.Map G} (q : y.Quiet) (r : (y.curry q).Resolves j)
    (P : B.Obj ⥤ C.Obj) [P.Additive]
    (h : u.Guides S ((y.post P).pre (j.box (.id _)))) :
    u.Guides S (y.post P) := by
  let z := y.post P
  let c := y.curry q
  let F (t) := postF (G := relief eff) (P ⋙ (S.obj t).h)
  let K (t) := postF P ⋙ preF (relief.add eff (u.off t))
  have hF (t) : (F t).Additive := by unfold F; infer_instance
  have hK (t) : (K t).Additive := by unfold K; infer_instance
  obtain ⟨a⟩ := h
  have rise (t) :
      ∃ b : (S.on z).obj t ≅ z.pre (u.turn G t),
        ∀ i d, b.hom.app (j.obj i, d) = (a.app t).hom.app (i, d) := by
    let small : (c.pre j).post (F t) ≅ (c.pre j).post (K t) :=
      isoMk (fun i => isoPre (a.app t) (Graph.col _ _ i))
        (fun e => hom_ext (fun d => (a.app t).hom.naturality (.horizontal e d)))
    obtain ⟨p,ep⟩ := r.post_extend_iso small
    exact ⟨colIso (q.post (P ⋙ (S.obj t).h))
      (Quiet.pre (x := z) (q.post P) (.id _) _)
      (isoAt p) p.hom.naturality,
      fun i d => congrArg (fun x => x.app d) (ep i)⟩
  choose b eb using rise
  refine ⟨⟨b, ?_⟩⟩
  -- The segment squares hold since it's enough to check on restriction.
  rintro s ⟨i,d⟩
  let restrict := preF (C := C.Obj) (Graph.row G (relief eff) d)
  let v : restrict.obj (z.pre (u.turn G s.l)) ⟶ restrict.obj (z.pre (u.turn G s.r)) :=
    ⟨fun k => z.map (u.edge G s (k,d)), fun e => ((q.post P) e _).symm⟩
  let lhs : c.post (F s.l ⋙ atObj d) ⟶ c.post (K s.r ⋙ atObj d) :=
    restrict.map ((S.on z).seg s ≫ (b s.r).hom)
  let rhs : c.post (F s.l ⋙ atObj d) ⟶ c.post (K s.r ⋙ atObj d) :=
    restrict.map (b s.l).hom ≫ v
  have e : lhs = rhs := by
    refine r.post_ext (fun k => ?_)
    change ((S.on z).seg s).app (j.obj k,d) ≫ (b s.r).hom.app (j.obj k,d) =
      (b s.l).hom.app (j.obj k,d) ≫ z.map (u.edge G s (j.obj k,d))
    rw [eb, eb]
    exact a.nat s (k,d)
  exact congrArg (fun w => w.app i) e

variable (x : (H.box (relief eff)).Rep A.Obj) (y : (G.box (relief eff)).Rep B.Obj)
  (j : H.Map G) {g : A ⟶ B} (e : x.post g.h ≅ y.pre (j.box (.id _)))
include e

private def cropSquare (v : B ⟶ C) :
    x.post (g ≫ v).h ≅ (y.post v.h).pre (j.box (.id _)) :=
  x.postIso (g.hComp v) ≪≫ isoPost e v.h

/-- Guide transfer for a strict horizontal move. -/
public lemma guide_fwd {v : B ⟶ C} (h : u.Guides S (y.post v.h)) :
    u.Guides S (x.post (g ≫ v).h) :=
  Tilt.Guides.of_iso (cropSquare x y j e v)
    (Tilt.Guides.reindex j _ (fun _ _ => rfl) h)

/-- Guide transfer along the inverse of a strict horizontal move. -/
public lemma guide_bwd [IsIso g] (r : ∃ q, (y.curry q).Resolves j)
    {v : A ⟶ C} (h : u.Guides S (x.post v.h)) :
    u.Guides S (y.post (inv g ≫ v).h) := by
  obtain ⟨q,t⟩ := r
  apply extendGuide q t
  apply Tilt.Guides.of_iso (cropSquare x y j e (inv g ≫ v)).symm
  rwa [IsIso.hom_inv_id_assoc]

end Guide


@[expose] public section
namespace Booth

open Lab Wall

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
  (X Y : Booth Q)

/-- Presentation of a streak by a turnbill, along a suffix. -/
def Guided {C : DGCat.{0}} (T : Streak C) (d : Q.E) (v : X.paid.C ⟶ C) : Prop :=
  ∃ e, (turnbill X.desk.bill e d).Guides T (X.gen.post v.h)

/-- Guide transfer criterion on a paid move. -/
def YawTransfer (g : X.paid.C ⟶ Y.paid.C) : Prop :=
  ∀ ⦃C : DGCat.{0}⦄ ⦃T : Streak C⦄ ⦃d : Q.E⦄ ⦃v : Y.paid.C ⟶ C⦄,
    Y.Guided T d v → X.Guided T d (g ≫ v)

variable {X Y} {g : X.paid.C ⟶ Y.paid.C}

lemma YawTransfer.trans {Z : Booth Q} {f : Y.paid.C ⟶ Z.paid.C}
    (w : X.YawTransfer Y g) (u : Y.YawTransfer Z f) : X.YawTransfer Z (g ≫ f) := by
  intro _ _ _ _ h
  rw [Category.assoc]
  exact w (u h)

/-- Compare marks by presenting even the destination streak as a yaw shift
on source generators. -/
lemma YawTransfer.backs [CanvasLaw] [CastLaw] [PlayLaw] (w : X.YawTransfer Y g)
    {n m : ℕ} (x : X.Valid n) (y : Y.Valid m)
    (p : X.paid.Passport Y.paid (.id _) 1 g)
    (d a b) : X.Strong d a → Y.Strong d b → a.BacksMap b g := by
  rintro ⟨e,mx⟩ ⟨e',T,t,k,h⟩
  have z : Y.Guided T d (𝟙 _) :=
    ⟨e', Tilt.Guides.of_iso (Y.gen.postIso (DMap.hId _)) k⟩
  have s := w z
  rw [Category.comp_id] at s
  obtain ⟨_,shift⟩ := s
  have r := y.on_.polished.valid
  exact mx.backs x.on_.polished.valid (Route.enters_id _) p
    (r.ready.seated _) (r.bench _) ⟨T,t,shift,h⟩

end Booth
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
