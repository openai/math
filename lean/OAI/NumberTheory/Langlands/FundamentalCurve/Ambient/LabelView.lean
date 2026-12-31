module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite

/-!
Transporting presentations along a dense view.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {e : Retag k l} {i : View e D E}

/-- Local identification of labels along a view. -/
structure LabelView (i : View e D E) (P : Presentation D) (Q : Presentation E) where
  atX {X} : P.val X → Q.val (i.obj X)
  match' {X Y : D.Test} {f : X ⟶ Y} {x y} :
    P.Matches f x y → Q.Matches (i.map f) (atX x) (atX y)
  cover {X} (y : Q.val (i.obj X)) :
    Locally X (fun _ f => ∃ x, Q.Matches (i.map f) (atX x) y)
  sep {X} {u v : P.val X} : Q.rel _ (atX u) (atX v) →
    Locally X (fun _ f => P.rel _ (P.map f u) (P.map f v))

namespace LabelView

variable {P : Presentation D} {Q : Presentation E}
variable (L : LabelView i P Q)

abbrev view : View e P.site Q.site where
  data X := ⟨i.data (P.proj.obj X),L.atX (P.label X)⟩
  map' f := Q.arr _ (L.match' (P.proj_matches f))
  id' _ := Q.hom_ext (i.map_id _)
  comp' _ _ := Q.hom_ext (i.map_comp ..)
  base' _ := i.base_map _

instance [IsSiteView i] : IsSiteView L.view where
  vflat h :=
    have m := i.vflat (h.map P.proj)
    ⟨(Q.cartesian_iff _).2 m.cartesian,m.flat⟩

variable [IsSite D] [IsSite E] [IsDenseView i]

omit [IsSite E] in
lemma hit (Y : E.Test) (y : Q.val Y) :
    Locally Y (fun Z f => ∃ X, ∃ a : Z ⟶ i.obj X, ∃ b : i.obj X ⟶ Y, ∃ x,
      a ≫ b = f ∧ Q.Matches b (L.atX x) y) := by
  refine (i.hit Y).bind ?_
  rintro Z _ ⟨X,a,b,rfl⟩
  have u : Locally (i.obj X) (fun T f => ∃ W, ∃ c : T ⟶ i.obj W, ∃ d : i.obj W ⟶ Y,
      ∃ x, c ≫ d = f ≫ b ∧ Q.Matches d (L.atX x) y) :=
    i.mapLocally (L.cover (Q.map b y)) (by
      rintro W f ⟨x,h⟩ T c
      exact ⟨W,c,i.map f ≫ b,x,(Category.assoc ..).symm,h.comp (Q.matches_map ..)⟩)
  simpa only [Category.assoc] using u.pull a

instance : IsDenseView L.view where
  cover Y := by
    refine (Locally.comap Q.proj (L.hit _ (Q.label Y))).mono ?_
    rintro Z f ⟨X,a,b,x,h,hx⟩
    refine ⟨P.test X x,Q.arr a ?_,Q.arr b hx,Q.hom_ext h⟩
    exact (Q.matches_comp_iff hx _ _).mp (by rw [h];exact Q.proj_matches f)

  full {X Y} f := by
    refine (Locally.comap P.proj (IsDenseView.full (F := i) (Q.proj.map f))).bind ?_
    rintro Z p ⟨a,ha⟩
    have h : Q.Matches (i.map a) (L.atX (P.label Z)) (L.atX (P.label Y)) := by
      rw [ha]
      exact Q.proj_matches (L.view.map p ≫ f)
    have eq : Q.rel _ (L.atX (P.label Z)) (L.atX (P.map a (P.label Y))) :=
      (Q.equiv _).trans h ((Q.equiv _).symm (L.match' (P.matches_map ..)))
    refine (Locally.comap P.proj (L.sep eq)).mono ?_
    intro W q hq
    refine ⟨P.arr (P.proj.map q ≫ a) ?_, Q.hom_ext ?_⟩
    · rw [Presentation.Matches,P.map_comp]
      exact (P.equiv _).trans (P.proj_matches q) hq
    · change i.map (_ ≫ a) = i.map (P.proj.map (q ≫ p)) ≫ _
      rw [P.proj.map_comp,i.map_comp,i.map_comp,ha,Category.assoc]
  faithful f g eq :=
    (Locally.comap P.proj (IsDenseView.faithful (F := i) (P.proj.map f) (P.proj.map g)
      (congrArg Q.proj.map eq))).mono (fun _ _ h => P.hom_ext h)

end LabelView
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
