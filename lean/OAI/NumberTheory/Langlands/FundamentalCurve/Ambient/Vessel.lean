module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Tower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf

/-!
Y, the curve and action data under any ambient functor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k G : Type} [Field k] [Group G]
variable {C : Type 2} [Category.{1} C] {F : Frame k G}
variable (p : F.site.Sh ⥤ C)

/-- Y and the curve in an ambient category. -/
abbrev leg (sep) := p.obj (F.object sep (free G 1))

abbrev quotient : leg p false ⟶ leg p true := p.map (F.objectQuot _)

def action (sep) : G →* End (leg p sep) where
  toFun g := p.map (F.objectAction sep g)
  map_one' := by rw [map_one];exact p.map_id _
  map_mul' _ _ := by rw [map_mul];exact p.map_comp ..

lemma action_quotient (g : G) :
    action p false g ≫ quotient p = quotient p ≫ action p true g := by
  change p.map (F.objectSub _ _) ≫ p.map _ = p.map _ ≫ p.map (F.objectSub _ _)
  rw [← p.map_comp, ← p.map_comp, F.objectQuot_sub]

instance [p.IsEquivalence] : Epi (quotient p) := by unfold quotient; infer_instance

namespace Tower
variable {p} (S : Tower p)
variable {X Y : F.site.Test}

/-- Realizing a literal label. -/
abbrev legPt (sep) (s : F.idx X ⟶ free G 1) : S.obj X ⟶ leg p sep :=
  S.into (F.objectPt sep X s)

lemma leg_res (sep) (f : X ⟶ Y) (s) :
    S.map f ≫ S.legPt sep s = S.legPt sep (F.subst f ≫ s) := by
  rw [legPt, legPt, S.into_res,F.objectPt_res]

lemma leg_shift (sep) (s : F.idx X ⟶ free G 1) (g : G) :
    S.legPt sep s ≫ action p sep g = S.legPt sep (s ≫ shift _ g) := by
  change S.into _ ≫ p.map (F.objectSub _ _) = _
  rw [S.into_post,F.objectSub_pt]

lemma leg_quotient (s : F.idx X ⟶ free G 1) :
    S.legPt false s ≫ quotient p = S.legPt true s := by
  rw [legPt,legPt,quotient,S.into_post,F.objectQuot_pt]

lemma leg_local (sep) (a : S.obj X ⟶ leg p sep) :
    Locally X (fun _ f => ∃ s, S.legPt sep s = S.map f ≫ a) :=
  (S.label_local (F.space sep _) a).mono (by rintro _ _ ⟨⟨s⟩,h⟩; exact ⟨s,h⟩)

lemma leg_ext (sep) {W : C} {f g : leg p sep ⟶ W}
    (h : ∀ X (s : F.idx X ⟶ free G 1), S.legPt sep s ≫ f = S.legPt sep s ≫ g) :
    f = g :=
  S.label_ext (F.space sep _) (fun X s => h X s.down)

lemma leg_desc {W : C} (t : ∀ X, (F.idx X ⟶ free G 1) → (S.obj X ⟶ W))
    (ht : ∀ {X Y} (f : X ⟶ Y) s, S.map f ≫ t Y s = t X (F.subst f ≫ s)) :
    ∃ g : leg p false ⟶ W, ∀ X s, S.legPt false s ≫ g = t X s := by
  obtain ⟨g,h⟩ := S.label_desc (F.space false (free G 1)) (fun X x => t X x.down) (by
    rintro X Y f ⟨s⟩ ⟨u⟩ he
    change t X s = S.map f ≫ t Y u
    rw [show s = _ from F.agree_false.mp he,ht])
  exact ⟨g,fun X s => h X (.up s)⟩

lemma leg_equal [IsSite F.site] [F.TubeLaw] (s t : F.idx X ⟶ free G 1) :
    S.legPt true s = S.legPt true t ↔ F.Agree true X s t :=
  S.into_bijective.1.eq_iff.trans F.objectPt_eq

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
