module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Cargo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageDeck

/-!
The market: action quotient presented on any common bridge site.
Lane induces dense equivariant views, upstairs and on quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l] {e : Retag k l}
variable {G : Type} [Group G]

section
variable {D : Display k} {E : Display l} {i : View e D E}
variable {P : Presentation D} {Q : Presentation E}

abbrev LabelView.mate (L : LabelView i P Q) (s : P.Act G) (t : Q.Act G)
    (h : ∀ g X x, L.atX ((s.hom g).app X x) = (t.hom g).app _ (L.atX x)) :
    Mate s.deck t.deck L.view where
  m {X Y} f := t.arr (s.deck.tag f) (i.map (s.proj.map f)) (by
    change Q.Matches (i.map _) ((t.hom _).app _ (L.atX _)) _
    rw [← h]
    exact L.match' (s.matches_tag f))
  comp _ _ := t.hom_ext rfl (i.map_comp ..)
  incl _ := t.hom_ext rfl rfl
  base _ := i.base_map _
  tag _ := rfl

end

open Context
variable {C : Type 2} [Category.{1} C] {B : Display l}
variable (r : B.Test ⥤ C) {A : C}

abbrev ride (a : G →* End A) : (cargo r A 1).Act G where
  hom g := {
    app := fun _ x i => x i ≫ a g
    resp := by
      intro _ _ f x y h
      change x = fun _ => r.map f ≫ _ at h
      subst x
      exact funext (fun _ => Category.assoc ..)
  }
  one _ _ := funext (fun _ => by dsimp only; rw [map_one,End.one_def,Category.comp_id])
  mul _ _ _ _ := funext (fun _ => by dsimp only; rw [map_mul]; exact (Category.assoc ..).symm)

abbrev market (a : G →* End A) := (ride r a).deck

variable {Z : Type} [Group Z] {F : Frame k Z} {p : F.site.Sh ⥤ C}
variable {S : Tower p}
variable {r} (b : Lane e S true r A)
variable (a : G →* End A) (ψ : G →* Z)

abbrev Lane.exportMate (h : ∀ g, action p true (ψ g) ≫ b.way.hom = b.way.hom ≫ a g) :
    Mate (F.unaryDeck ψ) (market r a) (b.load 1) :=
  (b.codec 1).mate (F.act true ((shiftHom _).comp ψ)) _ (by
    rintro g X ⟨x⟩
    refine funext (fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim ..
    exact b.tag_diag (shift _ (ψ g)) (fun _ => a g) (fun j => by
      obtain rfl : j = 0 := Subsingleton.elim ..
      exact h g) x 0)

lemma Lane.simple [IsSite F.site] [IsSite B] (b : Lane e S true r A)
    (hs : SimpleSite (F.pow 1)) : SimpleSite (cargo r A 1).site :=
  simpleView (b.load 1) hs


lemma Lane.denseMarket [IsSite F.site] [IsSite B]
    (h : ∀ g, action p true (ψ g) ≫ b.way.hom = b.way.hom ≫ a g) :
    IsDenseView (b.exportMate a ψ h).view :=
  inferInstance

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
