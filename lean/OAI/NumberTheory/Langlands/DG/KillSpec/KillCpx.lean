module

public import OAI.NumberTheory.Langlands.DG.KillSpec
public import OAI.NumberTheory.Langlands.DG.TwNatural

/-!
# Kill specs on complexes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.KillSpec

open _root_.CategoryTheory CategoryTheory.Functor

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
  {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]
  {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  (P : KillSpec (cpx A)) (Q : KillSpec (cpx B)) (R : KillSpec (cpx C))
  {D : DGCat}

/-- Vertex of a generator. -/
abbrev corner (x : A) : P.shape.Obj := cpx.single A x

/-- Evaluated functor on generators. -/
abbrev run (f : Diag P.shape D) : A ⥤ D.Obj := cpx.ι A ⋙ P.read f

/-- Evaluation on diagrams, parameterized by generators. -/
abbrev screen (D : DGCat) : A ⥤ (Diag P.shape D ⥤ D.Obj) := cpx.ι A ⋙ P.panel D

lemma run_obj (f : Diag P.shape D) (x) :
    (P.run f).obj x = f.ob (P.corner x) := rfl

lemma screen_obj (D : DGCat) (x) :
    (P.screen D).obj x = (vert D (P.corner x)).h := rfl

lemma screen_map {x y} (g : x ⟶ y) (f : Diag P.shape D) :
    ((P.screen D).map g).app f = (P.run f).map g := rfl

lemma run_comp {E : DGCat.{0}} (F : Enh E D) (f : Diag P.shape E) :
    P.run (F.comp f) = P.run f ⋙ F.h := by
  rw [run, run, P.read_comp, Functor.assoc]

lemma run_lift (F : Enh (cpx A) D) (h) :
    P.run (P.lift F h) = cpx.ι A ⋙ F.h := by rw [run, P.read_lift]

lemma screen_pre {E : DGCat.{0}} (f : Diag P.shape E) (D : DGCat) :
    P.screen D ⋙ (whiskeringLeft ..).obj (f.pre D).h = P.run f ⋙ (underlying E D).flip := by
  rw [screen, run, Functor.assoc, P.panel_pre, Functor.assoc]

/-- Functor respects relations on complexes. -/
abbrev Admits (F : A ⥤ B) [F.Additive] := P.Allows Q (cpx.map F).enh

lemma admits_of_rel (F : A ⥤ B) [F.Additive]
    (h : ∀ X, P.rel X → Q.rel ((cpx.map F).obj X)) :
    P.Admits Q F := P.allows_of_rel Q _ h

lemma admits_id : P.Admits P (𝟭 A) := by
  rw [Admits, cpx.map_id, Strict.id_enh]
  exact P.allows_eta

namespace Admits

variable {P Q R} {F : A ⥤ B} [F.Additive] {G : B ⥤ C} [G.Additive]

lemma trans (h : P.Admits Q F) (k : Q.Admits R G) :
    P.Admits R (F ⋙ G) := by
  rw [Admits, cpx.map_comp, Strict.comp_enh]
  exact k.comp h

lemma map_id (h : P.Admits P (𝟭 A)) : h.map = .id _ := by
  rw [h.map_congr P.allows_eta (by rw [cpx.map_id, Strict.id_enh]), Allows.map_eta]

lemma map_trans (h : P.Admits Q F) (k : Q.Admits R G) :
    (h.trans k).map = k.map.comp h.map := by
  rw [(h.trans k).map_congr (k.comp h) (by rw [cpx.map_comp, Strict.comp_enh]),
    Allows.map_comp]

lemma congr_map (h : P.Admits Q F) {F' : A ⥤ B} [F'.Additive]
    (h' : P.Admits Q F') (e : F = F') : h.map = h'.map := by cases e; rfl

lemma map_corner (h : P.Admits Q F) (x) :
    h.map.obj (P.corner x) = Q.corner (F.obj x) :=
  cpx.map_single F x

lemma run_pull (h : P.Admits Q F) (f : Diag Q.shape D) :
    P.run ((h.map.pull D).obj f) = F ⋙ Q.run f := by
  rw [run, run, h.read_pull, Strict.enh_h, ← Functor.assoc, cpx.ι_map, Functor.assoc]

lemma screen_pull (h : P.Admits Q F) (D : DGCat) :
    P.screen D ⋙ (whiskeringLeft ..).obj (h.map.pull D).h = F ⋙ Q.screen D := by
  rw [screen, screen, Functor.assoc, h.panel_pull, Strict.enh_h, ← Functor.assoc,
    cpx.ι_map, Functor.assoc]

end Admits
end OAI.NumberTheory.Langlands.DG.KillSpec
