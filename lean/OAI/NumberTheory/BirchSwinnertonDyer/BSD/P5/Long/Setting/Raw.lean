module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Ledger.Logbook
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Routes
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Limits


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

variable {g : Setting} {C : Type*} [Category* C]

namespace Ledger
open Venue

section
variable [Preadditive C] (L : g.Ledger C)
variable {n : ℤ} (i j : Rope.Center n)

lemma expression (t : g.Tags) :
    (g.taste n i j t).expr.eval L.X.val =
      L.Sys.active 0 n i ≫ L.beginLeg i t ≫ liftBlock i j L.y ≫ L.finish j := by
  erw [g.taste_eq,Taste.eval_expr]
  change see (g.localize _ L.X) (g.foilPre i) ≫ _ ≫
    see L.Y (g.savory i j t).middle ≫ _ ≫
    see (g.localize _ L.X) (Form.rel (g.landing_cover j)) = _
  erw [see_foilPre_global i L.law, see_middle i j t L.y, see_rel, beginLeg]
  simp only [Category.assoc]
  rfl

lemma expression_total :
    (g.whole n i j).eval L.X.val =
      L.Sys.active 0 n i ≫ (∑ t, L.beginLeg i t) ≫ liftBlock i j L.y ≫ L.finish j := by
  erw [eval_whole, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => L.expression i j _

end

lemma pivot [Abelian C] (L : g.Ledger C) (hs : L.X.Split)
    {n : ℤ} (i j : Rope.Center n) :
    L.Sys.run ((Rope.program g.P).delta .p n) i j = (g.whole n i j).eval L.X.val :=
  have he := L.file.epic_of_split (hs.rename _)
  (L.aligned i j (Rope.program_aligned L.file he) he).trans (L.expression_total i j).symm

end Ledger

lemma pivot_complete [Abelian C] [Limits.HasLimitsOfSize.{0,0} C] (X : g.Brine C) (l : X.Laws)
    (hs : X.Split) {n : ℤ} (i j : Rope.Center n) :
    (g.splice.sys X).run ((Rope.program g.P).delta .p n) i j = (g.whole n i j).eval X.val :=
  Ledger.pivot ⟨X,l,FaceLimit.chosen g.dom l.toLaws.subdivision⟩ hs i j

variable [Preadditive C]

section
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

private lemma byStep {α : Type*} {E : α → α → Type*} (obj : α → C)
    (s : ∀ {a b}, E a b → (obj a ⟶ obj b))
    (t : ∀ {a b}, E a b → (F.obj (obj a) ⟶ F.obj (obj b)))
    (eq : ∀ {a b} (e : E a b), F.map (s e) = t e)
    {a b} (p : Expr E a b) :
    F.map (p.eval (.total obj s)) = p.eval (.total (F.obj ∘ obj) t) := by
  have h {a b} (w : Word E a b) :
      F.map (w.eval (.total obj s)) = w.eval (.total (F.obj ∘ obj) t) := by
    induction w with
    | nil => exact F.map_id _
    | snoc w e ih =>
      change F.map (_ ≫ s e) = _ ≫ t e
      rw [F.map_comp,ih,eq]
  rw [Expr.map_eval]
  exact Expr.collect_congr p _ _ fun ⟨_,w⟩ _ => (w.map_eval _ F).symm.trans (h w)

variable (X : g.Brine C)

lemma map_expr {a b} (p : Expr g.Step a b) :
    F.map (p.eval X.val) = p.eval (X.map F).val :=
  byStep F X.obj X.step (X.map F).step (X.map_step F) p

lemma map_run {k l n m} (p : Rope.Grid g.P k n l m) (i j) :
    F.map ((g.splice.sys X).run p i j) = (g.splice.sys (X.map F)).run p i j :=
  byStep F (g.splice.sys X).obj (g.splice.sys X).step (g.splice.sys (X.map F)).step (g.splice.map_step F X) (p i j)

end

private lemma reflect_coy {A B : C} (x y : A ⟶ B)
    (e : (preadditiveCoyoneda.obj (Opposite.op A)).map x =
      (preadditiveCoyoneda.obj (Opposite.op A)).map y) : x = y := by
  have h : 𝟙 _ ≫ x = 𝟙 _ ≫ y := ConcreteCategory.congr_hom e (𝟙 A)
  simpa using h

lemma pivot (X : g.Brine C) (l : X.Laws) (hs : X.Split)
    (n : ℤ) (i j : Rope.Center n) :
    (g.splice.sys X).run ((Rope.program g.P).delta .p n) i j = (g.whole n i j).eval X.val := by
  apply reflect_coy
  erw [map_run, map_expr]
  exact pivot_complete _ (l.map _) (hs.map _) i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
