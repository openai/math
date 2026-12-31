module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict

/-!
# Functoriality equations for Tw and complexes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

universe u v w

open _root_.CategoryTheory

namespace tw

variable {D : DGCat.{u}} {E : DGCat.{v}} {A : DGCat.{w}}

private lemma δ_ext {X : Frame E} {s t : Mat X X} {h : Good s} {k : Good t} (e : s = t) :
    Object.mk X s h = Object.mk X t k := by
  cases e
  rfl

lemma tw_single (F : Strict D E) (x) :
    F.tw.obj (single D x) = single E (F.obj x) := by
  exact δ_ext (map_zero (tw.map F))

lemma ι_tw (F : Strict D E) :
    F.tw.comp (ι D) = (ι E).comp F :=
  Strict.ext (fun x => tw_single F x) (fun _ => .refl _)

lemma id_tw (D : DGCat) : (Strict.id D).tw = Strict.id (tw D) := rfl

lemma comp_tw (G : Strict E A) (F : Strict D E) :
    (G.comp F).tw = G.tw.comp F.tw := rfl

end tw

namespace cpx

variable (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {D : Type v} [Category.{0} D] [Preadditive D] [Linear ℚ D]
  {E : Type w} [Category.{0} E] [Preadditive E] [Linear ℚ E]

lemma map_id : map (𝟭 C) = Strict.id (cpx C) := rfl

variable {C} (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

lemma map_comp : map (F ⋙ G) = (map G).comp (map F) := rfl

lemma map_single (x : C) : (map F).obj (single C x) = single D (F.obj x) :=
  tw.tw_single (lin.map F) x

lemma ι_map : ι C ⋙ (map F).h = F ⋙ ι D := by
  change lin.ι C ⋙ (tw.ι (lin C)).h ⋙ (lin.map F).tw.h =
    F ⋙ lin.ι D ⋙ (tw.ι (lin D)).h
  rw [← Strict.comp_h, tw.ι_tw,
    Strict.comp_h, ← Functor.assoc, lin.ι_map, Functor.assoc]

end cpx
end OAI.NumberTheory.Langlands.DG
