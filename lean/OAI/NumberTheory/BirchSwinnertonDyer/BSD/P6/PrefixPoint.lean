module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.DepthBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar

/-!
# Pointwise evaluation of propagators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Depth SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C}

/-- Constant depth sequence with shape a rapid list, as an object
of the category of entire propagators. -/
abbrev RList.entN (l : RList) (W : C) : EntNCat C :=
  ⟨⟨l.pSeq (Formal.of W)⟩, l.pShape_nonneg⟩

namespace PCat

variable {b : PBase W I} {X Y Z : PCat b}

/-- Underlying entire propagator at a point. -/
def Hom.ent (f : X ⟶ Y) (i : I) :
    (X.l i).entN W ⟶ (Y.l i).entN W :=
  ⟨⟨f.mat.mat i, by
    obtain ⟨l,r,h⟩ := f.good.pmBound i
    exact h.entire.isPropagator⟩⟩

lemma ent_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g).ent i = f.ent i ≫ g.ent i := rfl

lemma ent_del {a : ℝ} {f : X ⟶ Y} (hf : Del a f) (i : I) :
    Del a (f.ent i) := by
  obtain ⟨l,r,ha,h⟩ := PMatrix.Delay.pmBound hf X.format Y.format i
  exact ⟨_, (), ha, h.entire⟩

/-- Pointwise evaluation into the Karoubi envelope of entire propagators. -/
@[instance_reducible] def evalEnt (b : PBase W I) (i : I) :
    PCat b ⥤ FKar (EntNCat C) where
  obj X := {
    X := (X.l i).entN W
    p := Hom.ent (𝟙 X) i
    idem := by rw [← ent_comp, Category.id_comp]
    fast := ent_del (Del.id X) i }
  map {X Y} f := FKar.mkHom (f.ent i) (by
    change Hom.ent (𝟙 X) i ≫ f.ent i = _
    rw [← ent_comp, Category.id_comp]) (by
    change f.ent i ≫ Hom.ent (𝟙 Y) i = _
    rw [← ent_comp, Category.comp_id])
  map_id _ := rfl
  map_comp _ _ := rfl

variable (i : I)

instance : (evalEnt b i).Additive where map_add := rfl

instance : PreservesDel (evalEnt b i) where map_del h := ent_del h i


lemma evalEnt_obj_X (X : PCat b) :
    ((evalEnt b i).obj X).X = (X.l i).entN W := rfl

lemma evalEnt_obj_p (X : PCat b) :
    ((evalEnt b i).obj X).p = Hom.ent (𝟙 X) i := rfl

lemma evalEnt_map_f (f : X ⟶ Y) :
    ((evalEnt b i).map f).f = f.ent i := rfl

lemma evalEnt_map_mat (f : X ⟶ Y) :
    ((evalEnt b i).map f).f.hom.mat = f.mat.mat i := rfl

lemma evalEnt_ext {f g : X ⟶ Y}
    (h : ∀ i, (evalEnt b i).map f = (evalEnt b i).map g) : f = g :=
  Hom.ext <| PMatrix.ext fun i r c =>
    congrArg (fun k : (evalEnt b i).obj X ⟶ (evalEnt b i).obj Y =>
      k.f.hom.mat.ent r c) (h i)

instance [Subsingleton I] : (evalEnt b i).Faithful where
  map_injective h := evalEnt_ext (fun j => Subsingleton.elim i j ▸ h)

lemma reindex_evalEnt {J : Type*} {c : PBase W J} {r : J → I}
    (hr : b.CanReindex c r) (j : J) :
    reindex hr ⋙ evalEnt c j = evalEnt b (r j) := rfl

end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
