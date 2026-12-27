module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixPoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Lift

/-!
# Evaluating with an invariant subquotient

Flagged version of `PCat.evalEnt` and `evalEntire`, into
propagators on `FlagBan`. We only need invariance for the
algebra at the point in question. Forgetting flags recovers
the old evaluation strictly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P6.PCat

open Depth SharedCat P3.Vol FlagBan

variable {P : Probe} [P.Saturated] {I : Type*} (W : FlagBan ℝ P)

section
variable {b : PBase W.obj I} (i : I)
  (h : (b.S i : Set _) ⊆ {f : End W.obj | W.Pres W f})
  {X Y Z : PCat b}

/-- The underlying map at a point. -/
def Hom.flag (f : X ⟶ Y) :
    (X.l i).entN W ⟶ (Y.l i).entN W :=
  ⟨EntPres.lift (f := (f.ent i).hom)
    (fun j k n => h (f.supported i j k n))⟩

lemma flag_U (f : X ⟶ Y) :
    (entU ℝ P).map (f.flag W i h).hom = (f.ent i).hom := rfl

lemma flag_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).flag W i h = f.flag W i h ≫ g.flag W i h :=
  ObjectProperty.hom_ext _ ((entU ℝ P).map_injective
    ((entU ℝ P).map_comp (f.flag W i h).hom (g.flag W i h).hom).symm)

lemma flag_del {a : ℝ} {f : X ⟶ Y} (hf : Del a f) :
    Del a (f.flag W i h) :=
  DNCat.del_iff.mpr ((entU_reflects ℝ P).delayed (ent_del hf i))

end

variable (b : PBase W.obj I) (i : I)
  (h : (b.S i : Set _) ⊆ {f : End W.obj | W.Pres W f})

/-- Pointwise evaluation preserving delays. -/
@[instance_reducible]
def evalFlag : PCat b ⥤ FKar (EntNCat (FlagBan ℝ P)) where
  obj X :=
    { X := (X.l i).entN W
      p := Hom.flag W i h (𝟙 X)
      idem := by rw [← flag_comp, Category.id_comp]
      fast := flag_del W i h (Del.id X) }
  map {X Y} f := FKar.mkHom (f.flag W i h)
    ((flag_comp W i h (𝟙 X) f).symm.trans (by rw [Category.id_comp]))
    ((flag_comp W i h f (𝟙 Y)).symm.trans (by rw [Category.comp_id]))
  map_id X := rfl
  map_comp f g := FKar.hom_ext (flag_comp W i h f g)


instance : (evalFlag W b i h).Additive where
  map_add := FKar.hom_ext (ObjectProperty.hom_ext _ ((entU ℝ P).map_injective rfl))

instance : PreservesDel (evalFlag W b i h) where
  map_del d := FKar.del_iff.mpr (flag_del W i h d)

abbrev evalFlagEntire : PCat b ⥤ FKar (EntCat (FlagBan ℝ P)) :=
  evalFlag W b i h ⋙ FKar.map (DNCat.ι _)

lemma evalFlagEntire_map {X Y : PCat b} (f : X ⟶ Y) :
    (entU ℝ P).map (((evalFlagEntire W b i h).map f).f) = (f.ent i).hom := rfl

end BSD.P6.PCat

end OAI.NumberTheory.BirchSwinnertonDyer
