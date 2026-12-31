module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Linear

/-!
# Additive structure on equivariant morphisms
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {M N P : EQC G}

section

local instance : Zero (M ⟶ N) := ⟨⟨0, by simp⟩⟩

local instance : Add (M ⟶ N) := ⟨fun f g => ⟨f.hom + g.hom, by simp⟩⟩

local instance : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, by simp⟩⟩

local instance : AddCommGroup (M ⟶ N) where
  sub f g := ⟨f.hom - g.hom, by simp⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := hom_ext (add_assoc f.hom g.hom h.hom)
  zero_add f := hom_ext (zero_add f.hom)
  add_zero f := hom_ext (add_zero f.hom)
  neg_add_cancel f := hom_ext (neg_add_cancel f.hom)
  add_comm f g := hom_ext (add_comm f.hom g.hom)
  sub_eq_add_neg f g := hom_ext (sub_eq_add_neg f.hom g.hom)

instance : Preadditive (EQC G) where
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ _ _ _ := rfl

end

@[simp] lemma zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp] lemma add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] lemma neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl

@[simp] lemma sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl

instance : (forget G).Additive where
  map_add := by intros; rfl

instance {f : X ⟶ Y} (g : GD.Map G H f) : (pull g).Additive where
  map_add := by intros; rfl

end OAI.NumberTheory.Langlands.AG.EQC
