module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# The image closed under right roofs

Suppose an additive functor into an abelian category lifts kernel and cokernel arrows.
Then its right roofs (with denominators arrows sent to isos) form an abelian category.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

universe u

variable {B D : Ac.{u}} [Abel D] {F : AF B D}

structure LiftsBoth (F : AF B D) : Prop where
  ker : ∀ {X Y : B} (f : Mor X Y), ∃ (Z : B) (i : Mor Z X),
    (F.map i).Monic ∧ ExactA (F.map i) (F.map f)
  coker : ∀ {X Y : B} (f : Mor X Y), ∃ (Z : B) (p : Mor Y Z),
    (F.map p).Epic ∧ ExactA (F.map f) (F.map p)

namespace LiftsBoth

variable (h : F.LiftsBoth) {X Y Z : B}
include h

theorem ore (f : Mor X Z) (s : Mor Y Z) (hs : (F.map s).IsIso) :
    ∃ (W : B) (t : Mor W X) (g : Mor W Y), (F.map t).IsIso ∧
      F.map t ≫ₐ F.map f = F.map g ≫ₐ F.map s := by
  let a : Mor (bip X Y) X := bip.fst
  let b : Mor (bip X Y) Y := bip.snd
  obtain ⟨W,i,hi,e⟩ := h.ker (a ≫ₐ f - b ≫ₐ s)
  rw [F.map_sub,F.map_seq,F.map_seq] at e
  have he z : F.map f (F.map a z) = F.map s (F.map b z) ↔ ∃ w, F.map i w = z :=
    by simpa [sub_eq_zero] using e z
  refine ⟨W,i ≫ₐ a,i ≫ₐ b,?_,?_⟩
  · rw [F.map_seq, Mor.isIso_iff]
    constructor
    · rw [Mor.monic_iff]
      intro w hw
      rw [Mor.seq_apply] at hw
      have hb := ((he _).mpr ⟨w,rfl⟩).symm
      rw [hw,Mor.map_zero] at hb
      have hb := Mor.monic_iff.mp hs.monic _ hb
      apply hi
      apply (F.bipIso X Y).hom_monic
      rw [Mor.map_zero,Mor.map_zero]
      apply bip.el_ext
      · rw [← Mor.seq_apply,F.bipIso_hom_fst,Mor.map_zero]
        exact hw
      · rw [← Mor.seq_apply,F.bipIso_hom_snd,Mor.map_zero]
        exact hb
    · intro x
      obtain ⟨y,hy⟩ := hs.epic (F.map f x)
      let z := (F.bipIso X Y).inv (bip.pair x y)
      have ha : F.map a z = x := by
        rw [← Mor.seq_apply,F.bipIso_inv_fst,bip.fst_pair]
      have hb : F.map b z = y := by
        rw [← Mor.seq_apply,F.bipIso_inv_snd,bip.snd_pair]
      obtain ⟨w,hw⟩ := (he z).mp (by rw [ha,hb,hy])
      exact ⟨w,by rw [Mor.seq_apply,hw,ha]⟩
  · rw [F.map_seq,F.map_seq]
    exact Mor.ext fun w => by simp only [Mor.seq_apply]; exact (he _).mpr ⟨w,rfl⟩

omit h in
def Roof (F : AF B D) (a : Mor (F X) (F Y)) : Prop :=
  ∃ (Z : B) (s : Mor Z X) (f : Mor Z Y), (F.map s).IsIso ∧ F.map s ≫ₐ a = F.map f

omit h [Abel D] in
theorem roof_map (f : Mor X Y) : Roof F (F.map f) :=
  ⟨_,aid X,f,by rw [map_aid]; exact .aid _,by rw [map_aid,Mor.aid_seq]⟩

def roofs (h : F.LiftsBoth) (X Y : B) : AddSubgroup (Mor (F X) (F Y)) where
  carrier := {a | Roof F a}
  zero_mem' := by rw [← F.map_zero]; exact roof_map _
  neg_mem' := by
    rintro a ⟨Z,s,f,hs,e⟩
    exact ⟨Z,s,-f,hs,by rw [Mor.seq_neg,e,map_neg]⟩
  add_mem' := by
    rintro a b ⟨Z,s,f,hs,e⟩ ⟨W,t,g,ht,d⟩
    obtain ⟨V,i,j,hi,u⟩ := h.ore s t ht
    refine ⟨V,i ≫ₐ s,i ≫ₐ f + j ≫ₐ g,by rw [map_seq]; exact hi.seq hs,?_⟩
    rw [map_seq,Mor.seq_add,Mor.seq_assoc,e,u,Mor.seq_assoc,d,map_add,map_seq,map_seq]

theorem seq {a : Mor (F X) (F Y)} {b : Mor (F Y) (F Z)} :
    Roof F a → Roof F b → Roof F (a ≫ₐ b) := by
  rintro ⟨U,s,f,hs,e⟩ ⟨W,t,g,ht,d⟩
  obtain ⟨V,i,j,hi,u⟩ := h.ore f t ht
  refine ⟨V,i ≫ₐ s,j ≫ₐ g,by rw [map_seq]; exact hi.seq hs,?_⟩
  rw [map_seq,← Mor.seq_assoc,Mor.seq_assoc (F.map i),e,u,Mor.seq_assoc,d,map_seq]

def data (h : F.LiftsBoth) : Serre.Data B where
  Hom X Y := h.roofs X Y
  map f := ⟨F.map f,roof_map _⟩
  seq a b := ⟨_,h.seq a.prop b.prop⟩
  map_seq f g := Subtype.ext (F.map_seq f g)
  map_add f g := Subtype.ext (F.map_add f g)
  id_seq f := Subtype.ext (show F.map (aid _) ≫ₐ f.val = f.val by simp)
  seq_id f := Subtype.ext (show f.val ≫ₐ F.map (aid _) = f.val by simp)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add ..)

def incl : AF h.data.cat D where
  obj X := F X
  map a := a.val
  map_seq _ _ := rfl
  map_add _ _ := rfl
  map_aid X := F.map_aid X

set_option backward.isDefEq.respectTransparency.types false in
def model : ModelA h.data.cat where
  El X := El (F X)
  act a := (h.incl.map a).addHom
  act_seq a b x := Mor.seq_apply _ _ x
  act_add a b x := Mor.add_apply _ _ x
  act_aid x := by
    change h.incl.map (aid _) x = x
    simp

theorem incl_faithful : h.incl.Faithful := fun _ _ _ _ u => Subtype.ext u

theorem incl_roof (a : Mor (h.data.F X) (h.data.F Y)) :
    Roof F (h.incl.map a) := a.prop

-- Several Ac's with defeq objects
set_option backward.isDefEq.respectTransparency false in
instance : Abel h.data.cat where
  model := h.model
  good := {
    faithful := fun _ _ u => h.incl_faithful (Mor.ext u)
    reflects := by
      intro X Y a ha
      obtain ⟨Z,s,f,hs,e⟩ := h.incl_roof a
      have hi : (h.incl.map a).IsIso := Mor.isIso_iff.mpr ha
      have r : Roof F hi.iso.inv := by
        refine ⟨Z,f,s,by rw [← e]; exact hs.seq hi,?_⟩
        rw [← e,Mor.seq_assoc,show h.incl.map a ≫ₐ hi.iso.inv = aid _ from hi.iso.hom_inv]
        exact Mor.seq_aid _
      refine ⟨⟨_,r⟩,?_,?_⟩ <;> apply h.incl_faithful <;> rw [map_seq,map_aid]
      exact hi.iso.hom_inv
      exact hi.iso.inv_hom
    hasKer := by
      intro X Y a
      obtain ⟨Z,s,f,hs,e⟩ := h.incl_roof a
      obtain ⟨K,i,hi,ex⟩ := h.ker f
      refine ⟨K,h.data.F.map (i ≫ₐ s),?_⟩
      change (F.map (i ≫ₐ s)).Monic ∧ ExactA _ _
      change _ ∧ ExactA (F.map (i ≫ₐ s)) (h.incl.map a)
      rw [F.map_seq]
      refine ⟨hi.seq hs.monic,fun x => ?_⟩
      obtain ⟨z,rfl⟩ := hs.epic x
      rw [← Mor.seq_apply,e,ex z]
      exact exists_congr fun _ => by rw [Mor.seq_apply]; exact ⟨congrArg _,fun h => hs.monic h⟩
    hasCoker := by
      intro X Y a
      obtain ⟨Z,s,f,hs,e⟩ := h.incl_roof a
      obtain ⟨Q,p,hp,ex⟩ := h.coker f
      refine ⟨Q,h.data.F.map p,hp,?_⟩
      change ExactA (h.incl.map a) (F.map p)
      intro y
      rw [ex y,← e]
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨_,(Mor.seq_apply ..).symm.trans hz⟩
      · rintro ⟨x,hx⟩
        obtain ⟨z,rfl⟩ := hs.epic x
        exact ⟨z,(Mor.seq_apply ..).trans hx⟩
  }

theorem incl_exact : h.incl.Exact := by
  intro _ _ _ _ _ e
  exact ⟨e.monic,e.exact,e.epic⟩

end LiftsBoth
end OAI.NumberTheory.Langlands.AF
