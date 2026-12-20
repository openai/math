module
public import OAI.NumberTheory.BSD.Cat.Cyl.Rel
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# More operations on relations

See `OAI.NumberTheory.BSD/Cat/Cyl/Rel.lean` for the definitions of `Corr`, `trans`, `rev`, etc.

* Pointwise addition of relations.
* Image and preimage under a relation.
* Effect of additive functors (including tensoring with an object).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} {X Y Z : C.Obj}

namespace Obj.Corr

/-! ### Pointwise addition -/

instance : Zero (Corr X Y) := ⟨(0 : X ⟶ₒ Y).corr⟩

@[simp] theorem zero_apply {x : X} {y : Y} : (0 : Corr X Y) x y ↔ y = 0 :=
  eq_comm

instance : Neg (Corr X Y) where
  neg r := ofCut (r.isCut.comp ((IsHom.fst X Y).prod (IsHom.snd X Y).neg)).cut

theorem neg_apply {r : Corr X Y} {x y} : (-r) x y ↔ r x (-y) := .rfl

instance : Add (Corr X Y) where
  add r s :=
    ofCut (show (X ×ₒ Y).IsCut (fun p => ∃ y₁, r p.1 y₁ ∧ s p.1 (p.2 - y₁)) from
      let f := IsHom.fst (X ×ₒ Y) Y
      let x := (IsHom.fst X Y).comp f
      let y := (IsHom.snd X Y).comp f
      let z := IsHom.snd (X ×ₒ Y) Y
      IsCut.ex (without_expected_type
        (r.isCut.comp (x.prod z)).and (s.isCut.comp (x.prod (y.sub z))))).cut

theorem add_apply' {r s : Corr X Y} {x y} :
    (r + s) x y ↔ ∃ z, r x z ∧ s x (y - z) :=
  .rfl

theorem add_apply {r s : Corr X Y} {x y} :
    (r + s) x y ↔ ∃ y₁, r x y₁ ∧ ∃ y₂, s x y₂ ∧ y₁ + y₂ = y := by
  rw [add_apply']
  constructor
  · rintro ⟨z,hr,hs⟩
    exact ⟨_,hr,_,hs,by simp⟩
  · rintro ⟨z,hr,w,hs,rfl⟩
    exact ⟨_,hr,by simpa⟩

instance : AddCommMonoid (Corr X Y) where
  zero_add r := ext fun _ _ => by simp [add_apply']
  add_zero r := ext fun _ _ => by simp [add_apply]
  add_comm r s := by
    ext
    rw [add_apply, add_apply]
    constructor <;>
      rintro ⟨_,ha,_,hb,rfl⟩ <;>
      exact ⟨_,hb,_,ha,add_comm ..⟩
  add_assoc r s t := by
    ext
    simp only [add_apply]
    constructor
    · rintro ⟨_,⟨_,hr,_,hs,rfl⟩,_,ht,rfl⟩
      exact ⟨_,hr,_,⟨_,hs,_,ht,rfl⟩,(add_assoc ..).symm⟩
    · rintro ⟨_,hr,_,⟨_,hs,_,ht,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hr,_,hs,rfl⟩,_,ht,add_assoc ..⟩
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Corr X Y) where
  add_le_add_left r s h t := by
    rw [le_def] at *
    simp only [add_apply']
    exact fun _ _ ⟨z,hr,ht⟩ => ⟨z,h hr,ht⟩

instance : InvolutiveNeg (Corr X Y) where
  neg_neg r := ext fun _ _ => by simp [neg_apply]

instance : Sub (Corr X Y) where
  sub r s := r + -s

theorem sub_eq_add_neg (r s : Corr X Y) : r - s = r + -s := rfl

theorem sub_apply {r s : Corr X Y} {x y} :
    (r - s) x y ↔ ∃ y₁, r x y₁ ∧ ∃ y₂, s x y₂ ∧ y₁ - y₂ = y := by
  rw [sub_eq_add_neg, add_apply]
  constructor
  · rintro ⟨_,hr,z,hs,rfl⟩
    exact ⟨_,hr,_,neg_apply.mp hs,by simp⟩
  · rintro ⟨_,hr,z,hs,rfl⟩
    exact ⟨_,hr,-z,(by simpa [neg_apply]),(_root_.sub_eq_add_neg ..).symm⟩

theorem neg_mono {r s : Corr X Y} (h : r ≤ s) : -r ≤ -s := by
  rw [le_def] at *
  exact fun _ _ hx => h hx

end Obj.Corr

namespace Obj.Hom
open Corr

theorem corr_zero : (0 : X ⟶ₒ Y).corr = 0 := rfl

theorem corr_neg (f : X ⟶ₒ Y) : (-f).corr = -f.corr :=
  Corr.ext fun _ _ => by simp [neg_apply, Corr.neg_apply, neg_eq_iff_eq_neg]

theorem corr_add (f g : X ⟶ₒ Y) : (f + g).corr = f.corr + g.corr :=
  Corr.ext fun _ _ => by simp [Corr.add_apply]

theorem corr_sub (f g : X ⟶ₒ Y) : (f - g).corr = f.corr - g.corr :=
  Corr.ext fun _ _ => by simp [Corr.sub_apply]

end Obj.Hom

namespace Obj.Corr

/-! ### Image, preimage -/

variable (r : Corr X Y) (U : X.Cut) (V : Y.Cut)

def map : Y.Cut :=
  (X.snd Y).map (r.cut ⊓ (X.fst Y).comap U)

def comap : X.Cut := r.rev.map V

def range : Y.Cut := r.map ⊤
def indet : Y.Cut := r.map ⊥
def dom : X.Cut := r.comap ⊤
def ker : X.Cut := r.comap ⊥

@[simp] theorem map_top : r.map ⊤ = r.range := rfl
@[simp] theorem map_bot : r.map ⊥ = r.indet := rfl
@[simp] theorem comap_top : r.comap ⊤ = r.dom := rfl
@[simp] theorem comap_bot : r.comap ⊥ = r.ker := rfl

@[simp] theorem rev_map : r.rev.map V = r.comap V := rfl
@[simp] theorem rev_comap : r.rev.comap U = r.map U := rfl
@[simp] theorem rev_range : r.rev.range = r.dom := rfl
@[simp] theorem rev_indet : r.rev.indet = r.ker := rfl
@[simp] theorem rev_dom : r.rev.dom = r.range := rfl
@[simp] theorem rev_ker : r.rev.ker = r.indet := rfl

variable {r U V}

theorem mem_map {y} : y ∈ r.map U ↔ ∃ x ∈ U, r x y := by
  rw [map, Hom.mem_map]
  constructor
  · rintro ⟨p,⟨hr,h⟩,rfl⟩; exact ⟨p.1,h,hr⟩
  · rintro ⟨x,h,hr⟩; exact ⟨(x,y),⟨hr,h⟩,rfl⟩

theorem mem_comap {x} : x ∈ r.comap V ↔ ∃ y ∈ V, r x y :=
  mem_map (r := r.rev)

theorem mem_range {y} : y ∈ r.range ↔ ∃ x, r x y := by
  rw [range, mem_map]
  simp

theorem mem_dom {x} : x ∈ r.dom ↔ ∃ y, r x y :=
  mem_range (r := r.rev)

@[simp] theorem mem_indet {y} : y ∈ r.indet ↔ r 0 y := by
  rw [indet, mem_map]
  simp

@[simp] theorem mem_ker {x} : x ∈ r.ker ↔ r x 0 :=
  mem_indet (r := r.rev)

variable (r U V)

theorem trans_map (s : Corr Y Z) (U : X.Cut) : (r ;;ₒ s).map U = s.map (r.map U) := by
  ext
  simp only [mem_map, trans_apply]
  exact ⟨fun ⟨x,hx,y,h,k⟩ => ⟨y,⟨x,hx,h⟩,k⟩, fun ⟨y,⟨x,hx,h⟩,k⟩ => ⟨x,hx,y,h,k⟩⟩

theorem trans_comap (s : Corr Y Z) (W : Z.Cut) :
    (r ;;ₒ s).comap W = r.comap (s.comap W) := by
  rw [comap, rev_trans, trans_map]; rfl

theorem map_mono : Monotone r.map := by
  intro _ _ h y hy
  obtain ⟨x,hx,k⟩ := mem_map.mp hy
  exact mem_map.mpr ⟨x,h hx,k⟩

theorem comap_mono : Monotone r.comap :=
  r.rev.map_mono

theorem map_comap : r.map (r.comap V) = (r.range ⊓ V) ⊔ r.indet := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,h,k⟩ := mem_map.mp hy
    obtain ⟨z,hz,kz⟩ := mem_comap.mp h
    have : r 0 (y-z) := by simpa using sub k kz
    exact Cut.mem_sup.mpr ⟨z, ⟨mem_range.mpr ⟨x,kz⟩,hz⟩, _,mem_indet.mpr this,by simp⟩
  · apply sup_le _ (r.map_mono bot_le)
    intro y h
    obtain ⟨x,k⟩ := mem_range.mp h.1
    exact mem_map.mpr ⟨x, mem_comap.mpr ⟨y,h.2,k⟩, k⟩

theorem comap_map : r.comap (r.map U) = (r.dom ⊓ U) ⊔ r.ker :=
  r.rev.map_comap U

theorem ker_le_dom : r.ker ≤ r.dom := r.comap_mono bot_le
theorem indet_le_range : r.indet ≤ r.range := r.map_mono bot_le

theorem range_def : r.range = (X.snd Y).map r.cut := by
  rw [range,map,Hom.comap_top,inf_top_eq]

theorem comap_def : r.comap V = (X.fst Y).map (r.cut ⊓ (X.snd Y).comap V) := by
  ext x
  rw [mem_comap, Hom.mem_map]
  exact ⟨fun ⟨y,h,k⟩ => ⟨(x,y),⟨k,h⟩,rfl⟩, by
    rintro ⟨p,⟨k,h⟩,rfl⟩
    exact ⟨p.2,h,k⟩⟩

theorem dom_def : r.dom = (X.fst Y).map r.cut := by
  rw [dom,comap_def,Hom.comap_top,inf_top_eq]

theorem ker_def : r.ker = (X.inl Y).comap r.cut :=
  Cut.ext fun _ => mem_ker

theorem indet_def : r.indet = (X.inr Y).comap r.cut :=
  Cut.ext fun _ => mem_indet

end Obj.Corr

namespace Obj.Hom

variable (f : X ⟶ₒ Y)

@[simp] theorem corr_map (U : X.Cut) : f.corr.map U = f.map U :=
  Cut.ext fun _ => Corr.mem_map.trans mem_map.symm

@[simp] theorem corr_comap (V : Y.Cut) : f.corr.comap V = f.comap V := by
  ext; simp [Corr.mem_comap]

@[simp] theorem corr_range : f.corr.range = f.range := f.corr_map _
@[simp] theorem corr_ker : f.corr.ker = f.ker := f.corr_comap _

@[simp] theorem corr_dom : f.corr.dom = ⊤ := f.corr_comap _
@[simp] theorem corr_indet : f.corr.indet = ⊥ :=
  (f.corr_map _).trans f.map_bot

end Obj.Hom

namespace AddFun

variable {x y : D.Obj}

/-- Image of a relation. Definitionally, this just applies `(l.prod m).cut`. -/
def Link.corr {F : AddFun C D} (l : F.Link X x) (m : F.Link Y y)
    (r : Corr X Y) : Corr x y :=
  Corr.ofCut
    (((l.iso.hom ∘ₒ F.map (X.fst Y)).prod (m.iso.hom ∘ₒ F.map (X.snd Y))).map (F.cut r.cut))

def Link.relCorr {F : AddFun C D} (l : F.Link X x) (m : F.Link Y y)
    (r : Corr X Y) (r' : Corr x y) : Prop :=
  l.corr m r = r'

def corr (F : AddFun C D) (r : Corr X Y) : Corr (F.obj X) (F.obj Y) :=
  (F.root X).corr (F.root Y) r

end AddFun

namespace Obj.Corr
variable [C.Tensor]

def tensRight (r : Corr X Y) (Z : C.Obj) : Corr (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
  Z.tensRight.corr r

def tensLeft (r : Corr X Y) (Z : C.Obj) : Corr (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  Z.tensLeft.corr r

end Obj.Corr
end OAI.NumberTheory.ShaFiniteness.Stage
