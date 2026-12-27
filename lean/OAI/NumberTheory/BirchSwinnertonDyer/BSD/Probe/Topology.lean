module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Limits

/-!
# The entropy topology

Bridge to Mathlib sheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Opposite

namespace BSD.Probe

universe u

variable {P : Probe.{u}}


/-- Covering sieves: contain the silent ideal and stay cost zero after
any pullback. -/
def top (P : Probe.{u}) : GrothendieckTopology P.C where
  sieves _ := {S | Loc (fun f => S f)}
  top_mem' _ := Loc.pure fun _ => trivial
  pullback_stable' _ _ _ f h := Loc.res h f
  transitive' _ _ h _ k := Loc.bind h fun _ hf => k hf

theorem mem_top {U : P.C} (S : Sieve U) : S ∈ P.top U ↔ Loc (fun f => S f) :=
  Iff.rfl

namespace Pre

def presheaf (X : P.Pre) : P.Cᵒᵖ ⥤ Type u where
  obj U := X U.unop
  map f := ↾(X.res f.unop)
  map_id U := by ext; exact X.res_id _
  map_comp f g := by ext; exact X.res_comp _ _ _

def ofPresheaf (F : P.Cᵒᵖ ⥤ Type u) : P.Pre where
  val U := F.obj (op U)
  res f := F.map f.op
  res_id x := F.map_id_apply _ x
  res_comp g f x := F.map_comp_apply f.op g.op x

example (F : P.Cᵒᵖ ⥤ Type u) : (ofPresheaf F).presheaf = F := rfl

variable {X Y : P.Pre}

def ofNat (f : X.presheaf ⟶ Y.presheaf) : Hom X Y :=
  ⟨fun {U} => f.app (op U), fun a x => (f.naturality_apply a.op x).symm⟩

def Hom.toNat (f : Hom X Y) : X.presheaf ⟶ Y.presheaf where
  app _ := ↾(f.app)
  naturality _ _ _ := by ext; exact (f.natural _ _).symm

theorem isSheaf_iff (X : P.Pre) :
    X.IsSheaf ↔ Presheaf.IsSheaf P.top X.presheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h U S hS x hx
    rw [mem_top] at hS
    obtain ⟨t, ht⟩ := h.glue (U := U) (fun f y => ∃ hf : S f, x f hf = y)
      (by
        rintro V f y ⟨hf,rfl⟩ W g
        exact ⟨_, hx.to_sieveCompatible f g hf⟩)
      (by rintro V f _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl)
      (hS.mono fun f hf => ⟨_,hf,rfl⟩)
    refine ⟨t, fun V f hf => ht f _ ⟨hf,rfl⟩, fun y hy => ?_⟩
    exact h.sep (hS.mono fun f hf => (hy f hf).trans (ht f _ ⟨hf,rfl⟩).symm)
  · intro h
    constructor
    · intro U x y hxy
      let S : Sieve U := ⟨fun _ f => X.res f x = X.res f y, fun hf g => by simp [hf]⟩
      exact (h.isSeparated S hxy).ext fun _ _ hf => hf
    · intro U p hp hun hS
      let S : Sieve U := ⟨fun _ f => ∃ y, p f y, by
        rintro V W f ⟨y,hy⟩ g; exact ⟨_,hp _ _ hy g⟩⟩

      let x : Presieve.FamilyOfElements X.presheaf S.arrows :=
        fun V f hf => Exists.choose (p := p f) hf
      have hx {V} (f : V ⟶ U) (hf : S f) : p f (x f hf) :=
        Exists.choose_spec (p := p f) hf
      have hx' : x.Compatible := by
        rw [Presieve.compatible_iff_sieveCompatible]
        intro V W f g hf
        exact hun _ _ _ (hx ..) (hp _ _ (hx _ hf) g)
      obtain ⟨t, ht, -⟩ := h S hS x hx'
      exact ⟨t, fun f y hy => (ht f ⟨y,hy⟩).trans (hun _ _ _ (hx ..) hy)⟩

end Pre

namespace PreAb

def presheaf (X : P.PreAb) : P.Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (X U.unop)
  map f := AddCommGrpCat.ofHom (X.resAdd f.unop)
  map_id U := by ext; exact X.res_id _
  map_comp f g := by ext; exact X.res_comp _ _ _

def ofPresheaf (F : P.Cᵒᵖ ⥤ AddCommGrpCat.{u}) : P.PreAb where
  val U := F.obj (op U)
  res f := F.map f.op
  res_id x := F.map_id_apply _ x
  res_comp g f x := F.map_comp_apply f.op g.op x
  res_add f x y := (F.map f.op).hom.map_add x y

example (F : P.Cᵒᵖ ⥤ AddCommGrpCat.{u}) : (ofPresheaf F).presheaf = F := rfl

variable {X Y : P.PreAb}

def ofNat (f : X.presheaf ⟶ Y.presheaf) : Hom X Y :=
  ⟨fun {U} => f.app (op U), fun a x => (f.naturality_apply a.op x).symm,
    fun {U} x y => (f.app (op U)).hom.map_add x y⟩

def Hom.toNat (f : Hom X Y) : X.presheaf ⟶ Y.presheaf where
  app U := AddCommGrpCat.ofHom (f.appAdd U.unop)
  naturality _ _ _ := by ext; exact (f.natural _ _).symm

theorem isSheaf_iff (X : P.PreAb) :
    X.toPre.IsSheaf ↔ Presheaf.IsSheaf P.top X.presheaf :=
  (Pre.isSheaf_iff _).trans
    (Presheaf.isSheaf_iff_isSheaf_forget P.top X.presheaf (forget _)).symm

end PreAb

/-- Inclusion in all abelian sheaves, displayed as Mathlib sheaves. -/
def toSheaf (P : Probe.{u}) : P.RAb ⥤ Sheaf P.top AddCommGrpCat.{u} where
  obj X := ⟨X.presheaf, X.isSheaf_iff.mp X.sheaf⟩
  map f := ⟨f.toNat⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def toSheafFullyFaithful (P : Probe.{u}) : P.toSheaf.FullyFaithful where
  preimage f := PreAb.ofNat f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : P.toSheaf.Full := P.toSheafFullyFaithful.full
instance : P.toSheaf.Faithful := P.toSheafFullyFaithful.faithful

/-- Evaluation at a probe. -/
def RAb.eval (U : P.C) : P.RAb ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (X U)
  map f := AddCommGrpCat.ofHom (f.appAdd U)
  map_id _ := rfl
  map_comp _ _ := rfl

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
