module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Finite

/-! # Category with finite conditions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open P2 Wide Log Depth

namespace Shore

/-- Arrows meromorphic, preserving depth zero at finite places outside `S`. -/
structure Restrict (R : Realization) (S : Set Nat.Primes) extends Shore R

variable {R : Realization}

abbrev restrict (X : Shore R) (S : Set Nat.Primes) : Restrict R S :=
  ⟨X⟩

variable {S T U : Set Nat.Primes}

namespace Restrict

@[ext] structure Hom (X Y : Restrict R S) where
  under : X.toShore ⟶ Y.toShore
  mem : under.In S

instance : Category (Restrict R S) where
  Hom := Hom
  id _ := ⟨𝟙 _, .id⟩
  comp f g := ⟨_, f.mem.comp g.mem⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable {X Y Z : Restrict R S}

theorem ext {f g : X ⟶ Y} (e : f.under = g.under) : f = g := Hom.ext e

section

local instance : Zero (X ⟶ Y) := ⟨⟨0,.zero⟩⟩
local instance : Add (X ⟶ Y) := ⟨fun f g => ⟨_,f.mem.add g.mem⟩⟩
local instance : Neg (X ⟶ Y) := ⟨fun f => ⟨_,f.mem.neg⟩⟩


instance : Preadditive (Restrict R S) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add _ := ext (zero_add _)
    add_zero _ := ext (add_zero _)
    add_assoc _ _ _ := ext (add_assoc ..)
    neg_add_cancel _ := ext (neg_add_cancel _)
    add_comm _ _ := ext (add_comm ..)
  }
  add_comp _ _ _ _ _ _ := ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (Preadditive.comp_add ..)

end

@[instance_reducible]
def forget (R : Realization) (S) : Restrict R S ⥤ Shore R where
  obj X := X.toShore
  map f := f.under
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Realization) : (forget R S).Additive where
  map_add := rfl

instance (R : Realization) : (forget R S).Faithful where
  map_injective := ext

@[simp] lemma id_under (X : Restrict R S) : Hom.under (𝟙 X) = 𝟙 _ := rfl

@[simp] lemma comp_under (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).under = f.under ≫ g.under := rfl

@[simp] lemma zero_under : (0 : X ⟶ Y).under = 0 := rfl
@[simp] lemma add_under (f g : X ⟶ Y) : (f+g).under = f.under + g.under := rfl
@[simp] lemma neg_under (f : X ⟶ Y) : (-f).under = -f.under := rfl


@[simp] lemma sub_under (f g : X ⟶ Y) : (f-g).under = f.under - g.under :=
  (forget R S).map_sub

lemma sum_under {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).under = ∑ i ∈ s, (f i).under :=
  (forget R S).map_sum ..

abbrev betti (R : Realization) (S) : Restrict R S ⥤ L R :=
  forget R S ⋙ Shore.betti R

abbrev finiteBand (R : Realization) (S) (p : Nat.Primes) :
    Restrict R S ⥤ Band (Raw R.W.AQ) :=
  forget R S ⋙ Shore.finiteBand R p

/-- Relax pole conditions. -/
@[instance_reducible] def widen (R : Realization) (e : S ⊆ T) :
    Restrict R S ⥤ Restrict R T where
  obj X := X.restrict T
  map f := ⟨_,f.mem.mono e⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Realization) (e : S ⊆ T) : (widen R e).Additive where
  map_add := rfl

instance (R : Realization) (e : S ⊆ T) : (widen R e).Faithful where
  map_injective e := by
    have h := congrArg Hom.under e
    exact ext h

lemma widen_refl (R : Realization) (S) :
    widen R (Set.Subset.refl S) = 𝟭 (Restrict R S) := rfl

lemma widen_trans (R : Realization) (a : S ⊆ T) (b : T ⊆ U) :
    widen R (a.trans b) = widen R a ⋙ widen R b := rfl

lemma widen_forget (R : Realization) (a : S ⊆ T) :
    widen R a ⋙ forget R T = forget R S := rfl

end Restrict

variable {X Y Z : Shore R}

/-- Lift to restricted morphism. -/
abbrev Hom.In.restrict {f : X ⟶ Y} (h : f.In S) :
    X.restrict S ⟶ Y.restrict S :=
  ⟨f,h⟩

namespace Restrict

variable {C : Type*} [Category* C]

abbrev Fits (F : C ⥤ Shore R) (S : Set Nat.Primes) :=
  ∀ ⦃x y : C⦄ (f : x ⟶ y), (F.map f).In S

@[instance_reducible]
def lift (F : C ⥤ Shore R) (h : Fits F S) : C ⥤ Restrict R S where
  obj x := (F.obj x).restrict S
  map f := (h f).restrict
  map_id x := ext (F.map_id x)
  map_comp f g := ext (F.map_comp f g)

lemma lift_forget (F : C ⥤ Shore R) (h : Fits F S) :
    lift F h ⋙ forget R S = F := rfl

instance [Preadditive C] (F : C ⥤ Shore R) (h : Fits F S) [F.Additive] :
    (lift F h).Additive where
  map_add := ext (F.map_add ..)

@[instance_reducible]
def liftNT {F G : C ⥤ Restrict R S}
    (τ : F ⋙ forget R S ⟶ G ⋙ forget R S)
    (h : ∀ x, (τ.app x).In S) : F ⟶ G where
  app x := (h x).restrict
  naturality _ _ f := ext (τ.naturality f)

end Restrict
end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
