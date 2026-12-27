module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Object

/-!
# Linear category of flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} [P.Saturated]
  {X Y Z : FlagBan 𝕜 P}

/-- Map of flags. -/
structure Hom (X Y : FlagBan 𝕜 P) where
  hom : X.obj ⟶ Y.obj
  restr : X.A ⟶ Y.A
  minor : X.Y ⟶ Y.Y
  sqι : restr ≫ Y.ι = X.ι ≫ hom
  sqπ : restr ≫ Y.π = X.π ≫ minor

attribute [reassoc] Hom.sqι Hom.sqπ

theorem Hom.inj {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  have a : f.restr = g.restr := by rw [← cancel_mono Y.ι, f.sqι, g.sqι, h]
  have b : f.minor = g.minor := by rw [← cancel_epi X.π, ← f.sqπ, ← g.sqπ, a]
  cases f; cases g; cases h; cases a; cases b; rfl

instance : Category (FlagBan 𝕜 P) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, f.restr ≫ g.restr, f.minor ≫ g.minor,
    by rw [Category.assoc, g.sqι, f.sqι_assoc],
    by rw [Category.assoc, g.sqπ, f.sqπ_assoc]⟩
  id_comp f := Hom.inj (Category.id_comp f.hom)
  comp_id f := Hom.inj (Category.comp_id f.hom)
  assoc f g h := Hom.inj (Category.assoc f.hom g.hom h.hom)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.inj h

open Preadditive in
def homSubmodule (X Y : FlagBan 𝕜 P) :
    Submodule 𝕜 ((X.obj ⟶ Y.obj) × (X.A ⟶ Y.A) × (X.Y ⟶ Y.Y)) where
  carrier := {f | f.2.1 ≫ Y.ι = X.ι ≫ f.1 ∧ f.2.1 ≫ Y.π = X.π ≫ f.2.2}
  zero_mem' := by simp
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, comp_add, add_comp]
    rintro _ _ ⟨a,b⟩ ⟨c,d⟩
    rw [a,b,c,d]
    exact ⟨rfl,rfl⟩
  smul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Linear.smul_comp,
      Linear.comp_smul]
    rintro _ _ ⟨a,b⟩
    rw [a,b]
    exact ⟨rfl,rfl⟩

def homEquiv (X Y : FlagBan 𝕜 P) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨(f.hom, f.restr, f.minor), f.sqι, f.sqπ⟩
  invFun f := ⟨f.val.1, f.val.2.1, f.val.2.2, f.property.1, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (FlagBan 𝕜 P) where
  homGroup X Y := Equiv.addCommGroup (homEquiv X Y)
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : Linear 𝕜 (FlagBan 𝕜 P) where
  homModule X Y := (homEquiv X Y).addEquiv.module 𝕜
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : Linear ℝ (FlagBan 𝕜 P) := restrictLinear _ (algebraMap ℝ 𝕜)

instance : IsScalarTower ℝ 𝕜 (X ⟶ Y) where
  smul_assoc a b f := by rw [Algebra.smul_def]; exact mul_smul _ b f

instance : IsScalarTower ℝ 𝕜 (End X) := inferInstanceAs (IsScalarTower ℝ 𝕜 (X ⟶ X))

/-- Forget flags. -/
@[instance_reducible]
def U (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated] : FlagBan 𝕜 P ⥤ Ban 𝕜 P where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (U 𝕜 P).Additive where
  map_add := by intros; rfl

instance : (U 𝕜 P).Linear 𝕜 where
  map_smul := by intros; rfl

instance : (U 𝕜 P).Linear ℝ where
  map_smul := by intros; rfl

@[simp] theorem U_obj : (U 𝕜 P).obj X = X.obj := rfl
@[simp] theorem U_map (f : X ⟶ Y) : (U 𝕜 P).map f = f.hom := rfl

@[simp] theorem id_hom : Hom.hom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl
@[simp] theorem smul_hom (a : 𝕜) (f : X ⟶ Y) : (a • f).hom = a • f.hom := rfl
theorem real_smul_hom (a : ℝ) (f : X ⟶ Y) : (a • f).hom = a • f.hom := rfl

@[simp] theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (U 𝕜 P).map_sum _ _

instance : (U 𝕜 P).Faithful where
  map_injective h := hom_ext h

/-- Take subquotient. -/
@[instance_reducible]
def Q (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated] : FlagBan 𝕜 P ⥤ Ban 𝕜 P where
  obj X := X.Y
  map f := f.minor
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (Q 𝕜 P).Additive where
  map_add := by intros; rfl

instance : (Q 𝕜 P).Linear 𝕜 where
  map_smul := by intros; rfl

instance : (Q 𝕜 P).Linear ℝ where
  map_smul := by intros; rfl

@[simp] theorem Q_obj : (Q 𝕜 P).obj X = X.Y := rfl
@[simp] theorem Q_map (f : X ⟶ Y) : (Q 𝕜 P).map f = f.minor := rfl

@[simp] theorem id_minor : Hom.minor (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem comp_minor (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).minor = f.minor ≫ g.minor := rfl
@[simp] theorem zero_minor : (0 : X ⟶ Y).minor = 0 := rfl
@[simp] theorem add_minor (f g : X ⟶ Y) : (f + g).minor = f.minor + g.minor := rfl
@[simp] theorem neg_minor (f : X ⟶ Y) : (-f).minor = -f.minor := rfl
@[simp] theorem sub_minor (f g : X ⟶ Y) : (f - g).minor = f.minor - g.minor := rfl
@[simp] theorem smul_minor (a : 𝕜) (f : X ⟶ Y) : (a • f).minor = a • f.minor := rfl
theorem real_smul_minor (a : ℝ) (f : X ⟶ Y) : (a • f).minor = a • f.minor := rfl

@[simp] theorem sum_minor {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).minor = ∑ i ∈ s, (f i).minor :=
  (Q 𝕜 P).map_sum _ _

/-- Take subobject. -/
@[instance_reducible]
def high (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated] : FlagBan 𝕜 P ⥤ Ban 𝕜 P where
  obj X := X.A
  map f := f.restr
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (high 𝕜 P).Additive where
  map_add := by intros; rfl

instance : (high 𝕜 P).Linear 𝕜 where
  map_smul := by intros; rfl

instance : (high 𝕜 P).Linear ℝ where
  map_smul := by intros; rfl

@[simp] theorem high_obj : (high 𝕜 P).obj X = X.A := rfl
@[simp] theorem high_map (f : X ⟶ Y) : (high 𝕜 P).map f = f.restr := rfl

@[simp] theorem id_restr : Hom.restr (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem comp_restr (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).restr = f.restr ≫ g.restr := rfl
@[simp] theorem zero_restr : (0 : X ⟶ Y).restr = 0 := rfl
@[simp] theorem add_restr (f g : X ⟶ Y) : (f + g).restr = f.restr + g.restr := rfl
@[simp] theorem neg_restr (f : X ⟶ Y) : (-f).restr = -f.restr := rfl
@[simp] theorem sub_restr (f g : X ⟶ Y) : (f - g).restr = f.restr - g.restr := rfl
@[simp] theorem smul_restr (a : 𝕜) (f : X ⟶ Y) : (a • f).restr = a • f.restr := rfl
theorem real_smul_restr (a : ℝ) (f : X ⟶ Y) : (a • f).restr = a • f.restr := rfl

@[simp] theorem sum_restr {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).restr = ∑ i ∈ s, (f i).restr :=
  (high 𝕜 P).map_sum _ _

/-- Equip with trivial flags. -/
@[instance_reducible]
def triv (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated] : Ban 𝕜 P ⥤ FlagBan 𝕜 P where
  obj W := (trivFlag W).bundle
  map f := ⟨f, f, f, Category.comp_id _ |>.trans (Category.id_comp _).symm,
    Category.comp_id _ |>.trans (Category.id_comp _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (triv 𝕜 P).Additive where
  map_add := by intros; rfl

instance : (triv 𝕜 P).Linear 𝕜 where
  map_smul := by intros; rfl

instance : (triv 𝕜 P).Linear ℝ where
  map_smul := by intros; rfl

theorem minor_triv {S T : Ban 𝕜 P} (f : (triv 𝕜 P).obj S ⟶ (triv 𝕜 P).obj T) :
    f.minor = f.hom := by
  have : f = (triv 𝕜 P).map f.hom := hom_ext rfl
  rw [this]; rfl

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer
