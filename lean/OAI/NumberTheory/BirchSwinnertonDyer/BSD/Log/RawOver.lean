module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker

/-! Raw projectives with support. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
variable {R R' : Type*} [Ring R] [Ring R']

namespace Raw

@[instance_reducible]
def baseChange (f : R →+* R') : Raw R ⥤ Raw R' where
  obj X := mk X.shape (X.proj.map f) (by rw [← Matrix.map_mul, X.proj_idem])
  map {X Y} g := hom (g.matrix.map f)
    (show g.matrix.map f * X.proj.map f = g.matrix.map f by rw [← Matrix.map_mul, g.right_matrix])
    (show Y.proj.map f * g.matrix.map f = g.matrix.map f by rw [← Matrix.map_mul, g.left_matrix])
  map_id _ := rfl
  map_comp g h := Proj.Hom.ext_matrix (Matrix.map_mul ..)

instance (f : R →+* R') : (baseChange f).Additive where
  map_add := Proj.Hom.ext_matrix (Matrix.map_add f (map_add f) _ _)

@[simp] theorem proj_baseChange (f : R →+* R') (X : Raw R) :
    ((baseChange f).obj X).proj = X.proj.map f := rfl
@[simp] theorem matrix_baseChange (f : R →+* R') {X Y : Raw R} (g : X ⟶ Y) :
    ((baseChange f).map g).matrix = g.matrix.map f := rfl

theorem faithful_baseChange (f : R →+* R') (h : Function.Injective f) :
    (baseChange f).Faithful where
  map_injective e := Proj.Hom.ext_matrix (by
    ext i j
    exact h (congrArg (fun g => g.matrix i j) e))

end Raw

namespace RawOver

def bounds (S : Subring R) : Bounds (fun _ : Unit => R) where
  Size _ := True
  size_zero := trivial
  size_one := trivial
  size_add _ _ := trivial
  Good a := ∀ i j, a () i j ∈ S
  size_of_good _ := ⟨trivial,trivial⟩
  good_bit _ _ h i j := (h () i j).elim (fun e => by rw [e]; exact S.zero_mem)
    (fun e => by rw [e]; exact S.one_mem)
  good_sub ha hb i j := S.sub_mem (ha i j) (hb i j)
  good_mul ha hb i j := S.sum_mem (fun k _ => S.mul_mem (ha i k) (hb k j))

abbrev ctrl (S : Subring R) := (bounds S).strict

end RawOver

abbrev RawOver (S : Subring R) := Proj (RawOver.ctrl S)

namespace RawOver

theorem forgetReindex (S : Subring R) : Reindex (ctrl S) (fun i => i)
    (Bounds.any (fun _ : Unit => R)).strict :=
  ⟨fun _ => trivial, fun h => h⟩

@[instance_reducible]
def forget (S : Subring R) : RawOver S ⥤ Raw R where
  obj X := ⟨X.n, X.e, trivial, X.idem⟩
  map f := Proj.Hom.mk f.mat trivial f.right f.left
  map_id _ := rfl
  map_comp _ _ := rfl

instance (S : Subring R) : (forget S).Additive :=
  inferInstanceAs (forgetReindex S).functor.Additive
instance (S : Subring R) : (forget S).Faithful where
  map_injective h := Proj.Hom.ext (congrArg (fun f => f.mat) h)

end RawOver

variable {S T : Subring R}

abbrev Proj.raw (X : RawOver S) : Raw R := (RawOver.forget S).obj X

abbrev Proj.Hom.raw {X Y : RawOver S} (f : X ⟶ Y) : X.raw ⟶ Y.raw :=
  (RawOver.forget S).map f

theorem Proj.raw_over (X : RawOver S) : X.raw.over S := X.good
theorem Proj.Hom.raw_over {X Y : RawOver S} (f : X ⟶ Y) : f.raw.over S := f.good

theorem Proj.Hom.raw_ext {X Y : RawOver S} {f g : X ⟶ Y} (h : f.raw = g.raw) : f = g :=
  (RawOver.forget S).map_injective h

namespace RawOver

@[instance_reducible]
def lift (X : Raw R) (h : X.over S) : RawOver S :=
  ⟨X.n, X.e, h, X.idem⟩

def liftHom {X Y : RawOver S} (f : X.raw ⟶ Y.raw) (h : f.over S) : X ⟶ Y :=
  Proj.Hom.mk f.mat h f.right f.left

def liftIso {X Y : RawOver S} (e : X.raw ≅ Y.raw)
    (h : e.hom.over S) (h' : e.inv.over S) : X ≅ Y where
  hom := liftHom e.hom h
  inv := liftHom e.inv h'
  hom_inv_id := Proj.Hom.raw_ext e.hom_inv_id
  inv_hom_id := Proj.Hom.raw_ext e.inv_hom_id

theorem enlargeReindex (h : S ≤ T) : Reindex (ctrl S) (fun i => i) (ctrl T) :=
  ⟨fun g i j => h (g i j), fun g => g⟩

@[instance_reducible] def enlarge (h : S ≤ T) : RawOver S ⥤ RawOver T := (enlargeReindex h).functor

instance (h : S ≤ T) : (enlarge h).Additive :=
  inferInstanceAs (enlargeReindex h).functor.Additive
instance (h : S ≤ T) : (enlarge h).Faithful where
  map_injective e := Proj.Hom.raw_ext (congrArg (fun f => f.raw) e)

theorem kronecker {U : Subring R} (h : S ≤ U) (h' : T ≤ U)
    (c : ∀ x ∈ S, ∀ y ∈ T, Commute x y) : Kronecker (ctrl S) (ctrl T) (ctrl U) where
  commute ha hb _ i j k l := c _ (ha i j) _ (hb k l)
  good ha hb i j := U.mul_mem (h (ha i.1 j.1)) (h' (hb i.2 j.2))
  small₁ ha _ := .of_zero trivial trivial (by rw [ha.eq_zero, MF.zero_kron])
  small₂ _ hb := .of_zero trivial trivial (by rw [hb.eq_zero, MF.kron_zero])

section
variable {C : Type*} [Category* C] (F : C ⥤ Raw R)
    (h : ∀ {X Y} (f : X ⟶ Y), (F.map f).over S)

@[instance_reducible] def liftFunctor : C ⥤ RawOver S where
  obj X := lift (F.obj X) (by have e := h (𝟙 X); rw [F.map_id] at e; exact e)
  map f := liftHom (F.map f) (h f)
  map_id X := Proj.Hom.raw_ext (F.map_id X)
  map_comp f g := Proj.Hom.raw_ext (F.map_comp f g)

instance [Preadditive C] [F.Additive] : (liftFunctor F (@h)).Additive where
  map_add := Proj.Hom.raw_ext F.map_add

end

@[instance_reducible]
def unrestrict (S : Subring R) : Raw S ⥤ RawOver S :=
  liftFunctor (Raw.baseChange S.subtype) (fun f i j => (f.matrix i j).property)

theorem ext_s {m n : Type} {a b : Matrix m n S}
    (h : a.map S.subtype = b.map S.subtype) : a = b := by
  ext i j
  exact congrArg (· i j) h

@[instance_reducible]
def restrict (S : Subring R) : RawOver S ⥤ Raw S where
  obj X := Raw.mk X.raw.shape
    (Matrix.of (fun i j => ⟨X.raw.proj i j, X.raw_over i j⟩))
    (ext_s (by rw [Matrix.map_mul]; exact X.raw.proj_idem))
  map f := Raw.hom
    (Matrix.of (fun i j => ⟨f.raw.matrix i j, f.raw_over i j⟩))
    (ext_s (by rw [Matrix.map_mul]; exact f.raw.right_matrix))
    (ext_s (by rw [Matrix.map_mul]; exact f.raw.left_matrix))
  map_id _ := rfl
  map_comp f g := Proj.Hom.ext_matrix (ext_s (by
    rw [Proj.Hom.matrix_comp, Matrix.map_mul]; rfl))

@[instance_reducible]
def equiv (S : Subring R) : RawOver S ≌ Raw S where
  functor := restrict S
  inverse := unrestrict S
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

instance (S : Subring R) : (restrict S).Additive where map_add := rfl
instance (S : Subring R) : (unrestrict S).Additive where map_add := rfl
instance (S : Subring R) : (restrict S).IsEquivalence :=
  inferInstanceAs (equiv S).functor.IsEquivalence

instance (S : Subring R) : (unrestrict S).IsEquivalence :=
  inferInstanceAs (equiv S).inverse.IsEquivalence

variable {S' : Subring R'}

@[instance_reducible]
def map (f : S →+* S') : RawOver S ⥤ RawOver S' :=
  restrict S ⋙ Raw.baseChange f ⋙ unrestrict S'

instance (f : S →+* S') : (map f).Additive := by unfold map; infer_instance

theorem faithful_map (f : S →+* S') (h : Function.Injective f) :
    (map f).Faithful := by
  have := Raw.faithful_baseChange f h
  unfold map
  infer_instance

@[instance_reducible]
def baseChange (f : R →+* R') (h : ∀ x ∈ S, f x ∈ S') : RawOver S ⥤ RawOver S' :=
  liftFunctor (forget S ⋙ Raw.baseChange f) (fun g i j => h _ (g.raw_over i j))

instance (f : R →+* R') (h : ∀ x ∈ S, f x ∈ S') :
    (baseChange f h).Additive := by unfold baseChange; infer_instance

theorem faithful_baseChange (f : R →+* R') (h : ∀ x ∈ S, f x ∈ S') (hf : Function.Injective f) :
    (baseChange f h).Faithful where
  map_injective e := by
    have := Raw.faithful_baseChange f hf
    exact (forget S ⋙ Raw.baseChange f).map_injective (congrArg (fun g => g.raw) e)


theorem raw_lift (X : Raw R) (h : X.over S) : (lift X h).raw = X := rfl

@[simp] theorem raw_liftHom {X Y : RawOver S} (f : X.raw ⟶ Y.raw) (h : f.over S) :
    (liftHom (X := X) (Y := Y) f h).raw = f := rfl

@[simp] theorem raw_enlarge_map (h : S ≤ T) {X Y : RawOver S} (f : X ⟶ Y) :
    ((enlarge h).map f).raw = f.raw := rfl

@[simp] theorem raw_baseChange_map (f : R →+* R') (h : ∀ x ∈ S, f x ∈ S')
    {X Y : RawOver S} (g : X ⟶ Y) :
    ((baseChange f h).map g).raw = (Raw.baseChange f).map g.raw := rfl

end RawOver

namespace Proj.Hom
variable {X Y Z : RawOver S}

@[simp] theorem raw_id : raw (𝟙 X) = 𝟙 X.raw := rfl
@[simp] theorem raw_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).raw = f.raw ≫ g.raw := rfl
@[simp] theorem raw_zero : (0 : X ⟶ Y).raw = 0 := rfl
@[simp] theorem raw_add (f g : X ⟶ Y) : (f+g).raw = f.raw + g.raw := rfl
@[simp] theorem raw_neg (f : X ⟶ Y) : (-f).raw = -f.raw := rfl
@[simp] theorem raw_sub (f g : X ⟶ Y) : (f-g).raw = f.raw - g.raw := rfl

end Proj.Hom
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
