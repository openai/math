module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Realizing raw matrices in a preadditive category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Log.Raw

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C] {W : C}

/-- A realization of an idempotent matrix as an object displayed by
coordinate maps. -/
structure Frame (ρ : R →+* End W) (X : Raw R) where
  obj : C
  incl (i : X.shape) : W ⟶ obj
  proj (i : X.shape) : obj ⟶ W
  incl_proj (i j) : incl i ≫ proj j = ρ (X.proj j i)
  total : ∑ i, proj i ≫ incl i = 𝟙 obj

namespace Frame
variable {ρ : R →+* End W} {X Y Z : Raw R} (S : Frame ρ X) (T : Frame ρ Y)

attribute [reassoc (attr := simp)] incl_proj

theorem comp_eq_sum {A B : C} (p : A ⟶ S.obj) (q : S.obj ⟶ B) :
    p ≫ q = ∑ i, (p ≫ S.proj i) ≫ (S.incl i ≫ q) := by
  conv => lhs; rw [← Category.id_comp q, ← S.total]
  simp [Preadditive.sum_comp, Preadditive.comp_sum]

theorem incl_ext {A : C} {p q : S.obj ⟶ A} (h : ∀ i, S.incl i ≫ p = S.incl i ≫ q) :
    p = q := by
  simpa using (S.comp_eq_sum (𝟙 _) p).trans ((Finset.sum_congr rfl
    (fun i _ => by rw [h i])).trans (S.comp_eq_sum (𝟙 _) q).symm)

theorem proj_ext {A : C} {p q : A ⟶ S.obj} (h : ∀ i, p ≫ S.proj i = q ≫ S.proj i) :
    p = q := by
  simpa using (S.comp_eq_sum p (𝟙 _)).trans ((Finset.sum_congr rfl
    (fun i _ => by rw [h i])).trans (S.comp_eq_sum q (𝟙 _)).symm)

theorem entry_ext {p q : S.obj ⟶ T.obj}
    (h : ∀ i j, S.incl i ≫ p ≫ T.proj j = S.incl i ≫ q ≫ T.proj j) :
    p = q :=
  T.proj_ext fun j => S.incl_ext fun i => h i j

def col (T : Frame ρ Y) (f : X ⟶ Y) (i : X.shape) :=
  ∑ j, ρ (f.matrix j i) ≫ T.incl j

private theorem entry_mul {m n k : Type} [Fintype n]
    (a : Matrix m n R) (b : Matrix n k R) (i j) :
    ∑ l, ρ (b l j) ≫ ρ (a i l) = ρ ((a*b) i j) := by
  rw [Matrix.mul_apply, map_sum]
  simp only [map_mul, End.mul_def]

@[reassoc (attr := simp)] theorem col_proj (f : X ⟶ Y) (i j) :
    T.col f i ≫ T.proj j = ρ (f.matrix j i) := by
  simp only [col, Preadditive.sum_comp, Category.assoc, incl_proj]
  rw [entry_mul, f.left_matrix]

/-- Map between frames. -/
def map (f : X ⟶ Y) : S.obj ⟶ T.obj :=
  ∑ i, S.proj i ≫ T.col f i

@[reassoc (attr := simp)] theorem incl_map_proj (f : X ⟶ Y) (i j) :
    S.incl i ≫ S.map T f ≫ T.proj j = ρ (f.matrix j i) := by
  simp only [map, Preadditive.sum_comp, Category.assoc, col_proj, Preadditive.comp_sum,
    incl_proj_assoc]
  rw [entry_mul, f.right_matrix]

theorem incl_map (f : X ⟶ Y) (i) :
    S.incl i ≫ S.map T f = T.col f i := T.proj_ext (by simp)

theorem map_proj (f : X ⟶ Y) (j) :
    S.map T f ≫ T.proj j = ∑ i, S.proj i ≫ ρ (f.matrix j i) := by
  simp [map, Preadditive.sum_comp]

@[simp] theorem map_id : S.map S (𝟙 X) = 𝟙 _ :=
  S.entry_ext S (by simp)

theorem map_comp (U : Frame ρ Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.map U (f ≫ g) = S.map T f ≫ T.map U g := by
  apply S.entry_ext
  intro i j
  rw [incl_map_proj, Proj.Hom.matrix_comp, ← entry_mul,
    Category.assoc (S.map ..), ← Category.assoc (S.incl i), T.comp_eq_sum]
  simp

theorem map_add (f g : X ⟶ Y) : S.map T (f+g) = S.map T f + S.map T g :=
  S.entry_ext T (by intro i j; simp)

theorem map_injective (h : Function.Injective ρ) : Function.Injective (S.map T) := by
  intro f g e
  apply Proj.Hom.ext_matrix
  ext j i
  apply h
  rw [← S.incl_map_proj T, ← S.incl_map_proj T, e]

theorem map_surjective_of_bijective (h : Function.Bijective ρ) : Function.Surjective (S.map T) := by
  intro p
  choose m hm using fun j i => h.2 (S.incl i ≫ p ≫ T.proj j)
  refine ⟨hom (Matrix.of m) ?_ ?_, S.entry_ext T (by intro i j; rw [incl_map_proj]; exact hm j i)⟩
  · ext j i
    apply h.1
    rw [← entry_mul, Matrix.of_apply, hm, S.comp_eq_sum]
    simp [hm]
  · ext j i
    apply h.1
    rw [← entry_mul, Matrix.of_apply, hm, ← Category.assoc, T.comp_eq_sum]
    simp [hm]

/-- Functor associated to choices of frames. -/
@[instance_reducible]
def functor (F : ∀ X, Frame ρ X) : Raw R ⥤ C where
  obj X := (F X).obj
  map := (F _).map (F _)
  map_id X := (F X).map_id
  map_comp f g := map_comp (F _) (F _) (F _) f g

instance (F : ∀ X, Frame ρ X) : (functor F).Additive where
  map_add := map_add ..

theorem faithful (F : ∀ X, Frame ρ X) (h : Function.Injective ρ) :
    (functor F).Faithful where
  map_injective e := map_injective (F _) (F _) h e

theorem full (F : ∀ X, Frame ρ X) (h : Function.Bijective ρ) :
    (functor F).Full where
  map_surjective := map_surjective_of_bijective _ _ h

end Frame

abbrev free (R : Type*) [Ring R] (m : Shape) : Raw R :=
  Proj.free _ (fun _ => m) trivial

namespace Frame
variable (ρ : R →+* End W)

@[instance_reducible]
def bipower [HasFiniteBiproducts C] (m : Shape) : Frame ρ (free R m) where
  obj := ⨁ (fun _ : m => W)
  incl := biproduct.ι (fun _ : m => W)
  proj := biproduct.π (fun _ : m => W)
  incl_proj (i j : m) := by
    change _ = ρ ((1 : Matrix m m R) j i)
    erw [biproduct.ι_π, Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  total := biproduct.total

def op (X : Raw R) : free R X.shape ⟶ free R X.shape :=
  hom X.proj (Matrix.mul_one _) (Matrix.one_mul _)

/-- Construction from splitting. -/
@[instance_reducible]
def ofSplitting (X : Raw R) (S : Frame ρ (free R X.shape))
    {A : C} (i : A ⟶ S.obj) (p : S.obj ⟶ A) (ip : i ≫ p = 𝟙 A)
    (pi : p ≫ i = S.map S (op X)) : Frame ρ X where
  obj := A
  incl x := S.incl x ≫ p
  proj x := i ≫ S.proj x
  incl_proj x y := by
    rw [Category.assoc, ← Category.assoc p, pi, incl_map_proj]
    rfl
  total := (S.comp_eq_sum i p).symm.trans ip

theorem map_op_idem (X : Raw R) (S : Frame ρ (free R X.shape)) :
    S.map S (op X) ≫ S.map S (op X) = S.map S (op X) := by
  rw [← map_comp, show op X ≫ op X = op X from Proj.Hom.ext_matrix X.proj_idem]

variable [HasFiniteBiproducts C] [IsIdempotentComplete C]

instance instNonempty (X : Raw R) : Nonempty (Frame ρ X) := by
  let S := bipower ρ X.shape
  obtain ⟨A,i,p,ip,pi⟩ := IsIdempotentComplete.idempotents_split _ _ (map_op_idem ρ X S)
  exact ⟨ofSplitting ρ X S i p ip pi⟩

end Frame

section
variable (ρ : R →+* End W) [HasFiniteBiproducts C] [IsIdempotentComplete C]

def frame (X : Raw R) : Frame ρ X := Classical.ofNonempty

abbrev realize := Frame.functor (frame ρ)

end

/-! Changing frames; intertwiners. -/
namespace Frame

variable {ρ : R →+* End W} {W' : C} {ρ' : R →+* End W'}
  {X Y : Raw R}

/-- Transport on an intertwiner. Compatibility hypotheses can be local
to the entries at hand. -/
def transport (S : Frame ρ X) (S' : Frame ρ' X) (u : W ⟶ W') : S.obj ⟶ S'.obj :=
  ∑ i, S.proj i ≫ u ≫ S'.incl i

def Compatible (ρ : R →+* End W) (ρ' : R →+* End W') (X : Raw R) (u : W ⟶ W') : Prop :=
  ∀ i j, ρ (X.proj i j) ≫ u = u ≫ ρ' (X.proj i j)

@[reassoc] theorem incl_transport (S : Frame ρ X) (S' : Frame ρ' X) (u)
    (h : Compatible ρ ρ' X u) (i) :
    S.incl i ≫ S.transport S' u = u ≫ S'.incl i := by
  conv => rhs; rw [← Category.comp_id (u ≫ _), S'.comp_eq_sum]
  simp [transport, Preadditive.comp_sum, Category.assoc]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Category.assoc, h, Category.assoc]

@[reassoc] theorem transport_proj (S : Frame ρ X) (S' : Frame ρ' X) (u)
    (h : Compatible ρ ρ' X u) (j) :
    S.transport S' u ≫ S'.proj j = S.proj j ≫ u := by
  apply S.incl_ext
  intro i
  simp [incl_transport_assoc S S' u h]
  exact (h _ _).symm

@[reassoc] theorem transport_natural
    (S : Frame ρ X) (T : Frame ρ Y) (S' : Frame ρ' X) (T' : Frame ρ' Y) (u)
    (h : Compatible ρ ρ' X u) (h' : Compatible ρ ρ' Y u)
    (f : X ⟶ Y) (hf : ∀ j i, ρ (f.matrix j i) ≫ u = u ≫ ρ' (f.matrix j i)) :
    S.map T f ≫ T.transport T' u = S.transport S' u ≫ S'.map T' f := by
  apply T'.proj_ext; intro j
  apply S.incl_ext; intro i
  simp [transport_proj T T' u h', incl_transport_assoc S S' u h, hf]

@[simp] theorem transport_id (S : Frame ρ X) :
    S.transport S (𝟙 _) = 𝟙 _ := by simp [transport, total]

theorem transport_comp {W'' : C} {ρ'' : R →+* End W''}
    (S : Frame ρ X) (S' : Frame ρ' X) (S'' : Frame ρ'' X) (u v)
    (h : Compatible ρ' ρ'' X v) :
    S.transport S'' (u ≫ v) = S.transport S' u ≫ S'.transport S'' v := by
  rw [transport, transport]
  simp [Preadditive.sum_comp, incl_transport S' S'' v h]

theorem compatible_inv {e : W ≅ W'} (h : Compatible ρ ρ' X e.hom) :
    Compatible ρ' ρ X e.inv := by
  intro i j
  rw [← cancel_mono e.hom]
  simp [h i j]

@[simps] def transportIso (S : Frame ρ X) (S' : Frame ρ' X) (e : W ≅ W')
    (h : Compatible ρ ρ' X e.hom) : S.obj ≅ S'.obj where
  hom := S.transport S' e.hom
  inv := S'.transport S e.inv
  hom_inv_id := by rw [← transport_comp _ _ _ _ _ (compatible_inv h)]; simp
  inv_hom_id := by rw [← transport_comp _ _ _ _ _ h]; simp

variable (F : ∀ X, Frame ρ X) (G : ∀ X, Frame ρ' X)

@[simps] def natTrans (u : W ⟶ W') (h : ∀ r, ρ r ≫ u = u ≫ ρ' r) :
    functor F ⟶ functor G where
  app X := (F X).transport (G X) u
  naturality _ _ f := transport_natural _ _ _ _ _ (fun _ _ => h _) (fun _ _ => h _) f
    (fun _ _ => h _)

def natIso (e : W ≅ W') (h : ∀ r, ρ r ≫ e.hom = e.hom ≫ ρ' r) :
    functor F ≅ functor G :=
  NatIso.ofComponents (fun _ => transportIso _ _ e (fun _ _ => h _))
    (fun f => (natTrans F G _ h).naturality f)

end Frame

section push
variable {ρ : R →+* End W} {X Y : Raw R}
    {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D) [H.Additive]

def pushRing (ρ : R →+* End W) : R →+* End (H.obj W) where
  toFun r := H.map (ρ r)
  map_zero' := by rw [map_zero]; exact H.map_zero _ _
  map_one' := by rw [map_one]; exact H.map_id W
  map_add' _ _ := by rw [map_add]; exact H.map_add
  map_mul' _ _ := by rw [map_mul]; exact H.map_comp _ _

@[instance_reducible]
def Frame.push (S : Frame ρ X) : Frame (pushRing H ρ) X where
  obj := H.obj S.obj
  incl i := H.map (S.incl i)
  proj i := H.map (S.proj i)
  incl_proj i j := by rw [← H.map_comp, S.incl_proj]; rfl
  total := by simp only [← H.map_comp, ← H.map_sum, S.total, H.map_id]

theorem Frame.push_map (S : Frame ρ X) (T : Frame ρ Y) (f : X ⟶ Y) :
    (S.push H).map (T.push H) f = H.map (S.map T f) := by
  apply Frame.entry_ext
  intro i j
  rw [incl_map_proj]
  change _ = H.map _ ≫ H.map _ ≫ H.map _
  simp only [← H.map_comp, incl_map_proj]
  rfl

end push

/-! Tautological frames and determination on the generator. -/

abbrev unit (R : Type*) [Ring R] := free R 1

def scalar (R : Type*) [Ring R] : R ≃+* End (unit R) where
  toFun r := hom (Matrix.of fun _ _ => r) (Matrix.mul_one _) (Matrix.one_mul _)
  invFun f := Proj.Hom.matrix f () ()
  left_inv _ := rfl
  right_inv _ := Proj.Hom.ext_matrix rfl
  map_add' _ _ := Proj.Hom.ext_matrix rfl
  map_mul' x y := by
    apply Proj.Hom.ext_matrix
    ext i j
    change x*y = ∑ _k : Unit, x*y
    simp

def coordIncl (X : Raw R) (i : X.shape) : unit R ⟶ X :=
  hom (Matrix.of fun j _ => X.proj j i) (Matrix.mul_one _) (by
    ext j k
    exact congrArg (· j i) X.proj_idem)

def coordProj (X : Raw R) (i : X.shape) : X ⟶ unit R :=
  hom (Matrix.of fun _ j => X.proj i j) (by
    ext k j
    exact congrArg (· i j) X.proj_idem) (Matrix.one_mul _)

@[simp] theorem matrix_sum {α : Type*} {X Y : Raw R} (s : Finset α) (f : α → (X ⟶ Y)) :
    (∑ i ∈ s, f i).matrix = ∑ i ∈ s, (f i).matrix :=
  let φ : (X ⟶ Y) →+ _ := ⟨⟨Proj.Hom.matrix,rfl⟩, fun _ _ => rfl⟩
  map_sum φ f s

@[instance_reducible]
def taut (X : Raw R) : Frame (scalar R).toRingHom X where
  obj := X
  incl := coordIncl X
  proj := coordProj X
  incl_proj i j := by
    apply Proj.Hom.ext_matrix
    ext x y
    exact congrArg (· j i) X.proj_idem
  total := by
    apply Proj.Hom.ext_matrix
    rw [matrix_sum]
    ext j i
    rw [Matrix.sum_apply]
    change ∑ k, ∑ _x : Unit, X.proj j k * X.proj k i = _
    simp only [Fintype.sum_unique]
    exact congrArg (· j i) X.proj_idem

theorem taut_map {X Y : Raw R} (f : X ⟶ Y) : (taut X).map (taut Y) f = f := by
  apply Frame.entry_ext
  intro i j
  rw [Frame.incl_map_proj]
  apply Proj.Hom.ext_matrix
  ext x y
  exact congrArg (· j i) (show f.matrix = Y.proj * f.matrix * X.proj by simp)

abbrev unitAction (F : Raw R ⥤ C) [F.Additive] := pushRing F (scalar R).toRingHom

@[instance_reducible]
def ofFunctor (F : Raw R ⥤ C) [F.Additive] (X) : Frame (unitAction F) X :=
  (taut X).push F

theorem ofFunctor_map (F : Raw R ⥤ C) [F.Additive] {X Y} (f : X ⟶ Y) :
    (ofFunctor F X).map (ofFunctor F Y) f = F.map f :=
  (Frame.push_map ..).trans (congrArg F.map (taut_map f))


namespace Frame
variable {ρ : R →+* End W}

/-- Frame on the unit canonically identifies with W. -/
@[simps] def unitIso (S : Frame ρ (unit R)) : S.obj ≅ W where
  hom := S.proj ()
  inv := S.incl ()
  hom_inv_id := by
    have h : ∑ i : Unit, S.proj i ≫ S.incl i = 𝟙 _ := S.total
    simpa using h
  inv_hom_id := by
    rw [incl_proj, show (unit R).proj () () = 1 from Matrix.one_apply_eq _, map_one]
    rfl

@[reassoc] theorem unitIso_scalar (S : Frame ρ (unit R)) (r) :
    S.map S (scalar R r) ≫ S.unitIso.hom = S.unitIso.hom ≫ ρ r := by
  rw [← cancel_epi S.unitIso.inv, Iso.inv_hom_id_assoc]
  exact S.incl_map_proj _ _ _ _

end Frame

variable {F G : Raw R ⥤ C}

/-- Uniqueness of natural transformations from an additive functor,
given their component on the unit. -/
theorem natTrans_ext [F.Additive] {α β : F ⟶ G}
    (h : α.app (unit R) = β.app (unit R)) : α = β := by
  ext X
  apply (ofFunctor F X).incl_ext
  intro i
  change F.map (coordIncl X i) ≫ _ = F.map (coordIncl X i) ≫ _
  rw [α.naturality, β.naturality, h]

@[simp] theorem coordIncl_unit : coordIncl (unit R) () = 𝟙 _ :=
  Proj.Hom.ext_matrix rfl
@[simp] theorem coordProj_unit : coordProj (unit R) () = 𝟙 _ :=
  Proj.Hom.ext_matrix rfl

variable [F.Additive] [G.Additive]

/-- Extend from the unit. -/
def extend (u : F.obj (unit R) ⟶ G.obj (unit R))
    (h : ∀ r, F.map (scalar R r) ≫ u = u ≫ G.map (scalar R r)) : F ⟶ G where
  app X := (ofFunctor F X).transport (ofFunctor G X) u
  naturality X Y f := by
    rw [← ofFunctor_map F, ← ofFunctor_map G]
    exact Frame.transport_natural (ofFunctor F X) _ (ofFunctor G X) _ u
      (fun _ _ => h _) (fun _ _ => h _) f (fun _ _ => h _)

@[simp] theorem extend_app_unit (u : F.obj (unit R) ⟶ G.obj (unit R)) (h) :
    (extend u h).app (unit R) = u := by
  change ∑ i : Unit, F.map (coordProj (unit R) i) ≫ u ≫ G.map (coordIncl (unit R) i) = _
  simp

def extendIso (u : F.obj (unit R) ≅ G.obj (unit R))
    (h : ∀ r, F.map (scalar R r) ≫ u.hom = u.hom ≫ G.map (scalar R r)) : F ≅ G where
  hom := extend u.hom h
  inv := extend u.inv (by intro r; rw [← cancel_mono u.hom]; simp [h])
  hom_inv_id := natTrans_ext (by simp)
  inv_hom_id := natTrans_ext (by simp)

end BSD.Log.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
