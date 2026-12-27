module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Vectors on raw projectives

The unit on every controlled category is the rank-one free projective.
For raw and supported raw projectives, spanning means there is a finite
subfamily of vectors through which the identity factors additively.

Push operations for reindexing and coefficient changes have strict matrix
formulas. See also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector` and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

namespace Vec
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [HasVectors A] [HasVectors B] [HasVectors C]
  [Preadditive A] [Preadditive B] [Preadditive C]
  {X X' : A} {Y : B}

def FiniteSpan (s : Set (Vec X)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → Vec X) (p : ι → (X ⟶ vunit A)),
    (∀ i, v i ∈ s) ∧ ∑ i, p i ≫ (v i).hom = 𝟙 _

variable {s t : Set (Vec X)}

theorem FiniteSpan.mono (h : FiniteSpan s) (e : s ⊆ t) : FiniteSpan t := by
  obtain ⟨ι,hι,v,p,m,r⟩ := h
  exact ⟨ι,hι,v,p,fun i => e (m i),r⟩

theorem FiniteSpan.ap (h : FiniteSpan s) (f : X ⟶ X') (g : X' ⟶ X) (e : g ≫ f = 𝟙 _) :
    FiniteSpan (Vec.ap f '' s) := by
  obtain ⟨ι,hι,v,p,m,r⟩ := h
  refine ⟨ι,hι,fun i => (v i).ap f, fun i => g ≫ p i, fun i => ⟨_,m i,rfl⟩, ?_⟩
  rw [← Category.id_comp f, ← r, Preadditive.sum_comp, Preadditive.comp_sum] at e
  simpa using e

theorem FiniteSpan.ext (h : FiniteSpan s) {f g : X ⟶ X'}
    (e : ∀ v ∈ s, v.ap f = v.ap g) : f = g := by
  obtain ⟨ι,hι,v,p,m,r⟩ := h
  rw [← Category.id_comp f, ← Category.id_comp g, ← r,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Category.assoc, Category.assoc, ← hom_ap, ← hom_ap, e _ (m i)]

variable (A) in
@[instance_reducible]
def finiteSpan : VectorSpan A where
  spans := FiniteSpan
  unit := ⟨Unit, inferInstance, fun _ => one, fun _ => 𝟙 _, by simp⟩
  mono := FiniteSpan.mono
  iso h e := h.ap _ _ e.inv_hom_id
  detect h _ := h.ext

theorem FiniteSpan.push (h : FiniteSpan s) (F : A ⥤ B) [Push F] [F.Additive] :
    FiniteSpan (Vec.push F '' s) := by
  obtain ⟨ι,hι,v,p,m,r⟩ := h
  refine ⟨ι,hι,fun i => Vec.push F (v i), fun i => F.map (p i) ≫ (pushIso F).inv,
    fun i => ⟨_,m i,rfl⟩, ?_⟩
  simpa [hom_push] using congrArg (fun f => F.map f) r

theorem FiniteSpan.prod {t : Set (Vec Y)} (h : FiniteSpan s) (k : FiniteSpan t)
    (μ : SharedCat.BiAdd A B C) [Prod μ] : FiniteSpan (Set.image2 (Vec.prod μ) s t) := by
  obtain ⟨ι,hι,v,p,m,r⟩ := h
  obtain ⟨κ,hκ,w,q,n,r'⟩ := k
  refine ⟨ι × κ, inferInstance, fun z => Vec.prod μ (v z.1) (w z.2),
    fun z => μ.map (p z.1) (q z.2) ≫ (prodIso μ).inv, fun z => ⟨_,m _,_,n _,rfl⟩, ?_⟩
  simp only [hom_prod, Category.assoc, Iso.inv_hom_id_assoc, μ.comp_map, Fintype.sum_prod_type]
  rw [← μ.map_id, ← r, ← r']
  conv_rhs =>
    rw [show μ.map _ _ = μ.mapAdd₁ _ _ from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_sum (μ.mapAdd₂ _) ..).symm

end Vec

namespace Log

section
variable {I J : Type*} {R : I → Type*} [∀ i, Ring (R i)]
    {C : Control R} {r : J → I} {D : Control (fun j => R (r j))}

instance : HasVectors (Proj C) := ⟨Proj.free C 1 C.size_one⟩

instance (h : Reindex C r D) : Vec.Push h.functor where
  iso := Iso.refl _
  op v := Vec.mk (h.functor.map v.hom)
  law _ := (Category.id_comp _).symm

end

variable {R R' : Type*} [Ring R] [Ring R']

namespace Raw
variable {X Y : Raw R}

/-- Column of a raw map. -/
def col (f : X ⟶ Y) (x : X.shape) : Vec Y :=
  Vec.mk (hom (Matrix.of (fun y _ => f.matrix y x)) (Matrix.mul_one _)
    (Matrix.ext fun y _ => congrArg (· y x) f.left_matrix))

def row (f : X ⟶ Y) (y : Y.shape) : X ⟶ vunit (Raw R) :=
  hom (Matrix.of (fun _ x => f.matrix y x))
    (Matrix.ext fun _ x => congrArg (· y x) f.right_matrix) (Matrix.one_mul _)

private theorem matrix_sum_aux {α : Type} [Fintype α] (f : α → (X ⟶ Y)) :
    Proj.Hom.matrix (∑ i, f i) = ∑ i, (f i).matrix :=
  map_sum (AddMonoidHom.mk' Proj.Hom.matrix Proj.Hom.matrix_add) f _

theorem sum_row_col {Z : Raw R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∑ y, row f y ≫ (col g y).hom = f ≫ g := by
  apply Proj.Hom.ext_matrix
  ext z x
  simp only [matrix_sum_aux, Matrix.sum_apply, Proj.Hom.matrix_comp, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun y _ => Fintype.sum_unique (fun _ : Unit => _)

instance : VectorSpan (Raw R) := Vec.finiteSpan _

instance : VectorSpanned (Raw R) where
  all X := ⟨X.shape, inferInstance, col (𝟙 X), row (𝟙 X), fun _ => Set.mem_univ _,
    (sum_row_col ..).trans (Category.id_comp _)⟩

variable (φ : R →+* R')

theorem baseChange_unit : ((baseChange φ).obj (vunit (Raw R))).proj = 1 :=
  Matrix.map_one φ (map_zero φ) (map_one φ)

instance : Vec.Push (baseChange φ) where
  iso := {
    hom := hom 1 (Matrix.mul_one _) (by rw [Matrix.mul_one, baseChange_unit])
    inv := hom 1 (by rw [Matrix.one_mul, baseChange_unit]) (Matrix.one_mul _)
    hom_inv_id := Proj.Hom.ext_matrix (Matrix.one_mul _)
    inv_hom_id := Proj.Hom.ext_matrix ((Matrix.one_mul _).trans (baseChange_unit φ).symm)
  }
  op v := Vec.mk (hom _ (Matrix.mul_one _) ((baseChange φ).map v.hom).left_matrix)
  law _ := Proj.Hom.ext_matrix (Matrix.mul_one _).symm

instance (F : Raw R ⥤ Raw R') [Vec.Push F] [F.Additive] : Vec.SpanPush F where
  map h := Vec.FiniteSpan.push h F

end Raw

namespace RawOver
variable {S T : Subring R} {S' : Subring R'}

instance : VectorSpan (RawOver S) := Vec.finiteSpan _

variable (S)
instance : Vec.Push (forget S) where
  iso := Iso.refl _
  op v := Vec.mk v.hom.raw
  law _ := (Category.id_comp _).symm

instance : Vec.Push (restrict S) where
  iso := Iso.refl _
  op v := Vec.mk ((restrict S).map v.hom)
  law _ := (Category.id_comp _).symm

instance : Vec.Push (unrestrict S) where
  iso := Iso.refl _
  op v := Vec.mk ((unrestrict S).map v.hom)
  law _ := (Category.id_comp _).symm

variable {S}
instance (h : S ≤ T) : Vec.Push (enlarge h) :=
  inferInstanceAs (Vec.Push (enlargeReindex h).functor)

instance (φ : S →+* S') : Vec.Push (map φ) where
  iso := (unrestrict S').mapIso (Vec.pushIso (Raw.baseChange φ))
  op v := Vec.push (unrestrict S') (Vec.push (Raw.baseChange φ) (Vec.push (restrict S) v))
  law v := by
    change (unrestrict S').map _ = _
    rw [Vec.hom_push, Functor.map_comp]
    rfl

instance (φ : R →+* R') (h : ∀ x ∈ S, φ x ∈ S') : Vec.Push (baseChange φ h) :=
  inferInstanceAs (Vec.Push (map ((φ.comp S.subtype).codRestrict S' (fun x => h x x.property))))

instance (F : RawOver S ⥤ RawOver S') [Vec.Push F] [F.Additive] : Vec.SpanPush F where
  map h := Vec.FiniteSpan.push h F
instance (F : RawOver S ⥤ Raw R') [Vec.Push F] [F.Additive] : Vec.SpanPush F where
  map h := Vec.FiniteSpan.push h F
instance (F : Raw R ⥤ RawOver S') [Vec.Push F] [F.Additive] : Vec.SpanPush F where
  map h := Vec.FiniteSpan.push h F

instance : VectorSpanned (RawOver S) where
  all X := ((Vec.span_univ ((restrict S).obj X)).push (unrestrict S)).spanned

end RawOver
end Log
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
