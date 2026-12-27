module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RObj.Eval

/-!
# Universal property of matrices

The matrix category has additive generator the standard unit basis, with endomorphism
ring R. Thus an additive functor out of it is determined by one R-object; likewise
for natural transformations.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace BSD.SharedCat

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

/-! ## Additive generators -/

/-- Every object is a summand of a finite sum of copies of `X` (formally,
if such a sum can't be formed in C). -/
def AddGenerator (X : C) : Prop :=
  ∀ Y : C, ∃ (ι : Type) (_ : Fintype ι) (p : ι → (Y ⟶ X)) (s : ι → (X ⟶ Y)),
    ∑ i, p i ≫ s i = 𝟙 Y

namespace AddGenerator

variable {X : C}

theorem map (h : AddGenerator X) (F : C ⥤ D) [F.Additive]
    (hretr : ∀ Y : D, ∃ (Z : C) (i : Y ⟶ F.obj Z) (p : F.obj Z ⟶ Y), i ≫ p = 𝟙 Y) :
    AddGenerator (F.obj X) := by
  intro Y
  obtain ⟨Z,i,p,hip⟩ := hretr Y
  obtain ⟨ι,_,q,s,h⟩ := h Z
  refine ⟨ι, inferInstance, fun j => i ≫ F.map (q j), fun j => F.map (s j) ≫ p, ?_⟩
  calc
    _ = i ≫ F.map (∑ j, q j ≫ s j) ≫ p := by
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = _ := by simp [h, hip]

theorem hom_ext (h : AddGenerator X) (F : C ⥤ D) [F.Additive]
    {Y : C} {T : D} {f g : F.obj Y ⟶ T}
    (he : ∀ s : X ⟶ Y, F.map s ≫ f = F.map s ≫ g) :
    f = g := by
  obtain ⟨ι,_,p,s,h⟩ := h Y
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← h]
  simp [Preadditive.sum_comp, he]

theorem hom_ext' (h : AddGenerator X) (F : C ⥤ D) [F.Additive]
    {Y : C} {T : D} {f g : T ⟶ F.obj Y}
    (he : ∀ p : Y ⟶ X, f ≫ F.map p = g ≫ F.map p) :
    f = g := by
  obtain ⟨ι,_,p,s,h⟩ := h Y
  rw [← Category.comp_id f, ← Category.comp_id g, ← F.map_id, ← h]
  simp [Preadditive.comp_sum, ← Category.assoc, he]

variable {F G : C ⥤ D} [F.Additive]

theorem ext (h : AddGenerator X)
    {η θ : F ⟶ G} (he : η.app X = θ.app X) : η = θ := by
  ext Y
  apply h.hom_ext F
  intro s
  rw [η.naturality, θ.naturality, he]

variable [G.Additive]

theorem exists_extension (h : AddGenerator X) (e : F.obj X ⟶ G.obj X)
    (he : ∀ r : X ⟶ X, F.map r ≫ e = e ≫ G.map r) :
    ∃ η : F ⟶ G, η.app X = e := by
  have h0 (Y : C) : ∃ f : F.obj Y ⟶ G.obj Y,
      ∀ s : X ⟶ Y, F.map s ≫ f = e ≫ G.map s := by
    obtain ⟨ι,_,p,s,h⟩ := h Y
    refine ⟨∑ i, F.map (p i) ≫ e ≫ G.map (s i), fun t => ?_⟩
    calc
      _ = ∑ i, e ≫ G.map (t ≫ p i ≫ s i) := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Category.assoc, ← F.map_comp, ← Category.assoc, he, Category.assoc,
          ← G.map_comp, Category.assoc]
      _ = e ≫ G.map (t ≫ ∑ i, p i ≫ s i) := by simp only [Preadditive.comp_sum, G.map_sum]
      _ = _ := by rw [h, Category.comp_id]
  choose f hf using h0
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro Y Z g
    apply h.hom_ext F
    intro s
    rw [← Category.assoc, ← F.map_comp, hf, G.map_comp, ← Category.assoc, ← hf, Category.assoc]
  · simpa using hf X (𝟙 _)

/-- Natural transformation given its value on an additive generator. -/
def lift (h : AddGenerator X) (e : F.obj X ⟶ G.obj X)
    (he : ∀ r : X ⟶ X, F.map r ≫ e = e ≫ G.map r) :
    F ⟶ G :=
  (h.exists_extension e he).choose

@[simp] theorem lift_app (h : AddGenerator X) (e : F.obj X ⟶ G.obj X) (he) :
    (h.lift e he).app X = e :=
  (h.exists_extension e he).choose_spec

/-- Natural isomorphism given its value on an additive generator. -/
def liftIso (h : AddGenerator X) (e : F.obj X ≅ G.obj X)
    (he : ∀ r : X ⟶ X, F.map r ≫ e.hom = e.hom ≫ G.map r) :
    F ≅ G where
  hom := h.lift e.hom he
  inv := h.lift e.inv fun r => by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.assoc, he, e.inv_hom_id_assoc]
  hom_inv_id := h.ext (by simp)
  inv_hom_id := h.ext (by simp)

@[simp] theorem liftIso_hom_app (h : AddGenerator X) (e : F.obj X ≅ G.obj X) (he) :
    (h.liftIso e he).hom.app X = e.hom := by simp [liftIso]

@[simp] theorem liftIso_inv_app (h : AddGenerator X) (e : F.obj X ≅ G.obj X) (he) :
    (h.liftIso e he).inv.app X = e.inv := by simp [liftIso]

end AddGenerator

/-! ## Matrices -/

variable {R : Type*} [Ring R]

namespace Mat

theorem generator (R : Type*) [Ring R] : AddGenerator (unit R) :=
  fun M => ⟨M, inferInstance, coord, vec, sum_coord_vec⟩

/-- Every endomorphism of the generator is a scalar. -/
theorem scalar_surjective : Function.Surjective (scalar (R := R)) :=
  fun f => ⟨f.mat () (), hom_ext (Matrix.ext fun _ _ => rfl)⟩

/-- Action of R on the generator. -/
@[instance_reducible]
def taut (R : Type*) [Ring R] : RObj R (Mat R) where
  X := unit R
  ρ := (scalarEquiv (R := R)).toRingHom

end Mat

namespace RObj

/-- The R-object determined by an additive functor out of `Mat R`. -/
@[instance_reducible]
def ofFunctor (F : Mat R ⥤ C) [F.Additive] : RObj R C :=
  (map F).obj (Mat.taut R)

variable {F G : Mat R ⥤ C} [F.Additive] [G.Additive]

@[simp] theorem ofFunctor_act (F : Mat R ⥤ C) [F.Additive] (r : R) :
    (ofFunctor F).act r = F.map (Mat.scalar r) := rfl

/-- Natural transformations restrict to equivariant maps. -/
def ofFunctorMap (η : F ⟶ G) : ofFunctor F ⟶ ofFunctor G :=
  ⟨η.app _, fun r => η.naturality (Mat.scalar r)⟩

@[simp] theorem ofFunctorMap_hom (η : F ⟶ G) :
    (ofFunctorMap η).hom = η.app (Mat.unit R) := rfl

/-- Equivariant maps lift to natural transformations. -/
def lift (f : ofFunctor F ⟶ ofFunctor G) : F ⟶ G :=
  (Mat.generator R).lift f.hom (by
    intro a
    obtain ⟨r,rfl⟩ := Mat.scalar_surjective a
    exact f.comm r)

@[simp] theorem lift_app_unit (f : ofFunctor F ⟶ ofFunctor G) :
    (lift f).app (Mat.unit R) = f.hom := by simp [lift]

@[simp] theorem ofFunctorMap_lift (f : ofFunctor F ⟶ ofFunctor G) :
    ofFunctorMap (lift f) = f := hom_ext (lift_app_unit f)

@[simp] theorem lift_ofFunctorMap (η : F ⟶ G) :
    lift (ofFunctorMap η) = η := (Mat.generator R).ext (lift_app_unit _)

/-- Equivariant isomorphisms lift to natural isomorphisms. -/
def liftIso (e : ofFunctor F ≅ ofFunctor G) : F ≅ G where
  hom := lift e.hom
  inv := lift e.inv
  hom_inv_id := (Mat.generator R).ext (by
    rw [NatTrans.comp_app, lift_app_unit, lift_app_unit]
    exact congrArg Hom.hom e.hom_inv_id)
  inv_hom_id := (Mat.generator R).ext (by
    rw [NatTrans.comp_app, lift_app_unit, lift_app_unit]
    exact congrArg Hom.hom e.inv_hom_id)

@[simp] theorem liftIso_hom_unit (e : ofFunctor F ≅ ofFunctor G) :
    (liftIso e).hom.app (Mat.unit R) = e.hom.hom := lift_app_unit _

@[simp] theorem liftIso_inv_unit (e : ofFunctor F ≅ ofFunctor G) :
    (liftIso e).inv.app (Mat.unit R) = e.inv.hom := lift_app_unit _

variable [HasFiniteBiproducts C]

/-- Evaluating matrices extends the R-object. -/
def ofEvalIso (X : RObj R C) : ofFunctor X.eval ≅ X :=
  isoMk X.evalUnit (fun r => by
    rw [ofFunctor_act, ← cancel_epi X.evalUnit.inv]
    rw [X.eval_scalar, X.evalUnit.inv_hom_id_assoc])

/-- Every additive functor out of Mat is the evaluation on its R-object. -/
def evalOfIso (F : Mat R ⥤ C) [F.Additive] : (ofFunctor F).eval ≅ F :=
  liftIso (ofEvalIso (ofFunctor F))

@[simp] theorem evalOfIso_hom_unit (F : Mat R ⥤ C) [F.Additive] :
    (evalOfIso F).hom.app (Mat.unit R) = (ofFunctor F).evalUnit.hom :=
  liftIso_hom_unit (ofEvalIso _)

@[simp] theorem evalOfIso_inv_unit (F : Mat R ⥤ C) [F.Additive] :
    (evalOfIso F).inv.app (Mat.unit R) = (ofFunctor F).evalUnit.inv :=
  liftIso_inv_unit (ofEvalIso _)

variable {X Y : RObj R C}

@[reassoc (attr := simp)] theorem evalUnit_hom_naturality (f : X ⟶ Y) :
    (evalMap f).app (Mat.unit R) ≫ Y.evalUnit.hom =
    X.evalUnit.hom ≫ f.hom :=
  evalMap_app_π ..

@[reassoc (attr := simp)] theorem evalUnit_inv_naturality (f : X ⟶ Y) :
    X.evalUnit.inv ≫ (evalMap f).app (Mat.unit R) =
    f.hom ≫ Y.evalUnit.inv :=
  ι_evalMap_app ..

instance (X : RObj R C) : (evaluation.obj X).Additive := by
  change X.eval.Additive
  infer_instance

/-- Evaluation is fully faithful. -/
def evaluationFullyFaithful : (evaluation (R := R) (C := C)).FullyFaithful where
  preimage {X Y} η :=
    (ofEvalIso X).inv ≫ ofFunctorMap η ≫ (ofEvalIso Y).hom
  map_preimage {X Y} η := by
    change evalMap _ = η
    apply (Mat.generator R).ext
    rw [← cancel_mono Y.evalUnit.hom, evalUnit_hom_naturality]
    change X.evalUnit.hom ≫ X.evalUnit.inv ≫ η.app _ ≫ Y.evalUnit.hom = _
    rw [X.evalUnit.hom_inv_id_assoc]
  preimage_map {X Y} f := by
    apply hom_ext
    change X.evalUnit.inv ≫ (evalMap f).app _ ≫ Y.evalUnit.hom = _
    rw [evalUnit_hom_naturality, X.evalUnit.inv_hom_id_assoc]

instance : (evaluation (R := R) (C := C)).Faithful :=
  evaluationFullyFaithful.faithful

instance : (evaluation (R := R) (C := C)).Full :=
  evaluationFullyFaithful.full

variable [HasFiniteBiproducts D] (F' : C ⥤ D) [F'.Additive]

/-- Commutation with additive functors. -/
def evalCompIso (X : RObj R C) : X.eval ⋙ F' ≅ ((map F').obj X).eval :=
  liftIso ((map F').mapIso (ofEvalIso X) ≪≫ (ofEvalIso ((map F').obj X)).symm)

lemma evalCompIso_hom_unit (X : RObj R C) :
    (evalCompIso F' X).hom.app (Mat.unit R) =
      F'.map X.evalUnit.hom ≫ ((map F').obj X).evalUnit.inv :=
  liftIso_hom_unit _

@[reassoc] lemma evalCompIso_hom_π (X : RObj R C) (M : Mat R) (i) :
    (evalCompIso F' X).hom.app M ≫ ((map F').obj X).π M i =
      F'.map (X.π M i) := by
  rw [← eval_coord, ← eval_coord, F'.map_comp,
    ← (evalCompIso F' X).hom.naturality_assoc, evalCompIso_hom_unit]
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

lemma evalCompIso_natural (f : X ⟶ Y) :
    Functor.whiskerRight (evalMap f) F' ≫ (evalCompIso F' Y).hom =
      (evalCompIso F' X).hom ≫ evalMap ((map F').map f) := by
  ext M
  apply π_hom_ext
  intro i
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, evalCompIso_hom_π,
    Category.assoc, evalMap_app_π, ← Category.assoc, evalCompIso_hom_π]
  erw [Functor.whiskerRight_app, map_map_hom, ← F'.map_comp, evalMap_app_π, F'.map_comp]

end RObj

end BSD.SharedCat

end
end OAI.NumberTheory.BirchSwinnertonDyer
