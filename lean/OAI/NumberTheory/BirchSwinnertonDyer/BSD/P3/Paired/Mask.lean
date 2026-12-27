module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired

open CategoryTheory Limits

variable {I : Type*} [AddCommGroup I] [One I]
    {C : Type*} [Category C] [Preadditive C]
    {D : Type*} [Category D] [Preadditive D]

namespace Blocks

variable {R : I → C} (x : Blocks R) (b : ∀ i, R i ⟶ R i)

/-- Mask the perturbation by lane endomorphisms `b`. -/
def mask : Blocks R :=
  basic R + of (fun t i => b i ≫ (x - basic R).get t i)

lemma mask_sub_get (t : Tag) (i : I) :
    (x.mask b - basic R).get t i = b i ≫ (x - basic R).get t i := by
  rw [mask, add_sub_cancel_left, of_apply]

lemma mask_get (t : Tag) (i : I) :
    (x.mask b).get t i = (basic R).get t i + b i ≫ (x - basic R).get t i := by
  rw [mask, add_get, of_apply]

lemma mask_p (i : I) :
    (x.mask b).p i = 𝟙 _ + b i ≫ (x.p i - 𝟙 _) :=
  x.mask_get b .p i

@[simp] lemma mask_id : x.mask (fun _ => 𝟙 _) = x := by
  apply get_ext
  intros
  rw [mask_get, Category.id_comp, sub_get, add_sub_cancel]

@[simp] lemma mask_zero : x.mask (fun _ => 0) = basic R := by
  apply get_ext
  intros
  rw [mask_get, zero_comp, add_zero]

lemma map_mask (F : C ⥤ D) [F.Additive] :
    (x.mask b).map F = (x.map F).mask (fun i => F.map (b i)) := by
  apply get_ext
  intro t i
  rw [map_get, mask_get, mask_get, F.map_add, F.map_comp, sub_get, sub_get,
    F.map_sub, ← map_get, ← map_get, map_basic]

lemma mask_mask (c : ∀ i, R i ⟶ R i) :
    (x.mask b).mask c = x.mask (fun i => c i ≫ b i) := by
  apply get_ext
  intro t i
  rw [mask_get, mask_get x (fun i => c i ≫ b i), mask_sub_get, Category.assoc]

/-- Intertwiners respecting projectors. -/
lemma inter_mask {S : I → C} {y : Blocks S} (d : ∀ i, S i ⟶ S i)
    {f : ∀ i, R i ⟶ S i} (hf : Inter x y f)
    (h : ∀ i, f i ≫ d i = b i ≫ f i) :
    Inter (x.mask b) (y.mask d) f := by
  apply Inter.of_get
  intro t i
  rw [mask_get, mask_get, Preadditive.comp_add, Preadditive.add_comp,
    (basic_inter f).get]
  rw [← Category.assoc (f i), h, Category.assoc, Category.assoc,
    (hf.sub_blocks (basic_inter f)).get]

variable (hb : ∀ i, b i ≫ b i = b i) (he : Inter x x b)
include he

lemma mask_post (t : Tag) (i : I) :
    (x.mask b - basic R).get t i = (x - basic R).get t i ≫ b (t.dst i) := by
  rw [mask_sub_get, (he.sub_blocks (basic_inter b)).get]

include hb

lemma mask_in : Inter (x.mask b) x b := by
  simpa only [mask_id] using
    x.inter_mask b (fun _ => 𝟙 _) he (fun i => by rw [hb, Category.comp_id])

lemma mask_proj : Inter x (x.mask b) b := by
  simpa only [mask_id] using
    x.inter_mask (fun _ => 𝟙 _) b he (fun i => by rw [hb, Category.id_comp])

lemma mask_complement :
    Inter (x.mask b) (basic R) (fun i => 𝟙 _ - b i) := by
  simpa only [mask_zero] using!
    x.inter_mask b (fun _ => 0) ((Inter.id x).sub he) (fun i => by simp [hb])

lemma mask_isDiff (hx : IsDiff x) : IsDiff (x.mask b) := by
  apply IsDiff.of_jointly_mono
  intro i A u h
  have hu := h _ _ hx (x.mask_in b hb he)
  simpa [hu] using h _ _ (basic_isDiff _) (x.mask_complement b hb he)

end Blocks

namespace Pair

variable (X : Pair C I) (b : X ⟶ X) (h : b ≫ b = b)

lemma idem_f (h : b ≫ b = b) (i : I) : b.f i ≫ b.f i = b.f i :=
  congrArg (fun f : X ⟶ X => f.f i) h

/-- Projected pair in expanded form; same lanes, masked perturbation. -/
@[instance_reducible]
def mask (h : b ≫ b = b) : Pair C I where
  R := X.R
  blocks := X.blocks.mask b.f
  isDiff := X.blocks.mask_isDiff b.f (X.idem_f b h) b.comm X.isDiff

@[simp] lemma mask_R : (X.mask b h).R = X.R := rfl
@[simp] lemma mask_blocks : (X.mask b h).blocks = X.blocks.mask b.f := rfl

lemma mask_sub_get (t : Tag) (i : I) :
    ((X.mask b h).blocks - Blocks.basic _).get t i =
      b.f i ≫ (X.blocks - Blocks.basic _).get t i :=
  X.blocks.mask_sub_get b.f t i

lemma mask_sub_get_post (t : Tag) (i : I) :
    ((X.mask b h).blocks - Blocks.basic _).get t i =
      (X.blocks - Blocks.basic _).get t i ≫ b.f (t.dst i) :=
  X.blocks.mask_post b.f b.comm t i

lemma mask_p (i : I) :
    (X.mask b h).blocks.p i = 𝟙 _ + b.f i ≫ (X.blocks.p i - 𝟙 _) :=
  X.blocks.mask_p b.f i

private lemma mk_inj {R : I → C} {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (e : x = y) : Pair.mk _ x hx = Pair.mk _ y hy := by subst e; rfl

@[simp] lemma mask_id : X.mask (𝟙 X) (Category.id_comp _) = X :=
  mk_inj X.blocks.mask_id

lemma map_mask (F : C ⥤ D) [F.Additive] :
    (X.mask b h).map F = (X.map F).mask ((mapFunctor I F).map b)
      (by rw [← Functor.map_comp, h]) :=
  mk_inj (X.blocks.map_mask b.f F)

def maskIn : X.mask b h ⟶ X :=
  ⟨b.f, X.blocks.mask_in b.f (X.idem_f b h) b.comm⟩

def maskProj : X ⟶ X.mask b h :=
  ⟨b.f, X.blocks.mask_proj b.f (X.idem_f b h) b.comm⟩

@[simp] lemma maskIn_f (i : I) : (X.maskIn b h).f i = b.f i := rfl
@[simp] lemma maskProj_f (i : I) : (X.maskProj b h).f i = b.f i := rfl

@[reassoc (attr := simp)]
lemma maskProj_maskIn : X.maskProj b h ≫ X.maskIn b h = b := by
  exact hom_ext (X.idem_f b h)

@[reassoc (attr := simp)]
lemma maskIn_b : X.maskIn b h ≫ b = X.maskIn b h := by
  exact hom_ext (X.idem_f b h)

@[reassoc (attr := simp)]
lemma b_maskProj : b ≫ X.maskProj b h = X.maskProj b h := by
  exact hom_ext (X.idem_f b h)

/-- Maps respecting projectors induce maps on the masked pairs. -/
def maskMap {Y : Pair C I} (d : Y ⟶ Y) (k : d ≫ d = d) (f : X ⟶ Y)
    (hf : f ≫ d = b ≫ f) : X.mask b h ⟶ Y.mask d k :=
  ⟨f.f, X.blocks.inter_mask b.f d.f f.comm (fun i =>
    congrArg (fun z : X ⟶ Y => z.f i) hf)⟩

section

variable {Y : Pair C I} (d : Y ⟶ Y) (k : d ≫ d = d) (f : X ⟶ Y)
    (hf : f ≫ d = b ≫ f)

@[simp] lemma maskMap_f (i : I) : (X.maskMap b h d k f hf).f i = f.f i := rfl

@[reassoc] lemma maskMap_maskIn :
    X.maskMap b h d k f hf ≫ Y.maskIn d k = X.maskIn b h ≫ f :=
  hom_ext (fun i => congrArg (fun z : X ⟶ Y => z.f i) hf)

@[reassoc] lemma maskProj_maskMap :
    X.maskProj b h ≫ X.maskMap b h d k f hf = f ≫ Y.maskProj d k :=
  hom_ext (fun i => congrArg (fun z : X ⟶ Y => z.f i) hf.symm)

end

/-- Complement of the projector in the mask has pivot identity. -/
lemma mask_complement_p (i : I) :
    (𝟙 _ - X.maskIn b h ≫ X.maskProj b h).f i ≫ (X.mask b h).blocks.p i =
      (𝟙 _ - X.maskIn b h ≫ X.maskProj b h).f i := by
  rw [X.mask_p, sub_f, id_f, comp_f, maskIn_f, maskProj_f, X.idem_f b h]
  erw [Preadditive.comp_add, Category.comp_id, ← Category.assoc,
    Preadditive.sub_comp, Category.id_comp,
    X.idem_f b h, sub_self, zero_comp, add_zero]

/-- Map the complement-boundary homotopy by a coefficient functor. -/
def homotopyOfMappedComplement (u : X ⟶ X)
    (hp : ∀ i, (𝟙 _ - u).f i ≫ X.blocks.p i = (𝟙 _ - u).f i)
    (F : C ⥤ D) [F.Additive] (s : Sums (X.map F).R) :
    Homotopy (complexMap' s s ((mapFunctor I F).map u)) (𝟙 _) := by
  apply Homotopy.symm
  refine Homotopy.equivSubZero.symm ?_
  let e := (mapFunctor I F).map (𝟙 _ - u)
  have he (i : I) : e.f i ≫ (X.map F).blocks.p i = e.f i := by
    change F.map ((𝟙 _ - u).f i) ≫ F.map (X.blocks.p i) = _
    erw [← F.map_comp, hp]
    rfl
  refine (Homotopy.ofEq ?_).trans ((X.map F).nullHomotopy (X.map F) s s e.f)
  rw [boundary_eq s e he]
  dsimp only [e]
  erw [Functor.map_sub, (mapFunctor I F).map_id]
  ext
  simp [BinSum.map_sub]

variable (F : C ⥤ D) [F.Additive]
    (s : Sums ((X.mask b h).map F).R) (t : Sums (X.map F).R)

lemma complex_mask_proj_in :
    complexMap' t s ((mapFunctor I F).map (X.maskProj b h)) ≫
      complexMap' s t ((mapFunctor I F).map (X.maskIn b h)) =
        complexMap' t t ((mapFunctor I F).map b) := by
  erw [complexMap'_comp, ← (mapFunctor I F).map_comp, maskProj_maskIn]

/-- The complex of the masked pair is the projected complex,
up to homotopy. -/
def maskHomotopy :
    Homotopy
      (complexMap' s t ((mapFunctor I F).map (X.maskIn b h)) ≫
        complexMap' t s ((mapFunctor I F).map (X.maskProj b h))) (𝟙 _) := by
  erw [complexMap'_comp, ← (mapFunctor I F).map_comp]
  exact (X.mask b h).homotopyOfMappedComplement _ (X.mask_complement_p b h) F s

open HomologicalComplex

variable (i : I)
    [(((X.mask b h).map F).complex' s).HasHomology i]
    [((X.map F).complex' t).HasHomology i]

lemma homology_mask_in_proj :
    homologyMap (complexMap' s t ((mapFunctor I F).map (X.maskIn b h))) i ≫
      homologyMap (complexMap' t s ((mapFunctor I F).map (X.maskProj b h))) i = 𝟙 _ := by
  erw [← homologyMap_comp, (X.maskHomotopy b h F s t).homologyMap_eq, homologyMap_id]

lemma homology_mask_proj_in :
    homologyMap (complexMap' t s ((mapFunctor I F).map (X.maskProj b h))) i ≫
      homologyMap (complexMap' s t ((mapFunctor I F).map (X.maskIn b h))) i =
        homologyMap (complexMap' t t ((mapFunctor I F).map b)) i := by
  erw [← homologyMap_comp, complex_mask_proj_in]

section

variable {E : Type*} [Category E] [HasImages E] [HasEqualizers E]
    {A B : E} {f : B ⟶ B} {m : A ⟶ B} {p : B ⟶ A}

@[simps] def splittingImageIso (h₁ : m ≫ p = 𝟙 _) (h₂ : p ≫ m = f) :
    A ≅ image f where
  hom := m ≫ factorThruImage f
  inv := image.ι f ≫ p
  hom_inv_id := by subst h₂; simp [h₁]
  inv_hom_id := by
    subst h₂
    rw [← cancel_epi (factorThruImage (p ≫ m)), ← cancel_mono (image.ι (p ≫ m))]
    simp [reassoc_of% h₁]

end

variable [HasImages D] [HasEqualizers D]

/-- Masking realizes the image of the projector in homology. -/
def maskImageIso :
    (((X.mask b h).map F).complex' s).homology i ≅
      image (homologyMap (complexMap' t t ((mapFunctor I F).map b)) i) :=
  splittingImageIso (X.homology_mask_in_proj b h F s t i)
    (X.homology_mask_proj_in b h F s t i)

@[reassoc (attr := simp)]
lemma maskImageIso_hom_ι :
    (X.maskImageIso b h F s t i).hom ≫ image.ι _ =
      homologyMap (complexMap' s t ((mapFunctor I F).map (X.maskIn b h))) i := by
  erw [maskImageIso, splittingImageIso_hom, Category.assoc, image.fac,
    ← homology_mask_proj_in X b h F s t i, ← Category.assoc, homology_mask_in_proj,
    Category.id_comp]

end Pair

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
