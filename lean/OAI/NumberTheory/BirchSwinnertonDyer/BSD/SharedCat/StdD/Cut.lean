module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD

/-!
# Basic truncation operations on representatives

Continuation of [StdD](../StdD.lean). Work with derived maps
between specified complexes in the standard large derived category,
taking a representative-preserving approach. Thus even if using only
a lifting universal property up to isomorphism for `locD`,
we can apply that property to define functorial operations on arrows
with ends given on the nose by the chosen operation on representatives.
Here: truncation, and, in [Push](Push.lean), continuing treatment
of exact transport. Bounded derived categories accessed by restriction,
i.e., understood as full subcategories.

In particular, compatibility with lowering holds in a strong sense:
composing the cut arrow with the inclusion gives back the original
arrow restricted to that cut, which also characterizes the cut arrow
uniquely. So one gets the comparison/compatibility involving a
double cut too by the same criterion: composing to the uncut
objects gives a faithful test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat.StdD

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : CochainComplex C ℤ}

section

variable {E : Type*} [Category* E]
  (F : CochainComplex C ℤ ⥤ E)
  (h : (quasiIso C (.up ℤ)).IsInvertedBy F)

lemma lift_id :
    lift F h (𝟙 (locD.obj X)) = 𝟙 _ := by
  rw [← locD.map_id, lift_map, F.map_id]

def liftIso (e : locD.obj X ≅ locD.obj Y) : F.obj X ≅ F.obj Y where
  hom := lift F h e.hom
  inv := lift F h e.inv
  hom_inv_id := by rw [← lift_comp, e.hom_inv_id, lift_id]
  inv_hom_id := by rw [← lift_comp, e.inv_hom_id, lift_id]

lemma isIso_lift (f : locD.obj X ⟶ locD.obj Y) [IsIso f] : IsIso (lift F h f) :=
  inferInstanceAs (IsIso (liftIso F h (asIso f)).hom)

end

section

lemma coh_id (n : ℤ) : coh (𝟙 (locD.obj X)) n = 𝟙 _ := lift_id ..

instance (f : locD.obj X ⟶ locD.obj Y) [IsIso f] (i : ℤ) : IsIso (coh f i) := by
  exact isIso_lift ..

lemma isIso_of_coh (f : locD.obj X ⟶ locD.obj Y) (h : ∀ i, IsIso (coh f i)) : IsIso f := by
  obtain ⟨P, s, g, _, e⟩ := roof f
  have : QuasiIso g := ⟨fun i => by
    rw [quasiIsoAt_iff_isIso_homologyMap, ← coh_map, ← e, coh_comp]
    have := h i
    infer_instance⟩
  rw [← isIso_comp_left_iff (locD.map s), e]
  infer_instance

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma push_id : push F (𝟙 (locD.obj X)) = 𝟙 _ := lift_id ..

instance (f : locD.obj X ⟶ locD.obj Y) [IsIso f] : IsIso (push F f) :=
  isIso_lift ..

end

def cut (n : ℤ) (f : locD.obj X ⟶ locD.obj Y) :
    locD.obj (X.truncLE n) ⟶ locD.obj (Y.truncLE n) :=
  lift ((ComplexShape.embeddingUpIntLE n).truncLEFunctor C ⋙ locD)
    (fun _ _ f hf => by
      have : QuasiIso f := hf
      have : QuasiIso (CochainComplex.truncLEMap f n) := by
        rw [CochainComplex.quasiIso_truncLEMap_iff]
        intros; infer_instance
      exact inferInstanceAs (IsIso (locD.map (CochainComplex.truncLEMap f n)))) f

lemma cut_id (n : ℤ) :
    cut n (𝟙 (locD.obj X)) = 𝟙 _ := lift_id ..

variable (f : locD.obj X ⟶ locD.obj Y)

lemma cut_comp (g : locD.obj Y ⟶ locD.obj Z) (n : ℤ) :
    cut n (f ≫ g) = cut n f ≫ cut n g := lift_comp ..

lemma cut_map (g : X ⟶ Y) (n : ℤ) :
    cut n (locD.map g) = locD.map (CochainComplex.truncLEMap g n) := lift_map ..

instance [IsIso f] (n : ℤ) : IsIso (cut n f) := isIso_lift ..

abbrev lower (n : ℤ) (X : CochainComplex C ℤ) := locD.map (X.ιTruncLE n)

@[reassoc]
lemma cut_lower (n : ℤ) :
    cut n f ≫ lower n Y = lower n X ≫ f := by
  obtain ⟨P, s, g, _, e⟩ := roof f
  rw [← cancel_epi (cut n (locD.map s)), ← assoc, ← cut_comp, e, cut_map, cut_map,
    lower, lower, ← locD.map_comp, CochainComplex.ιTruncLE_naturality,
    ← assoc, ← locD.map_comp, CochainComplex.ιTruncLE_naturality,
    locD.map_comp, locD.map_comp, assoc, e]

lemma coh_lower (i n : ℤ) (h : i ≤ n) : IsIso (coh (lower n X) i) := by
  rw [lower, coh_map]
  have := X.quasiIsoAt_ιTruncLE n i h
  infer_instance

lemma isIso_cut_iff (n : ℤ) :
    IsIso (cut n f) ↔ ∀ i ≤ n, IsIso (coh f i) := by
  have a (i : ℤ) (h : i ≤ n) : IsIso (coh f i) ↔ IsIso (coh (cut n f) i) := by
    have := coh_lower (X := X) i n h
    have := coh_lower (X := Y) i n h
    rw [← isIso_comp_left_iff (coh (lower n X) i), ← coh_comp, ← cut_lower, coh_comp,
      isIso_comp_right_iff]
  refine ⟨fun q i h => (a i h).mpr inferInstance, fun q => isIso_of_coh _ fun i => ?_⟩
  rcases le_or_gt i n with h|h
  · exact (a i h).mp (q i h)
  exact ⟨0, ((X.truncLE n).exactAt_of_isLE n i h).isZero_homology.eq_of_src ..,
    ((Y.truncLE n).exactAt_of_isLE n i h).isZero_homology.eq_of_src ..⟩

/-- For bounded-above source, lift uniquely along any arrow
invertible up through the bound. -/
lemma comp_bijective (n : ℤ) [Z.IsLE n] (h : IsIso (cut n f)) :
    Function.Bijective (fun g : locD.obj Z ⟶ locD.obj X => g ≫ f) := by
  constructor
  · intro g g' e
    have eq := congrArg (cut n) (show g ≫ f = g' ≫ f from e)
    rw [cut_comp, cut_comp, cancel_mono] at eq
    rw [← cancel_epi (lower n Z), ← cut_lower, eq, cut_lower]
  · intro g
    refine ⟨inv (lower n Z) ≫ cut n g ≫ inv (cut n f) ≫ lower n X, ?_⟩
    dsimp only
    rw [assoc, assoc, assoc, ← cut_lower f, IsIso.inv_hom_id_assoc,
      cut_lower g, IsIso.inv_hom_id_assoc]

lemma comp_lower_bijective (X Y : CochainComplex C ℤ) (n : ℤ) [Y.IsLE n] :
    Function.Bijective (fun g : locD.obj Y ⟶ _ => g ≫ lower n X) :=
  comp_bijective _ n ((isIso_cut_iff _ _).mpr (fun _ h => coh_lower _ _ h))

/-- Comparison between truncations at different stages. -/
def slope (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    locD.obj (X.truncLE m) ⟶ locD.obj (X.truncLE n) :=
  have := (X.truncLE m).isLE_of_le m n h
  (comp_lower_bijective X _ n).surjective (lower m X) |>.choose

@[reassoc]
lemma slope_lower (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    slope X h ≫ lower n X = lower m X :=
  have := (X.truncLE m).isLE_of_le m n h
  (comp_lower_bijective X _ n).surjective (lower m X) |>.choose_spec

@[reassoc]
lemma cut_slope {m n : ℤ} (h : m ≤ n) :
    cut m f ≫ slope Y h = slope X h ≫ cut n f := by
  have := (X.truncLE m).isLE_of_le m n h
  apply (comp_lower_bijective Y _ n).injective
  dsimp only
  rw [assoc, slope_lower, cut_lower, assoc, cut_lower, slope_lower_assoc]

lemma cut_coh_mono {i n : ℤ} (h : i ≤ n) [Mono (coh f i)] :
    Mono (coh (cut n f) i) := by
  have := coh_lower (X := X) i n h
  have : Mono (coh (cut n f) i ≫ coh (lower n Y) i) := by
    rw [← coh_comp, cut_lower, coh_comp]
    infer_instance
  exact mono_of_mono _ (coh (lower n Y) i)

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
