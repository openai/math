module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.Limits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Exactness of assembly

Assembly from paired complexes to ordinary complexes preserves (co)limits
under existence hypotheses on the ambient category, in particular is exact
in the abelian case.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD

variable {C D I J : Type*} [Category C] [Category D] [Category J]
  [AddCommGroup I] [One I]

/-! ### Pointwise binary sum of functors -/

namespace BinSum

variable [Preadditive C] {A B : D ⥤ C}
  (s : ∀ X, BinSum (A.obj X) (B.obj X))

@[instance_reducible, simps]
def diagonal : D ⥤ C where
  obj X := (s X).pt
  map f := (s _).map (s _) (A.map f) (B.map f)
  map_id := by simp
  map_comp := by simp [map_map]

open Functor

@[simps]
def fstNat : diagonal s ⟶ A :=
  ⟨fun X ↦ (s X).fst, fun _ _ _ ↦ map_fst ..⟩

@[simps]
def sndNat : diagonal s ⟶ B :=
  ⟨fun X ↦ (s X).snd, fun _ _ _ ↦ map_snd ..⟩

@[simps]
def inlNat : A ⟶ diagonal s :=
  ⟨fun X ↦ (s X).inl, fun _ _ _ ↦ (inl_map ..).symm⟩

@[simps]
def inrNat : B ⟶ diagonal s :=
  ⟨fun X ↦ (s X).inr, fun _ _ _ ↦ (inr_map ..).symm⟩

def isLimit_diagonal {F : J ⥤ D} (t : Cone F)
    (h : IsLimit (A.mapCone t)) (h' : IsLimit (B.mapCone t)) :
    IsLimit ((diagonal s).mapCone t) where
  lift u := (s t.pt).lift (h.map u (whiskerLeft F (fstNat s)))
    (h'.map u (whiskerLeft F (sndNat s)))
  fac u j := by
    apply (s (F.obj j)).hom_ext
    · erw [Category.assoc, map_fst, lift_fst_assoc]
      exact h.map_π _ _ _
    · erw [Category.assoc, map_snd, lift_snd_assoc]
      exact h'.map_π _ _ _
  uniq u m e := by
    apply (s t.pt).hom_ext
    · erw [lift_fst]
      apply h.hom_ext
      intro j
      erw [IsLimit.map_π, ← e, Category.assoc, Category.assoc]
      exact m ≫= ((fstNat s).naturality (t.π.app j)).symm
    · erw [lift_snd]
      apply h'.hom_ext
      intro j
      erw [IsLimit.map_π, ← e, Category.assoc, Category.assoc]
      exact m ≫= ((sndNat s).naturality (t.π.app j)).symm

def isColimit_diagonal {F : J ⥤ D} (t : Cocone F)
    (h : IsColimit (A.mapCocone t)) (h' : IsColimit (B.mapCocone t)) :
    IsColimit ((diagonal s).mapCocone t) where
  desc u := (s t.pt).desc (h.map u (whiskerLeft F (inlNat s)))
    (h'.map u (whiskerLeft F (inrNat s)))
  fac u j := by
    apply (s (F.obj j)).hom_ext'
    · erw [inl_map_assoc, inl_desc]
      exact h.ι_map _ _ _
    · erw [inr_map_assoc, inr_desc]
      exact h'.ι_map _ _ _
  uniq u m e := by
    apply (s t.pt).hom_ext'
    · erw [inl_desc]
      apply h.hom_ext
      intro j
      erw [IsColimit.ι_map, ← e]
      exact (inlNat s).naturality_assoc (t.ι.app j) m
    · erw [inr_desc]
      apply h'.hom_ext
      intro j
      erw [IsColimit.ι_map, ← e]
      exact (inrNat s).naturality_assoc (t.ι.app j) m

instance (F : J ⥤ D) [PreservesLimit F A] [PreservesLimit F B] :
    PreservesLimit F (diagonal s) :=
  ⟨fun h ↦ ⟨isLimit_diagonal _ _ (isLimitOfPreserves A h) (isLimitOfPreserves B h)⟩⟩

instance (F : J ⥤ D) [PreservesColimit F A] [PreservesColimit F B] :
    PreservesColimit F (diagonal s) :=
  ⟨fun h ↦ ⟨isColimit_diagonal _ _ (isColimitOfPreserves A h) (isColimitOfPreserves B h)⟩⟩

end BinSum

namespace P3.Paired.Pair

/-! ### Assembly preserves (co)limits -/

section
variable [Preadditive C] (s : ∀ X : Pair C I, Sums X.R)

instance (F : J ⥤ Pair C I) [∀ i, HasLimit (F ⋙ eval C i)] :
    PreservesLimit F (complexFunctor' s) where
  preserves h := ⟨HomologicalComplex.isLimitOfEval _ _ fun i ↦ isLimitOfPreserves
    (BinSum.diagonal (A := eval C (i - 1)) (B := eval C i) (fun X ↦ s X i)) h⟩

instance [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (complexFunctor' s) where

instance [HasFiniteLimits C] : PreservesFiniteLimits (complexFunctor' s) :=
  ⟨by intros; infer_instance⟩

instance (F : J ⥤ Pair C I) [∀ i, HasColimit (F ⋙ eval C i)] :
    PreservesColimit F (complexFunctor' s) where
  preserves h := ⟨HomologicalComplex.isColimitOfEval _ _ fun i ↦ isColimitOfPreserves
    (BinSum.diagonal (A := eval C (i - 1)) (B := eval C i) (fun X ↦ s X i)) h⟩

instance [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (complexFunctor' s) where

instance [HasFiniteColimits C] : PreservesFiniteColimits (complexFunctor' s) :=
  ⟨by intros; infer_instance⟩

variable [HasBinaryBiproducts C]

instance (F : J ⥤ Pair C I) [∀ i, HasLimit (F ⋙ eval C i)] :
    PreservesLimit F (complexFunctor C I) :=
  inferInstanceAs (PreservesLimit F (complexFunctor' fun X ↦ std X.R))

instance [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (complexFunctor C I) where

instance [HasFiniteLimits C] : PreservesFiniteLimits (complexFunctor C I) :=
  ⟨by intros; infer_instance⟩

instance (F : J ⥤ Pair C I) [∀ i, HasColimit (F ⋙ eval C i)] :
    PreservesColimit F (complexFunctor C I) :=
  inferInstanceAs (PreservesColimit F (complexFunctor' fun X ↦ std X.R))

instance [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (complexFunctor C I) where

instance [HasFiniteColimits C] : PreservesFiniteColimits (complexFunctor C I) :=
  ⟨by intros; infer_instance⟩

end

/-! ### Assembly with independent choices of sums -/

section
variable [Preadditive C]

section
variable {X Y : Pair C I} (s : Sums X.R) (t : Sums Y.R)
    (f g : X ⟶ Y)

@[simp] lemma complexMap'_zero : complexMap' s t 0 = 0 := by
  ext
  simp

@[simp] lemma complexMap'_add :
    complexMap' s t (f + g) = complexMap' s t f + complexMap' s t g := by
  ext
  simp [BinSum.map_add]

@[simp] lemma complexMap'_neg :
    complexMap' s t (-f) = - complexMap' s t f := by
  ext
  simp [BinSum.map_neg]

@[simp] lemma complexMap'_sub :
    complexMap' s t (f - g) = complexMap' s t f - complexMap' s t g := by
  ext
  simp [BinSum.map_sub]

@[simp] lemma complexMap'_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    complexMap' s t (r • f) = r • complexMap' s t f := by
  ext
  simp [BinSum.map_smul]

@[reassoc]
lemma changeSums_naturality (s' : Sums X.R) (t' : Sums Y.R) :
    complexMap' s t f ≫ (Y.changeSums t t').hom =
      (X.changeSums s s').hom ≫ complexMap' s' t' f := by
  simp [complexMap'_comp]

end

variable (S : ShortComplex (Pair C I)) (s : Sums S.X₁.R) (t : Sums S.X₂.R)
  (u : Sums S.X₃.R)

@[instance_reducible, simps]
def sc : ShortComplex (CochainComplex C I) :=
  .mk (complexMap' s t S.f) (complexMap' t u S.g) (by simp [complexMap'_comp])

def scChange (s' : Sums S.X₁.R) (t' : Sums S.X₂.R) (u' : Sums S.X₃.R) :
    sc S s t u ≅ sc S s' t' u' :=
  ShortComplex.isoMk (S.X₁.changeSums s s') (S.X₂.changeSums t t')
    (S.X₃.changeSums u u') (changeSums_naturality ..).symm (changeSums_naturality ..).symm

end

variable [Abelian C]

section
variable {X Y : Pair C I} (s : Sums X.R) (t : Sums Y.R)
    (f : X ⟶ Y)

lemma mono_complexMap'_iff : Mono (complexMap' s t f) ↔ Mono f := by
  rw [← mono_comp_iff_of_mono _ (Y.changeSums t (std _)).hom,
    changeSums_naturality s t f (std _), mono_comp_iff_of_isIso]
  exact (complexFunctor C I).mono_map_iff_mono f

instance [Mono f] : Mono (complexMap' s t f) := (mono_complexMap'_iff ..).2 inferInstance

lemma epi_complexMap'_iff : Epi (complexMap' s t f) ↔ Epi f := by
  rw [← epi_comp_iff_of_isIso _ (Y.changeSums t (std _)).hom,
    changeSums_naturality s t f (std _), epi_comp_iff_of_epi]
  exact (complexFunctor C I).epi_map_iff_epi f

instance [Epi f] : Epi (complexMap' s t f) := (epi_complexMap'_iff ..).2 inferInstance

end

variable (S : ShortComplex (Pair C I)) (s : Sums S.X₁.R) (t : Sums S.X₂.R)
  (u : Sums S.X₃.R)

lemma sc_exact_iff : (sc S s t u).Exact ↔ S.Exact := by
  rw [ShortComplex.exact_iff_of_iso (scChange S s t u (std _) (std _) (std _))]
  exact S.exact_map_iff_of_faithful (complexFunctor C I)

lemma sc_shortExact_iff : (sc S s t u).ShortExact ↔ S.ShortExact := by
  constructor
  · intro h
    exact {
      exact := (sc_exact_iff S s t u).1 h.exact
      mono_f := (mono_complexMap'_iff s t _).1 h.mono_f
      epi_g := (epi_complexMap'_iff t u _).1 h.epi_g
    }
  · intro h
    exact {
      exact := (sc_exact_iff S s t u).2 h.exact
      mono_f := (mono_complexMap'_iff s t _).2 h.mono_f
      epi_g := (epi_complexMap'_iff t u _).2 h.epi_g
    }

end P3.Paired.Pair

end BSD

end
end OAI.NumberTheory.BirchSwinnertonDyer
