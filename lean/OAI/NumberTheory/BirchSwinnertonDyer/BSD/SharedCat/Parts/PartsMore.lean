module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES

/-!
# More on sparse decompositions

Given decompositions at source and target of a map, to check property componentwise
it suffices to commute with all projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

open _root_.CategoryTheory CategoryTheory Limits

section
variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} {X Y : I → C} {A B : C}
  (p : Parts X A) (q : Parts Y B)

instance (i : I) : IsSplitMono (p.ι i) :=
  ⟨⟨⟨_, p.ι_π i⟩⟩⟩

instance (i : I) : IsSplitEpi (p.π i) :=
  ⟨⟨⟨_, p.ι_π i⟩⟩⟩

open scoped Classical in
/-- Parts for a finite product, choosing decidable equality internally. -/
def pi (X : I → C) [Finite I] [HasProduct X] : Parts X (∏ᶜ X) :=
  product .finite

@[simp] lemma pi_π [Finite I] [HasProduct X] (i) : (pi X).π i = Pi.π X i := rfl

lemma pi_ι [Finite I] [HasProduct X] [DecidableEq I] (i) :
    (pi X).ι i = Pi.ι X i := by
  apply (pi X).π_ext
  intro j
  by_cases h : i = j
  · subst j; rw [(pi X).ι_π, pi_π]; simp
  · rw [(pi X).ι_π_ne h, pi_π, Pi.ι_π]
    simp [h]

variable (u : A ⟶ B) (f : ∀ i, X i ⟶ Y i)

lemma comm_ι_iff_comm_π :
    (∀ i, p.ι i ≫ u = f i ≫ q.ι i) ↔ (∀ i, u ≫ q.π i = p.π i ≫ f i) := by
  constructor
  · intro h i
    rw [p.eq_diag_of_ι q f h, p.diag_π]
  · intro h i
    rw [p.eq_diag_of_π q f h, p.ι_diag]

lemma mono_iff_of_π (h : ∀ i, u ≫ q.π i = p.π i ≫ f i) :
    Mono u ↔ ∀ i, Mono (f i) := by
  constructor
  · intro _ i
    exact mono_of_mono_fac ((p.comm_ι_iff_comm_π q u f).mpr h i).symm
  · rw [p.eq_diag_of_π q f h]
    exact p.diag_mono q f

lemma epi_iff_of_π (h : ∀ i, u ≫ q.π i = p.π i ≫ f i) :
    Epi u ↔ ∀ i, Epi (f i) := by
  constructor
  · intro _ i
    exact epi_of_epi_fac (h i).symm
  · rw [p.eq_diag_of_π q f h]
    exact p.diag_epi q f

lemma isIso_iff_of_π (h : ∀ i, u ≫ q.π i = p.π i ≫ f i) :
    IsIso u ↔ ∀ i, IsIso (f i) := by
  constructor
  · intro _ i
    refine ⟨q.ι i ≫ inv u ≫ p.π i, ?_, ?_⟩
    · rw [← Category.assoc, ← (p.comm_ι_iff_comm_π q u f).mpr h i, Category.assoc,
        IsIso.hom_inv_id_assoc, p.ι_π]
    · rw [Category.assoc, Category.assoc, ← h, IsIso.inv_hom_id_assoc, q.ι_π]
  · intro _
    exact p.isIso_diag q (fun i => asIso (f i)) ((p.comm_ι_iff_comm_π q u f).mpr h)

end

variable {C : Type*} [Category* C] [Abelian C] {I : Type*}

section
variable {X Y Z : I → C} {A B D : C}
  (p : Parts X A) (q : Parts Y B) (r : Parts Z D)

lemma isSES_of_π (u : A ⟶ B) (v : B ⟶ D)
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (h : ∀ i, u ≫ q.π i = p.π i ≫ f i) (k : ∀ i, v ≫ r.π i = q.π i ≫ g i)
    (hu : ∀ i, IsSES (f i) (g i)) : IsSES u v := by
  rw [p.eq_diag_of_π q f h, q.eq_diag_of_π r g k]
  exact p.diag_isSES q r f g hu

lemma isSES_piMap [Finite I]
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (h : ∀ i, IsSES (f i) (g i)) :
    IsSES (Limits.Pi.map f) (Limits.Pi.map g) := by
  classical
  exact (product .finite).isSES_of_π (product .finite) (product .finite)
    _ _ f g (Limits.Pi.map_π _) (Limits.Pi.map_π _) h

end

variable {X : I → CochainComplex C ℤ} {A : CochainComplex C ℤ}
open _root_.HomologicalComplex HomologicalComplex

def homology (p : Parts X A) (n : ℤ) :
    Parts (fun i => (X i).homology n) (A.homology n) :=
  p.map (homologyFunctor _ _ _)

@[simp] lemma homology_ι (p : Parts X A) (n : ℤ) (i : I) :
    (p.homology n).ι i = homologyMap (p.ι i) n := rfl

@[simp] lemma homology_π (p : Parts X A) (n : ℤ) (i : I) :
    (p.homology n).π i = homologyMap (p.π i) n := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
