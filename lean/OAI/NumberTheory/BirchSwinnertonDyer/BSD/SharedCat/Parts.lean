module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sparse biproducts

A decomposition of an object as a finite biproduct (orthogonal inclusions/projections
with total identity), allowing arbitrary indexing type. Preserved by any additive functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive

namespace BSD.SharedCat

variable {I J : Type*} {C D : Type*} [Category* C] [Preadditive C]
  [Category* D] [Preadditive D]

/-- Presentation of `A` as a biproduct of the family `X`, of which only finitely many
are nonzero. -/
structure Parts (X : I → C) (A : C) where
  ι : ∀ i, X i ⟶ A
  π : ∀ i, A ⟶ X i
  ι_π : ∀ i, ι i ≫ π i = 𝟙 (X i)
  ι_π_ne : ∀ {i j}, i ≠ j → ι i ≫ π j = 0
  sum_id : ∃ s : Finset I, ∑ i ∈ s, π i ≫ ι i = 𝟙 A

attribute [reassoc (attr := simp)] Parts.ι_π
attribute [reassoc] Parts.ι_π_ne

namespace Parts

variable {X : I → C} {A B : C} (p : Parts X A)

lemma ι_ext {f g : A ⟶ B} (h : ∀ i, p.ι i ≫ f = p.ι i ≫ g) : f = g := by
  obtain ⟨s,hs⟩ := p.sum_id
  rw [← id_comp f, ← id_comp g, ← hs]
  simp only [sum_comp,assoc,h]

lemma π_ext {f g : B ⟶ A} (h : ∀ i, f ≫ p.π i = g ≫ p.π i) : f = g := by
  obtain ⟨s,hs⟩ := p.sum_id
  rw [← comp_id f, ← comp_id g, ← hs]
  simp only [comp_sum,← assoc,h]

def support : Finset I := p.sum_id.choose

lemma total_support : ∑ i ∈ p.support, p.π i ≫ p.ι i = 𝟙 A :=
  p.sum_id.choose_spec

lemma isZero {i} (h : i ∉ p.support) : IsZero (X i) := by
  rw [IsZero.iff_id_eq_zero, ← p.ι_π, ← comp_id (p.ι i), ← p.total_support]
  rw [comp_sum, Finset.sum_eq_zero (fun j hj ↦ by
    rw [p.ι_π_ne_assoc (ne_of_mem_of_not_mem hj h).symm, zero_comp]), zero_comp]

def lift (f : ∀ i, B ⟶ X i) : B ⟶ A :=
  ∑ i ∈ p.support, f i ≫ p.ι i

def desc (f : ∀ i, X i ⟶ B) : A ⟶ B :=
  ∑ i ∈ p.support, p.π i ≫ f i

@[reassoc (attr := simp)]
lemma lift_π (f : ∀ i, B ⟶ X i) (i) : p.lift f ≫ p.π i = f i := by
  by_cases h : i ∈ p.support
  · rw [lift, sum_comp, Finset.sum_eq_single_of_mem i h (fun j _ h ↦ by
      rw [assoc,p.ι_π_ne h,comp_zero]), assoc, p.ι_π, comp_id]
  · exact (p.isZero h).eq_of_tgt ..

@[reassoc (attr := simp)]
lemma ι_desc (f : ∀ i, X i ⟶ B) (i) : p.ι i ≫ p.desc f = f i := by
  by_cases h : i ∈ p.support
  · rw [desc, comp_sum, Finset.sum_eq_single_of_mem i h (fun j _ h ↦ by
      rw [p.ι_π_ne_assoc h.symm,zero_comp]), p.ι_π_assoc]
  · exact (p.isZero h).eq_of_src ..

lemma total {s : Finset I} (hs : ∀ i, i ∉ s → IsZero (X i)) :
    ∑ i ∈ s, p.π i ≫ p.ι i = 𝟙 A := by
  apply p.ι_ext
  intro i
  by_cases h : i ∈ s
  · rw [comp_sum, Finset.sum_eq_single_of_mem i h (fun j _ h ↦ by
      rw [p.ι_π_ne_assoc h.symm, zero_comp]), p.ι_π_assoc, comp_id]
  · exact (hs i h).eq_of_src ..

include p in
lemma isZero_iff : IsZero A ↔ ∀ i, IsZero (X i) := by
  constructor
  · intro h i
    rw [IsZero.iff_id_eq_zero, ← p.ι_π, h.eq_of_tgt (p.ι i) 0, zero_comp]
  intro h
  rw [IsZero.iff_id_eq_zero]
  exact p.ι_ext (fun i ↦ (h i).eq_of_src ..)

variable {Y : I → C} (q : Parts Y B)

/-- Diagonal morphism. -/
def diag (f : ∀ i, X i ⟶ Y i) : A ⟶ B := p.desc fun i ↦ f i ≫ q.ι i

@[reassoc (attr := simp)]
lemma ι_diag (f : ∀ i, X i ⟶ Y i) (i) :
    p.ι i ≫ p.diag q f = f i ≫ q.ι i := p.ι_desc ..

@[reassoc]
lemma diag_π (f : ∀ i, X i ⟶ Y i) (i) :
    p.diag q f ≫ q.π i = p.π i ≫ f i := by
  apply p.ι_ext
  intro j
  by_cases h : j = i
  · subst j; simp
  rw [p.ι_diag_assoc, q.ι_π_ne h, p.ι_π_ne_assoc h, comp_zero, zero_comp]

@[simps]
def diagIso (e : ∀ i, X i ≅ Y i) : A ≅ B where
  hom := p.diag q fun i ↦ (e i).hom
  inv := q.diag p fun i ↦ (e i).inv
  hom_inv_id := p.ι_ext (by simp)
  inv_hom_id := q.ι_ext (by simp)

lemma isIso_diag (e : ∀ i, X i ≅ Y i) {f : A ⟶ B}
    (h : ∀ i, p.ι i ≫ f = (e i).hom ≫ q.ι i) : IsIso f := by
  have : f = (p.diagIso q e).hom := p.ι_ext (by simp [h])
  rw [this]
  infer_instance

@[simps]
def map (F : C ⥤ D) [F.Additive] : Parts (fun i ↦ F.obj (X i)) (F.obj A) where
  ι i := F.map (p.ι i)
  π i := F.map (p.π i)
  ι_π i := by rw [← F.map_comp, p.ι_π, F.map_id]
  ι_π_ne h := by rw [← F.map_comp, p.ι_π_ne h, F.map_zero]
  sum_id := ⟨p.support, by simp only [← F.map_comp, ← F.map_sum, p.total_support, F.map_id]⟩

@[simps]
def reindex (e : J ≃ I) : Parts (fun j ↦ X (e j)) A where
  ι j := p.ι (e j)
  π j := p.π (e j)
  ι_π j := p.ι_π _
  ι_π_ne h := p.ι_π_ne (e.injective.ne h)
  sum_id := by
    refine ⟨p.support.map e.symm.toEmbedding, ?_⟩
    rw [Finset.sum_map, ← p.total_support]
    exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun i ↦ p.π i ≫ p.ι i) (e.apply_symm_apply i))

@[simps]
def nest {J : I → Type*} {Z : (i : I) → J i → C} (d : ∀ i, Parts (Z i) (X i)) :
    Parts (fun ij : Σ i, J i ↦ Z ij.1 ij.2) A where
  ι ij := (d ij.1).ι ij.2 ≫ p.ι ij.1
  π ij := p.π ij.1 ≫ (d ij.1).π ij.2
  ι_π ij := by simp
  ι_π_ne := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases h' : i = i'
    · subst i'
      have : j ≠ j' := by rintro rfl; contradiction
      simp [(d i).ι_π_ne this]
    simp [p.ι_π_ne_assoc h']
  sum_id := by
    refine ⟨p.support.sigma (fun i ↦ (d i).support), ?_⟩
    rw [Finset.sum_sigma, ← p.total_support]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp only [← assoc, ← sum_comp]
    simp only [assoc, ← comp_sum, total_support, comp_id]

/-- Finite support of a family up to zero objects. -/
def Sparse (X : I → C) : Prop := ∃ s : Finset I, ∀ i, i ∉ s → IsZero (X i)

omit [Preadditive C] in
theorem Sparse.finite [Finite I] : Sparse X := by
  let := Fintype.ofFinite I
  exact ⟨Finset.univ, by simp⟩

set_option backward.isDefEq.respectTransparency false in
theorem Sparse.hasCoproduct (h : Sparse X) [HasFiniteBiproducts C] : HasCoproduct X := by
  classical
  obtain ⟨s, hs⟩ := h
  let Y (i : s) := X i
  let u (i : I) : X i ⟶ ∐ Y := if h : i ∈ s then Sigma.ι Y ⟨i,h⟩ else 0
  refine ⟨⟨⟨Cofan.mk _ u, Cofan.IsColimit.mk _ (fun t ↦ Sigma.desc (f := Y) (fun i ↦ t.inj i))
    (fun t i ↦ ?_) (fun t m h ↦ ?_)⟩⟩⟩
  · by_cases h : i ∈ s
    · simp [u,h]
    exact (hs i h).eq_of_src ..
  · refine Sigma.hom_ext (f := Y) m _ ?_
    intro i
    rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    simpa [u] using h i

/-- Parts via joint epimorphicity of the inclusions. -/
@[simps]
def ofEpi (u : ∀ i, X i ⟶ A) (v : ∀ i, A ⟶ X i)
    (uv : ∀ i, u i ≫ v i = 𝟙 (X i))
    (uv' : ∀ {i j}, i ≠ j → u i ≫ v j = 0) (h : Sparse X)
    (ext : ∀ f g : A ⟶ A, (∀ i, u i ≫ f = u i ≫ g) → f = g) :
    Parts X A where
  ι := u
  π := v
  ι_π := uv
  ι_π_ne := uv'
  sum_id := by
    obtain ⟨s, hs⟩ := h
    refine ⟨s, ext _ _ (fun i ↦ ?_)⟩
    by_cases hi : i ∈ s
    · rw [comp_sum, Finset.sum_eq_single_of_mem i hi (fun j _ h ↦ by
        rw [← assoc, uv' h.symm, zero_comp]), ← assoc, uv, id_comp, comp_id]
    exact (hs i hi).eq_of_src ..

@[simps!]
def coproduct [DecidableEq I] [HasCoproduct X] (h : Sparse X) : Parts X (∐ X) :=
  ofEpi (Sigma.ι X) (Sigma.π X)
    (by simp) (fun h ↦ by simp [Sigma.ι_π,h]) h Sigma.hom_ext

@[simps]
def ofMono (u : ∀ i, X i ⟶ A) (v : ∀ i, A ⟶ X i)
    (uv : ∀ i, u i ≫ v i = 𝟙 (X i))
    (uv' : ∀ {i j}, i ≠ j → u i ≫ v j = 0) (h : Sparse X)
    (ext : ∀ f g : A ⟶ A, (∀ i, f ≫ v i = g ≫ v i) → f = g) :
    Parts X A where
  ι := u
  π := v
  ι_π := uv
  ι_π_ne := uv'
  sum_id := by
    obtain ⟨s, hs⟩ := h
    refine ⟨s, ext _ _ (fun i ↦ ?_)⟩
    by_cases hi : i ∈ s
    · rw [sum_comp, Finset.sum_eq_single_of_mem i hi (fun j _ h ↦ by
        rw [assoc, uv' h, comp_zero]), assoc, uv, id_comp, comp_id]
    exact (hs i hi).eq_of_tgt ..

@[simps!]
def product [DecidableEq I] [HasProduct X] (h : Sparse X) : Parts X (∏ᶜ X) :=
  ofMono (Pi.ι X) (Pi.π X)
    (by simp) (fun h ↦ by simp [Pi.ι_π,h]) h Pi.hom_ext

end Parts
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
