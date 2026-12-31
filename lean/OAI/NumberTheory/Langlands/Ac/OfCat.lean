module

public import OAI.NumberTheory.Langlands.CatExact
public import OAI.NumberTheory.Langlands.Freyd

/-!
# Bridge from Mathlib abelian categories

Given a small Mathlib abelian category `T`, bundle it as
`Ac.ofAbelian T` with an `Abel` instance. The category structure
is definitionally unchanged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ac

open CategoryTheory Limits

universe u

open ZeroObject in
def ofAdditive (T : Type u) [SmallCategory T] [Preadditive T]
    [HasZeroObject T] [HasBinaryBiproducts T] : Ac where
  Carrier := T
  Hom X Y := X ⟶ Y
  group _ _ := inferInstance
  id _ := 𝟙 _
  seq f g := f ≫ g
  id_seq := Category.id_comp
  seq_id := Category.comp_id
  seq_assoc := Category.assoc
  add_seq := Preadditive.add_comp _ _ _
  seq_add := Preadditive.comp_add _ _ _
  zero := 0
  id_zero := by simp
  plus X Y := X ⊞ Y
  fst := biprod.fst
  snd := biprod.snd
  inl := biprod.inl
  inr := biprod.inr
  inl_fst _ _ := biprod.inl_fst
  inl_snd _ _ := biprod.inl_snd
  inr_fst _ _ := biprod.inr_fst
  inr_snd _ _ := biprod.inr_snd
  total _ _ := biprod.total

/-- Bundle a Mathlib small abelian category. -/
def ofAbelian (T : Type u) [SmallCategory T] [Abelian T] : Ac :=
  ofAdditive T

namespace ofAbelian

variable {T : Type u} [SmallCategory T] [Abelian T] {X Y : T}

def obj (X : T) : ofAbelian T := X
def mor (f : X ⟶ Y) : Mor (obj X) (obj Y) := f

theorem short_kernel (p : X ⟶ Y) [Epi p] : ShortA (mor (kernel.ι p)) (mor p) :=
  have z : mor (kernel.ι p) ≫ₐ mor p = 0 := kernel.condition p
  shortA_iff_and.mpr
    ⟨.of_isLimit (z := z) (kernelIsKernel p),
     .of_isColimit (z := z) (by
      let h := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)
      exact h)⟩

theorem short_cokernel (i : X ⟶ Y) [Mono i] : ShortA (mor i) (mor (cokernel.π i)) :=
  have z : mor i ≫ₐ mor (cokernel.π i) = 0 := cokernel.condition i
  shortA_iff_and.mpr
    ⟨.of_isLimit (z := z) (by
      let h := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)
      exact h),
     .of_isColimit (z := z) (cokernelIsCokernel i)⟩

theorem isAbelian : (ofAbelian T).IsAbelian := by
  intro X Y f
  change T at X Y
  let g : X ⟶ Y := f
  exact ⟨_, _, _, _, _, _, _, image.fac g,
    short_kernel (factorThruImage g), short_cokernel (image.ι g)⟩

instance : Abel (ofAbelian T) := isAbelian.abel

theorem exact_iff (S : ShortComplex T) : S.Exact ↔ ExactA (mor S.f) (mor S.g) :=
  Ac.exact_iff (C := ofAbelian T) S

variable {U : Type*} [SmallCategory U] [Abelian U]

def af (F : T ⥤ U) [F.Additive] : AF (ofAbelian T) (ofAbelian U) :=
  @AF.ofCat _ _ F ‹F.Additive›

theorem exact_af (F : T ⥤ U) [F.Additive] :
    (af F).Exact ↔ PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  AF.exact_cat

end ofAbelian

end OAI.NumberTheory.Langlands.Ac
