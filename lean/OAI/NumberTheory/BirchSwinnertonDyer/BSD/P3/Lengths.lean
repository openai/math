module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialPro
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
import OAI.NumberTheory.BirchSwinnertonDyer.Constants

/-!
# Finite length through all layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
namespace BSD.P3

namespace Formal

open Raw

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian B] [Abelian C]
    (F : A ⥤ B) (G : B ⥤ C) [G.Full] [G.Faithful]
    [G.Additive] [PreservesFiniteColimits G]

lemma compose_closed [F.essImage.IsClosedUnderExtensions] [G.essImage.IsClosedUnderExtensions] :
    (F ⋙ G).essImage.IsClosedUnderExtensions := by
  constructor
  rintro S h ⟨X,⟨i⟩⟩ ⟨Z,⟨j⟩⟩
  change G.obj (F.obj X) ≅ _ at i
  change G.obj (F.obj Z) ≅ _ at j
  obtain ⟨Y,⟨e⟩⟩ := G.essImage.prop_X₂_of_shortExact h ⟨_,⟨i⟩⟩ ⟨_,⟨j⟩⟩
  let f : F.obj X ⟶ Y := G.preimage (i.hom ≫ S.f ≫ e.inv)
  have hf : G.map f = i.hom ≫ S.f ≫ e.inv := G.map_preimage _
  have : Mono f := G.mono_of_mono_map (by have := h.mono_f; rw [hf]; infer_instance)

  let o : G.obj (cokernel f) ≅ S.X₃ :=
    PreservesCokernel.iso G f ≪≫
      cokernel.mapIso _ _ i e (by simp [hf]) ≪≫
        (cokernelIsCokernel _).coconePointUniqueUpToIso h.gIsCokernel
  let d : F.obj Z ≅ cokernel f := G.preimageIso (j ≪≫ o.symm)
  obtain ⟨Y',⟨e'⟩⟩ := F.essImage.prop_X₂_of_shortExact (.mk (ShortComplex.exact_cokernel f))
    ⟨_,⟨.refl _⟩⟩ ⟨_,⟨d⟩⟩
  exact ⟨Y',⟨G.mapIso e' ≪≫ e⟩⟩

end

variable (C : P4.Context)

abbrev guests : Curr C ⥤ PIP C := incl C ⋙ Pro.const

lemma guests_closed : (guests C).essImage.IsClosedUnderExtensions := by
  have : (incl C).essImage.IsClosedUnderExtensions := compose_closed ..
  exact compose_closed ..

namespace Lengths

/-- Finite here means finite entropy and constant through all layers. -/
scoped instance : PartialLength (PIP C) :=
  have := guests_closed C
  PartialLength.push (guests C)

end Lengths

open scoped Lengths

variable {C}

lemma guest_length (X : Curr C) : plen ((guests C).obj X) = elen X :=
  PartialLength.pushVal_iso (guests C) (.refl _)

lemma admits_iff_guest (X : PIP C) :
    AdmitsLen X ↔ (guests C).essImage X := Iff.rfl

def guestIso (X : Curr C) :
    (castOut C).obj (Pro.const.obj X) ≅ (guests C).obj X :=
  Pro.mapConstIso (incl C) X

lemma cast_length (X : Book C) :
    plen ((castOut C).obj X) = plen X := by
  by_cases h : AdmitsLen X
  · obtain ⟨Y,⟨e⟩⟩ := (admitsLen_iff_const X).mp h
    rw [← plen_iso ((castOut C).mapIso e), plen_iso (guestIso Y),
        guest_length, ← plen_iso e, plen_const]
  rw [plen_of_not_admitsLen h, plen_of_not_admitsLen]
  intro k
  obtain ⟨Y,⟨e⟩⟩ := (admits_iff_guest _).mp k
  exact h ((admitsLen_const Y).iso ((castOut C).preimageIso (guestIso Y ≪≫ e)))

lemma cast_fin (X : Book C) :
    FinLen ((castOut C).obj X) ↔ FinLen X := by simp only [FinLen, cast_length]

lemma fin_comes (X : PIP C) (h : FinLen X) :
    ∃ Y, FinLen Y ∧ Nonempty ((castOut C).obj Y ≅ X) := by
  obtain ⟨Y,⟨e⟩⟩ := (admits_iff_guest _).mp h.admitsLen
  let f := guestIso Y ≪≫ e
  exact ⟨_, (cast_fin _).mp (h.iso f.symm), ⟨f⟩⟩

end Formal

namespace Replay

def finiteCategory (D : Type*) [Category* D] [Abelian D] [PartialLength D] :
    ObjectProperty D :=
  FinLen

variable {D : Type*} [Category* D] [Abelian D] [PartialLength D]

instance : (finiteCategory D).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ FinLen.iso h e⟩

instance : (finiteCategory D).ContainsZero :=
  ⟨⟨_,isZero_zero _,FinLen.zero⟩⟩

instance : (finiteCategory D).IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f,k,h,p⟩
  exact (FinLen.kernel f p.1 p.2).iso ((kernelIsKernel _).conePointUniqueUpToIso h)

instance : (finiteCategory D).IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f,k,h,p⟩
  exact (FinLen.cokernel f p.1 p.2).iso ((cokernelIsCokernel _).coconePointUniqueUpToIso h)

instance : (finiteCategory D).IsClosedUnderFiniteProducts :=
  (finiteCategory D).isClosedUnderFiniteProducts_of_biprod (fun _ _ ↦ FinLen.biprod)

example : Abelian (finiteCategory D).FullSubcategory := inferInstance
example : PreservesFiniteLimits (finiteCategory D).ι := inferInstance
example : PreservesFiniteColimits (finiteCategory D).ι := inferInstance

end Replay

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
