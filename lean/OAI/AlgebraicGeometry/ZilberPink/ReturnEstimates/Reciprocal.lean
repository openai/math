module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericDegree
import all OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.ResidueDegree
import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Reciprocal changes of coordinates

Degree compatible with Möbius inversion after localization at poles.
see especially PeriodBounds.EtalePackets and Mathlib's
fraction-field and adjoin algebra API.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence.PeriodBounds ReturnBounds
open Function

def Flip {ι R : Type} [CommRing R] (c d x y : ι → R) : Prop :=
  ∀ i, (x i - c i) * (y i - d i) = 1

namespace Flip

variable {ι : Type}

section
variable {R S : Type} [CommRing R] [CommRing S] {c d x y z : ι → R}

lemma symm (h : Flip c d x y) : Flip d c y x :=
  fun i => by rw [mul_comm]; exact h i

lemma map (h : Flip c d x y) (f : R →+* S) :
    Flip (f ∘ c) (f ∘ d) (f ∘ x) (f ∘ y) :=
  fun i => by simpa using congrArg f (h i)

lemma unique (h : Flip c d x y) (g : Flip c d x z) : y = z :=
  funext fun i => sub_left_inj.mp (left_inv_eq_right_inv (h.symm i) (g i))

lemma unit (h : Flip c d x y) (i) : IsUnit (x i - c i) :=
  ⟨⟨_,_,h i,h.symm i⟩,rfl⟩

end

section
variable {L : Type} [Field L] {c d x y : ι → L}

lemma formula (h : Flip c d x y) (i) : y i = (x i - c i)⁻¹ + d i :=
  sub_eq_iff_eq_add.mp (eq_inv_of_mul_eq_one_right (h i))

end

open IntermediateField MvPolynomial
open scoped nonZeroDivisors

variable {E L T : Type} [Field E] [Field L] [CommRing T]
    [Algebra E T] [Algebra E L]

private lemma adjoin_le {c d : ι → E} {x y : ι → L}
    (h : Flip (algebraMap E L ∘ c) (algebraMap E L ∘ d) x y) :
    adjoin E (Set.range y) ≤ adjoin E (Set.range x) := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [h.formula i]
  let K := adjoin E (Set.range x)
  exact K.add_mem (K.inv_mem (K.sub_mem (subset_adjoin _ _ (Set.mem_range_self i))
    (K.algebraMap_mem _))) (K.algebraMap_mem _)

/-- Generic degree in the fraction field. -/
private lemma field_eq (L : Type) [Field L] [Algebra E L]
    [Algebra T L] [IsScalarTower E T L] [IsFractionRing T L]
    (x : ι → T) (h : AlgebraicIndependent E (algebraMap T L ∘ x)) :
    sheetDegree E x =
      Module.finrank (adjoin E (Set.range (algebraMap T L ∘ x))) L := by
  let y := algebraMap T L ∘ x
  let K := adjoin E (Set.range y)
  let R := MvPolynomial ι E
  let f : R →ₐ[E] K := (aeval y).codRestrict K.toSubalgebra fun p =>
    algebra_adjoin_le_adjoin _ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p,rfl⟩)
  let : Algebra R K := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun _ _ e => h (congrArg (Subtype.val (p := fun x => x ∈ K)) e)
  have : IsFractionRing R K := by
    apply IsFractionRing.of_field
    rintro ⟨z,hz⟩
    obtain ⟨r,hr,s,hs,e⟩ := mem_adjoin_iff_div.mp hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p,rfl⟩ := hr
    obtain ⟨q,rfl⟩ := hs
    exact ⟨p,q,Subtype.ext e⟩
  let : Algebra R T := (aeval (R := E) x).toAlgebra
  exact (EtalePackets.fraction_degree R T K L (RingHom.ext fun p =>
    (comp_aeval_apply x (IsScalarTower.toAlgHom E T L) p).symm)).symm

private lemma same [Finite ι] {S : Type} [CommRing S] [IsDomain S]
    [Algebra E S]
    [Algebra T L] [IsScalarTower E T L] [IsFractionRing T L]
    [Algebra S L] [IsScalarTower E S L] [IsFractionRing S L]
    {x : ι → T} {y : ι → S} {c d : ι → E}
    (h : Flip (algebraMap E L ∘ c) (algebraMap E L ∘ d)
      (algebraMap T L ∘ x) (algebraMap S L ∘ y))
    (hx : 0 < sheetDegree E x) :
    sheetDegree E x = sheetDegree E y := by
  have a : AlgebraicIndependent E x := injective_sheetDegree hx
  have b : AlgebraicIndependent E (algebraMap T L ∘ x) :=
    a.map' (f := IsScalarTower.toAlgHom E T L) (IsFractionRing.injective T L)
  have e := h.adjoin_le.antisymm h.symm.adjoin_le
  have g : AlgebraicIndependent E (algebraMap S L ∘ y) :=
    ai_of_le_trdeg (by rw [e,trdeg_adjoin_of_ai b])
  rw [field_eq L x b, field_eq L y g, e]

lemma same_localized [IsDomain T] [Finite ι] {S : Type} [CommRing S] [IsDomain S]
    [Algebra E S] [Algebra T S] [IsScalarTower E T S]
    (M : Submonoid T) [IsLocalization M S] (le : M ≤ T⁰)
    {x : ι → T} {y : ι → S} {c d : ι → E}
    (h : Flip (algebraMap E S ∘ c) (algebraMap E S ∘ d)
      (algebraMap T S ∘ x) y)
    (hx : 0 < sheetDegree E x) :
    sheetDegree E x = sheetDegree E y := by
  let F := FractionRing T
  let f : S →ₐ[T] F := Localization.mapToFractionRing F M S le
  let : Algebra S F := f.toAlgebra
  have : IsScalarTower T S F := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have : IsScalarTower E S F := .of_algebraMap_eq (fun x => ((f.restrictScalars E).commutes x).symm)
  have := IsFractionRing.isFractionRing_of_isLocalization M S F le
  refine same (c:=c) (d:=d) (L:=F) ?_ hx
  rw [IsScalarTower.algebraMap_eq E S F,IsScalarTower.algebraMap_eq T S F]
  exact h.map (algebraMap S F)

end Flip
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
