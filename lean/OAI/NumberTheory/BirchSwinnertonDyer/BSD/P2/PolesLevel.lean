module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Algebra.AlgebraicCard


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

-- Useful for definitional equality involving ℚ-algebra structures.
abbrev Qbar := AlgebraicClosure ℚ
abbrev GQ := GalAbs ℚ

open NumberField

/-- A totally imaginary finite Galois level. We identify the algebraic numbers
via the fixed embedding of `Qbar` into ℂ. -/
structure Level where
  field : FiniteGaloisIntermediateField ℚ Qbar
  isTotallyComplex : IsTotallyComplex field

namespace Level

abbrev toIntermediateField (F : Level) : IntermediateField ℚ Qbar :=
  F.field.toIntermediateField

instance : CoeSort Level Type := ⟨fun F => F.field⟩

instance (F : Level) : IsTotallyComplex F := F.isTotallyComplex

abbrev G (F : Level) := Gal(F/ℚ)

instance (F : Level) : IsGalois ℚ F := F.field.isGalois
instance (F : Level) : NumberField F := NumberField.of_module_finite ℚ _

/-- Restriction of Galois labels from the absolute group. -/
def res (F : Level) : GQ →* F.G := AlgEquiv.restrictNormalHom F

lemma surjective_res (F : Level) : Function.Surjective F.res :=
  AlgEquiv.restrictNormalHom_surjective Qbar

@[ext] lemma ext {F L : Level} (h : F.field = L.field) : F = L := by
  cases F; cases L; cases h; rfl

lemma field_injective : Function.Injective field := fun _ _ => ext

instance : PartialOrder Level := PartialOrder.lift field field_injective

instance : Max Level where
  max F L :=
    { field := F.field ⊔ L.field
      isTotallyComplex := by
        let : Algebra F (F.field ⊔ L.field : FiniteGaloisIntermediateField ℚ Qbar) :=
          (IntermediateField.inclusion le_sup_left).toAlgebra
        exact isTotallyComplex_of_algebra F _ }

instance : SemilatticeSup Level :=
  field_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

lemma le_iff {F L : Level} : F ≤ L ↔ F.toIntermediateField ≤ L.toIntermediateField :=
  Iff.rfl

@[simp] lemma field_sup (F L : Level) : (F ⊔ L).field = F.field ⊔ L.field := rfl

variable {F L M : Level}

def incl (h : F ≤ L) : F →ₐ[ℚ] L := IntermediateField.inclusion h

def restr (h : F ≤ L) : L.G →* F.G :=
  letI : Algebra F L := (incl h).toAlgebra
  AlgEquiv.restrictNormalHom F

@[simp, norm_cast] lemma coe_incl (h : F ≤ L) (x : F) :
    (incl h x : Qbar) = x := rfl

lemma continuous_res (F : Level) : Continuous F.res :=
  InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField

@[simp] lemma coe_res (g : GQ) (x : F) : (F.res g x : Qbar) = g x :=
  AlgEquiv.restrictNormalHom_apply F.toIntermediateField g x

lemma incl_restr (h : F ≤ L) (g : L.G) (x : F) : incl h ((restr h g) x) = g (incl h x) := by
  let : Algebra F L := (incl h).toAlgebra
  exact AlgEquiv.restrictNormal_commutes g F x

lemma coe_restr (h : F ≤ L) (g : L.G) (x : F) :
    ((restr h g) x : Qbar) = (g (incl h x) : Qbar) := by
  rw [← incl_restr]; rfl

@[simp] lemma restr_res (h : F ≤ L) (g : GQ) : restr h (L.res g) = F.res g := by
  ext x; rw [coe_restr, coe_res, coe_res, coe_incl]

lemma surjective_restr (h : F ≤ L) : Function.Surjective (restr h) := by
  rintro x
  obtain ⟨g, rfl⟩ := surjective_res F x
  exact ⟨_, restr_res h g⟩

@[simp] lemma restr_rfl (h : F ≤ F) (x : F.G) : restr h x = x := by
  obtain ⟨g, rfl⟩ := surjective_res F x; rw [restr_res]

@[simp] lemma restr_trans (h : F ≤ L) (k : L ≤ M) (x : M.G) :
    restr h (restr k x) = restr (h.trans k) x := by
  obtain ⟨g, rfl⟩ := surjective_res M x; simp

/-- Every algebraic number enters a totally imaginary Galois level. -/
lemma exists_mem (x : Qbar) : ∃ F : Level, x ∈ F.toIntermediateField := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  let L := FiniteGaloisIntermediateField.adjoin ℚ ({x, i} : Set Qbar)
  have hin := FiniteGaloisIntermediateField.subset_adjoin ℚ ({x, i} : Set Qbar)
  have h : IsTotallyComplex L := by
    let j : L := ⟨i, hin (by simp)⟩
    have hj : j ^ 2 = -1 := Subtype.ext hi
    constructor
    intro w
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw
    let f := InfinitePlace.embedding_of_isReal hw
    have hx : f j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
    exact not_le.mpr (by norm_num : (-1 : ℝ) < 0) (hx ▸ sq_nonneg (f j))
  exact ⟨⟨L, h⟩, hin (by simp)⟩

instance : Nonempty Level := (exists_mem 0).nonempty

end Level

-- Use the Krull topology also to specify measurable sets.
instance (k K : Type*) [Field k] [Field K] [Algebra k K] :
    MeasurableSpace Gal(K/k) := borel _
instance (k K : Type*) [Field k] [Field K] [Algebra k K] :
    BorelSpace Gal(K/k) := ⟨rfl⟩

instance : Countable Qbar := Set.countable_univ_iff.mp <|
  (Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x

/-- The countably many restrictions (choose one level for each algebraic
number) separate `GQ`; in particular its topology is second countable. -/
instance : SecondCountableTopology GQ := by
  choose F hF using Level.exists_mem
  let f (g : GQ) (x : Qbar) : (F x).G := (F x).res g
  have hc : Continuous f := continuous_pi fun x => (F x).continuous_res
  have hj : Function.Injective f := by
    intro g h he
    ext x
    let y : F x := ⟨x, hF x⟩
    have hres : (F x).res g = (F x).res h := congrFun he x
    exact (Level.coe_res g y).symm.trans (by rw [hres, Level.coe_res])
  exact (hc.isClosedEmbedding hj).isEmbedding.secondCountableTopology

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
