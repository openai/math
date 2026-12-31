module

public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.GaloisBasic
import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
# Dominating an arch place from a real place
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.NumberField InfinitePlace

variable {F : Type} [Field F] [NumberField F]

def HasRealSource (w : InfinitePlace F) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : NumberField R) (g : R →+* F),
    (w.comap g).IsReal ∧ ∀ w' : InfinitePlace F, w'.comap g = w.comap g → w' = w

lemma realSource [IsGalois ℚ F] {w : InfinitePlace F} (hw : w.IsComplex) :
    HasRealSource w := by
  let H := MulAction.stabilizer Gal(F/ℚ) w
  have c : Nat.card H = 2 := isRamified_iff_card_stabilizer_eq_two.mp
    (isRamified_iff.mpr ⟨hw, isReal_iff.mpr (Subsingleton.elim _ _)⟩)
  let L := IntermediateField.fixedField H
  have := IsGalois.tower_top_of_isGalois ℚ L F
  have e : L.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
  have hh (s : Gal(F/L)) : s • w = w := by
    obtain ⟨τ,rfl⟩ := L.fixingSubgroupEquiv.surjective s
    have : τ.val ∈ H := e ▸ τ.property
    exact this
  have ht : MulAction.stabilizer Gal(F/L) w = ⊤ :=
    top_unique fun s _ => hh s
  refine ⟨L,_,inferInstance,algebraMap L F, ?_, ?_⟩
  · have : w.IsRamified L := by
      rw [isRamified_iff_card_stabilizer_eq_two,ht, Subgroup.card_top,
        ← Nat.card_congr L.fixingSubgroupEquiv.toEquiv,e,c]
    exact (isRamified_iff.mp this).2
  · intro u h
    obtain ⟨s,rfl⟩ := exists_smul_eq_of_comap_eq h.symm
    exact hh s

attribute [local instance high] IntermediateField.algebra' in
lemma dominate (v : InfinitePlace F) (hv : v.IsComplex) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : F →+* E) (w : InfinitePlace E),
      w.comap f = v ∧ w.IsComplex ∧ HasRealSource w := by
  let i : F →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  have : Nonempty (F →ₐ[ℚ] AlgClosure ℚ) := ⟨i⟩
  let E := IntermediateField.normalClosure ℚ F (AlgClosure ℚ)
  have : FiniteDimensional ℚ E := normalClosure.is_finiteDimensional ..
  have : NumberField E := {}
  have gal : IsGalois ℚ E := IsGalois.normalClosure ..
  let j : F →ₐ[ℚ] E := i.codRestrict _ (fun x => i.fieldRange_le_normalClosure ⟨x,rfl⟩)
  let := j.toRingHom.toAlgebra
  obtain ⟨w,hw⟩ := comap_surjective (K := E) v
  dsimp only at hw
  have hc := IsComplex.of_comap (algebraMap F E) (w := w) (hw ▸ hv)
  exact ⟨E,_,inferInstance,_,w,hw,hc,@realSource E _ _ gal w hc⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
