module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Real Fredholm operators

Definitions and quasi-isomorphisms. We use the algebraic definition of Fredholmness; on Banach
spaces this implies closed range. All operators act between real normed spaces; no completeness
is needed for the algebraic API. We use Mathlib's quotient `F ⧸ L.range` directly for cokernels.
-/

noncomputable section

public section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap

open Module Function

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  (L : E →L[ℝ] F) (L' : E' →L[ℝ] F')
  (p : E →L[ℝ] E') (q : F →L[ℝ] F')

/-- A real bounded linear map is Fredholm if kernel and cokernel are finite dimensional. -/
@[expose] def IsFredholm : Prop :=
  FiniteDimensional ℝ L.ker ∧ FiniteDimensional ℝ (F ⧸ L.range)

/-- Fredholm index (meaningful if Fredholm). -/
@[expose] def index : ℤ :=
  finrank ℝ L.ker - finrank ℝ (F ⧸ L.range)

lemma IsFredholm.ker_finiteDimensional {L : E →L[ℝ] F} (h : IsFredholm L) :
    FiniteDimensional ℝ L.ker := h.1

lemma IsFredholm.cok_finiteDimensional {L : E →L[ℝ] F} (h : IsFredholm L) :
    FiniteDimensional ℝ (F ⧸ L.range) := h.2

/-- Restrict a domain map to kernels. Returns zero if not well-defined. -/
def kerMap : L.ker →L[ℝ] L'.ker := by
  classical
  exact if h : ∀ x ∈ L.ker, p x ∈ L'.ker then p.restrict h else 0

/-- Descend a codomain map to cokernels. Returns zero if not well-defined. -/
def cokMap : F ⧸ L.range →L[ℝ] F' ⧸ L'.range := by
  classical
  exact if h : L.range ≤ (L'.range.mkQL.comp q).ker then
    L.range.liftQL (L'.range.mkQL.comp q) h
  else 0

/-- The square from `L` to `L'` with maps `p` and `q` is a quasi-isomorphism. -/
structure IsQuasiIso : Prop where
  comm : ∀ x, L' (p x) = q (L x)
  ker_bijective : Bijective (kerMap L L' p)
  cok_bijective : Bijective (cokMap L L' q)

variable {L L' p q}

theorem kerMap_apply (h : ∀ x, L' (p x) = q (L x)) (x : L.ker) :
    (kerMap L L' p x).val = p x := by
  rw [kerMap, dite_eq_left]
  · rfl
  · intro y hy
    change L y = 0 at hy
    show L' (p y) = 0
    rw [h, hy, map_zero]

theorem cokMap_apply (h : ∀ x, L' (p x) = q (L x)) (y : F) :
    cokMap L L' q (L.range.mkQ y) = L'.range.mkQ (q y) := by
  rw [cokMap, dite_eq_left]
  · rfl
  · rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p x, h x⟩

theorem cokMap_mk (h : ∀ x, L' (p x) = q (L x)) (y : F) :
    cokMap L L' q (Submodule.Quotient.mk y) = Submodule.Quotient.mk (q y) :=
  cokMap_apply h y

variable (L L' p q)

/-- Canonical equivalence on kernels for a product. -/
@[expose] def kerProdEquiv : (L.ker × L'.ker) ≃ₗ[ℝ] (L.prodMap L').ker where
  toFun x := ⟨(x.1, x.2), Prod.ext x.1.property x.2.property⟩
  invFun y := (⟨y.val.1, congrArg Prod.fst y.property⟩, ⟨y.val.2, congrArg Prod.snd y.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem kerProdEquiv_apply_val (x : L.ker × L'.ker) :
    (kerProdEquiv L L' x).val = (x.1.val, x.2.val) := rfl

/-- Canonical equivalence on cokernels for a product. -/
def cokProdEquiv :
    ((F ⧸ L.range) × (F' ⧸ L'.range)) ≃ₗ[ℝ] ((F × F') ⧸ (L.prodMap L').range) :=
  let Q := L.range.mkQ.prodMap L'.range.mkQ
  let hs : Surjective Q := L.range.mkQ_surjective.prodMap L'.range.mkQ_surjective
  let h : (L.prodMap L').range = Q.ker := by
    unfold Q
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
    exact LinearMap.range_prodMap ..
  ((Submodule.quotEquivOfEq _ _ h).trans (Q.quotKerEquivOfSurjective hs)).symm

theorem cokProdEquiv_symm_mk (y : F × F') :
    (cokProdEquiv L L').symm (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk y.1, Submodule.Quotient.mk y.2) := by
  rfl

theorem cokProdEquiv_mk (y : F) (y' : F') :
    cokProdEquiv L L' (Submodule.Quotient.mk y, Submodule.Quotient.mk y') =
      Submodule.Quotient.mk (y, y') :=
  (cokProdEquiv L L').symm.injective <| by rw [LinearEquiv.symm_apply_apply, cokProdEquiv_symm_mk]

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (IsFredholm index kerMap cokMap IsQuasiIso kerMap_apply cokMap_apply cokMap_mk kerProdEquiv
    kerProdEquiv_apply_val cokProdEquiv cokProdEquiv_symm_mk cokProdEquiv_mk)

end ContinuousLinearMap

namespace ContinuousLinearMap.IsFredholm

export OAI.Analysis.Fredholm.IsFredholm
  (ker_finiteDimensional cok_finiteDimensional)

end ContinuousLinearMap.IsFredholm
