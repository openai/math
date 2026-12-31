module

public import OAI.NumberTheory.Langlands.FRep.SemisimpleGalois
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Simplicity and semisimplicity under scalar extension

Simplicity over an algebraically closed field is preserved by density.
This also completes the proof for semisimplicity over a perfect field:
extend first through an algebraic closure of the base field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

variable {k l : Type} {G : Type*} [Field k] [Field l] [Group G]
  {X : FRep k G}

variable (l) in
theorem IsSubquotient.baseChange [Algebra k l] {Y} (h : X.IsSubquotient Y) :
    (X.baseChange l).IsSubquotient (Y.baseChange l) :=
  h.map_of_exact (fun X => X.baseChange l) (SES.baseChange l)

theorem IsSubquotient.map (σ : k →+* l) {Y} (h : X.IsSubquotient Y) :
    (X.map σ).IsSubquotient (Y.map σ) :=
  h.map_of_exact (fun X => X.map σ) (SES.map σ)

section Simple

theorem Simple.of_baseChange [Algebra k l] (h : (X.baseChange l).Simple) : X.Simple := by
  refine X.simple_iff_ses.mpr ⟨by simpa using h.dim_pos, fun _ _ e => ?_⟩
  simpa using h.ses (e.baseChange l)

theorem Simple.of_map {σ : k →+* l} (h : (X.map σ).Simple) : X.Simple :=
  letI := σ.toAlgebra
  Simple.of_baseChange (l := l) h

variable (l) in
theorem span_range_baseChange [Algebra k l] (h : Submodule.span k (Set.range X.ρ) = ⊤) :
    Submodule.span l (Set.range (X.baseChange l).ρ) = ⊤ := by
  let S := Submodule.span l (Set.range (X.baseChange l).ρ)
  apply top_unique
  intro f htop
  clear htop
  obtain ⟨f, rfl⟩ := (LinearBC.homEquiv k l X X).surjective f
  induction f with
  | add _ _ ih jh => rw [map_add]; exact S.add_mem ih jh
  | tmul c f =>
    rw [LinearBC.homEquiv_tmul]
    apply S.smul_mem
    have hf : f ∈ Submodule.span k (Set.range X.ρ) := by rw [h]; trivial
    induction hf using Submodule.span_induction with
    | mem _ hf => obtain ⟨g, rfl⟩ := hf; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => rw [LinearMap.baseChange_zero]; exact S.zero_mem
    | add _ _ _ _ ih jh => rw [LinearMap.baseChange_add]; exact S.add_mem ih jh
    | smul r _ _ ih =>
      rw [LinearMap.baseChange_smul, ← algebraMap_smul l r]
      exact S.smul_mem _ ih

variable [IsAlgClosed k]

variable (l) in
theorem Simple.baseChange [Algebra k l] (h : X.Simple) : (X.baseChange l).Simple :=
  simple_of_span_range (by simpa using h.dim_pos) (span_range_baseChange l h.span_range)

theorem Simple.map (σ : k →+* l) (h : X.Simple) : (X.map σ).Simple :=
  letI := σ.toAlgebra
  h.baseChange l

variable (X)

variable (l) in
theorem simple_baseChange_iff [Algebra k l] : (X.baseChange l).Simple ↔ X.Simple :=
  ⟨Simple.of_baseChange, Simple.baseChange l⟩

theorem simple_map_iff (σ : k →+* l) : (X.map σ).Simple ↔ X.Simple :=
  ⟨Simple.of_map, Simple.map σ⟩

end Simple

variable [PerfectField k]

private theorem semisimple_baseChange_closed [Algebra k l] [IsAlgClosed l]
    (h : X.Semisimple) : (X.baseChange l).Semisimple := by
  have : IsGalois k (AlgebraicClosure k) := ⟨⟩
  have hs := h.baseChange_galois (AlgebraicClosure k)
  let j : AlgebraicClosure k →ₐ[k] l := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) l :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  exact (X.baseChange_baseChange (AlgebraicClosure k) l).semisimple.mp
    (hs.baseChange_of_simple l (fun _ h => (h.baseChange l).semisimple))

theorem Semisimple.map (σ : k →+* l) (h : X.Semisimple) : (X.map σ).Semisimple := by
  apply Semisimple.of_map (σ := algebraMap l (AlgebraicClosure l))
  apply (map_map ..).semisimple.mpr
  let := ((algebraMap l (AlgebraicClosure l)).comp σ).toAlgebra
  exact semisimple_baseChange_closed (l := AlgebraicClosure l) h

variable (l) in
theorem Semisimple.baseChange [Algebra k l] (h : X.Semisimple) : (X.baseChange l).Semisimple :=
  X.map_algebraMap l ▸ h.map (algebraMap k l)

variable (X)

variable (l) in
theorem semisimple_baseChange_iff [Algebra k l] : (X.baseChange l).Semisimple ↔ X.Semisimple :=
  ⟨Semisimple.of_baseChange, Semisimple.baseChange l⟩

theorem semisimple_map_iff (σ : k →+* l) : (X.map σ).Semisimple ↔ X.Semisimple :=
  ⟨Semisimple.of_map, Semisimple.map σ⟩

end OAI.NumberTheory.Langlands.FRep
