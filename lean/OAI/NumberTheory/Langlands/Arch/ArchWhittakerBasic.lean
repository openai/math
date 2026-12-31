module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker

/-!
# Archimedean Whittaker functionals

Definitions for Hilbert representations of GL over an archimedean local field.
We use the Fréchet space of smooth vectors as domain; no irreducibility or
unitarity assumed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsMatrixLie (MGL n K)]
  (ψ : AddCharacter K) (π : HilbRep (MGL n K))

/-- Continuous Whittaker functionals on the smooth vectors. -/
def wh : Submodule ℂ (π.Smooth →L[ℂ] ℂ) where
  carrier := { T | ∀ (u : unip n K) (v : π.Smooth),
    T (π.sρ u.1 v) = ψ.whit u * T v }
  add_mem' {S T} hS hT u v := by rw [add_apply, hS, hT, ← mul_add]; rfl
  zero_mem' _ _ := (mul_zero _).symm
  smul_mem' c T hT u v := by
    rw [smul_apply, hT, smul_eq_mul, mul_left_comm]
    rfl

lemma mem_wh {T : π.Smooth →L[ℂ] ℂ} :
    T ∈ wh ψ π ↔ ∀ (u : unip n K) (v : π.Smooth), T (π.sρ u.1 v) = ψ.whit u * T v :=
  Iff.rfl


/-- At most one Whittaker functional up to scaling. -/
def WhUnique : Prop :=
  ∀ ψ : AddCharacter K, ψ ≠ 1 → ∀ T ∈ wh ψ π, T ≠ 0 →
    ∀ S ∈ wh ψ π, ∃ c : ℂ, S = c • T

/-- Having a nonzero Whittaker functional (for some nontrivial character). -/
def Generic : Prop :=
  ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ wh ψ π ≠ ⊥

section Coeff

variable {ψ π}

/-- Coefficient function attached to a functional and a smooth vector. -/
def coeff (T : π.Smooth →L[ℂ] ℂ) : π.Smooth →L[ℂ] (MGL n K → ℂ) :=
  ContinuousLinearMap.pi fun g => T.comp (π.sρ g)

variable (T : π.Smooth →L[ℂ] ℂ) (v : π.Smooth)

lemma coeff_apply (g : MGL n K) : coeff T v g = T (π.sρ g v) := rfl

@[simp]
lemma coeff_one : coeff T v 1 = T v := by rw [coeff_apply, map_one]; rfl

lemma coeff_mul (g h : MGL n K) : coeff T v (g * h) = coeff T (π.sρ h v) g := by
  rw [coeff_apply, map_mul]
  rfl

lemma coeff_smul (c : ℂ) : coeff (c • T) v = c • coeff T v := rfl

@[simp]
lemma coeff_zero : coeff 0 v = 0 := rfl

variable {T}

lemma isWhittaker_coeff (hT : T ∈ wh ψ π) :
    ψ.IsWhittaker (coeff T v) := by
  intro u g
  rw [coeff_mul]
  exact hT u _

end Coeff

/-- Span of coefficient functions for Whittaker functionals. -/
def Whittaker : Submodule ℂ (MGL n K → ℂ) :=
  Submodule.span ℂ { W | ∃ T ∈ wh ψ π, ∃ v, W = coeff T v }

/-- Span of the analogous coefficients for K-finite vectors. -/
def KWhittaker : Submodule ℂ (MGL n K → ℂ) :=
  Submodule.span ℂ { W | ∃ T ∈ wh ψ π, ∃ v : π.Smooth,
    π.KFinite (maxK n K) v ∧ W = coeff T v }

variable {ψ π}

lemma coeff_mem {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ π) (v : π.Smooth) :
    coeff T v ∈ Whittaker ψ π :=
  Submodule.subset_span ⟨_, hT, v, rfl⟩

lemma coeff_mem_K {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ π) (v : π.Smooth)
    (hv : π.KFinite (maxK n K) v) : coeff T v ∈ KWhittaker ψ π :=
  Submodule.subset_span ⟨_, hT, v, hv, rfl⟩

lemma kWhittaker_le : KWhittaker ψ π ≤ Whittaker ψ π := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T, hT, v, -, rfl⟩
  exact coeff_mem hT v

lemma isWhittaker_of_mem {W : MGL n K → ℂ} (h : W ∈ Whittaker ψ π) : ψ.IsWhittaker W := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨T, hT, v, rfl⟩ := hw
    exact isWhittaker_coeff v hT
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _

lemma WhUnique.mem_iff (h : WhUnique π) (hψ : ψ ≠ 1) {T : π.Smooth →L[ℂ] ℂ}
    (hT : T ∈ wh ψ π) (ht : T ≠ 0) {W : MGL n K → ℂ} :
    W ∈ Whittaker ψ π ↔ ∃ v, W = coeff T v := by
  suffices Whittaker ψ π ≤ (coeff T).range from
    ⟨fun hW => (this hW).imp fun _ => Eq.symm, by rintro ⟨v,rfl⟩; exact coeff_mem hT v⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨S, hS, v, rfl⟩
  obtain ⟨c,rfl⟩ := h ψ hψ _ hT ht S hS
  exact ⟨c • v, (map_smul ..).trans (coeff_smul ..).symm⟩

lemma whittaker_eq_bot_iff : Whittaker ψ π = ⊥ ↔ wh ψ π = ⊥ := by
  constructor
  · intro h
    refine eq_bot_iff.mpr fun T hT => ?_
    rw [Submodule.mem_bot]
    refine ContinuousLinearMap.ext fun v => ?_
    have hw := coeff_mem hT v
    rw [h, Submodule.mem_bot] at hw
    rw [← coeff_one, hw]; rfl
  · intro h
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨T, hT, v, rfl⟩
    rw [h, Submodule.mem_bot] at hT
    rw [hT, coeff_zero]
    exact Submodule.zero_mem _

end OAI.NumberTheory.Langlands.Arch
