module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PIDDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-!
Finite free models. Coefficient change under duality.
-/

open Function

variable (A : DG) (K M : Type) (R : Type) [CommRing K] [AddCommGroup M] [CommRing R]
  [Module K A] [A.Linear K] [Module K M] [Module R M] [SMulCommClass K R M]

namespace dualOver

section
variable [Module.Finite K A]

def toAll : (A.dualOver K M) ≃ₗ[R] (A →ₗ[K] M) where
  toFun φ := φ.val
  invFun g := mk g (by
    have h := A.finite_vanish K
    refine ⟨h.toFinset, fun i hi x hx => ?_⟩
    have : A.Vanishes i := by simpa using hi
    rw [this hx, map_zero])
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toAll_apply (φ x) : toAll A K M R φ x = φ x := rfl
@[simp] theorem toAll_symm_apply (g x) : (toAll A K M R).symm g x = g x := rfl

def coords {ι : Type} (b : Module.Basis ι K A) : (A.dualOver K M) ≃ₗ[R] (ι → M) :=
  (toAll A K M R).trans (b.constr R).symm

@[simp] theorem coords_apply {ι : Type} (b : Module.Basis ι K A) (φ i) :
    coords A K M R b φ i = φ (b i) := rfl

variable [Module.Free K A] [Nontrivial K]

theorem finite [Finite M] : Finite (A.dualOver K M) :=
  Finite.of_equiv _ (coords A K M K (Module.finBasis K A)).symm.toEquiv

theorem finite_module [Module.Finite R M] : Module.Finite R (A.dualOver K M) :=
  Module.Finite.equiv (coords A K M R (Module.finBasis K A)).symm

theorem free_module [Module.Free R M] : Module.Free R (A.dualOver K M) :=
  Module.Free.of_equiv (coords A K M R (Module.finBasis K A)).symm

variable {R M} {S N : Type} [CommRing S] [AddCommGroup N]
  [Module K N] [Module S N] [SMulCommClass K S N]
  {σ : R →+* S}

theorem bc (u : M →ₗ[K] N) (hu : IsBC σ u) :
    (A.dualCoeffOver u).BC σ := by
  let I := Fin (Module.finrank K A)
  let b := Module.finBasis K A
  let e := coords A K M R b
  let f := coords A K N S b
  have h : IsBC σ (fun x : I → M => fun i => u (x i)) := IsBC.pi (fun _ => hu)
  refine h.transport ?_ ?_ e.symm.bijective f.symm.bijective ?_
  · exact IsSL.of_map e.symm.toLinearMap
  · exact IsSL.of_map f.symm.toLinearMap
  · intro x
    obtain ⟨φ,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact f.symm_apply_eq.mpr (funext fun _ => rfl)

end

def bidual : A.Hom ((A.dualOver K K).dualOver K K) :=
  Hom.mkZero {
    toFun x := mk (eval x) (by
      refine ⟨(A.supp x).image (-·), fun i hi φ hφ => ?_⟩
      rw [eval_apply, ← hφ.dual_part]
      have : A.part (-i) x = 0 := by
        by_contra h
        exact hi (Finset.mem_image.mpr ⟨-i,by simpa,neg_neg i⟩)
      rw [this,map_zero])
    map_zero' := ext fun φ => map_zero φ
    map_add' _ _ := ext fun φ => map_add φ _ _
  } (Graded.of_part fun _ x => ext fun φ =>
    show φ (A.part (- -_) x) = _ by rw [neg_neg]; rfl) (fun _ => ext fun _ => rfl)

@[simp] theorem bidual_apply (x φ) : bidual A K x φ = φ x := rfl

theorem bidual_linear : (bidual A K).Linear K := fun r x => ext fun φ => map_smul φ r x

theorem bidual_bijective [Module.Finite K A] [Module.Free K A] : Bijective (bidual A K) := by
  let e := toAll A K K K
  obtain ⟨hi,hs⟩ := Module.bijective_dual_eval K A
  constructor
  · intro x y h
    apply hi
    ext φ
    exact DFunLike.congr_fun h (e.symm φ)
  · intro ψ
    obtain ⟨x,hx⟩ := hs (ψ.val.comp e.symm.toLinearMap)
    refine ⟨x,ext fun φ => ?_⟩
    have h : φ x = ψ (e.symm (e φ)) := DFunLike.congr_fun hx (e φ)
    simpa using h

end dualOver

private theorem finiteH [IsNoetherianRing K] [Module.Finite K A] : Module.Finite K A.H := by
  have : Module.Finite K A.cycles.dg :=
    Module.Finite.of_injective (A.cycles.ι_linear K).map Subtype.val_injective
  exact Module.Finite.of_surjective (A.classMap_linear K).map A.surjective_classMap

theorem Hom.QI.free_iff {A B : DG} {K : Type} [CommRing K]
    [Module K A] [A.Linear K] [Module K B] [B.Linear K]
    {i : ℤ} {f : A.Hom B i} (q : f.QI) (hf : f.Linear K) :
    Module.Free K A.H ↔ Module.Free K B.H :=
  let e : A.H ≃ₗ[K] B.H := LinearEquiv.ofBijective hf.H.map q
  ⟨fun _ => Module.Free.of_equiv e, fun _ => Module.Free.of_equiv e.symm⟩

namespace dualOver

variable [IsDomain K] [IsPrincipalIdealRing K] [Module.Free K A]

theorem free_H [Module.Finite K A.H] [Module.Free K A.H] [Module.Free R M] :
    Module.Free R (A.dualOver K M).H := by
  have := free_module A.H K M R
  exact Module.Free.of_equiv
    (LinearEquiv.ofBijective (A.evalH_linear R K M).map (A.bijective_evalH K M)).symm

private theorem free_of_free_H [Module.Finite K A] [Module.Free K (A.dualOver K K).H] :
    Module.Free K A.H := by
  have := free_module A K K K
  have := finite_module A K K K
  have := finiteH (A.dualOver K K) K
  have q := (bidual A K).qi_of_bijective (bidual_bijective A K)
  exact (q.free_iff (bidual_linear A K)).mpr (free_H ..)

variable [Module.Finite K A.H]

/-- For a free DG over a PID with finite cohomology type, freeness of cohomology can be
tested on the dual. -/
theorem free_H_iff : Module.Free K (A.dualOver K K).H ↔ Module.Free K A.H := by
  refine ⟨fun h => ?_, fun _ => free_H ..⟩
  obtain ⟨B,_,_,_,_,f,hf⟩ := A.exists_finite_he K
  have e := hf.dualMapOver K K
  have := (e.qi.free_iff e.linear).mp h
  exact (hf.qi.free_iff hf.linear).mp (free_of_free_H B K)

theorem finite_H [Finite M] : Finite (A.dualOver K M).H := by
  obtain ⟨B,_,_,_,_,f,hf⟩ := A.exists_finite_he K
  have := finite B K M
  have : Finite (B.dualOver K M).cycles.dg := Finite.of_injective _ Subtype.val_injective
  have := Finite.of_surjective _ (B.dualOver K M).surjective_classMap
  exact Finite.of_injective _ (hf.dualMapOver K M).qi.1

theorem finite_H_module [IsNoetherianRing R] [Module.Finite R M] :
    Module.Finite R (A.dualOver K M).H := by
  obtain ⟨B,_,_,_,_,f,hf⟩ := A.exists_finite_he K
  have := finite_module B K M R
  have := finiteH (B.dualOver K M) R
  have h := hf.dualMapOver R M
  exact Module.Finite.of_injective h.linear.H.map h.qi.1

theorem finite_H_vanish :
    ∃ s : Finset ℤ, ∀ (N : Type) [AddCommGroup N] [Module K N] (i : ℤ), i ∉ s →
      (A.dualOver K N).H.Vanishes i := by
  obtain ⟨B,_,_,_,_,f,hf⟩ := A.exists_finite_he K
  refine ⟨(B.finite_vanish K).toFinset.image (-·), fun N _ _ i hi => ?_⟩
  have h : B.Vanishes (-i) := by
    by_contra hn
    exact hi (Finset.mem_image.mpr ⟨-i,by simpa,neg_neg i⟩)
  exact h.dualOver.H.of_injective _ (hf.dualMapOver K N).qi.1

variable {R M} {S N : Type} [CommRing S] [AddCommGroup N]
  [Module K N] [Module S N] [SMulCommClass K S N]
  {σ : R →+* S}

/-- Flat coefficient change. -/
theorem qbc (u : M →ₗ[K] N) (hu : IsBC σ u) (hσ : σ.Flat) :
    (A.dualCoeffOver u).QBC σ := by
  obtain ⟨B,_,_,_,_,f,hf⟩ := A.exists_finite_he K
  have l := hf.dualMapOver R M
  have r := hf.dualMapOver S N
  exact ((bc B K u hu).qbc hσ).transport_back
    (dualCoeffOver_semilinear u hu.map_smul) l.linear r.linear l.qi r.qi (fun _ => rfl)

/-- Arbitrary coefficient change if integral homology free. -/
theorem qbc_of_free [Module.Free K A.H] (u : M →ₗ[K] N) (hu : IsBC σ u) :
    (A.dualCoeffOver u).QBC σ := by
  refine ⟨dualCoeffOver_semilinear u hu.map_smul, ?_⟩
  let e := LinearEquiv.ofBijective (A.evalH_linear R K M).map (A.bijective_evalH K M)
  let f := LinearEquiv.ofBijective (A.evalH_linear S K N).map (A.bijective_evalH K N)
  refine (bc A.H K u hu).transport ?_ ?_ e.symm.bijective f.symm.bijective ?_
  · exact IsSL.of_map e.symm.toLinearMap
  · exact IsSL.of_map f.symm.toLinearMap
  intro φ
  obtain ⟨ψ,rfl⟩ := e.surjective φ
  rw [e.symm_apply_apply]
  exact f.symm_apply_eq.mpr (ext fun x => (evalH_dualCoeffOver u ψ x).symm)

end dualOver
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
