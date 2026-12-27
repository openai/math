module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Slant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry

/-!
# Shining: archimedean discrepancy in the slant cone

A lift in the required Hodge filtration step is called for,
with prescribed imaginary part. We will then be able to shine
a light on a period of a single extension.

Like `Lit` this is purely a matching condition. In the
archimedean case we ask for the lift already before inflating,
i.e. in complexified Betti cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate ExtQ Sing
open scoped TensorProduct ComplexConjugate

namespace Lantern

variable {X : QP ℚ} (l : Lantern X) (K : Type) [Field K] [CharZero K]

local notation "base" => algebraMap ℚ Qbar

/-- Base change of coefficients on the slant cone. -/
abbrev inflateC : K ⊗[ℚ] (l.C ℚ) →ₗ[K] l.C K :=
  (l.slant.cone.pt here).inflate K

lemma inflateC_injective : Function.Injective (l.inflateC K) :=
  Dia.inflate_injective ..

lemma inflateC_tmul (a b) :
    l.inflateC K (a ⊗ₜ[ℚ] b) =
      a • l.cCoeff (algebraMap ℚ K).toAddMonoidHom b :=
  Dia.inflate_tmul ..

def Shines (n : ℤ) (x y : X.B here ℚ) (z : X.B here ℂ) : Prop :=
  ∃ u : ℂ ⊗[ℚ] (l.C ℚ), u ∈ (l.slant.cone.realize base).F n ∧
    (l.outC ℚ).overQ.baseChange ℂ u = emb ℂ (l.spark x y) ∧
    l.inflateC ℂ (imag u) = l.inC ℂ z

lemma inflateC_inC (v) :
    l.inflateC K ((l.inC ℚ).overQ.baseChange K v) = l.inC K (inflate _ K v) := by
  induction v with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, inflate_tmul, inflateC_tmul, inC_smul, DG.Hom.overQ_apply,
      inC_coeff]

lemma inflate_outC (u) :
    inflate _ K ((l.outC ℚ).overQ.baseChange K u) = l.outC K (l.inflateC K u) := by
  induction u with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, inflate_tmul, inflateC_tmul, outC_smul, DG.Hom.overQ_apply,
      outC_coeff]

lemma out_spark {u x y} (h : l.outC K (l.inflateC K u) =
    bCoeff _ (algebraMap ℚ K).toAddMonoidHom (l.spark x y)) :
    (l.outC ℚ).overQ.baseChange K u = emb K (l.spark x y) := by
  apply inflate_injective _ K
  rw [inflate_outC, h, inflate_emb]

lemma discrepancy {u v} (h : l.inflateC K u = l.inC K (inflate _ K v)) :
    u = (l.inC ℚ).overQ.baseChange K v := by
  apply l.inflateC_injective K
  rw [h, inflateC_inC]

lemma inflateC_conj (u) :
    l.inflateC ℂ (changeV conj u) = l.cCoeff (starRingEnd ℂ).toAddMonoidHom (l.inflateC ℂ u) :=
  Dia.inflate_changeV ..

lemma inflateC_imag (u) :
    l.inflateC ℂ (imag u) =
      (2 * Complex.I)⁻¹ •
        (l.inflateC ℂ u - l.cCoeff (starRingEnd ℂ).toAddMonoidHom (l.inflateC ℂ u)) := by
  rw [imag, map_smul, map_sub, inflateC_conj]

private lemma imag_scale {V : Type} [AddCommGroup V] [Module ℚ V]
    (u : ℂ ⊗[ℚ] V) (r : ℂ) (hr : conj r = r) :
    imag (r • u) = r • imag u := by
  rw [imag, imag, map_smulₛₗ, hr, ← smul_sub, smul_comm]

/-- A criterion without the mass normalization in the product,
of the shape given by the analytic computation in Echo. -/
theorem shines_of_product {n : ℤ} {x y : X.B here ℚ} {z}
    {u : ℂ ⊗[ℚ] (l.C ℚ)} (hf : u ∈ (l.slant.cone.realize base).F n)
    (hq : l.outC ℂ (l.inflateC ℂ u) =
      bCup _ ℂ
        ((ProdCat.fst X X).B here ℂ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x))
        ((ProdCat.snd X X).B here ℂ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom y)))
    (he : (2 * Complex.I)⁻¹ •
        (l.inflateC ℂ u - l.cCoeff (starRingEnd ℂ).toAddMonoidHom (l.inflateC ℂ u)) =
        (-(l.mass : ℂ)^2) • l.inC ℂ z) :
    l.Shines n x y (-z) := by
  refine ⟨_, Submodule.smul_mem _ (((l.mass : ℂ)^2)⁻¹) hf, ?_, ?_⟩
  · apply l.out_spark
    rw [map_smul, outC_smul, hq, coeff_spark, spark]
  · have hm : (l.mass : ℂ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr l.pos.ne')
    rw [imag_scale _ _ (by simp), map_smul, inflateC_imag, he,
      neg_smul, smul_neg, inv_smul_smul₀ hm, map_neg]

end Lantern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
