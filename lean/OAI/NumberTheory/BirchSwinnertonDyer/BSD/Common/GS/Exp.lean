module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Inputs.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import Mathlib.Topology.Covering.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import Mathlib.Topology.Covering.Quotient

/-!
# Archimedean exponential of a rational abelian variety

We accommodate any embedding `b` to evaluate Betti.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open scoped Analytic
open _root_.Matrix Matrix Module Topology

public noncomputable section

variable (E : GS ℚ) (b : ℚ →+* ℂ)

def expB : E.LieOver ℂ →+ E.pt b :=
  (E.map (.id ℂ) (Subsingleton.elim (RingHom.comp _ (algebraMap ℚ ℂ)) b)).comp
    (E.expOver ℂ)

lemma expB_algebraMap (x) : E.expB (algebraMap ℚ ℂ) x = E.expOver ℂ x :=
  E.map_id _

variable [E.IsAV]


omit [E.IsAV] in
lemma expB_algebraMap_hom : E.expB (algebraMap ℚ ℂ) = E.expOver ℂ :=
  AddMonoidHom.ext E.expB_algebraMap

lemma expB_surjective : Function.Surjective (E.expB b) := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap_hom]
  exact E.surjective_expOver_complex

lemma expB_isCoveringMap : IsCoveringMap (E.expB b) := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap_hom]
  have hl : IsLocalHomeomorph (E.expOver ℂ) := E.isLocalHomeomorph_expOver
  have hq := hl.isOpenMap.isQuotientMap hl.continuous E.surjective_expOver_complex
  have hd : IsDiscrete (E.betti : Set (E.LieOver ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology E.betti))
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hd).isCoveringMap

omit [E.IsAV] in
lemma expB_perZ (x) : E.expB b (E.perZ x) = 0 := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap]
  exact (E.toBetti x).property

lemma exists_perZ {z} (h : E.expB b z = 0) : ∃ x, E.perZ x = z := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap] at h
  exact ⟨_, E.perZ_ofBetti ⟨z,h⟩⟩


lemma conj_expB (b' : ℚ →+* ℂ)
    (h : Complex.conjAe.toRingHom.comp b = b') (z) :
    E.map _ h (E.expB b z) = E.expB b' (Complex.conjAe.restrictScalars ℚ • z) := by
  obtain rfl := Subsingleton.elim b (algebraMap ℚ ℂ)
  obtain rfl := Subsingleton.elim b' (algebraMap ℚ ℂ)
  rw [expB_algebraMap, expB_algebraMap]
  exact (OneMotive.Inputs.exp_conj E z).symm

lemma perZ_cof_conj (x) :
    E.perZ (E.cof.conj *ᵥ x) = Complex.conjAe.restrictScalars ℚ • E.perZ x :=
  E.emptyMotive.perZ_conj x

/-- Real basis of the Lie algebra from period coordinates. -/
def perFrame : Basis E.cofShape ℝ (E.LieOver ℂ) :=
  E.cofBasis.ofZLatticeBasis ℝ E.betti

lemma perFrame_repr_perZ (x i) :
    E.perFrame.repr (E.perZ x) i = (x i : ℝ) := by
  change E.perFrame.repr (E.toBetti x) i = _
  rw [perFrame, Basis.ofZLatticeBasis_repr_apply]
  change (E.ofBetti (E.toBetti x) i : ℝ) = _
  rw [ofBetti_toBetti]

lemma perFrame_apply (i) : E.perFrame i = E.perCol i := by
  rw [perFrame, Basis.ofZLatticeBasis_apply, cofBasis_apply]


omit [E.IsAV] in
lemma perZ_single_one (i) : E.perZ (Pi.single i 1) = E.perCol i :=
  (E.emptyMotive.perZ_single i 1).trans (one_smul ℤ _)

lemma perZ_ext_real {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f g : E.LieOver ℂ →ₗ[ℝ] V)
    (h : ∀ x, f (E.perZ x) = g (E.perZ x)) : f = g :=
  E.perFrame.ext fun i ↦ by rw [perFrame_apply, ← perZ_single_one, h]

/-- Real-linear conjugation on Lie. -/
def lieMirror : E.LieOver ℂ →ₗ[ℝ] E.LieOver ℂ where
  toFun z := Complex.conjAe.restrictScalars ℚ • z
  map_add' := smul_add _
  map_smul' r z := by
    rw [RingHom.id_apply, ← Complex.coe_smul r z, smul_smul_lie]
    change (starRingEnd ℂ) _ • _ = _
    rw [Complex.conj_ofReal, Complex.coe_smul]

omit [E.IsAV] in
lemma lieMirror_apply (z) :
    E.lieMirror z = Complex.conjAe.restrictScalars ℚ • z := by rfl


end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
