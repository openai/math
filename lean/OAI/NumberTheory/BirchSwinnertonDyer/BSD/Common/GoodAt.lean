module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge

/-!
# Coefficient comparison at good crystalline places

Here we transport the crystalline comparison of the Frobenius polynomial
to the absolute coefficient and deduce the coefficient good-place test.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Common Hodge P4 CategoryTheory

namespace Common

lemma Hodge.Cris.charpoly_iso {p : Nat.Primes} (K : Base p) {V W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W] (e : V ≅ W) :
    (Cris.phi K V).charpoly = (Cris.phi K W).charpoly := by
  let j := (D.mapIso .cris K e).restrictScalars ℚ_[p]
  have hc : Cris.phi K W = j.conj (Cris.phi K V) := by
    ext y : 1
    obtain ⟨x,rfl⟩ := j.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Cris.phi_map K e.hom x
  rw [hc, LinearEquiv.charpoly_conj]

namespace GS.CrisCompatible

variable {Y : GS ℚ} [Y.IsSemiAV] {p : Nat.Primes} (h : Y.CrisCompatible p)

include h

lemma cof_crys : IsCris (base p) (Y.cof.localRep p).V :=
  h.isCris.iso (Y.vpCofIsoAt p p).symm

lemma cof_charpoly [Algebra ℚ_[p] ℂ] :
    Y.euler (ratPlace p) =
    (Cris.phi (base p) (Y.cof.localRep p).V).charpoly.map (algebraMap ℚ_[p] ℂ) := by
  rw [h.euler, Cris.charpoly_iso (base p) (Y.vpCofIsoAt p p)]

lemma cof_fullDegree :
    (Y.euler (ratPlace p)).natDegree = Fintype.card Y.cof.ι := by
  let := padicComplex p
  rw [h.cof_charpoly, Polynomial.natDegree_map, LinearMap.charpoly_natDegree]
  exact h.cof_crys.finrank_eq.trans (Module.finrank_fintype_fun_eq_card _)

variable {b : ℝ} (he : Y.EulerCompatible b)

include he

lemma cof_charpoly_eq :
    (Cris.phi (base p) (Y.cof.localRep p).V).charpoly =
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[p]) := by
  let := padicComplex p
  apply Polynomial.map_injective (algebraMap ℚ_[p] ℂ) (algebraMap ℚ_[p] ℂ).injective
  rw [Polynomial.map_map, ← h.cof_charpoly, ← he.map_eulerQ]
  exact congrArg (Polynomial.map · _) (Subsingleton.elim _ _)

lemma cof_det :
    LinearMap.det (1 - Cris.phi (base p) (Y.cof.localRep p).V) = (Y.pFactor p 0 : ℚ_[p]) := by
  rw [Y.map_pFactor, ← h.cof_charpoly_eq he, neg_zero, zpow_zero,
    eval_charpoly_reverse _ one_ne_zero, one_smul]

lemma cof_goodAt : Y.cof.GoodAt p := by
  refine Coeff.goodAt_iff.mpr ⟨(MatRep.isCris_iff _).mpr h.cof_crys, ?_⟩
  intro ℓ hℓ g hg
  have hk := (he.inertia_iff hℓ (Y.vpCofIso ℓ)).mpr h.cof_fullDegree
  rw [MatRep.ker_toCRep] at hk
  exact hk (show (ratPlace p).loc g ∈ (ratPlace p).inertia from ⟨g,hg,rfl⟩)

end GS.CrisCompatible

lemma AV.cof_goodAt {A : AV ℚ} {p : Nat.Primes} (h : A.GoodAt (ratPlace p)) :
    A.cof.GoodAt p := (A.crisCompatible p h).cof_goodAt A.eulerCompatible

end Common
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
