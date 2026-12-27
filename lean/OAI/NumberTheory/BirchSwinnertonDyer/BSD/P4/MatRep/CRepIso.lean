module
public import Mathlib.Topology.Algebra.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Char
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Column.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep

/-!
# Scalar extension, tensor products and duals in coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common
open scoped Matrix Kronecker TensorProduct ModuleTop

variable {R G ι κ : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (X : MatRep R G ι) (Y : MatRep R G κ)

variable {X} in
/-- Rewrite the action while keeping the same coordinates. -/
def isoOfEq {X' : MatRep R G ι} (h : X = X') : X.toCRep ≅ X'.toCRep :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (.refl R (ι → R)) (by subst X'; exact fun _ _ => rfl))

variable {X} in
lemma isoOfEq_hom {X' : MatRep R G ι} (h : X = X') :
    (isoOfEq h).hom.hom = LinearMap.id := rfl

/-- Tensor products. -/
def tensorIso : X.toCRep.tensor Y.toCRep ≅ (X.tensor Y).toCRep :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (Column.tensorEquiv R ι κ)
    fun g => Column.tensorEquiv_map (X.act g) (Y.act g))

lemma tensorIso_hom :
    (X.tensorIso Y).hom.hom = (Column.tensorEquiv R ι κ).toLinearMap := rfl

lemma tensorIso_hom_tmul (x : ι → R) (y : κ → R) :
    (X.tensorIso Y).hom (x ⊗ₜ[R] y) = Column.kron x y := rfl

/-- Character twists. -/
def twistIso (χ : G →ₜ* R) : X.toCRep.twist χ ≅ (X.twist χ).toCRep :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (.refl R (ι → R))
    fun g x => (Matrix.smul_mulVec (χ g) (X.act g) x).symm)

lemma twistIso_hom (χ : G →ₜ* R) : (X.twistIso χ).hom.hom = LinearMap.id := rfl

section Dual
variable [IsTopologicalGroup G]

/-- Duals. -/
def dualIso : X.toCRep.dual ≅ X.dual.toCRep :=
  Iso.symm <| CRep.isoOfRepEquiv <| .ofLinearEquiv (dotProductEquiv R ι)
    fun g x => LinearMap.ext fun y => by
      change (X.dual.act g *ᵥ x) ⬝ᵥ y = x ⬝ᵥ X.act g⁻¹ *ᵥ y
      rw [dual_act, Column.dot_mulVec]

lemma dualIso_hom :
    X.dualIso.hom.hom = (dotProductEquiv R ι).symm.toLinearMap := rfl

lemma dualIso_inv_apply (x y : ι → R) :
    X.dualIso.inv.hom x y = x ⬝ᵥ y := rfl

end Dual

variable (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [Algebra R S] [ContinuousSMul R S]

/-- Extension of scalars. -/
def baseChangeIso :
    X.toCRep.baseChange S ≅ (X.map (algebraMap R S) (continuous_algebraMap _ _)).toCRep :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (Column.baseChange R S ι)
    fun g => Column.baseChange_map (X.act g))

lemma baseChangeIso_hom :
    (X.baseChangeIso S).hom.hom = (Column.baseChange R S ι).toLinearMap := rfl

lemma baseChangeIso_hom_tmul (s : S) (x : ι → R) :
    (X.baseChangeIso S).hom (s ⊗ₜ[R] x) = s • (algebraMap R S ∘ x) :=
  Column.baseChange_tmul s x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
