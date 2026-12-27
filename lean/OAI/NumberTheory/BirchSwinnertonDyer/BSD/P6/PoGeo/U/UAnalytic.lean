module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.FuncDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt

/-!
# Principal opens: tangents and analysis
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.PoGeo.U

variable {I R S : Type} [Fintype I] [CommRing R] [CommRing S]
variable (σ : Poly I R) {a : R →+* S}

/-- Differential tuple. -/
def dx (p : (U σ).space.pt a) : (U σ).space.Tangent p →ₗ[S] (I → S) :=
  LinearMap.pi fun i => (U σ).space.deval p (x σ i)

variable {σ} {p : (U σ).space.pt a}

lemma dx_apply (v : (U σ).space.Tangent p) (i : I) :
    dx σ p v i = (U σ).space.deval p (x σ i) v := rfl

lemma dx_eq_snd (v : (U σ).space.Tangent p) (i : I) :
    dx σ p v i = (v.val.val i).snd := by
  rw [dx_apply, Sch.deval_apply, eval_x]

lemma fst_coord (v : (U σ).space.Tangent p) (i : I) :
    (v.val.val i).fst = p.val i :=
  congr($(v.reduce).val i)

variable (σ p)

lemma dx_vector [DecidableEq I] (i : I) :
    dx σ p ((U σ).space.vector p (diff σ i)) = Pi.single i 1 := by
  ext j
  simp [dx_apply, Pi.single_apply, eq_comm]

lemma bijective_dx : Function.Bijective (dx σ p) := by
  classical
  constructor
  · intro v w h
    refine Sch.Split.ext (Subtype.ext (funext fun i => TrivSqZeroExt.ext ?_ ?_))
    · rw [fst_coord, fst_coord]
    · rw [← dx_eq_snd, ← dx_eq_snd, h]
  · intro c
    refine ⟨∑ i, c i • (U σ).space.vector p (diff σ i), ?_⟩
    ext i
    simp [dx_vector, Pi.single_apply]

def dxEquiv : (U σ).space.Tangent p ≃ₗ[S] (I → S) :=
  .ofBijective (dx σ p) (bijective_dx σ p)

/-- Coordinate vector fields at a point. -/
def basis : Module.Basis I S ((U σ).space.Tangent p) :=
  .ofEquivFun (dxEquiv σ p)

lemma equivFun_basis : (basis σ p).equivFun = dxEquiv σ p := by
  simp [basis]

lemma repr_basis (v : (U σ).space.Tangent p) (i : I) :
    (basis σ p).repr v i = dx σ p v i := by
  change (basis σ p).equivFun v i = _
  rw [equivFun_basis]
  rfl

lemma basis_eq_vector (i : I) :
    basis σ p i = (U σ).space.vector p (diff σ i) := by
  classical
  apply (bijective_dx σ p).injective
  rw [dx_vector]
  ext j
  simp [← repr_basis, Pi.single_apply, Finsupp.single_apply, eq_comm]

lemma deval_basis (f : Reg σ) (i : I) :
    (U σ).space.deval p f (basis σ p i) = (U σ).space.eval p (diff σ i f) := by
  rw [basis_eq_vector, Sch.deval_vector]

lemma deval_formula (f : Reg σ) (v : (U σ).space.Tangent p) :
    (U σ).space.deval p f v =
      ∑ i, dx σ p v i * (U σ).space.eval p (diff σ i f) := by
  conv => lhs; rw [← (basis σ p).sum_repr v]
  simp [deval_basis, repr_basis]

variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]

lemma isOpenEmbedding_val (f : R →+* K) :
    IsOpenEmbedding (fun p : (U σ).space.pt f => p.val) :=
  (Sch.AffineSpace.homeo I f).isOpenEmbedding.comp
    ((ι σ).hom.isOpenEmbedding_app f)

lemma analyticPtAt_iff {f : R →+* K} {g : E → (U σ).space.pt f} {z : E} :
    (U σ).space.AnalyticPtAt g z ↔ AnalyticAt K (fun t => (g t).val) z :=
  (ι σ).hom.analyticPtAt_iff.trans (Sch.AffineSpace.analyticPtAt_iff f)

end BSD.P6.PoGeo.U

end OAI.NumberTheory.BirchSwinnertonDyer
