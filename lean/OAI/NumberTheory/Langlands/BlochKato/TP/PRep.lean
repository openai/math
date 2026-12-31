module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.ArithmeticGeometry.Langlands.PClosure

/-!
# Rational coefficients of an integral representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep _root_.Matrix

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
variable {J : Type} [Fintype J] [DecidableEq J]
  (ρ : G →* Matrix J J ℤ_[p])

@[instance_reducible]
def pRep : FRep ℚ_[p] G :=
  ofMatrix ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp ρ)

def pRepB : Module.Basis J ℚ_[p] (pRep ρ) :=
  ofMatrixBasis _

theorem pRep_matrix (g : G) :
    LinearMap.toMatrix (pRepB ρ) (pRepB ρ) ((pRep ρ).ρ g) =
      (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) :=
  DFunLike.congr_fun (toMatrix_ofMatrixBasis _) g

theorem pRep_continuous [TopologicalSpace G] (hc : Continuous ρ) :
    (pRep ρ).IsContinuous := by
  rw [isContinuous_iff_matrix (pRepB ρ)]
  simp_rw [pRep_matrix]
  exact continuous_matrix fun i j => continuous_subtype_val.comp (hc.matrix_elem i j)

abbrev pRepBar := (pRep ρ).baseChange (QpBar p)

end OAI.NumberTheory.Langlands.BlochKato.TP
