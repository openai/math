module

public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

open Function Set Metric _root_.MeasureTheory

namespace BiotSavart.NearlyInternal

variable [Scale] {𝕜 : Type} [RCLike 𝕜]

namespace Conv

/-- Representative with Euclidean domain. -/
def SpatialRep (g : RepresentativeSequence (R3 → 𝕜)) (f : AsymptoticVector3 → Col 𝕜) : Prop :=
  RepOn (fun i x => g i (WithLp.toLp 2 x)) f univ

/-- Polynomial support. -/
def PolySupport {Y : Type} [Zero Y] (g : RepresentativeSequence (R3 → Y)) : Prop :=
  ∃ a, Ev i, support (g i) ⊆ closedBall 0 (scalePower a i)

structure CompactRep (g : RepresentativeSequence (R3 → 𝕜))
    (f : AsymptoticVector3 → Col 𝕜) : Prop where
  rep : SpatialRep g f
  cont : Ev i, Continuous (g i)
  supp : PolySupport g

end Conv

/-- Nearly-internal convolution with a (real standard) potential kernel.
We specify it by its relation to classical convolution on representatives. -/
def cKConv (K : R3 → ℝ) (f : AsymptoticVector3 → Col 𝕜) : AsymptoticVector3 → Col 𝕜 :=
  Classical.epsilon fun u =>
    ∀ g, Conv.CompactRep g f →
      Conv.SpatialRep (fun i x => ∫ y, K (x - y) • g i y) u

/-- Lift of a real kernel off zero. -/
def cKernel (K : R3 → ℝ) (x : AsymptoticVector3) : 𝓡 :=
  DCol.lift fun i => K (WithLp.toLp 2 (reprSeq x i))

/-- Free-space Newton potential. -/
def cNewton (f : AsymptoticVector3 → Col 𝕜) : AsymptoticVector3 → Col 𝕜 :=
  cKConv (newtonKernel 0) f

/-- Convolution with the derivative of the Newton kernel. -/
def cPDNewton (i : Fin 3) (f : AsymptoticVector3 → Col 𝕜) : AsymptoticVector3 → Col 𝕜 :=
  cKConv (partialDeriv i (newtonKernel 0)) f

/-- Divergence potential. -/
def cNewtonDiv (f : AsymptoticVector3 → Fin 3 → Col 𝕜) (x : AsymptoticVector3) : Col 𝕜 :=
  ∑ i, cPDNewton i (fun y => f y i) x

/-- Biot-Savart. -/
def cBs (f : AsymptoticVector3 → Fin 3 → Col 𝕜) (x : AsymptoticVector3) : Fin 3 → Col 𝕜 :=
  let P (i j : Fin 3) := cPDNewton i (fun y => f y j) x
  ![P 1 2 - P 2 1, P 2 0 - P 0 2, P 0 1 - P 1 0]

/-- Leray projection on regular fields of bounded support. -/
def cLeray (f : AsymptoticVector3 → Fin 3 → Col 𝕜) (x : AsymptoticVector3) : Fin 3 → Col 𝕜 :=
  fun i => f x i + dirDerivWithin univ (asymptoticUnitVec i) (cNewtonDiv f) x

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
