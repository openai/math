module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Reading the waves into an evolution problem

From ADM data (`Sheet`), form data for the evolution system by a
triangular pointwise evaluation on the ADM jet, followed by windowing
and application of operators of orders 1 and 0 to the low and high
fields respectively. We ask **no** tensoriality or covariance of the
actual map here, just of its predicted symbolic action on plane waves.

* `Braid`: the procedure to produce evolution data.
* `front`: its positive-branch polarization profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Constraint Pack SmoothBranching.Micro SmoothBranching.DeckStat SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open SmoothBranching.CEFE.Wave (Pol)
open scoped ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped ComplexConjugate Topology
sb_fix_matrix

local notation "X" => V 3 × Mat 3 3

structure Braid (I L H : Type) [Fintype H] where
  lo : X → L → ℝ
  bias : X → H → ℝ
  lead : X → (Change.Jet →L[ℝ] (H → ℝ))
  op₁ : FOp 3 L I
  op₀ : FOp 3 H I
  top₁ : MSym 3 L I
  top₀ : MSym 3 H I

/-- Smooth near the zero section. -/
structure Along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : X → F) : Prop where
  per (h) : TPer (fun x => c (x, h))
  cd_near (x) : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ c z

lemma Along.cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : X → F}
    (h : Along c) (x) : ContDiffAt ℝ ∞ c (x, 0) :=
  (h.cd_near x).self_of_nhds

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- A stationary homogeneous symbol preserving reality, not tied to an operator yet. -/
structure WaveSymbol (m : ℝ) (a : MSym 3 I J) : Prop where
  good : HomGood m (fun _ : ℝ => a)
  parity (x ξ) : ξ ≠ 0 → ∀ j i, a (x, -ξ) j i = conj (a (x, ξ) j i)

/-- Operator agreeing modulo one order down with quantization **after**
an input localization `P`. Think `A ≈ Op(a) P`.
When `P = id` this is just `Sings`. -/
structure Relative (P : FOp 3 I I) (m : ℝ) (A : FOp 3 I J) (a : MSym 3 I J) : Prop where
  principal : WaveSymbol m a
  real : RealOp A
  gap : OrdOp sharp (m-1) (A - qt 0 (homCut a) ∘ₗ P)

/-- Reality-preserving operator with prescribed homogeneous principal symbol.
Only require agreement one order down, in Sobolev norm. -/
abbrev Sings (m : ℝ) (A : FOp 3 I J) (a : MSym 3 I J) :=
  Relative LinearMap.id m A a
end

variable {I L H : Type} [Fintype I] [Fintype L] [Fintype H]

namespace Braid
variable (s : Braid I L H)

structure Tame : Prop where
  lo : Along s.lo
  bias : Along s.bias
  lead : Along s.lead
  lo_zero (x) : s.lo (x, 0) = 0
  bias_zero (x) : s.bias (x, 0) = 0
  op₁ : Sings 1 s.op₁ s.top₁
  op₀ : Sings 0 s.op₀ s.top₀

def low (δ : Pair) (x : V 3) : L → ℝ :=
  s.lo (x, fst δ x)

def high (δ : Pair) (x : V 3) : H → ℝ :=
  s.bias (x, fst δ x) + s.lead (x, fst δ x) (Change.jet δ x)

variable {Y : Mfd 3} [Pack Y] (f : Folio Y)

/-- Launch evolution data from `d`. -/
def launch (d : Pair) : FSeq 3 I :=
  let χ := joined (pcut Y)
  let δ := d - f.base
  s.op₁ (vanalyze (fun x i => (χ x * s.low δ x i : ℝ))) +
  s.op₀ (vanalyze (fun x i => (χ x * s.high δ x i : ℝ)))

def lowBeam (x : V 3) (a : Mat 3 3) : L → ℝ :=
  fderiv ℝ (fun Δ => s.lo (x, Δ)) 0 a

def highBeam (x η : V 3) (a b : Mat 3 3) : H → ℝ :=
  s.lead (x, 0) ((0, b), fun i => η i • a)

/-- Principal response to a wave with amplitudes a (metric)
and i·b (second form), before spatial window. -/
def oscillation (x η : V 3) (a b : Mat 3 3) : I → ℂ :=
  (s.top₁ (x, η)) *ᵥ (fun l => s.lowBeam x a l) +
    Complex.I • ((s.top₀ (x, η)) *ᵥ (fun l => s.highBeam x η a b l))

def front (x η : V 3) (v : Pol) : I → ℂ :=
  let h := fst f.base x
  s.oscillation x η (Plane.ac h η v 0) (Plane.bc h η v 0)

end Braid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
