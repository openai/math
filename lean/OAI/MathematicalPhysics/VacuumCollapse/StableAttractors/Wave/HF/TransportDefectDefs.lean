module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportStrong
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlowDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Regularize
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps

/-!
# Defect functional: setup

We use the defect as a functional on cosphere observables (`Obs`) of high
finite regularity. Defined via PDO pairing after choosing representatives.
For a weak sequence (in our sense: weakly null), `Defect` will show the
value is independent of choice and develop the key properties, such as
positivity. `Law` encodes transport on a sign by an identity between defects.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter
open scoped Topology

/-- Convergence along `curU`, same as `Cv` in `Calc.CvJet`. -/
abbrev Conv {E : Type*} [TopologicalSpace E] (x : ℋ E) (y : E) : Prop :=
  Tendsto @x curU (𝓝 y)

/-- Standard part. -/
abbrev std {E : Type*} [TopologicalSpace E] [Nonempty E] (x : ℋ E) : E :=
  limUnder curU @x

theorem cv_compact {α : Type*} [TopologicalSpace α] [Nonempty α] [T2Space α]
    {K : Set α} (hc : IsCompact K) {u : ℋ α} (hu : Ev (u ∈ K)) :
    Conv u (std u) := /-impl-/ by
  obtain ⟨a, _, ha⟩ := hc.ultrafilter_le_nhds (curU.map @u) (le_principal_iff.mpr hu)
  change Conv u a at ha
  rwa [show std u = a from ha.limUnder_eq]

theorem cv_finite {α : Type*} [NormedAddCommGroup α] [ProperSpace α]
    {C : ℝ} {u : ℋ α} (hu : Ev (‖u‖ ≤ C)) :
    Conv u (std u) := /-impl-/
  cv_compact (isCompact_closedBall 0 C) (hu.mono fun h => by simpa using h)

variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Weakly-null condition for scales with compact embeddings (as used here). -/
structure Weak (S : HScale E) (s : ℝ) (x : ℋ E) : Prop where
  bd : ∃ C, Ev (S.Bd s x C)
  low : Conv (S.norm (s-1) x) 0

/-- Strong convergence to zero. -/
structure Small (S : HScale E) (s : ℝ) (x : ℋ E) : Prop where
  has : Ev (S.Has s x)
  norm : Conv (S.norm s x) 0

end

open PDO Ray Torus
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {d : ℕ} {ι E : Type}

/-- State space for a sign. -/
abbrev V (d : ℕ) (ι : Type) := ι → D d

abbrev H (d : ℕ) (ι : Type) [Countable ι] : HScale (V d ι) :=
  (tor d).pi ι

/-- Cut off at low frequencies. -/
def cosCut [SMul ℝ E] (a : Symb d E) : Symb d E :=
  fun z => Real.smoothTransition (freq z - 1) • a z

/-- A representative for quantization. Defects will be independent of this choice. -/
def obsSymbol [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Symb d E) : Symb d E :=
  regularize 20 sharp (bridge (d := d)).gap 1 (cosCut a)

/-- Sobolev multiplier with frequency floor.
For 1 ≤ R agrees with `Torus.liftR` (see `Curve`). -/
def liftR (R j : ℝ) (u : V d ι) : V d ι :=
  fun i k => (brR R (lat k) ^ j) • u i k

/-- Sobolev multiplier. -/
def up (j : ℝ) (u : V d ι) : V d ι := liftR 1 j u

variable [Fintype ι]

def rpair (u v : V d ι) : ℝ :=
  (∑ i, ∑' k, conj (u i k) * v i k).re

def rform (M : EndMat ι) (z : ι → ℂ) : ℝ :=
  (star z ⬝ᵥ M.mulVec z).re

/-- Real part of the quadratic form. -/
def energy (a : Symb d (EndMat ι)) (u : V d ι) : ℝ :=
  rpair u (opM (1/2) a u)

/-- Evaluating the defect at the cosphere observable `a`. -/
def defect (u : ℋ (V d ι)) (a : Symb d (EndMat ι)) : ℝ :=
  std (energy (obsSymbol a) u)

/-- Endpoint law on a sign at level j. -/
structure Law [DecidableEq ι] (F : Flow d ι) (j s t : ℝ) (u v : ℋ (V d ι)) : Prop where
  left : Weak (H d ι) j u
  right : Weak (H d ι) j v
  pull (a : Symb d (EndMat ι)) (ha : Obs a) :
    defect (up j v) a = defect (up j u) (F.pull j s t a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
