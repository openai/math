module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal

/-!
# Reference waves for the reversal

Free and near-free metric modes in the past direction of ADS Y. Introduce:

* `Tone.data`, `Tone.light`: the basis states in oscillator and metric representation
* `Tune.data`, `xray`: synthesis maps
* `Tune.cardLie`: infinitesimal compact rotations on the amplitudes,
  as used e.g. in charge measurements
* `Loupe`: (data for) a family of approximate geometric Jacobi fields on the pump,
  indexed by the medium-band modes, centered at each observation time
* `Signal`: amplitude of the reference wave at launch

Metric fields are compact representatives in stereographic coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

abbrev Pert := V 4 → CM 4

def castHue (c : ℂ) (f : Pert) : Rep := fun x => (c • f x).map Complex.re

def pullBoth (g : CM 4) (A : Mat 4 4) : CM 4 :=
  let C := A.map Complex.ofReal
  Cᵀ * g * C

/-- Reverse time. -/
def revTime (f : Pert) : Pert := fun x => pullBoth (f (eta 4 *ᵥ x)) (eta 4)

namespace Tone

/-- The mode in oscillator representation; signed for the reversal.
E.g. a mode of **negative** sign maps to positive-frequency forward data. -/
def data : Tone → GravPair
  | (.neg, i) => (i.fock, 0)
  | (.pos, i) => (0, star i.fock)

theorem data_flip (i : Tone) : i.flip.data = i.data.flip := by
  rcases i with ⟨s, i⟩
  cases s <;> simp [flip, data, GravPair.flip]

/-- The corresponding free wave. -/
def light [SecMetric] (i : Tone) : Pert := revTime (med1 i.data)

/-- Infinitesimal generator of pullback by time translation and rotation.
Convention: row i, column j. -/
def lie (t : ℝ) (w : V 3) (i j : Tone) : ℂ :=
  (if i = j then -Complex.I * i.freq * t else 0) +
    match i.1, j.1 with
    | .neg, .neg => GMode.rotCoeff w i.2 j.2
    | .pos, .pos => conj (GMode.rotCoeff w i.2 j.2)
    | _, _ => 0

end Tone

section
variable [Request] [Design] [Moment]

namespace Tune

/-- Linear extension off the standard basis. -/
def sumMap {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Cal → E) : Tune →ₗ[ℂ] E where
  toFun x := ∑ i, x i • f i
  map_add' x y := by
    change (∑ i, (x i + y i) • f i) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, (c * x i) • f i) = c • _
    simp only [mul_smul, Finset.smul_sum]

theorem sumMap_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : Cal → E) (x : Tune) : sumMap f x = ∑ i, x i • f i := rfl

theorem sumMap_one {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : Cal → E) (i : Cal) : sumMap f (one i) = f i := by
  rw [sumMap_apply, Finset.sum_eq_single i]
  · rw [one_apply, ite_eq_left rfl, one_smul]
  · intro j _ h
    rw [one_apply, ite_eq_right h, zero_smul]
  · simp

/-- Operator with given matrix. -/
def mat (a : Cal → Cal → ℂ) : Tune.Op :=
  LinearMap.toContinuousLinearMap (sumMap (fun j => WithLp.toLp 2 (fun i => a i j)))

theorem mat_one (a : Cal → Cal → ℂ) (i j : Cal) : mat a (one j) i = a i j := by
  change (sumMap _ (one j) : Tune) i = _
  rw [sumMap_one]

theorem apply_sum (A : Tune.Op) (x : Tune) :
    A x = ∑ i, x i • A (one i) :=
  (congrArg A (sum_one x).symm).trans <| by rw [map_sum]; simp only [map_smul]

theorem apply_sum_apply (A : Tune.Op) (x : Tune) (i : Cal) :
    A x i = ∑ j, A (one j) i * x j := by
  rw [apply_sum A x]
  simp [mul_comm]

theorem mat_apply (a : Cal → Cal → ℂ) (x : Tune) (i : Cal) :
    mat a x i = ∑ j, a i j * x j := by rw [apply_sum_apply]; simp only [mat_one]

def data : Tune →ₗ[ℂ] GravPair := sumMap fun i => i.tone.data

theorem data_apply (x : Tune) : data x = ∑ i, x i • i.tone.data := rfl

theorem data_one (i : Cal) : data (one i) = i.tone.data := sumMap_one ..

def cardLie (t : ℝ) (w : V 3) : Tune.Op := mat (fun i j => Tone.lie t w i.tone j.tone)

theorem cardLie_one (t : ℝ) (w : V 3) (i j : Cal) :
    cardLie t w (one j) i = Tone.lie t w i.tone j.tone := mat_one ..

theorem cardLie_apply (t : ℝ) (w : V 3) (x : Tune) (i : Cal) :
    cardLie t w x i = ∑ j, Tone.lie t w i.tone j.tone * x j := mat_apply ..

end Tune

section
variable [SecMetric]

def canon (i : Cal) : Pert := i.tone.light

def xray (x : Tune) : Pert := Tune.sumMap canon x

theorem xray_eq (x : Tune) : xray x = ∑ i, x i • canon i := rfl

theorem xray_one (i : Cal) : xray (Tune.one i) = canon i := Tune.sumMap_one ..

end

/-- Observation-centered Jacobi fields. -/
structure Loupe where
  J : ℝ → Cal → Pert

end

class Signal [Request] [Design] [Scene] where
  /-- The reference amplitude at launch time.
  Normalized to give the metric perturbation on multiplication by √M. -/
  signal [UIdx] : Tune

export Signal (signal)

class Lumen [Request] [Design] [Scene] where
  loupe [UIdx] : Loupe

export Lumen (loupe)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
