module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Room
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Slab kernels for tube continuation

Core definitions for the retarded evolution, parametrix and stability analysis on
a compactified time slab. See ADS, “A retarded reduction on a slab” and “A priori
estimates for the difference” (`aprobe`, `atube`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open MeasureTheory _root_.Filter Topology
open Ultra CEFE
open scoped _root_.ContDiff FastInstances FastInstances.Normed Fleet

variable [Setup] {E F : Type}

/-! ## Spacetime energy -/

/-- A fundamental cell (time first). -/
def cell [UIdx] : Set (V 4) := Set.Icc (tx firstTime 0) (tx topTime 1)

def svol [UIdx] : Measure (V 4) := volume.restrict cell

/-- Exponential weight. -/
def wt [UIdx] (Λ t : ℝ) := Real.exp (-Λ * (t - firstTime))

/-- Weighted L² norm localized on a subset of the fundamental cell.
We won't need measurability hypotheses on sets in the basic inequalities,
because fields are continuous. -/
def localMass [UIdx] [Norm E] (s : Set (V 4)) (Λ : ℝ) (f : Fld E) : ℝ :=
  Real.sqrt (∫ x in s, (wt Λ (x 0) * ‖f x‖)^2 ∂svol)

/-- Weighted L² norm on the slab. -/
abbrev mass [UIdx] [Norm E] (Λ : ℝ) (f : Fld E) : ℝ := localMass slab Λ f

/-- Words of partials through order k. -/
def words : ℕ → Finset Word
  | 0 => {[]}
  | k+1 => insert [] (Finset.univ.biUnion fun i => (words k).image (i :: ·))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unweighted Sobolev norm; both time and space derivatives. -/
def burden [UIdx] (k : ℕ) (f : Fld E) : ℝ :=
  ∑ l ∈ words k, mass 0 (pds l f)

/-- Energy size bound. -/
structure Surf (s : Zone) (v : ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est : Size v (localMass s 0 f)

abbrev Sea (v : ℝ) (f : HF E) : Prop := Surf slab v f

def awayZone [UIdx] [Load] (d : ℝ) : Set (V 4) := {x ∈ slab | Away d x}

/-! ## Things turned on inside the slab

Our norm and operator estimates apply intrinsically on the slab. Functions are defined
for all times in order to use ordinary smooth calculus, but for retarded primitives the
data off the slab won't matter: we work with differences turned on after the start,
`Quiet`, extending these into the past by zero.
-/

def rest [UIdx] := crossing - 1.875 * τ

structure Quiet [UIdx] (f : Fld E) : Prop extends Fine f where
  still : ∀ x ∈ slabTo rest, f x = 0

def trim [UIdx] (f : Fld E) : Fld E :=
  fun x => Real.smoothTransition ((x 0 - firstTime)/(rest - firstTime)) • f x

/-! ## A class of useful kernels

Integrate a smooth density supported around the time vector, over scales `s` from 0
to `R`. This is a convenient parametrization of kernels of order −1 supported in a
narrow cone. No degeneracy as the scale tends to zero; no improper integrals. Our
normalizations use R = 3/8 for the full-range retarded primitives.

Use compact domains in the definitions, with a margin of support. `drum` encloses
the density; `drumCore` affords the margin.
-/

def reach : ℝ := 3/8

def drum : Set (V 4) := Metric.closedBall (tx 1 0) (sail/2)
def drumCore : Set (V 4) := Metric.closedBall (tx 1 0) (sail/4)

structure Wavelet (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  density : Fld (E →L[ℝ] F)
  cd : ContDiff ℝ ∞ density
  off : ∀ v ∉ drumCore, density v = 0

namespace Wavelet

variable (W : Wavelet E F)

def scale (s : ℝ) (f : Fld E) : Fld F :=
  fun x => ∫ v in drum, W.density v (f (x - s • v))

def raw (R : ℝ) (f : Fld E) : Fld F :=
  fun x => ∫ s in Set.Icc 0 R, W.scale s f x

def skim [UIdx] (s : ℝ) (f : Fld E) := W.scale s (trim f)
def run [UIdx] (R : ℝ) (f : Fld E) := W.raw R (trim f)
def send [UIdx] (f : Fld E) := W.run reach f

end Wavelet

/-! ## Basic wavelets -/

def drumBump : ContDiffBump (tx 1 0 : V 4) :=
  ⟨sail/8, sail/4, by rarith [sail_pos], by rarith [sail_pos]⟩

def beatDensity : Fld ℝ := drumBump.normed volume

lemma beat_cd : ContDiff ℝ ∞ beatDensity := drumBump.contDiff_normed

lemma beat_off (v : V 4) (h : v ∉ drumCore) : beatDensity v = 0 := by
  have : drumBump v = 0 := drumBump.zero_of_le_dist (le_of_not_ge h)
  simp only [beatDensity, ContDiffBump.normed, this, zero_div]

/-- For smoothing by `skim`. -/
def muff : Wavelet E E where
  density v := beatDensity v • ContinuousLinearMap.id ℝ E
  cd := beat_cd.smul contDiff_const
  off v h := by rw [beat_off v h, zero_smul]

/-- Componentwise operator, the four pieces together inverting divergence. -/
def brick (i : Fin 4) : Wavelet E E where
  density v := (v i * beatDensity v) • ContinuousLinearMap.id ℝ E
  cd := ((contDiff_apply ℝ ℝ i).mul beat_cd).smul contDiff_const
  off v h := by rw [beat_off v h, mul_zero, zero_smul]

def contract (c : Fin 4 → E →L[ℝ] F) : Wavelet E F where
  density v := ∑ i, (v i * beatDensity v) • c i
  cd := ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).mul beat_cd).smul contDiff_const
  off v h := by simp only [beat_off v h, mul_zero, zero_smul, Finset.sum_const_zero]

/-! ## Forms and Cartan homotopy -/

/-- Exterior derivative (degree zero; similarly below). -/
def edge₀ (f : Fld E) : Fld (Frm E) := parts f
def edge₁ (f : Fld (Frm E)) := fun x => d₁ (parts f x)
def edge₂ (f : Fld (Two E)) := fun x => d₂ (parts f x)
def edge₃ (f : Fld (Tri E)) := fun x => d₃ (parts f x)

section
open ContinuousLinearMap

/-- Interior product by basis vector, in `CEFE` form coordinates. -/
def int₁ (i : Fin 4) : Frm E →L[ℝ] E := proj i

def int₂ (i : Fin 4) : Two E →L[ℝ] Frm E :=
  let p (k : Fin 3) : Two E →L[ℝ] E := (proj k).comp (fst ..)
  let q (k : Fin 3) : Two E →L[ℝ] E := (proj k).comp (snd ..)
  pi (Two.get (p,q) i)

def int₃ (i : Fin 4) : Tri E →L[ℝ] Two E :=
  let t (j : Fin 4) : Tri E →L[ℝ] E := proj j
  let pair (a : Two (Tri E →L[ℝ] E)) : Tri E →L[ℝ] Two E :=
    (pi a.1).prod (pi a.2)
  pair (row4
    (0, row3 (-t 1) (-t 2) (-t 3))
    (row3 0 (t 3) (-t 2), row3 (t 0) 0 0)
    (row3 (-t 3) 0 (t 1), row3 0 (t 0) 0)
    (row3 (t 2) (-t 1) 0, row3 0 0 (t 0)) i)

def int₄ (i : Fin 4) : E →L[ℝ] Tri E :=
  pi (fun j => if j = i then .id ℝ E else 0)

end

/-- Cartan primitive on one-forms (call `H₁.send`), and similarly below. -/
def H₁ : Wavelet (Frm E) E := contract int₁
def H₂ : Wavelet (Two E) (Frm E) := contract int₂
def H₃ : Wavelet (Tri E) (Two E) := contract int₃
def H₄ : Wavelet E (Tri E) := contract int₄

/-! ## Symmetric right inverse to divergence

Kernel for inverting divergence on a pair of currents. For each,

    D_{ij;k}(v) = −v_i v_j ∂_{v_k} μ(v).

This form is particularly simple: the divergence identity follows again
from the fundamental theorem along rays. To see the relation with the
ray formula in ADS, integrate the velocity derivative by parts; differentiating
the v factors gives the two primitive terms and differentiating the input
gives the negative term with two primitives, via their one-dimensional
kernel s. (Here we average also over speeds in a cone.)
-/

open ContinuousLinearMap in
def groutBasis (i j k : Fin 4) : HP →L[ℝ] Tri HP :=
  let m : V 4 →L[ℝ] V 4 := (ContinuousLinearMap.single ℝ (fun _ => ℝ) j).comp (proj k)
  (ContinuousLinearMap.single ℝ (fun _ => HP) i).comp (m.prodMap m)

def grout : Wavelet HP (Tri HP) where
  density v := ∑ i, ∑ j, ∑ k, (v i * (-v j * pd k beatDensity v)) • groutBasis i j k
  cd := ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    ((contDiff_apply ℝ ℝ i).mul ((contDiff_apply ℝ ℝ j).neg.mul
      (beat_cd.pd k (by simp)))).smul contDiff_const
  off v h := by
    have h₁ : IsClosed drumCore := Metric.isClosed_closedBall
    have h₂ : beatDensity =ᶠ[𝓝 v] 0 := by
      filter_upwards [h₁.isOpen_compl.mem_nhds h] with w hw using beat_off w hw
    simp only [h₂.pd_eq, pd_zero, mul_zero, zero_smul, Finset.sum_const_zero]

attribute [irreducible] Wavelet.scale Wavelet.raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
