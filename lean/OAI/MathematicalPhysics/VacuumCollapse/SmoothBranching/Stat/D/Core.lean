module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

/-!
# Raw data for cylinder statistics

Field aliases and basic scales used throughout the statistical wave
construction on the cylinder (V.D). The gas-era data are also needed on
the rendering side. We work on the whole cover; the finite echo period
concerns the macro data. The dyadic inputs represent low through moderately
high components of a correction. The statistics are to work simultaneously
on a whole ball of corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Render
open scoped Matrix.Norms.Elementwise

/-- Macro data: metric `g`, brightness seed `launch`, cap `stress`, gauge `block`. -/
abbrev Core := Render.Data

abbrev Core.g (d : Core) := d.1.1
abbrev Core.launch (d : Core) := d.1.2
abbrev Core.stress (d : Core) := d.2.1
abbrev Core.block (d : Core) := d.2.2

/-- Equivalence for purposes of generating statistics nearby.
Only requires values; stronger agreement of derivatives can be recovered
using smoothness. -/
structure Nudge [Freq] (d d' : Hy Core) : Prop where
  g : d.g ≋ d'.g
  launch : Function.uncurry d.launch ≋ Function.uncurry d'.launch
  stress : d.stress ≋ d'.stress
  block : d.block ≋ d'.block

/-! ## Scales (V.D0) -/

/-- Glancing omission exponent in the short-symbol comparison. -/
def theta : ℝ := 0.000001

/-- Small relative even to `theta`. -/
def gap : ℝ := 0.000000001

/-- Positive Sobolev residue. -/
def sExp : ℝ := 0.505

/-- At high frequency q, raw equation error budget gets a factor q^dExp. -/
def dExp : ℝ := 0.465

def dyFreq (i : ℕ) : ℝ := 2 ^ i

/-- A soft/hard interface just below the main wave frequencies. -/
def knee (N : ℝ) := N ^ (1 - gap)

/-- Remaining parameters: `ag` bounds the threshold for very low
frequencies, chosen first (to allow for gas estimates).
`δ` is a still smaller power. All exponents in the construction
are absolutely standard. -/
def GoodAg (ag : ℝ) : Prop := 0 < ag ∧ ag < gap

def GoodDelta (ag δ : ℝ) : Prop := 0 < δ ∧ δ < ag / 1000000000

/-- Size of the whole metric correction budget (not including waves). -/
def radius (N δ : ℝ) := N ^ (-1 - δ)

/-- Maximal cutoff allowed on the high input frequencies. -/
def topFreq (N δ : ℝ) := N ^ (1 + δ / 10000)

/-! ## Dyadic input -/

/-- A dyadic array of metric increments; also a variation of the launch. -/
abbrev Parts := (ℕ → Tensor) × Launch

instance : Dilate (ℕ → Tensor) where
  dilate a := LinearMap.pi fun i => dilate a ∘ₗ LinearMap.proj i
  dilate_one x := funext fun i => dilate_one (x i)
  dilate_mul a b x := funext fun i => dilate_mul a b (x i)

namespace Parts

def slot (i : ℕ) : Parts →ₗ[ℝ] Tensor :=
  LinearMap.proj i ∘ₗ LinearMap.fst ..

def v (N : ℝ) : Parts →ₗ[ℝ] Tensor :=
  ∑ i ∈ blocks N, slot i

def through (N cutoff : ℝ) : Parts →ₗ[ℝ] Tensor :=
  ∑ i ∈ (blocks N).filter (fun i => dyFreq i ≤ cutoff), slot i

def w (N : ℝ) : Parts →ₗ[ℝ] Tensor := through N (knee N)

def lo (N ag : ℝ) : Parts →ₗ[ℝ] Tensor := through N (N ^ ag)

theorem slot_apply (i : ℕ) (p : Parts) : slot i p = p.1 i := rfl

theorem v_apply (N : ℝ) (p : Parts) : v N p = ∑ i ∈ blocks N, p.1 i := by
  rw [v, LinearMap.sum_apply]
  rfl

theorem through_apply (N cutoff : ℝ) (p : Parts) :
    through N cutoff p = ∑ i ∈ (blocks N).filter (fun i => dyFreq i ≤ cutoff), p.1 i := by
  rw [through, LinearMap.sum_apply]
  rfl

theorem v_scroll (N : ℝ) (j : ℤ) (p : Parts) : v N (scroll j p) = scroll j (v N p) := by
  rw [v_apply, v_apply, map_sum]
  rfl

theorem through_scroll (N cutoff : ℝ) (j : ℤ) (p : Parts) :
    through N cutoff (scroll j p) = scroll j (through N cutoff p) := by
  rw [through_apply, through_apply, map_sum]
  rfl

theorem w_scroll (N : ℝ) (j : ℤ) (p : Parts) : w N (scroll j p) = scroll j (w N p) :=
  through_scroll ..

theorem lo_scroll (N ag : ℝ) (j : ℤ) (p : Parts) :
    lo N ag (scroll j p) = scroll j (lo N ag p) :=
  through_scroll ..

end Parts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
