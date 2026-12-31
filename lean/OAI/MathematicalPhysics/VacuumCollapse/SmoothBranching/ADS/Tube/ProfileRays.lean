module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The moving sheets: notation

For the two concentrated wave families in tube continuation we use the
ray coordinates `chart s`. The reference metric has genuine null rays
with time coordinate, carrying a phase label θ (period 2π) and two
transverse labels y; the sheet itself is y=0. The covector dθ is null.

* We write `beam` for the ray vector and `optic` for dθ. We work on the
  unit spatial torus represented by periodic fields on ℝ⁴; thus these
  fields (and likewise the other three vectors and covectors of the ray
  chart) are defined globally with cutoffs.
* The fields agree with the indicated objects in the full collar of
  radius 0.9r. The `Rod` and `Speck` profiles have exact support in
  the closure of the tube of radius r/2, so these collars afford a good
  margin. See `Seam` for the chart hypotheses and profile bounds; cf.
  ADS. Here we also give vocabulary for sums of
  profiles plus smooth part (`Fog`).
* For a hard phase indexed by charge k, its principal (scaled)
  covector `moment k` is the combination of the optical covectors
  using the scaled winding numbers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

variable {E : Type}

/-! ## Coordinate operations -/

/-- Same time and phase, but on the sheet. -/
def middleRay (z : V 4) : V 4 := tx (z 0) (tx (z 1) 0)

/-- Chart-coordinate periodicity. -/
def RayPer (f : Fld E) : Prop :=
  ∀ z k, f (z + deck k) = f z

/-- Cutoff 1 for transverse norm at most a, zero for transverse norm
at least c, assuming 0≤a<c. -/
def rayCut (a c : ℝ) (z : V 4) : ℝ :=
  ∏ i : Fin 2, Real.smoothTransition ((c^2 - transverse z i ^ 2) / (c^2 - a^2))

variable [Setup]

section
variable [Load]

open Classical in
/-- Write a ray-coordinate field as a spacetime field, setting zero off
the tube. Useful especially under deck-periodicity and an interior support
condition on f. -/
def viaRay [Zero E] (s : Bool) (f : Fld E) : Fld E :=
  fun x => if x ∈ tube s r then f (back s x) else 0

/-- The version inserting a standard cutoff in the outer tenth. -/
def viaCollar [Zero E] [SMul ℝ E] (s : Bool) (f : Fld E) : Fld E :=
  viaRay s fun z => rayCut (0.9*r) (0.95*r) z • f z

/-- Coordinate vector fields, pushed to spacetime. -/
def along (s : Bool) (i : Fin 4) : Fld (V 4) :=
  viaCollar s (pd i (chart s))

/-- Coordinate covectors. -/
def across (s : Bool) (i : Fin 4) : Fld (V 4) :=
  viaCollar s fun z => (jacmat (chart s) z)⁻¹ i

/-- Ray vector -/
def beam (s : Bool) : Fld (V 4) := along s 0

/-- Optical covector -/
def optic (s : Bool) : Fld (V 4) := across s 1

end

/-- In the chart, on-slab in the concentrated core (distance at most
w to subpower losses). Does not depend on the sheet index. -/
def RayCore (z : Hy (V 4)) : Prop :=
  Ev (z ∈ slab ∩ disc r) ∧ Size 1 (transverse z)

/-! ## Charges -/

/-- Pure charge on family s. -/
def Single (s : Bool) (k : Charge) : Prop :=
  k s ≠ 0 ∧ ∀ t : Bool, s ≠ t → k t = 0

/-- In the winding band. -/
def Band [UIdx] (k : Charge) : Prop := ‖k‖ ≤ depth

/-- The joint support region for charge k. -/
def joint [Load] (k : Charge) : Set (V 4) :=
  {x | ∀ s, k s ≠ 0 → x ∈ closure (tube s (r/2))}

/-- Scaled winding number -/
def beat [UIdx] (s : Bool) (k : Charge) : ℝ :=
  w^2 * (winding s (k s) : ℤ)

/-- Principal carrier momentum. -/
def moment [UIdx] [Load] (k : Charge) : Fld (V 4) :=
  ∑ s, beat s k • optic s

/-! ## Profile + smooth part -/

variable [Pick]

/-- Soft field for the averaged equations: sum of profiles on the two
sheets and a smooth-up-to-rate-p term. We record profile size v and
smooth size c separately. The profile estimate with depth j allows
concentration toward the sheet like distance⁻ʲ. -/
def Fog [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (j : ℕ)
    (v c : ℝ) (f : HF E) : Prop :=
  ∃ g h : HF E, Rod p false j v g ∧ Rod p true j v h ∧
    Spot slab p c (f - (g+h))

/-- Depth 0 for lower fields, 1 for the other fields (field line of
the scale table ADS). -/
structure FogVector (p v c : ℝ) (u : HF Split) : Prop where
  iFog : Fog p 0 v c (Split.I ∘ u)
  uFog : Fog p 0 v c (Split.U ∘ u)
  bFog : Fog p 1 v c (Split.b ∘ u)
  aFog : Fog p 1 v c (Split.a ∘ u)

/-- One depth higher for unprojected equations. -/
structure FogSource (p v c : ℝ) (f : HF Res) : Prop where
  eFog : Fog p 1 v c (Res.E ∘ f)
  fFog : Fog p 1 v c (Res.F ∘ f)
  gFog : Fog p 2 v c (Res.G ∘ f)
  hFog : Fog p 2 v c (Res.H ∘ f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
