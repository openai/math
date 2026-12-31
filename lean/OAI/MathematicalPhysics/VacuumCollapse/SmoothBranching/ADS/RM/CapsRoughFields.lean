module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation

/-!
# Wall fields

More definitions for the two-lane calculus:

* `vf…` vector fields and helpers.
* `wallDiv` for factoring out the coordinate vanishing at the wall.
* `Sewn`, strengthening `Paired` to match smooth completions across the wall.
* `mulY`, a multiplier used with conormal fields.

See also Rough.Defs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra Matrix

/-! ## Vector fields in the canonical frame -/

variable {E : Type}

/-- Differentiate along a vector field. -/
def vfDer [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ESU → V 4) (f : ESU → E)
    (p : ESU) : E :=
  ∑ i, v p i • Ederiv i f p

/-- Divergence. -/
def vfDiv (v : ESU → V 4) (p : ESU) : ℝ :=
  ∑ i, Ederiv i (fun q => v q i) p

/-- Bracket in the right frame. -/
def vfBracket (v w : ESU → V 4) (p : ESU) : V 4 :=
  vfDer v w p - vfDer w v p -
    (2 : ℝ) • vecT 0 (cross3 (space (v p)) (space (w p)))

/-- Mirror pullback of a vector field. -/
def vfMirror (v : ESU → V 4) (p : ESU) : V 4 :=
  (ESU.mirrorRot p)ᵀ *ᵥ v (ESU.mirror p)

/-! ## Vanishing on the wall -/

open Filter Topology in
/-- Divide by z, with removable-singularity convention on the wall. -/
def wallDiv [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) (p : ESU) : E :=
  if ESU.z p = 0 then
    limUnder (𝓝[{q | ESU.z q ≠ 0}] p) (fun q => (ESU.z q)⁻¹ • f q)
  else (ESU.z p)⁻¹ • f p

variable {I J : Type}

/-- Multiply by z. -/
def wallOp [Period] : COp I I :=
  scalarOp (fun p => (ESU.z p : ℂ))

section
variable [HPeriod]

/-- An error class between smooth operators. Each gained factor of z
allows losing one operator order. Recursively, at order m, we allow a
finite sum of z^j times smooth operators of order m+j. The size A
controls each term after factoring out the power of z. -/
inductive SeamErr (b : Budget) (A : Hy ℝ) : ℝ → Hy (COp I J) → Prop where
  | remainder {m} {X : Hy (COp I J)}
      (hx : Smooth b A m X) : SeamErr b (@A) m X
  | mul {m} {X : Hy (COp I J)}
      (hx : SeamErr b (@A) (m + 1) X) : SeamErr b (@A) m (wallOp ⊚ X)
  | add {m} {X Y : Hy (COp I J)}
      (hx : SeamErr b (@A) m X) (hy : SeamErr b (@A) m Y) : SeamErr b (@A) m (X + Y)
  | congr {m} {X Y : Hy (COp I J)}
      (hx : SeamErr b (@A) m X) (e : Ev (X = Y)) : SeamErr b (@A) m Y

/-- Pairing with smooth side completions which also agree up to a
`SeamErr`. This through-wall compatibility is convenient for obtaining
principal symbols matching on the wall. -/
structure Sewn (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane)
    (k : ℕ) (X : Hy (COp I J)) (Y : Hy (Bool → COp I J)) : Prop
    extends Paired b A m i j k X Y where
  seam : SeamErr b A (m - k) (Y true - Y false)

end

/-- Multiplication by the i-th physical component of y. Used for y
with wall-conormal regularity but possibly no normal regularity; with
one full smoothing on the right this is well-behaved. -/
def mulY [Period] (i : I) (y : CField I) : COp J J :=
  scalarOp (fun p => toFn y p i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
