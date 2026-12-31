module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior

/-!
# Linear symplectic form at the empty solution

Compare ADb4. We implement charge comparison using the Cartan
description of the action and symplectic current throughout.
At the linearized level we have a symplectic pairing
`sympl`: integrate the current over half a spatial sphere.
Two useful facts:
* `sympl` is conserved between solutions obeying the tangential
  boundary condition, including in split variables.
* In unsplit variables `sympl` admits a bound just in terms of
  slice L² norms of the field strengths.

Here `Legato` describes enough of the linearized equations.
`Plain`: unsplit case (potential set to zero).
We work with real fields in both cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set CEFE Action
open scoped Real ContDiff
open scoped FastInstances FastInstances.Normed

/-- Equations for symplectic conservation. -/
structure Legato (I : Set ℝ) (v : ESU → Phase) : Prop where
  smooth : ∀ p ∈ iSlab I, CmAt ESU ∞ v p
  wall : ∀ p ∈ iSlab I, ESU.z p = 0 → pull₁ (tangent p) (v p).a = 0
  curvature : ∀ p ∈ iSlab I,
    connDiff (fun q => (v q).a) p = -Generator.pCoord (ESU.I₀ p) ((v p).plane 1)
  dual : ∀ p ∈ iSlab I, (v p).b = Generator.bCoord (ESU.I₀ p) ((v p).plane 1)
  closed : ∀ p ∈ iSlab I, connDiff₂ (fun q => (v q).b) p = 0

structure Plain (I : Set ℝ) (v : ESU → Phase) : Prop extends Legato I v where
  c_zero : ∀ p ∈ iSlab I, (v p).c = 0

/-- Slice integrand without normalization. -/
def chord (x y : Phase) : ℝ := moment y.a x.b 0 - moment x.a y.b 0

def sympl (t : ℝ) (v w : ESU → Phase) : ℝ :=
  2 * bias * ∫ q in {q | 0 ≤ S3.z q}, chord (v (t, q)) (w (t, q)) ∂area3

/-- Slice L² norm. -/
def northL2 {E : Type*} [Norm E] (t : ℝ) (f : ESU → E) : ℝ :=
  √(∫ q in {q | 0 ≤ S3.z q}, ‖f (t, q)‖ ^ 2 ∂area3)

section
variable {I J : Set ℝ} {v : ESU → Phase}

theorem Legato.mono (hv : Legato I v) (h : J ⊆ I) : Legato J v :=
  ⟨fun p hp => hv.smooth p ⟨h hp.1, hp.2⟩, fun p hp => hv.wall p ⟨h hp.1, hp.2⟩,
   fun p hp => hv.curvature p ⟨h hp.1, hp.2⟩, fun p hp => hv.dual p ⟨h hp.1, hp.2⟩,
   fun p hp => hv.closed p ⟨h hp.1, hp.2⟩⟩

theorem Plain.mono (hv : Plain I v) (h : J ⊆ I) : Plain J v :=
  ⟨hv.toLegato.mono h, fun p hp => hv.c_zero p ⟨h hp.1, hp.2⟩⟩

end

/-- Basic symplectic API. -/
class Symphony : Prop where
  time {s t v w} (hst : s ≤ t) (hv : Legato (Icc s t) v) (hw : Legato (Icc s t) w) :
    sympl s v w = sympl t v w

  sympl_bound : ∃ C : ℝ, 0 < C ∧ ∀ {t v w}, Plain {t} v → Plain {t} w →
    |sympl t v w| ≤ C * northL2 t (fun p => (v p).F) * northL2 t (fun p => (w p).F)

  zero (I) : Plain I 0
  add {I v w} (hv : Legato I v) (hw : Legato I w) : Legato I (v + w)
  sub {I v w} (hv : Legato I v) (hw : Legato I w) : Legato I (v - w)
  smul {I v} (hv : Legato I v) (c : ℝ) : Legato I (c • v)
  plain_add {I v w} (hv : Plain I v) (hw : Plain I w) : Plain I (v + w)
  plain_sub {I v w} (hv : Plain I v) (hw : Plain I w) : Plain I (v - w)
  plain_smul {I v} (hv : Plain I v) (c : ℝ) : Plain I (c • v)

  chord_bil : IsBilinearMap ℝ chord
  skew (t v w) : sympl t v w = -sympl t w v
  congr {t v w v' w'} (hv : EqOn v v' (iSlab {t})) (hw : EqOn w w' (iSlab {t})) :
    sympl t v w = sympl t v' w'
  zero_left (t w) : sympl t 0 w = 0
  zero_right (t v) : sympl t v 0 = 0
  add_left {t v v' w} (hv : Legato {t} v) (hv' : Legato {t} v') (hw : Legato {t} w) :
    sympl t (v + v') w = sympl t v w + sympl t v' w
  add_right {t v w w'} (hv : Legato {t} v) (hw : Legato {t} w) (hw' : Legato {t} w') :
    sympl t v (w + w') = sympl t v w + sympl t v w'
  sub_left {t v v' w} (hv : Legato {t} v) (hv' : Legato {t} v') (hw : Legato {t} w) :
    sympl t (v - v') w = sympl t v w - sympl t v' w
  sub_right {t v w w'} (hv : Legato {t} v) (hw : Legato {t} w) (hw' : Legato {t} w') :
    sympl t v (w - w') = sympl t v w - sympl t v w'
  smul_left (t v w) (c : ℝ) : sympl t (c • v) w = c * sympl t v w
  smul_right (t v w) (c : ℝ) : sympl t v (c • w) = c * sympl t v w

  /-- Constructor from a variation with vanishing residual slope. -/
  plain_of_variation {I v}
      (h : ∀ p ∈ iSlab I, ∃ path, Geo.Variation 0 path v p 0) :
    Plain I v

  /-- Constructor from the linearized equation and algebraic relation.
  We need the latter on an open interval to differentiate. -/
  legato_of_linear {I : Set ℝ} (hI : IsOpen I) {v : ESU → Phase}
      (smooth : ∀ p ∈ iSlab I, CmAt ESU ∞ v p)
      (wall : ∀ p ∈ iSlab I, ESU.z p = 0 → pull₁ (tangent p) (v p).a = 0)
      (dual : ∀ p ∈ iSlab I, (v p).b = Generator.bCoord (ESU.I₀ p) ((v p).plane 1))
      (lin : ∀ p ∈ iSlab I, HasDerivAt (fun t : ℝ => residual (t • v) p) 0 0) :
    Legato I v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
