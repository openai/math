module

public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# A single leading-frame path

Paper III §§RP.d, RQ.d: geometry through a stack of inclined clocks,
clearances and probes.

Here: estimates requested from the starting deformation. Path is
at fixed label (including any angles). All rates are absolute; for
a relative solver segment the background strain must first be added
back to the rate.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-- Deformation and its time derivative. -/
abbrev Pose := AsymptoticMatrix3 × AsymptoticMatrix3

def A (p : Pose) := p.2 * p.1⁻¹

def ω (p : Pose) := axial (p.1ᵀ * p.2)

/-- A frame history. -/
abbrev Path := 𝓡 → Pose

structure Runs (D : Set 𝓡) (p : Path) : Prop where
  reg : RegularOn p D
  det (t) (ht : t ∈ D) : (p t).1.det = 1
  deriv (t) (ht : t ∈ D) : HasDerivAt (fun u => (p u).1) (p t).2 t

def Static (D : Set 𝓡) (p : Path) (w : AsymptoticVector3) : Prop :=
  ∀ t ∈ D, ω (p t) = w

/-- Column price at depth R; vertical-column allowance Y.
Usually Y=max(R³,B²), B controlling the tilt. -/
structure Bill (R Y h c : ℝ) (F : AsymptoticMatrix3) : Prop where
  hor (i : Fin 3) (hi : i ≠ 2) : ‖F *ᵥ asymptoticUnitVec i‖ ≤ h / R
  ver : ‖F *ᵥ asymptoticUnitVec 2‖ ≤ c * Y / R

/-- Nondegeneracy of the horizontal pair. -/
structure Shape (R Y h c : ℝ) (F : AsymptoticMatrix3) : Prop extends Bill R Y h c F where
  wedge : 1 / (h * R^2) ≤ ‖(F *ᵥ asymptoticUnitVec 0) ⨯₃ (F *ᵥ asymptoticUnitVec 1)‖

/-- Starting-frame price at a time. -/
structure Point (R Y c : ℝ) (p : Pose) : Prop extends Shape R Y c c p.1 where
  strain : ‖A p‖ ≤ c

/-- Comparison for a pair of frames (e.g., shifting spatially). -/
structure Close (R Y ε : ℝ) (p q : Pose) : Prop where
  frame : Bill R Y ε ε (q.1 - p.1)
  rate : Bill R Y ε ε (q.2 - p.2)

/-- A different comparison sufficient at very large depth. -/
def Tracks (p q : Pose) : Prop := ‖q.1 * p.1⁻¹ - 1‖ < 1

structure Air (p : Path) (c : ℝ) : Prop where
  filed : HasLineExtensionBound solo (fun t => (p t).1)
  strain : Fare (fun t => A (p t)) c

def ray (p : Path) (t w : 𝓡) : Path := fun z => p (t + z * w)

/-- Amount of vertical-column loss. -/
abbrev rise (Y r : ℝ) := max (r^3) Y

/-- Starting charge, including some arc legs.
No width constraints here: supplied separately according to stage. -/
structure Seed (S : Sheet 𝓡) (R : 𝓡 → ℝ) (Y c : ℝ) (p : Path) : Prop
    extends Runs S.dom p where
  shape (t) (ht : t ∈ S.dom) : Shape (R t) (rise Y (R t)) c c (p t).1
  day (t) (ht : t ∈ S.dom) (w) (hw : w ∈ S.dir t) : Air (ray p t w) c

/-! ## Price tags for the receipts

Cases:
* base: A19
* ghost: Ghost, both unprojected yaw (in EP) and projected
* clear: Clear, A sector

An epoch first asks for a `Receipt` at each site.
Separately:
* Static vorticity and its orientation on the islands.
* At a pair needed, ask `Neighbors` at each time (or sometimes,
  at extreme depths, just `Tracks`).
-/

inductive Source where
  | base | ghost | clear

section
variable [P : Params]

abbrev price (q : ℚ) := Real.exp (P.B q)
abbrev small (q : ℚ) := Real.exp (P.S q)

namespace Source

/-- Raw cost before P or Q shots. -/
def fee : Source → ℝ
  | .base => price 306.5
  | .ghost => price 330.1
  | .clear => price 351

/-- Vertical encumbrance before shots. -/
def height : Source → ℝ
  | .base | .ghost => 1
  | .clear => Real.exp (0.75 * P.B 800)

/-- Tilt scale. -/
def b : Source → ℝ
  | .base | .ghost => price 360
  | .clear => Real.exp (0.41 * P.B 800)

/-- Raw pair contrast requested through comparisons at the chamber's
caps (and occasionally somewhat larger, e.g. P pure-angle tests).
Used at height b². -/
def contrast : Source → ℝ
  | .base | .ghost => Real.exp (-2.35 * P.B 360)
  | .clear => Real.exp (-0.94 * P.B 800)

end Source

abbrev Receipt (r : Source) (S : Sheet 𝓡) (R : 𝓡 → ℝ) (p : Path) :=
  Seed S R r.height r.fee p

abbrev Neighbors (r : Source) (R : ℝ) (p q : Pose) : Prop :=
  Close R (rise (r.b^2) R) r.contrast p q

end

/-! ## Changing path fees -/

variable {D : Set 𝓡} {p p' : Path}
variable {R Y Y' h h' c c' : ℝ}

lemma A_frame {p : Pose} (hd : p.1.det = 1) : A p * p.1 = p.2 := by
  rw [A, Matrix.mul_assoc, inv_mul_of_det_one hd, Matrix.mul_one]

lemma Point.bound {p : Pose} (h : Point R Y c p) (hd : p.1.det = 1)
    (hR : 1 ≤ R) (hY : 1 ≤ Y) (hc : 1 ≤ c) :
    ‖p‖ ≤ c ^ 2 * Y := by
  have nc := zero_le_one.trans hc
  have pos := mul_nonneg nc (zero_le_one.trans hY)
  have frame : ‖p.1‖ ≤ c * Y := by
    refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_
    by_cases hi : i = 2
    · subst i
      exact h.ver.trans (div_le_self pos hR)
    · exact (h.hor i hi).trans ((div_le_self nc hR).trans (le_mul_of_one_le_right nc hY))
  rw [sq, mul_assoc]
  refine max_le (frame.trans (le_mul_of_one_le_left pos hc)) ?_
  rw [← A_frame hd]
  exact norm_matMul_le_of_le h.strain frame

lemma Bill.relax {F} (hf : Bill R Y h c F) (hR : 0 ≤ R)
    (hh : h ≤ h') (hv : c * Y ≤ c' * Y') : Bill R Y' h' c' F where
  hor i hi := (hf.hor i hi).trans (div_le_div_of_nonneg_right hh hR)
  ver := hf.ver.trans (div_le_div_of_nonneg_right hv hR)

lemma Shape.relax {F} (hf : Shape R Y h c F) (hR : 0 < R)
    (hp : 0 < h) (hh : h ≤ h') (hv : c * Y ≤ c' * Y') :
    Shape R Y' h' c' F where
  toBill := hf.toBill.relax hR.le hh hv
  wedge := (one_div_le_one_div_of_le (by positivity : 0 < h * R ^ 2)
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))).trans hf.wedge

lemma Point.raise {F} (hf : Point R (rise Y R) c F) (hR : 0 < R)
    (hp : 0 < c) (hc : c ≤ c') (hy : Y ≤ Y') :
    Point R (rise Y' R) c' F where
  toShape := hf.toShape.relax hR hp hc (mul_le_mul hc (max_le_max_left _ hy)
    ((pow_nonneg hR.le _).trans (le_max_left ..)) (hp.le.trans hc))
  strain := hf.strain.trans hc

lemma Runs.congr (hp : Runs D p) (hd : IsOpen D) (e : EqOn p' p D) :
    Runs D p' where
  reg := hp.reg.congr e
  det t ht := (e ht).symm ▸ hp.det t ht
  deriv t ht := by
    rw [e ht]
    exact (hp.deriv t ht).congr_of_eventuallyEq
      ((e.eventuallyEq_of_mem (hd.mem_nhds ht)).fun_comp Prod.fst)

lemma Air.congr (hp : Air p c) (e : EqOn p' p slit) :
    Air p' c where
  filed := hp.filed.congr fun _ hz => congrArg Prod.fst (e hz)
  strain := hp.strain.congr fun _ hz => congrArg A (e hz)

lemma Air.mono (hp : Air p c) (hc : c ≤ c') :
    Air p c' :=
  ⟨hp.filed, hp.strain.mono hc⟩

variable {S : Sheet 𝓡} {d : 𝓡 → ℝ}

lemma Seed.point (hp : Seed S d Y c p) {t} (ht : t ∈ S.dom) (hz : 0 ∈ S.dir t) :
    Point (d t) (rise Y (d t)) c (p t) where
  toShape := hp.shape t ht
  strain := by
    simpa only [ray, zero_mul, add_zero] using (hp.day t ht _ hz).strain.bound zero_mem_slit

lemma Seed.congr (hp : Seed S d Y c p) (hd : IsOpen S.dom)
    (step : ∀ t ∈ S.dom, ∀ w ∈ S.dir t, ∀ z ∈ slit, t + z * w ∈ S.dom)
    (e : EqOn p' p S.dom) :
    Seed S d Y c p' where
  toRuns := hp.toRuns.congr hd e
  shape t ht := (e ht).symm ▸ hp.shape t ht
  day t ht w hw := (hp.day t ht w hw).congr fun z hz => e (step _ ht _ hw z hz)

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
