module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core

/-!
# Reduced operators, state polynomials

We group the coordinate formulas to display Laplace principal parts. Besides
the metric `g`, there may be

* a second metric `b` (the background/reference),
* a symmetric covariant two-tensor `h` (metric variation), or
* a one-form `v` (gauge vector, index lowered).

Inputs in this file are **states**, consisting of the value and the arrays
of first and second coordinate derivatives. The formulas are rational in
these entries: polynomial if the inverse metrics at the point are included.
They make sense even without symmetry, or even without commutation of mixed
partials. `redForm`, `waveForm`, `vecForm` give respectively reduced Ricci,
the corresponding wave operator on tensors, and a gauge operator on one-forms
equal to the rough wave operator in vacuum.

All contractions are in spacetime.

Reference: ADS, “A stationary inverse with a regular horizon”; “The stationary
inverse and its four exceptional motions”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section

open EE (half)
open scoped Matrix

abbrev State (ι E : Type) := E × (ι → E) × (ι → ι → E)

abbrev Vec (ι E : Type) := ι → E
abbrev Mx (ι E : Type) := Matrix ι ι E
abbrev VS (ι E : Type) := State ι (Vec ι E)
abbrev MS (ι E : Type) := State ι (Mx ι E)
abbrev Christ (ι E : Type) := ι → ι → ι → E

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [CommRing E] [Algebra ℚ E]

/-- Trace the derivative indices against `u`. -/
def tr {F : Type} [AddCommMonoid F] [SMul E F]
    (u : Mx ι E) (H : ι → ι → F) :=
  ∑ j, ∑ k, u j k • H j k

/-- Bianchi-gauge contraction `B`. It will give **both** gauges: use the current
metric Christoffels on a variation (linear problems); or use reference Christoffels
on current metric minus reference. -/
def gauge (u : Mx ι E) (Γ : Christ ι E) (h : Mx ι E) (dh : ι → Mx ι E) (i : ι) : E :=
  ∑ j, ∑ k, u j k * (dh j k i - half * dh i j k - ∑ l, Γ l j k * h l i)

/-- Derivative array of B. We only require it with zero second derivatives
of its input field. -/
def gaugeD (u : Mx ι E) (dg : ι → Mx ι E) (Γ : Christ ι E) (dΓ : ι → Christ ι E)
    (h : Mx ι E) (dh : ι → Mx ι E) (r i : ι) :=
  gauge (EE.linInv u (dg r)) Γ h dh i -
    ∑ j, ∑ k, u j k * ∑ l, (dΓ r l j k * h l i + Γ l j k * dh r l i)

/-- Symmetric covariant derivative, denoted S. -/
def sym (Γ : Christ ι E) (v : Vec ι E) (dv : ι → Vec ι E) : Mx ι E :=
  Matrix.of fun i j =>
    half * (EE.nablaCov Γ v dv i j + EE.nablaCov Γ v dv j i)

/-- Derivative array of S with zero second derivatives of its input. -/
def symDiff (Γ : Christ ι E) (dΓ : ι → Christ ι E) (v : Vec ι E) (dv : ι → Vec ι E)
    (r : ι) : Mx ι E :=
  sym Γ (dv r) 0 + sym (dΓ r) v 0

def gamma (g : MS ι E) : Christ ι E := EE.christ g.1⁻¹ g.2.1

def dGamma (g : MS ι E) : ι → Christ ι E := EE.dChrist g.1⁻¹ g.2.1 g.2.2

/-- S on B, with current connection for S, background or current for B;
here h has zero second derivatives. -/
def sGauge (g : Mx ι E) (dg : ι → Mx ι E) (b : MS ι E)
    (h : Mx ι E) (dh : ι → Mx ι E) : Mx ι E :=
  sym (EE.christ g⁻¹ dg) (gauge g⁻¹ (gamma b) h dh)
    (gaugeD g⁻¹ dg (gamma b) (dGamma b) h dh)

def wForm (g b : MS ι E) : Vec ι E :=
  gauge g.1⁻¹ (gamma b) (g.1 - b.1) (g.2.1 - b.2.1)

def bForm (g h : MS ι E) : Vec ι E :=
  gauge g.1⁻¹ (gamma g) h.1 h.2.1

def symForm (g : MS ι E) (v : VS ι E) : Mx ι E :=
  sym (gamma g) v.1 v.2.1

/-- Reduced Ricci plus half the leading Laplacian.

To see this formula, write the nonlinear gauge as B, using the background
connection but contracting with the current inverse, applied to the metric
difference. Reduced Ricci is Ricci minus S applied to that gauge. One first
holds the second derivatives of the metric the same as the background's,
giving the first two terms here. Allowing them to change rewards just the
Laplacian. This organization also makes for easy linearization. -/
def redLower (g : Mx ι E) (dg : ι → Mx ι E) (b : MS ι E) : Mx ι E :=
  EE.ricci g⁻¹ dg b.2.2 -
    sGauge g dg b (g - b.1) (dg - b.2.1) +
    (half : E) • tr g⁻¹ b.2.2

/-- Reduced Ricci, `Ric − S w`. -/
def redForm (g b : MS ι E) : Mx ι E :=
  redLower g.1 g.2.1 b - (half : E) • tr g.1⁻¹ g.2.2

def waveLower (g : MS ι E) (h : Mx ι E) (dh : ι → Mx ι E) : Mx ι E :=
  (-2 : E) •
    (EE.linRicci g.1⁻¹ g.2.1 g.2.2 h dh 0 - sGauge g.1 g.2.1 g h dh)

/-- Tensor wave operator, `−2 (linRic(h) − S B h)`. -/
def waveForm (g h : MS ι E) : Mx ι E :=
  tr g.1⁻¹ h.2.2 + waveLower g h.1 h.2.1

def vecLower (g : MS ι E) (v : Vec ι E) (dv : ι → Vec ι E) : Vec ι E :=
  (2 : E) • gauge g.1⁻¹ (gamma g)
    (sym (gamma g) v dv) (symDiff (gamma g) (dGamma g) v dv)

/-- On covectors, `2 B S`. -/
def vecForm (g : MS ι E) (v : VS ι E) : Vec ι E :=
  tr g.1⁻¹ v.2.2 + vecLower g v.1 v.2.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced
