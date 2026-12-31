module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Nominal

/-!
# Supported stress transport

Right inverses for the divergence of contravariant symmetric tensor
densities on stationary axially symmetric geometries. We impose support
in a prescribed region (possibly very thin). See the geometry in
`Basin`/`Terminal`.

There are two operators. Vertical transport is cheap, even with
concentration. Path transport is more flexible and pays inverse powers
of the clearance. Use it on small errors, with a good nominal geometry.

This file describes the operators by their properties:

* support, right inversion;
* low Hölder estimates (to contract in);
* vertical projection identity (for changing the metric);
* high frequency estimates through every fixed number of derivatives,
  to upgrade regularity and retain raw isotropic widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc Ultra EE.Spot
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Transport

def SafeMetric [Respond] (h : ℝ) (g : FieldM) : Prop :=
  ∃ a Λ S H, Safe h a Λ S H ∧ g = cr h a Λ S H

abbrev Op := FieldV →ₗ[ℝ] FieldM

/-- Data for the two right inverses and a cutoff. -/
structure Kit where
  J : FieldM → Op
  I : (h θ : ℝ) → (W D : Set (V 4)) → FieldM → Op
  cutoff : ℝ

/-- Properties for a fixed scale, cost, region and metric. -/
structure Works (h cost : ℝ) (W : Set (V 4)) (g : FieldM) (L : Op) : Prop where
  solves {f} : SourceV f → Function.support f ⊆ W →
    SourceM (L f) ∧ Function.support (L f) ⊆ W ∧ divDen g (L f) = f
  bound {f C} : SourceV f → Function.support f ⊆ W →
    Y 0.01 h C f → Y 0.01 h (cost * C) (L f)

/-- Low-norm properties. The projection identity is useful to obtain
Lipschitz estimates with respect to the connection. -/
structure LowWorks [Respond] (k : Kit) (h : ℝ) : Prop where
  vertical {D g} :
    Terminal D → SafeMetric h g →
    Works h (h ^ (-0.0001 : ℝ)) D g (k.J g)
  project {D g g' f} :
    Terminal D → SafeMetric h g → SafeMetric h g' →
    SourceV f → Function.support f ⊆ D →
    SourceV (divDen g (k.J g' f)) →
    k.J g (divDen g (k.J g' f)) = k.J g' f
  path {a θ W D gd} :
    Basin h θ W D → NomCap h a θ gd →
    Works h (θ ^ (-(tieLoss : ℝ) / 2)) W gd (k.I h θ W D gd)

/-!
### Runaway estimates

The following are only needed in a hypothetical runaway regime. One
uses a zoom in which the putative largest derivative (among positive
orders up to some n, and normalized by order) has negative price -w
while the data have a strictly better rate.

`Fits` records estimates through order n on this scale; `Wins` means
there is slack at positive orders. The path operator **turns Fits into
Wins**, a smoothing effect.
-/

section
variable [Zoom] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Fits (n : ℕ) (w : ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ (x : Hy (V 4)) (j : ℕ), j ≤ n →
    ‖iteratedFDeriv ℝ j f x‖ ≲[thin] stepR (-j*w)

def Wins (n : ℕ) (w : ℝ) (f : Hy (V 4 → E)) : Prop :=
  Fits n w f ∧
  ∀ (x : Hy (V 4)) (j : ℕ), 1 ≤ j → j ≤ n →
    ‖iteratedFDeriv ℝ j f x‖ ≺[thin] stepR (-j*w)

/-- Enough to win for connection coefficients near the terminal. -/
def SlowMetric (n : ℕ) (w : ℝ) (g : Hy FieldM) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) →
  ∀ j : ℕ, 1 ≤ j → j ≤ n →
    ‖iteratedFDeriv ℝ (j+1) g x‖ ≺[thin] stepR (-j*w)

end

structure Good [Respond] (k : Kit) : Prop where
  pos : 0 < k.cutoff
  low {h} : 0 < h → h < k.cutoff → LowWorks k h
  vertical [Zoom] {h : Hy ℝ} {D : Hy (Set (V 4))} {g : Hy FieldM}
      {f : Hy FieldV} {n : ℕ} {w : ℝ} :
    Ev (0 < h ∧ h < k.cutoff ∧ Terminal D ∧ SafeMetric h g ∧
      SourceV f ∧ Function.support f ⊆ D) →
    0 < w →
    SlowMetric n w g → Wins n w f → Wins n w (k.J g f)
  path [Zoom] {h a θ : Hy ℝ} {W D : Hy (Set (V 4))} {gd : Hy FieldM}
      {f : Hy FieldV} {n : ℕ} {w : ℝ} :
    Ev (0 < h ∧ h < k.cutoff ∧ Basin h θ W D ∧ NomCap h a θ gd ∧
      SourceV f ∧ Function.support f ⊆ W) →
    0 < w → 1 ≲[thin] θ → RateZ gd kBelt 0 0 →
    Fits n w f → Wins n w (k.I h θ W D gd f)

end Transport

class TransportTheory [Respond] : Prop where
  exists_good : ∃ k, Transport.Good k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
