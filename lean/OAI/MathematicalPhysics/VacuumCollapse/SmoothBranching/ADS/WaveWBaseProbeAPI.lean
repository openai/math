module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal

/-!
# Calibration with two gravitational beams

AdS Q. The test that locks the actual quartic form
to the optical-action normalization uses two projected coherent states
on disjoint rays, frequency parameter of one a large power of the other.

See `Tree.ProbeOK` and `Tree.IsCalibrated` for our precise version; in
particular we test also the flipped polarizations, we allow a filter,
and `actualB`, `qOpt` are normalized to a half cycle.

**Proof strategy and comparison to the manuscript:**

* As there we construct localized metric representatives by temporal
  Cartan inversion and patching to radial gauge across a wavelength at
  the wall. A trick here is to exploit a coherent-state deformation:
  we realize the inverse frequency denominator by an **integral over
  an interval**, with rapid decay and no energy cutoff. Our wall
  bounds need not be quite sharp.
* Likewise we reduce to the metric variation of the action on the
  probe, with metric perturbation given by the low-low pair solution;
  delay gives the integral of its null component down the probe ray.
* In the action current / principal symbol step, we shortcut using
  **diffeomorphism covariance**. The metric perturbation can be matched
  pointwise down the ray (away from a small wall cutoff) by an
  affine-periodic gauge. The gauge shift is a time translation, given
  up to cutoff error by minus half the integral of the null component.
  The action test with gauge perturbation is exact by the Ward flux
  pairing.
* We keep the wall-region cutoff at depth a small inverse power of
  frequency; the error estimates again use through-wall localization
  and that there are at most two derivatives in the trilinear action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

class ProbeAPI [OptNorm] [SecNorm] : Prop where
  calibrated : Tree.IsCalibrated actualB qOpt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
