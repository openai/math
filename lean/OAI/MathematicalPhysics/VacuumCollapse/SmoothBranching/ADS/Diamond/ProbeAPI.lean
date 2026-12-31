module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.CommonEmptyTTDec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase

/-!
# Beam localization and time-contraction family

Used in the high-low calibration, ADS `qquartic`. The high
wave has frequency order n = m^(2p), for p large, so its center
on the cylinder is nearly the limiting ray. The low wave has the
same type of bounds with n = m² and a different ray. These rays
are disjoint even after folding at the mirror, by nonvanishing
of the cross invariants. This enables discarding all quartic
terms containing a pointwise product of low and high, in a suitable
choice of localized metric representatives of the waves.

For building representatives, one would like a well-controlled
temporal antiderivative preserving all such localization. Thus
we supply estimates already for a smooth family `u s`: think of
a time-harmonic mode e^(-it(k+3)) of the cylinder frame components
of the graviton field getting multiplied by s^k; integrate in s
and this roughly divides by the frequency.

`ProbeAPI` is the assembly contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Matrix.Norms.Elementwise

/-- Spatial path on the disk for a twistor label (fold at the equator). -/
def path (Z : Delay.Tw) (t : ℝ) : V 3 :=
  let q := (Delay.ray Z t).1.1
  (1 + |q 3|)⁻¹ • imQ q

def n (p m : ℕ) : ℝ := (m : ℝ)^(2*p)

def weight (Z : Delay.Tw) (n s : ℝ) (x : V 4) : ℝ :=
  1 + n * (1-s) + n^(0.49995 : ℝ) * ‖sp x - path Z (x 0)‖

def pair (a : GravOsc) (x : V 4) : CM 3 × CM 3 :=
  let q := ESU.stereo.symm x
  (graviton a q, TT.flip (graviton a) q)

/-- Property of admitting a time contraction with rapid localization. -/
def Contracts (a : ℕ → GravOsc) (Z : Delay.Tw) (p : ℕ) : Prop :=
  ∃ u : ℕ → ℝ → GravOsc,
    (∀ m, u m 1 = a m) ∧
    (∀ m s, Grav.State (u m s)) ∧
    (∀ m, ContDiff ℝ ∞ fun z : ℝ × V 4 => pair (u m z.1) z.2) ∧
    (∀ m (s : ℝ) (x : V 4),
      s • deriv (fun r => pair (u m r) x) s =
        Complex.I • pd 0 (pair (u m s)) x - (3 : ℂ) • pair (u m s) x) ∧
    ∀ k N : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ᶠ m in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ tube,
        jnorm k (pair (u m s)) x * weight Z (n p m) s x ^ N ≤ B * n p m ^ ((k : ℝ) + 2.25)

class ProbeAPI : Prop where
  path_add_pi {Z : Delay.Tw} (h : Delay.Valid Z) (t : ℝ) :
    path Z (t + Real.pi) = -path Z t
  path_disk (Z : Delay.Tw) (t : ℝ) :
    path Z t ∈ disk

  path_sep {C : Tree.Pr} {ξ : V 4} (h : Tree.ProbeOK C ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ ‖path (0, ξ) t - path (C.2, 0) t‖

  contracts_low {b : V 4} (h : Tree.rad b ≠ 0) (s : Bool) :
    Contracts (Tree.low (Tree.mirror s b)) (b, 0) 1
  contracts_high {a ξ : V 4} {p : ℕ}
      (hp : 100000 ≤ p) (hh : Tree.Horizontal a ξ) (h : Tree.rad ξ ≠ 0) (s : Bool) :
    Contracts (Tree.high (Tree.mirror s a) (Tree.mirror s ξ) p) (0, ξ) p

export ProbeAPI (path_add_pi path_disk path_sep contracts_low contracts_high)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
