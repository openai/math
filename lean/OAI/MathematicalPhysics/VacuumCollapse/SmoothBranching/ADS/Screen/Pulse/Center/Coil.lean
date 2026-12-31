module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics

/-!
# Profile classes in the flat center model

Coordinates: `(τ,u)` in short units, `r` spatial radius. Bulk loads are
contravariant densities as in `Tip.chop`; response is a metric
perturbation in these coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave ZoomCalc AxK Ext Tip
open scoped Matrix

variable [Zoom]

/-- Normalized radial ray in end coordinate `x=r/b`. -/
def ray (T : BandSpec) (k : ℤ) (f : SS.Ten) (τ : K) (n : KS2) (x : K) : KMat 4 4 :=
  (T.b * x)^(-k) • f (ktx τ ((T.b * x) • n.1))

/-- Top-degree term, viewed as stationary profile with parameter `τ`. -/
def stem (T : BandSpec) (k : ℤ) (f : SS.Ten) (τ : K) (y : KV 4) : KMat 4 4 :=
  srad y ^ k •
    Neck.coeff 0 (ray T k f τ (KSph.toSph (ksp y))) 0 (K.log (srad y / T.b))

/-- Tensor packet on punctured space, with short-center widths. -/
structure Coil (p : ℝ) (T : BandSpec) (k : ℤ) (v : ℝ) (f : SS.Ten) : Prop where
  lifts : LiftsOn f punctured
  band (r : K) (hr : 0 < r) (n : KS2) : T.string (fun τ => f (ktx τ (r • n.1)))
  radius (τ r : K) (hr : 0 < r) (n : KS2) :
    Hol (fun u : K => f (ktx τ (u • n.1))) (kBall 0 r ∩ relBall p r)
  angle (τ r : K) (hr : 0 < r) (n : KS2) :
    Hol (fun m : KS2 => f (ktx τ (r • m.1))) (kBall p n)
  support (y) (hy : y ∈ punctured) : f y ≠ 0 → Price (-T.β) (srad y)
  symm (y) (hy : y ∈ punctured) : (f y).IsSymm
  even (y) (hy : y ∈ punctured) : EvenAt f y
  price : InTune k v f
  neck (τ n) : Neck.End (ray T k f τ n)

/-- Indicial profile. -/
structure Knot (p : ℝ) (T : BandSpec) (v : ℝ) (k : K → SS.Ten) : Prop where
  lifts : LiftsOn (Function.uncurry k) (Set.univ ×ˢ punctured)
  band (y) (hy : y ∈ punctured) : T.string (fun τ => k τ y)
  chord (τ) : Chord p 0 (k τ)
  price (τ y) (hy : y ∈ punctured) : Price v (k τ y)

/-- Indicial-profile correction constant in space. -/
structure Offset (T : BandSpec) (v : ℝ) (a : K → KMat 4 4) : Prop where
  lifts : Lifts a
  band : T.string a
  symm (τ) : (a τ).IsSymm
  even (τ) : a τ = parityM * a τ * parityM
  price (τ) : Price v (a τ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center
