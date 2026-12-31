module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Defs

/-!
# Stationary inner profile class

Used in the matching argument (ADS qscreen, qpre). Single-end AF
profiles, in inner Cartesian coordinates. Log-Tate coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK

variable [Zoom] {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Reps E R] [Arcs E]

def Ear.ray (T : K) (k : ℤ) (f : KV 4 → E) (n : KS2) (y : K) : E :=
  (T/y)^(-k) • f (ktx 0 ((T/y) • n.1))

/-- Profile of growth order k. Used with price widths `0 ≤ p ≤ w`,
and external radius scale `1 ≤ T`. We require

* stationarity on the (w-enlarged) exterior,
* a Laurent-log expansion starting at growth degree k, where
  `y = T/r` has strictly positive valuation,
* annular regularity with cost w, improved to p on that end. -/
structure Ear (w p : ℝ) (T : K) (k : ℤ) (f : KV 4 → E) : Prop where
  reg : RegAF w f
  sta : ∀ x ∈ extAF w, AxK.StationaryAt f x
  bounded : ∃ q, BoundAF w 0 (-(k:ℝ)) q f
  neck : ∀ n, Neck.End (Ear.ray T k f n)
  wide : ∀ x ∈ extAF w, High 0 (T / srad x) → Hol f (discAF p x)

/-- Leading log coefficient, as a function of direction and log(radius). -/
def Ear.leading (T : K) (k : ℤ) (f : KV 4 → E) (n : KS2) (z : K) : E :=
  Neck.coeff 0 (ray T k f n) 0 (K.log T - z)

/-- Degree k term, for all strictly positive radii. -/
def Ear.top (T : K) (k : ℤ) (f : KV 4 → E) (x : KV 4) : E :=
  srad x ^ k • leading T k f (KSph.toSph (ksp x)) (K.log (srad x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
