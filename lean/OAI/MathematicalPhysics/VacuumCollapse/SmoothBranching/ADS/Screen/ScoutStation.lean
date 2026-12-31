module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps

/-!
# Linear collar tomography at stationarity

API at the heart of the collar measurement argument (ADS).
Stationary Jacobi fields of controlled growth, satisfying the screen rows,
are determined modulo gauge by finitely many collar tests. We give this
principle quantitatively in the zoom field. It will be used more than once;
in particular we will apply it at individual time degrees of a finite
polynomial expansion.

Our tests are paired with variations of the Gaussian readings (`os`).
For the proof we'll take a sufficiently large but fixed low-angular band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc AxK Ext SS Kiosk

variable [Zoom]

namespace Spy

/-- Change of the two radial observations. -/
def changeOs (w : ℝ) (p : Pilot) (h : Ten) (T : K) (i : Fin 2) (n : KS2) : KMat 4 4 :=
  difZ (fun t : K => os w (p.g + t • h) T i n) 0 1

structure Tests where
  n : ℕ
  test : Fin n → KS2 → KMat 4 4
  ok : ∀ i, GoodTest (test i)

/-- Linear measurements. -/
def Tests.listen (J : Tests) (p : Pilot) (h : Ten) (T : K) (i : Fin 2) (j : Fin J.n) : K :=
  ∫ᶻ n, EE.pair (J.test j n) (changeOs p.width p h T i n) ∂kArea2

/-- One-sided overlap region for testing smallness (assume `w > 0`). -/
def nook (w : ℝ) : Set (KV 4) :=
  {x ∈ extAF w | High (-w) x}

structure Growth (w : ℝ) (k : ℤ) (h : Ten) (b : Knob) : Prop where
  ear : Ear w w 1 k h
  symm : ∀ x ∈ extAF w, (h x).IsSymm
  even : ∀ x ∈ extAF w, EvenAt h x
  reg : RegularZ w b.1 Set.univ
  parity : ∀ n, b.1 (-n) = b.1 n
  fixed : b.2 = 0

/-- Errors/residuals at instant T. -/
structure QuietAt (J : Tests) (p : Pilot) (h : Ten) (b : Knob) (T : K) (q : ℝ) : Prop where
  bulk : ∀ x ∈ nook p.width, x 0 = T → Price q (A p h x)
  gap : ∀ n, Price q (Kin.clin p h b T n)
  reply : ∀ n, Price q ((Kin.reply p h b T).point n)
  listen : ∀ i j, Price q (J.listen p h T i j)

/-- Stationary gauge generator with growth and price control. -/
structure Rod (w : ℝ) (k : ℤ) (e : ℝ) (X : Vec) : Prop where
  ear : Ear w w 1 k X
  even : ∀ x ∈ extAF w, X (parity x) = parity (X x)
  screen : ∀ T n, X (Kin.face T n) = 0
  bound : BoundAF w 0 (-(k : ℝ)) e X

def toll (w : ℝ) := 10^8 * w

def Detects (J : Tests) (p : Pilot) : Prop :=
  ∀ {k : ℤ} {h : Ten} {b : Knob} {e q : ℝ},
  0 ≤ k → k ≤ 4 → e ≤ q →
  Growth p.width k h b → (∀ x ∈ nook p.width, Price e (h x)) →
  QuietAt J p h b 0 q →
  (∀ n, Price (q - toll p.width) (b.point n)) ∧
    ∃ X : Vec, Rod p.width (k+1) (e - toll p.width) X ∧
      ∀ x ∈ nook p.width, Price (q - toll p.width) (h x - L p X x)

end Spy

open Spy

class SpyTheory : Prop where
  detection : ∀ [Zoom] {p : Pilot}, p.Good → 0 < p.width → ∃ J, Detects J p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
