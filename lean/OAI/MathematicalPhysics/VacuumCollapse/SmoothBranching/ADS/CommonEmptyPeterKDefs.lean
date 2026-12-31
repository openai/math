module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Angular spectra in zoom calculus

S² spectral projectors and S³ sine. Conventions match
`Empty.Peter.Defs`, with the spectral label now an integer
in the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Zoom]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

namespace KS2

open Classical in
/-- Degree n Legendre polynomial, used on [−1,1].
Zero out-of-range in n. Values are not intended for general x outside
the interval: the polynomial could grow super-polynomially there. -/
def legendre (n x : K) : K :=
  if h : ∃ i : Hy ℕ, Reads n (↑i) then
    if x ∈ Set.Icc (-1) 1 then
      K.of (S2.legendre h.choose (max (-1) (min (rep x) 1)))
    else K.of (S2.legendre h.choose (rep x))
  else 0

def kernel (n : K) (x y : KS2) : K :=
  (2*n+1) * legendre n (x.1 ⬝ᵥ y.1)

def project (n : K) (f : KS2 → B) (x : KS2) : B :=
  ∫ᶻ y, kernel n x y • f y ∂kProb2

def HasDegree {S : Type} [Reps B S] (n : K) (f : KS2 → B) : Prop :=
  Lifts f ∧ project n f = f

def lap (f : KS2 → B) : KS2 → B :=
  ∑ i, kRderiv i (kRderiv i f)

def multiplier (a : K → K) (f : KS2 → B) (x : KS2) : B :=
  ∫ᶻ n, a n • project n f x ∂gridZ

/-- Inverse to `lap + l(l+1)` modulo a resonance. -/
def rev (l : ℕ) : (KS2 → B) → KS2 → B :=
  multiplier (fun n => (l*(l+1) - n*(n+1))⁻¹)

end KS2

namespace KS3

def lap (f : KS3 → B) : KS3 → B :=
  ∑ i, kQderiv i (kQderiv i f)

def sine (t : K) (f : KS3 → B) (q : KS3) : B :=
  t.sin • ∫ᶻ n, f (polar (-t) n * q) ∂kProb2

def slopeSine (t : K) (f : KS3 → B) (q : KS3) : B :=
  difZ (fun s => sine s f q) t 1

end KS3

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
