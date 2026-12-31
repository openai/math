module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInput
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

/-!
# Field operators: variations, auxiliary waves, unmodified Einstein (V E1)

Each of Frozen, Law has operations
* `linC`, `linStress`, `linF`: variations around background g
  with respect to the metric; for Law these include variations of the feedbacks.
* `xF`, `cF`: X and C wave accelerations, as residuals; for the X wave
  we use vector components, and vary only gauge feedback (not scale feedback).
  (See `Raw.xFirst` etc. for versions where the tension can be omitted, EAux.)

We also have operators for the physical Einstein stress alone and its divergence.
As elsewhere, geometric and linear interpretations presume regularity of
inputs, a suitable metric and feedback, and when called for `z = dℓ`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

def normalizer (g : Ten ℝ) : ℝ := (unpack (invTen g) 0 0)⁻¹
def Inp.u (j : Inp ℝ) : Ten ℝ := invTen j.g
def Inp.r (j : Inp ℝ) : ℝ := normalizer j.g

namespace Frozen

instance : Zero Frozen := ⟨⟨0, 0, 0⟩⟩

variable (s : Frozen)

def data (x : X 4) : Data ℝ := Data.mk (s.a x) (grad4 s.a x) (s.lam x) (s.f x)

/-- Local jets (metric and data slots). -/
def input (g : TenF) (x : X 4) : Inp ℝ :=
  Inp.mk (g x) (grad4 g x) (hes4 g x) (s.data x)

/-- Einstein stress (depends only on the z part of settings, for regular fields). -/
def ein (g : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.ein j.u

/-- Stress divergence (depends only on z). -/
def div (g h : TenF) (x : X 4) : X 4 :=
  let j := s.input g x
  Raw.div j.u (Raw.gamma j.u (Raw.physD j.g j.p j.z)) (h x) (grad4 h x)

/-! ### Variations, allowing also the settings to vary -/

def varEin (g : TenF) (ds : Frozen) (h : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.linEin j.u (ds.input h x)

def varC (g : TenF) (ds : Frozen) (h : TenF) (x : X 4) : X 4 :=
  let j := s.input g x
  j.linC j.u (ds.input h x)

def varStress (g : TenF) (ds : Frozen) (h : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.linStress j.u (ds.input h x)

def varF (g : TenF) (ds : Frozen) (h : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.linF j.u j.r (ds.input h x)

/-! ### Fixed settings -/

def linEin (g h : TenF) : TenF := s.varEin g 0 h

def linC (g h : TenF) : VecF := s.varC g 0 h

def linStress (g h : TenF) : TenF := s.varStress g 0 h

/-- Local reduced linearization in acceleration form. -/
def linF (g h : TenF) : TenF := s.varF g 0 h

def xF (g : TenF) (v : VecF) (x : X 4) : X 4 :=
  let j := s.input g x
  j.xF j.u j.r (v x) (grad4 v x) (hes4 v x)

def cF (g : TenF) (c : VecF) (x : X 4) : X 4 :=
  let j := s.input g x
  j.cF j.u j.r (c x) (grad4 c x) (hes4 c x)

end Frozen

namespace Law

variable (s : Law)

/-- Response before constraint feedback. -/
def varPre (g h : TenF) : Frozen where
  a := s.ia h
  lam x := 2 * (s.pre g).lam x * s.ilog h x
  f := s.cap h

def linC (g h : TenF) : VecF :=
  (s.pre g).varC g (s.varPre g h) h

/-- All responses. -/
def varFreeze (g h : TenF) : Frozen :=
  {s.varPre g h with f := s.cap h - s.ic (s.linC g h)}

def linStress (g h : TenF) : TenF :=
  (s.freeze g).varStress g (s.varFreeze g h) h

/-- Reduced linearization in acceleration form, including feedback. -/
def linF (g h : TenF) : TenF :=
  (s.freeze g).varF g (s.varFreeze g h) h

/-- Acceleration residual for auxiliary X wave. This holds scale feedback fixed. -/
def xF (g : TenF) (v : VecF) (x : X 4) : X 4 :=
  (s.freeze g).xF g v x +
  normalizer (g x) • Raw.mv (invTen (g x)) (Raw.b (s.ia (s.J g v) x))

/-- Acceleration residual for auxiliary C wave. -/
def cF (g : TenF) (c : VecF) (x : X 4) : X 4 :=
  (s.freeze g).cF g c x -
  (2 * normalizer (g x)) • (s.freeze g).div g (s.ic c) x

end Law

/-! ## Physical Einstein API -/

def Frozen.ofScale (ell : ScalF) : Frozen where
  a x := Raw.aux (grad4 ell x) 0 0 0
  lam := 0
  f := 0

/-- Physical metric = square-scale times rescaled metric. -/
def physical (ell : ScalF) (g : TenF) : TenF :=
  fun x => Real.exp (2 * ell x) • g x

def einPhys (ell : ScalF) (g : TenF) : TenF :=
  (Frozen.ofScale ell).ein g

def linEinPhys (ell : ScalF) (g h : TenF) : TenF :=
  (Frozen.ofScale ell).linEin g h

def divPhys (ell : ScalF) (g h : TenF) : VecF :=
  (Frozen.ofScale ell).div g h

def JPhys (ell : ScalF) (g : TenF) (v : VecF) : TenF :=
  (Frozen.ofScale ell).J g v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
