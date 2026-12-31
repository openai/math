module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Stationary Kerr: Cartan connection and Weyl curvature

`rawLC` has zero scale one-form.
`raw` has scale tractor `I` independent of parameters.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE
open scoped Matrix

variable (p z : V 4)

/-- Outgoing null. -/
def L : V 4 := tx 1 (ang z)

/-- Incoming null. -/
def N : V 4 := (2:ℝ)⁻¹ • tx 1 (-ang z)

def J (w : V 3) : V 3 := ang z ⨯₃ w

def f (r : ℝ) : ℝ := (1 + s p r) / b p r

def k : ℝ := (1 - s p (x z)) / (2 * q p z)

def d : ℝ := D p (x z) / (2 * q p z)

def α (u : V 4) : ℝ :=
  f p (x z) * θ p z u + q p z * fderiv ℝ x z u

def β (u : V 4) : ℝ :=
  k p z * θ p z u - b p (x z) / 2 * fderiv ℝ x z u

def γ (u : V 4) : V 3 :=
  δ p z u + c p z • J z (δ p z u)

/-- Principal coframe. -/
def E (u : V 4) : V 4 :=
  α p z u • N z + β p z u • L z + tx 0 (γ p z u)

def psiRe : ℝ := mass p / q p z ^ 3 * (1 - 3 * c p z ^ 2)
def psiIm : ℝ := mass p / q p z ^ 3 * (c p z ^ 3 - 3 * c p z)

def quad (w : V 3) : V 3 := (3 * (ang z ⬝ᵥ w)) • ang z - w

/-- Divided Weyl curvature action in principal frame. -/
def psi (W : LorAlg) : LorAlg :=
  let M : LorAlg := (quad z W.1, quad z W.2)
  psiRe p z • M + psiIm p z • M.dual

def curvature (u w : V 4) : LorAlg := psi p z (skew (E p z u) (E p z w))

def rForm : Two LorAlg :=
  two fun i j => curvature p z (Pi.single i 1) (Pi.single j 1)

def Uminus : V 3 := (q p z)⁻¹ • v p z

def Uplus : V 3 :=
  ((1 - c p z ^ 2) / q p z) • Uminus p z +
  (2 * c p z / q p z) • J z (Uminus p z)

def tStar : ℝ := μ p z / q p z

def k' : ℝ :=
  -(deriv (s p) (x z) / (2 * q p z)) - 2 * c p z * tStar p z * k p z

def d' : ℝ :=
  (x z * spinSq p - mass p) / q p z - 2 * c p z * tStar p z * d p z

def h (u : V 4) : ℝ :=
  - k' p z * α p z u - deriv (f p) (x z) * β p z u -
  x z * (Uminus p z ⬝ᵥ γ p z u)

def τ (u : V 4) : ℝ :=
  2 * f p (x z) * tStar p z * β p z u -
  x z * (J z (Uplus p z) ⬝ᵥ γ p z u) -
  x z ^ 2 * tStar p z * θ p z u

def X (u : V 4) : V 3 :=
  (k p z * tStar p z) • (c p z • γ p z u + J z (γ p z u)) -
  (x z * β p z u) • Uminus p z

def Y (u : V 4) : V 3 :=
  (f p (x z) * tStar p z) • (-c p z • γ p z u + J z (γ p z u)) +
  (x z * α p z u) • Uplus p z

def rotAlg (w : V 3) : LorAlg := (0, w)

def gammaLC (u : V 4) : LorAlg :=
  h p z u • skew (N z) (L z) +
  skew (L z) (tx 0 (X p z u)) +
  skew (N z) (tx 0 (Y p z u)) +
  rotAlg (τ p z u • ang z - J z (fderiv ℝ ang z u))

def B : ℝ := d p z + x z * d' p z
def S : ℝ := d p z * (1 - c p z ^ 2) / q p z

def schoutenLC (u : V 4) : V 4 :=
  (-B p z * α p z u - f p (x z) * (Uminus p z ⬝ᵥ γ p z u)) • N z +
  (-B p z * β p z u - k p z * (Uplus p z ⬝ᵥ γ p z u)) • L z +
  tx 0 (S p z • γ p z u + (f p (x z) * β p z u) • Uminus p z +
    (k p z * α p z u) • Uplus p z)

def connLC (u : V 4) : TAlg :=
  (0, E p z u, schoutenLC p z u, gammaLC p z u)

def ILC : Tcr :=
  (x z, f p (x z) • N z - k p z • L z, -(x z * d p z))

/-- Model in Levi-Civita splitting. -/
def rawLC : Raw :=
  (ILC p z, fun i => connLC p z (Pi.single i 1), rForm p z)

def shift : V 4 :=
  ((1 - f p (x z)) / x z) • N z + ((k p z - x z ^ 2 / 2) / x z) • L z

def lam (u : V 4) : ℝ := mdot (E p z u) (shift p z)

def gamma (u : V 4) : LorAlg :=
  gammaLC p z u + skew (E p z u) (shift p z)

def schouten (u : V 4) : V 4 :=
  schoutenLC p z u - fderiv ℝ (shift p) z u - (gammaLC p z u).act (shift p z)
  + lam p z u • shift p z - (mdot (shift p z) (shift p z) / 2) • E p z u

def conn (u : V 4) : TAlg :=
  (lam p z u, E p z u, schouten p z u, gamma p z u)

/-- Fixed scale tractor. -/
def I : Tcr :=
  (x z, N z - (x z ^ 2 / 2) • L z, -x z / 2)

/-- Model with fixed scale tractor. -/
def raw : Raw :=
  (I z, fun i => conn p z (Pi.single i 1), rForm p z)

lemma raw_I : (raw p z).I = I z := rfl

lemma raw_A (i : Fin 4) : (raw p z).A i = conn p z (Pi.single i 1) := rfl

lemma raw_r : (raw p z).r = rForm p z := rfl

lemma conn_e (u : V 4) : (conn p z u).e = E p z u := rfl
lemma conn_γ (u : V 4) : (conn p z u).γ = gamma p z u := rfl
lemma conn_p (u : V 4) : (conn p z u).p = schouten p z u := rfl
lemma conn_lam (u : V 4) : (conn p z u).lam = lam p z u := rfl

lemma I_Ω : (I z).Ω = x z := rfl
lemma I_n : (I z).n = N z - (x z ^ 2 / 2) • L z := rfl
lemma I_s : (I z).s = -x z / 2 := rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
