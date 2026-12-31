module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel.Bessel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Flat self-interaction

The one-chart operator of ADS, written in a folded
form. Our normalization divides the quartic by twice its optical coefficient. Rather
than Euler's constant we use a Bessel integral throughout.

* `Twin`: pair of oscillator legs, each with the helicity index. Used for matrix
  elements and norm estimates (one can stay with smooth tensors here).
* `mix`: a species rotation compressed to the gravitational indices. The angle θ
  is the group polar angle, so the legs themselves are mixed by θ/2.
* `afOp`: exact model self-kernel on symmetric tensors. The angular integral is
  folded by exchange; its scalar term is `afWeight`.
* `af`: matrix element leaving one open leg.

Use soft annular inputs. The weight need not be smooth at determinant zero; the
open-leg contraction regularizes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

variable [Zoom]

/-! ## Two legs -/

abbrev Duo := Sp × Sp
abbrev HH := Fin 2 → Fin 2 → KC
abbrev Twin := Duo → HH

/-- A simple tensor (unsymmetrized). -/
def pair (x y : Rad) : Twin :=
  fun p i j => x p.1 i * y p.2 j

/-- Exchange. -/
def twSwap (a : Twin) : Twin :=
  fun p i j => a p.swap j i

def twSym (a : Twin) : Twin :=
  (2:KC)⁻¹ • (a + twSwap a)

def pairS (x y : Rad) : Twin :=
  twSym (pair x y)

/-- Contract with a bra in the second leg, leaving the first open. -/
def contract (a : Twin) (z : Rad) : Rad :=
  fun x i => kip2 z (fun y => a (x,y) i)

/-- Equivariance in both helicity indices. -/
def twinHelic (a : Twin) : Prop :=
  ∀ θ θ' x y i j,
    a (phase θ x, phase θ' y) i j =
      KC.phase (winding i * θ + winding j * θ') * a (x, y) i j

/-! ## Mixing -/

def mixB (θ φ : K) : KC := K.sin (θ/2) • KC.phase φ

/-- Pull back by the following unitary species rotation. -/
def mixPt (θ φ : K) (p : Duo) : Duo :=
  let c := K.cos (θ/2)
  let b := mixB θ φ
  let x := asSpin p.1
  let y := asSpin p.2
  (asReal (c • x - conj b • y), asReal (b • x + c • y))

/-- Compression in the spin indices. -/
def mixHel (θ φ : K) (v : HH) : HH :=
  let c8 := K.cos (θ/2)^8
  let b8 := mixB θ φ ^ 8
  arr2
    (arr2 (v 0 0) (c8 • v 0 1 + b8 * v 1 0))
    (arr2 (c8 • v 1 0 + conj b8 * v 0 1) (v 1 1))

/-- Mixing action after compression. -/
def mix (a : Twin) (θ φ : K) : Twin :=
  fun p => mixHel θ φ (a (mixPt θ φ p))

def mixAvg (a : Twin) (θ : K) : Twin :=
  fun p => (2*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, mix a θ φ p

/-- Angular integral minus the constant at zero, already folded. -/
def mixFP (a : Twin) : Twin :=
  fun p => ∫ᶻ θ in 0..K.pi/2, (K.sin θ)⁻¹ • (mixAvg a θ p - a p)

/-! ## Flat interaction -/

/-- D squared. -/
def detSq (p : Duo) : K := (spdet p.1 p.2).normSq / 4

/-- Scalar-ray term of the self-kernel; L stands for `log (1/u)`. -/
def afWeight (L : K) (p : Duo) : K :=
  detSq p / 2 * (K.log (2*K.sqrt (detSq p)) + L - K.real Bessel.eulerJ - 1)

/-- Self-kernel on symmetric tensors. -/
def afOp (L : K) (a : Twin) : Twin :=
  fun p => afWeight L p • a p + (detSq p / 2) • mixFP a p

/-- Open-leg contraction. Linear slots first. -/
def af (L : K) (x y z : Rad) : Rad :=
  contract (afOp L (pairS x y)) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
