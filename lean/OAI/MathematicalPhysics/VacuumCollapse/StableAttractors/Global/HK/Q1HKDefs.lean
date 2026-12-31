module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Constraint coordinates

[V] Q1 (also used in P). H is the inverse metric times the metric determinant;
K is obtained by trace-adjustment and raising both indices on k.
In these variables the vacuum constraints have constant-coefficient principal part.
All formulas here are in a coordinate chart, intended for positive definite
h and symmetric k, but totalized. The equivalence is in HK.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] section

def encH (h : Mat 3) : Mat 3 := h.det • h.inv

def encK (h k : Mat 3) : Mat 3 :=
  h.inv.mm ((k - h.trace k • h).mm h.inv)

def decH (H : Mat 3) : Mat 3 := Real.sqrt H.det • H.inv

def decK (H K : Mat 3) : Mat 3 :=
  let h := decH H
  let l := h.mm (K.mm h)
  l - (h.trace l / 2) • h

variable {P : Type}

/-- From (h,k) to (H,K). -/
def encode (d : CData P) : CData P :=
  (fun x => encH (d.1 x), fun x => encK (d.1 x) (d.2 x))

/-- From (H,K) to (h,k). -/
def decode (v : CData P) : CData P :=
  (fun x => decH (v.1 x), fun x => decK (v.1 x) (v.2 x))

/-- Constraint values (scalar, then 3 upper components). -/
abbrev Y := ℝ × X 3

/-- First derivatives of H, and K itself. -/
abbrev Polar := Arr3 3 × Mat 3

/-- Polar variables (∂H,K). -/
def jet (v : CData (X 3)) (x : X 3) : Polar :=
  (fun i => pd i v.1 x, v.2 x)

/-- Christoffels in terms of H and its derivative. -/
def gamma (H : Mat 3) (D : Arr3 3) : Arr3 3 :=
  let d := fun i => fderiv ℝ decH H (D i)
  fun a i j => ∑ l, (decH H).inv a l * (d i j l + d j i l - d l i j) / 2

def expansion (G : Arr3 3) (i : Fin 3) : ℝ := ∑ a, G a a i

/-- Polarized remainder from the scalar curvature term. -/
def curvQ (H : Mat 3) (D E : Arr3 3) : ℝ :=
  let G := gamma H D
  let F := gamma H E
  (- ∑ i, ∑ j, expansion G j * E i i j) +
    (∑ a, ∑ i, ∑ j, G a i j * E a i j) +
    ∑ i, ∑ j, H i j *
      ∑ a, (- expansion G a * F a i j + ∑ b, G a j b * F b a i)

/-- Extrinsic curvature part. -/
def extrQ (H K K' : Mat 3) : ℝ :=
  let h := decH H
  let k := decK H K
  let k' := decK H K'
  h.det * (h.pair k k' - h.trace k * h.trace k')

/-- Momentum part. -/
def momQ (H : Mat 3) (D : Arr3 3) (K : Mat 3) : X 3 :=
  let G := gamma H D
  fun i => ∑ j, ∑ a, (G i j a * K a j + G j j a * K i a)

def rawQ (H : Mat 3) (p q : Polar) : Y :=
  (curvQ H p.1 q.1 + extrQ H p.2 q.2, momQ H p.1 q.2)

end

/-- Bilinear coefficients at H; non-symmetric polarization.
By `Q_apply` this has the formula `rawQ` on det-positive matrices. -/
def Q (H : Mat 3) : Polar →L[ℝ] Polar →L[ℝ] Y :=
  fderiv ℝ (fun p => fderiv ℝ (rawQ H p) 0) 0

@[expose] section

/-- Lower-order part: quadratic in jet plus Λ term depending only on H. -/
def N (Λ : ℝ) (H : Mat 3) (p : Polar) : Y :=
  Q H p p + (2 * Λ * Real.sqrt H.det, 0)

/-- Constant principal part, double divergence of H plus divergence of K. -/
def L (v : CData (X 3)) (x : X 3) : Y :=
  (∑ i, ∑ j, pd i (pd j v.1) x i j,
   fun i => ∑ j, pd j v.2 x i j)

/-- Constraints in H,K. -/
def phi (Λ : ℝ) (v : CData (X 3)) (x : X 3) : Y :=
  L v x + N Λ (v.1 x) (jet v x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK
