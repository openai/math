module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Neg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPassNegCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas

/-!
# Estimates before developing the negative (Ci2-3)

Mixed-variable critical point estimates. The inputs are a clean shooting
estimate, clean negative and actual negative. The conclusions describe the
clean critical points (including Jacobian normalization), give critical
points for the actual negative with high-order estimates, and include
stability of both in terms of residuals in the stationarity equations.

For stability we *only* assume momentum aperture conditions at the
two endpoints. In the application, residual estimates result from inserting
masks in symbol sites of the chain. This gives the localization to a tiny
tube of the critical center used in the stationary calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Bichar Ultra Param Ch
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "yc" => Budget.level YY

namespace Negative

section
variable {n : ℕ} (N : Negative n) (z : W) (y : Y n)

def grid : Grid := ⟨N.time z, 0, n+1⟩

/-- Arrival momentum. -/
def p (i : ℕ) : V 3 := N.read z y i (Band.p N.S)

/-- Predicted input position. -/
def pred (i : ℕ) : V 3 := N.read z y i (Band.y N.S)

/-- The mixed-coordinate Jacobian to the half power (absolute). -/
def jac (i : ℕ) : ℝ := N.read z y i (Band.J N.S)

def leftErr : ℝ := z .q - deriv (N.left z) (y .u) ⬝ᵥ y.k 0
def enter : ℝ := sightGap N.src (N.x z y 0, y.k 0)
def leave : ℝ := sightGap N.dst (N.x z y (n+1), N.p z y n)

end

structure Here (η : Hy ℝ) (z : Hy W) : Prop where
  pose : Ev (‖Pass.pose z‖ ≤ η)
  pos : Ev (0 < z .q)
  q : z .q ≐[yc] 1

variable [Scale] [Gait] [Master] {n : Hy ℕ}

/-- Times valid for using the generator facts, cuts sparse. -/
structure Cuts (N : Family (Negative n)) (o : Hy ℝ) (z : Hy W) : Prop where
  short : Ev (∀ i ≤ n, N.time z (i+1) - N.time z i ∈ Set.Ioc 0 step)
  sparse : Grid.Sparse (N.grid z)
  near {i : Hy ℕ} : Ev (i ≤ n+1) → NearTime o (N.time z i)

/-- Assumptions for one negative on a patch. -/
structure Pre (N : Family (Negative n)) (o : Hy ℝ) (c : Hy Coeff) : Prop where
  art : Art o c
  front : Ev (N.S = Ch.front c)
  src : SharpFace N.src
  dst : SharpFace N.dst
  cuts (z : Hy W) : ‖pose z‖ ≺[yc] 1 → Cuts N o z

structure Raised (N : Family (Negative n)) (o : Hy ℝ) (c : Hy Coeff) : Prop
    extends Pre N o c where
  soft_src : SoftFace N.src
  soft_dst : SoftFace N.dst
  typed {s t : Hy ℝ} {x k : Hy (V 3)} :
    NearTime o s → Asking s t x k → Typed penFee 0 (Ch.front c).all (s,t,x,k)

structure Base (N : Family (Negative n)) (o : Hy ℝ) (c : Hy Coeff)
    (b : Hy Bow) (δ E : Hy ℝ) : Prop extends Pre N o c where
  bow_src : Ev (b.src = N.src)
  bow_dst : Ev (b.dst = N.dst)
  metric : Ev (b.g = Ch.metric c)
  full : FullBVP b δ E
  inner : Bow.Inner b 0.1289
  delta : δ ≺[yc] 1

/-- Comparison hypotheses (order: actual, clean). -/
structure Gap (M N : Family (Negative n)) (o : Hy ℝ) (c' c : Hy Coeff)
    (d : Hy ℝ) : Prop where
  art : ArtNear o c' c d
  src : NearFace M.src N.src d
  dst : NearFace M.dst N.dst d
  tick {i : Hy ℕ} : Ev (0 < i ∧ i ≤ n) → M.tick i - N.tick i ≲[sub] hh ^ d

/-- Tests in a residual-to-error estimate. -/
structure Residual (N : Family (Negative n)) (η : Hy ℝ) (z : Hy W)
    (y : Family (Y n)) (ε : Hy ℝ) : Prop where
  tiny : ε ≺[sub] 1
  label : Ev (|y .u| ≤ η)
  enter : Ev (N.enter z y ≤ η)
  leave : Ev (N.leave z y ≤ η)
  inner : Ev (∀ i ≤ n+1, rad (N.x z y i) ≤ 0.13264)
  freq : Ev (∀ i ≤ n, y.k i ≠ 0)
  first : ‖y.k 0‖ ≐[yc] 1
  left : N.leftErr z y ≲[sub] ε
  pred {i : Hy ℕ} : Ev (i ≤ n) → ‖N.pred z y i - N.x z y i‖ ≲[sub] ε
  link {i : Hy ℕ} : Ev (i < n) → ‖N.p z y i - y.k (i+1)‖ ≲[sub] ε * ‖y.k i‖

/-- The slope guesses in the two face charts. -/
def leftSlope {n : ℕ} (N : Negative n) (z : W) (y : Y n) :=
  z .q • covGrad N.src (N.time z 0) (N.x z y 0)

def rightSlope {n : ℕ} (N : Negative n) (z : W) (y : Y n) :=
  z .q • covGrad N.dst (N.time z (n+1)) (N.x z y (n+1))

/-- A nondegenerate stationary point meeting the two wavefronts. -/
structure Contact (N : Family (Negative n)) (δ : Hy ℝ) (z : Hy W) (y : Family (Y n)) :
    Prop where
  grad : Ev (N.grad z y = 0)
  leftErr : Ev (N.leftErr z y = 0)
  pred : Ev (∀ i ≤ n, N.pred z y i = N.x z y i)
  link : Ev (∀ i < n, N.p z y i = y.k (i+1))
  phase : Ev (N.phase z y = z .q * y .u)
  inner : Ev (∀ i ≤ n+1, rad (N.x z y i) ≤ 0.12891)
  freq {i : Hy ℕ} : Ev (i ≤ n) → ‖y.k i‖ ≐[sub] 1
  first : ‖y.k 0‖ ≐[yc] 1
  last : ‖N.p z y n‖ ≐[yc] 1
  enter : ‖pose z‖ ≺[yc] 1 → N.enter z y ≺[yc] 1
  leave : ‖pose z‖ ≺[yc] 1 → N.leave z y ≺[yc] 1
  label : y .u - (z .v + δ) ≲[sub] hh ^ (1 + overshoot)
  left : ‖y.k 0 - N.leftSlope z y‖ ≲[sub] hh ^ (1 + overshoot)
  right : ‖N.p z y n - N.rightSlope z y‖ ≲[sub] hh ^ (1 + overshoot)
  symm : Ev (N.H z y).IsSymm
  det : Ev ((N.H z y).det ≠ 0)
  inv : ‖(N.H z y)⁻¹‖ ≲[sub] 1

/-- Results for a clean negative, at each point of the patch. -/
structure Focus (N : Family (Negative n)) (o : Hy ℝ) (b : Hy Bow)
    (δ E η : Hy ℝ) (z : Hy W) : Prop where
  target : OnTarget b δ E (pose z)
  cuts : Cuts N o z
  contact : Contact N δ z (N.center z b)
  x : Ev (∀ i ≤ n+1, N.x z (N.center z b) i = (b.path (pose z) (N.time z i)).1)
  k : Ev (∀ i ≤ n, (N.center z b).k i = z .q • (b.path (pose z) (N.time z i)).2)
  p : Ev (∀ i ≤ n, N.p z (N.center z b) i = z .q • (b.path (pose z) (N.time z (i+1))).2)
  jet : XJet (giant 1419) 0 0 (fun w => N.center w b) z
  gain : √|(N.H z (N.center z b)).det| * E ≐[yc] ∏ i ∈ Finset.range (n+1), N.jac z (N.center z b) i
  stable {y : Family (Y n)} {ε : Hy ℝ} : Residual N η z y ε → ‖y - N.center z b‖ ≲[sub] ε

structure Close (M N : Family (Negative n)) (d : Hy ℝ) (z : Hy W)
    (y' y : Family (Y n)) : Prop where
  time {i : Hy ℕ} : Ev (i ≤ n+1) → M.time z i - N.time z i ≲[sub] hh ^ d
  center : ‖y' - y‖ ≲[sub] hh ^ d
  x {i : Hy ℕ} : Ev (i ≤ n+1) → ‖M.x z y' i - N.x z y i‖ ≲[sub] hh ^ d
  phase : M.phase z y' - N.phase z y ≲[sub] hh ^ d

/-- Results for an actual negative. -/
structure Fine (M : Family (Negative n)) (o δ η : Hy ℝ) (z : Hy W)
    (C : Family (W → Y n)) : Prop where
  cuts : Cuts M o z
  contact : Contact M δ z (C z)
  jet : XJet (giant 1419) 0 0 C z
  hi {k : Hy ℕ} : Std YY k → XJet k (2*penFee) (2*penFee) (fun w => C w - C z) z
  stable {y : Family (Y n)} {ε : Hy ℝ} : Residual M η z y ε → ‖y - C z‖ ≲[sub] ε

end Negative

open Negative

class NegAPI [Gait] [Master] : Prop where
  clean [Scale] {n : Hy ℕ} {N : Family (Negative n)} {o : Hy ℝ} {c : Hy Coeff}
      {b : Hy Bow} {δ E : Hy ℝ} :
    Base N o c b δ E →
      ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧
        ∀ z : Hy W, Here η z → Focus N o b δ E η z
  actual [Scale] {n : Hy ℕ} {M N : Family (Negative n)} {o : Hy ℝ} {c' c : Hy Coeff}
      {b : Hy Bow} {δ E : Hy ℝ} :
    Base N o c b δ E → Raised M o c' → Gap M N o c' c (3*A) →
      ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧
        ∃ C : Family (W → Y n),
          ∀ z : Hy W, Here η z → Fine M o δ η z C ∧ Close M N (3*A) z (C z) (N.center z b)
  compare [Scale] {n : Hy ℕ} {M N : Family (Negative n)} {o : Hy ℝ} {c' c : Hy Coeff}
      {b' b : Hy Bow} {δ' E' δ E d : Hy ℝ} :
    Base N o c b δ E → Base M o c' b' δ' E' → Gap M N o c' c d → hh ^ d ≺[sub] 1 →
      ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧
        ∀ z : Hy W, Here η z → Close M N d z (M.center z b') (N.center z b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
