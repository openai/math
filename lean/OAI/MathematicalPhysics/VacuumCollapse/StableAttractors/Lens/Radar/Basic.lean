module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.NodeQ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlaneDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Radar-coordinate energy argument: setup and algebra

Throughout L4–6 after passage to radar coordinates. The local lens is
encoded by a notion of acceptable forcing; the equation's structure by
a `Plate`. This file sets up the estimates and key interfaces.

* `k`: frequency scale. Factor `a k` as in K. All asymptotics allow
  subpower losses by default.
* `d`: small power to gain in the contradiction argument.
* Matrix-valued coefficients are in lab component basis throughout;
  the differentiation indices here are in radar coordinates (unless
  otherwise specified).

The first section sets up all the estimates, games, and criteria.
Following sections supply the algebra of smooth fields and operators
(including oscillatory jet formulas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ER.Tensor Est PD

open ER
open scoped Accelerate FastAdditive
set_option synthInstance.maxSize 512 -- as in other files using Accelerate on nested spaces

open Corner (rad dir)
open Robust (Weak Princip principal flat)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real

abbrev Rot := Fin 3 × Fin 3
abbrev Val := Ten ℝ
abbrev EndMat := IdS → Val
abbrev Jet (E : Type) := E × Four E × Four (Four E)
/-- Order 0, order 1, and scalar principal coefficients. -/
abbrev Op := EndMat × Four EndMat × Four (Four ℝ)

-- Speed up repeated calculus on concrete spaces (ending with a dual pairing on jets).

namespace Fly
open scoped SpaceMemo

memo_space Pt
memo_space Val
memo_space (Ten ℂ)
memo_space EndMat
memo_space Op
memo_space (Jet Val)
memo_space (Jet Val →L[ℝ] ℝ)

end Fly

open scoped Fly

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Global smoothness, expressed pointwise for calculus automation. -/
@[est_unfold] def Smooth (u : E → F) : Prop := ∀ x, CAt ⊤ u x

end

section Setup

variable {E : Type}

/-- Clipped radial weight. -/
def rho (k : ℝ) (x : Pt) := min 1 (rad x) + k⁻¹

def con (k : ℝ) (x : Pt) (i : Fin 4) :=
  if i = 0 then 1 else (rho k x)⁻¹

/-- Half-period shift, chosen to read to the past. -/
def back (k : ℝ) (x : Pt) : Pt := x - X.cons (π / k) 0

def slide (k : ℝ) (u : Pt → E) : Pt → E := u ∘ back k

def gap [Sub E] (k : ℝ) (u : Pt → E) := u - slide k u

def both [Add E] (k : ℝ) (u : Pt → E) := u + slide k u

/-- Smooth compact field vanishing to the past (strict). -/
structure Test [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : ScalF) (u : Pt → E) : Prop
    extends Cpt u where
  past (x) : τ x < 0 → u =ᶠ[𝓝 x] 0

/-! ## Optical principal matrix -/

/-- Rotation vector fields. -/
def omega (i : Rot) : Pt → Pt := rotVec i.1.succ i.2.succ

def turn [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Rot) : (Pt → E) → Pt → E :=
  rotT i.1 i.2

def e₀ : Pt := axis Pt 0

def normal (x : Pt) : Pt := X.cons 0 (dir x)

def ray (s : Bool) (x : Pt) : Pt := e₀ + poleSign s • normal x

/-- Parameterize the optical principal matrix `Twist.G` (one index of
perturbation tangential to spheres ⇒ `t,r` block on covectors flat). -/
abbrev Twist := Pt → Rot → Pt

/-- Symmetrized perturbation with one angular leg. -/
def outrigger (w : Rot → Pt) (x : Pt) (i j : Fin 4) :=
  ∑ m, (w m i * omega m x j + omega m x i * w m j)

namespace Twist

variable (W : Twist)

def G (x : Pt) := flat + outrigger (W x) x

/-- Drift on unit sphere per radius on an optical ray. -/
def v (s : Bool) (x : Pt) (m : Rot) : ℝ :=
  -(poleSign s) * (W x m ⬝ᵥ ray s x)

/-- Ray vector per radius, outgoing or reverse incoming. -/
def dirV (s : Bool) (x : Pt) : Pt :=
  normal x - poleSign s • e₀ + ∑ m, W.v s x m • omega m x

/-- Rotation-pair coefficients of the angular operator (perturbation
from `−1/2` times identity). Needn't be symmetric. -/
def angular (x : Pt) (m n : Rot) : ℝ :=
  W x m ⬝ᵥ omega n x + rad x ^ 2 * W.v true x m * W.v false x n

def gen [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Bool) (u : Pt → E) (x : Pt) : E :=
  ∑ i, W.dirV s x i • pd i u x

structure Small (x : Pt) : Prop where
  flat : ‖W.G x - flat‖ ≤ 1 / 200
  speed (s : Bool) : ‖W.dirV s x‖ ≤ 4
  elliptic : ‖W.angular x‖ ≤ 1 / 10000

end Twist

/-! ## Coefficient maps on scaled jets -/

def jet [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (u : Pt → E) (x : Pt) : Jet E :=
  (u x, k⁻¹ • grad4 u x, k⁻¹ ^ 2 • hes4 u x)

def mulV (b : EndMat) (u : Val) : Val := fun i => b i ⬝ᵥ u
def eye : EndMat := fun i => Pi.single i 1

def Op.run (b : Op) (j : Jet Val) : Val :=
  mulV b.1 j.1 + (∑ i, mulV (b.2.1 i) (j.2.1 i))
    + ∑ i, ∑ k, b.2.2 i k • j.2.2 i k

def applyJet (k : ℝ) (b : Pt → Op) (u : TenF) (x : Pt) : Val :=
  (b x).run (jet k u x)

/-- Real first harmonic. -/
def osc (θ : ℝ) (u : Ten ℂ) : Val :=
  (2 : ℝ) • realPart (cis θ • u)

/-- Frozen scaled jets of an oscillatory field, phase gradient `q`.
All slots together are referred to as the ideal jets. -/
def oscJet (θ : ℝ) (q : Pt) (u : Ten ℂ) : Jet Val :=
  (osc θ u, fun i => q i • osc θ (Complex.I • u),
    fun i j => -(q i * q j) • osc θ u)

/-- First-order part after expanding divergence. -/
def low (G : Princip) (c : Robust.Drift IdS) (x : Pt) (j : Fin 4) : EndMat :=
  c x j + (∑ i, pd i G x i j) • eye

/-- Transport for principal matrix `G` and total first order coefficient `b`. -/
def front (G : Princip) (b : Robust.Drift IdS) (φ : ScalF) (u : TenF) (x : Pt) : Val :=
  (∑ i, ∑ j, G x i j •
    ((2 * pd i φ x) • pd j u x + hes4 φ x i j • u x)) +
  ∑ i, pd i φ x • mulV (b x i) (u x)

/-! ## Equation in radar form -/

/-- Data for the argument. The (normalized) linearized equation in
a lens agrees with `P`. Data globally defined to use retarded inverses. -/
structure Plate where
  /-- Time (referenced to lead slice) for past conditions. -/
  tau : ScalF
  /-- `W, c` give the optical background operator `Q₀`. -/
  W : Twist
  c : Robust.Drift IdS
  /-- Perturbation by slow coefficients and by oscillatory coefficients.
  Entries scaled to act directly on `jet k`. -/
  S : Pt → Op
  H : Pt → Op
  /-- Amplitudes (with factor inverse radius). -/
  A : Bool → CTenF
  /-- Polar limit amplitudes on `shellT 3` (without inverse radius). -/
  tip : Bool → CTenF
  /-- Scalar factors on leading interaction with a slow field.
  Normalized as source in radial transport. -/
  lam : Bool → Pt → Val
  /-- Smooth cutoff, one on lens with margin. -/
  cut : ScalF

namespace Plate

variable (B : Plate)

def Q₀ (u : TenF) := Robust.Q B.W.G B.c u

def rest : Pt → Op := B.S + B.H

def P (k : ℝ) (u : TenF) : TenF := B.Q₀ u + applyJet k B.rest u

/-- Ideal jets driven by quarter-shifted polarization. -/
def ideal (k : ℝ) (s : Bool) (x : Pt) : Jet Val :=
  oscJet (k * signedTime s x) (ray s x) (Complex.I • B.A s x)

def beam (k : ℝ) (s : Bool) (x : Pt) : Val :=
  (2 * poleSign s * (a k * k)) • osc (k * signedTime s x) (B.A s x)

/-- Source targeted (to leading order) for Q₀ by the matched correction. -/
def source (k : ℝ) (F : Bool → ScalF) (x : Pt) : Val :=
  ∑ s, F s x • B.beam k s x

/-- Leading part of P's potential. -/
def leading (k : ℝ) (x : Pt) (v : Val) : Val :=
  ∑ s, (B.lam s x ⬝ᵥ v) • B.beam k s x

/-- A set containing the lens for purposes of localizing acceptable sources. -/
def zone (k M : ℝ) : Set Pt :=
  {x | x 0 ≤ M ∧ B.cut x = 1 ∧ B.cut (back k x) = 1}

end Plate

/-- Time distortion, ensuring speed-4 paths respect the past. -/
structure ClockOK (M : ℝ) (τ : ScalF) : Prop where
  shift (x : Pt) : |τ x - x 0| ≤ M
  lipschitz (x y : Pt) : |(τ x - x 0) - (τ y - y 0)| ≤ ‖x - y‖ / 10

/-- Vanishes beyond radius. -/
def RadSupp [Zero E] (r : ℝ) (u : Pt → E) : Prop :=
  ∀ x, r < rad x → u x = 0

/-- Pointwise (pre-asymptotic) requirements; part of `Table`. -/
structure PlateOK (M : ℝ) (B : Plate) : Prop where
  clock : ClockOK M B.tau
  smooth_W : Smooth B.W
  twist_supp : RadSupp 1 B.W
  small (x : Pt) : B.W.Small x
  smooth_c : Smooth B.c
  drift_supp : RadSupp 1 B.c
  smooth_S : Smooth B.S
  smooth_H : Smooth B.H
  symm (x : Pt) (i j) : (B.rest x).2.2 i j = (B.rest x).2.2 j i

  amp (s) : Cpt (B.A s)
  far (s) : RadSupp (1/4) (B.A s)
  center (s) (x) : rad x = 0 → B.A s =ᶠ[𝓝 x] 0
  tip (s) : PlaneData (B.tip s)
  antipodal (z) : z ∈ shellT 3 →
    B.tip false z = -B.tip true (X.cons (z 0) (-X.tail z))

  lam (s) : Cpt (B.lam s)
  lam_supp (s) (x) : M < x 0 ∨ 1/4 < rad x → B.lam s x = 0

  cut : Smooth B.cut
  cut_bound (x) : |B.cut x| ≤ 1

/-- Scale for error in leading oscillatory approximations. -/
def err (k : ℝ) (x : Pt) := k⁻¹ / rho k x + a k ^ 2

variable (K : Scale)
local notation "k" => (K.val)
local notation "ε" => (a K.val)

/-- Key coefficient estimates (cf. [V] L4). Use all-orders regularity for convenience. -/
structure Table (M : ℝ) (B : ℋ Plate) : Prop where
  ok : Ev (PlateOK M B)

  twist (x : ℋ Pt) :
    ordinary.Sym ⊤ B.W x (con k x) (1 + ε / rho k x)
  twist_sharp (x : ℋ Pt) :
    K.g.Sym ⊤ B.W x (con k x) (1 + ε ^ 2 / rho k x)
  drift (x : ℋ Pt) : ordinary.Sym ⊤ B.c x (con k x) 1

  slow (x : ℋ Pt) :
    K.g.Sym ⊤ B.S x (con k x) (ε ^ 2 * k / rho k x)
  slow0 (x : ℋ Pt) :
    K.g.Dom (B.S x).1 (ε ^ 2 * k / rho k x * err k x)
  fast (x : ℋ Pt) :
    K.g.Sym ⊤ B.H x (fun _ => k) (ε * k / rho k x)
  turn_fast (m : Rot) (x : ℋ Pt) :
    K.g.Dom (turn m B.H x) (ε * k / rho k x)
  parity (x : ℋ Pt) :
    K.g.Sym ⊤ (both k B.H) x (fun _ => k)
      (ε ^ 2 * k / rho k x * err k x)

  amp (s : Bool) (x : ℋ Pt) :
    K.g.Sym ⊤ (B.A s) x (con k x) (rho k x)⁻¹
  tip (s : Bool) (z : ℋ Pt) : Ev (z ∈ shellT 3) →
    K.g.Sym ⊤ (B.tip s) z (fun _ => 1) 1
  limit_tip (s : Bool) (x : ℋ Pt) : Ev (0 < rad x ∧ rad x ≤ 1) →
    K.g.Dom (rad x • B.A s x - B.tip s (X.cons (signedTime s x) (dir x)))
      (rho k x + err k x)
  lam (s : Bool) (x : ℋ Pt) :
    K.g.Sym ⊤ (B.lam s) x (con k x) 1

  leading (x : ℋ Pt) (v : ℋ Val) :
    K.g.Dom (mulV (B.H x).1 v - B.leading k x v)
      (ε * k / rho k x * err k x * ‖v‖)
  cancel (s : Bool) (x : ℋ Pt) :
    K.g.Dom ((B.H x).run (B.ideal k s x))
      (ε * k / rho k x ^ 2 * err k x)
  transport (s : Bool) (θ : ℋ ℝ) (x : ℋ Pt) :
    Ev (B.cut x ≠ 0 ∧ ε ^ 3 ≤ rad x) →
    K.g.Dom
      (front B.W.G (low B.W.G B.c) (signedTime s) (osc θ ∘ B.A s) x)
      (ε ^ 2 / rho k x ^ 2)

/-! ## L² probes for spacetime -/

/-- Probe for L² weighted by `rho ^ (-3)`. -/
def cell : Filter (LProbe Pt) :=
  (lProbe volume).map fun z : LProbe Pt => ⟨z.x, √(rho k z.x) ^ 3 * z.b⟩

/-- Estimate in weighted L². Size may depend on point (zero allowed).
Usually used by unfolding and taking a generic probe. -/
def Size [Norm E] (u : ℋ (Pt → E)) (w : ℋ ScalF) : Prop :=
  ∀ᶠ z in cell K, K.g.Dom (u z.x) (w z.x * z.b)

/-- Upper bound for forcing norm `D`. -/
def DB [Norm E] (u : ℋ (Pt → E)) (r : ℋ ℝ) : Prop :=
  Size K u (fun x => r / rho k x ^ 2)

/-- Upper bound for displacement norm `Xn`. -/
def XB [Norm E] (u : ℋ (Pt → E)) (r : ℋ ℝ) : Prop :=
  Size K u (fun x => r / rho k x)

/-- Upper bound for energy norm `Z`. -/
structure ZB [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℋ (Pt → E)) (r : ℋ ℝ) : Prop where
  val : Size K u (fun _ => r)
  grad : XB K (grad4 u) r

/-! ## Acceptance game

Think “acceptable” means pairing against a contradiction witness is
small. `Game` postulates the starting acceptance rules. Our goal is to
accept sources (test fields) with `DB K f 1`, `Weak K f (d^4)`.
-/

structure Saving (d : ℋ ℝ) : Prop where
  pos : Ev (0 < d)
  small : Ev (d ≤ 1)
  lower : Ev (ε ≤ d ^ 4)

/-- Starting acceptance rules, given the table and a gain `d`. -/
structure Game (M : ℝ) (B : ℋ Plate) (d : ℋ ℝ) (acc : (ℋ TenF) → Prop) : Prop where
  table : Table K M B
  saving : Saving K d
  add {f g : ℋ TenF} : acc f → acc g → acc (f + g)
  sub {f g : ℋ TenF} : acc f → acc g → acc (f - g)
  half {f : ℋ TenF} : acc (f + f) → acc f
  near {f g : ℋ TenF} :
    acc f → Ev (Set.EqOn f g (B.zone k M)) → acc g
  discard {f : ℋ TenF} :
    Ev (Test B.tau f) → DB K f d → acc f
  wave {u : ℋ TenF} :
    Ev (Test B.tau u) → ZB K u (k ^ 2) → acc (B.P k u)

/-- Class B sources (in particular even under half-period shift up to error).
Use energy and dual energy, then parity twice, to accept them. -/
structure Echo (B : ℋ Plate) (d : ℋ ℝ) (f : ℋ TenF) : Prop where
  test : Ev (Test B.tau f)
  bound : DB K f (d / ε ^ 2)
  weak : Weak K f (d * ε ^ 2)
  turn (m : Rot) : DB K (turn m f) (1 / ε ^ 2)
  gap : DB K (gap k f) (d / ε)

/-- Estimates desired of the matched correction driven by `F`.
Imply acceptance of `gap k (B.source k F)` given suitable support & regularity of `F`. -/
structure Match (B : ℋ Plate) (d : ℋ ℝ) (F : ℋ (Bool → ScalF)) (v : ℋ TenF) : Prop where
  test : Ev (Test B.tau v)
  size : XB K (jet k v) (d * ε)
  turn (m : Rot) : XB K (turn m (grad4 v)) (ε * k)
  parity : XB K (both k (jet k v)) (d * ε ^ 3)
  residual : DB K (fun x => B.cut x • (B.Q₀ v x - B.source k F x)) (d / ε)
  echo : ∃ f : ℋ TenF, Echo K B d f ∧ DB K (applyJet k B.H v - f) d

/-- `L` upper radial scale, `b` inner/outer joining radius. -/
structure Bands (d L b : ℋ ℝ) : Prop extends Saving K d where
  min : Ev (d ^ 2 ≤ L)
  max : Ev (L ≤ 1)
  eq : Ev (b = ε ^ 2 * L / d)

/-- Driving profiles for matched correction. -/
structure Drive (B : ℋ Plate) (d L b : ℋ ℝ) (F : ℋ (Bool → ScalF)) : Prop where
  bands : Bands K d L b
  test (s : Bool) : Ev (Test B.tau (F s))
  supp (s : Bool) : Ev (∀ x,
    rad x < 100 * b ∨ L < rad x ∨ 1/4 < rad x → F s x = 0)
  energy (s : Bool) : ZB K (F s) 1
  small (s : Bool) : XB K (F s) (d ^ 4)
  wave (s : Bool) : DB K (principal B.W.G (F s)) 1

/-- Existence of the matched correction, for the given data and
saving, is the sole remaining condition for the game. -/
def Bridgeable (B : ℋ Plate) (d : ℋ ℝ) :=
  ∀ {L b : ℋ ℝ} {F : ℋ (Bool → ScalF)}, Drive K B d L b F →
    ∃ v : ℋ TenF, Match K B d F v

/-! ## Returning from radar coordinates -/

/-- Chart from axis to radar coordinates. -/
structure Chart where
  go : Pt ≃ₜ Pt
  /-- Additional normalization factor on operator, in old coordinates. -/
  factor : ScalF

structure Charted (D : Pt ≃ₜ Pt) : Prop where
  go : Smooth D
  old : Smooth D.symm
  lip (x y : Pt) : ‖(D x - x) - (D y - y)‖ ≤ ‖x - y‖ / 100
  axis (t : ℝ) : D (X.cons t 0) = X.cons t 0

structure Chart.OK (c : Chart) : Prop extends Charted c.go where
  factor : Smooth c.factor
  bound (x : Pt) : |c.factor x - 1| ≤ 1/2

/-- Match with operator `P` in axis coordinates; `lead` and `lens` as for witness. -/
structure ChartMatch (M : ℝ) (B : ℋ Plate) (P : ℋ (TenF → TenF))
    (lead : ℝ) (lens : Set Pt) (c : ℋ Chart) : Prop where
  ok : Ev c.OK
  near (x : ℋ Pt) :
    ordinary.Sym ⊤ (fun y => c.go y - y) x (con k x) (rho k x)
  factor (x : ℋ Pt) : ordinary.Sym ⊤ c.factor x (con k x) 1
  zone : Ev (Set.MapsTo c.go lens (B.zone k M))
  time : Ev (∀ x, B.tau (c.go x) = x 0 - lead)
  eq : Ev (∀ u, Cpt u → ∀ x ∈ lens,
    B.P k u (c.go x) = c.factor x • P (u ∘ c.go) x)

end Setup

section Fields

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Global C∞ fields -/

section Smooth

variable {u : E → F}

lemma Smooth.contDiff (h : Smooth u) : ContDiff ℝ ∞ u :=
  contDiff_iff_contDiffAt.mpr h

lemma smooth_of (h : ContDiff ℝ ∞ u) : Smooth u :=
  fun _ => h.contDiffAt

lemma smooth_cpt (h : Cpt u) : Smooth u := smooth_of h.smooth

end Smooth

/-! ## Tests -/

namespace Test

variable {τ : ScalF} {u v : Pt → E}

lemma reg (h : Test τ u) : Smooth u := smooth_cpt h.toCpt

lemma van (h : Test τ u) {x} (hx : τ x < 0) : u x = 0 :=
  (h.past x hx).self_of_nhds

/-- To prove the past condition for a continuous clock it suffices to
give pointwise values. -/
lemma make (hu : Cpt u) (hc : Continuous τ)
    (hz : ∀ x, τ x < 0 → u x = 0) : Test τ u where
  toCpt := hu
  past _ hx := (hc.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ => hz _

lemma of_cpt (hu : Cpt u) : Test 0 u :=
  ⟨hu, fun _ h => (lt_irrefl 0 h).elim⟩

lemma add (hu : Test τ u) (hv : Test τ v) : Test τ (u + v) where
  smooth := hu.smooth.add hv.smooth
  supp := hu.supp.add hv.supp
  past x hx := by
    simpa only [add_zero] using (hu.past x hx).add (hv.past x hx)

lemma sub (hu : Test τ u) (hv : Test τ v) : Test τ (u - v) where
  smooth := hu.smooth.sub hv.smooth
  supp := hu.supp.sub hv.supp
  past x hx := by
    simpa only [sub_self] using (hu.past x hx).sub (hv.past x hx)

/-- Transfer support through local operations. -/
lemma local_of (hu : Test τ u) {w : Pt → F} (hw : Smooth w)
    (hz : ∀ x, u =ᶠ[𝓝 x] 0 → w x = 0) : Test τ w where
  smooth := hw.contDiff
  supp := HasCompactSupport.of_support_subset_isCompact hu.supp.isCompact fun x hx => by
    by_contra h
    exact hx (hz x (notMem_tsupport_iff_eventuallyEq.mp h))
  past x hx := (hu.past x hx).eventually_nhds.mono fun y => hz y

lemma point_of (hu : Test τ u) {w : Pt → F} (hw : Smooth w)
    (hz : ∀ x, u x = 0 → w x = 0) : Test τ w :=
  hu.local_of hw fun x h => hz x h.self_of_nhds

lemma pd_right (hu : Test τ u) (i : Fin 4) : Test τ (pd i u) :=
  hu.local_of (by intro; est [hu.reg]) fun _ h => (pd_congr i h).trans (pd_const i 0)

lemma turn_right (hu : Test τ u) (i : Rot) : Test τ (turn i u) :=
  hu.local_of (by intro; unfold turn rotT rot; est [hu.reg]) fun x h => by
    have : ∀ j, pd j u x = 0 := fun j => (pd_congr j h).trans (pd_const j 0)
    simp only [turn, rotT, rot, this, smul_zero, sub_self]

lemma prod (hu : Test τ u) {w : Pt → F} (hw : Test τ w) :
    Test τ (fun x => (u x, w x)) where
  smooth := hu.smooth.prodMk hw.smooth
  supp := hasCompactSupport_iff_eventuallyEq.mpr <|
    (hasCompactSupport_iff_eventuallyEq.mp hu.supp).prodMk
      (hasCompactSupport_iff_eventuallyEq.mp hw.supp)
  past x hx := (hu.past x hx).prodMk (hw.past x hx)

lemma array {ι : Type} [Fintype ι] {u : ι → Pt → E} (hu : ∀ i, Test τ (u i)) :
    Test τ (fun x i => u i x) where
  smooth := contDiff_pi.mpr fun i => (hu i).smooth
  supp := hasCompactSupport_iff_eventuallyEq.mpr <|
    (eventually_all.mpr fun i => hasCompactSupport_iff_eventuallyEq.mp (hu i).supp).mono
      fun _ h => funext h
  past x hx := (eventually_all.mpr fun i => (hu i).past x hx).mono fun _ h => funext h

lemma smul (hu : Test τ u) {r : ScalF} (hr : Smooth r) :
    Test τ (fun x => r x • u x) :=
  hu.point_of (by intro; est [hu.reg]) fun _ h => by rw [h, smul_zero]

lemma grad (hu : Test τ u) : Test τ (grad4 u) :=
  array hu.pd_right

lemma hes (hu : Test τ u) : Test τ (hes4 u) :=
  array fun i => array fun j => (hu.pd_right j).pd_right i

lemma jets (hu : Test τ u) (k : ℝ) : Test τ (jet k u) :=
  hu.prod ((hu.grad.smul (by intro; est)).prod (hu.hes.smul (by intro; est)))

end Test

lemma Test.sum {τ} {ι : Type} [Fintype ι] {u : ι → Pt → E}
    (hu : ∀ i, Test τ (u i)) : Test τ (fun x => ∑ i, u i x) :=
  (array hu).point_of
    (by intro; est [fun i => (hu i).reg]) fun x h =>
      Finset.sum_eq_zero fun i _ => congrFun h i

lemma Test.smul_left {τ : ScalF} {r : ScalF} {u : Pt → E}
    (hr : Test τ r) (hu : Smooth u) :
    Test τ (fun x => r x • u x) :=
  hr.point_of (by intro; est [hr.reg]) fun _ h => by rw [h, zero_smul]

section
variable {τ : ℋ ScalF} {v : ℋ (Pt → E)}

lemma compact (h : Ev (Test τ v)) : Ev (Cpt v) :=
  h.mono (·.toCpt)

lemma regular (h : Ev (Test τ v)) : Ev (Smooth v) :=
  h.mono (·.reg)
end

lemma test_sub {τ : ℋ ScalF} {v y : ℋ (Pt → E)}
    (hv : Ev (Test τ v)) (hy : Ev (Test τ y)) :
    Ev (Test τ (v - y)) := by
  evt [hv, hy]; exact hv.sub hy

lemma ev_bool {p : ℋ (Bool → Prop)} (h : ∀ s : Bool, Ev (p s)) : Ev (∀ s, p s) :=
  eventually_all.mpr h

/-! ## Clock and causality -/

namespace ClockOK

variable {M : ℝ} {τ : ScalF}

lemma continuous (h : ClockOK M τ) : Continuous τ := by
  have h' : LipschitzWith (1/10) fun x : Pt => τ x - x 0 :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_mul_eq_div] using
        h.lipschitz x y
  have hadd : Continuous (fun x : Pt => τ x - x 0 + x 0) :=
    h'.continuous.add (continuous_apply 0)
  simpa only [sub_add_cancel] using hadd

/-- Preservation of the past with a quantitative time margin. -/
lemma earlier (h : ClockOK M τ) {x y : Pt}
    (hxy : ‖x - y‖ ≤ 4 * (x 0 - y 0)) :
    τ y ≤ τ x - (x 0 - y 0) / 2 := by
  linarith only [(abs_le.mp (h.lipschitz x y)).1, hxy, norm_nonneg (x-y)]

lemma mono (h : ClockOK M τ) {x y : Pt}
    (hxy : ‖x - y‖ ≤ 4 * (x 0 - y 0)) : τ y ≤ τ x := by
  refine (h.earlier hxy).trans (sub_le_self _ (by
    linarith only [hxy, norm_nonneg (x-y)]))

lemma back_le (h : ClockOK M τ) {k : ℝ} (hk : 0 ≤ k) (x : Pt) :
    τ (back k x) ≤ τ x := by
  apply h.mono
  simp only [back, sub_sub_cancel, Pi.sub_apply, X.cons_zero, X.norm_cons, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg Real.pi_pos.le hk), norm_zero]
  have := div_nonneg Real.pi_pos.le hk
  exact max_le (by linarith only [this]) (by positivity)

end ClockOK

/-! ## Half-period shifts -/

lemma tail_back (k : ℝ) (x : Pt) : X.tail (back k x) = X.tail x := by
  simp [back]

lemma rho_back (k : ℝ) (x : Pt) : rho k (back k x) = rho k x := by
  simp only [rho, rad, tail_back]

lemma pd_slide (k : ℝ) (i : Fin 4) (u : Pt → E) :
    pd i (slide k u) = slide k (pd i u) := by
  funext x
  unfold pd slide Function.comp back
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

lemma translate_cpt {u : Pt → E} (h : Cpt u) (d : Pt) : Cpt (fun x => u (x - d)) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  supp := h.supp.comp_homeomorph (Homeomorph.subRight d)

lemma slide_cpt (k : ℝ) {u : Pt → E} (h : Cpt u) : Cpt (slide k u) :=
  translate_cpt h _

section Gap

variable {u : Pt → E}

lemma Test.slide_test {M k : ℝ} {τ} (hu : Test τ u) (hc : ClockOK M τ) (hk : 0 ≤ k) :
    Test τ (slide k u) :=
  make (slide_cpt k hu.toCpt) hc.continuous fun x hx => hu.van ((hc.back_le hk x).trans_lt hx)

lemma Test.gap_test {M k : ℝ} {τ} (hu : Test τ u) (hc : ClockOK M τ) (hk : 0 ≤ k) :
    Test τ (gap k u) :=
  hu.sub (hu.slide_test hc hk)

lemma Smooth.pd' (hu : Smooth u) (i : Fin 4) : Smooth (pd i u) := by intro; est

lemma slide_smooth (k : ℝ) (hu : Smooth u) : Smooth (slide k u) :=
  smooth_of (hu.contDiff.comp (contDiff_id.sub contDiff_const))

end Gap

omit [NormedSpace ℝ E] in
lemma both_apply (k : ℝ) (u : Pt → E) (x : Pt) :
    both k u x = u x + u (back k x) := rfl

omit [NormedSpace ℝ E] in
lemma gap_apply (k : ℝ) (u : Pt → E) (x : Pt) :
    gap k u x = u x - u (back k x) := rfl

lemma pd_both (k : ℝ) {u : Pt → E} (hu : Smooth u) (x : Pt) (i) :
    pd i (both k u) x = pd i u x + pd i u (back k x) := by
  have h := pd_add i ((hu x).diff le_top) (((slide_smooth k hu) x).diff le_top)
  rw [pd_slide] at h
  exact h

lemma both_add (k : ℝ) {A : Type} [AddCommSemigroup A] (u v : Pt → A) :
    both k (u + v) = fun x => both k u x + both k v x :=
  funext fun _ => add_add_add_comm ..

lemma Smooth.sub {u v : Pt → E} (hu : Smooth u) (hv : Smooth v) : Smooth (u - v) :=
  fun x => (hu x).sub (hv x)

lemma smooth_gap (l : ℝ) {u : Pt → E} (hu : Smooth u) : Smooth (gap l u) :=
  hu.sub (slide_smooth _ hu)

/-! ## Operator coefficients -/

section Linear

lemma mulV_sub (b : EndMat) (u v : Val) :
    mulV b (u - v) = mulV b u - mulV b v :=
  funext fun _ => dotProduct_sub ..

lemma mulV_add (b : EndMat) (u v : Val) :
    mulV b (u + v) = mulV b u + mulV b v :=
  funext fun _ => dotProduct_add ..

lemma mulV_zero (b : EndMat) : mulV b 0 = 0 :=
  funext fun _ => dotProduct_zero ..

lemma mulV_smul (b : EndMat) (r : ℝ) (u : Val) :
    mulV b (r • u) = r • mulV b u :=
  funext fun _ => dotProduct_smul ..

lemma add_mulV (b c : EndMat) (u : Val) :
    mulV (b + c) u = mulV b u + mulV c u :=
  funext fun _ => add_dotProduct ..

lemma sub_mulV (b c : EndMat) (u : Val) :
    mulV (b - c) u = mulV b u - mulV c u :=
  funext fun _ => sub_dotProduct ..

lemma smul_mulV (r : ℝ) (b : EndMat) (u : Val) :
    mulV (r • b) u = r • mulV b u :=
  funext fun i => smul_dotProduct r (b i) u

lemma eye_mulV (u : Val) : mulV eye u = u := by
  funext i
  simp [mulV, eye]

private lemma add_three {G : Type} [AddCommMonoid G] (a b c d e f : G) :
    (a+b) + (c+d) + (e+f) = (a+c+e) + (b+d+f) :=
  (congrArg (· + (e+f)) (add_add_add_comm a b c d)).trans (add_add_add_comm ..)

lemma Op.run_add (b : Op) (i j : Jet Val) :
    b.run (i + j) = b.run i + b.run j := by
  simp only [run, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulV_add, smul_add,
    Finset.sum_add_distrib]
  exact add_three ..

lemma Op.add_run (b c : Op) (j : Jet Val) :
    Op.run (b + c) j = b.run j + c.run j := by
  simp only [run, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mulV, add_smul,
    Finset.sum_add_distrib]
  exact add_three ..

lemma Op.run_smul (b : Op) (r : ℝ) (j : Jet Val) :
    b.run (r • j) = r • b.run j := by
  simp only [run, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulV_smul,
    smul_add, Finset.smul_sum]
  simp_rw [SMulCommClass.smul_comm _ r]

lemma Op.smul_run (r : ℝ) (b : Op) (j : Jet Val) :
    Op.run (r • b) j = r • b.run j := by
  simp only [run, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mulV,
    smul_add, Finset.smul_sum, smul_assoc]

end Linear

def Op.clm : Op →L[ℝ] Jet Val →L[ℝ] Val :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ Op.run Op.add_run Op.smul_run Op.run_add
    (fun _ b _ => b.run_smul ..))

def mulVCLM : EndMat →L[ℝ] Val →L[ℝ] Val :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ mulV add_mulV smul_mulV mulV_add
    (fun _ _ _ => mulV_smul ..))

lemma Op.run_sub (b : Op) (i j : Jet Val) :
    b.run (i - j) = b.run i - b.run j :=
  (Op.clm b).map_sub i j

lemma Op.run_zero (b : Op) : b.run 0 = 0 :=
  (Op.clm b).map_zero

lemma Op.sub_run (b c : Op) (j : Jet Val) :
    Op.run (b - c) j = b.run j - c.run j :=
  (Op.clm.flip j).map_sub b c

section Regularity
variable {n : ℕ∞} {x : E}

@[est]
lemma Op.reg {g : E → Op} {f : E → Jet Val} (hg : CAt n g x) (hf : CAt n f x) :
    CAt n (fun y => (g y).run (f y)) x :=
  show CAt n (fun y => Op.clm (g y) (f y)) x from by est

@[est]
lemma mulV_reg {g : E → EndMat} {f : E → Val} (hg : CAt n g x) (hf : CAt n f x) :
    CAt n (fun y => mulV (g y) (f y)) x :=
  show CAt n (fun y => mulVCLM (g y) (f y)) x from by est

end Regularity

lemma Test.run {τ} {g : Pt → Op} {u : Pt → Jet Val}
    (hu : Test τ u) (hg : Smooth g) :
    Test τ (fun x => (g x).run (u x)) :=
  hu.point_of (by intro; est [hu.reg]) fun x h => by rw [h, Op.run_zero]

lemma Test.applyJet_test {τ} {g : Pt → Op} {u : TenF}
    (hu : Test τ u) (k : ℝ) (hg : Smooth g) :
    Test τ (applyJet k g u) :=
  (hu.jets k).run hg

lemma Test.matrix {τ} {g : Pt → EndMat} {u : TenF}
    (hu : Test τ u) (hg : Smooth g) :
    Test τ (fun x => mulV (g x) (u x)) :=
  hu.point_of (by intro; est [hu.reg]) fun x h => by rw [h, mulV_zero]

lemma Op.clm_apply (b : Op) (j : Jet Val) : Op.clm b j = b.run j := rfl

/-! ## Differential operators -/

section Expansion

variable {G : Princip} (hG : Smooth G)
include hG

lemma div_expand {u : Pt → E} (hu : Smooth u) (x : Pt) :
    Robust.divPrincipal G u x =
      principal G u x + ∑ j, (∑ i, pd i G x i j) • pd j u x := by
  unfold Robust.divPrincipal principal
  pdiff
  simp only [Finset.sum_add_distrib, Finset.sum_smul]
  rw [Finset.sum_comm, add_comm]
  rfl

lemma Q_expand (c : Robust.Drift IdS) {u : TenF} (hu : Smooth u) (x : Pt) :
    Robust.Q G c u x =
      principal G u x + ∑ j, mulV (low G c x j) (pd j u x) := by
  rw [Robust.Q, div_expand hG hu, add_assoc, add_comm (∑ _, _)]
  simp only [low, add_mulV, smul_mulV, eye_mulV, Finset.sum_add_distrib]
  rfl

lemma smooth_low {c : Robust.Drift IdS} (hc : Smooth c) :
    Smooth (low G c) := by
  unfold low
  intro; est

end Expansion

lemma Test.principal_test {τ} {u : Pt → E} (hu : Test τ u)
    {G : Princip} (hG : Smooth G) : Test τ (principal G u) :=
  sum fun i => sum fun j => ((hu.pd_right j).pd_right i).smul (by intro; est)

lemma Test.operator {τ} {u : TenF} (hu : Test τ u)
    {G : Princip} (hG : Smooth G) {c : Robust.Drift IdS} (hc : Smooth c) :
    Test τ (Robust.Q G c u) := by
  rw [funext (Q_expand hG c hu.reg)]
  refine (hu.principal_test hG).add ?_
  exact sum fun j => (hu.pd_right j).matrix (by intro; est [smooth_low hG hc])

def divergence (u : Pt → Four Val) (x : Pt) : Val :=
  ∑ i, pd i (fun y => u y i) x

lemma Test.diverge {τ} {u : Pt → Four Val} (hu : Test τ u) :
    Test τ (divergence u) := by
  refine Test.sum fun i => Test.pd_right ?_ i
  exact hu.point_of (by intro; est [hu.reg]) fun _ h => congrFun h i

@[est] lemma cAt_omega (m : Rot) {k x} : CAt k (omega m) x := by
  unfold omega rotVec; est

@[est] lemma cAt_G {W : Twist} {x : Pt} {k} (hw : CAt k W x) : CAt k W.G x := by
  unfold Twist.G outrigger; est

namespace PlateOK

variable {M : ℝ} {B : Plate} (h : PlateOK M B)
include h

lemma smooth_G : Smooth B.W.G := fun x => cAt_G (h.smooth_W x)

lemma smooth_rest : Smooth B.rest :=
  fun x => (h.smooth_S x).add (h.smooth_H x)

end PlateOK

end Fields

/-! ## Algebra of the wave operator -/

/-- Expanded wave operator, with general first order. -/
def wave (G : Princip) (b : Robust.Drift IdS) (u : TenF) (x : Pt) : Val :=
  principal G u x + ∑ i, mulV (b x i) (pd i u x)

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : Pt}

section Product

variable (G : Princip) (b : Robust.Drift IdS)

lemma hes_bilin {u : Pt → E} {v : Pt → F}
    (L : E →L[ℝ] F →L[ℝ] H)
    (hu : CAt 2 u x) (hv : CAt 2 v x) (i j : Fin 4) :
    pds [i, j] (fun y => L (u y) (v y)) x =
      L (pds [i, j] u x) (v x) + L (u x) (pds [i, j] v x) +
      (L (pd i u x) (pd j v x) + L (pd j u x) (pd i v x)) := by
  rw [pds_bilinear L [i, j] hu hv]
  have hh : splits [i, j] =
      [([i, j], []), ([j], [i]), ([i], [j]), ([], [i, j])] := by
    rw [show [i, j] = ([] ++ [i]) ++ [j] from rfl, splits_snoc, splits_snoc, splits_nil]
    rfl
  rw [hh]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pds_nil, pds_cons]
  abel

lemma principal_bilin {u : Pt → E} {v : Pt → F}
    (L : E →L[ℝ] F →L[ℝ] H)
    (hu : CAt 2 u x) (hv : CAt 2 v x) :
    principal G (fun y => L (u y) (v y)) x =
      L (principal G u x) (v x) + L (u x) (principal G v x) +
      ∑ i, ∑ j, G x i j • (L (pd i u x) (pd j v x) + L (pd j u x) (pd i v x)) := by
  simp only [principal, hes_bilin L hu hv, map_sum, map_smul,
    sum_apply, smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]

lemma principal_smul {f : ScalF} {u : Pt → E}
    (hf : CAt 2 f x) (hu : CAt 2 u x) :
    principal G (fun y => f y • u y) x =
      principal G f x • u x + f x • principal G u x +
      ∑ i, ∑ j, G x i j • (pd i f x • pd j u x + pd j f x • pd i u x) :=
  principal_bilin G (ContinuousLinearMap.lsmul ℝ ℝ) hf hu

lemma wave_smul {f : ScalF} {u : TenF}
    (hf : CAt 2 f x) (hu : CAt 2 u x) :
    wave G b (fun y => f y • u y) x =
      principal G f x • u x + f x • wave G b u x +
      (∑ i, ∑ j, G x i j • (pd i f x • pd j u x + pd j f x • pd i u x)) +
      ∑ i, pd i f x • mulV (b x i) (u x) := by
  have ho : (1 : ℕ∞) ≤ 2 := by decide
  ein_tensor [wave, principal_smul G hf hu, pd_smul _ (hf.diff ho) (hu.diff ho),
    mulV_add, mulV_smul]

lemma front_smul {f : ScalF} {u : TenF} (φ : ScalF)
    (hf : CAt 1 f x) (hu : CAt 1 u x) :
    front G b φ (fun y => f y • u y) x =
      (2 * ∑ j, (∑ i, G x i j * pd i φ x) * pd j f x) • u x +
        f x • front G b φ u x := by
  ein_tensor [front, pd_smul _ hf.diff1 hu.diff1, mulV_smul]

end Product

/-! ## Locality -/

section
variable {f g : Pt → E}

lemma grad_congr (h : f =ᶠ[𝓝 x] g) : grad4 f x = grad4 g x :=
  funext fun i => pd_congr i h

lemma hes_congr (h : f =ᶠ[𝓝 x] g) : hes4 f x = hes4 g x :=
  funext fun i => funext fun j => pds_congr [i, j] h

lemma principal_congr (G : Princip) (h : f =ᶠ[𝓝 x] g) :
    principal G f x = principal G g x := by
  simp only [Robust.principal, pds_congr _ h]

lemma grad_zero (h : f =ᶠ[𝓝 x] 0) : grad4 f x = 0 := by
  rw [grad_congr h]; exact funext fun _ => pd_const ..

lemma hes_zero (h : f =ᶠ[𝓝 x] 0) : hes4 f x = 0 := by
  rw [hes_congr h]
  exact funext fun i => funext fun j => pds_zero [i, j]

lemma principal_zero (G : Princip) (h : f =ᶠ[𝓝 x] 0) : principal G f x = 0 := by
  rw [principal_congr G (g := fun _ => 0) h]
  simp only [Robust.principal, pds_zero, smul_zero, Finset.sum_const_zero]

lemma jet_zero (t : ℝ) (h : f =ᶠ[𝓝 x] 0) : jet t f x = 0 := by
  rw [jet, h.self_of_nhds, grad_zero h, hes_zero h, smul_zero, smul_zero]
  rfl

end

/-! ## Wave linearity -/

section

variable (G : Princip) (b : Robust.Drift IdS) {u v : TenF}

lemma wave_add (hu : CAt 2 u x) (hv : CAt 2 v x) :
    wave G b (fun y => u y + v y) x = wave G b u x + wave G b v x := by
  have ho : (1 : ℕ∞) ≤ 2 := by decide
  simp only [wave, principal, pd_add _ (hu.diff ho) (hv.diff ho), mulV_add,
    pds_add [_, _] hu hv, smul_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

lemma wave_smul_const (hu : CAt 2 u x) (c : ℝ) :
    wave G b (fun y => c • u y) x = c • wave G b u x := by
  rw [wave_smul G b (CAt.const c) hu]
  have he : principal G (fun _ => c) x = 0 := by
    simp only [principal, pds_const_of_ne_nil [_, _] (by simp), smul_zero,
      Finset.sum_const_zero]
  simp only [he, pd_const, zero_smul, add_zero, smul_zero, Finset.sum_const_zero, zero_add]

lemma wave_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    wave G b (fun y => u y - v y) x = wave G b u x - wave G b v x := by
  rw [eq_sub_iff_add_eq]
  simpa only [sub_add_cancel] using
    (wave_add G b (u := fun y => u y - v y) (by est) hv).symm

lemma wave_congr (h : u =ᶠ[𝓝 x] v) : wave G b u x = wave G b v x := by
  simp only [wave, principal_congr _ h, pd_congr _ h]

end

lemma PlateOK.Q₀_eq {M : ℝ} {B : Plate} (h : PlateOK M B)
    {u : TenF} (hu : Smooth u) :
    B.Q₀ u = wave B.W.G (low B.W.G B.c) u :=
  funext (Q_expand h.smooth_G B.c hu)

/-! ## Jets and products -/

lemma jet_mul (k : ℝ) {f : ScalF} {u : Pt → E} (hf : CAt 2 f x) (hu : CAt 2 u x) :
    jet k (fun y => f y • u y) x - f x • jet k u x =
      (0,
        k⁻¹ • (fun i => pd i f x • u x),
        k⁻¹ ^ 2 • fun i j =>
          hes4 f x i j • u x + (pd i f x • pd j u x + pd j f x • pd i u x)) := by
  refine Prod.ext (sub_self _) (Prod.ext ?_ ?_)
  · funext i
    change k⁻¹ • pd i (fun y => f y • u y) x - f x • k⁻¹ • pd i u x = k⁻¹ • _
    rw [pd_smul i (hf.diff (by decide)) (hu.diff (by decide))]
    rw [smul_add, smul_comm k⁻¹ (f x), add_sub_cancel_right]
  · funext i j
    change k⁻¹ ^ 2 • hes4 (fun y => f y • u y) x i j -
      f x • k⁻¹ ^ 2 • hes4 u x i j = k⁻¹ ^ 2 • _
    rw [smul_comm (f x), ← smul_sub]
    congr 1
    rw [sub_eq_iff_eq_add, add_right_comm]
    exact hes_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hu i j

section

variable (k : ℝ) {u v : Pt → E}

lemma jet_smul (hu : CAt 2 u x) (c : ℝ) :
    jet k (fun y => c • u y) x = c • jet k u x := by
  rw [← sub_eq_zero]
  rw [jet_mul _ (CAt.const c) hu]
  have hh (i j : Fin 4) : hes4 (fun _ => c) x i j = 0 :=
    pds_const_of_ne_nil [i, j] (by simp) c
  simp only [hh, pd_const, zero_smul, add_zero]
  exact Prod.ext rfl (Prod.ext (smul_zero _) (smul_zero _))

lemma jet_congr (h : u =ᶠ[𝓝 x] v) : jet k u x = jet k v x := by
  rw [jet, jet, hes_congr h, grad_congr h, h.self_of_nhds]

lemma jet_add (hu : CAt 2 u x) (hv : CAt 2 v x) :
    jet k (fun y => u y + v y) x = jet k u x + jet k v x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [jet, Prod.snd_add, Prod.fst_add, ← smul_add] <;> congr 1
  · funext i
    have ho : (1 : ℕ∞) ≤ 2 := by decide
    exact pd_add i (hu.diff ho) (hv.diff ho)
  · exact funext fun i => funext fun j => pds_add [i, j] hu hv

lemma jet_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    jet k (u - v) x = jet k u x - jet k v x := by
  rw [eq_sub_iff_add_eq]
  simpa only [Pi.sub_apply, sub_add_cancel] using (jet_add k (u := u - v) (by est) hv).symm

end

lemma jet_slide (k : ℝ) (u : Pt → E) :
    jet k (slide k u) = slide k (jet k u) := by
  funext x
  unfold jet grad4 hes4
  simp only [pd_slide]
  rfl

lemma jet_gap (k : ℝ) {u : Pt → E} (hu : Smooth u) (x : Pt) :
    jet k (gap k u) x = gap k (jet k u) x := by
  rw [gap, jet_sub k (by est) (by est [slide_smooth k hu]), jet_slide]
  rfl

/-! ## Oscillatory fields -/

def carrier (k : ℝ) (φ : ScalF) (A : CTenF) (x : Pt) : Val :=
  osc (k * φ x) (A x)

/-- Amplitude shifted by a quarter period. -/
def quarter (A : CTenF) (x : Pt) := Complex.I • A x

lemma quarter_quarter (A : CTenF) : quarter (quarter A) = -A := by
  funext
  rw [quarter, quarter, smul_smul, Complex.I_mul_I, neg_one_smul]
  rfl

section

variable {n : ℕ∞} {z : E}

@[est]
lemma regular_cis {f : E → ℝ} (hf : CAt n f z) :
    CAt n (fun y => cis (f y)) z :=
  show CAt n (fun y => Complex.exp (Complex.ofRealCLM (f y) * Complex.I)) z from by est

@[est]
lemma regular_realPart {f : E → Ten ℂ} (hf : CAt n f z) :
    CAt n (fun y => realPart (f y)) z :=
  show CAt n (fun y i => Complex.reCLM (f y i)) z from by est

@[est]
lemma regular_osc {φ : E → ℝ} {f : E → Ten ℂ} (hp : CAt n φ z) (hf : CAt n f z) :
    CAt n (fun y => osc (φ y) (f y)) z := by
  unfold osc; est

end

lemma osc_zero (θ : ℝ) : osc θ 0 = 0 := by
  rw [osc, smul_zero, show realPart 0 = 0 from rfl, smul_zero]

lemma realPart_add (a b : Ten ℂ) : realPart (a + b) = realPart a + realPart b := rfl

lemma realPart_smul (c : ℝ) (a : Ten ℂ) : realPart (c • a) = c • realPart a := by
  funext
  simp [realPart]

lemma osc_add (θ : ℝ) (a b : Ten ℂ) : osc θ (a + b) = osc θ a + osc θ b := by
  simp only [osc, smul_add, realPart_add]

lemma osc_smul (θ c : ℝ) (a : Ten ℂ) : osc θ (c • a) = c • osc θ a := by
  rw [osc, osc, smul_comm _ c, realPart_smul, smul_comm]

lemma osc_neg (θ : ℝ) (a : Ten ℂ) : osc θ (-a) = -osc θ a := by
  simpa only [neg_one_smul] using osc_smul θ (-1) a

lemma osc_sub (θ : ℝ) (a b : Ten ℂ) : osc θ (a - b) = osc θ a - osc θ b := by
  simp only [sub_eq_add_neg, osc_add, osc_neg]

def realMap : Ten ℂ →L[ℝ] Val :=
  LinearMap.toContinuousLinearMap
    { toFun := realPart, map_add' := realPart_add, map_smul' := realPart_smul }

def oscMap (θ : ℝ) : Ten ℂ →L[ℝ] Val :=
  LinearMap.toContinuousLinearMap
    { toFun := osc θ, map_add' := osc_add θ, map_smul' := osc_smul θ }

lemma pd_osc_frozen (θ : ℝ) {A : CTenF} (hA : CAt 1 A x) (i : Fin 4) :
    pd i (osc θ ∘ A) x = osc θ (pd i A x) :=
  pd_clm i (oscMap θ) hA.diff1

lemma hes_osc_frozen (θ : ℝ) {A : CTenF} (hA : CAt 2 A x) (i j : Fin 4) :
    pds [i, j] (osc θ ∘ A) x = osc θ (pds [i, j] A x) :=
  pds_clm (oscMap θ) [i, j] hA

lemma cis_deriv (t : ℝ) : HasDerivAt cis (cis t * Complex.I) t := by
  simp only [cis]
  apply HasDerivAt.cexp
  simpa only [Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I)

lemma pd_cis {φ : ScalF} (h : CAt 1 φ x) (i : Fin 4) :
    pd i (fun y => cis (φ y)) x = pd i φ x • (cis (φ x) * Complex.I) := by
  rw [pd_chain i (cis_deriv _).differentiableAt h.diff1,
    (cis_deriv _).hasFDerivAt.fderiv]
  rfl

lemma pd_realPart {A : CTenF} (hA : CAt 1 A x) (i : Fin 4) :
    pd i (fun y => realPart (A y)) x = realPart (pd i A x) :=
  pd_clm i realMap hA.diff1

section Carrier

variable (k : ℝ) {φ : ScalF} {A : CTenF}

@[est]
lemma quarter_reg {n : ℕ∞} (hA : CAt n A x) : CAt n (quarter A) x := by
  unfold quarter; est

@[est]
lemma carrier_reg {n : ℕ∞} (hp : CAt n φ x) (hA : CAt n A x) :
    CAt n (carrier k φ A) x := by
  unfold carrier; est

lemma pd_quarter (hA : CAt 1 A x) (i : Fin 4) :
    pd i (quarter A) x = quarter (pd i A) x := by
  unfold quarter
  rw [pd_smul i (differentiableAt_const _) hA.diff1, pd_const, zero_smul, zero_add]

lemma pd_carrier (hp : CAt 1 φ x) (hA : CAt 1 A x) (i : Fin 4) :
    pd i (carrier k φ A) x =
      k • pd i φ x • carrier k φ (quarter A) x + carrier k φ (pd i A) x := by
  have hk : CAt 1 (fun y => k * φ y) x := by est
  have hc := regular_cis hk
  have hm : CAt 1 (fun y => cis (k * φ y) • A y) x := hc.smul hA
  have hr := regular_realPart hm
  unfold carrier osc
  rw [pd_smul i (differentiableAt_const _) hr.diff1, pd_const, zero_smul, zero_add,
    pd_realPart hm, pd_smul i hc.diff1 hA.diff1, pd_cis hk,
    pd_mul i (differentiableAt_const _) hp.diff1, pd_const, zero_mul, zero_add]
  rw [smul_assoc, ← smul_smul (cis _) Complex.I, realPart_add,
    realPart_smul, smul_add, smul_smul k, smul_comm (k * _)]
  rfl

/-- First subleading Hessian. -/
def bend (φ : ScalF) (u : TenF) (x : Pt) (i j : Fin 4) : Val :=
  hes4 φ x i j • u x +
    pd j φ x • pd i u x +
    pd i φ x • pd j u x

lemma hes_carrier (hp : CAt 2 φ x) (hA : CAt 2 A x) (i j : Fin 4) :
    pds [i, j] (carrier k φ A) x =
      (-(k ^ 2)) • (pd i φ x * pd j φ x) • carrier k φ A x +
      k • bend φ (osc (k * φ x) ∘ quarter A) x i j +
      pds [i, j] (osc (k * φ x) ∘ A) x := by
  have he : pd j (carrier k φ A) =ᶠ[𝓝 x]
      fun y => k • pd j φ y • carrier k φ (quarter A) y + carrier k φ (pd j A) y :=
    ((hp.ev (by simp)).and (hA.ev (by simp))).mono fun _ ⟨hp, ha⟩ =>
      pd_carrier k (by est) (by est) j
  rw [pds_cons, pds_cons, pds_nil, pd_congr i he, hes_osc_frozen _ hA]
  pdiff
  have hp' : CAt 1 φ x := by est
  have hA' : CAt 1 A x := by est
  have hq := quarter_reg hA'
  have hd : CAt 1 (pd j A) x := by est [hA]
  rw [pd_carrier k hp' hq, pd_carrier k hp' hd, quarter_quarter,
    bend, pd_osc_frozen _ hq, pd_osc_frozen _ hq]
  have hm : carrier k φ (-A) x = -carrier k φ A x := osc_neg ..
  rw [pd_quarter hA' j, hm]
  exact collect ..
where
  collect (p q : ℝ) (u a b c d : Val) :
      k • (a + q • (k • p • -u + b)) + (k • c + d) =
      (-(k ^ 2)) • (p*q) • u + k • (a + q • b + c) + d := by
    ein_tensor

variable (G : Princip) (b : Robust.Drift IdS)

lemma front_eq (hG : ∀ i j, G x i j = G x j i) (φ : ScalF) (u : TenF) :
    front G b φ u x =
      (∑ i, ∑ j, G x i j • bend φ u x i j) +
      ∑ i, pd i φ x • mulV (b x i) (u x) := by
  ein_tensor [front, bend] with [hG]

def nullity (H : Four (Four ℝ)) (q : Pt) := ∑ i, ∑ j, H i j * (q i * q j)

lemma principal_carrier (hp : CAt 2 φ x) (hA : CAt 2 A x) :
    principal G (carrier k φ A) x =
      (-(k ^ 2)) • nullity (G x) (grad4 φ x) • carrier k φ A x +
      k • (∑ i, ∑ j, G x i j • bend φ (osc (k * φ x) ∘ quarter A) x i j) +
      principal G (osc (k * φ x) ∘ A) x := by
  ein_tensor [principal, nullity, grad4, hes_carrier k hp hA]

/-- WKB formula with eikonal, transport and frozen-phase terms. -/
lemma wave_carrier (hG : ∀ i j, G x i j = G x j i) (hp : CAt 2 φ x) (hA : CAt 2 A x) :
    wave G b (carrier k φ A) x =
      (-(k ^ 2)) • nullity (G x) (grad4 φ x) • carrier k φ A x +
      k • front G b φ (osc (k * φ x) ∘ quarter A) x +
      wave G b (osc (k * φ x) ∘ A) x := by
  rw [wave, principal_carrier k G hp hA, wave, front_eq G b hG]
  have hp' : CAt 1 φ x := by est
  have hA' : CAt 1 A x := by est
  simp only [pd_carrier k hp' hA', mulV_add, mulV_smul, Finset.sum_add_distrib,
    pd_osc_frozen _ hA', ← Finset.smul_sum, smul_add]
  rw [add_add_add_comm, add_assoc _ (k • _) (k • _)]
  rfl

end Carrier

/-- Error in ideal jet approximation: derivatives hitting slow coefficients or phase bend. -/
lemma jet_carrier {φ : ScalF} {A : CTenF} {k : ℝ}
    (hp : CAt 2 φ x) (hA : CAt 2 A x) (hk : k ≠ 0) :
    jet k (carrier k φ A) x - oscJet (k * φ x) (grad4 φ x) (A x) =
      (0,
       k⁻¹ • grad4 (osc (k * φ x) ∘ A) x,
       k⁻¹ • bend φ (osc (k * φ x) ∘ quarter A) x +
         k⁻¹ ^ 2 • hes4 (osc (k * φ x) ∘ A) x) := by
  have hp' : CAt 1 φ x := by est
  have hA' : CAt 1 A x := by est
  refine Prod.ext (sub_self _) (Prod.ext ?_ ?_)
  · funext i
    simp only [jet, oscJet, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.smul_apply,
      grad4, pd_carrier k hp' hA', pd_osc_frozen _ hA']
    rw [smul_add, inv_smul_smul₀ hk]
    exact add_sub_cancel_left _ _
  · funext i j
    simp only [jet, oscJet, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
    change k⁻¹ ^ 2 • pds [i, j] (carrier k φ A) x - _ = _
    have hc : k⁻¹ ^ 2 * k = k⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    rw [hes_carrier k hp hA, smul_add, smul_add,
      smul_smul (k⁻¹ ^ 2) k, hc, neg_smul, smul_neg, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hk),
      neg_smul, add_assoc]
    exact add_sub_cancel_left _ _

lemma cis_sub_pi (θ : ℝ) : cis (θ - π) = -cis θ := by
  rw [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg,
    div_one]
  rfl

lemma osc_sub_pi (θ : ℝ) (a : Ten ℂ) : osc (θ - π) a = -osc θ a := by
  rw [← osc_neg, osc, cis_sub_pi, neg_smul, ← smul_neg]
  rfl

lemma oscJet_sub_pi (θ : ℝ) (q : Pt) (a : Ten ℂ) :
    oscJet (θ - π) q a = -oscJet θ q a := by
  simp only [oscJet, osc_sub_pi, smul_neg]
  rfl

lemma signedTime_back (k : ℝ) (hk : k ≠ 0) (s : Bool) (x : Pt) :
    k * signedTime s (back k x) = k * signedTime s x - π := by
  rw [signedTime, rad, tail_back, signedTime, rad, back,
    Pi.sub_apply, X.cons_zero, ← add_sub_right_comm, mul_sub,
    mul_div_cancel₀ _ hk]

/-! ## Regularity of beam -/

lemma regular_signedTime (s : Bool) {x : Pt} (hx : rad x ≠ 0) :
    CAt ⊤ (signedTime s) x := by
  unfold signedTime rad
  est
  exact fun h => hx (by rw [rad, h]; simp)

lemma PlateOK.smooth_beam {M : ℝ} {B : Plate} (h : PlateOK M B) (k : ℝ) (s : Bool) :
    Smooth (B.beam k s) := by
  intro x
  by_cases hx : rad x = 0
  · exact (contDiffAt_const (c := (0 : Val))).congr_of_eventuallyEq
      ((h.center s x hx).mono fun y hy => by
        change B.beam k s y = 0
        change B.A s y = 0 at hy
        rw [Plate.beam, hy, osc_zero, smul_zero])
  · unfold Plate.beam
    est [regular_signedTime s hx, smooth_cpt (h.amp s)]

lemma PlateOK.source_test {M : ℝ} {B : Plate} (h : PlateOK M B) {τ : ScalF}
    {F : Bool → ScalF} (hf : ∀ s, Test τ (F s)) (k : ℝ) :
    Test τ (B.source k F) :=
  Test.sum fun s => (hf s).smul_left (h.smooth_beam k s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
