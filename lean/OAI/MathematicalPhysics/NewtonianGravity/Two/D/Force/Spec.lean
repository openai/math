module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

open Filter Set Function
open scoped ComplexConjugate

abbrev Plane := PC 2
abbrev Space := Plane × ℂ

def form : Symp.Bil Space :=
  Symp.pull (std 3) pcSplit.symm.toContinuousLinearMap

lemma form_apply (x y : Space) :
    form x y = std 2 x.1 y.1 + (x.2.re * y.2.im - y.2.re * x.2.im) := by
  unfold form
  rw [Symp.pull_apply]
  exact std_join ..

/-- Position- and momentum-axis displacements. -/
def pos (i : Fin 2) (d : ℝ) : Plane := (Pi.single i d, 0)
def mom (i : Fin 2) (d : ℝ) : Plane := (0, Pi.single i d)

def xCoord (z : Plane) : ℝ := z.1 0

/-! ## Scripts -/

inductive Shear
  | x | p | xx | pp | xxx | xy | xq

/-- Elementary planar Hamiltonians. Time steps can have either sign. -/
def Shear.H (g : Shear) (z : Plane) : ℝ :=
  match g with
  | .x   => z.1 0
  | .p   => z.2 0
  | .xx  => (z.1 0)^2 / 2
  | .pp  => (z.2 0)^2 / 2
  | .xxx => (z.1 0)^3 / 3
  | .xy  => z.1 0 * z.1 1
  | .xq  => z.1 0 * z.2 1

def Shear.X (g : Shear) (z : Plane) : Plane :=
  match g with
  | .x   => -mom 0 1
  | .p   => pos 0 1
  | .xx  => -mom 0 (z.1 0)
  | .pp  => pos 0 (z.2 0)
  | .xxx => -mom 0 ((z.1 0)^2)
  | .xy  => -mom 0 (z.1 1) - mom 1 (z.1 0)
  | .xq  => pos 1 (z.1 0) - mom 0 (z.2 1)

def Shear.step (g : Shear) (t : ℝ) (z : Plane) : Plane := z + t • g.X z

/-- Quadratic generating `n' = a * conj n`. -/
def Q (a n : ℂ) : ℝ := (conj a * n^2).im / 2

/-- Spatial flow for the Hamiltonian `x Q`, for unit `a`. -/
def mixedStep (a : ℂ) (t : ℝ) (z : Space) : Space :=
  (z.1 - mom 0 (t * Q a z.2),
   Real.cosh (xCoord z.1 * t) • z.2 + Real.sinh (xCoord z.1 * t) • (a * conj z.2))

inductive Axis
  | re | im

def Axis.coeff : Axis → ℂ
  | .re => 1
  | .im => Complex.I

inductive Cmd
  | planar (g : Shear)
  | mixed (a : Axis)

def Cmd.H (g : Cmd) (z : Space) : ℝ :=
  match g with
  | .planar h => h.H z.1
  | .mixed a  => xCoord z.1 * Q a.coeff z.2

def Cmd.step (g : Cmd) (t : ℝ) (z : Space) : Space :=
  match g with
  | .planar h => (h.step t z.1, z.2)
  | .mixed a  => mixedStep a.coeff t z

abbrev Script := List (Cmd × ℝ)

/-- Execute a script from left to right. -/
def Script.act (l : Script) (z : Space) : Space :=
  l.foldl (fun y p => p.1.step p.2 y) z

def Script.Valid (l : Script) : Prop :=
  ∀ g t, (g,t) ∈ l → IsDyad t

/-! ## Programs and settings -/

structure Gate where
  /-- Planar input patch for this version. -/
  dom : Set Plane
  /-- Planned action, ignoring normal perturbations and hierarchy errors. -/
  go : Plane → Plane

def Gate.target (g : Gate) := g.go '' g.dom

/-- Realizable using a dyadic word from the elementary shear alphabet. -/
def Allowable (f : Plane → Plane) : Prop :=
  ∃ w : Word 2, w.Dyadic ∧ w.act = f

/-- The request for planar periods and accompanying choices,
made before choosing the soft model. -/
structure Program where
  gates : Set Gate
  /-- Scale exponent (cf. §D.3's `3H`). -/
  exp : ℕ
  /-- Buffered radius to support error estimates during the computation. -/
  radius : ℝ

structure Program.Valid (p : Program) : Prop where
  finite : p.gates.Finite
  nonempty : ∀ g ∈ p.gates, g.dom.Nonempty
  compact : ∀ g ∈ p.gates, IsCompact g.dom
  convex : ∀ g ∈ p.gates, Convex ℝ g.dom
  allowable : ∀ g ∈ p.gates, Allowable g.go
  inputs : p.gates.PairwiseDisjoint Gate.dom
  outputs : p.gates.PairwiseDisjoint Gate.target
  /- Leave room to attach two passages: one more outgoing instruction
  and one more incoming instruction. -/
  send : ∀ g ∈ p.gates, Disjoint g.dom (Metric.closedBall (pos 0 201) (1/2))
  receive : ∀ g ∈ p.gates, Disjoint g.target (Metric.closedBall (pos 0 101) (1/2))
  exponent : 0 < p.exp
  radius : 0 < p.radius

/-- Parameters for an instantiation.

* `w` determines the precision parameter `N = 2^w`. Think of `N`
  as analogous to exp(z K) in the paper. Using a power of two and
  comparing powers of N streamlines estimates and integer choices.
* `b` is the tape band length, in bits. -/
structure Setting where
  w : ℕ
  b : ℕ

def Setting.N (s : Setting) : ℝ := 2 ^ s.w

structure Setting.Valid (s : Setting) : Prop where
  lo : 1000 * s.w ≤ s.b
  hi : s.b ≤ s.N

/-- Tiny scale of test units in depth units. -/
def Program.sigma (p : Program) (s : Setting) : ℝ := (2 ^ (p.exp * s.b))⁻¹

/-! ## Moving frames -/

/-- At period boundaries test variables are represented affinely
in depth coordinates, including storage as offsets from tape data.
The linear part stays diagonal. We suppress types attached to time/config
so that frames and estimates compose simply. -/
structure Frame where
  center : Plane
  diag : Plane

structure Frame.Valid (σ : ℝ) (f : Frame) : Prop where
  norm : ‖f.diag‖ ≤ 1
  factor : ∀ i, f.diag.1 i * f.diag.2 i = σ ^ 2

def Frame.put (f : Frame) (z : Plane) : Plane := f.center + f.diag * z
def Frame.get (f : Frame) (z : Plane) : Plane := f.diag⁻¹ * (z - f.center)

def cis (t : ℝ) := Complex.exp (t * Complex.I)

/-- Spatial frame, extending the planar one by a rotation. Space on
the depth side is measured in fixed test-scale units in the normal pair. -/
def Frame.send (f : Frame) (φ : ℝ) (z : Space) : Space :=
  (f.put z.1, cis φ * z.2)

def Frame.recv (f : Frame) (φ : ℝ) (z : Space) : Space :=
  (f.get z.1, cis (-φ) * z.2)

/-- At the start, both positions are at unit scale. This lets outgoing
and incoming scripts wire directly to depth-level aiming boxes. -/
def rootFrame (σ mark : ℝ) : Frame :=
  ⟨mom 1 mark, (1, fun _ => σ ^ 2)⟩

/-! ## One-period engine -/

structure Model where
  /-- Length of one period in soft steps, same for every version. -/
  T : ℕ
  /-- Observation of the model state at an input step,
  as a function of the input to the period. -/
  read : ℕ → Plane → ℝ

structure Model.Works (r : ℕ) (p : Program) (s : Setting) (m : Model) : Prop where
  size : m.T ≤ s.N
  long : 0 < m.T
  reads : ∀ g ∈ p.gates, ∀ z ∈ g.dom, ∀ j < m.T, CBound (r+3) (m.read j) z s.N
  /-- At each start state the observation detects an x displacement
  in at least one step. (In the application one can detect by the fourth step.) -/
  detects : ∀ g ∈ p.gates, ∀ z ∈ g.dom, ∃ j < m.T,
    s.N⁻¹ ≤ |fderiv ℝ (m.read j) z (pos 0 1)|

open Real (sin)

structure TargetOK (s : Setting) (θ₀ : ℝ) : Prop where
  lo : Real.pi / 2 ≤ θ₀
  hi : θ₀ ≤ 3 * Real.pi / 2
  avoids : s.N ^ (-400 : ℤ) ≤ |sin θ₀|

/-- Actual implementation. The return map already counts T steps.
`dom` records admissibility. Regularity/estimates always use the
functions as given (totalized), even at domain boundaries. -/
structure Engine where
  through : Space → Space
  dom : Set Space
  θ : ℝ
  ε : ℝ
  a : ℂ

/-- One-period Hamiltonian to first order, in starting test coordinates. -/
def leading (m : Model) (e : Engine) (f : Frame) (φ : ℝ) (z : Space) : ℝ :=
  ∑ j ∈ Finset.range m.T,
    m.read j (f.put z.1) * Q (e.a * cis (-2 * (φ + j * e.θ))) z.2

def vh := Symp.ham (fun _ => form)

/-- Map expressed in the input/output frames. -/
def onePeriod (m : Model) (e : Engine) (f f' : Frame) (φ : ℝ) : Space → Space :=
  f'.recv (φ + m.T * e.θ) ∘ e.through ∘ f.send φ

structure Engine.Works (r : ℕ) (l : Script) (p : Program) (s : Setting)
    (m : Model) (θ₀ : ℝ) (e : Engine) : Prop where
  unit : ‖e.a‖ = 1
  lower : (2 ^ s.b : ℝ)⁻¹ ≤ e.ε
  upper : e.ε ≤ s.N ^ (-1000 : ℤ)
  angle : |e.θ - θ₀| ≤ s.N ^ (-1000 : ℤ)
  canStep : ∀ g ∈ p.gates, ∀ z : Space, z.1 ∈ g.dom → ‖z.2‖ ≤ p.radius → z ∈ e.dom
  /-- If the instruction realizes an exact identity between these frames,
  have first-order kick approximation. -/
  kick : ∀ g ∈ p.gates, ∀ f f' : Frame, f.Valid (p.sigma s) → f'.Valid (p.sigma s) →
    g.go ∘ f.put = f'.put →
    ∀ (φ : ℝ) (z : Space), ‖z‖ ≤ p.radius → f.put z.1 ∈ g.dom →
      CBound (r+1)
        (onePeriod m e f f' φ - (id + e.ε • vh (leading m e f φ)))
        z (e.ε * s.N ^ (-1000 : ℤ))

  /-- For a planar script operation we need only cruder approximation. -/
  planar : ∀ g ∈ p.gates, ∀ f f' : Frame, f.Valid (p.sigma s) → f'.Valid (p.sigma s) →
    ∀ (h : Shear) (t : ℝ), (Cmd.planar h, t) ∈ l → g.go ∘ f.put = f'.put ∘ h.step t →
    ∀ (φ : ℝ) (z : Space), ‖z‖ ≤ p.radius → f.put z.1 ∈ g.dom →
      CBound (r+1)
        (onePeriod m e f f' φ - (Cmd.planar h).step t)
        z (s.N ^ (-1000 : ℤ))

/-! ## Statement -/

/-- Test points subject to slightly offset input/output constraints.
Chosen to leave room for the outgoing and incoming actions. -/
def testDomain (l : Script) : Set Space :=
  {z | ‖z‖ ≤ 256 ∧ xCoord z.1 ∈ Icc 100 200 ∧
    ‖l.act z‖ ≤ 256 ∧ xCoord (l.act z).1 ∈ Icc 102 202}

def Success (r : ℕ) (l : Script) (p : Program) (s : Setting) (e : Engine) (δ : ℝ) : Prop :=
  ∃ (n : ℕ) (mark φ : ℝ), 0 < n ∧ |mark| ≤ 2 * p.sigma s ∧
    let f := rootFrame (p.sigma s) mark
    ∀ z ∈ testDomain l,
      (∀ i < n, e.through^[i] (f.send φ z) ∈ e.dom) ∧
      CBound r (f.recv φ ∘ e.through^[n] ∘ f.send φ - l.act) z δ

/-- For any differentiation order and script, we can request fixed planar period
instructions obeying the program validity requirements (mutually separate
on inputs and on outputs; realizable by elementary words; leave room to
attach outgoing and incoming actions).

Now given a sufficiently precise setting and a soft model for these
instructions, we can prescribe a target rotation angle within constraints.
Any actual engine implementing this request will iterate to
approximate the script on the whole test domain (possibly empty). -/
def Spec : Prop :=
  ∀ (r : ℕ) (l : Script), l.Valid →
    ∃ p : Program, p.Valid ∧
      ∀ δ : ℝ, 0 < δ → ∃ w₀ : ℕ, ∀ s : Setting, s.Valid → w₀ ≤ s.w →
        ∀ m : Model, Model.Works r p s m →
          ∃ θ₀ : ℝ, TargetOK s θ₀ ∧
            ∀ e : Engine, Engine.Works r l p s m θ₀ e → Success r l p s e δ

/-!
## Geometry of moving frames

Elementary lemmas used both in installing the engine and in running it.
In particular, on linear parts we keep separate a bound on the **forward**
frame (uniform) and one on the **inverse** (paying for small scale).
-/

open Symp
open scoped ContDiff

variable {r : ℕ∞ω}

/-! ### Coordinate bounds -/

lemma abs_pos_le (z : Plane) (i : Fin 2) : |z.1 i| ≤ ‖z‖ :=
  (norm_le_pi_norm z.1 i).trans (norm_fst_le _)

lemma abs_mom_le (z : Plane) (i : Fin 2) : |z.2 i| ≤ ‖z‖ :=
  (norm_le_pi_norm z.2 i).trans (norm_snd_le _)

lemma plane_norm_le_iff {z : Plane} {c : ℝ} :
    ‖z‖ ≤ c ↔ (∀ i, |z.1 i| ≤ c) ∧ ∀ i, |z.2 i| ≤ c := by
  refine ⟨fun h => ⟨fun i => (abs_pos_le z i).trans h, fun i => (abs_mom_le z i).trans h⟩,
    fun h => ?_⟩
  have hc : 0 ≤ c := (abs_nonneg _).trans (h.1 0)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hc, pi_norm_le_iff_of_nonneg hc]
  exact h

lemma abs_xCoord_le (z : Plane) : |xCoord z| ≤ ‖z‖ := abs_pos_le z 0

lemma abs_xCoord_sub_le (z w : Plane) : |xCoord z - xCoord w| ≤ ‖z - w‖ :=
  abs_xCoord_le (z - w)

@[simp] lemma pos_norm (i : Fin 2) (d : ℝ) : ‖pos i d‖ = |d| := by
  rw [pos, Prod.norm_mk, Pi.norm_single, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]

@[simp] lemma mom_norm (i : Fin 2) (d : ℝ) : ‖mom i d‖ = |d| := by
  rw [mom, Prod.norm_mk, Pi.norm_single, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]

/-! ### Rotation -/

@[simp] lemma norm_cis (φ : ℝ) : ‖cis φ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma norm_cis_mul (φ : ℝ) (n : ℂ) : ‖cis φ * n‖ = ‖n‖ := by
  rw [norm_mul, norm_cis, one_mul]

lemma cis_add (φ ψ : ℝ) : cis (φ + ψ) = cis φ * cis ψ := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] lemma cis_zero : cis 0 = 1 := by
  rw [cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

lemma conj_cis (φ : ℝ) : conj (cis φ) = cis (-φ) := by
  rw [cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

lemma cis_two_mul (φ : ℝ) : cis (2 * φ) = cis φ ^ 2 := by
  rw [two_mul, cis_add, sq]

lemma Q_cis (a : ℂ) (φ : ℝ) (n : ℂ) :
    Q a (cis φ * n) = Q (a * cis (-2 * φ)) n := by
  rw [Q, Q, map_mul, conj_cis, neg_mul, neg_neg, cis_two_mul, mul_pow, ← mul_assoc]

/-! ### Frames in the plane -/

/-- Diagonal linear map. -/
def diagL (d : Plane) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.mul ℝ _ d

lemma diagL_apply (d z : Plane) : diagL d z = d * z := rfl

lemma norm_diagL_le (d : Plane) : ‖diagL d‖ ≤ ‖d‖ :=
  (diagL d).opNorm_le_bound (norm_nonneg _) (norm_mul_le d)

namespace Frame

variable (f : Frame)

lemma put_sub (z w : Plane) : f.put z - f.put w = f.diag * (z - w) := by
  unfold put
  rw [add_sub_add_left_eq_sub, mul_sub]

lemma contDiff_put : ContDiff ℝ r f.put :=
  contDiff_const.add (diagL f.diag).contDiff

lemma put_deriv (z : Plane) : HasFDerivAt f.put (diagL f.diag) z :=
  (diagL f.diag).hasFDerivAt.const_add f.center

namespace Valid

variable {f} {σ : ℝ}

lemma norm_diagL (hf : f.Valid σ) : ‖diagL f.diag‖ ≤ 1 :=
  (norm_diagL_le _).trans hf.norm

lemma mul_bound (hf : f.Valid σ) (z : Plane) : ‖f.diag * z‖ ≤ ‖z‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hf.norm)

lemma put_dist (hf : f.Valid σ) (z w : Plane) :
    dist (f.put z) (f.put w) ≤ dist z w := by
  rw [dist_eq_norm, put_sub, dist_eq_norm]
  exact hf.mul_bound _

private lemma dot (hf : f.Valid σ) (u v : Rn 2) :
    (f.diag.1 * u) ⬝ᵥ (f.diag.2 * v) = σ ^ 2 * (u ⬝ᵥ v) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, hf.factor]

theorem diag_preserves (hf : f.Valid σ) :
    Preserves (σ ^ 2 • std 2) (std 2) (diagL f.diag) := by
  intro x y
  change std 2 (f.diag * x) (f.diag * y) = σ ^ 2 * std 2 x y
  rw [std_apply, std_apply, mul_sub]
  exact congrArg₂ (· - ·) (hf.dot _ _) (hf.dot _ _)

lemma put_preserves (hf : f.Valid σ) (z : Plane) :
    Preserves (σ ^ 2 • std 2) (std 2) (fderiv ℝ f.put z) := by
  rw [(f.put_deriv z).fderiv]
  exact hf.diag_preserves

lemma factor_ne (hf : f.Valid σ) (hσ : σ ≠ 0) (i : Fin 2) :
    f.diag.1 i ≠ 0 ∧ f.diag.2 i ≠ 0 :=
  mul_ne_zero_iff.mp <| (hf.factor i).symm ▸ pow_ne_zero 2 hσ

lemma inv_mul (hf : f.Valid σ) (hσ : σ ≠ 0) :
    f.diag⁻¹ * f.diag = 1 :=
  Prod.ext (funext fun i => inv_mul_cancel₀ (hf.factor_ne hσ i).1)
    (funext fun i => inv_mul_cancel₀ (hf.factor_ne hσ i).2)

private lemma inv_bound {x y : ℝ} (hσ : σ ≠ 0)
    (h : x * y = σ ^ 2) (hy : |y| ≤ 1) : |x⁻¹| ≤ (σ ^ 2)⁻¹ := by
  have hx : x ≠ 0 := (mul_ne_zero_iff.mp (h.symm ▸ pow_ne_zero 2 hσ)).1
  rw [← one_div (σ ^ 2), le_div_iff₀ (sq_pos_of_ne_zero hσ),
    ← abs_of_nonneg (sq_nonneg σ), ← abs_mul, ← h, inv_mul_cancel_left₀ hx]
  exact hy

lemma norm_diag_inv (hf : f.Valid σ) (hσ : σ ≠ 0) : ‖f.diag⁻¹‖ ≤ (σ ^ 2)⁻¹ := by
  have ⟨h1, h2⟩ := plane_norm_le_iff.mp hf.norm
  exact plane_norm_le_iff.mpr
    ⟨fun i => inv_bound hσ (hf.factor i) (h2 i),
     fun i => inv_bound hσ ((mul_comm ..).trans (hf.factor i)) (h1 i)⟩

lemma get_put (hf : f.Valid σ) (hσ : σ ≠ 0) (z : Plane) :
    f.get (f.put z) = z := by
  rw [get, put, add_sub_cancel_left, ← mul_assoc, hf.inv_mul hσ, one_mul]

lemma put_get (hf : f.Valid σ) (hσ : σ ≠ 0) (z : Plane) :
    f.put (f.get z) = z := by
  rw [put, get, ← mul_assoc, mul_comm f.diag, hf.inv_mul hσ, one_mul, add_sub_cancel]

end Valid

end Frame

/-! ### Spatial frames -/

/-- Linear part for a spatial frame (allowing also scaling in the normal pair). -/
def blockL (d : Plane) (k : ℂ) : Space →L[ℝ] Space :=
  (diagL d).prodMap (ContinuousLinearMap.mul ℝ ℂ k)

lemma blockL_apply (d : Plane) (k : ℂ) (z : Space) :
    blockL d k z = (d * z.1, k * z.2) := rfl

lemma norm_blockL_le {d : Plane} {k : ℂ} {C : ℝ}
    (hd : ‖d‖ ≤ C) (hk : ‖k‖ ≤ C) :
    ‖blockL d k‖ ≤ C := by
  have hC := (norm_nonneg _).trans hd
  refine (blockL d k).opNorm_le_bound hC fun z => ?_
  rw [blockL_apply, Prod.norm_mk, max_le_iff]
  exact ⟨(norm_mul_le ..).trans (mul_le_mul hd (norm_fst_le _) (norm_nonneg _) hC),
    (norm_mul_le ..).trans (mul_le_mul hk (norm_snd_le _) (norm_nonneg _) hC)⟩

lemma detC_mul (k n m : ℂ) :
    (k * n).re * (k * m).im - (k * m).re * (k * n).im =
      ‖k‖ ^ 2 * (n.re * m.im - m.re * n.im) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.mul_im]
  ring

namespace Frame.Valid

variable {f : Frame} {σ : ℝ}

lemma recv_send (hf : f.Valid σ) (hσ : σ ≠ 0) (φ : ℝ) (z : Space) :
    f.recv φ (f.send φ z) = z := by
  simp only [recv, send, hf.get_put hσ, ← mul_assoc, ← cis_add,
    neg_add_cancel, cis_zero, one_mul, Prod.mk.eta]

lemma send_recv (hf : f.Valid σ) (hσ : σ ≠ 0) (φ : ℝ) (z : Space) :
    f.send φ (f.recv φ z) = z := by
  simp only [send, recv, hf.put_get hσ, ← mul_assoc, ← cis_add,
    add_neg_cancel, cis_zero, one_mul, Prod.mk.eta]

def equiv (hf : f.Valid σ) (hσ : σ ≠ 0) (φ : ℝ) : Space ≃ Space :=
  ⟨f.send φ, f.recv φ, hf.recv_send hσ φ, hf.send_recv hσ φ⟩

end Frame.Valid

/-! ### Parameters and the initial frame -/

lemma Setting.one_le_N (s : Setting) : 1 ≤ s.N :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

lemma Setting.N_pos (s : Setting) : 0 < s.N := one_pos.trans_le s.one_le_N

section
variable (p : Program) (s : Setting)

lemma Program.sigma_pos : 0 < p.sigma s := by
  unfold Program.sigma; positivity

lemma Program.sigma_le_one : p.sigma s ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

lemma rootFrame_valid (mark : ℝ) :
    (rootFrame (p.sigma s) mark).Valid (p.sigma s) := by
  have h : |(p.sigma s) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (p.sigma_pos s).le (p.sigma_le_one s)
  exact ⟨plane_norm_le_iff.mpr ⟨fun _ => abs_one.le, fun _ => h⟩, fun _ => one_mul _⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force
