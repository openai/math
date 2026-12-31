module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg

open scoped Names

open_stabilization_methods

/-!
# The harmonic quadratic and its polarization

Here is a local calculation useful for many different parts of Ha, Cd.
Expand the reduced equation wave source `P` as

* a harmonic-gauge quadratic (polarized by `harm`);
* gauge prescription and constraint feedback terms.

The formula uses two simple products of the first derivatives and
Christoffels. Its gradient-slot variation `tangent` is
particularly useful in a pure-frequency direction `ζ ⊗ h`; on a ray
this form will directly give the subprincipal transport identity,
as well as the collinear part in the quadratic interactions.

This approach gets the different transports and quadratic interactions
from one computation, rather than e.g. using gauge invariance and
separate computations in special frames. For this calculation we use
*physical metric* variables as in `PDE.Ein`.

Also treat the scale-chart form (as in `Reduced`) and the two
auxiliary equations.

## Main results

In namespace `EAlg.Reaction`:

* `P_formula`, `tangent_mod` (polarized, one leg of frequency form)
* `response_rate`, `correction_rate` for the two auxiliary transports
* `tangent_collinear`: quadratic interaction yielding effective stress
* `quad_mod`, `quad_null`: in scale-chart variables
* `rhs_quad`, affine dependence, actuator pulses, for `ReducedAPI`
* Symbols `fderiv_form_rhs`, `Q_mod`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.TensorRing.Gen
open SmoothBranching SmoothBranching.EAlg

open Matrix
open scoped Matrix.Norms.Elementwise

open SmoothBranching.PDE.Ein
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "U" => Ix → G

/-! ## Physical variables

### Some directional derivative helpers -/

namespace Varies
open SmoothBranching.EAlg.Varies

variable {m n : Type*} [Fintype m] [Fintype n]

theorem minv [DecidableEq n] {f : ℝ → Matrix n n ℝ} {x v} (h : Varies f x v)
    (hx : x.det ≠ 0) :
    Varies (fun t => (f t)⁻¹) x⁻¹ (-(x⁻¹ * v * x⁻¹)) :=
  (h.map (differentiableAt_matrix_inv hx)).change_deriv (fderiv_matrix_inv hx v)

theorem entry {f : ℝ → Matrix m n ℝ} {x v} (h : Varies f x v) (i j) :
    Varies (fun t => f t i j) (x i j) (v i j) :=
  h.clm (entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem smul_const {f : ℝ → ℝ} {x v} (h : Varies f x v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) :
    Varies (fun t => f t • a) (x • a) (v • a) :=
  (h.smul (Varies.const a)).change_deriv (by rw [smul_zero, add_zero])

theorem mul_const {f : ℝ → ℝ} {x v} (h : Varies f x v) (a : ℝ) :
    Varies (fun t => f t * a) (x * a) (v * a) :=
  h.smul_const a

theorem dvol_var {f : ℝ → G} {g k} (h : Varies f g k) (hg : (mat g).det ≠ 0) :
    Varies (fun t => dvol (f t)) (dvol g) (dvol g * tr g k / 2) :=
  (h.map (dvol_diff hg)).change_deriv (by rw [fderiv_dvol hg, dens_dot])

theorem damping_var {f : ℝ → G} {g k} (h : Varies f g k)
    (hg : (mat g).det ≠ 0) (s : Settings) :
    Varies (fun t => damping s (mat (f t))) (damping s (mat g))
      ((-tr g k / 4) • damping s (mat g)) := by
  have hd := dvol_pos hg
  have hw := Real.sqrt_pos.mpr hd
  have v := h.dvol_var hg
  have w : Varies (fun t => (√(dvol (f t)))⁻¹) (√(dvol g))⁻¹
      ((-tr g k / 4) * (√(dvol g))⁻¹) := by
    refine ⟨by rw [h.value],
      ((v.deriv.sqrt (by rw [h.value]; exact hd.ne')).inv
        (by rw [h.value]; exact hw.ne')).congr_deriv ?_⟩
    rw [h.value, Real.sq_sqrt hd.le]
    field_simp
    ring
  exact (w.smul_const s.2.1).change_deriv (mul_smul ..)

end Varies

namespace Reaction

open Reduced (gBase)

/-! ### Pairings -/

def ip (m n : M) : ℝ := ∑ i, ∑ j, m i j * n i j

/-- Two-index pairing using inverse metric on each index. -/
def pair (g : G) (m n : M) : ℝ := ip ((mat g)⁻¹ * m * (mat g)⁻¹) n

theorem pair_sym (g m n) : pair g m n = pair g n m := by
  simp only [pair, ip, mul_apply]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem pair_tr (g m n) : pair g mᵀ n = pair g m nᵀ := by
  simp only [pair, ip, mul_apply, transpose_apply]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem pair_add (g m n p) :
    pair g (m + n) p = pair g m p + pair g n p := by
  simp only [pair, Matrix.mul_add, ip, Matrix.add_apply,
    add_mul, Finset.sum_add_distrib]

theorem pair_add' (g m n p) :
    pair g m (n + p) = pair g m n + pair g m p := by
  rw [pair_sym, pair_add, pair_sym, pair_sym _ p]

theorem pair_smul (g) (r : ℝ) (m n) :
    pair g (r • m) n = r * pair g m n := by
  simp only [pair, Matrix.mul_smul, Matrix.smul_mul, ip, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem pair_smul' (g) (r : ℝ) (m n) :
    pair g m (r • n) = r * pair g m n := by
  rw [pair_sym, pair_smul, pair_sym]

theorem pair_sub (g m n p) :
    pair g (m - n) p = pair g m p - pair g n p := by
  rw [eq_sub_iff_add_eq, ← pair_add, sub_add_cancel]

theorem pair_sub' (g m n p) :
    pair g m (n - p) = pair g m n - pair g m p := by
  rw [eq_sub_iff_add_eq, ← pair_add', sub_add_cancel]

theorem pair_symmMat {n : M} (hs : n.IsSymm) (g m) :
    pair g (symmMat m) n = pair g m n := by
  rw [symmMat_apply, pair_smul, pair_add, pair_tr, hs.eq]
  ring

variable {g : G}

theorem varies_trace {f : ℝ → G} {k} (h : Varies f g k)
    (hg : (mat g).det ≠ 0) (m : M) :
    Varies (fun t => ip (mat (f t))⁻¹ m) (ip (mat g)⁻¹ m) (-pair g (mat k) m) := by
  have v := (h.clm mat).minv hg
  have u := Varies.sum fun i => Varies.sum fun j => (v.entry i j).mul_const (m i j)
  apply u.change_deriv
  simp only [pair, ip, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-! ### Algebraic gauge prescription -/

theorem base_diff (hg : (mat g).det ≠ 0) (s) :
    DifferentiableAt ℝ (fun k => gaugeBase s (mat k)) g :=
  (gaugeBase_cd (k := 1) contDiffAt_const mat.contDiff.contDiffAt hg).differentiableAt one_ne_zero

theorem gBase_eq (hg : (mat g).det ≠ 0) (s k) :
    gBase s g k =
      -(mat k *ᵥ (contractGamma (mat g) (background s) + damping s (mat g)) +
        mat g *ᵥ ((fun i => -pair g (mat k) (background s i)) +
          (-tr g k / 4) • damping s (mat g))) := by
  have l := Varies.line g k
  have v := (Varies.pi fun i => varies_trace l hg (background s i)).add (l.damping_var hg s)
  have r := (Varies.const s.1).sub ((l.clm mat).mv v)
  rw [zero_sub] at r
  exact (l.map (base_diff hg s)).unique r

theorem base_linear (m : M) :
    IsLinearMap ℝ (fun s => gaugeBase s m) :=
  ⟨fun _ _ => Reduced.gaugeBase_add .., fun _ _ => Reduced.gaugeBase_coeff ..⟩

theorem base_total_diff (hg : (mat g).det ≠ 0) (s) :
    DifferentiableAt ℝ (fun p : Settings × G => gaugeBase p.1 (mat p.2)) (s, g) :=
  (gaugeBase_cd (x := (s, g)) (k := 1) contDiffAt_fst
    (mat.contDiff.comp contDiff_snd).contDiffAt hg).differentiableAt one_ne_zero

theorem fderiv_base (hg : (mat g).det ≠ 0) (s ds k) :
    fderiv ℝ (fun p : Settings × G => gaugeBase p.1 (mat p.2)) (s, g) (ds, k) =
      gBase s g k + gaugeBase ds (mat g) := by
  have hf := base_total_diff hg s
  let L := (IsLinearMap.mk' _ (base_linear (mat g))).toContinuousLinearMap
  have l := Varies.line g k
  have r := Varies.line s ds
  rw [show (ds, k) = (0, k) + (ds, 0) from (Prod.ext (zero_add ds) (add_zero k)).symm,
      map_add]
  exact congrArg₂ (· + ·)
    ((((Varies.const s).prodMk l).map hf).unique (l.map (base_diff hg s)))
    (((r.prodMk (Varies.const g)).map hf).unique (r.clm L))

theorem varies_base {r : ℝ → Settings} {s ds} (u : Varies r s ds)
    {m : ℝ → G} {k} (v : Varies m g k) (hg : (mat g).det ≠ 0) :
    Varies (fun t => gaugeBase (r t) (mat (m t))) (gaugeBase s (mat g))
      (gBase s g k + gaugeBase ds (mat g)) := by
  rw [← fderiv_base hg]
  exact (u.prodMk v).map (base_total_diff hg s)

/-! ### Christoffels

Let `d` be the metric gradient. Introduce the Christoffels with index lowered,
`K`, and an index permutation `W`. Then `dᵢ = Wᵢ + Wᵢᵀ` by metric compatibility.
Here `turn` simply moves an index of the metric gradient.
-/

def field (d : U) (i : Ix) : M :=
  mat (d i)

def turn (d : U) (i : Ix) : M :=
  of fun a b => field d a b i

def K (d : U) (i : Ix) : M :=
  symmMat (turn d i) - (1/2 : ℝ) • field d i

def W (d : U) (i : Ix) : M :=
  of fun a b => K d a i b

def conn (g : G) (d : U) : Ix → M :=
  gamma (mat g) (field d)

def traceCov (g : G) (d : U) : X :=
  gaugePrincipal (mat g) (field d)

theorem K_sym (d i) : (K d i).IsSymm :=
  (isSymm_symmMat _).sub ((isSymm_mat _).smul _)

theorem field_W (d i) : field d i = W d i + (W d i)ᵀ := by
  refine Matrix.ext fun a b => ?_
  simp only [W, K, symmMat_apply, turn, field, mat_apply, transpose_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, of_apply]
  tensor_ring! [show ∀ i j k, d i (ix j k) = d i (ix k j) from fun i => apply_ix_swap _]

theorem turn_K (d i) : turn d i = K d i + (W d i)ᵀ := by
  refine Matrix.ext fun a b => ?_
  rw [turn, of_apply, field_W]
  change K d b a i + K d i a b = _ + K d b i a
  rw [(K_sym d b).apply, add_comm]

theorem conn_eq (g d c i j) :
    conn g d c i j = ∑ b, (mat g)⁻¹ c b * K d b i j := by
  rw [conn, gamma, of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [K, symmMat_apply, turn, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    transpose_apply, of_apply, smul_eq_mul]
  ring

theorem conn_sym (g d c) : (conn g d c).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [transpose_apply, conn_eq, conn_eq]
  simp only [show ∀ b, K d b j i = K d b i j from fun b => (K_sym d b).apply ..]

theorem traceCov_eq (g d i) :
    traceCov g d i = ip (mat g)⁻¹ (K d i) := by
  simp only [traceCov, gaugePrincipal, ip, K, symmMat_apply, turn, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, transpose_apply, of_apply]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem chr_eq (g : G) (d i a b) :
    chr (g, d) i (ix a b) = conn g d i a b := by
  rw [chr_ix]
  rfl

/-! ### Evaluating the reduced quadratic

Evaluate Ricci with second derivatives of the metric set to zero; the gradient
terms there combine to give a contraction against trace and the metric pairing
of `W`s.
-/

theorem fderiv_gamma (hg : (mat g).det ≠ 0) (d k c i j) :
    fderiv ℝ (fun m => gamma m (field d)) (mat g) (mat k) c i j =
      -∑ a, ∑ b, (mat g)⁻¹ c a * mat k a b * conn g d b i j := by
  have v := (Varies.line g k).clm mat
  have hf : DifferentiableAt ℝ (fun m => gamma m (field d)) (mat g) :=
    (gamma_cd (x := mat g) (k := 1) contDiffAt_id contDiffAt_const hg).differentiableAt
      one_ne_zero
  have u := ((v.map hf).apply c).entry i j
  have w := Varies.sum fun b => ((v.minv hg).entry c b).mul_const (K d b i j)
  rw [(u.congr (.of_forall fun _ => conn_eq _ d c i j)).unique w]
  simp only [conn_eq, Matrix.neg_apply, mul_apply]
  tensor_ring!

theorem dGaugeLow_eq (hg : (mat g).det ≠ 0) (s ds d i j) :
    dGaugeLow s ds (mat g) (field d) i j =
      -pair g (field d i) (K d j) + (gBase s g (d i) + gaugeBase (ds i) (mat g)) j := by
  have l := Varies.line g (d i)
  have r := Varies.line s (ds i)
  have hf : DifferentiableAt ℝ (fun p : Settings × M => gauge p.1 p.2 (field d)) (s, mat g) :=
    (gauge_cd (x := (s, mat g)) (k := 1) contDiffAt_fst contDiffAt_snd contDiffAt_const
      hg).differentiableAt one_ne_zero
  have u := ((r.prodMk (l.clm mat)).map hf).apply j
  have w := (varies_trace l hg (K d j)).add ((varies_base r l hg).apply j)
  exact u.unique (w.congr (.of_forall fun t =>
    congrArg (· + _) (traceCov_eq (g + t • d i) d j).symm))

/-- The simple product difference in the harmonic quadratic. -/
def exchange (g : G) (d e : U) : M :=
  of fun i j => pair g (turn d i) (turn e j) - pair g (K d i) (K e j)

def contract (g : G) (d : U) (c : X) : M :=
  mat ((chr (g, d))ᵀ *ᵥ c)

/-- Harmonic quadratic in metric gradients, written as a bilinear form
(we don't symmetrize it). -/
def harm (g : G) (d e : U) : M :=
  (2 : ℝ) • (exchange g d e - contract g e (traceCov g d))

def baseGrad (s : Settings) (ds : Ix → Settings) (g : G) (d : U) : Ix → X :=
  fun i => gBase s g (d i) + gaugeBase (ds i) (mat g)

theorem contract_apply (g d c i j) :
    contract g d c i j = ∑ b, c b * conn g d b i j := by
  simp only [contract, mat_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [transpose_apply, chr_eq, mul_comm]

theorem ricLow_formula (hg : (mat g).det ≠ 0) (d i j) :
    ricLow (mat g) (field d) i j =
      -(contract g d (traceCov g d)) i j + pair g (W d i) (W d j) := by
  rw [contract_apply]
  have e (c b k l) :
      fderiv ℝ (fun m => gamma m (field d)) (mat g) (field d c) b k l =
        -∑ p, ∑ q, (mat g)⁻¹ b p * field d c p q * conn g d q k l :=
    fderiv_gamma hg d (d c) b k l
  simp only [ricLow, connectionRic, of_apply, e]
  rw [← conn]
  simp only [conn_eq, field_W, traceCov_eq, pair, ip, mul_apply, Matrix.add_apply, W,
    transpose_apply, of_apply]
  tensor_ring! [(isSymm_mat g).inv.apply,
    show ∀ i j k, K d i j k = K d i k j from fun i j k => (K_sym d i).apply ..]

theorem ricLow_sym (hg : (mat g).det ≠ 0) (d) :
    (ricLow (mat g) (field d)).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [transpose_apply, ricLow_formula hg, ricLow_formula hg, pair_sym, contract,
    (isSymm_mat _).apply]

theorem exchange_self (g d i j) :
    exchange g d d i j = pair g (W d i) (W d j) +
      (pair g (field d i) (K d j) + pair g (field d j) (K d i)) / 2 := by
  rw [exchange, of_apply, turn_K, turn_K, pair_add, pair_add', pair_add',
    field_W, field_W, pair_add, pair_add, pair_sym _ (K d i) (W d j)ᵀ]
  simp only [pair_tr, (K_sym d j).eq, (K_sym d i).eq, transpose_transpose]
  ring

theorem P_formula (hg : (mat g).det ≠ 0) (s ds d) :
    P s ds (mat g) (field d) =
      harm g d d -
        (2 : ℝ) • (symGrad (baseGrad s ds g d) -
          feed s (mat g) (gauge s (mat g) (field d))) := by
  rw [P, symmMat_of_isSymm]
  · refine Matrix.ext fun i j => ?_
    simp only [harm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      symGrad_apply, ricLow_formula hg, exchange_self, baseGrad, dGaugeLow_eq hg]
    ring
  · exact ((ricLow_sym hg d).sub (isSymm_symmMat _)).add (feed_symm ..)

theorem gaugeBase_zero (m) : gaugeBase 0 m = 0 := gaugeBase_target 0 _

theorem gBase_zero (g) : gBase 0 g = 0 := by
  simp [Reduced.gBase, gaugeBase_zero]

theorem feed_zero_left (m c) : feed 0 m c = 0 := feed_target 0 ..

theorem baseGrad_zero (g d) : baseGrad 0 0 g d = 0 := by
  funext i
  simp only [baseGrad, gBase_zero, Pi.zero_apply, gaugeBase_zero, add_zero]
  rfl

theorem P_zero (hg : (mat g).det ≠ 0) (d) : P 0 0 (mat g) (field d) = harm g d d := by
  rw [P_formula hg, baseGrad_zero, feed_zero_left, sub_zero, symGrad_linear.map_zero,
    smul_zero, sub_zero]

/-! ### Gradient variation and polarization -/

theorem exchange_transpose (g d e) : (exchange g d e)ᵀ = exchange g e d := by
  refine Matrix.ext fun i j => ?_
  simp only [exchange, transpose_apply, of_apply]
  exact congrArg₂ (· - ·) (pair_sym ..) (pair_sym ..)

theorem field_line (d) (r : ℝ) (e) :
    field (d + r • e) = field d + r • field e := by
  funext i
  simp only [field, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

theorem traceCov_line (g d) (r : ℝ) (e) :
    traceCov g (d + r • e) = traceCov g d + r • traceCov g e := by
  rw [traceCov, field_line, (gaugePrincipal_linear _).map_add,
    (gaugePrincipal_linear _).map_smul]
  rfl

theorem turn_line (d) (r : ℝ) (e i) :
    turn (d + r • e) i = turn d i + r • turn e i := by
  rw [turn, field_line]
  rfl

theorem K_line (d) (r : ℝ) (e i) :
    K (d + r • e) i = K d i + r • K e i := by
  rw [K, turn_line, field_line, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    smul_add, add_sub_add_comm, smul_comm _ r, ← smul_sub]
  rfl

theorem exchange_line (g d) (r : ℝ) (e f) :
    exchange g (d + r • e) f = exchange g d f + r • exchange g e f := by
  refine Matrix.ext fun i j => ?_
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, turn_line,
    K_line, pair_add, pair_smul]
  ring

theorem exchange_line' (g f d) (r : ℝ) (e) :
    exchange g f (d + r • e) = exchange g f d + r • exchange g f e := by
  rw [← exchange_transpose, exchange_line, transpose_add, transpose_smul,
    exchange_transpose, exchange_transpose]

theorem harm_line (g d) (r : ℝ) (e f) :
    harm g (d + r • e) f = harm g d f + r • harm g e f := by
  rw [harm, exchange_line, contract, traceCov_line, mulVec_add, mulVec_smul, map_add, map_smul,
    add_sub_add_comm, ← smul_sub, smul_add, smul_comm _ r]
  rfl

theorem harm_line' (g f d) (r : ℝ) (e) :
    harm g f (d + r • e) = harm g f d + r • harm g f e := by
  rw [harm, exchange_line', contract, chr_add, chr_smul, transpose_add, transpose_smul,
    add_mulVec, smul_mulVec, map_add, map_smul, add_sub_add_comm, ← smul_sub,
    smul_add, smul_comm _ r]
  rfl

/-- Gradient derivative of the wave source. -/
def tangent (s : Settings) (g : G) (d e : U) : M :=
  harm g d e + harm g e d -
    (2 : ℝ) • (symGrad (fun i => gBase s g (e i)) - feed s (mat g) (traceCov g e))

theorem P_line (hg : (mat g).det ≠ 0) (s ds d) (r : ℝ) (e) :
    P s ds (mat g) (field (d + r • e)) =
      P s ds (mat g) (field d) + r • tangent s g d e + r ^ 2 • P 0 0 (mat g) (field e) := by
  have hb : baseGrad s ds g (d + r • e) =
      baseGrad s ds g d + r • (fun i => gBase s g (e i)) := by
    funext i
    simp only [baseGrad, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rw [add_right_comm]
  have hc : gauge s (mat g) (field (d + r • e)) =
      gauge s (mat g) (field d) + r • traceCov g e := by
    rw [gauge, ← traceCov, traceCov_line, add_right_comm]
    rfl
  rw [P_formula hg, P_formula hg, P_zero hg, harm_line, harm_line', harm_line',
    hb, symGrad_linear.map_add, symGrad_linear.map_smul, hc,
    (feed_linear ..).map_add, (feed_linear ..).map_smul, tangent]
  module

theorem tangent_zero (g d e) : tangent 0 g d e = harm g d e + harm g e d := by
  rw [tangent, gBase_zero, feed_zero_left, sub_zero,
    show (fun i => (0 : G →L[ℝ] X) (e i)) = 0 from rfl, symGrad_linear.map_zero,
    smul_zero, sub_zero]

theorem feed_congr {s t : Settings} (h : s.2 = t.2) (m c) :
    feed s m c = feed t m c := by
  unfold feed feedCol damping background
  rw [h]

theorem P_target (hg : (mat g).det ≠ 0) (s ds d b db) :
    P (s + target b) (ds + fun i => target (db i)) (mat g) (field d) =
      P s ds (mat g) (field d) -
      (2 : ℝ) • (symGrad db - feed s (mat g) b) := by
  have he : (s + target b).2 = s.2 := add_zero _
  have hb : baseGrad (s + target b) (ds + fun i => target (db i)) g d =
      baseGrad s ds g d + db := by
    funext i
    rw [baseGrad, Pi.add_apply, Pi.add_apply, Reduced.gBase_congr he,
      Reduced.gaugeBase_add_target, ← add_assoc]
    rfl
  rw [P_formula hg, P_formula hg, hb, gauge, Reduced.gaugeBase_add_target,
    ← add_assoc, ← gauge, feed_congr he, (feed_linear ..).map_add,
    symGrad_linear.map_add, add_sub_add_comm, smul_add, sub_add_eq_sub_sub]

/-! ### Frequency form -/

open SmoothBranching.WJ (modGrad)

theorem traceCov_mod (hg : (mat g).det ≠ 0) (ζ h) :
    traceCov g (modGrad ζ h) = lorenz g ζ *ᵥ h := by
  unfold traceCov field
  rw [Reduced.gaugePrincipal_eq_sum hg]
  simp only [modGrad, mulVec_smul, ← smul_mulVec, ← sum_mulVec, sum_lorenz]

def along (g : G) (d : U) (l : X) : M :=
  of fun a j => ∑ b, l b * conn g d a b j

/-- Infinitesimal action on the two slots. -/
def slot (R : M) (h : G) : G :=
  ten (mat h * R + Rᵀ * mat h)

theorem mat_slot (R h) : mat (slot R h) = mat h * R + (mat h * R)ᵀ := by
  rw [slot, ← (isSymm_mat h).eq, ← transpose_mul, (isSymm_mat h).eq]
  apply mat_ten_of_isSymm
  rw [Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]

theorem inv_contract (hg : (mat g).det ≠ 0) (i j) :
    ∑ b, mat g i b * (mat g)⁻¹ b j = if i = j then 1 else 0 :=
  (Matrix.ext_iff.mpr (mul_inv_mat hg) i j).trans (one_apply ..)

theorem conn_lower (hg : (mat g).det ≠ 0) (d i j k) :
    ∑ b, mat g i b * conn g d b k j = W d k i j := by
  simp only [conn_eq, W, of_apply]
  tensor_ring! [inv_contract hg]

theorem along_metric (hg : (mat g).det ≠ 0) (d l) :
    slot (along g d l) g = ∑ i, l i • d i := by
  apply mat_injective
  rw [mat_slot, map_sum]
  simp only [map_smul, show ∀ i, mat (d i) = _ from field_W d]
  refine Matrix.ext fun i j => ?_
  simp only [along, Matrix.add_apply, mul_apply, transpose_apply, of_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  tensor_ring! [conn_lower hg d]

def moment (g : G) (d : U) (h : G) : X :=
  fun i => pair g (mat h) (K d i)

open Reduced (rayVec)

theorem field_mod (ζ h i) : field (modGrad ζ h) i = ζ i • mat h :=
  map_smul mat ..

theorem turn_mod (ζ h i) :
    turn (modGrad ζ h) i = vecMulVec ζ (mat h i) := by
  refine Matrix.ext fun a b => ?_
  rw [turn, of_apply, field_mod, Matrix.smul_apply, (isSymm_mat _).apply]
  rfl

theorem pair_turn_mod (g ζ h d i j) :
    pair g (turn (modGrad ζ h) i) (W d j)ᵀ =
      (mat h * along g d (rayVec g ζ)) i j := by
  simp only [pair, ip, turn_mod, mul_apply, vecMulVec_apply, transpose_apply, W, along,
    rayVec, mulVec, dotProduct, of_apply, conn_eq]
  tensor_ring! [(isSymm_mat g).inv.apply,
    show ∀ i j k, K d i k j = K d i j k from fun i => (K_sym d i).apply]

theorem exchange_mod (g ζ h d i j) :
    exchange g (modGrad ζ h) d i j =
      (mat h * along g d (rayVec g ζ)) i j + ζ i * moment g d h j / 2 := by
  rw [exchange, of_apply, K, turn_K d, pair_add', pair_turn_mod, pair_sub,
    pair_symmMat (K_sym d j), field_mod, pair_smul, pair_smul, moment]
  ring

theorem contract_mod (g ζ h c i j) :
    contract g (modGrad ζ h) c i j =
      (ζ i * (mat h *ᵥ rayVec g c) j + ζ j * (mat h *ᵥ rayVec g c) i -
      (c ⬝ᵥ rayVec g ζ) * mat h i j) / 2 := by
  simp only [contract_apply, conn_eq, K, symmMat_apply, turn, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, transpose_apply, of_apply, field_mod, rayVec, mulVec, dotProduct]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem symGrad_mod (ζ v) :
    (2 : ℝ) • symGrad (modGrad ζ v) = mat (symGauge ζ *ᵥ v) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, symGrad_apply, modGrad, Pi.smul_apply,
    smul_eq_mul, mat_apply, symGauge_ix]
  ring

def correction (s : Settings) (g : G) (d : U) (h : G) : X :=
  mat h *ᵥ rayVec g (traceCov g d) - moment g d h + gBase s g h

def response (s : Settings) (g : G) (d : U) (c : X) : G :=
  (chr (g, d))ᵀ *ᵥ c - ten (feed s (mat g) c)

theorem mat_response (s g d c) :
    mat (response s g d c) = contract g d c - feed s (mat g) c := by
  rw [response, map_sub, contract, mat_ten_of_isSymm (feed_symm ..)]

theorem response_zero (s g d) : response s g d 0 = 0 := by
  rw [response, mulVec_zero, feed_zero, map_zero, sub_zero]

/-- Pure-frequency variation. With `ζ` a ray covector, the four terms correspond to

* scalar weight,
* connection on tensor indices,
* gauge, and
* constraint coupling.
-/
theorem tangent_mod (hg : (mat g).det ≠ 0) (s d ζ h) :
    tangent s g d (modGrad ζ h) =
      mat ((traceCov g d ⬝ᵥ rayVec g ζ) • h +
        (2 : ℝ) • slot (along g d (rayVec g ζ)) h -
        symGauge ζ *ᵥ correction s g d h -
        (2 : ℝ) • response s g d (lorenz g ζ *ᵥ h)) := by
  have hgr : (fun i => gBase s g (modGrad ζ h i)) = modGrad ζ (gBase s g h) :=
    funext fun _ => map_smul ..
  rw [tangent, harm, harm, traceCov_mod hg, hgr, smul_sub _ (symGrad _), symGrad_mod,
    ← exchange_transpose, map_sub, map_sub, map_add, map_smul, map_smul, map_smul,
    mat_slot, mat_response]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
    exchange_mod, contract_mod, smul_eq_mul]
  have e (v) : mat (symGauge ζ *ᵥ v) i j = _ := symGauge_ix ζ v i j
  simp only [e, correction, Pi.add_apply, Pi.sub_apply]
  ring

/-! ### Consequences for the subsidiary transports -/

theorem contractGamma_conn (g d) :
    contractGamma (mat g) (conn g d) = rayVec g (traceCov g d) := by
  funext i
  simp only [contractGamma, rayVec, conn_eq, mulVec, dotProduct, traceCov_eq, ip]
  tensor_ring!

theorem tr_chr (g d c) :
    tr g ((chr (g, d))ᵀ *ᵥ c) = traceCov g d ⬝ᵥ rayVec g c := by
  simp only [tr_eq, rayVec, mulVec, dotProduct, transpose_apply, chr_eq, conn_eq, traceCov_eq,
    ip]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem contract_mv (g d c l) :
    contract g d c *ᵥ l = (along g d l)ᵀ *ᵥ c := by
  funext i
  simp only [mulVec, dotProduct, transpose_apply, contract_apply, along, of_apply]
  tensor_ring! [show ∀ a i j, conn g d a j i = conn g d a i j from fun a => (conn_sym g d a).apply]

theorem lorenz_chr (hg : (mat g).det ≠ 0) (d ζ c) :
    lorenz g ζ *ᵥ (chr (g, d))ᵀ *ᵥ c =
      (along g d (rayVec g ζ))ᵀ *ᵥ c - (traceCov g d ⬝ᵥ rayVec g c / 2) • ζ := by
  rw [lorenz_formula hg, tr_chr, ← contract, contract_mv]
  rfl

theorem dot_rayVec (g v w) : v ⬝ᵥ rayVec g w = w ⬝ᵥ rayVec g v := by
  rw [rayVec, dot_mv, (isSymm_mat g).inv.eq, dotProduct_comm, rayVec]

theorem pair_outer (g v w m) :
    pair g (vecMulVec v w) m = rayVec g v ⬝ᵥ m *ᵥ rayVec g w := by
  simp only [pair, ip, mul_apply, vecMulVec_apply, rayVec, mulVec, dotProduct]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem pair_symGauge (g ζ v) {m : M} (hs : m.IsSymm) :
    pair g (mat (symGauge ζ *ᵥ v)) m = 2 * (rayVec g ζ ⬝ᵥ m *ᵥ rayVec g v) := by
  have : mat (symGauge ζ *ᵥ v) = vecMulVec ζ v + (vecMulVec ζ v)ᵀ := by
    refine Matrix.ext fun i j => ?_
    rw [mat_apply, symGauge_ix]
    rfl
  rw [this, pair_add, pair_tr, hs.eq, pair_outer, two_mul]

theorem rayVec_mv (hg : (mat g).det ≠ 0) (v) : rayVec g (mat g *ᵥ v) = v :=
  inv_mv hg _

theorem moment_symGauge (hg : (mat g).det ≠ 0) (d ζ v) :
    moment g d (symGauge ζ *ᵥ mat g *ᵥ v) =
      (2 : ℝ) • (mat g *ᵥ along g d (rayVec g ζ) *ᵥ v) := by
  funext i
  rw [moment, pair_symGauge g ζ _ (K_sym d i), rayVec_mv hg]
  have e (j k) : ∑ b, mat g i b * conn g d b j k = K d i j k :=
    conn_lower hg d i k j
  simp only [along, mulVec, dotProduct, Pi.smul_apply, of_apply]
  tensor_ring! [e]

open Reduced (rateC rateX)

theorem response_rate (hg : (mat g).det ≠ 0) {ζ : X} (hq : rayVec g ζ 0 ≠ 0) (s d c) :
    (2 : ℝ) • ((along g d (rayVec g ζ))ᵀ *ᵥ c - lorenz g ζ *ᵥ response s g d c) =
      (2 * rayVec g ζ 0) • rateC s g (traceCov g d) ζ c := by
  rw [rateC, smul_inv_smul₀ (mul_ne_zero two_ne_zero hq),
    response, mulVec_sub, lorenz_chr hg]
  module

theorem correction_rate (hg : (mat g).det ≠ 0) {ζ : X} (hq : rayVec g ζ 0 ≠ 0) (s d v) :
    -(mat g *ᵥ ((2 * rayVec g ζ 0) • rateX s g (traceCov g d) ζ v +
      (2 : ℝ) • (along g d (rayVec g ζ) *ᵥ v))) =
      correction s g d (symGauge ζ *ᵥ mat g *ᵥ v) := by
  rw [rateX, smul_inv_smul₀ (mul_ne_zero two_ne_zero hq), mulVec_add, mulVec_sub,
    mulVec_neg, mulVec_smul, mv_inv hg, mulVec_smul, correction, moment_symGauge hg,
    Reduced.mat_symGauge, dot_rayVec g ζ, dot_rayVec g (mat g *ᵥ v), rayVec_mv hg]
  abel

/-! ### Collinear interactions -/

theorem dewitt_pair (hg : (mat g).det ≠ 0) (h k) :
    h ⬝ᵥ dewitt g *ᵥ k / dvol g =
      (pair g (mat h) (mat k) - tr g h * tr g k / 2) / 2 := by
  rw [dot_mv, (dewitt_sym hg).eq, dewitt_dot hg, raise_mulVec, smul_dotProduct, smul_eq_mul,
    show dualTen ((mat g)⁻¹ * mat h * (mat g)⁻¹) ⬝ᵥ k = pair g (mat h) (mat k)
      from dualTen_dot _ k,
    ← mul_sub, mul_div_assoc, mul_div_cancel_left₀ _ (dvol_pos hg).ne']

theorem two_contract_mod (g ζ h c) :
    (2 : ℝ) • contract g (modGrad ζ h) c =
      mat (symGauge ζ *ᵥ mat h *ᵥ rayVec g c) -
        (c ⬝ᵥ rayVec g ζ) • mat h := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, Matrix.sub_apply, mat_apply, symGauge_ix, contract_mod,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

variable {ζ : X} {h k : G}

theorem mv_rayVec (hg : (mat g).det ≠ 0) (hh : lorenz g ζ *ᵥ h = 0) :
    mat h *ᵥ rayVec g ζ = (tr g h / 2) • ζ :=
  sub_eq_zero.mp ((lorenz_formula hg ..).symm.trans hh)

theorem along_zero (hg : (mat g).det ≠ 0) (hp : quadChar g ζ = 0)
    (hh : lorenz g ζ *ᵥ h = 0) :
    along g (modGrad ζ h) (rayVec g ζ) = 0 := by
  change ζ ⬝ᵥ rayVec g ζ = 0 at hp
  refine transpose_injective (ext_mulVec fun c => ?_)
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  beta_reduce
  rw [transpose_zero, zero_mulVec, smul_zero, ← contract_mv, ← smul_mulVec,
    two_contract_mod, sub_mulVec, Reduced.mat_symGauge, hp, zero_smul, zero_add,
    mv_dot, (isSymm_mat _).eq, mv_rayVec hg hh, smul_mulVec, mv_rayVec hg hh,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (rayVec g c), dot_rayVec, smul_smul,
    mul_comm, sub_self]

theorem moment_collinear (hg : (mat g).det ≠ 0)
    (hh : lorenz g ζ *ᵥ h = 0) (hk : lorenz g ζ *ᵥ k = 0) :
    moment g (modGrad ζ h) k = (-(h ⬝ᵥ dewitt g *ᵥ k / dvol g)) • ζ := by
  rw [dewitt_pair hg]
  funext i
  have e : mat h i ⬝ᵥ rayVec g ζ = (tr g h / 2) * ζ i :=
    congrFun (mv_rayVec hg hh) i
  rw [moment, pair_sym, K, pair_sub, pair_symmMat (isSymm_mat k), field_mod,
    pair_smul, pair_smul, turn_mod, pair_outer, dot_mv, (isSymm_mat k).eq,
    mv_rayVec hg hk, smul_dotProduct, smul_eq_mul, dot_rayVec, e, Pi.smul_apply, smul_eq_mul]
  ring

theorem rayVec_zero (g) : rayVec g 0 = 0 := mulVec_zero _

theorem slot_zero (k) : slot 0 k = 0 := by
  rw [slot, transpose_zero, zero_mul, mul_zero, add_zero, map_zero]

theorem tangent_collinear (hg : (mat g).det ≠ 0) (hp : quadChar g ζ = 0)
    (hh : lorenz g ζ *ᵥ h = 0) (hk : lorenz g ζ *ᵥ k = 0) :
    ten (tangent 0 g (modGrad ζ h) (modGrad ζ k)) =
      (-(h ⬝ᵥ dewitt g *ᵥ k / dvol g)) • (symGauge ζ *ᵥ ζ) := by
  simp only [tangent_mod hg, ten_mat, along_zero hg hp hh, hk, response_zero,
    slot_zero, correction, traceCov_mod hg, hh, zero_dotProduct, zero_smul,
    smul_zero, rayVec_zero, mulVec_zero, moment_collinear hg hh hk, gBase_zero,
    _root_.zero_apply, add_zero, zero_sub, mulVec_neg, mulVec_smul,
    sub_zero, neg_neg]

end Reaction

namespace Reaction
open scoped SmoothBranching.SmoothAt

open Reduced SmoothBranching.WJ

/-! ## The quadratic in scale-chart variables

The wave source in the new variables is again exactly quadratic (plus
linear and constant terms) in the gradient. We identify this with `quad`,
defined by differentiation. These formulas hold even without `Good`.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_quadratic {f : E → F} {d e} {a b}
    (hf : DifferentiableAt ℝ f d)
    (h : ∀ r : ℝ, f (d + r • e) = f d + r • a + r ^ 2 • b) :
    fderiv ℝ f d e = a := by
  have t : Varies (fun x : ℝ => x) 0 1 := ⟨rfl, hasDerivAt_id' 0⟩
  have v := ((Varies.const (f d)).add (t.smul_const a)).add ((t.smul t).smul_const b)
  simp only [one_smul, zero_smul, smul_zero, zero_add, add_zero] at v
  exact ((Varies.line d e).map hf).unique
    (v.congr (.of_forall fun r => by simpa only [smul_eq_mul, sq] using (h r).symm))

theorem quadratic_hessian {f : E → F} (hf : ∀ d, ContDiffAt ℝ 2 f d)
    (h : ∀ d e, f (d + e) = f d + fderiv ℝ f d e + f e)
    (d e) :
    fderiv ℝ (fderiv ℝ f) 0 d e = fderiv ℝ f d e := by
  have h' (x y) : fderiv ℝ f x y = f (x + y) - f x - f y := by rw [h]; abel
  have sym (x y) : fderiv ℝ f x y = fderiv ℝ f y x := by rw [h', h', add_comm x]; abel
  have l := Varies.line (0 : E) d
  have h0 := (hf 0).fderiv_right (m := 1) (by decide)
  have v := (l.map (h0.differentiableAt one_ne_zero)).apply_const e
  have hd (x) := (hf x).differentiableAt (by decide)
  have w := (((l.add (Varies.const e)).map (hd _)).sub (l.map (hd _))).sub (Varies.const (f e))
  rw [v.unique (w.congr (.of_forall fun _ => (h' ..).symm)),
    zero_add, add_zero, sym 0, map_zero, sub_zero, sub_zero, sym]

end

local notation "Z" => Param × Jet1 G

/-- Derivative of the lift matrix: variation by v, input k. -/
def bendLift (u k : G) : G →L[ℝ] G :=
  (2 * size k) • dBody u + ddBody u k

theorem bendLift_smul (u k) (r : ℝ) : bendLift u (r • k) = r • bendLift u k := by
  rw [bendLift, bendLift, size_smul, map_smul, smul_add, smul_smul, mul_left_comm 2]

def corrTangent (z : Z) (e : U) : Hess G :=
  fun i j =>
    rho z i • (lift z.2.1 *ᵥ e j) + rho z j • (lift z.2.1 *ᵥ e i) +
    bendLift z.2.1 (e i) (z.2.2 j) + bendLift z.2.1 (e j) (z.2.2 i)

def srcTangent (z : Z) (e : U) : G :=
  ten (tangent z.1.1.1 (body z.2.1) (state z).2 (fun i => lift z.2.1 *ᵥ e i)) -
    boxJet (invG z.2.1) (corrTangent z e)

def rhsTangent (z : Z) (e : U) : G :=
  (normE z.2.1)⁻¹ *ᵥ dewitt (body z.2.1) *ᵥ srcTangent z e

theorem rho_zero (u e i) : rho (0, u, e) i = 2 * size (e i) := zero_add _

theorem rho_line (p u d) (r : ℝ) (e i) :
    rho (p, u, d + r • e) i = rho (p, u, d) i + r * rho (0, u, e) i := by
  rw [rho_zero]
  simp only [rho, Pi.add_apply, Pi.smul_apply, size_add, size_smul]
  ring

theorem state0 (u e) : (state (0, u, e)).2 = fun i => lift u *ᵥ e i := by
  funext i
  simp only [state, rho_zero, lift_mulVec]

theorem state_line (p u d) (r : ℝ) (e) :
    (state (p, u, d + r • e)).2 = (state (p, u, d)).2 + r • (state (0, u, e)).2 := by
  funext i
  simp only [state, rho_line, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  module

theorem corr_line (p u d) (r : ℝ) (e) :
    corr (p, u, d + r • e) = corr (p, u, d) +
      r • corrTangent (p, u, d) e + r ^ 2 • corr (0, u, e) := by
  funext i j
  simp only [corr, corrTangent, state, rho_line, rho_zero, lift_mulVec,
    Pi.add_apply, Pi.smul_apply, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, zero_smul, add_zero, map_add, map_smul, bendLift,
    _root_.add_apply, _root_.smul_apply]
  rw [ddBody_symm u (e j) (d i)]
  module

theorem boxJet_add (m) (f g : Hess G) :
    boxJet m (f + g) = boxJet m f + boxJet m g := by
  simp only [boxJet, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem boxJet_smul (m) (r : ℝ) (f : Hess G) :
    boxJet m (r • f) = r • boxJet m f := by
  simp only [boxJet, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem src_eq (z : Z) :
    src z = dewitt (body z.2.1) *ᵥ
      (ten (P z.1.1.1 z.1.1.2 (mat (body z.2.1)) (field (state z).2)) -
        boxJet (invG z.2.1) (corr z) - (2 * pot z) • body z.2.1) := rfl

theorem src_line {u} (h : (mat (body u)).det ≠ 0) (p d) (r : ℝ) (e) :
    src (p, u, d + r • e) = src (p, u, d) +
      r • (dewitt (body u) *ᵥ srcTangent (p, u, d) e) +
      r ^ 2 • src (0, u, e) := by
  simp only [src_eq, srcTangent, pot, Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero,
    zero_smul, sub_zero, ← mulVec_smul, ← mulVec_add]
  congr 1
  rw [state_line, P_line h, state0, corr_line]
  simp only [map_add, map_smul, boxJet_add, boxJet_smul]
  module

private theorem singular {u} (h : ¬ (mat (body u)).det ≠ 0) : (normE u)⁻¹ = 0 := by
  rw [normE, den, invG,
    nonsing_inv_apply_not_isUnit (mat (body u)) (mt isUnit_iff_ne_zero.mp h),
    Matrix.zero_apply, neg_zero, zero_smul, Matrix.inv_zero]

theorem rhs_line (p u d) (r : ℝ) (e) :
    form.rhs (p, u, d + r • e) = form.rhs (p, u, d) +
      r • rhsTangent (p, u, d) e + r ^ 2 • form.rhs (0, u, e) := by
  simp only [form_rhs, rhsTangent, Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero,
    ← mulVec_smul, ← mulVec_add]
  by_cases h : (mat (body u)).det ≠ 0
  · rw [src_line h, add_sub_right_comm, add_sub_right_comm, mulVec_smul]
  · rw [singular h, zero_mulVec, zero_mulVec]

theorem rhs_gradient_cd (p u d) :
    ContDiffAt ℝ 2 (fun e => form.rhs (p, u, e)) d := by
  simp only [form_rhs]
  by_cases h : (mat (body u)).det ≠ 0
  · simp only [src]
    smooth_at [P_cd, m0_cd, m1_cd, boxJet_cd, corr_cd, pot_cd]
    exact h
  · simp only [singular h, zero_mulVec]
    exact contDiffAt_const

theorem fderiv_rhs_gradient (p u d e) :
    fderiv ℝ (fun v => form.rhs (p, u, v)) d e = rhsTangent (p, u, d) e :=
  fderiv_quadratic ((rhs_gradient_cd p u d).differentiableAt (by decide))
    fun r => rhs_line p u d r e

theorem rhs_add (p u d e) :
    form.rhs (p, u, d + e) = form.rhs (p, u, d) +
      fderiv ℝ (fun v => form.rhs (p, u, v)) d e + form.rhs (0, u, e) := by
  rw [fderiv_rhs_gradient]
  simpa only [one_smul, one_pow] using rhs_line p u d 1 e

theorem two_quad (u d e) :
    (2 : ℝ) • quad u d e = rhsTangent (0, u, d) e := by
  rw [quad, _root_.smul_apply, _root_.smul_apply, smul_inv_smul₀ two_ne_zero,
    quadratic_hessian (rhs_gradient_cd 0 u) (rhs_add 0 u),
    fderiv_rhs_gradient]

theorem rhs_origin (u) : form.rhs (0, u, 0) = 0 := by
  simpa only [map_zero, add_zero, left_eq_add] using rhs_add 0 u 0 0

theorem rhs_quad_zero (u d) :
    form.rhs (0, u, d) = quad u d d := by
  have h := rhs_line 0 u d (-1) d
  rw [neg_one_smul, add_neg_cancel, rhs_origin, neg_one_smul, neg_one_sq, one_smul] at h
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  beta_reduce
  rw [two_quad, two_smul ℝ, ← sub_eq_zero]
  rw [sub_eq_add_neg, add_right_comm]
  exact h.symm

theorem rhs_quad (p u d) :
    form.rhs (p, u, d) = form.rhs (p, u, 0) + low (p, u) d + quad u d d := by
  simpa only [low, zero_add, rhs_quad_zero] using rhs_add p u 0 d

theorem two_quad_eq (u d e) :
    (2 : ℝ) • quad u d e =
      form.rhs (0, u, d + e) - (form.rhs (0, u, d) + form.rhs (0, u, e)) := by
  rw [two_quad, rhs_add, fderiv_rhs_gradient]
  abel

theorem quad_sym (u d e) : quad u d e = quad u e d := by
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  beta_reduce
  rw [two_quad_eq, two_quad_eq, add_comm d, add_comm (form.rhs (0, u, d))]

variable {u : G}

theorem rhsTangent_lift (h : Good u) (p d e) :
    den u • (lift u *ᵥ rhsTangent (p, u, d) e) = srcTangent (p, u, d) e := by
  apply mv_inj (dewitt_det h.det_ne)
  rw [mulVec_smul, mulVec_mulVec, ← smul_mulVec, ← normE]
  exact mv_inv h.normE_det _

theorem corrTangent_mod (p u d ζ k) :
    boxJet (invG u) (corrTangent (p, u, d) (modGrad ζ k)) =
      (2 * (rho (p, u, d) ⬝ᵥ rayVec (body u) ζ)) • (lift u *ᵥ k) +
      (2 : ℝ) • bendLift u k (∑ i, rayVec (body u) ζ i • d i) := by
  simp only [boxJet, corrTangent, modGrad, bendLift_smul,
    _root_.smul_apply, map_sum, map_smul, mulVec_smul]
  generalize lift u *ᵥ k = v
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, rayVec, invG,
    mulVec, dotProduct]
  tensor_ring! [(isSymm_mat (body u)).inv.apply]

theorem lift_mod (u ζ k) :
    (fun i => lift u *ᵥ modGrad ζ k i) = modGrad ζ (lift u *ᵥ k) :=
  funext fun _ => mulVec_smul ..

theorem along_mod (η : X) (h : G) (l : X) :
    (∑ i, l i • modGrad η h i) = (η ⬝ᵥ l) • h := by
  rw [dotProduct_comm]
  simp only [modGrad, dotProduct, Finset.sum_smul, smul_smul]

/-- Mixed second derivative of the scale chart, after stripping the
overall scale. -/
def second (u k l : G) : G :=
  (2 * size k) • (lift u *ᵥ l) + bendLift u l k

theorem quad_mod (h : Good u) (ξ ζ k l) :
    den u • (lift u *ᵥ ((2 : ℝ) • quad u (modGrad ξ k) (modGrad ζ l))) =
      ten (tangent 0 (body u) (modGrad ξ (lift u *ᵥ k)) (modGrad ζ (lift u *ᵥ l))) -
        (2 * (ξ ⬝ᵥ rayVec (body u) ζ)) • second u k l := by
  have hr : rho (0, u, modGrad ξ k) = (2 * size k) • ξ := by
    funext i
    rw [rho_zero, modGrad, size_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [two_quad, rhsTangent_lift h]
  simp only [srcTangent, state0, lift_mod, Prod.fst_zero, corrTangent_mod, along_mod, map_smul,
    hr, smul_dotProduct, smul_eq_mul]
  congr 1
  unfold second
  module

theorem tt_lift (u k l) :
    k ⬝ᵥ tt u *ᵥ l =
      (lift u *ᵥ k) ⬝ᵥ dewitt (body u) *ᵥ lift u *ᵥ l / dvol (body u) := by
  rw [tt, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_smul, smul_eq_mul,
    dot_mv, transpose_transpose, div_eq_inv_mul]

theorem quad_null {ζ k l} (h : Good u) (hp : quadChar (body u) ζ = 0)
    (hk : sC u ζ *ᵥ k = 0) (hl : sC u ζ *ᵥ l = 0) :
    quad u (modGrad ζ k) (modGrad ζ l) = (-(k ⬝ᵥ tt u *ᵥ l) / 2) • emit u ζ := by
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  apply mv_inj (lift_det h)
  apply smul_right_injective _ h.den_pos.ne'
  beta_reduce
  rw [quad_mod h, show ζ ⬝ᵥ rayVec (body u) ζ = 0 from hp, mul_zero, zero_smul, sub_zero]
  rw [sC, ← mulVec_mulVec] at hk hl
  rw [tangent_collinear h.det_ne hp hk hl, ← tt_lift, smul_smul,
    mul_div_cancel₀ _ two_ne_zero, mulVec_smul, smul_comm (den u), emit_lift h,
    symGauge_self]

theorem fderiv_form_rhs (h : Good u) (p d e) :
    fderiv ℝ form.rhs (p, u, d) (0, 0, e) = rhsTangent (p, u, d) e := by
  have hf : ContDiffAt ℝ 1 form.rhs (p, u, d) := form_rhs_cd contDiffAt_id h
  apply fderiv_quadratic (b := form.rhs (0, u, e)) (hf.differentiableAt one_ne_zero)
  intro r
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact rhs_line p u d r e

/-! ## The auxiliary equations -/

theorem Q_eq (s ds g d) (j : Jet1 X) :
    Q s ds (mat g) (field d) (j, 0) =
      (2 : ℝ) •
        ((symGrad j.2 - feed s (mat g) j.1) *ᵥ rayVec g (traceCov g d) +
          gaugePrincipal (mat g) (dFeed s ds (mat g) (field d) j.1 j.2)) := by
  simp only [Q_apply, Qfun, ricExpr, Prod.fst_zero, Prod.snd_zero, smul_zero,
    sub_zero, add_zero]
  rw [← conn, contractGamma_conn]

theorem Q_mod {g} (hg : (mat g).det ≠ 0) (s ds d ζ c) :
    Q s ds (mat g) (field d) ((0, modGrad ζ c), 0) =
      (traceCov g d ⬝ᵥ rayVec g ζ) • c +
      (traceCov g d ⬝ᵥ rayVec g c) • ζ +
      (2 : ℝ) • (lorenz g ζ *ᵥ ten (feed s (mat g) c)) := by
  have e : dFeed s ds (mat g) (field d) 0 (modGrad ζ c) =
      field (modGrad ζ (ten (feed s (mat g) c))) := by
    funext i
    rw [field_mod, mat_ten_of_isSymm (feed_symm ..), dFeed, modGrad, (feed_linear ..).map_smul]
    simp
  simp only [Q_eq, e, feed_zero, sub_zero]
  rw [← traceCov, traceCov_mod hg, smul_add, ← smul_mulVec, symGrad_mod,
    mat_symGauge, dot_rayVec g ζ, dot_rayVec g c]

/-! ### Affine dependence on the gradient -/

private theorem affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z → F} {p : Param}
    (hf : ContDiffAt ℝ 1 f (p, u, 0))
    (h : ∀ a b : ℝ, a + b = 1 → ∀ d e : U,
      f (p, u, a • d + b • e) = a • f (p, u, d) + b • f (p, u, e)) :
    IsAffine (fun d => f (p, u, d)) := by
  apply affine_of_line
  · exact (hf.differentiableAt one_ne_zero).comp (f := fun d => (p, u, d)) _
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  · intro r d
    have e := h (1 - r) r (sub_add_cancel ..) 0 d
    rw [smul_zero, zero_add] at e
    rw [e]
    module

variable {a b : ℝ}

theorem state_affine (h : a + b = 1) (p u d e) :
    (state (p, u, a • d + b • e)).2 = a • (state (p, u, d)).2 + b • (state (p, u, e)).2 := by
  funext i
  obtain rfl : a = 1 - b := eq_sub_of_add_eq h
  simp only [state, rho, Pi.add_apply, Pi.smul_apply, size_add, size_smul, map_add, map_smul]
  module

theorem field_combo (a b : ℝ) (d e) :
    field (a • d + b • e) = a • field d + b • field e := by
  funext i
  simp only [field, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

theorem traceCov_combo (a b : ℝ) (g d e) :
    traceCov g (a • d + b • e) = a • traceCov g d + b • traceCov g e := by
  unfold traceCov
  rw [field_combo, (gaugePrincipal_linear _).map_add, (gaugePrincipal_linear _).map_smul,
    (gaugePrincipal_linear _).map_smul]

theorem dFeed_affine (h : a + b = 1) (s ds m d e c dc) :
    dFeed s ds m (a • d + b • e) c dc =
      a • dFeed s ds m d c dc + b • dFeed s ds m e c dc := by
  funext i
  simp only [dFeed, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  rw [add_add_add_comm (a • feed _ _ _), ← add_smul, h, one_smul,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm a, smul_comm b, ← smul_add]
  congr 1
  rw [← map_smul, ← map_smul, ← map_add]
  simp only [Prod.smul_mk, Prod.mk_add_mk]
  rw [← add_smul, h, one_smul]

theorem Q_affine (h : a + b = 1) (s ds g d e j) :
    Q s ds (mat g) (field (a • d + b • e)) (j, 0) =
      a • Q s ds (mat g) (field d) (j, 0) + b • Q s ds (mat g) (field e) (j, 0) := by
  simp only [Q_eq]
  simp only [traceCov_combo, rayVec, mulVec_add, mulVec_smul, field_combo,
    dFeed_affine h, (gaugePrincipal_linear _).map_add, (gaugePrincipal_linear _).map_smul]
  module

private theorem lc_affine (h : a + b = 1) (m)
    {f g k : Jet1 X → X} (he : ∀ j, f j = a • g j + b • k j) :
    mkLC m f = a • mkLC m g + b • mkLC m k := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => Matrix.ext fun r c => ?_)
    (Matrix.ext fun r c => ?_))
  · change m = a • m + b • m
    rw [← add_smul, h, one_smul]
  · exact congrFun (he (0, Pi.single i (Pi.single c 1))) r
  · exact congrFun (he (Pi.single c 1, 0)) r

theorem cLower_eq (z : Z) (j) :
    cLower z j =
      (-(den z.2.1)⁻¹) • Q z.1.1.1 z.1.1.2 (mat (body z.2.1)) (field (state z).2) (j, 0) :=
  rfl

theorem cw_affine (hu : Good u) (p) : IsAffine (fun d => cw (p, u, d)) := by
  refine affine (cw_cd contDiffAt_id hu) fun a b h d e => lc_affine h _ fun j => ?_
  simp only [cLower_eq, state_affine h]
  rw [Q_affine h, smul_add, smul_comm _ a, smul_comm _ b]

theorem H_eq (z : Z) : H z = traceCov (body z.2.1) (state z).2 := rfl

theorem m0_eq (z : Z) : m0 z = mat (body z.2.1) := rfl

theorem xw_affine (hu : Good u) (p) : IsAffine (fun d => xw (p, u, d)) := by
  refine affine (xw_cd contDiffAt_id hu) fun a b h d e => lc_affine h _ fun j => ?_
  simp only [xLower, H_eq, m0_eq, state_affine h, traceCov_combo]
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add]
  congr 1
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  obtain rfl : a = 1 - b := eq_sub_of_add_eq h
  module

theorem D_trace (z : Z) (t) :
    D z t = chr (body z.2.1, (state z).2) *ᵥ t.1 + ∑ i, q i *ᵥ t.2 i := rfl

theorem D_affine (hu : Good u) (p) : IsAffine (fun d => D (p, u, d)) := by
  refine affine (D_cd contDiffAt_id hu) fun a b h d e =>
    ContinuousLinearMap.ext fun t => ?_
  simp only [_root_.add_apply, _root_.smul_apply, D_trace, state_affine h]
  rw [chr_add, chr_smul, chr_smul, add_mulVec, smul_mulVec, smul_mulVec]
  rw [smul_add a, smul_add b, add_add_add_comm, ← add_smul, h, one_smul]

theorem J_affine (hu : Good u) (p) : IsAffine (fun d => J (p, u, d)) := by
  refine affine (J_cd contDiffAt_id hu) fun a b h d e =>
    ContinuousLinearMap.ext fun v => ?_
  have hf (z : Z) : (state z).1 = body z.2.1 := rfl
  simp only [_root_.add_apply, _root_.smul_apply, J_apply, lie, hf, state_affine h,
    ← mulVec_smul]
  rw [← mulVec_add]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply]
  obtain rfl : a = 1 - b := eq_sub_of_add_eq h
  module

/-! ### Actuator pulses -/

theorem dFeed_congr {m : M} (hm : m.det ≠ 0) {s t : Settings} (h : s.2 = t.2)
    {ds dt : Ix → Settings} (hd : ∀ i, (ds i).2 = (dt i).2) (d c dc) :
    dFeed s ds m d c dc = dFeed t dt m d c dc := by
  funext i
  rw [dFeed, dFeed, feed_congr h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hf (w) : DifferentiableAt ℝ (fun z : Settings × M => feedCol z.1 z.2 k) (w, m) :=
    (feedCol_cd (k := 1) (x := (w, m)) contDiffAt_fst contDiffAt_snd hm k).differentiableAt
      one_ne_zero
  refine ((Varies.line _ _).map (hf s)).unique (((Varies.line _ _).map (hf t)).congr
    (.of_forall fun r => ?_))
  simp only [feedCol, damping, background, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, h, hd]

theorem cw_pulse {j : Jet1 G} (h : Good j.1) (p b t) :
    cw (p + pulse b t, j) = cw (p, j) := by
  have hs : (p + pulse b t).1.1.2 = p.1.1.2 := add_zero _
  have hd (i) : ((p + pulse b t).1.2 i).2 = (p.1.2 i).2 := add_zero _
  refine congrArg (mkLC (psym j.1)) (funext fun v => ?_)
  simp only [cLower_eq, state_pulse, Q_eq, dFeed_congr h.det_ne hs hd, feed_congr hs]

theorem xw_pulse (j : Jet1 G) (p b t v) :
    (xw (p + pulse b t, j)).lower v =
      (xw (p, j)).lower v - psym j.1 *ᵥ (∑ i, v.1 i • b.2 i) := by
  have hs : (p + pulse b t).1.1.2 = p.1.1.2 := add_zero _
  have hd (i) : (p + pulse b t).1.2 i = p.1.2 i + target (b.2 i) := rfl
  simp only [xw_lower, xLower, H_eq, state_pulse, m0_eq, gBase_congr hs, hd,
    gaugeBase_add_target, smul_add, Finset.sum_add_distrib]
  rw [sub_add_eq_sub_sub, mulVec_sub]

theorem src_pulse {j : Jet1 G} (h : Good j.1) (p b t) :
    src (p + pulse b t, j) = src (p, j) + B (p, j.1) b := by
  have hs : (p + pulse b t).1.1 = p.1.1 + target b.1 := rfl
  have hd : (p + pulse b t).1.2 = p.1.2 + fun i => target (b.2 i) := rfl
  have hc : corr (p + pulse b t, j) = corr (p, j) := by
    funext i k
    have hc : (p + pulse b t).2.1 = p.2.1 := add_zero _
    simp only [corr, rho, hc, state_pulse]
  have hp : (p + pulse b t).2.2.2 = p.2.2.2 := add_zero _
  simp only [src_eq, hs, hd, state_pulse, hc, pot, hp, P_target h.det_ne, B_apply, Bfun,
    map_sub, map_smul, ← mulVec_smul, ← mulVec_add]
  congr 1
  rw [neg_smul]
  abel

theorem rhs_pulse {j : Jet1 G} (h : Good j.1) (p b t) :
    form.rhs (p + pulse b t, j) =
      form.rhs (p, j) + (normE j.1)⁻¹ *ᵥ (B (p, j.1) b - loadT j.1 t) := by
  simp only [form_rhs, src_pulse h]
  rw [show (p + pulse b t).2.2.1 = p.2.2.1 + t from rfl, map_add, add_sub_add_comm, mulVec_add]

end Reaction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg
