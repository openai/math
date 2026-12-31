module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConnectorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Static tidal reading jets

See the section "Simultaneous distinction on each axis" of the manuscript, especially
"Excluding agreement to infinite order". Here we implement the electric single-axis tidal jet map.

As the tested *instantaneous* positions, velocities and axes at the reading time
are allowed to vary independently, we can do transversality without even solving the
geodesic ODE back to the crossing: the tested jets are given statically by iterating
Lie derivatives along the augmented geodesic spray. They equal actual derivatives of
the scalar tidal reading along a geodesic; we just test more pairs than those arising
from crossings. The key packet computation needed for rank of the static jet map is the
principal symbol on metric perturbations with prescribed order of vanishing. See
`dJ_symbol`.

* Locality and smooth convergence of static jets.
* Secant convergence under metric perturbations. This also gives additivity of the
  linearized operator by telescoping.
* Principal symbol computation by an exact-difference version of the usual differentiation
  of high-frequency packets. Here it is phrased using powers of the phase, which suffice
  for a triangular jet-rank argument.
* `Mfd.J_natural`: naturality under local homotheties (germs; rescale axis but not velocity).
* `Mfd.J_read`: derivative recurrence along a geodesic with parallel axis. Thus the
  static tidal jet is indeed the jet of the actual reading, as used for observer distinction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

section
namespace Future

open _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise

local notation "MatFld" => (V 4 → Mat 4 4)

@[expose] public section

/-- Event, velocity and axis (all in coordinates). No normalization required. -/
abbrev JPhase := V 4 × V 4 × V 4

/-- Geodesic spray augmented with a parallel vector. -/
def jSpray (g : V 4 → Mat 4 4) (p : JPhase) : JPhase :=
  (p.2.1, -Coord.christApply g p.1 p.2.1 p.2.1, -Coord.christApply g p.1 p.2.1 p.2.2)

/-- q-th derivative of the tidal reading. -/
@[no_expose] def Jq (g : V 4 → Mat 4 4) : ℕ → JPhase → ℝ :=
  Nat.rec
    (fun p => Coord.riemannApply g p.1 p.2.1 p.2.2 p.2.1 p.2.2)
    (fun _ j p => fderiv ℝ j p (jSpray g p))

/-- Static tidal jet, tested at orders 0,...,n. -/
def J (n : ℕ) (g : V 4 → Mat 4 4) (p : JPhase) : V (n + 1) :=
  fun q => Jq g q.val p

/-- Intrinsic version, evaluated via the preferred chart. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Mfd.J (M : Mfd 4) (n : ℕ) (g : M → Mat 4 4) (x : M) (v e : V 4) : V (n + 1) :=
  Future.J n (M.inChart g (M.chart x)) (M.chart x x, v, e)

/-- Linearization of `J` at `g` with fixed phase point. -/
def dJ (n : ℕ) (g : V 4 → Mat 4 4) (p : JPhase) (h : V 4 → Mat 4 4) : V (n + 1) :=
  fun q => deriv (fun t : ℝ => J n (g + t • h) p q) 0

theorem Jq_zero (g : MatFld) :
    Jq g 0 = fun p => Coord.riemannApply g p.1 p.2.1 p.2.2 p.2.1 p.2.2 := by
  rfl

theorem Jq_succ (g : MatFld) (q : ℕ) :
    Jq g (q + 1) = fun p => fderiv ℝ (Jq g q) p (jSpray g p) := by
  rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Mfd.J_zero (M : Mfd 4) (n : ℕ) (g : M → Mat 4 4) (x : M) (v e : V 4) :
    M.J n g x v e 0 = M.riemannApply g x v e v e := by
  rfl

theorem dJ_zero {n : ℕ} (g : MatFld) (p : JPhase) : dJ n g p 0 = 0 := by
  funext q
  simp [dJ]

end

open Coord
open scoped FastInstances FastInstances.Elementwise

section
variable {n : ℕ}
variable {g h : V 4 → Mat 4 4} {p : JPhase}

/-! ## Locality -/

theorem congr_Jq (eq : g =ᶠ[𝓝 p.1] h) (q : ℕ) :
    Jq g q p = Jq h q p := by
  induction q generalizing p with
  | zero =>
    rw [Jq_zero, Jq_zero]
    simp only [riemannApply, riemann_congr eq]
  | succ q ih =>
    have he : Jq g q =ᶠ[𝓝 p] Jq h q :=
      (continuousAt_fst.tendsto.eventually (eventually_eventually_nhds.mpr eq)).mono
        (fun _ he => ih he)
    rw [Jq_succ, Jq_succ]
    simp only [he.fderiv_eq, jSpray, christApply_congr eq]

public theorem J_congr (eq : g =ᶠ[𝓝 p.1] h) :
    J n g p = J n h p :=
  funext fun q => congr_Jq eq q.val

/-! ## Smooth convergence and secants

Allow the metric to depend on an auxiliary real parameter. The static jet then also
converges smoothly in all variables. In particular we can use secants in the parameter
direction to see first variations with respect to the metric.
-/

variable {ι : Type} {l : Filter ι}

section
variable {G : V 4 × ℝ → Mat 4 4} {u : ι → V 4 × ℝ → Mat 4 4}

def slice (G : V 4 × ℝ → Mat 4 4) (t : ℝ) : V 4 → Mat 4 4 :=
  fun x => G (x, t)

theorem tends_slice_Jq (hu : TendsCAt ∞ l u G (p.1, 0)) (hd : (G (p.1, 0)).det ≠ 0) (q : ℕ) :
    TendsCAt ∞ l (fun i z => Jq (slice (u i) z.2) q z.1)
      (fun z => Jq (slice G z.2) q z.1) (p, 0) := by
  have hz := tendsCAt_id (n := ∞) (l := l) (x := (p, (0 : ℝ)))
  have hx := hz.fst.fst.prodMk hz.snd
  have hv := hz.fst.snd.fst
  have he := hz.fst.snd.snd
  induction q with
  | zero =>
    have hr := hx.andThen (hu.riemann_slice (k := ∞) le_rfl hd)
    simp only [Jq_zero, riemannApply, eval4]
    refine .sum fun a _ => .sum fun b _ => .sum fun c _ => .sum fun d _ => ?_
    exact (((((((hr.apply a).apply b).apply c).apply d).mul (hv.apply a)).mul
      (he.apply b)).mul (hv.apply c)).mul (he.apply d)
  | succ q ih =>
    have hc := hx.andThen (hu.christ_slice (k := ∞) le_rfl hd)
    have hΓ {w : JPhase → V 4}
        (hw : TendsCAt ∞ l (fun _ z => w z.1) (fun z => w z.1) (p, (0 : ℝ))) :
        TendsCAt ∞ l
          (fun i z => -christApply (slice (u i) z.2) z.1.1 z.1.2.1 (w z.1))
          (fun z => -christApply (slice G z.2) z.1.1 z.1.2.1 (w z.1)) (p, 0) := by
      refine .neg (.pi (fun a => .sum fun b _ => .sum fun c _ => ?_))
      exact ((((hc.apply a).apply b).apply c).mul (hv.apply b)).mul (hw.apply c)
    have hs : TendsCAt ∞ l (fun i z => jSpray (slice (u i) z.2) z.1)
        (fun z => jSpray (slice G z.2) z.1) (p, 0) :=
      hv.prodMk ((hΓ (w := (·.2.1)) hv).prodMk (hΓ (w := (·.2.2)) he))
    simp only [Jq_succ]
    exact (ih.fderiv1 le_rfl).clm_apply hs

end

variable {u v : ι → V 4 → Mat 4 4}

public theorem tendsCAt_J (hu : TendsCAt ∞ l u g p.1) (hd : (g p.1).det ≠ 0) :
    TendsCAt ∞ l (fun i => J n (u i)) (J n g) p := by
  have hu' := (tendsCAt_id (x := (p.1, (0 : ℝ)))).fst.andThen hu
  have hp := (tendsCAt_id (n := ∞) (l := l) (x := p)).prodMk
    (tendsCAt_const (tendsto_const_nhds (x := (0 : ℝ))))
  exact .pi fun q => hp.andThen (tends_slice_Jq hu' hd q.val)

public theorem J_smooth (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (J n g) p :=
  (tendsCAt_J (l := pure ()) hg.tendsCAt hd).contDiffAt

public theorem dJ_secant {p' : ι → JPhase} {t : ι → ℝ}
    (hu : TendsCAt ∞ l u g p.1) (hd : (g p.1).det ≠ 0)
    (hv : TendsCAt ∞ l v h p.1) (hp : Tendsto p' l (𝓝 p))
    (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l, t i ≠ 0) :
    Tendsto (fun i => (t i)⁻¹ • (J n (u i + t i • v i) (p' i) - J n (u i) (p' i))) l
      (𝓝 (dJ n g p h)) := by
  have hz := tendsCAt_id (n := ∞) (l := l) (x := (p.1, (0 : ℝ)))
  have hw := (hz.fst.andThen hu).add (hz.snd.smul (hz.fst.andThen hv))
  refine tendsto_pi_nhds.mpr fun q => ?_
  have hj := tends_slice_Jq (p := p) hw (by simpa only [zero_smul, add_zero]) q.val
  have ht' : TendsCAt ∞ l (fun i s => J n (u i + s • v i) (p' i) q)
      (fun s => J n (g + s • h) p q) (0 : ℝ) :=
    ((tendsCAt_const hp).prodMk tendsCAt_id).andThen hj
  simpa only [zero_smul, add_zero, zero_add, smul_eq_mul, mul_one] using!
    (ht'.of_le (by simp)).tendsto_slope tendsto_const_nhds (tendsto_const_nhds (x := (1 : ℝ)))
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hne⟩)

/-! ## Linearity -/

public theorem dJ_smul (c : ℝ) : dJ n g p (c • h) = c • dJ n g p h := by
  funext q
  unfold dJ
  simp only [Pi.smul_apply, smul_smul, mul_comm _ c]
  simpa only [mul_zero] using deriv_comp_mul_left c (fun t => J n (g + t • h) p q) 0

public theorem dJ_add {h' : V 4 → Mat 4 4} (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0)
    (hh : ContDiffAt ℝ ∞ h p.1) (hh' : ContDiffAt ℝ ∞ h' p.1) :
    dJ n g p (h + h') = dJ n g p h + dJ n g p h' := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hu : TendsCAt ∞ (𝓝[≠] (0 : ℝ)) (fun t => g + t • h) g p.1 := by
    simpa only [zero_smul, add_zero] using! hg.tendsCAt.add ((tendsCAt_const ht).smul hh.tendsCAt)
  have hsum : ContDiffAt ℝ ∞ (h + h') p.1 := hh.add hh'
  refine tendsto_nhds_unique (dJ_secant hg.tendsCAt hd hsum.tendsCAt tendsto_const_nhds ht hne) ?_
  refine ((dJ_secant hg.tendsCAt hd hh.tendsCAt tendsto_const_nhds ht hne).add
    (dJ_secant hu hd hh'.tendsCAt tendsto_const_nhds ht hne)).congr (fun t => ?_)
  rw [smul_add t, ← add_assoc, ← smul_add, add_comm (_ - _), sub_add_sub_cancel]

public theorem dJ_congr {g' h' : MatFld} (hg : g =ᶠ[𝓝 p.1] g') (hh : h =ᶠ[𝓝 p.1] h') :
    dJ n g p h = dJ n g' p h' := by
  funext q
  unfold dJ
  apply congrArg (fun f : ℝ → ℝ => deriv f 0)
  funext t
  exact congrFun (J_congr (p := p) (hg.add (hh.const_smul t))) q

public theorem dJ_sum {ι : Type*} (s : Finset ι) (f : ι → MatFld)
    (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0)
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) p.1) :
    dJ n g p (∑ i ∈ s, f i) = ∑ i ∈ s, dJ n g p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, dJ_zero]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) p.1 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hs' : ContDiffAt ℝ ∞ (∑ i ∈ s, f i) p.1 := by
      simpa only [← Finset.sum_apply] using ContDiffAt.sum hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      dJ_add hg hd (hf i (Finset.mem_insert_self _ _)) hs', ih hs]

end

/-!
## Principal symbol of the static tidal jet

Proof of `dJ_symbol` in the static tidal jet API. We compute, in fact, an exact difference
formula for any smooth metric perturbation having the required vanishing.

We begin with a small phase-vanishing calculus. We consider the relation on smooth
fields saying that their difference has a factor `φ ^ n`, with `φ x = 0` at the measurement
point, and with a given leading coefficient. One differentiation loses at most one phase
power; the new leading coefficient then comes from differentiating the factor alone
(tensoring the old leading coefficient with `n dφ`).

We apply this to the curvature, which therefore has the expected leading coefficient
from its second derivative terms alone (`riemannSym`), and then inductively to `Jq`.
The induction, `Var.iterate`, is in terms of the *remaining* phase order. Taking it to
be zero gives exact values, hence also the claimed symbol for linearized jets.
-/

@[expose] public section

namespace PhaseAux

open scoped _root_.Matrix

/-! ### Phase vanishing calculus -/

section

variable {d n : ℕ}

def unit (i : Fin d) : V d := Pi.single i 1

structure Phase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  φ : E → ℝ
  smooth : ContDiffAt ℝ ∞ φ x
  zero : φ x = 0

variable {D E F G : Type}
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

def Phase.ξ (s : Phase E) : E →L[ℝ] ℝ := fderiv ℝ s.φ s.x

def Phase.prod (s : Phase E) (y : F) : Phase (E × F) where
  x := (s.x, y)
  φ p := s.φ p.1
  smooth := s.smooth.fst'
  zero := s.zero

theorem Phase.ξ_prod (s : Phase E) (y : F) (p : E × F) :
    (s.prod y).ξ p = s.ξ p.1 := by
  have h := s.smooth.differentiableAt (by simp)
  change fderiv ℝ (s.φ ∘ Prod.fst) (s.x, y) p = _
  rw [fderiv_comp (s.x, y) h differentiableAt_fst, fderiv_fst]
  rfl

/-- Variation of a smooth field, of order `n` in the phase, with leading coefficient `a`. -/
structure Var (s : Phase E) (n : ℕ) (f f' : E → F) (a : F) : Prop where
  smooth : ContDiffAt ℝ ∞ f s.x
  diff : ∃ A : E → F, ContDiffAt ℝ ∞ A s.x ∧ A s.x = a ∧
    ∀ᶠ y in 𝓝 s.x, f' y - f y = (s.φ y) ^ n • A y

namespace Var

section
variable {s : Phase E} {m : ℕ} {f f' : E → F} {a : F}

theorem smooth' (h : Var s n f f' a) : ContDiffAt ℝ ∞ f' s.x := by
  obtain ⟨A, hA, _, hd⟩ := h.diff
  apply (((s.smooth.pow n).smul hA).add h.smooth).congr_of_eventuallyEq
  exact hd.mono fun _ => sub_eq_iff_eq_add.mp

theorem eq_at (h : Var s n f f' 0) : f' s.x = f s.x := by
  obtain ⟨A, _, hx, hd⟩ := h.diff
  simpa only [hx, smul_zero, sub_eq_zero] using hd.self_of_nhds

theorem exact_diff (h : Var s 0 f f' a) : f' s.x - f s.x = a := by
  obtain ⟨A, _, hx, hd⟩ := h.diff
  simpa only [hx, pow_zero, one_smul] using hd.self_of_nhds

theorem refl (hf : ContDiffAt ℝ ∞ f s.x) : Var s n f f 0 :=
  ⟨hf, fun _ => 0, contDiffAt_const, rfl, Eventually.of_forall fun _ => by simp⟩

theorem lead (h : Var s n f f' a) {b : F} (e : a = b) : Var s n f f' b :=
  e ▸ h

theorem pred (h : Var s (n + 1) f f' a) : Var s n f f' 0 := by
  obtain ⟨A, hA, _, hd⟩ := h.diff
  refine ⟨h.smooth, fun y => s.φ y • A y, s.smooth.smul hA, ?_, ?_⟩
  · simp [s.zero]
  · simpa only [pow_succ, mul_smul] using hd

theorem lower (h : Var s n f f' a) (hm : m < n) : Var s m f f' 0 := by
  induction n generalizing a with
  | zero => cases hm
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih h.pred hm
    · exact h.pred

theorem lift (h : Var s n f f' a) (y : D) :
    Var (s.prod y) n (fun p => f p.1) (fun p => f' p.1) a := by
  obtain ⟨A, hA, hx, hd⟩ := h.diff
  have hy : Tendsto Prod.fst (𝓝 (s.prod y).x) (𝓝 s.x) := continuousAt_fst
  have hd' := hy.eventually hd
  exact ⟨h.smooth.fst', _, hA.fst', hx, hd'⟩

theorem clm (h : Var s n f f' a) (L : F →L[ℝ] G) :
    Var s n (fun y => L (f y)) (fun y => L (f' y)) (L a) := by
  obtain ⟨A, hA, hx, hd⟩ := h.diff
  refine ⟨h.smooth.continuousLinearMap_comp L, fun y => L (A y),
    hA.continuousLinearMap_comp L, congrArg L hx, ?_⟩
  filter_upwards [hd] with y hy
  rw [← map_sub, hy, map_smul]

theorem neg (h : Var s n f f' a) :
    Var s n (fun y => -f y) (fun y => -f' y) (-a) :=
  h.clm (-ContinuousLinearMap.id ℝ F)

theorem add {g g' : E → F} {b : F} (hf : Var s n f f' a) (hg : Var s n g g' b) :
    Var s n (fun y => f y + g y) (fun y => f' y + g' y) (a + b) := by
  obtain ⟨A, hA, rfl, hd⟩ := hf.diff
  obtain ⟨B, hB, rfl, he⟩ := hg.diff
  refine ⟨hf.smooth.add hg.smooth, _, hA.add hB, rfl, ?_⟩
  filter_upwards [hd, he] with y hd he
  rw [add_sub_add_comm, hd, he, smul_add]

theorem sub {g g' : E → F} {b : F} (hf : Var s n f f' a) (hg : Var s n g g' b) :
    Var s n (fun y => f y - g y) (fun y => f' y - g' y) (a - b) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pair {g g' : E → G} {b : G} (hf : Var s n f f' a) (hg : Var s n g g' b) :
    Var s n (fun y => (f y, g y)) (fun y => (f' y, g' y)) (a, b) := by
  obtain ⟨A, hA, rfl, hd⟩ := hf.diff
  obtain ⟨B, hB, rfl, he⟩ := hg.diff
  exact ⟨hf.smooth.prodMk hg.smooth, _, hA.prodMk hB, rfl,
    (hd.and he).mono fun _ h => Prod.ext h.1 h.2⟩

theorem sum {ι : Type} (t : Finset ι) {f f' : ι → E → F} {a : ι → F}
    (h : ∀ i, Var s n (f i) (f' i) (a i)) :
    Var s n (fun y => ∑ i ∈ t, f i y) (fun y => ∑ i ∈ t, f' i y) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact refl contDiffAt_const
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem pi {ι : Type} [Fintype ι] {f f' : ι → E → F} {a : ι → F}
    (h : ∀ i, Var s n (f i) (f' i) (a i)) :
    Var s n (fun y i => f i y) (fun y i => f' i y) a := by
  choose A hA hx hd using fun i => (h i).diff
  refine ⟨contDiffAt_pi.mpr (fun i => (h i).smooth), fun y i => A i y,
    contDiffAt_pi.mpr hA, funext hx, ?_⟩
  exact (eventually_all.mpr hd).mono fun y hy => funext hy

theorem mul_right {f f' g g' : E → ℝ} {a : ℝ}
    (hf : Var s n f f' a) (hg : Var s n g g' 0) :
    Var s n (fun y => f y * g y) (fun y => f' y * g' y) (a * g s.x) := by
  obtain ⟨A, hA, rfl, hd⟩ := hf.diff
  obtain ⟨B, hB, hx, he⟩ := hg.diff
  refine ⟨hf.smooth.mul hg.smooth, fun y => A y * g y + f' y * B y,
    (hA.mul hg.smooth).add (hf.smooth'.mul hB), by simp only [hx, mul_zero, add_zero], ?_⟩
  filter_upwards [hd, he] with y hd he
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hd, ← he]
  ring

theorem mul_left {f f' g g' : E → ℝ} {b : ℝ}
    (hf : Var s n f f' 0) (hg : Var s n g g' b) :
    Var s n (fun y => f y * g y) (fun y => f' y * g' y) (f s.x * b) := by
  simpa only [mul_comm] using hg.mul_right hf

private theorem eventually_diff {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by decide)).mono
    fun _ hy => hy.differentiableAt_one

private theorem smooth_dir {x : E} {v : E → E}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (v y)) x :=
  hf.fderiv_right_succ.clm_apply hv

/-- Rule for the leading coefficient under differentiation, including perturbation of
the differentiating vector by lower order terms (here: terms contributing zero at the
target phase order). -/
theorem dir {v v' : E → E} (h : Var s (n + 1) f f' a) (hv : Var s n v v' 0) :
    Var s n (fun y => fderiv ℝ f y (v y)) (fun y => fderiv ℝ f' y (v' y))
      ((((n : ℝ) + 1) * s.ξ (v s.x)) • a) := by
  obtain ⟨A, hA, rfl, hd⟩ := h.diff
  obtain ⟨B, hB, hx, hvd⟩ := hv.diff
  -- Df'(v'−v) + D(f'−f)(v)
  refine ⟨smooth_dir h.smooth hv.smooth, fun y =>
    fderiv ℝ f' y (B y) + (s.φ y • fderiv ℝ A y (v y) +
      (((n : ℝ) + 1) * fderiv ℝ s.φ y (v y)) • A y), ?_, ?_, ?_⟩
  · exact (smooth_dir h.smooth' hB).add ((s.smooth.smul (smooth_dir hA hv.smooth)).add
      ((contDiffAt_const.mul (smooth_dir s.smooth hv.smooth)).smul hA))
  · simp only [hx, map_zero, s.zero, zero_smul, zero_add, Phase.ξ]
  · have eq : f' - f =ᶠ[𝓝 s.x] s.φ ^ (n + 1) • A := hd
    filter_upwards [hvd, eventually_diff h.smooth, eventually_diff h.smooth',
      eventually_diff s.smooth, eventually_diff hA, eq.fderiv (𝕜 := ℝ)]
      with y hy f₁ f₂ φ₁ A₁ he
    rw [← sub_add_sub_cancel _ (fderiv ℝ f' y (v y)), ← map_sub, hy, map_smul, smul_add,
      ← sub_apply, ← fderiv_sub f₂ f₁, he, fderiv_smul (φ₁.pow _) A₁, fderiv_pow _ φ₁]
    simp only [Pi.pow_apply, pow_succ, add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      mul_assoc, smul_add, smul_smul, mul_left_comm]

end

theorem partialD {s : Phase (V d)} {f f' : V d → F} {a : F}
    (h : Var s (n + 1) f f' a) (i : Fin d) :
    Var s n (pd i f) (pd i f') ((((n : ℝ) + 1) * s.ξ (unit i)) • a) :=
  h.dir (v := fun _ => unit i) (refl contDiffAt_const)

theorem coord {s : Phase E} {f f' : E → Fin d → F} {a : Fin d → F}
    (h : Var s n f f' a) (i : Fin d) :
    Var s n (fun y => f y i) (fun y => f' y i) (a i) :=
  h.clm (ContinuousLinearMap.proj i)

theorem sum₀ {s : Phase E} {f f' : Fin d → E → F}
    (h : ∀ i, Var s n (f i) (f' i) 0) :
    Var s n (fun y => ∑ i, f i y) (fun y => ∑ i, f' i y) 0 :=
  (sum _ h).lead (by simp)

theorem mul₀ {s : Phase E} {f f' g g' : E → ℝ}
    (hf : Var s n f f' 0) (hg : Var s n g g' 0) :
    Var s n (fun y => f y * g y) (fun y => f' y * g' y) 0 :=
  (hf.mul_right hg).lead (zero_mul _)

section

variable {s : Phase (V d)} {g g' : V d → Mat d d} {A : Mat d d}

theorem entry (h : Var s n g g' A) (i j : Fin d) :
    Var s n (fun y => g y i j) (fun y => g' y i j) (A i j) :=
  h.clm (entryL i j)

theorem inv (h : Var s n g g' 0) (hd : (g s.x).det ≠ 0) :
    Var s n (fun y => (g y)⁻¹) (fun y => (g' y)⁻¹) 0 := by
  have hd' : (g' s.x).det ≠ 0 := h.eq_at.symm ▸ hd
  have hi := h.smooth.matrix_inv hd
  have hi' := h.smooth'.matrix_inv hd'
  obtain ⟨a, ha, hx, he⟩ := h.diff
  refine ⟨hi, fun y => (g' y)⁻¹ * (-a y) * (g y)⁻¹,
    (hi'.matrix_mul ha.neg).matrix_mul hi, by simp [hx], ?_⟩
  filter_upwards [he, h.smooth.matrix_det.continuousAt.eventually_ne hd,
    h.smooth'.matrix_det.continuousAt.eventually_ne hd'] with y he hd hd'
  rw [← smul_mul_assoc, ← mul_smul_comm, smul_neg, ← he, neg_sub, mul_sub, sub_mul,
    mul_assoc, mat_mul_inv hd, mul_one, mat_inv_mul hd', one_mul]

end
end Var
end

variable {d n : ℕ}

/-! ### Christoffel and Riemann leading terms -/

/-- Derivative part of Christoffel, evaluated on the leading phase derivative. -/
def lowered (s : Phase (V d)) (n : ℕ) (A : Mat d d) (j k : Fin d) : V d :=
  let q (i : Fin d) := ((n : ℝ) + 1) * s.ξ (unit i)
  fun l => q j * A k l + q k * A j l - q l * A j k

def christSym (s : Phase (V d)) (n : ℕ) (g₀ A : Mat d d) : T3 d :=
  fun i j k => 2⁻¹ * (g₀⁻¹ *ᵥ lowered s n A j k) i

section
variable {s : Phase (V d)} {g g' : V d → Mat d d} {A : Mat d d}

theorem Var.christVar (h : Var s (n + 1) g g' A) (hd : (g s.x).det ≠ 0) :
    Var s n (christ g) (christ g') (christSym s n (g s.x) A) := by
  unfold christ christSym
  refine pi (fun i => pi (fun j => pi (fun k => ?_)))
  unfold Matrix.mulVec dotProduct
  refine mul_left (refl contDiffAt_const) (sum _ fun l => ?_)
  exact ((h.pred.inv hd).entry i l).mul_left
    ((((h.partialD j).entry k l).add ((h.partialD k).entry j l)).sub ((h.partialD l).entry j k))

def upSym (s : Phase (V d)) (n : ℕ) (g₀ A : Mat d d) : T4 d :=
  let q (i : Fin d) := ((n : ℝ) + 1) * s.ξ (unit i)
  let Γ := christSym s (n + 1) g₀ A
  fun i j k l => q k * Γ i l j - q l * Γ i k j

theorem Var.upVar (h : Var s (n + 2) g g' A) (hd : (g s.x).det ≠ 0) (i j k l : Fin d) :
    Var s n (fun y => riemannUp g y i j k l) (fun y => riemannUp g' y i j k l)
      (upSym s n (g s.x) A i j k l) := by
  have hc := h.christVar hd
  have hv : ∀ i j k : Fin d, Var s n (fun y => christ g y i j k)
      (fun y => christ g' y i j k) 0 :=
    fun i j k => ((hc.pred.coord i).coord j).coord k
  unfold riemannUp
  rw [← add_zero (upSym ..)]
  refine add ?_ (sum₀ fun r => ?_)
  · exact ((((hc.partialD k).coord i).coord l).coord j).sub
      ((((hc.partialD l).coord i).coord k).coord j)
  · exact (((hv i k r).mul₀ (hv r l j)).sub ((hv i l r).mul₀ (hv r k j))).lead (sub_zero _)

theorem christ_lower (g₀ : Mat d d) (hd : g₀.det ≠ 0) (i j k : Fin d) :
    ∑ r, g₀ i r * christSym s n g₀ A r j k = 2⁻¹ * lowered s n A j k i := by
  unfold christSym
  simp_rw [mul_left_comm (g₀ i _) (2 : ℝ)⁻¹, ← Finset.mul_sum]
  change 2⁻¹ * (g₀ *ᵥ g₀⁻¹ *ᵥ _) i = _
  rw [mulVec_inv_mulVec₀ hd]

def Z (s : Phase (V d)) (u v : V d) : V d :=
  s.ξ u • v - s.ξ v • u

def pref (n : ℕ) : ℝ :=
  -(((n : ℝ) + 2) * (n + 1)) / 2

/-- Principal curvature symbol, written so that contraction against velocities is easy. -/
def riemannSym (s : Phase (V d)) (n : ℕ) (A : Mat d d) : T4 d :=
  fun i j k l => pref n * bil A (Z s (unit k) (unit l)) (Z s (unit i) (unit j))

theorem up_lower (g₀ : Mat d d) (hd : g₀.det ≠ 0) (i j k l : Fin d) :
    ∑ r, g₀ i r * upSym s n g₀ A r j k l = riemannSym s n A i j k l := by
  simp only [upSym, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm (g₀ i _), ← Finset.mul_sum]
  rw [christ_lower _ hd, christ_lower _ hd]
  simp only [riemannSym, pref, Z, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
    lowered, unit, bil_single]
  push_cast
  ring

theorem Var.riemannVar (h : Var s (n + 2) g g' A) (hd : (g s.x).det ≠ 0)
    (i j k l : Fin d) :
    Var s n (fun y => riemann g y i j k l) (fun y => riemann g' y i j k l)
      (riemannSym s n A i j k l) := by
  rw [← up_lower (g s.x) hd]
  exact sum _ fun r => (h.pred.pred.entry i r).mul_left (h.upVar hd r j k l)

end

/-! ### Contraction -/

theorem repr (u : V d) : ∑ i, (u i) • unit i = u := by
  ext i
  simp [unit, Pi.single_apply]

theorem repr_Z (s : Phase (V d)) (u v : V d) :
    ∑ i, ∑ j, u i • v j • Z s (unit i) (unit j) = Z s u v := by
  unfold Z
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · simp_rw [smul_comm (v _) (s.ξ _), ← Finset.smul_sum, repr v,
      ← smul_assoc (u _) (s.ξ _), ← map_smul, ← Finset.sum_smul, ← map_sum, repr u]
  · simp_rw [← smul_assoc (v _) (s.ξ _), ← map_smul, ← Finset.smul_sum, ← Finset.sum_smul,
      ← map_sum, repr v, smul_comm (u _) (s.ξ v), ← Finset.smul_sum, repr u]

theorem contract (s : Phase (V d)) (A : Mat d d) (a b c e : V d) :
    eval4 (riemannSym s n A) a b c e = pref n * bil A (Z s c e) (Z s a b) := by
  rw [← repr_Z s a b, ← repr_Z s c e]
  simp_rw [bil_sum_right, bil_sum_left]
  simp only [eval4, riemannSym, Finset.mul_sum, bil_smul_left, bil_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ac_rfl

variable {s : Phase (V 4)}
variable {g g' : V 4 → Mat 4 4} {A : Mat 4 4}

theorem Var.base (h : Var s (n + 2) g g' A) (hd : (g s.x).det ≠ 0) (v e : V 4) :
    Var (s.prod (v, e)) n (Jq g 0) (Jq g' 0)
      (pref n * bil A (Z s v e) (Z s v e)) := by
  rw [← contract, Jq_zero, Jq_zero]
  have hv : Var (s.prod (v, e)) n (fun p => p.2.1) (fun p => p.2.1) 0 :=
    refl contDiffAt_id.snd.fst
  have he : Var (s.prod (v, e)) n (fun p => p.2.2) (fun p => p.2.2) 0 :=
    refl contDiffAt_id.snd.snd
  unfold riemannApply eval4
  refine sum _ fun i => sum _ fun j => sum _ fun k => sum _ fun l => ?_
  exact (((((h.riemannVar hd i j k l).lift (v, e)).mul_right (hv.coord i)).mul_right
    (he.coord j)).mul_right (hv.coord k)).mul_right (he.coord l)

/-! ### Lie derivatives

Each Lie derivative costs one power of the phase and multiplies the leading coefficient by
the old exponent times the phase derivative in the velocity direction. Spray variations
do not enter this coefficient.
-/

theorem Var.spray (h : Var s (n + 2) g g' A) (hd : (g s.x).det ≠ 0) (v e : V 4) :
    Var (s.prod (v, e)) n (jSpray g) (jSpray g') 0 := by
  have hv : Var (s.prod (v, e)) n (fun p => p.2.1) (fun p => p.2.1) 0 :=
    refl contDiffAt_id.snd.fst
  have aux (w : JPhase → V 4) (hw : Var (s.prod (v, e)) n w w 0) :
      Var (s.prod (v, e)) n (fun p => -christApply g p.1 p.2.1 (w p))
        (fun p => -christApply g' p.1 p.2.1 (w p)) 0 := by
    rw [← neg_zero]
    refine neg (pi (fun i => sum₀ fun j => sum₀ fun k => ?_))
    have hc := (h.christVar hd).pred.lift (v, e)
    exact mul₀ (mul₀ (((hc.coord i).coord j).coord k) (hv.coord j)) (hw.coord k)
  exact hv.pair ((aux _ hv).pair (aux _ (refl contDiffAt_id.snd.snd)))

theorem Var.iterate (q : ℕ) (h : Var s (n + q + 2) g g' A) (hd : (g s.x).det ≠ 0) (v e : V 4) :
    Var (s.prod (v, e)) n (Jq g q) (Jq g' q)
      (-((n + 1).ascFactorial (q + 2) : ℝ) / 2 * (s.ξ v) ^ q *
        bil A (Z s v e) (Z s v e)) := by
  induction q generalizing n with
  | zero =>
    apply (h.base hd v e).lead
    simp only [Nat.ascFactorial, pref, pow_zero]
    push_cast
    ring
  | succ q ih =>
    have hspray := (h.lower (m := n + 2) (by omega)).spray hd v e
    rw [show n + q.succ = (n + 1) + q by omega] at h
    rw [Jq_succ, Jq_succ]
    apply ((ih h).dir hspray).lead
    have hz : (n + 1).ascFactorial (q.succ + 2) =
        (n + 1) * (n + 1 + 1).ascFactorial (q + 2) :=
      (Nat.succ_ascFactorial _ _).symm
    rw [Phase.ξ_prod, show (jSpray g _).1 = v from rfl, smul_eq_mul, hz, pow_succ]
    push_cast
    ring

theorem Var.diff_J (q : Fin (n + 1)) (h : Var s (q.val + 2) g g' A)
    (hd : (g s.x).det ≠ 0) (v e : V 4) :
    J n g' (s.x, v, e) q - J n g (s.x, v, e) q =
      -((q.val + 2).factorial : ℝ) / 2 * (s.ξ v) ^ q.val * bil A (Z s v e) (Z s v e) := by
  rw [← Nat.one_ascFactorial]
  exact (iterate (n := 0) q.val (by simpa only [Nat.zero_add] using h) hd v e).exact_diff

end PhaseAux

end

open PhaseAux

variable {n : ℕ} {g : V 4 → Mat 4 4}

/-- If a metric variation vanishes to order q + 2 in phase, its linearized jet
component q is given by the principal symbol; lower components are unchanged
even under finite perturbation. -/
public theorem dJ_symbol {h : V 4 → Mat 4 4} {x v e : V 4} {φ : V 4 → ℝ} {a : V 4 → Mat 4 4}
    (q : Fin (n + 1))
    (hg : ContDiffAt ℝ ∞ g x) (hd : (g x).det ≠ 0)
    (hφ : ContDiffAt ℝ ∞ φ x) (hx : φ x = 0)
    (ha : ContDiffAt ℝ ∞ a x)
    (hh : h =ᶠ[𝓝 x] fun y => (φ y) ^ (q.val + 2) • a y) :
    let ξ := fderiv ℝ φ x
    let z := ξ v • e - ξ e • v
    dJ n g (x, v, e) h q =
      -((q.val + 2).factorial : ℝ) / 2 * (ξ v) ^ q.val * bil (a x) z z ∧
    ∀ k < q, dJ n g (x, v, e) h k = 0 := by
  let s : Phase (V 4) := ⟨x, φ, hφ, hx⟩
  have hv (t : ℝ) : Var s (q.val + 2) g (g + t • h) (t • a x) := by
    refine ⟨hg, fun y => t • a y, ha.const_smul t, rfl, ?_⟩
    filter_upwards [hh] with y hy
    rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, hy, smul_comm]
  constructor
  · let m := -((q.val + 2).factorial : ℝ) / 2 * (s.ξ v) ^ q.val * bil (a x) (Z s v e) (Z s v e)
    change deriv (fun t : ℝ => J n (g + t • h) (s.x, v, e) q) 0 = m
    have eq (t : ℝ) : J n (g + t • h) (s.x, v, e) q = m * t + J n g (s.x, v, e) q := by
      rw [← sub_eq_iff_eq_add, (hv t).diff_J q hd, smul_bil]
      unfold m
      ring
    rw [funext eq, deriv_add_const, deriv_const_mul_id]
  · intro k hk
    change deriv (fun t : ℝ => J n (g + t • h) (s.x, v, e) k) 0 = 0
    have eq (t : ℝ) : J n (g + t • h) (s.x, v, e) k = J n g (s.x, v, e) k := by
      have hv' := (hv t).lower (Nat.add_lt_add_right hk 2)
      rw [← sub_eq_zero, hv'.diff_J k hd, zero_bil, mul_zero]
    rw [funext eq, deriv_const]

end Future
end

/-!
## Intrinsic covariance and readings

For naturality we use a direct calculation pushing forward the augmented geodesic spray.
Then we can work in a fixed chart to identify reading derivatives.
-/

variable {n : ℕ}

section
namespace Future

open _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {g h : V 4 → Mat 4 4}

theorem Jq_smooth (q : Fin (n + 1)) {p : JPhase} (hj : ContDiffAt ℝ ∞ (J n g) p) :
    ContDiffAt ℝ ∞ (Jq g q.val) p :=
  contDiffAt_pi.mp hj q

/-- Naturality criterion. It suffices for the map of phase spaces to relate the sprays and
to respect the zeroth-order reading, locally.

Strictly speaking the source metric need not even be assumed smooth here. The
zeroth-order reading on source phase space is differentiable as the pullback of
a locally differentiable function on target phase space; its Lie derivative then likewise by spray
intertwining, and so on. -/
theorem J_intertwine {p : JPhase} {F : JPhase → JPhase}
    (hj : ContDiffAt ℝ ∞ (J n h) (F p))
    (he : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ F z ∧
      fderiv ℝ F z (jSpray g z) = jSpray h (F z) ∧
      Jq g 0 z = Jq h 0 (F z)) :
    J n g p = J n h (F p) := by
  have hp : Tendsto F (𝓝 p) (𝓝 (F p)) :=
    he.self_of_nhds.1.continuousAt
  have eq (q : ℕ) (hq : q < (n + 1)) : Jq g q =ᶠ[𝓝 p] Jq h q ∘ F := by
    induction q with
    | zero => exact he.mono fun _ hz => hz.2.2
    | succ q ih =>
      have hq' : q < (n + 1) := Nat.lt_of_succ_lt hq
      have hc : ContDiffAt ℝ 1 (Jq h q) (F p) :=
        (Jq_smooth ⟨q, hq'⟩ hj).of_le (by simp)
      rw [Jq_succ, Jq_succ]
      filter_upwards [he, hp.eventually (hc.eventually (by decide)),
        (ih hq').fderiv (𝕜 := ℝ)] with z hz hc' he'
      rw [he', fderiv_comp z hc'.differentiableAt_one hz.1,
        ContinuousLinearMap.comp_apply, hz.2.1]
      rfl
  exact funext fun q => (eq q.val q.isLt).eq_of_nhds

/-- Static jet along an integral curve, in coordinates. -/
theorem J_curve {c : ℝ → JPhase} {t : ℝ}
    (hj : ContDiffAt ℝ ∞ (J n g) (c t)) (hc : HasDerivAt c (jSpray g (c t)) t) :
    ContinuousAt (fun s => J n g (c s)) t ∧
    ∀ q : Fin n, HasDerivAt (fun s => J n g (c s) q.castSucc) (J n g (c t) q.succ) t := by
  refine ⟨hj.continuousAt.comp hc.continuousAt, fun q => ?_⟩
  change HasDerivAt (Jq g q.val ∘ c) (Jq g (q.val + 1) (c t)) t
  rw [Jq_succ]
  exact ((Jq_smooth q.castSucc hj).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc

/-! ## Coordinate naturality -/

open Coord

/-- Push phase data along `f`, scaling the pushed axis by `b`. -/
def jLift (f : V 4 → V 4) (b : ℝ) (p : JPhase) : JPhase :=
  (f p.1, jacmat f p.1 *ᵥ p.2.1, b • (jacmat f p.1 *ᵥ p.2.2))

/-- Chain rule for the lift. -/
theorem jLift_diff {f : V 4 → V 4} {p : JPhase}
    (hf : DifferentiableAt ℝ f p.1) (hA : DifferentiableAt ℝ (jacmat f) p.1)
    (b : ℝ) (w : JPhase) :
    DifferentiableAt ℝ (jLift f b) p ∧
    fderiv ℝ (jLift f b) p w =
      (jacmat f p.1 *ᵥ w.1,
       jacmat f p.1 *ᵥ w.2.1 + fderiv ℝ (jacmat f) p.1 w.1 *ᵥ p.2.1,
       b • (jacmat f p.1 *ᵥ w.2.2 + fderiv ℝ (jacmat f) p.1 w.1 *ᵥ p.2.2)) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hA' := hA.hasFDerivAt.comp p hx
  have hv := (isBoundedBilinearMap_matrix_mulVec.hasFDerivAt _).comp p (hA'.prodMk hy.fst)
  have he := (isBoundedBilinearMap_matrix_mulVec.hasFDerivAt _).comp p (hA'.prodMk hy.snd)
  have h := (hf.hasFDerivAt.comp p hx).prodMk (hv.prodMk (he.const_smul b))
  refine ⟨h.differentiableAt, ?_⟩
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun h.fderiv w

variable [CurvatureAPI] {f : V 4 → V 4} {b : ℝ}

/-- The calculation at one point for the scaled pullback metric. -/
theorem jLift_intertwine (p : JPhase)
    (hh : IsMetricAt 2 h (f p.1)) (hf : ContDiffAt ℝ 3 f p.1) (hd : (jacmat f p.1).det ≠ 0)
    (hb : b ≠ 0) :
    let g := b ^ 2 • pullback f h
    DifferentiableAt ℝ (jLift f b) p ∧
    fderiv ℝ (jLift f b) p (jSpray g p) = jSpray h (jLift f b p) ∧
    Jq g 0 p = Jq h 0 (jLift f b p) := by
  have hb' : b ^ 2 ≠ 0 := pow_ne_zero _ hb
  have hdf := hf.differentiableAt (by decide)
  have hdA : DifferentiableAt ℝ (jacmat f) p.1 :=
    (hf.jacmat (show (1 : ℕ∞ω) + 1 ≤ 3 by decide)).differentiableAt_one
  have hΓ (w : V 4) :
      jacmat f p.1 *ᵥ (-christApply (b ^ 2 • pullback f h) p.1 p.2.1 w) +
        fderiv ℝ (jacmat f) p.1 p.2.1 *ᵥ w =
      -christApply h (f p.1) (jacmat f p.1 *ᵥ p.2.1) (jacmat f p.1 *ᵥ w) := by
    have h1 : IsMetricAt 1 h (f p.1) := hh.of_le (by decide)
    rw [Matrix.mulVec_neg, christApply_smul hb',
      h1.christApply_pullback (hf.of_le (by decide)) hd]
    abel
  obtain ⟨hdF, hF⟩ := jLift_diff hdf hdA b (jSpray (b ^ 2 • pullback f h) p)
  refine ⟨hdF, ?_, ?_⟩
  · rw [hF]
    simp only [jLift, jSpray, hΓ, christApply_smul_right, smul_neg]
  · rw [Jq_zero, Jq_zero]
    simp only [jLift, riemannApply_smul hb', Pi.smul_apply]
    rw [riemannApply, riemannApply, hh.riemann_pullback hf hd, eval4_pull4, sq, mul_smul]
    rw [eval4_linear2.map_smul, eval4_linear4.map_smul]

theorem J_coord {x : V 4}
    (hh : IsMetricAt ∞ h (f x)) (hf : ContDiffAt ℝ 3 f x) (hd : (jacmat f x).det ≠ 0)
    (hb : b ≠ 0) (eq : g =ᶠ[𝓝 x] b ^ 2 • pullback f h) (v e : V 4) :
    J n g (x, v, e) = J n h (f x, jacmat f x *ᵥ v, b • (jacmat f x *ᵥ e)) := by
  calc
    _ = _ := J_congr (p := (x, v, e)) eq
    _ = _ := J_intertwine (F := jLift f b) (J_smooth hh.contDiffAt hh.det_ne) ?_
  have h2 : IsMetricAt 2 h (f x) := hh.of_le (by decide)
  have hdet : ContinuousAt (fun y => (jacmat f y).det) x :=
    (hf.jacmat (show (1 : ℕ∞ω) + 1 ≤ 3 by decide)).matrix_det.continuousAt
  have π : Tendsto Prod.fst (𝓝 (x, v, e)) (𝓝 x) := continuousAt_fst
  filter_upwards [
    (hf.continuousAt.tendsto.comp π).eventually (h2.eventually (by decide)),
    π.eventually (hf.eventually (by decide)), π.eventually (hdet.eventually_ne hd)]
    with p hh' hf' hd'
  exact jLift_intertwine p hh' hf' hd' hb

end Future
end

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

namespace Mfd
open _root_.Filter Future
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {M N : Mfd 4} {g : M → Mat 4 4} {h : N → Mat 4 4} {x : M}

public theorem J_flat (h : V 4 → Mat 4 4) (x v e : V 4) :
    (flat 4).J n h x v e = Future.J n h (x, v, e) := by
  unfold Mfd.J
  rw [inChart_flat]
  rfl

public theorem J_congr {g' : M → Mat 4 4} (eq : g =ᶠ[𝓝 x] g') (v e : V 4) :
    M.J n g x v e = M.J n g' x v e :=
  Future.J_congr (M.inChart_congr eq (M.mem x))

/-- A local homothety preserves the static jet if we normalize the pushed axis by dividing
by the scale, but retain the raw pushed velocity. -/
public theorem J_natural [CurvatureAPI] {f : M → N} {c : ℝ}
    (hh : N.IsMetricAt ∞ h (f x)) (hf : CdAt M N ∞ f x) (hd : (jac M N f x).det ≠ 0)
    (hc : c ≠ 0) (eq : M.pullback N f h =ᶠ[𝓝 x] c ^ 2 • g) (v e : V 4) :
    M.J n g x v e = N.J n h (f x) (jac M N f x *ᵥ v) (c⁻¹ • (jac M N f x *ᵥ e)) := by
  let a := M.chart x
  let b := N.chart (f x)
  let F := inCharts M N f x (f x)
  have hF : F (a x) = b (f x) := by
    simp only [F, inCharts, Function.comp_apply, a, b, (M.chart x).left_inv (M.mem x)]
  have hA : jacmat F (a x) = jac M N f x := rfl
  have hd' : (jacmat F (a x)).det ≠ 0 := hA.symm ▸ hd
  have hh' : Coord.IsMetricAt ∞ (N.inChart h b) (F (a x)) :=
    hF.symm ▸ hh.chart (N.mem _)
  have hf' : ContDiffAt ℝ 3 F (a x) :=
    (hf.contDiffAt (M.mem x) (N.mem _)).of_le (by decide)
  have eq' : Coord.pullback F (N.inChart h b) =ᶠ[𝓝 (a x)] c ^ 2 • M.inChart g a :=
    (inChart_pullback (hf.of_le (by decide)) (M.mem x) (N.mem _) h).symm.trans
      ((M.inChart_congr eq (M.mem x)).trans (EventuallyEq.of_eq (inChart_smul ..)))
  have eq'' : M.inChart g a =ᶠ[𝓝 (a x)] c⁻¹ ^ 2 • Coord.pullback F (N.inChart h b) := by
    rw [inv_pow]
    filter_upwards [eq'] with y hy
    rw [Pi.smul_apply, hy, Pi.smul_apply, inv_smul_smul₀ (pow_ne_zero 2 hc)]
  have H := J_coord (n := n) hh' hf' hd' (inv_ne_zero hc) eq'' v e
  rw [hF, hA] at H
  exact H

public theorem J_pullback [CurvatureAPI] {f : M → N}
    (hh : N.IsMetricAt ∞ h (f x)) (hf : CdAt M N ∞ f x) (hd : (jac M N f x).det ≠ 0)
    (v e : V 4) :
    M.J n (M.pullback N f h) x v e =
      N.J n h (f x) (jac M N f x *ᵥ v) (jac M N f x *ᵥ e) := by
  simpa only [inv_one, one_smul] using J_natural hh hf hd one_ne_zero
    (g := M.pullback N f h) (by rw [one_pow, one_smul]) v e

/-! ## Reading derivatives -/

variable [CurvatureAPI]

/-- Evaluate in a fixed preferred chart. -/
theorem J_chart (hg : M.IsMetricAt ∞ g x) (hM : CdAt M M ∞ id x) {z : M}
    (hx : x ∈ (M.chart z).source) (v e : V 4) :
    let ψ := M.chart z
    let A := jac M (flat 4) ψ x
    M.J n g x v e = Future.J n (M.inChart g ψ) (ψ x, A *ᵥ v, A *ᵥ e) := by
  intro ψ A
  have hg' : M.IsMetricAt ∞ g (ψ.symm (ψ x)) := by
    rwa [ψ.left_inv hx]
  have hd : (jac (flat 4) M ψ.symm (ψ x)).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse ((M.isChart z).jac_right_inv hx)
  have H := J_pullback (n := n) hg' (cdAt_chart_symm hM hx) hd (A *ᵥ v) (A *ᵥ e)
  simp only [A, ψ, J_flat, (M.chart z).left_inv hx, Matrix.mulVec_mulVec,
    (M.isChart z).jac_left_inv hx, Matrix.one_mulVec] at H
  exact H.symm

/-- Derivative recurrence along geodesics with a parallel axis. Only needs the two
covariant equations at the measurement time; the auxiliary velocity `w` in the axis
equation can be given separately as it is automatically the velocity. -/
public theorem J_read {c : ℝ → M} {v e : ℝ → V 4} {w : V 4} {t : ℝ} {S : Set ℝ}
    (hM : ∀ᶠ x in 𝓝 (c t), CdAt M M ∞ id x)
    (hg : ∀ᶠ x in 𝓝 (c t), M.IsMetricAt ∞ g x)
    (hS : S ∈ 𝓝 t)
    (hv : M.HasCovWithinAt g c v (v t) 0 S t)
    (he : M.HasCovWithinAt g c e w 0 S t) :
    let j := fun s => M.J n g (c s) (v s) (e s)
    ContinuousAt j t ∧
      ∀ q : Fin n, HasDerivAt (fun s => j s q.castSucc) (j t q.succ) t := by
  intro j
  let ψ := M.chart (c t)
  have ht : c t ∈ ψ.source := M.mem _
  let f := M.inChart g ψ
  let A := jac M (flat 4) ψ
  let p : ℝ → JPhase := fun s => (ψ (c s), A (c s) *ᵥ v s, A (c s) *ᵥ e s)
  have hf : Coord.IsMetricAt ∞ f (p t).1 :=
    hg.self_of_nhds.chart ht
  have hj : ContDiffAt ℝ ∞ (Future.J n f) (p t) :=
    J_smooth hf.contDiffAt hf.det_ne
  have hc : ContinuousAt c t := hv.hasVel.continuousWithinAt.continuousAt hS
  have eq : j =ᶠ[𝓝 t] fun s => Future.J n f (p s) := by
    filter_upwards [hc.tendsto.eventually hg, hc.tendsto.eventually hM,
      hc (ψ.open_source.mem_nhds ht)] with s hg' hM' hs
    exact J_chart hg' hM' hs (v s) (e s)
  have hp : HasDerivAt p (jSpray f (p t)) t := by
    have hw := he.hasVel.unique (uniqueDiffWithinAt_of_mem_nhds hS) hv.hasVel
    subst w
    have hc' := (hasVelWithinAt_iff_chart.mp hv.hasVel).2.hasDerivAt hS
    have dv := hv.hasDeriv.hasDerivAt hS
    have de := he.hasDeriv.hasDerivAt hS
    have hp' : p t = (ψ (c t), v t, e t) := by
      simp only [p, A, ψ, jac_chart, Matrix.one_mulVec]
    rw [zero_sub] at dv de
    rw [hp']
    exact hc'.prodMk (dv.prodMk de)
  obtain ⟨h₁, h₂⟩ := J_curve hj hp
  refine ⟨h₁.congr_of_eventuallyEq eq, fun q => ?_⟩
  rw [eq.eq_of_nhds]
  exact (h₂ q).congr_of_eventuallyEq (eq.mono fun _ hs => congrFun hs _)

end Mfd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
