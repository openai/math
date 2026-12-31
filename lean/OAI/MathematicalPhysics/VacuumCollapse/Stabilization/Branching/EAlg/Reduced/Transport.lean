module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.GateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Lyap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceAlgebra
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Bounded transport with damped ends of the flag

The amplitudes here follow a ray for a varying metric—not necessarily
an exact solution. We integrate the infinitesimal identities, then bound
the upper triangular cocycle from exponential damping of the two outer
blocks and polarization conservation in the middle block. For the latter
we use the DeWitt form; no choice of moving screen basis is needed.
See Ha2–3. This gives `TransportAPI`; in the second half we deduce the
station attenuation (`GateDampedAPI`).
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.EAlg

namespace Transport

open _root_.Matrix SmoothBranching.WJ _root_.Set SmoothBranching.Micro
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "Z" => (Param × Jet1 G)
local notation "JE" => Jet1 Energies
local notation "Data" => (Z × JE)

/-! ## Uniform bound helpers -/

section

open _root_.Filter

variable {α E : Type} [NormedAddCommGroup E] {s t : Set α} {f : α → E}

def Small (s : Set α) (f : α → E) := ∃ D : ℝ, ∀ x ∈ s, ‖f x‖ ≤ D

theorem Small.eventually (h : Small s f) : ∀ᶠ D in atTop, ∀ x ∈ s, ‖f x‖ ≤ D := by
  obtain ⟨D, h⟩ := h
  exact (eventually_ge_atTop D).mono fun _ hd x hx => (h x hx).trans hd

theorem Small.bound (h : Small s f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ s, ‖f x‖ ≤ D :=
  ((eventually_ge_atTop 0).and h.eventually).exists

theorem Small.restrict (h : Small s f) (ht : t ⊆ s) : Small t f :=
  h.imp fun _ hd x hx => hd x (ht hx)

theorem Small.congr {g : α → E} (h : Small s f) (e : ∀ x ∈ s, g x = f x) : Small s g :=
  h.imp fun _ hd x hx => by rw [e x hx]; exact hd x hx

theorem small_compact {T : Type} [TopologicalSpace T] [CompactSpace T] {f : T → E}
    (s : Set α) (u : α → T) (hf : Continuous f) : Small s (fun x => f (u x)) :=
  (isCompact_univ.exists_bound_of_continuousOn hf.continuousOn).imp
    fun _ hd _ _ => hd _ trivial

theorem Small.smul [NormedSpace ℝ E] {a : α → ℝ} (ha : Small s a) (hf : Small s f) :
    Small s (fun x => a x • f x) := by
  obtain ⟨c, hc, ha⟩ := ha.bound
  obtain ⟨d, hd, hf⟩ := hf.bound
  exact ⟨c * d, fun x hx => (norm_smul_le ..).trans
    (mul_le_mul (ha x hx) (hf x hx) (norm_nonneg _) hc)⟩

theorem matrix_bound (m n k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (A : Mat m n) (B : Mat n k), ‖A * B‖ ≤ c * (‖A‖ * ‖B‖) := by
  let L : Mat m n →L[ℝ] Mat n k →L[ℝ] Mat m k := cmatMulL
  exact ⟨‖L‖, norm_nonneg L, fun A B => (L.le_opNorm₂ A B).trans_eq (_root_.mul_assoc ..)⟩

theorem Small.mul {m n k : ℕ} {f : α → Mat m n} {g : α → Mat n k}
    (hf : Small s f) (hg : Small s g) : Small s (fun x => f x * g x) := by
  obtain ⟨c, hc, hf⟩ := hf.bound
  obtain ⟨d, hd, hg⟩ := hg.bound
  obtain ⟨r, hr, h⟩ := matrix_bound m n k
  exact ⟨r * (c * d), fun x hx => (h ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hf x hx) (hg x hx) (norm_nonneg _) hc) hr)⟩

theorem small_cols {n : ℕ} {f : α → Mat n n} (h : ∀ k, Small s (fun x => f x *ᵥ k)) :
    Small s f := by
  obtain ⟨c, hc, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.mpr fun j => (h (Pi.single j 1)).eventually)).exists
  refine ⟨c, fun x hx => (Matrix.norm_le_iff hc).mpr fun i j => ?_⟩
  have hj := h j x hx
  rw [mulVec_single_one] at hj
  exact (norm_le_pi_norm ((f x).col j) i).trans hj

def sq {n : ℕ} (A : Mat n n) (v : V n) : ℝ := bil A v v

theorem sq_smul {n : ℕ} (A : Mat n n) (r : ℝ) (v : V n) :
    sq A (r • v) = r^2 * sq A v := by
  rw [sq, sq, bil_smul_left, bil_smul_right, pow_two, _root_.mul_assoc]

theorem unit_dir {n : ℕ} {x : V n} (h : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Compact coercivity for a definite block, given an energy bound and a
polarization projection fixing the vector. -/
theorem small_energy {T : Type} [TopologicalSpace T] [CompactSpace T] {n : ℕ}
    {A Q : T → Mat n n} (hA : Continuous A) (hQ : Continuous Q)
    (hp : ∀ p v, Q p *ᵥ v = v → v ≠ 0 → 0 < sq (A p) v)
    (p : α → T) {b : α → ℝ} {f : α → V n} (hb : Small s b)
    (hq : ∀ x ∈ s, Q (p x) *ᵥ f x = f x)
    (hf : ∀ x ∈ s, sq (A (p x)) (f x) ≤ b x) : Small s f := by
  let S := (univ : Set T) ×ˢ Metric.sphere (0 : V n) 1 ∩ {y | Q y.1 *ᵥ y.2 = y.2}
  have hc : IsCompact S := (isCompact_univ.prod (isCompact_sphere ..)).inter_right
    (isClosed_eq ((hQ.comp continuous_fst).matrix_mulVec continuous_snd) continuous_snd)
  have hs : Continuous (fun y : T × V n => sq (A y.1) y.2) :=
    (hA.comp continuous_fst).bil continuous_snd continuous_snd
  obtain ⟨c, c0, hc⟩ := hc.exists_forall_le' hs.continuousOn
    (fun y hy => hp _ _ hy.2 (Metric.ne_of_mem_sphere hy.1.2 one_ne_zero))
  obtain ⟨r, hr⟩ := hb
  refine ⟨√(r/c), fun x hx => ?_⟩
  by_cases hz : f x = 0
  · rw [hz, norm_zero]; exact Real.sqrt_nonneg _
  have hu : (p x, ‖f x‖⁻¹ • f x) ∈ S :=
    ⟨⟨trivial, unit_dir hz⟩, by simp only [mem_ofPred, mulVec_smul, hq x hx]⟩
  have h := hc _ hu
  rw [sq_smul, inv_pow, le_inv_mul_iff₀ (by positivity)] at h
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ c0).mpr
    (h.trans ((hf x hx).trans ((le_abs_self _).trans (hr x hx)))))

/-- Abstract estimate for triangular gains. `δ` is segment duration and
`split` is applied with one subsegment of fixed duration d long enough
that the damped matrix `m` is contracting. Induction on number of
such pieces gives the bound. -/
theorem small_split {n : ℕ} (δ : α → ℝ) {f g l m : α → Mat n n}
    (short : ∀ d, Small {x | 0 ≤ δ x ∧ δ x ≤ d} f)
    (hs : ∀ d, Small {x | 0 ≤ δ x ∧ δ x ≤ d} g)
    (hl : Small {x | 0 ≤ δ x} l)
    (hm : Small {x | 0 ≤ δ x} (fun x => Real.exp (39 * δ x) • m x))
    (split : ∀ d x, 0 ≤ d → d ≤ δ x → ∃ i j, δ i = d ∧ δ j = δ x - d ∧
      (f x = g i * l j + m i * f j ∨ f x = l j * g i + f j * m i)) :
    Small {x | 0 ≤ δ x} f := by
  obtain ⟨c, hc, h⟩ := matrix_bound n n n
  obtain ⟨b, hb, hm⟩ := hm.bound
  let d : ℝ := 2 * c * b + 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨u, hu, hs⟩ := (hs d).bound
  obtain ⟨v, hv, hl⟩ := hl.bound
  obtain ⟨w, hw, hw'⟩ := (short d).bound
  let r := w + 2 * (c * (u * v))
  have hwr : w ≤ r := le_add_of_nonneg_right (by positivity)
  refine ⟨r, fun x (hx : 0 ≤ δ x) => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, δ x ≤ (k+1) * d := by
    obtain ⟨k, hk⟩ := exists_nat_gt (δ x / d)
    exact ⟨k, (div_le_iff₀ hd).mp (hk.le.trans (le_add_of_nonneg_right zero_le_one))⟩
  induction k generalizing x with
  | zero =>
    exact (hw' x ⟨hx, by simpa using hk⟩).trans hwr
  | succ k ih =>
    rcases le_total (δ x) d with hxd|hxd
    · exact (hw' x ⟨hx, hxd⟩).trans hwr
    obtain ⟨i, j, hi, hj, e⟩ := split d x hd.le hxd
    have hi0 : 0 ≤ δ i := hi.symm ▸ hd.le
    have hj0 : 0 ≤ δ j := hj.symm ▸ sub_nonneg.mpr hxd
    have hj' := ih j hj0 (by rw [Nat.cast_succ] at hk; linarith only [hk, hj])
    have hi' : c * ‖m i‖ ≤ 1/2 := by
      have a := mul_le_mul_of_nonneg_left (hm i hi0) hc
      rw [hi, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at a
      apply le_of_mul_le_mul_left _ (Real.exp_pos (39*d))
      have hd' : d = 2 * c * b + 1 := rfl
      linarith only [a, hd', hd, Real.add_one_le_exp (39*d)]
    calc
      _ ≤ c * (‖g i‖ * ‖l j‖) + c * (‖m i‖ * ‖f j‖) := by
        rcases e with e|e <;> rw [e]
        · exact (norm_add_le ..).trans (add_le_add (h ..) (h ..))
        · rw [mul_comm ‖g i‖, mul_comm ‖m i‖]
          exact (norm_add_le ..).trans (add_le_add (h ..) (h ..))
      _ ≤ c * (u * v) + 1/2 * r := by
        rw [← _root_.mul_assoc c ‖m i‖]
        gcongr
        · exact hs i ⟨hi0, hi.le⟩
        · exact hl j hj0
      _ ≤ r := by unfold r; linarith only [hw]

end

/-! ## Compactified characteristic bundle -/

-- Fixed while estimating any family of segments

structure Range where
  K : Set Data
  ok : RayCompact K

namespace Range

variable {R : Range}

abbrev Base (R : Range) := ↥R.K

local instance : CompactSpace R.Base := isCompact_iff_compactSpace.mp R.ok.compact

def z (p : R.Base) := p.val.1
def u (p : R.Base) := (z p).2.1

theorem damp (p : R.Base) : rayDamped (z p) p.val.2 :=
  R.ok.damped p.property

theorem good (p : R.Base) : Good (u p) := Damped.sliced (damp p)

theorem cont_z : Continuous (z (R := R)) := continuous_subtype_val.fst

theorem cont_u : Continuous (u (R := R)) := cont_z.snd.fst

abbrev UnitDir := ↥(Metric.sphere (0 : X) 1)
/-- Data and nonzero characteristics with a Euclidean-space
normalization (here sup norm). `Sky.cov` uses instead the normalization
by spatial frequency, convenient when bounding the changes in
frequency-dependent factors from one endpoint to the other. -/
abbrev Sky (R : Range) :=
  {p : R.Base × UnitDir // bil (psym (u p.1)) p.2 p.2 = 0}

theorem post {T E F : Type} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : T → E} (hf : Continuous f) {g : E → F}
    (hg : ∀ x, ContDiffAt ℝ 1 g (f x)) : Continuous (fun x => g (f x)) :=
  continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt.comp hf.continuousAt

local instance compact : CompactSpace R.Sky := by
  have ca : Continuous (fun p : R.Base => psym (u p)) :=
    post cont_u fun _ => psym_cd contDiffAt_id (good _)
  have ce : Continuous (fun p : R.Base × UnitDir => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq ((ca.comp continuous_fst).bil ce ce) continuous_const).isCompact

end Range

attribute [local instance] Range.compact

variable {R : Range}

def frequency (ξ : X) : ℝ := rad (sp ξ)

theorem freq_pos {u ξ} (h : RayNull u ξ) : 0 < frequency ξ :=
  rad_pos_iff.mpr h.sp_ne

namespace Range.Sky

def z (p : R.Sky) := Range.z p.val.1
def e (p : R.Sky) := p.val.1.val.2
def u (p : R.Sky) := Range.u p.val.1
def unit (p : R.Sky) := p.val.2.val

def cov (p : R.Sky) := (frequency p.unit)⁻¹ • p.unit

theorem damp (p : R.Sky) : rayDamped p.z p.e := Range.damp _

theorem null₀ (p : R.Sky) : RayNull p.u p.unit :=
  ⟨Range.good _, Metric.ne_of_mem_sphere p.val.2.property one_ne_zero,
    (bil_psym_zero (Range.good _)).mp p.property⟩

theorem null (p : R.Sky) : RayNull p.u p.cov :=
  p.null₀.smul (inv_ne_zero (freq_pos p.null₀).ne')

def F (p : R.Sky) := flux p.u
def T (p : R.Sky) := tt p.u
def P (p : R.Sky) := proj1 p.u p.cov
def Q (p : R.Sky) := 1 - proj0 p.u p.cov

theorem cont_z : Continuous (z (R := R)) :=
  Range.cont_z.comp continuous_subtype_val.fst

theorem cont_e : Continuous (e (R := R)) :=
  continuous_subtype_val.snd.comp continuous_subtype_val.fst

theorem cont_u : Continuous (u (R := R)) :=
  Range.cont_u.comp continuous_subtype_val.fst

theorem cont_cov : Continuous (cov (R := R)) := by
  have hc : Continuous (unit (R := R)) :=
    continuous_subtype_val.comp continuous_subtype_val.snd
  exact ((continuous_rad.comp (continuous_sp.comp hc)).inv₀
    (fun p => (freq_pos p.null₀).ne')).smul hc

theorem pos (p : R.Sky) : 0 < p.F := flux_pos p.null.good

theorem cont_F : Continuous (F (R := R)) :=
  post cont_u fun p => flux_cd contDiffAt_id p.null.good

theorem cont_T : Continuous (T (R := R)) :=
  post cont_u fun p => tt_cd contDiffAt_id p.null.good

theorem cont_P : Continuous (P (R := R)) :=
  post (g := fun y => proj1 y.1 y.2) (cont_u.prodMk cont_cov) fun p =>
    proj1_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.ne

theorem cont_Q : Continuous (Q (R := R)) :=
  continuous_const.sub (post (g := fun y => proj0 y.1 y.2)
    (cont_u.prodMk cont_cov) fun p =>
      proj0_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.ne)

end Range.Sky

/-! ## Segments -/

/-- Segments carry an endpoint bookkeeping weight `w`, bounded above, such
that frequency times this weight varies with log-speed at most one in the
two-point sense. `MildFreq B` yields such a weight also bounded below by
`1/B` (see `envelope`). Thus we can track losses polynomially in B. -/
structure Segment (R : Range) where
  v : ℝ
  z : ℝ → Z
  e : ℝ → JE
  ξ : ℝ → X
  s : ℝ
  t : ℝ
  arc : ∀ r ∈ uIcc s t, Arc v 0 z e ξ r
  mem : ∀ r ∈ uIcc s t, (z r, e r) ∈ R.K
  w : ℝ → ℝ
  weight_mem : ∀ r ∈ uIcc s t, w r ∈ Ioc 0 1
  mild : ∀ p ∈ uIcc s t, ∀ q ∈ uIcc s t,
    w q * frequency (ξ q) ≤ Real.exp |q-p| * (w p * frequency (ξ p))

namespace Segment

variable (g : Segment R)

def u (r : ℝ) := (g.z r).2.1
abbrev I := uIcc g.s g.t
def δ := g.t - g.s

theorem left : g.s ∈ g.I := left_mem_uIcc
theorem right : g.t ∈ g.I := right_mem_uIcc

theorem null {r} (h : r ∈ g.I) : RayNull (g.u r) (g.ξ r) := (g.arc _ h).null

def point {r} (h : r ∈ g.I) : R.Sky :=
  ⟨(⟨_, g.mem _ h⟩, ⟨_, unit_dir (g.null h).ne⟩),
   ((g.null h).smul (inv_ne_zero (norm_ne_zero_iff.mpr (g.null h).ne))).psym_null⟩

def start := g.point g.left
def finish := g.point g.right

theorem ray {r} (h : r ∈ g.I) :
    g.ξ r = frequency (g.ξ r) • (g.point h).cov := by
  let ξ := g.ξ r
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr (g.null h).ne
  have hr : 0 < frequency ξ := freq_pos (g.null h)
  have e : frequency (‖ξ‖⁻¹ • ξ) = ‖ξ‖⁻¹ * frequency ξ := by
    rw [frequency, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr hn)]
    rfl
  change ξ = frequency ξ • ((frequency (‖ξ‖⁻¹ • ξ))⁻¹ • (‖ξ‖⁻¹ • ξ))
  rw [e, _root_.mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ hn.ne', smul_inv_smul₀ hr.ne']

def part {a b} (ha : a ∈ g.I) (hb : b ∈ g.I) : Segment R :=
  let h := uIcc_subset_uIcc ha hb
  { g with
    s := a
    t := b
    arc := fun r hr => g.arc r (h hr)
    mem := fun r hr => g.mem r (h hr)
    weight_mem := fun r hr => g.weight_mem r (h hr)
    mild := fun r hr q hq => g.mild r (h hr) q (h hq) }

def ratio := g.start.F / g.finish.F

def amp {n : ℕ} (A : Z → X → Mat n n) :=
  Real.exp (-g.v * g.δ) • rayAmp A g.z g.ξ g.s g.t

def L := g.amp rayGen
def LCm := g.amp rayGenCW
def LXm := g.amp rayGenXW

theorem cocycle {r} (hr : r ∈ g.I) :
    g.L = (g.part hr g.right).L * (g.part g.left hr).L := by
  let A := fun r => rayGen (g.z r) (g.ξ r)
  have hc : ContinuousOn A g.I := fun r h => (g.arc _ h).gen_cont.continuousWithinAt
  simp only [L, amp, part, δ, rayAmp, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Real.exp_add, ← mul_add]
  rw [add_comm (_ - _) (_ - _), sub_add_sub_cancel]
  exact congrArg _ (ampAlong_cocycle isPreconnected_uIcc hc g.left hr g.right).symm

section
open SmoothBranching.Micro.Extensions

variable {m n : ℕ}

def along (A : Z → X → Mat n n) (r) := A (g.z r) (g.ξ r)

-- Unnormalized amplitudes (without overall exponential) for
-- integration of intertwining symbols

def raw (A : Z → X → Mat n n) (k : V n) (r) :=
  ampAlong (g.along A) g.s r *ᵥ k

-- Include exponential and flux weights to measure damped rate
-- and exact polarization conservation on ker sC

def sol (A : Z → X → Mat n n) (k : V n) (r) :=
  (weight g.v g.z g.s r / g.start.F) • g.raw A k r

variable {A : Z → X → Mat n n}

theorem raw_self (A : Z → X → Mat n n) (k : V n) : g.raw A k g.s = k := by
  rw [raw, ampAlong_self, one_mulVec]

theorem sol_self (A : Z → X → Mat n n) (k : V n) : g.sol A k g.s = k := by
  rw [sol, raw_self, weight, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [show flux (g.z g.s).2.1 = g.start.F from rfl, div_self g.start.pos.ne', one_smul]

theorem apply_amp (A : Z → X → Mat n n) (k : V n) :
    g.amp A *ᵥ k = g.ratio • g.sol A k g.t := by
  rw [amp, smul_mulVec, sol, weight, ratio, smul_smul,
    show flux (g.z g.t).2.1 = g.finish.F from rfl, div_mul_div_comm, mul_comm g.finish.F g.start.F,
    ← _root_.mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero g.start.pos.ne' g.finish.pos.ne')]
  rfl

theorem draw (hc : ContinuousOn (g.along A) g.I) {r} (hr : r ∈ g.I) (k) :
    HasDerivWithinAt (g.raw A k) (g.along A r *ᵥ g.raw A k r) g.I r := by
  simpa only [raw, mulVec_mulVec, mulVec_zero, add_zero] using!
    (ampAlong_hasDerivWithinAt isPreconnected_uIcc hc g.left hr).cmat_vec
      (hasDerivWithinAt_const _ _ k)

theorem dsol (hc : ContinuousOn (g.along A) g.I) {r} (hr : r ∈ g.I) (k) :
    HasDerivWithinAt (g.sol A k)
      (g.along A r *ᵥ g.sol A k r + drift (g.z r) (g.ξ r) • g.sol A k r) g.I r := by
  have h := (((g.arc _ hr).weight_deriv g.s).div_const g.start.F).hasDerivWithinAt.smul
    (g.draw hc hr k)
  rw [sol, mulVec_smul, smul_smul, mul_div_assoc', mul_comm (drift ..)]
  exact h

theorem intertwine_raw {B : Z → X → Mat m m} (ha : ContinuousOn (g.along A) g.I)
    (hb : ContinuousOn (g.along B) g.I)
    {S : ℝ → Mat m n}
    (hd : ∀ r ∈ g.I, HasDerivAt S (g.along B r * S r - S r * g.along A r) r)
    (k) {r} (hr : r ∈ g.I) :
    S r *ᵥ g.raw A k r = g.raw B (S g.s *ᵥ k) r := by
  let f q := S q *ᵥ g.raw A k q
  have hf (q) (hq : q ∈ g.I) : HasDerivWithinAt f (g.along B q *ᵥ f q) g.I q := by
    have h := (hd q hq).hasDerivWithinAt.cmat_vec (g.draw ha hq k)
    rw [sub_mulVec, mulVec_mulVec, sub_add_cancel, ← mulVec_mulVec] at h
    exact h
  have hs : f g.s = S g.s *ᵥ k := by unfold f; rw [raw_self]
  rw [← hs]
  exact (ampAlong_mulVec isPreconnected_uIcc hb hf g.left hr).symm

theorem intertwine {B : Z → X → Mat m m} (ha : ContinuousOn (g.along A) g.I)
    (hb : ContinuousOn (g.along B) g.I)
    {S : ℝ → Mat m n}
    (hd : ∀ r ∈ g.I, HasDerivAt S (g.along B r * S r - S r * g.along A r) r) :
    S g.t * g.amp A = g.amp B * S g.s := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, amp, amp, smul_mulVec, smul_mulVec, mulVec_smul]
  exact congrArg (_ • ·) (g.intertwine_raw ha hb hd _ g.right)

end

theorem gen_cont : ContinuousOn (g.along rayGen) g.I :=
  fun r h => (g.arc r h).gen_cont.continuousWithinAt

theorem c_cont : ContinuousOn (g.along rayGenCW) g.I :=
  fun r h => (g.arc r h).genCW_cont.continuousWithinAt

theorem x_cont : ContinuousOn (g.along rayGenXW) g.I :=
  fun r h => (g.arc r h).genXW_cont.continuousWithinAt

theorem pair_deriv {r} (hr : r ∈ g.I) :
    HasDerivAt (fun r => (g.u r, g.ξ r)) (rayD (g.z r) (g.ξ r)) r := by
  have a := g.arc _ hr
  have b := a.dk
  rw [zero_smul, add_zero] at b
  exact a.du.prodMk b

/-! ## Preservation of the flag and quotient energy -/

def Csym (r) := sC (g.u r) (g.ξ r)
def Jsym (r) := sJ (g.u r) (g.ξ r)

section

variable [RateAPI]

theorem C_deriv (r) (hr : r ∈ g.I) :
    HasDerivAt g.Csym (g.along rayGenCW r * g.Csym r - g.Csym r * g.along rayGen r) r := by
  unfold along Csym u
  rw [← rate_sC (g.arc _ hr).null, add_sub_cancel_right]
  exact (sC_cd (x := (g.u r, g.ξ r)) (n := 1) contDiffAt_fst contDiffAt_snd
    (g.null hr).good).differentiableAt_one
    |>.hasFDerivAt.comp_hasDerivAt r (g.pair_deriv hr)

theorem J_deriv (r) (hr : r ∈ g.I) :
    HasDerivAt g.Jsym (g.along rayGen r * g.Jsym r - g.Jsym r * g.along rayGenXW r) r := by
  unfold along Jsym u
  rw [← rate_sJ (g.arc _ hr).null, add_sub_cancel_right]
  exact (sJ_cd (x := (g.u r, g.ξ r)) (n := 1) contDiffAt_fst contDiffAt_snd
    (g.null hr).good).differentiableAt_one
    |>.hasFDerivAt.comp_hasDerivAt r (g.pair_deriv hr)

theorem pushC : g.Csym g.t * g.L = g.LCm * g.Csym g.s :=
  g.intertwine g.gen_cont g.c_cont g.C_deriv

theorem pushJ : g.L * g.Jsym g.s = g.Jsym g.t * g.LXm :=
  (g.intertwine g.x_cont g.gen_cont g.J_deriv).symm

theorem sol_C {k} (hk : g.Csym g.s *ᵥ k = 0) {r} (hr : r ∈ g.I) :
    g.Csym r *ᵥ g.sol rayGen k r = 0 := by
  rw [sol, mulVec_smul, g.intertwine_raw g.gen_cont g.c_cont g.C_deriv k hr,
    hk, raw, mulVec_zero, smul_zero]

omit [RateAPI] in
theorem lyap (T T' A : N) (d : ℝ) (k) :
    bil T' k k + bil T (A *ᵥ k + d • k) k + bil T k (A *ᵥ k + d • k) =
      k ⬝ᵥ (T' + Aᵀ * T + T * A + (2*d) • T) *ᵥ k := by
  simp only [bil, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    add_mulVec, smul_mulVec, mulVec_smul, mulVec_add, ← mulVec_mulVec, smul_eq_mul]
  rw [mv_dot]
  ring

theorem sq_sol (k) (hk : g.Csym g.s *ᵥ k = 0) :
    sq (tt (g.u g.t)) (g.sol rayGen k g.t) = sq (tt (g.u g.s)) k := by
  conv_rhs => rw [← g.sol_self rayGen k]
  apply end_eq_of_deriv_zero (f := fun r => sq (tt (g.u r)) (g.sol rayGen k r))
  intro r hr
  have h := g.dsol g.gen_cont hr k
  have a := g.arc _ hr
  have hc : DifferentiableAt ℝ tt (g.z r).2.1 :=
    (tt_cd (n := 1) contDiffAt_id a.null.good).differentiableAt_one
  have hd := hc.hasFDerivAt.comp_hasDerivAt r a.du
  have ht : HasDerivWithinAt (fun r => tt (g.u r))
      (fderiv ℝ tt (g.u r) (rayDU (g.z r) (g.ξ r))) g.I r :=
    hd.hasDerivWithinAt
  have hs := ht.bil h h
  unfold along u at hs
  rw [lyap, rate_tt a.null (g.sol_C hk hr) (g.sol_C hk hr)] at hs
  exact hs

theorem polar {k} (hk : g.Csym g.s *ᵥ k = 0) :
    sq (tt (g.u g.t)) (g.L *ᵥ k) = g.ratio^2 * sq (tt (g.u g.s)) k := by
  rw [L, apply_amp, sq_smul, g.sq_sol _ hk]

def P0 (r) := proj0 (g.u r) (g.ξ r)
def P1 (r) := proj1 (g.u r) (g.ξ r)
def P2 (r) := proj2 (g.u r) (g.ξ r)

-- Middle block is bounded by definite energy, not exponential decay

def mid := g.P1 g.t * g.L * g.P1 g.s

theorem out0 :
    g.L * g.P0 g.s = (g.Jsym g.t * g.LXm) * backJ (g.u g.s) (g.ξ g.s) := by
  rw [← pushJ, Matrix.mul_assoc]; rfl

theorem out2 :
    g.P2 g.t * g.L = backC (g.u g.t) (g.ξ g.t) * (g.LCm * g.Csym g.s) := by
  rw [← pushC, ← Matrix.mul_assoc]; rfl

theorem tri0 : (1 - g.P0 g.t) * g.L * g.P0 g.s = 0 := by
  have n := g.null g.right
  rw [Matrix.mul_assoc, out0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.one_mul, P0, Jsym, proj0_sJ n.good n.ne, sub_self, Matrix.zero_mul, Matrix.zero_mul]

theorem tri2 : g.P2 g.t * g.L * (1 - g.P2 g.s) = 0 := by
  have n := g.null g.left
  rw [out2, Matrix.mul_assoc, Matrix.mul_assoc, Csym, P2, sC_compl n.good n.ne,
    Matrix.mul_zero, Matrix.mul_zero]

theorem mid_eq :
    g.mid = (1 - g.P0 g.t) * g.L * (1 - g.P2 g.s) := by
  have n := g.null g.right
  have a : g.P1 g.t * g.L * g.P0 g.s = 0 := by
    rw [Matrix.mul_assoc, out0, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      P1, Jsym, proj1_sJ n.good n.ne n.null, Matrix.zero_mul, Matrix.zero_mul]
  have p (r) : g.P1 r = 1 - g.P0 r - g.P2 r := rfl
  have q (r) : g.P1 r = 1 - g.P2 r - g.P0 r := by rw [p, sub_right_comm]
  rw [mid, q g.s, Matrix.mul_sub, a, sub_zero, p, Matrix.sub_mul, Matrix.sub_mul,
    tri2, sub_zero]

end

theorem trans {u ξ} (n : RayNull u ξ) (k) :
    sC u ξ *ᵥ proj1 u ξ *ᵥ k = 0 := by
  rw [mulVec_mulVec, sC_proj1 n.good n.ne n.null, zero_mulVec]

theorem definite {u ξ} (n : RayNull u ξ) (k)
    (hp : proj1 u ξ *ᵥ k = k) (hk : k ≠ 0) :
    0 < sq (tt u) k := by
  have l : lorenz (body u) ξ *ᵥ lift u *ᵥ k = 0 := by
    rw [mulVec_mulVec, ← sC, ← hp, trans n]
  have hm := n.good.sliced.toLorentz
  rw [sq, bil, tt, smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec]
  apply mul_pos (inv_pos.mpr (dvol_pos n.good.det_ne))
  rw [← mv_dot]
  apply lt_of_le_of_ne (dewitt_nonneg hm n.ne n.null l)
  intro hz
  obtain ⟨v, hv⟩ := gauge_of_dewitt_zero hm n.ne n.null l hz.symm
  have e : k = sJ u ξ *ᵥ (EAlg.mat (body u))⁻¹ *ᵥ v := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (lift_det n.good)))
    rw [hv, mulVec_mulVec _ (lift u), lift_sJ n.good, mulVec_mulVec, Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n.good.det_ne), Matrix.mul_one]
  apply hk
  rw [← hp, e, mulVec_mulVec, proj1_sJ n.good n.ne n.null, zero_mulVec]

theorem sq_proj {u ξ} (n : RayNull u ξ) {k} (hk : sC u ξ *ᵥ k = 0) :
    sq (tt u) (proj1 u ξ *ᵥ k) = sq (tt u) k := by
  have h : proj1 u ξ *ᵥ k = k - sJ u ξ *ᵥ backJ u ξ *ᵥ k := by
    rw [proj1, sub_mulVec, (proj2_zero_iff n.good n.ne k).mpr hk,
      sub_zero, sub_mulVec, one_mulVec, proj0, mulVec_mulVec]
  have e (l) (hl : sC u ξ *ᵥ l = 0) :
      bil (tt u) (proj1 u ξ *ᵥ k) l = bil (tt u) k l := by
    rw [h, bil_sub_left, sub_eq_self, bil, mv_dot, mulVec_mulVec, sJ_tt n.good, hl,
      dotProduct_zero]
  rw [sq, e _ (trans n k), (tt_sym n.good).bil_comm, e _ hk]
  rfl

theorem sq_mid [RateAPI] (k) :
    sq (tt (g.u g.t)) (g.mid *ᵥ k) =
      g.ratio^2 * sq (tt (g.u g.s)) (g.P1 g.s *ᵥ k) := by
  have hk : g.Csym g.s *ᵥ g.P1 g.s *ᵥ k = 0 := trans (g.null g.left) k
  have ht : g.Csym g.t *ᵥ g.L *ᵥ g.P1 g.s *ᵥ k = 0 := by
    rw [mulVec_mulVec, pushC, ← mulVec_mulVec, hk, mulVec_zero]
  rw [mid, ← mulVec_mulVec, ← mulVec_mulVec, P1, sq_proj (g.null g.right) ht, polar g hk]

open Range.Sky

local instance : TopologicalSpace R.Sky := inferInstance

theorem cont_ratio :
    Continuous (fun p : R.Sky × R.Sky => p.1.F / p.2.F) :=
  (cont_F.comp continuous_fst).div (cont_F.comp continuous_snd) fun p => p.2.pos.ne'

theorem small_ratio (s : Set (Segment R)) : Small s ratio :=
  small_compact s (fun x => (x.start, x.finish)) cont_ratio

theorem point_P {r} (hr : r ∈ g.I) : (g.point hr).P = g.P1 r := by
  rw [P1, g.ray hr, proj1_smul _ (freq_pos (g.null hr)).ne']
  rfl

theorem small_block {n : ℕ} {s : Set (Segment R)} {A Q : R.Sky → Mat n n}
    (hA : Continuous A) (hQ : Continuous Q)
    (hp : ∀ p v, Q p *ᵥ v = v → v ≠ 0 → 0 < sq (A p) v)
    {f : Segment R → Mat n n}
    (hq : ∀ x ∈ s, Q x.finish * f x = f x)
    (hw : ∀ x ∈ s, ∀ k, sq (A x.finish) (f x *ᵥ k) ≤
      x.ratio^2 * sq (A x.start) (Q x.start *ᵥ k)) :
    Small s f := by
  apply small_cols
  intro k
  refine small_energy hA hQ hp finish
    (b := fun x => x.ratio^2 * sq (A x.start) (Q x.start *ᵥ k))
    ?_ (fun x hx => by rw [mulVec_mulVec, hq x hx]) (fun x hx => hw x hx k)
  have c := hQ.matrix_mulVec (continuous_const (y := k))
  exact small_compact s (fun x => (x.start, x.finish))
    ((cont_ratio.pow 2).mul ((hA.bil c c).comp continuous_fst))

theorem small_mid [RateAPI] : Small (univ : Set (Segment R)) mid := by
  refine small_block cont_T cont_P (fun p => definite p.null) ?_ ?_
  · intro x _
    have n := x.null x.right
    rw [finish, point_P, mid, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P1,
      proj1_idem n.good n.ne n.null]
  · intro x _ k
    rw [start, point_P]
    exact (x.sq_mid k).le

/-! ## Energy decay for auxiliary waves -/

abbrev forward (R) : Set (Segment R) := {x | 0 ≤ x.δ}

theorem energy {E E' : ℝ → M} {v v' : ℝ → X}
    (hf : g ∈ forward R)
    (hE : ∀ r ∈ g.I, HasDerivAt E (E' r) r)
    (hv : ∀ r ∈ g.I, HasDerivWithinAt v (v' r) g.I r)
    (hd : ∀ r ∈ g.I, v r ≠ 0 → decayTest (E r) (E' r) (v r) (v' r) < 0) :
    sq (E g.t) (Real.exp (40 * g.δ) • v g.t) ≤ sq (E g.s) (v g.s) := by
  let a r := Real.exp (80 * (r - g.s))
  let f r := a r * sq (E r) (v r)
  let f' r := a r * decayTest (E r) (E' r) (v r) (v' r)
  have d (r) (hr : r ∈ g.I) : HasDerivWithinAt f (f' r) g.I r := by
    have da : HasDerivAt a (a r * (80 * 1)) r :=
      (((hasDerivAt_id' r).sub_const g.s).const_mul 80).exp
    unfold f f' decayTest sq
    rw [show ∀ a b c d e : ℝ, a * (80 * b + c + d + e) =
      a * (80 * 1) * b + a * (c + e + d) by intros; ring]
    exact da.hasDerivWithinAt.mul ((hE r hr).hasDerivWithinAt.bil (hv r hr) (hv r hr))
  have hn (r) (hr : r ∈ g.I) : f' r ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    by_cases h : v r = 0
    · simp [h, decayTest, bil]
    exact (hd _ hr h).le
  have h : AntitoneOn f g.I :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun r hr => (d r hr).continuousWithinAt)
      (fun r hr => (d r (interior_subset hr)).mono interior_subset)
      (fun r hr => hn r (interior_subset hr))
  have hs : f g.s = sq (E g.s) (v g.s) := by
    unfold f a
    rw [sub_self, mul_zero, Real.exp_zero, one_mul]
  rw [← hs, sq_smul, pow_two, ← Real.exp_add, ← add_mul, show (40 : ℝ)+40 = 80 by norm_num]
  exact h g.left g.right (sub_nonneg.mp hf)

theorem small_aux {A : Z → X → M}
    (hc : ∀ x : Segment R, ContinuousOn (x.along A) x.I)
    (E : Energies → M) (hE : Continuous E)
    (dE : ∀ (x : Segment R) r, r ∈ x.I →
      HasDerivAt (fun t => E (x.e t).1)
        (E (energyDrift (x.e r) (rayVel (body (x.u r)) (x.ξ r)))) r)
    (hp : ∀ p : R.Sky, ∀ v, v ≠ 0 → 0 < sq (E p.e.1) v)
    (hd : ∀ {z e ξ}, rayDamped z e → RayNull z.2.1 ξ → ∀ v, v ≠ 0 →
      decayTest (E e.1) (E (energyDrift e (rayVel (body z.2.1) ξ))) v
        (A z ξ *ᵥ v + drift z ξ • v) < 0) :
    Small (forward R) (fun x => Real.exp (40 * x.δ) • x.amp A) := by
  refine small_block (hE.comp cont_e.fst) (continuous_const (y := (1 : M)))
    (fun p v _ => hp p v) (fun _ _ => one_mul _) ?_
  intro x hx k
  rw [one_mulVec, smul_mulVec, apply_amp, smul_comm _ x.ratio, sq_smul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := x.energy hx (dE x) (fun _ hr => x.dsol (hc x) hr k)
    (fun _ hr => hd ((x.point hr).damp) (x.null hr) _)
  rw [sol_self] at h
  exact h

section

variable [RateAPI]

theorem small_c : Small (forward R) (fun x => Real.exp (40 * x.δ) • x.LCm) := by
  refine small_aux c_cont Prod.fst continuous_fst (fun x r hr => (x.arc r hr).de.fst)
    (fun p => Damped.posC p.damp) ?_
  intro z e ξ h n v hv
  have d := Damped.decayC h ξ n.ne n.null v hv
  rw [C_eq, show m0 z = EAlg.mat (body z.2.1) from rfl, add_sub_cancel_right] at d
  rw [rate_cw n]
  exact d

theorem small_x : Small (forward R) (fun x => Real.exp (40 * x.δ) • x.LXm) := by
  refine small_aux x_cont Prod.snd continuous_snd (fun x r hr => (x.arc r hr).de.snd)
    (fun p => Damped.posX p.damp) ?_
  intro z e ξ h n v hv
  have d := Damped.decayX h ξ n.ne n.null v hv
  rw [C_eq, show m0 z = EAlg.mat (body z.2.1) from rfl, add_sub_cancel_right] at d
  rw [rate_xw n]
  exact d

end

/-! ## Damping of outer blocks -/

-- Loss from frequency change, after sacrificing one unit damping rate

def stretch (p q : ℝ) :=
  Real.exp (-g.δ) * (g.w q * frequency (g.ξ q) / (g.w p * frequency (g.ξ p)))

theorem stretch_eq (p q : ℝ) :
    g.stretch p q * Real.exp (40*g.δ) =
      Real.exp (39*g.δ) *
        ((g.w q / g.w p) * (frequency (g.ξ q) * (frequency (g.ξ p))⁻¹)) := by
  rw [stretch, mul_right_comm, ← Real.exp_add,
    show -g.δ + 40*g.δ = 39*g.δ by ring, ← div_eq_mul_inv, div_mul_div_comm]

theorem stretch_bound {p q : ℝ} (hp : p ∈ g.I) (hq : q ∈ g.I)
    (e : |q-p| = g.δ) :
    ‖g.stretch p q‖ ≤ 1 := by
  have h := g.mild p hp q hq
  rw [e] at h
  have hp' := mul_pos (g.weight_mem _ hp).1 (freq_pos (g.null hp))
  have hq' := mul_pos (g.weight_mem _ hq).1 (freq_pos (g.null hq))
  rw [stretch, Real.norm_of_nonneg (by positivity), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_one, div_le_iff₀ hp']
  exact h

theorem small_damp0 [RateAPI] :
    Small (forward R) (fun x =>
      Real.exp (39 * x.δ) • (x.w x.t / x.w x.s) • (x.L * x.P0 x.s)) := by
  have hd : Small (forward R) (fun x => x.stretch x.s x.t) :=
    ⟨1, fun x hx => x.stretch_bound x.left x.right (abs_of_nonneg hx)⟩
  have hj : Continuous (fun p : R.Sky => sJ p.u p.cov) :=
    Range.post (g := fun y => sJ y.1 y.2) (cont_u.prodMk cont_cov)
      fun p => sJ_cd contDiffAt_fst contDiffAt_snd p.null.good
  have hb : Continuous (fun p : R.Sky => backJ p.u p.cov) :=
    Range.post (g := fun y => backJ y.1 y.2) (cont_u.prodMk cont_cov)
      fun p => backJ_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.ne
  apply (hd.smul (((small_compact _ finish hj).mul small_x).mul
    (small_compact _ start hb))).congr
  intro x _
  conv_lhs =>
    rw [out0, Jsym, x.ray x.right, x.ray x.left, sJ_smul, backJ_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul (frequency _),
      smul_smul (_ / _), smul_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, stretch_eq]
  rfl

theorem small_damp2 [RateAPI] :
    Small (forward R) (fun x =>
      Real.exp (39 * x.δ) • (x.w x.s / x.w x.t) • (x.P2 x.t * x.L)) := by
  have hd : Small (forward R) (fun x => x.stretch x.t x.s) :=
    ⟨1, fun x hx => x.stretch_bound x.right x.left
      ((abs_sub_comm ..).trans (abs_of_nonneg hx))⟩
  have hc : Continuous (fun p : R.Sky => sC p.u p.cov) :=
    Range.post (g := fun y => sC y.1 y.2) (cont_u.prodMk cont_cov)
      fun p => sC_cd contDiffAt_fst contDiffAt_snd p.null.good
  have hb : Continuous (fun p : R.Sky => backC p.u p.cov) :=
    Range.post (g := fun y => backC y.1 y.2) (cont_u.prodMk cont_cov)
      fun p => backC_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.ne
  apply (hd.smul ((small_compact _ finish hb).mul
    (small_c.mul (small_compact _ start hc)))).congr
  intro x _
  conv_lhs =>
    rw [out2, Csym, x.ray x.right, x.ray x.left, sC_smul, backC_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul (frequency _),
      smul_smul (_ / _), smul_smul]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, stretch_eq]
  rfl

/-! ## Closing the triangular estimate -/

abbrev short (R) (d : ℝ) : Set (Segment R) := {x | 0 ≤ x.δ ∧ x.δ ≤ d}

theorem gen_bound (R) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Segment R), ∀ r ∈ x.I, ∀ v,
      ‖x.along rayGen r *ᵥ v + drift (x.z r) (x.ξ r) • v‖ ≤ c * ‖v‖ := by
  let op (p : R.Sky) : G →L[ℝ] G :=
    cmatVecL (rayGen p.z p.cov) + drift p.z p.cov • ContinuousLinearMap.id ℝ G
  have hg : Continuous (fun p : R.Sky => rayGen p.z p.cov) :=
    Range.post (g := fun y => rayGen y.1 y.2) (cont_z.prodMk cont_cov)
      fun p => rayGen_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.q
  have hd : Continuous (fun p : R.Sky => drift p.z p.cov) :=
    Range.post (g := fun y => drift y.1 y.2) (cont_z.prodMk cont_cov)
      fun p => drift_cd contDiffAt_fst contDiffAt_snd p.null.good p.null.q
  have hc : Continuous op :=
    (cmatVecL.continuous.comp hg).add (hd.smul continuous_const)
  obtain ⟨c, c0, hb⟩ := (small_compact univ id hc).bound
  refine ⟨c, c0, fun x r hr v => ?_⟩
  have hn := (freq_pos (x.null hr)).ne'
  rw [along, x.ray hr, rayGen_smul _ hn, drift_smul _ hn]
  exact (op (x.point hr)).le_of_opNorm_le (hb _ trivial) v

theorem small_short (d) : Small (short R d) L := by
  apply small_cols
  intro k
  obtain ⟨c, c0, hb⟩ := gen_bound R
  have h : Small (short R d) (fun x => x.sol rayGen k x.t) := by
    refine ⟨‖k‖ * Real.exp (c * d), fun x hx => ?_⟩
    have hst : x.s ≤ x.t := sub_nonneg.mp hx.1
    have h := fun r hr => x.dsol x.gen_cont (r := r) hr k
    have b := hb x
    rw [I, uIcc_of_le hst] at h b
    have e := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖k‖) (K := c) (ε := 0)
      (f := x.sol rayGen k)
      (fun r hr => (h r hr).continuousWithinAt)
      (fun r hr => (h r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)) (by rw [sol_self])
      (fun r hr => by rw [add_zero]; exact b r (Ico_subset_Icc_self hr) _)
      x.t (right_mem_Icc.mpr hst)
    rw [gronwallBound_ε0] at e
    exact e.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 c0)) (norm_nonneg _))
  exact ((small_ratio _).smul h).congr fun x _ => x.apply_amp rayGen k

/-- Propagator with the bottom flag space suppressed at output.
First bound this by splitting off a segment at the source; then bound
the full matrix by splitting one off at the target. In both cases the
resulting two terms correspond to the terms in `small_split`, one
controlled directly and one controlled recursively with damping. -/
def tail := (1 - g.P0 g.t) * g.L

theorem insert_proj (A P B : N) :
    A * B = A * (1 - P) * B + A * (P * B) := by
  rw [← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]

theorem norm_w {r} (hr : r ∈ g.I) : ‖g.w r‖ ≤ 1 :=
  (Real.norm_of_nonneg (g.weight_mem _ hr).1.le).trans_le (g.weight_mem _ hr).2

theorem small_left {S : Set (Segment R)} : Small S (fun x => x.w x.s) :=
  ⟨1, fun x _ => x.norm_w x.left⟩

theorem small_right {S : Set (Segment R)} : Small S (fun x => x.w x.t) :=
  ⟨1, fun x _ => x.norm_w x.right⟩

variable [RateAPI]

theorem small_tail : Small (forward R) (fun x => x.w x.s • x.tail) := by
  have hs (d) : Small (short R d) tail := by
    refine ((small_compact _ finish cont_Q).mul (small_short d)).congr ?_
    intro x _
    rw [tail, P0, x.ray x.right, proj0_smul _ (freq_pos (x.null x.right)).ne']
    rfl
  refine small_split δ (fun d => small_left.smul (hs d)) (fun d => small_left.smul (small_short d))
    (small_mid.restrict (subset_univ _)) small_damp2 ?_
  intro d x hd h
  let r := x.s + d
  have hr : r ∈ x.I := Icc_subset_uIcc
    ⟨le_add_of_nonneg_right hd, (add_comm ..).trans_le (le_sub_iff_add_le.mp h)⟩
  let i := x.part x.left hr
  let j := x.part hr x.right
  refine ⟨i, j, add_sub_cancel_left .., (sub_add_eq_sub_sub ..), Or.inr ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show j.w j.s = i.w i.t from rfl, mul_div_cancel₀ _ (i.weight_mem _ i.right).1.ne',
    ← smul_add]
  refine congrArg (x.w x.s • ·) ?_
  calc
    _ = j.tail * i.L := by rw [tail, x.cocycle hr, ← Matrix.mul_assoc]; rfl
    _ = _ := by rw [mid_eq]; exact insert_proj _ (i.P2 i.t) _

theorem small_L : Small (forward R) (fun x => x.w x.t • x.w x.s • x.L) := by
  refine small_split δ (fun d => small_right.smul (small_left.smul (small_short d)))
    (fun d => small_right.smul (small_short d)) small_tail small_damp0 ?_
  intro d x hd h
  let r := x.t - d
  have hr : r ∈ x.I := Icc_subset_uIcc
    ⟨le_sub_comm.mp h, sub_le_self _ hd⟩
  let i := x.part hr x.right
  let j := x.part x.left hr
  refine ⟨i, j, sub_sub_cancel .., sub_right_comm .., Or.inl ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul (_ / _), show j.w j.t = i.w i.s from rfl,
    div_mul_cancel₀ _ (i.weight_mem _ i.left).1.ne', ← smul_add, ← smul_add]
  refine congrArg (fun y => x.w x.t • x.w x.s • y) ?_
  rw [x.cocycle hr, tail, ← Matrix.mul_assoc, Matrix.mul_assoc i.L (i.P0 i.s)]
  exact insert_proj _ _ _

omit [RateAPI] in
theorem unexp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b D : ℝ} {v : E} (h : ‖Real.exp (a*b) • v‖ ≤ D) :
    ‖v‖ ≤ D * Real.exp (-a*b) := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

open _root_.Filter

omit [RateAPI] in
theorem unweight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B w D : ℝ} {v : E} (hb : 1 ≤ B) (hw : 1 ≤ B * w)
    (h : ‖w • v‖ ≤ D) : ‖v‖ ≤ D * B := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (zero_le_one.trans hb)
  rw [norm_smul, Real.norm_of_nonneg hp.le] at h
  calc
    _ ≤ (B * w) * ‖v‖ := le_mul_of_one_le_left (norm_nonneg _) hw
    _ ≤ D * B := by
      rw [_root_.mul_assoc, mul_comm D]
      exact mul_le_mul_of_nonneg_left h (zero_le_one.trans hb)

theorem collect (R) :
    ∃ D, 1 ≤ D ∧ ∀ B, 1 ≤ B → ∀ x : Segment R,
      1 ≤ B * x.w x.s → 1 ≤ B * x.w x.t →
      ArcBounds (D * B^2) x.v x.z x.ξ x.s x.t := by
  apply (eventually_ge_atTop (1 : ℝ)).and _ |>.exists
  filter_upwards [eventually_ge_atTop (0 : ℝ),
      (small_ratio (univ : Set (Segment R))).eventually,
      (small_mid (R := R)).eventually,
      (small_L (R := R)).eventually,
      (small_damp0 (R := R)).eventually,
      (small_damp2 (R := R)).eventually,
      (small_c (R := R)).eventually,
      (small_x (R := R)).eventually]
    with D hD f m l d0 d2 c w
  intro B hb x hs ht
  rw [pow_two, ← _root_.mul_assoc]
  have h := le_mul_of_one_le_right hD hb
  have h' := le_mul_of_one_le_right (hD.trans h) hb
  have pos (y : Segment R) : y.ratio ≤ D * B * B :=
    (le_abs_self _).trans ((f y trivial).trans (h.trans h'))
  have ratio {a b : ℝ} (ha : 1 ≤ B * a) (hb : b ∈ Ioc 0 1) : 1 ≤ B * (a / b) := by
    rw [← mul_div_assoc]
    exact (one_le_div hb.1).mpr (hb.2.trans ha)
  exact {
    sharp := {
      left := x.null x.left
      right := x.null x.right
      flux_le := pos x
      flux_ge := pos (x.part x.right x.left)
      tri0 := x.tri0
      tri2 := x.tri2
      polar := x.polar
      diag := (m x trivial).trans (h.trans h')
      bound := fun hx => unweight hb hs (unweight hb ht (l x hx))
      damp0 := fun hx => unexp ((unweight hb (ratio ht (x.weight_mem _ x.left))
        (by rw [smul_comm]; exact d0 x hx)).trans h')
      damp2 := fun hx => unexp ((unweight hb (ratio hs (x.weight_mem _ x.right))
        (by rw [smul_comm]; exact d2 x hx)).trans h') }
    cw := fun hx => unexp ((c x (sub_nonneg.mpr hx)).trans (h.trans h'))
    xw := fun hx => unexp ((w x (sub_nonneg.mpr hx)).trans (h.trans h')) }

end Segment

theorem envelope {I : Set ℝ} {f : ℝ → ℝ} (hf : ∀ q ∈ I, 0 < f q) {B : ℝ} (hb : 1 ≤ B)
    (hm : ∀ p ∈ I, ∀ q ∈ I, f q ≤ B * Real.exp |q-p| * f p) :
    ∃ w : ℝ → ℝ, (∀ q ∈ I, w q ∈ Ioc 0 1) ∧ (∀ q ∈ I, 1 ≤ B * w q) ∧
      ∀ p ∈ I, ∀ q ∈ I, w q * f q ≤ Real.exp |q-p| * (w p * f p) := by
  let d (q : ℝ) (p : I) := Real.exp |q-p| * f p
  let h q := ⨅ p, d q p
  have bp := zero_lt_one.trans_le hb
  have test (q : ℝ) (p : I) : h q ≤ d q p := by
    refine ciInf_le ⟨0, ?_⟩ p
    rintro _ ⟨r, rfl⟩
    exact (mul_pos (Real.exp_pos _) (hf _ r.property)).le
  have lb (q) (hq : q ∈ I) : f q ≤ B * h q := by
    have : Nonempty I := ⟨⟨q, hq⟩⟩
    rw [← div_le_iff₀' bp]
    exact le_ciInf fun p => (div_le_iff₀' bp).mpr
      ((hm _ p.property q hq).trans_eq (_root_.mul_assoc ..))
  refine ⟨fun q => h q / f q, fun q hq => ⟨?_, ?_⟩, fun q hq => ?_, fun p hp q hq => ?_⟩
  · exact div_pos (pos_of_mul_pos_right ((hf q hq).trans_le (lb q hq)) bp.le) (hf q hq)
  · apply (div_le_one (hf q hq)).mpr
    simpa [d] using test q ⟨q, hq⟩
  · rw [← mul_div_assoc]
    exact (one_le_div (hf q hq)).mpr (lb q hq)
  · rw [div_mul_cancel₀ _ (hf q hq).ne', div_mul_cancel₀ _ (hf p hp).ne',
      ← div_le_iff₀' (Real.exp_pos _)]
    have : Nonempty I := ⟨⟨q, hq⟩⟩
    refine le_ciInf fun r => (div_le_iff₀' (Real.exp_pos _)).mpr ((test q r).trans ?_)
    unfold d
    rw [← _root_.mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_sub_le ..)) (hf _ r.property).le

/-- Like `TransportAPI.arc_bounds`, with polynomial loss in B. -/
public theorem arc_bounds_poly [RateAPI] {K} (hK : RayCompact K) :
    ∃ D, 1 ≤ D ∧ ∀ B : ℝ, 1 ≤ B → ∀ {v z e ξ s t},
      (∀ r ∈ uIcc s t, Arc v 0 z e ξ r ∧ (z r, e r) ∈ K) →
      MildFreq B s t (sp ∘ ξ) →
      ArcBounds (D * B ^ 2) v z ξ s t := by
  obtain ⟨D, hD, h⟩ := Segment.collect ⟨K, hK⟩
  refine ⟨D, hD, ?_⟩
  intro B hb v z e ξ s t ha hm
  obtain ⟨w, hw, hw', hw''⟩ := envelope (fun r hr => freq_pos (ha r hr).1.null) hb hm
  exact h B hb ⟨v, z, e, ξ, s, t, fun r hr => (ha r hr).1, fun r hr => (ha r hr).2, w, hw, hw''⟩
    (hw' _ left_mem_uIcc) (hw' _ right_mem_uIcc)

public theorem makeTransportAPI [RateAPI] : TransportAPI where
  arc_bounds {K} hK B := by
    obtain ⟨D, hD, h⟩ := arc_bounds_poly hK
    have hb : 1 ≤ max B 1 := le_max_right ..
    refine ⟨D * max B 1 ^ 2, one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hb), ?_⟩
    intro v z e ξ s t ha hm
    exact h _ hb ha fun p hp q hq => (hm p hp q hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.exp_pos _).le) (freq_pos (ha p hp).1.null).le)

end Transport
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.Transport.makeTransportAPI

/-!
## The gate

The gate uses a different normalization of the principal coefficient
and a different chart in the metric fibers. We show conjugacy of the
generators and deduce the Lyapunov hypothesis for a Hamilton orbit.

More precisely, for no frequency weight, put

* F = L = Dφ (chart-to-metric fiber change),
  respectively F = id (no fiber change needed on the constraint);
* c = factor relating principal coefficients (gate/chart).

Then multiplying by √c • F conjugates the transport equations. At the
station the `TransportAPI` bound gives fade at rate −1, so the frequency
weight can be paid if it costs rate < 1.
-/

section
open SmoothBranching SmoothBranching.EAlg
namespace Hinge

open _root_.Matrix SmoothBranching.WJ _root_.Set SmoothBranching.Micro _root_.Filter
open SmoothBranching.Gate hiding Jet1
open SmoothBranching.Gate.Einstein hiding Param rhs
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "Z" => (Param × Jet1 G)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodic_bound {F : Type} [NormedAddCommGroup F] {f : ℝ → F} {P : ℝ}
    (hP : 0 < P) (per : Function.Periodic f P) (hf : Continuous f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, ‖f t‖ ≤ c := by
  have hc : IsCompact (range f) := (per.image_Icc hP 0) ▸ isCompact_Icc.image hf
  obtain ⟨c, hc⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  exact ⟨c, (norm_nonneg _).trans (hc _ (mem_range_self 0)), fun t => hc _ (mem_range_self t)⟩

variable {n : ℕ}

theorem shifted {A : ℝ → Mat n n} {v : ℝ → V n} {a : ℝ}
    (hc : Continuous A) (hv : ∀ t, HasDerivAt v (A t *ᵥ v t + a • v t) t)
    (s T : ℝ) :
    v (s+T) = Real.exp ((a-1)*T) •
      (Real.exp T • ampAlong A s (s+T)) *ᵥ v s := by
  let y (t) := Real.exp (-a*(t-s)) • v t
  have dy (t) : HasDerivAt y (A t *ᵥ y t) t := by
    refine (((((hasDerivAt_id' t).sub_const s).const_mul _).exp).smul (hv t)).congr_deriv ?_
    rw [mul_one, mul_smul, smul_add, neg_smul, smul_neg, mulVec_smul]
    abel
  have e := ampAlong_mulVec isPreconnected_univ hc.continuousOn
    (fun t _ => (dy t).hasDerivWithinAt) (mem_univ s) (mem_univ (s+T))
  unfold y at e
  rw [sub_self, mul_zero, Real.exp_zero, one_smul, add_sub_cancel_left] at e
  rw [smul_mulVec, e, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

theorem fades {P a D : ℝ} {A : ℝ → Mat n n} {B : ℝ → E → E}
    (hP : 0 < P) (ha : a < 1) (hp : 0 ≤ D)
    (hc : Continuous A)
    (hd : ∀ s t, s ≤ t → ‖Real.exp (t-s) • ampAlong A s t‖ ≤ D)
    (J : ℝ → V n →L[ℝ] E) (pj : Function.Periodic J P)
    (hi : ∀ t, Function.Bijective (J t))
    (dj : Differentiable ℝ J)
    (e : ∀ t k, B t (J t k) = deriv J t k + J t (A t *ᵥ k + a • k)) :
    Fades B := by
  let K (t) := (J t).inverse
  have ii (t) : (J t).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (J t).toLinearMap (hi t)).toContinuousLinearEquiv, rfl⟩
  have dk : Differentiable ℝ K := fun t =>
    ((ii t).contDiffAt_map_inverse.differentiableAt one_ne_zero).comp t (dj t)
  obtain ⟨c, nc, cj⟩ := periodic_bound hP pj dj.continuous
  obtain ⟨d, nd, ck⟩ :=
    periodic_bound (f := K) hP (pj.comp ContinuousLinearMap.inverse) dk.continuous
  have he : Tendsto (fun T => Real.exp ((a-1)*T) * (c*n*D*d)) atTop (𝓝 0) :=
    by simpa only [zero_mul, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr ha))).mul_const (c*n*D*d)
  obtain ⟨T, hT, ht⟩ :=
    ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨T, hT, _, ht, fun u hu s => ?_⟩
  let v (t) := K t (u t)
  have vu (t) : J t (v t) = u t := (ii t).self_apply_inverse _
  have dv (t) : HasDerivAt v (A t *ᵥ v t + a • v t) t := by
    have h : DifferentiableAt ℝ v t := (dk t).clm_apply (hu t).differentiableAt
    refine h.hasDerivAt.congr_deriv ((hi t).1 (add_left_cancel (a := deriv J t (v t)) ?_))
    have l := (dj t).hasDerivAt.clm_apply h.hasDerivAt
    rw [funext vu] at l
    rw [← e, vu]
    exact l.unique (hu t)
  rw [← vu (s+T)]
  apply ((J _).le_of_opNorm_le (cj _) _).trans
  rw [shifted hc dv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) (Real.exp_pos _).le) nc).trans
  have b := hd s (s+T) (le_add_of_nonneg_right hT.le)
  rw [add_sub_cancel_left] at b
  have l : ‖v s‖ ≤ d * ‖u s‖ := (K s).le_of_opNorm_le (ck s) _
  calc
    _ ≤ c * (Real.exp ((a-1)*T) * ((n:ℝ)*D*(d*‖u s‖))) := by gcongr
    _ = _ := by ring

end

/-! ### Change of fiber variable and of scalar principal coefficient -/

def φ (u : G) := Einstein.pack (decode u)
def L := fderiv ℝ φ
def H := fderiv ℝ L
def d (u : G) := Real.exp (2 * size u)
def c (u : G) := den u / d u
def W (u : G) := √(c u)
def seat := Einstein.pack.comp EAlg.mat

theorem seat_mat (m) : seat (ten m) = Einstein.pack m := by
  change Einstein.pack (EAlg.mat (ten m)) = _
  rw [mat_ten]
  exact pack_full (Einstein.pack m)

theorem full_seat (u) : full (seat u) = EAlg.mat u := full_pack (isSymm_mat u)

theorem seat_bij : Function.Bijective seat := by
  have hi (u) : ten (full (seat u)) = u := by rw [full_seat, ten_mat]
  exact ⟨Function.LeftInverse.injective (g := ten ∘ full) hi,
    fun m => ⟨ten (full m), by rw [seat_mat, pack_full]⟩⟩

theorem dpos (u) : 0 < d u := Real.exp_pos _

theorem cpos {u} (h : Good u) : 0 < c u := div_pos h.den_pos (dpos _)

theorem cd_mul (u) : c u * d u = den u := div_mul_cancel₀ _ (dpos _).ne'

theorem wpos {u} (h : Good u) : 0 < W u := Real.sqrt_pos.mpr (cpos h)

theorem full_φ (u) : full (φ u) = decode u := full_pack (decode_sym _)

theorem cd (u) : ContDiffAt ℝ 2 φ u :=
  Einstein.pack.contDiff.contDiffAt.comp u (decode_cd contDiffAt_id)

theorem L_eq (u k) : L u k = d u • seat (lift u *ᵥ k) := by
  change fderiv ℝ (Einstein.pack ∘ decode) u k = _
  rw [fderiv_comp u Einstein.pack.differentiableAt
    (show DifferentiableAt ℝ decode u from (decode_cd contDiffAt_id).differentiableAt one_ne_zero),
    Einstein.pack.fderiv, ContinuousLinearMap.comp_apply, fderiv_decode, map_smul]
  rfl

theorem smul_bij {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (h : a ≠ 0) : Function.Bijective (fun x : E => a • x) :=
  ⟨smul_right_injective E h, fun x => ⟨_, smul_inv_smul₀ h x⟩⟩

theorem L_bij (u) (hu : Good u) : Function.Bijective (L u) := by
  rw [funext (L_eq u)]
  refine (smul_bij (dpos u).ne').comp (seat_bij.comp (f := (lift u).mulVec) ?_)
  have h := isUnit_iff_ne_zero.mpr (lift_det hu)
  refine ⟨mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr h),
    fun k => ⟨(lift u)⁻¹ *ᵥ k, ?_⟩⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

theorem DL (u) : DifferentiableAt ℝ L u :=
  ((cd u).fderiv_right (by decide)).differentiableAt one_ne_zero

theorem φ_eq (u) : φ u = d u • seat (body u) :=
  map_smul Einstein.pack _ _

theorem H_eq (u v w) : H u v w =
    (d u * (2 * size v)) • seat (dBody u w + (2 * size w) • body u)
    + d u • seat (ddBody u v w + (2 * size w) • dBody u v) := by
  have p := Varies.line u v
  have l := (p.map (DL u)).apply_const w
  have s := (p.clm sizeL).const_mul 2
  have sd : Varies (fun t => d (u + t • v)) (d u) (d u * (2 * size v)) :=
    (s.map' (Real.hasDerivAt_exp _).hasFDerivAt).change_deriv (mul_comm _ _)
  have b := ((p.map' (dBody_deriv _)).apply_const w).add
    ((p.map' (body_deriv _)).const_smul (2 * size w))
  simp only [L_eq, lift_mulVec] at l
  exact l.unique (sd.smul (b.clm seat))

theorem H_comm (u v w) : H u v w = H u w v := by
  simp only [H_eq, map_add, map_smul]
  rw [ddBody_symm u v w]
  module

def a (u : G) := invMetric (φ u)

theorem a_eq (u) : a u = (d u)⁻¹ • invG u := by
  rw [a, invMetric, full_φ, decode, mat_inv_real_smul]
  rfl

theorem a_psym {u} (h : Good u) : a u = c u • psym u := by
  rw [psym, c, div_eq_inv_mul, mul_smul, smul_inv_smul₀ h.den_pos.ne', a_eq]

theorem det {u} (h : Good u) : (full (φ u)).det ≠ 0 := by
  rw [full_φ]
  exact ((sliced_decode u).mpr h).det_ne

def slide (z : Z) : Sample :=
  ((z.1.1, 0, z.1.2.1), φ z.2.1, fun i => L z.2.1 (z.2.2 i))

section

variable (z : Z)
local notation "u" => Prod.fst (Prod.snd z)
local notation "du" => Prod.snd (Prod.snd z)

theorem full_slide : full (slide z).2.1 = d u • m0 z := full_φ _

theorem first_eq : Einstein.first (slide z) = d u • m1 z := by
  funext i
  rw [Einstein.first, full_slide, Pi.smul_apply, m1, state_snd, map_add, map_smul]
  simp only [slide, L_eq, map_smul, full_seat]
  rw [smul_add, smul_comm (d u) ((z.1.2.1.1) i)]
  rfl

theorem constraint_eq : constraint (slide z) = C z := by
  rw [constraint, full_slide, first_eq, PDE.Ein.gauge_smul (dpos _)]
  rfl

theorem second_eq (i j) :
    Einstein.pack (second (slide z) i j) =
      d u • seat (corr z i j) - H u (du i) (du j) := by
  simp only [second, map_add, map_smul, pack_full, slide, L_eq, φ_eq, lift_mulVec,
    corr, H_eq, state, rho]
  module

def bend := ∑ i, ∑ j, a u i j • H u (du i) (du j)

theorem box_second :
    Einstein.pack (∑ i, ∑ j, a u i j • second (slide z) i j) =
      seat (boxJet (invG u) (corr z)) - bend z := by
  simp only [boxJet, bend, map_sum, map_smul, second_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub, smul_smul, a_eq, Matrix.smul_apply, smul_eq_mul, mul_right_comm,
    inv_mul_cancel₀ (dpos _).ne', one_mul]

def source := PDE.Ein.P z.1.1.1 z.1.1.2 (m0 z) (m1 z)

theorem shape (h : Good u) (zero : z.1.2.2 = 0) :
    den u • (lift u *ᵥ form.rhs z) =
      ten (source z) - boxJet (invG u) (corr z) := by
  apply mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (dewitt_det h.det_ne)))
  rw [mulVec_smul, mulVec_mulVec, ← smul_mulVec, ← normE, form_rhs,
    mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.normE_det), one_mulVec]
  simp only [src, source, pot, zero, Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero,
    zero_smul, map_zero, sub_zero]

theorem rhs (h : Good u) (zero : z.1.2.2 = 0) :
    Einstein.rhs (slide z) = c u • L u (form.rhs z) + bend z := by
  rw [L_eq, smul_smul, cd_mul, ← map_smul, shape z h zero, map_sub, seat_mat]
  rw [Einstein.rhs, full_slide, first_eq, PDE.Ein.P_smul (dpos _), map_sub]
  change Einstein.pack (source z) - Einstein.pack (∑ i, ∑ j, a u i j • second (slide z) i j)
    - (2 * (0:ℝ)) • (slide z).2.1 = _
  rw [box_second, mul_zero, zero_smul, sub_zero, sub_sub_eq_add_sub, add_sub_right_comm]

/-! ### Drift (one derivative in the field-derivative variable) -/

def q (ξ : X) := (psym u *ᵥ ξ) 0

theorem pull_dir {ξ} (n : RayNull u ξ) :
    psym u *ᵥ ξ = q z ξ • rayVel (body u) ξ := by
  rw [q, psym_mulVec, Pi.smul_apply, smul_eq_mul, mul_smul, rayVel,
    smul_inv_smul₀ n.q]

theorem a_sym : (a u).IsSymm :=
  (full_symm (φ u)).inv

theorem bend_pull {ξ} (n : RayNull u ξ) (k) :
    ∑ i, ∑ j, a u i j • H u (du i) (ξ j • k) =
      (c u * q z ξ) • H u (rayDU z ξ) k := by
  have hk : a u *ᵥ ξ = (c u * q z ξ) • rayVel (body u) ξ := by
    rw [a_psym n.good, smul_mulVec, pull_dir z n, smul_smul]
  rw [H_comm _ _ k, rayDU, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrFun hk i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  simp only [map_smul, smul_smul, ← Finset.sum_smul, e]
  rw [H_comm]

def setDu (f : Ix → G) : Z := (z.1, u, f)

theorem bend_var {ξ} (n : RayNull u ξ) (k) {f}
    (h : Varies f du (fun i => ξ i • k)) :
    Varies (fun t => bend (setDu z (f t))) (bend z)
      (c u • (2 * q z ξ) • H u (rayDU z ξ) k) := by
  have b := Varies.sum fun i => Varies.sum fun j =>
    (((h.apply i).clm (H u)).clm_apply (h.apply j)).const_smul (a u i j)
  refine b.change_deriv ?_
  have e (i j) :
      a u i j • H u (ξ i • k) (du j) =
        a u j i • H u (du j) (ξ i • k) := by rw [H_comm, (a_sym z).apply]
  simp only [smul_add, Finset.sum_add_distrib, e]
  rw [Finset.sum_comm, bend_pull z n]
  module

theorem drift_metric [NFAPI] {ξ} (n : RayNull u ξ) (zero : z.1.2.2 = 0) (k) :
    metricDrift (slide z) (pureJet ξ (L u k)) =
      c u • (L u (fderiv ℝ form.rhs z (0, pureJet ξ k)) +
        (2 * q z ξ) • H u (rayDU z ξ) k) := by
  let f (t : ℝ) := du + t • fun i => ξ i • k
  have hf : Varies f du (fun i => ξ i • k) := Varies.line ..
  have hg : Varies (fun t => slide (setDu z (f t))) (slide z) (0, pureJet ξ (L u k)) := by
    unfold slide setDu pureJet
    dsimp only
    refine Varies.prodMk (Varies.const _) (Varies.prodMk (Varies.const _) (Varies.pi fun i => ?_))
    exact ((hf.apply i).clm (L u)).change_deriv (map_smul ..)
  have hz : Varies (fun t => setDu z (f t)) z (0, pureJet ξ k) :=
    (Varies.const z.1).prodMk ((Varies.const u).prodMk hf)
  have dz : DifferentiableAt ℝ form.rhs z :=
    (form_rhs_cd contDiffAt_id n.good).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ Einstein.rhs (slide z) :=
    (NFAPI.rhs_cd (z := slide z) (det n.good)).differentiableAt (by decide)
  have p := (((hz.map dz).clm (L u)).const_smul (c u)).add (bend_var z n k hf)
  rw [smul_add]
  change fderiv ℝ Einstein.rhs (slide z) (0, pureJet ξ (L u k)) = _
  exact (hg.map dg).unique (p.congr (.of_forall fun t => (rhs (setDu z (f t)) n.good zero).symm))

end

open SmoothBranching.PDE.Ein in
theorem Q_scale {r : ℝ} (hr : 0 < r) (s ds g dg dc) :
    Q s ds (r • g) (r • dg) ((0, dc), 0) = r⁻¹ • Q s ds g dg ((0, dc), 0) := by
  have e : dFeed s ds (r • g) (r • dg) 0 dc = dFeed s ds g dg 0 dc := by
    funext i
    simp only [dFeed, Pi.zero_apply, zero_smul, feed_smul hr]
  have f (A) : gaugePrincipal (r • g) A = r⁻¹ • gaugePrincipal g A := by
    rw [← gaugePrincipal_smul hr g A, (gaugePrincipal_linear _).map_smul, inv_smul_smul₀ hr.ne']
  simp only [Q_apply, Qfun, e, f, gamma_smul hr, contractGamma_smul hr]
  rw [ricExpr, ricExpr, feed_smul hr, mulVec_smul, ← smul_add, smul_comm]

/-! ### Generator conjugacy for both systems -/

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bridge (B : Sample → Jet1 E →L[ℝ] E) (A : Z → X → Mat n n) (F : G → V n →L[ℝ] E) :
    Prop where
  regular : ∀ u, DifferentiableAt ℝ F u
  bij : ∀ u, Good u → Function.Bijective (F u)
  drift (z : Z) {ξ} : RayNull z.2.1 ξ → z.1.2.2 = 0 → ∀ k, let v := z.2.1
    B (slide z) (pureJet ξ (F v k)) =
      c v • (F v ((2 * q z ξ) • (A z ξ *ᵥ k) - (rayDiv z ⬝ᵥ ξ) • k) +
        (2 * q z ξ) • fderiv ℝ F v (rayDU z ξ) k)

theorem rate {I : Type} [Fintype I] [DecidableEq I] (z : Z) {ξ} (h : RayNull z.2.1 ξ)
    (b : Ix → Matrix I I ℝ) (k) :
    (2 * q z ξ) • (LC.rate (psym z.2.1) (rayDiv z) b ξ *ᵥ k) - (rayDiv z ⬝ᵥ ξ) • k =
      -∑ i, b i *ᵥ (ξ i • k) := by
  rw [q, LC.rate, smul_mulVec, smul_inv_smul₀ (mul_ne_zero two_ne_zero h.time),
    sub_mulVec, smul_mulVec, one_mulVec, sub_sub_cancel_left, sum_mulVec]
  simp only [smul_mulVec, mulVec_smul]

theorem bridge_m [NFAPI] : Bridge metricDrift rayGen L where
  regular := DL
  bij := L_bij
  drift z ξ h e k := by
    dsimp only
    rw [drift_metric z h e, rayGen, rate z h, Form.linB_contract, neg_neg]
    rfl

theorem bridge_c : Bridge constraintDrift rayGenCW (fun _ => ContinuousLinearMap.id ℝ X) where
  regular _ := differentiableAt_const _
  bij _ _ := Function.bijective_id
  drift z ξ h _ k := by
    have e := cw_lower z (pureJet ξ k)
    simp only [pureJet, LC.lower, mulVec_zero, add_zero, cLower] at e
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, smul_zero, add_zero,
      ContinuousLinearMap.id_apply]
    rw [rayGenCW, rate z h, e, neg_smul, neg_neg, c, div_eq_inv_mul, mul_smul,
      smul_inv_smul₀ h.good.den_pos.ne']
    change Qnormalized (slide z) (pureJet ξ k, 0) = _
    rw [Qnormalized, full_slide, first_eq, pureJet, Q_scale (dpos _)]
    rfl

theorem dc {u} (h : Good u) : DifferentiableAt ℝ c u :=
  ((den_cd contDiffAt_id h).div ((contDiffAt_const.mul
    (size_cd contDiffAt_id)).exp) (dpos _).ne').differentiableAt one_ne_zero

theorem dW {u} (h : Good u) : DifferentiableAt ℝ W u :=
  (dc h).sqrt (cpos h).ne'

def da (z : Z) (i : Ix) :=
  fderiv ℝ invMetric (φ z.2.1) (L z.2.1 (z.2.2 i))

theorem dC_eq {u} (h : Good u) (v) :
    fderiv ℝ c u v = 2 * W u * fderiv ℝ W u v := by
  have l := Varies.line u v
  have w := l.map (dW h)
  have p := w.smul w
  refine (l.map (dc h)).unique ((p.congr ?_).change_deriv ?_)
  · filter_upwards [l.tendsto.eventually (isOpen_good.eventually_mem h)] with t ht
    rw [smul_eq_mul, ← sq, W, Real.sq_sqrt (cpos ht).le]
  · simp only [smul_eq_mul]
    ring

section

variable [NFAPI] (z : Z)
local notation "u" => Prod.fst (Prod.snd z)

theorem da_eq (h : Good u) (i) :
    da z i = fderiv ℝ c u (z.2.2 i) • psym u + c u • rayDA z i := by
  have l := Varies.line u (z.2.2 i)
  have p := (l.map ((cd _).differentiableAt (by decide))).map
    ((NFAPI.invMetric_cd (det h)).differentiableAt (by decide))
  have ps : DifferentiableAt ℝ psym u :=
    (psym_cd contDiffAt_id h).differentiableAt one_ne_zero
  exact p.unique (((l.map (dc h)).smul (l.map ps)).congr
    ((l.tendsto.eventually (isOpen_good.eventually_mem h)).mono fun _ ht => (a_psym ht).symm))

theorem div_eq {ξ} (h : RayNull u ξ) :
    ∑ i, (da z i *ᵥ ξ) i =
      q z ξ * fderiv ℝ c u (rayDU z ξ) + c u * (rayDiv z ⬝ᵥ ξ) := by
  have r : rayDiv z ⬝ᵥ ξ = ∑ i, (rayDA z i *ᵥ ξ) i := by
    simp only [rayDiv, mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [da_eq z h.good, add_mulVec, smul_mulVec, pull_dir z h, Pi.add_apply, Pi.smul_apply,
    r, rayDU, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end

variable {B : Sample → Jet1 E →L[ℝ] E} {A : Z → X → Mat n n} {F : G → V n →L[ℝ] E}

def jac (F : G → V n →L[ℝ] E) (u) := W u • F u

theorem jet_smul (ξ) (w : ℝ) (k : E) : pureJet ξ (w • k) = w • pureJet ξ k :=
  Prod.ext (smul_zero _).symm (funext fun _ => smul_comm ..)

namespace Bridge

variable (b : Bridge B A F)
include b

theorem jac_bij {u} (h : Good u) : Function.Bijective (jac F u) :=
  (smul_bij (wpos h).ne').comp (b.bij u h)

theorem diff {u} (h : Good u) : DifferentiableAt ℝ (jac F) u :=
  (dW h).smul (b.regular _)

theorem deriv_eq {u} (h : Good u) (v) :
    fderiv ℝ (jac F) u v = fderiv ℝ W u v • F u + W u • fderiv ℝ F u v :=
  let l := Varies.line u v
  (l.map (b.diff h)).unique ((l.map (dW h)).smul (l.map (b.regular _)))

variable [NFAPI] (z : Z)
local notation "u" => Prod.fst (Prod.snd z)

theorem gen_eq {ξ} (h : RayNull u ξ) (e : z.1.2.2 = 0) (r ℓ k) :
    gen (mkCoeff B (slide z)) ξ r ℓ (jac F u k) =
      fderiv ℝ (jac F) u (rayDU z ξ) k + jac F u (A z ξ *ᵥ k + (-(ℓ * r)) • k) := by
  have qt : (a u *ᵥ ξ) 0 = c u * q z ξ := by rw [a_psym h.good, smul_mulVec]; rfl
  change gen (a u, da z, B (slide z)) ξ r ℓ _ = _
  simp only [gen, qt]
  rw [map_add, map_smul, neg_smul, ← add_assoc, ← sub_eq_add_neg]
  congr 1
  have ne : 2 * (c u * q z ξ) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (cpos h.good).ne' h.time)
  rw [inv_smul_eq_iff₀ ne, b.deriv_eq h.good, div_eq z h, dC_eq h.good]
  simp only [jac, _root_.add_apply, _root_.smul_apply]
  rw [jet_smul, map_smul, b.drift z h e, map_sub, map_smul, map_smul]
  rw [show c u = W u ^ 2 from (Real.sq_sqrt (cpos h.good).le).symm]
  module

end Bridge

/-! ### Periodic Hamilton orbit of the station -/

/-- Also usable with period zero for nonperiodic orbits (pointwise identities). -/
structure Orbit where
  P : ℝ
  g : X → M
  S : X → PDE.Ein.Settings
  e : X → Energies
  γ : ℝ → X
  ξ : ℝ → X
  r : ℝ
  mild : |r| ≤ 1
  pg : Function.Periodic g (tx P 0)
  pS : Function.Periodic S (tx P 0)
  pe : Function.Periodic e (tx P 0)
  reg : ∀ t, let x := γ t
    ContDiffAt ℝ 2 g x ∧ (∀ᶠ y in 𝓝 x, Sliced (g y)) ∧
      ContDiffAt ℝ 1 S x ∧ ContDiffAt ℝ 1 e x ∧
      Damped (S x) (ten (g x))
        (constraint (SmoothBranching.Gate.Auxiliary.stationSample g S x)) (j1 e x)
  ham : Gate.Hamilton P (fun x => (g x)⁻¹) (grad fun x => (g x)⁻¹) γ ξ r

namespace Orbit

variable (o : Orbit)

def p (x : X) : Param := (j1 o.S x, ((tx 2 0, 0), 0))
def U := encode ∘ o.g

def z (t) := (o.p (o.γ t), j1 o.U (o.γ t))
def je (t) := j1 o.e (o.γ t)
def st := SmoothBranching.Gate.Auxiliary.stationSample o.g o.S

theorem slice (t) : Sliced (o.g (o.γ t)) :=
  (o.reg t).2.1.self_of_nhds

theorem per_j {r : X} {f : X → E} (h : Function.Periodic f r) :
    Function.Periodic (j1 f) r := by
  intro x
  refine Prod.ext (h x) (funext fun i => ?_)
  change fderiv ℝ f (x+r) _ = fderiv ℝ f x _
  rw [← fderiv_comp_add_right, funext h]

theorem pu : Function.Periodic o.U (tx o.P 0) := o.pg.comp _

theorem pz : Function.Periodic o.z o.P := by
  intro t
  simp only [z, p, o.ham.shift, per_j o.pS _, per_j o.pu _]

theorem pje : Function.Periodic o.je o.P := by
  intro t
  rw [je, je, o.ham.shift, per_j o.pe]

variable (t : ℝ)
local notation "x" => γ o t
local notation "u" => Prod.fst (Prod.snd (z o t))

theorem good : Good u := good_encode (o.slice t)

theorem u_cd : ContDiffAt ℝ 1 o.U x :=
  encode_cd ((o.reg t).1.of_le (by decide)) (o.slice t)

theorem slope : grad SmoothBranching.Gate.Auxiliary.stationScale = fun _ => tx 2 0 := by
  let f := (2:ℝ) • (ContinuousLinearMap.proj 0 : X →L[ℝ] ℝ)
  funext y i
  change fderiv ℝ f y (Pi.single i 1) = _
  rw [f.fderiv]
  change 2 * (Pi.single i 1 : X) 0 = _
  cases i using Fin.cases <;> simp

theorem du : DifferentiableAt ℝ o.U x := (o.u_cd t).differentiableAt one_ne_zero

theorem dφ : DifferentiableAt ℝ φ (o.U x) :=
  (cd _).differentiableAt (by decide)

theorem st_eq : o.st x = slide (o.z t) := by
  have h : Einstein.pack ∘ o.g =ᶠ[𝓝 x] φ ∘ o.U :=
    (o.reg t).2.1.mono fun _ hy => congrArg Einstein.pack (decode_encode_sliced hy).symm
  refine Prod.ext ?_ (Prod.ext h.eq_of_nhds (funext fun i =>
    h.pd_eq.trans (pd_comp (o.dφ t) (o.du t))))
  change Einstein.params _ _ _ _ = _
  rw [Einstein.params, slope, grad_const]
  rfl

theorem damp : rayDamped (o.z t) (o.je t) := by
  have h := (o.reg t).2.2.2.2
  rw [← st, st_eq, constraint_eq] at h
  change Damped _ (body (encode (o.g x))) _ _
  have e : body (encode (o.g x)) = (d (encode (o.g x)))⁻¹ • ten (o.g x) := by
    have f := congrArg ten (decode_encode_sliced (o.slice t))
    rw [decode, map_smul, ten_mat] at f
    rw [← f]
    exact (inv_smul_smul₀ (dpos _).ne' _).symm
  rw [e]
  exact h.smul (inv_pos.mpr (dpos _))

def ig (y : X) := (o.g y)⁻¹

theorem ig_germ : o.ig =ᶠ[𝓝 x] invMetric ∘ (φ ∘ o.U) :=
  (o.reg t).2.1.mono fun y hy => by
    change (o.g y)⁻¹ = (full (φ (encode (o.g y))))⁻¹
    rw [full_φ, decode_encode_sliced hy]

theorem ig_eq : o.ig x = a u := (o.ig_germ t).eq_of_nhds

theorem ig_psym : (o.g x)⁻¹ = c u • psym u :=
  (o.ig_eq t).trans (a_psym (o.good t))

theorem null : RayNull u (o.ξ t) := by
  refine ⟨o.good t, ?_, (bil_psym_zero (o.good t)).mp ?_⟩
  · intro hn
    have h := o.ham.future t
    rw [hn, mulVec_zero] at h
    exact lt_irrefl _ h
  · have h := o.ham.null t
    rw [ig_psym, smul_bil] at h
    exact (mul_eq_zero.mp h).resolve_left (cpos (o.good t)).ne'

theorem velocity : HasDerivAt o.γ (rayVel (body u) (o.ξ t)) t := by
  refine ((o.ham.smooth.differentiable one_ne_zero t).hasDerivAt.congr_deriv
    (smul_right_injective X (o.ham.future t).ne' ?_))
  dsimp only
  rw [← o.ham.velocity, ig_psym, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_smul]
  conv => lhs; rw [pull_dir _ (o.null t)]
  rfl

variable [NFAPI]

theorem dig : grad (fun y => (o.g y)⁻¹) x = da (o.z t) := by
  have d : DifferentiableAt ℝ invMetric ((φ ∘ o.U) x) :=
    (NFAPI.invMetric_cd (det (o.good t))).differentiableAt (by decide)
  funext i
  change pd i o.ig x = _
  rw [(o.ig_germ t).pd_eq, pd_comp d ((o.dφ t).comp _ (o.du t)),
    pd_comp (o.dφ t) (o.du t)]
  rfl

theorem momentum : HasDerivAt o.ξ (rayDK (o.z t) (o.ξ t) + o.r • o.ξ t) t := by
  refine (o.ham.smooth_k.differentiable one_ne_zero t).hasDerivAt.congr_deriv ?_
  funext i
  rw [o.ham.ham, ig_psym, dig, da_eq _ (o.good t), add_bil, smul_bil, smul_bil,
    (o.null t).psym_null, mul_zero, zero_add, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_left_comm (2:ℝ), ← mul_neg, mul_div_mul_left _ _ (cpos (o.good t)).ne']
  rfl

theorem arc : Arc (-1) o.r o.z o.je o.ξ t :=
  arc_of_jet (o.u_cd t)
    (((j1_cd (o.reg t).2.2.1 (m := 0) (by decide)).continuousAt).prodMk
      continuousAt_const : ContinuousAt o.p x)
    (o.reg t).2.2.2.1 (o.null t) (by norm_num [p]) (o.velocity t) (o.momentum t)

omit [NFAPI] in
theorem slide_cont (w : Z) : ContinuousAt slide w := by
  have f : ContinuousAt (fun v : Z => v.2.1) w := continuousAt_snd.fst
  exact (continuousAt_fst.fst.prodMk (continuousAt_const.prodMk continuousAt_fst.snd.fst)).prodMk
    (((cd _).continuousAt.comp f).prodMk
      (continuousAt_pi.mpr fun i => ((DL _).continuousAt.comp f).clm_apply
        ((continuousAt_pi.mp continuousAt_snd.snd) i)))

theorem cont_st : ContinuousAt (o.st ∘ o.γ) t := by
  have e : o.st ∘ o.γ = slide ∘ o.z := funext o.st_eq
  rw [e]
  exact (slide_cont _).comp (o.arc t).cont

omit [NFAPI] in
theorem ham_congr {P g f dg df γ ξ r}
    (h : Gate.Hamilton P g dg γ ξ r)
    (hf : ∀ s, f (γ s) = g (γ s))
    (hd : ∀ s, df (γ s) = dg (γ s)) :
    Gate.Hamilton P f df γ ξ r where
  smooth := h.smooth
  smooth_k := h.smooth_k
  shift := h.shift
  periodic_k := h.periodic_k
  time := h.time
  null _ := by rw [hf]; exact h.null _
  future _ := by rw [hf]; exact h.future _
  velocity _ := by rw [hf]; exact h.velocity _
  ham _ _ := by rw [hf, hd]; exact h.ham _ _

variable [StressAPI] (hP : 0 < o.P)
include hP

theorem damping [FiniteDimensional ℝ E] (b : Bridge B A F)
    (hB : ∀ w, (full w.2.1).det ≠ 0 → ContDiffAt ℝ ∞ B w)
    (hc : ∀ s, ContinuousAt (fun s => A (o.z s) (o.ξ s)) s)
    {D : ℝ} (hp : 0 ≤ D)
    (hd : ∀ s t, s ≤ t → ‖Real.exp (t-s) • rayAmp A o.z o.ξ s t‖ ≤ D)
    {j : ℕ} (ha : -(((j:ℝ)+1/2) * o.r) < 1) :
    Damping o.P (mkCoeff B ∘ o.st) o.γ o.ξ o.r j := by
  apply damping_of_fades hP
  · refine continuous_iff_continuousAt.mpr fun s => ?_
    have hn : (full (o.st (o.γ s)).2.1).det ≠ 0 := by
      rw [st_eq]
      exact det (o.good s)
    exact (cd_mkCoeff hn (hB _ hn)).continuousAt.comp (f := o.st ∘ o.γ) (o.cont_st s)
  · intro s
    simp only [Function.comp_apply, st_eq, o.pz s]
  · apply ham_congr o.ham <;> intro s <;> simp only [Function.comp_apply, st_eq]
    · exact (o.ig_eq s).symm
    · exact (o.dig s).symm
  · let jaco (s) := jac F (o.z s).2.1
    have dj (s) : HasDerivAt jaco
        (fderiv ℝ (jac F) (o.z s).2.1 (rayDU (o.z s) (o.ξ s))) s :=
      (b.diff (o.good s)).hasFDerivAt.comp_hasDerivAt s (f := fun r => (o.z r).2.1) (o.arc s).du
    refine fades hP ha hp (continuous_iff_continuousAt.mpr hc) hd jaco
      (fun s => by simp only [jaco, o.pz s]) (fun s => b.jac_bij (o.good s))
      (fun s => (dj s).differentiableAt) (fun s k => ?_)
    rw [Function.comp_apply, st_eq, (dj s).deriv]
    exact b.gen_eq _ (o.null s) rfl ..

theorem both [TransportAPI] {j : ℕ} (ha : -(((j:ℝ)+1/2) * o.r) < 1) :
    Damping o.P (metricCoeff ∘ o.st) o.γ o.ξ o.r j ∧
    Damping o.P (constraintCoeff ∘ o.st) o.γ o.ξ o.r j := by
  obtain ⟨D, hD, bound⟩ := arc_bounds_periodic hP o.mild o.pz o.pje
    o.ham.periodic_k (fun t => o.arc t) o.damp
  have hp : 0 ≤ D := zero_le_one.trans hD
  constructor
  · refine o.damping hP bridge_m (fun _ => cd_metricDrift)
      (fun s => (o.arc s).gen_cont) hp (fun s t h => ?_) ha
    simpa only [neg_neg, one_mul] using (bound s t).sharp.bound (sub_nonneg.mpr h)
  · refine o.damping hP bridge_c (fun _ => cd_constraintDrift)
      (fun s => (o.arc s).genCW_cont) hp (fun s t h => ?_) ha
    have l := (bound s t).cw h
    rw [neg_neg, one_mul] at l
    exact l.trans (mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr h))))

end Orbit

public theorem makeGateDampedAPI [NFAPI] [StressAPI] [TransportAPI] : GateDampedAPI where
  gate_damped {P g S e γ χ m} hp hc hm pg pS pe hr := by
    dsimp only [SmoothBranching.Gate.Auxiliary.Damped]
    intro ξ ham j hj
    let o : Orbit := ⟨P, g, S, e, γ, ξ, -χ, by rwa [abs_neg], pg, pS, pe, hr, ham⟩
    refine o.both hp ?_
    change -(_ * -χ) < 1
    rw [mul_neg, neg_neg]
    rcases le_total 0 χ with h|h
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ h) hm
      gcongr
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) zero_lt_one

end Hinge
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.Hinge.makeGateDampedAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
