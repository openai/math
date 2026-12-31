module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chamber.Material.SpatialSmoothing
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff

namespace StableCascade.Chamber.Material

/-!
## The square substitution

For material estimates, we grade a time derivative as two spatial
derivatives (parabolic cost). Implement this with ordinary jets
after substitution time = center + rate × square. Here we develop
the necessary jet calculus.

In particular integration against `t dt` gains two orders in
the entire joint jet (at the origin), differentiation across
the substitution costs two orders (divide by `t` using FTC),
and one can read out an ordinary joint jet of half the order.
-/

namespace Square

open scoped FastNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {A : ℝ}

private lemma iter_lin (L : X →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {g : X → Y} (hg : ContDiffAt ℝ k g 0) {i} (hi : i + 1 ≤ k) :
    ‖iteratedFDeriv ℝ (i+1) (fun x => L x • g x) 0‖ ≤
      (i+1 : ℝ) * ‖iteratedFDeriv ℝ i g 0‖ := by
  refine (Shifted.iter_bilin_bound (.lsmul ℝ ℝ) L.contDiff.contDiffAt hg hi).trans ?_
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [Nat.choose_one_right, norm_iteratedFDeriv_one, L.fderiv, Nat.add_sub_cancel]
    push_cast
    refine (mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hL) (norm_nonneg _)
  · intro j _ hj
    match j with
    | 0 => simp
    | 1 => contradiction
    | j+2 =>
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ L = fun _ => L by funext; simp, iteratedFDeriv_succ_const]
      simp

private lemma mul_t {g : ℝ × X → Y} (hg : ContDiffAt ℝ (↑(k+1:ℕ) : ℕ∞ω) g 0)
    (h : JetBoundAt k 2 1 g 0 A) :
    JetBoundAt (k+1) 2 1 (fun p => p.1 • g p) 0 A := by
  refine ⟨contDiffAt_fst.smul hg, le_trans ?_ h.le⟩
  unfold jetNorm
  rw [Finset.sum_range_succ']
  simp only [norm_iteratedFDeriv_zero, Prod.fst_zero, zero_smul, norm_zero, mul_zero, add_zero]
  apply Finset.sum_le_sum
  intro i hi
  refine (mul_le_mul_of_nonneg_left (iter_lin _ (ContinuousLinearMap.norm_fst_le ℝ ℝ X) hg
    (Finset.mem_range.mp hi)) (jetWeight_nonneg _ _ _)).trans ?_
  unfold jetWeight
  rw [Nat.factorial_succ]
  norm_num
  pay [Nat.cast_nonneg (α := ℝ) i, show (0:ℝ) < i.factorial by positivity]

/-- Contract the time coordinate. -/
def pinch (u : ℝ) : ℝ × X →L[ℝ] ℝ × X :=
  (u • ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)

lemma pinch_bound {u : ℝ} (hu : u ∈ uIcc (0:ℝ) 1) :
    ‖pinch (X := X) u‖ ≤ 1 := by
  rw [uIcc_of_le zero_le_one] at hu
  simp [pinch, Prod.norm_def, norm_smul, abs_of_nonneg hu.1, hu.2,
    ContinuousLinearMap.norm_snd_le]

def avg (g : ℝ × X → Y) (p : ℝ × X) : Y :=
  ∫ u in (0:ℝ)..1, g (pinch u p)

variable {f g : ℝ × X → Y}

lemma jet_avg (h : JetBoundAt k 2 1 g 0 A) : JetBoundAt k 2 1 (avg g) 0 A := by
  refine (jetAt_interval (f := fun u p => g (pinch u p)) (A := A) (a := 0) (b := 1) ?_
    (fun u hu => JetBoundAt.precomp (f := g) (A := A) (k := k) (σ := 2) (s := 1) (r := 1) (z := 0)
      (pinch u) (by simpa using h) (by simpa using pinch_bound (X := X) hu))).weaken (by simp)
  intro u _
  exact ContDiffAt.comp (f := fun p : ℝ × (ℝ × X) => pinch p.1 p.2) _ (by simpa using h.smooth)
    ((contDiffAt_fst.mul contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)

def Dt (f g : ℝ × X → Y) : Prop :=
  ∀ᶠ p : ℝ × X in 𝓝 0, HasDerivAt (fun r => f (r, p.2)) (g p) p.1

variable [CompleteSpace Y]

lemma Dt.avg (h : Dt f g) (hg : ContDiffAt ℝ 0 g 0) :
    ∀ᶠ p : ℝ × X in 𝓝 0, p.1 • avg g p = f p - f (0, p.2) := by
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp (h.and (hg.eventually (by simp)))
  have hu := tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) U hU
  filter_upwards [prod_mem_nhds hu hV] with ⟨t, x⟩ ⟨ht, hx⟩
  change t • (∫ u in (0:ℝ)..1, g (u*t, x)) = _
  rw [intervalIntegral.smul_integral_comp_mul_right (fun r => g (r, x)), zero_mul, one_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => f (r, x))
    (fun r hr => (@h (r, x) ⟨ht hr, hx⟩).1) (ContinuousOn.intervalIntegrable ?_)
  exact fun r hr => ((@h (r, x) ⟨ht hr, hx⟩).2.continuousAt.comp
    (f := fun r => (r, x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

/-- Integrate a time derivative vanishing to order one in t; gain
two orders on the factored derivative. -/
lemma grow {c C : ℝ} (hd : Dt f (fun p => c • p.1 • g p))
    (hg : ContDiffAt ℝ (k+2) g 0)
    (h : JetBoundAt k 2 1 g 0 A)
    (hi : JetBoundAt (k+2) 2 1 (fun p : ℝ × X => f (0, p.2)) 0 C) :
    JetBoundAt (k+2) 2 1 f 0 (C + |c| * A) := by
  let G := fun p : ℝ × X => c • p.1 • g p
  have hG : ContDiffAt ℝ (↑(k+2:ℕ) : ℕ∞ω) G 0 := by
    push_cast
    exact contDiffAt_const.smul (contDiffAt_fst.smul hg)
  have hj : JetBoundAt (k+1) 2 1 G 0 (|c| * A) :=
    (mul_t (hg.of_le (by push_cast; gcongr; norm_num)) h).const_smul c
  have ha := (jet_avg (contDiffAt_jetAt hG (σ := 2) (r := 1))).smooth
  refine (hi.add (mul_t ha (jet_avg hj))).congr ?_
  filter_upwards [hd.avg (hG.of_le (by simp))] with p hp
  dsimp [G]
  rw [hp, add_sub_cancel]

def timePart (f : ℝ × X → Y) (p : ℝ × X) : Y :=
  fderiv ℝ f p (1, 0)

omit [CompleteSpace Y] in
lemma dt (hf : ContDiffAt ℝ 1 f 0) : Dt f (timePart f) := by
  filter_upwards [hf.eventually (by simp)] with p hp
  exact (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _))

omit [CompleteSpace Y] in
lemma Dt.jet (hd : Dt f g) (hf : JetBoundAt (k+1) 2 1 f 0 A) :
    JetBoundAt k 2 1 g 0 (((k:ℝ)+1)^2*A) := by
  have hj : JetBoundAt k 2 1 (timePart f) 0 (((k:ℝ)+1)^2*A) := by
    unfold timePart
    simpa using (hf.fderiv zero_lt_one).clm_apply (JetBoundAt.const (1, 0))
  refine hj.congr ?_
  filter_upwards [hd, dt (hf.smooth.of_le (by push_cast; exact le_add_self))] with p h1 h2
  exact h1.unique h2

lemma div_t (hf : ContDiffAt ℝ 0 f 0)
    (h : JetBoundAt (k+1) 2 1 (fun p => p.1 • f p) 0 A) :
    JetBoundAt k 2 1 f 0 (((k:ℝ)+1)^2*A) := by
  let g := timePart (fun p => p.1 • f p)
  have hd : Dt (fun p => p.1 • f p) g :=
    dt (h.smooth.of_le (by push_cast; exact le_add_self))
  have hj := jet_avg (hd.jet h)
  have hav := hd.avg ((hd.jet h).smooth.of_le (by simp))
  simp only [zero_smul, sub_zero] at hav
  refine hj.congr ?_
  filter_upwards [eventually_eventually_nhds.mpr hav, hf.eventually (by simp),
    hj.smooth.eventually (by simp)] with p hp hf' ha
  -- Cancel on the dense set t ≠ 0.
  have := mem_closure_iff_nhdsWithin_neBot.mp ((dense_compl_singleton 0).prod dense_univ p)
  refine tendsto_nhds_unique_of_eventuallyEq hf'.continuousAt.continuousWithinAt
    (ha.continuousAt.continuousWithinAt (s := {0}ᶜ ×ˢ univ)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hp] with q hq he
  exact smul_right_injective Y hq.1 he.symm

/-- Converse loss across two orders, differentiating and dividing. -/
lemma recover {c : ℝ} (hc : 0 < c) (hd : Dt f (fun p => c • p.1 • g p))
    (hg : ContDiffAt ℝ 0 g 0)
    (h : JetBoundAt (k+2) 2 1 f 0 A) :
    JetBoundAt k 2 1 g 0 (((k:ℝ)+2)^4/c*A) := by
  have hj := (hd.jet h).const_smul c⁻¹
  simp_rw [inv_smul_smul₀ hc.ne'] at hj
  refine (div_t hg hj).weaken ?_
  push_cast
  rw [add_assoc, show (1:ℝ)+1=2 by norm_num]
  pay [show (k:ℝ)+1 ≤ k+2 by gcongr; norm_num, Nat.cast_nonneg (α := ℝ) k, hc, h.nonneg]

def square (p : ℝ × X) : ℝ × X := (p.1^2, p.2)

omit [NormedSpace ℝ X] in
@[simp] lemma square_zero : square (X := X) 0 = 0 := by simp [square]

lemma square_smooth : ContDiff ℝ ∞ (square (X := X)) := by
  unfold square
  fun_prop

lemma square_deriv (p : ℝ × X) :
    HasFDerivAt square (pinch (2*p.1)) p := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt (x := p)).pow 2
  exact ((by simpa using h : HasFDerivAt (fun p : ℝ × X => p.1^2)
    ((2*p.1) • ContinuousLinearMap.fst ℝ ℝ X) p).prodMk
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt)

private lemma square_step (hf : ContDiffAt ℝ 1 f 0)
    (h : JetBoundAt (k+2) 2 1 (f ∘ square) 0 A) :
    JetBoundAt k 2 1 (fderiv ℝ f ∘ square) 0 (((k:ℝ)+4)^8*A) := by
  rw [← square_zero] at hf
  have hs := (square_smooth (X := X)).contDiffAt (x := 0)
  have hc : ContDiffAt ℝ 0 (fderiv ℝ f ∘ square) 0 :=
    (hf.fderiv_right (by simp)).comp 0 (hs.of_le (by simp))
  have hp u (hu : u ∈ uIcc (0:ℝ) 1) :
      JetBoundAt (k+1) 2 1 (fun _ : ℝ × X => pinch (X := X) u) 0 1 :=
    (JetBoundAt.const _).weaken (pinch_bound hu)
  have hz := hp 0 left_mem_uIcc
  -- Compose with diag(1/2, t): a polynomial inverse up to a factor of t.
  have hm := (hp (1/2) (by norm_num)).add ((JetBoundAt.id.fst.smul hz).sub hz)
  refine (div_t hc (((h.fderiv zero_lt_one).clm_comp hm).congr ?_)).weaken ?_
  · filter_upwards [hs.continuousAt.eventually (hf.eventually (by simp))] with p hf
    rw [((hf.differentiableAt (by simp)).hasFDerivAt.comp p (square_deriv p)).fderiv]
    apply ContinuousLinearMap.ext; intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ← map_smul]
    congr 1
    simp [pinch, smul_eq_mul, Prod.ext_iff]
    ring
  · norm_num
    pay [h.nonneg, Nat.cast_nonneg (α := ℝ) k]

/-- Read the ordinary jet from a twice-as-long square jet.
Universe zero as sufficient here. -/
lemma read {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {m : ℕ} {f : ℝ × X → Y} (hf : ContDiffAt ℝ m f 0)
    (h : JetBoundAt (2*m) 2 1 (f ∘ square) 0 A) :
    JetBoundAt m 2 1 f 0 (readPrice m * A) := by
  induction m generalizing Y A with
  | zero =>
    exact ⟨hf, by simpa [readPrice] using h.norm_le⟩
  | succ m ih =>
    have h0 : ‖f 0‖ ≤ A := by simpa using h.norm_le
    rw [Nat.mul_succ] at h
    have hd := square_step (hf.of_le (by push_cast; exact le_add_self)) h
    refine ((ih (hf.fderiv_right (by simp)) hd).of_fderiv hf).weaken ?_
    rw [readPrice, add_mul, one_mul, mul_assoc, max_eq_right zero_le_one, one_mul]
    push_cast
    exact add_le_add h0 le_rfl

end Square

/-! ## Reference frame -/

open scoped FastNormed FastVector

local notation "Field" => ℝ → R3 → R3

/-- Reference frame and chart scalings. -/
structure Scope where
  v : Field
  L : ℝ
  I : Set ℝ
  s : ℝ
  r : ℝ
  δ : ℝ
  pos : 0 < L
  open_ : IsOpen I
  interval : I.OrdConnected
  mem : s ∈ I
  size : 0 < r
  smooth : SmoothPer L I v
  div : ∀ t ∈ I, coordDivergence (v t) = 0

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Scope
variable (m : Scope)

/-- Trajectory from label x at time s. -/
def X : Field := flow m.v m.s

def pull (f : ℝ → R3 → E) : ℝ → R3 → E :=
  fun t x => f t (m.X t x)

/-- Displacement; J its derivative in label. -/
def d : Field := fun t x => m.X t x - x

def J : ℝ → R3 → R3 →L[ℝ] R3 := fun t => fderiv ℝ (m.d t)

@[simp] lemma X_init : m.X m.s = id := flow_self ..

@[simp] lemma d_init : m.d m.s = fun _ => 0 := by funext; simp [d]

@[simp] lemma J_init : m.J m.s = fun _ => 0 := by funext; simp [J]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma pull_init (f : ℝ → R3 → E) : m.pull f m.s = f m.s := by
  funext
  simp [pull]

lemma vc : CompleteVelocity ∞ m.v m.I := period_VC m.smooth.cx m.pos m.interval

variable {t : ℝ}

lemma X_smooth (ht : t ∈ m.I) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry m.X) (t, x) :=
  ((m.vc.flow_joint (fun _ h =>
      (m.smooth.smooth _ h.1 _).contDiffWithinAt)).contDiffAt
      (prod_mem_nhds (m.open_.mem_nhds m.mem)
        (prod_mem_nhds (m.open_.mem_nhds ht) univ_mem))).comp (t, x)
    (contDiffAt_const.prodMk contDiffAt_id)

lemma X_diff (ht : t ∈ m.I) : Differentiable ℝ (m.X t) :=
  m.vc.flow_diff m.mem ht

lemma X_grad (ht : t ∈ m.I) (x : R3) :
    fderiv ℝ (m.X t) x = ContinuousLinearMap.id ℝ R3 + m.J t x := by
  unfold J d
  rw [fderiv_fun_sub (m.X_diff ht x)
    (show DifferentiableAt ℝ (fun x => x) x from differentiableAt_id), fderiv_fun_id,
    add_sub_cancel]

lemma X_shift (ht : t ∈ m.I) (i) (x : R3) :
    m.X t (x + m.L • unitVec i) = m.X t x + m.L • unitVec i := by
  refine m.vc.flow_eq' (γ := fun t => m.X t x + _) m.mem ht (fun u hu => ?_) (by simp)
  rw [m.smooth.per _ hu i]
  exact (m.vc.flow_deriv m.mem hu x).add_const _

lemma d_reg : SmoothPer m.L m.I m.d where
  smooth _ ht x := (m.X_smooth ht x).sub contDiffAt_snd
  per _ ht i x := by rw [d, d, m.X_shift ht, add_sub_add_right_eq_sub]

lemma J_reg : SmoothPer m.L m.I m.J := m.d_reg.fderiv

lemma pull_reg {f : ℝ → R3 → E} (hf : SmoothPer m.L m.I f) :
    SmoothPer m.L m.I (m.pull f) where
  smooth _ ht x := hf.comp ht contDiffAt_fst (m.X_smooth ht x)
  per _ ht i x := by rw [pull, pull, m.X_shift ht, hf.per _ ht i]

lemma embedding (ht : t ∈ m.I) : MeasurableEmbedding (m.X t) :=
  (m.vc.homeo m.mem ht).measurableEmbedding

lemma preserving (ht : t ∈ m.I) : MeasurePreserving (m.X t) :=
  volume_stable (m.vc.homeo m.mem ht) (m.X_diff ht)
    (CompleteVelocity.flow_det_one m.vc (fun _ hu => congrFun (m.div _ hu)) m.mem ht)

lemma integral_perBox (ht : t ∈ m.I) {f : R3 → E} (hf : IsPer m.L f) :
    ∫ x in perBox m.L, f (m.X t x) = ∫ x in perBox m.L, f x :=
  integral_perBox_stable m.pos hf (m.preserving ht) (m.embedding ht) (m.d_reg.per _ ht)

/-! ## Dynamics -/

def Dt (f g : ℝ → R3 → E) : Prop :=
  ∀ t ∈ m.I, ∀ x, HasDerivAt (fun r => f r x) (g t x) t

lemma d_dt : m.Dt m.d (m.pull m.v) :=
  fun _ ht x => ((m.vc.flow_deriv m.mem ht x).hasDerivAt (m.open_.mem_nhds ht)).sub_const x

def Jdot : ℝ → R3 → R3 →L[ℝ] R3 := fun t x =>
  (m.pull (fun u => fderiv ℝ (m.v u)) t x).comp (ContinuousLinearMap.id ℝ R3 + m.J t x)

lemma J_dt : m.Dt m.J m.Jdot := by
  intro t ht x
  rw [Jdot, ← m.X_grad ht]
  refine (((m.vc.flow_fderiv_deriv m.mem ht x).hasDerivAt
    (m.open_.mem_nhds ht)).sub_const (ContinuousLinearMap.id ℝ R3)).congr_of_eventuallyEq ?_
  filter_upwards [m.open_.eventually_mem ht] with u hu
  exact Eq.symm <| sub_eq_iff_eq_add'.mpr (m.X_grad hu x)

lemma pull_dt {f : Field} (hf : SmoothPer m.L m.I f) :
    m.Dt (m.pull f) (m.pull (md m.v f)) :=
  fun _ ht x => (((hf.cx.toSpatialContDiffOn.of_le (by simp)).chain ht univ_mem self_mem_nhdsWithin
    (m.vc.flow_deriv m.mem ht x)
    ((hf.time _ ht _).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)).hasDerivAt
    (m.open_.mem_nhds ht)

/-! ## Charts -/

def time (p : ℝ × R3) : ℝ := m.s + m.δ * p.1 ^ 2

def ξ (x : R3) (p : ℝ × R3) : R3 := x + m.r • p.2

def chart (f : ℝ → R3 → E) (x : R3) (p : ℝ × R3) : E :=
  f (m.time p) (m.ξ x p)

/-- Jet budget in all square charts at zero. For fields on label space (like d). -/
def Costs (k : ℕ) (f : ℝ → R3 → E) (A : ℝ) : Prop :=
  ∀ x, JetBoundAt k 2 1 (m.chart f x) 0 A

/-- Material jet budget for fields on physical space. -/
def Pulls (k : ℕ) (f : ℝ → R3 → E) (A : ℝ) : Prop :=
  m.Costs k (m.pull f) A

@[simp] lemma time_zero : m.time 0 = m.s := by simp [time]

@[simp] lemma ξ_zero (x) : m.ξ x 0 = x := by simp [ξ]

lemma eventually_mem : ∀ᶠ p in 𝓝 0, m.time p ∈ m.I :=
  (show Continuous m.time by unfold time; fun_prop).continuousAt.eventually
    (m.open_.eventually_mem (by simpa using m.mem))

variable {f g : ℝ → R3 → E}

lemma chart_smooth (hf : SmoothPer m.L m.I f) (x : R3) :
    ContDiffAt ℝ ∞ (m.chart f x) 0 :=
  hf.comp (by simpa using m.mem) (by unfold time; fun_prop) (by unfold ξ; fun_prop)

/-! ## Continuity

Price the jets continuously while varying time radius and moving off chart center.
-/

def turn (δ : ℝ) : Scope := { m with δ := δ }

lemma priced (hf : SmoothPer m.L m.I f) (k : ℕ) :
    Priced {q : ℝ × (ℝ × R3) | (m.turn q.1).time q.2 ∈ m.I}
      (fun q A => ∀ x, JetBoundAt k 2 1 ((m.turn q.1).chart f x) q.2 A) := by
  let S := {p : (ℝ × R3) × (ℝ × R3) | (m.turn p.1.1).time p.2 ∈ m.I}
  have hc : SpatialContDiffOn k (fun z : ℝ × R3 => (m.turn z.1).chart f z.2) S := by
    apply cxOn_of_contDiffAt
    intro p hp
    refine ContDiffAt.of_le (hf.comp hp ?_ ?_) (nat_le_infty k)
    · dsimp only [time, turn]; fun_prop
    · dsimp only [ξ, turn]; fun_prop
  refine (Priced.per (f := fun q : ℝ × (ℝ × R3) => fun x =>
    jetNorm k 2 1 ((m.turn q.1).chart f x) q.2) m.pos ?_ ?_).congr ?_
  · intro q hq i x
    apply jetNorm_congr
    have h : Continuous ((m.turn q.1).time) := by unfold time; fun_prop
    filter_upwards [h.continuousAt.eventually (m.open_.eventually_mem hq)] with p hp
    rw [chart, chart, ξ, ξ, add_right_comm, hf.per _ hp i]
  · exact (continuousOn_jet hc 2 (r := fun _ => 1) continuousOn_const).comp
      (f := fun p : (ℝ × (ℝ × R3)) × R3 => ((p.1.1, p.2), p.1.2)) (by fun_prop)
      (fun _ h => h.1)
  · exact fun q hq _ => ⟨fun h x => (h x).le,
      fun h x => ⟨hc.smooth (t := (q.1, x)) (x := q.2) hq, h x⟩⟩

lemma priced_turn (hf : SmoothPer m.L m.I f) (k : ℕ) (S : Set ℝ) :
    Priced S (fun δ A => (m.turn δ).Costs k f A) := by
  obtain ⟨c, hc, h⟩ := m.priced hf k
  have hm δ : (m.turn δ).time 0 ∈ m.I := by rw [time_zero]; exact m.mem
  exact ⟨_, hc.comp (continuousOn_id.prodMk continuousOn_const) (fun δ _ => hm δ),
    fun δ _ => h (δ, 0) (hm δ)⟩

variable {m} {k : ℕ} {A A' : ℝ}

lemma Costs.persist (h : m.Costs k f A) (hf : SmoothPer m.L m.I f) (hA : A < A') :
    ∀ᶠ p in 𝓝 0, ∀ x, JetBoundAt k 2 1 (m.chart f x) p A' := by
  obtain ⟨c, hc, hp⟩ := m.priced hf k
  have hh : ContinuousOn (fun p => c (m.δ, p)) {p | m.time p ∈ m.I} :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => h)
  have hm : m.time 0 ∈ m.I := by simpa using m.mem
  filter_upwards [m.eventually_mem, (hh.continuousAt m.eventually_mem).eventually
    (gt_mem_nhds (((hp (m.δ, 0) hm A).mp h).trans_lt hA))] with p hm hc
  exact (hp (m.δ, p) hm A').mpr (le_of_lt hc)

/-! ## The grading

Spatial restriction of the jets; material integration (`grow`) and differentiation.
-/

private lemma initial (hi : JetBoundOn k 2 m.r (f m.s) univ A) (x : R3) :
    JetBoundAt k 2 1 (fun p => m.chart f x (0, p.2)) (0 : ℝ × R3) A := by
  simp only [chart, time, ξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero]
  exact JetBoundAt.pull (m.r • ContinuousLinearMap.snd ℝ ℝ R3) (hi.everywhere _)
    (by simp [norm_smul, abs_of_pos m.size])

lemma Costs.of_init (hi : JetBoundOn k 2 m.r (f m.s) univ A) (he : m.δ = 0) :
    m.Costs k f A :=
  fun x => (initial hi x).congr (by filter_upwards; simp [chart, time, ξ, he])

lemma Costs.spatial (h : m.Costs k f A) : JetBoundOn k 2 m.r (f m.s) univ A := by
  simpa using spatial_slice m.size (fun t => f (m.s + m.δ*t^2)) h

lemma Pulls.spatial (h : m.Pulls k f A) : JetBoundOn k 2 m.r (f m.s) univ A := by
  simpa using Costs.spatial h

lemma Dt.chart (hd : m.Dt f g) (x : R3) :
    Square.Dt (m.chart f x) (fun p => (2*m.δ) • p.1 • m.chart g x p) := by
  filter_upwards [m.eventually_mem] with p hp
  have h : HasDerivAt (fun t => m.time (t, p.2)) (2*m.δ*p.1) p.1 := by
    rw [show 2*m.δ*p.1 = m.δ * ((2:ℕ)*p.1^(2-1)*1) by norm_num; ring]
    exact (((hasDerivAt_id' p.1).pow 2).const_mul m.δ).const_add m.s
  rw [smul_smul]
  exact HasDerivAt.scomp p.1 (hd _ hp (m.ξ x p)) h

lemma Dt.smooth (hd : m.Dt f g) (hf : SmoothPer m.L m.I f) (x : R3) :
    ContDiffAt ℝ ∞ (m.chart g x) 0 :=
  (m.chart_smooth (hf.dt m.open_) x).congr_of_eventuallyEq
    (m.eventually_mem.mono fun _ hp => (hd _ hp _).deriv.symm)

lemma Costs.grow [CompleteSpace E] (hd : m.Dt f g) (hf : SmoothPer m.L m.I f)
    (h : m.Costs k g A) (hi : JetBoundOn (k+2) 2 m.r (f m.s) univ A') :
    m.Costs (k+2) f (A' + |2*m.δ| * A) :=
  fun x => Square.grow (hd.chart x) ((hd.smooth hf _).of_le (by per_order))
    (h x) (initial hi x)

lemma Costs.recover [CompleteSpace E] (hd : m.Dt f g) (hf : SmoothPer m.L m.I f)
    (h : m.Costs (k+2) f A) (hpos : 0 < m.δ) :
    m.Costs k g (((k:ℝ)+2)^4/(2*m.δ)*A) :=
  fun x => Square.recover (by positivity) (hd.chart x)
    ((hd.smooth hf _).of_le (by simp)) (h x)

lemma Pulls.of_init (hi : JetBoundOn k 2 m.r (f m.s) univ A) (he : m.δ = 0) : m.Pulls k f A :=
  Costs.of_init (by simpa using hi) he

lemma Pulls.grow {f : Field} (hf : SmoothPer m.L m.I f)
    (h : m.Pulls k (md m.v f) A) (hi : JetBoundOn (k+2) 2 m.r (f m.s) univ A') :
    m.Pulls (k+2) f (A' + |2*m.δ| * A) :=
  Costs.grow (m.pull_dt hf) (m.pull_reg hf)
    h (by simpa using hi)

lemma Pulls.md {f : Field} (hf : SmoothPer m.L m.I f)
    (h : m.Pulls (k+2) f A) (hpos : 0 < m.δ) :
    m.Pulls k (md m.v f) (((k:ℝ)+2)^4/(2*m.δ)*A) :=
  Costs.recover (m.pull_dt hf) (m.pull_reg hf) h hpos

/-! ## Cost algebra -/

lemma Costs.weaken (h : m.Costs k f A) (ha : A ≤ A') : m.Costs k f A' :=
  fun x => (h x).weaken ha

lemma Costs.order (h : m.Costs k f A) {l} (hl : l ≤ k) : m.Costs l f A :=
  fun x => (h x).order hl

namespace Pulls

lemma costs (h : m.Pulls k f A) : m.Costs k (m.pull f) A := h

lemma nonneg (h : m.Pulls k f A) : 0 ≤ A := (h 0).nonneg

lemma weaken (h : m.Pulls k f A) (ha : A ≤ A') : m.Pulls k f A' := h.costs.weaken ha

lemma order (h : m.Pulls k f A) {l} (hl : l ≤ k) : m.Pulls l f A := h.costs.order hl

lemma congr (h : m.Pulls k f A) (he : ∀ t ∈ m.I, ∀ x, g t x = f t x) :
    m.Pulls k g A :=
  fun x => (h x).congr (m.eventually_mem.mono fun _ hp => he _ hp _)

lemma add (h : m.Pulls k f A) (hg : m.Pulls k g A') :
    m.Pulls k (fun t x => f t x + g t x) (A+A') :=
  fun x => (h x).add (hg x)

lemma sub (h : m.Pulls k f A) (hg : m.Pulls k g A') :
    m.Pulls k (fun t x => f t x - g t x) (A+A') :=
  fun x => (h x).sub (hg x)

lemma const_smul (h : m.Pulls k f A) (c : ℝ) :
    m.Pulls k (fun t x => c • f t x) (|c| * A) :=
  fun x => (h x).const_smul c

lemma clm_apply {f : ℝ → R3 → E →L[ℝ] F} (h : m.Pulls k f A) (hg : m.Pulls k g A') :
    m.Pulls k (fun t x => f t x (g t x)) (A*A') :=
  fun x => (h x).clm_apply (hg x)

lemma const (c : E) : m.Pulls k (fun _ _ => c) ‖c‖ :=
  fun _ => .const c

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ → R3 → E}
    (h : ∀ i, m.Pulls k (f i) A) :
    m.Pulls k (fun t x => ∑ i, f i t x) (Fintype.card ι * A) :=
  fun x => (JetBoundAt.sum (s := Finset.univ) (B := fun _ => A)
    (f := fun i => m.chart (m.pull (f i)) x) (fun i _ => h i x)).weaken (by simp)

lemma cross {f g : Field} (h : m.Pulls k f A) (hg : m.Pulls k g A') :
    m.Pulls k (fun t x => cross (f t x) (g t x)) (A*A') :=
  fun x => (h x).cross (hg x)

end Pulls

end Scope

/-! ## Spatial differentiation -/

namespace Scope

/-- Budget assumptions for calculus in trajectory charts. -/
structure Steady (m : Scope) (B : ℝ) (K : ℕ) : Prop where
  large : 16 ≤ B
  order : (K:ℝ) ≤ B
  fine : m.r ≤ (B^2)⁻¹
  small : m.Costs K m.d (B^2)⁻¹
  deform : m.Costs K m.J (B^2)⁻¹

variable {m : Scope} {K k : ℕ} {B A : ℝ}

private lemma sliced {f : ℝ → R3 → E} {r : ℝ} (hr : 0 < r) {x : R3}
    (hj : JetBoundAt (k+1) 2 1 (fun p : ℝ × R3 => f p.1 (x + r • p.2)) 0 A) :
    JetBoundAt k 2 1 (fun p : ℝ × R3 => fderiv ℝ (f p.1) (x + r • p.2)) 0
      (((k:ℝ)+1)^2/r*A) := by
  let g := fun p : ℝ × R3 => f p.1 (x + r • p.2)
  let L := ContinuousLinearMap.prod (0 : R3 →L[ℝ] ℝ) (r⁻¹ • ContinuousLinearMap.id ℝ R3)
  refine (((hj.fderiv zero_lt_one).clm_comp (.const L)).weaken ?_).congr ?_
  · norm_num [L, Prod.norm_def, norm_smul, abs_of_pos hr, hr.le]
    exact (by ring : _ = _).le
  · filter_upwards [hj.smooth.eventually (by simp)] with p hp
    let v z := (p.1, r⁻¹ • (z - x))
    rw [show f p.1 = g ∘ v by ext; simp [g, v, hr.ne']]
    have he : v (x + r • p.2) = p := by simp [v, hr.ne']
    refine (HasFDerivAt.comp (f := v) _ ?_ ?_).fderiv
    · rw [he]; exact (hp.differentiableAt (by simp)).hasFDerivAt
    · exact (hasFDerivAt_const p.1 _).prodMk
        (((hasFDerivAt_id _).sub_const x).const_smul r⁻¹)

lemma Costs.fderiv {f : ℝ → R3 → E} (h : m.Costs (k+1) f A) :
    m.Costs k (fun t => fderiv ℝ (f t)) (((k:ℝ)+1)^2/m.r*A) :=
  fun x => sliced (f := fun t => f (m.s + m.δ*t^2)) m.size (h x)

lemma Steady.cast (hs : m.Steady B K) (hk : k ≤ K) :
    (k:ℝ) ≤ B := (Nat.cast_le.mpr hk).trans hs.order

/-- Recover physical gradient in the pulled jet budget.
By label differentiation and absorbing the deformation as a small error.
-/
lemma Pulls.gradient {f : ℝ → R3 → E} (h : m.Pulls (k+1) f A) (hs : m.Steady B K)
    (hk : k+1 ≤ K) (hf : SmoothPer m.L m.I f) :
    m.Pulls k (fun t => fderiv ℝ (f t)) (B^3/m.r*A) := by
  intro x
  let g := fun t => fderiv ℝ (f t)
  let c := jetNorm k 2 1 (m.chart (m.pull g) x) 0
  have hc : JetBoundAt k 2 1 (m.chart (m.pull g) x) 0 c :=
    ⟨(m.chart_smooth (m.pull_reg hf.fderiv) x).of_le (nat_le_infty _), le_rfl⟩
  have he t (ht : t ∈ m.I) y : m.pull g t y = fderiv ℝ (m.pull f t) y -
      (m.pull g t y).comp (m.J t y) := by
    have he := fderiv_comp y (hf.diff ht (m.X t y)) (m.X_diff ht y)
    change fderiv ℝ (m.pull f t) y = (m.pull g t y).comp _ at he
    rw [he, m.X_grad ht, ContinuousLinearMap.comp_add, add_sub_cancel_right]
    rfl
  have hi : c ≤ ((k:ℝ)+1)^2/m.r*A + c*(B^2)⁻¹ :=
    (((h.costs.fderiv x).sub (hc.clm_comp (hs.deform.order (by omega) x))).congr
      (g := m.chart (m.pull g) x) (m.eventually_mem.mono fun _ hp => he _ hp _)).le
  have hk' := hs.cast hk
  push_cast at hk'
  apply hc.weaken
  pay [hk', hi, hs.large, m.size, h.nonneg, hc.nonneg, Nat.cast_nonneg (α := ℝ) k]

lemma Pulls.pd {f : ℝ → R3 → E} (h : m.Pulls (k+1) f A) (hs : m.Steady B K)
    (hk : k+1 ≤ K) (hf : SmoothPer m.L m.I f) (i : Fin 3) :
    m.Pulls k (fun t => partialDeriv i (f t)) (B^3/m.r*A) :=
  ((h.gradient hs hk hf).clm_apply (.const (unitVec i))).weaken (by simp)

lemma Pulls.lap [CompleteSpace E] {f : ℝ → R3 → E}
    (h : m.Pulls (k+2) f A) (hs : m.Steady B K)
    (hk : k+2 ≤ K) (hf : SmoothPer m.L m.I f) :
    m.Pulls k (fun t => coordLaplacian (f t)) (B^7/m.r^2*A) := by
  refine (Pulls.sum (fun i => (h.pd hs hk hf i).pd hs (by omega)
    (hf.lin m.pos m.open_ (.partialDeriv ℝ i)) i)).weaken ?_
  norm_num
  pay [hs.large, m.size, h.nonneg]

lemma Pulls.curl {f : Field} (h : m.Pulls k (fun t => fderiv ℝ (f t)) A) :
    m.Pulls k (fun t => curl (f t)) (3*A) := by
  simp_rw [funext (curl_op.clm_eq _)]
  intro x
  refine ((h x).map _).weaken (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  exact curl_op.norm_diffCLM.trans (by norm_num)

lemma Pulls.transp {f : ℝ → R3 → R3 →L[ℝ] R3} (h : m.Pulls k f A) :
    m.Pulls k (fun t x => transp (f t x)) A :=
  fun x => (h x).mat_transp

lemma Jdot_cost (hs : m.Steady B K) (hk : k ≤ K)
    (hg : m.Pulls k (fun t => fderiv ℝ (m.v t)) A) : m.Costs k m.Jdot (2*A) := by
  intro x
  refine ((hg x).clm_comp ((JetBoundAt.const (ContinuousLinearMap.id ℝ R3)).add
    (hs.deform.order hk x))).weaken ?_
  simp
  pay [hs.large, hg.nonneg]

/-! ## Ambient comparison -/

lemma id_unit : JetBoundAt k 2 1 (fun x : E => x) 0 1 := JetBoundAt.id.weaken (by simp)

lemma square_unit : JetBoundAt k 2 1 (fun p : ℝ × E => p.1^2) 0 1 := by
  simp_rw [sq]
  exact (id_unit.fst.mul id_unit.fst).weaken (by simp)

variable {a : ℝ}

private lemma ambient_comp (hs : m.Steady B K) (ha : 0 < a) (hr : |m.δ| ≤ a)
    (hk : k ≤ K) {f : ℝ → R3 → E}
    (hj : ∀ x, JetBoundAt k 2 1 (fun p : ℝ × R3 =>
      f (m.s + 8*a*p.1) (x + B⁻¹ • p.2)) 0 A) :
    m.Pulls k f A := by
  intro x
  let g (p : ℝ × R3) := ((m.δ/(8*a)) • p.1^2, B • (m.r • p.2 + m.chart m.d x p))
  have hg : JetBoundAt k 2 1 g 0 1 := by
    refine ((square_unit.const_smul (m.δ/(8*a))).prodMk
      (((id_unit.snd.const_smul m.r).add (hs.small.order hk x)).const_smul B)).weaken ?_
    simp
    pay [hs.large, m.size, hs.fine, hr, ha]
  have ge : g 0 = 0 := by simp [g, chart]
  refine (JetBoundAt.comp (g := fun p : ℝ × R3 => f (m.s+8*a*p.1) (x+B⁻¹ • p.2))
    (by rw [ge]; exact hj x) hg).congr ?_
  filter_upwards with p
  dsimp only [g, chart, pull]
  congr 1
  · rw [time, smul_eq_mul]
    field_simp
  · rw [inv_smul_smul₀ (by linarith [hs.large] : B ≠ 0), d, ξ, ← add_assoc, add_sub_cancel]

lemma ambient (hs : m.Steady B K) (ha : 0 < a) (hr : |m.δ| ≤ a) {f : Field}
    (hj : Ambient K B m.s a f A) : m.Pulls K f A :=
  ambient_comp hs ha hr le_rfl hj

lemma ambient_gradient (hs : m.Steady B K) (ha : 0 < a) (hr : |m.δ| ≤ a)
    {f : Field} (hj : Ambient K B m.s a f A) (hk : k+1 ≤ K) :
    m.Pulls k (fun t => fderiv ℝ (f t)) (B^4*A) := by
  apply ambient_comp hs ha hr (by omega)
  intro x
  refine (sliced (f := fun t => f (m.s + 8*a*t)) (by pay [hs.large]) ((hj x).order hk)).weaken ?_
  have hk' := hs.cast hk
  push_cast at hk'
  pay [hs.large, (hj x).nonneg, hk', Nat.cast_nonneg (α := ℝ) k]

/-! ## Moment readings -/

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma Costs.with_param {f : ℝ → R3 → E} (h : m.Costs k f A) (x : R3) :
    JetBoundAt k 2 1 (fun p : ℝ × P => f (m.s+m.δ*p.1^2) x) 0 A := by
  have hj : JetBoundAt k 2 1 (fun p : ℝ × P => ((p.1, 0) : ℝ × R3)) 0 1 :=
    (id_unit.fst.prodMk .zero).weaken (by simp)
  refine ((h x).comp (f := fun p : ℝ × P => (p.1, 0)) (x := 0) hj).congr ?_
  filter_upwards with p
  simp [chart, time, ξ]

private lemma test_pulls (hs : m.Steady B K) (hk : k ≤ K)
    {G : ℝ × P → R3 → Y} {x : R3}
    (ht : JetBoundAt k 2 4 (fun z : (ℝ × P) × R3 => G z.1 (x+B⁻¹ • z.2)) 0 A) :
    let F (y : R3) (p : ℝ × P) := G p (m.X (m.s+m.δ*p.1) y)
    ContDiffAt ℝ k (Function.uncurry F) (x, 0) ∧ JetBoundAt k 2 1 (F x ∘ Square.square) 0 A := by
  intro F
  let g y (p : ℝ × P) := (p, B • (m.X (m.s+m.δ*p.1) y - x))
  rw [show F = fun y p => G (g y p).1 (x+B⁻¹ • (g y p).2) by
    simp [g, F, inv_smul_smul₀ (by linarith [hs.large] : B ≠ 0)]]
  rw [← show g x 0 = 0 by simp [g]] at ht
  constructor
  · refine ht.smooth.comp (f := Function.uncurry g) (x, 0) <| contDiffAt_snd.prodMk
      (ContDiffAt.fun_smul contDiffAt_const (ContDiffAt.sub ?_ contDiffAt_const))
    exact ContDiffAt.comp (f := fun z : R3 × (ℝ × P) => (m.s+m.δ*z.2.1, z.1))
      (g := Function.uncurry m.X) _
      ((m.X_smooth (by simpa using m.mem) _).of_le (nat_le_infty _)) (by fun_prop)
  · rw [← Square.square_zero (X := P)] at ht
    refine ht.comp (f := g x ∘ Square.square) (((square_unit.prodMk id_unit.snd).prodMk
      (((hs.small.order hk).with_param x).const_smul B)).weaken ?_)
    norm_num
    pay [hs.large]

private lemma box {f : R3 → E → F} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x, ContDiffAt ℝ k (Function.uncurry f) (x, 0))
    (hj : ∀ x, JetBoundAt k 2 1 (f x) 0 A) :
    JetBoundAt k 2 1 (fun p => ∫ x in perBox L, f x p) 0 (L^3*A) := by
  have hc := isCompact_closure_perBox (d := 3) L
  have h := JointC.integral_jetAt_const (f := f) (volume.restrict (perBox L))
    (fun x _ => hf x) hc (fun x _ => hj x)
  simpa only [Measure.restrict_restrict hc.measurableSet,
    measureReal_restrict_apply hc.measurableSet,
    inter_eq_self_of_subset_right subset_closure, real_volume_perBox hL] using h

/-- From material jets to readings, by change of variables and the square trick. -/
lemma Pulls.reads {ν T : ℝ} {f : Field} (h : m.Pulls k f A)
    (hs : m.Steady B K) (hk : k ≤ K) (hr : rx B ν T = m.r)
    (hf : SmoothPer m.L m.I f) :
    Reads k B m.L ν T m.s m.δ f A where
  spatial := by rw [hr]; exact h.spatial
  moment := by
    intro n hn P Y _ _ _ _ _ g C per test
    let t (p : ℝ × P) := m.s + m.δ*p.1
    have ht : t 0 ∈ m.I := by simpa [t] using m.mem
    let F x p := g p (m.X (t p) x) (m.pull f (t p) x)
    -- Work under the integral. Joint regularity and square jets:
    have hg x := test_pulls hs (hn.trans hk) (test x)
    have hc x : ContDiffAt ℝ n (Function.uncurry F) (x, 0) :=
      ((hg x).1.of_le (by exact_mod_cast (by omega : n ≤ 2*n))).clm_apply
        (((m.pull_reg hf).comp (by exact ht) (by unfold t; fun_prop) contDiffAt_fst).of_le
          (nat_le_infty _))
    have hj x : JetBoundAt n 2 1 (F x) 0 (readPrice n * (C*A)) :=
      Square.read (JointC.slice (f := F) (s := univ) (fun x _ => hc x) (mem_univ x))
        ((hg x).2.clm_apply ((h.order hn).costs.with_param x))
    rw [mul_comm _ (m.L^3), mul_assoc (readPrice n)]
    refine (box m.pos hc hj).congr ?_
    have htc : Continuous t := by unfold t; fun_prop
    filter_upwards [per, htc.continuousAt.eventually (m.open_.eventually_mem ht)] with p hp hpt
    exact (m.integral_perBox hpt (f := fun x => g p x (f (t p) x))
      (fun i x => by dsimp only; rw [hp i, hf.per _ hpt i])).symm

end Scope

end StableCascade.Chamber.Material

end

end OAI.MathematicalPhysics.NavierStokes
