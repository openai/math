module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.VerticalHeat
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Proof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.GraphOp.LeadingEquationAndCoefficientTests
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Cooling: recovering columns at the planar checkpoint

Vertical heat and damping on the interval from g to b. Using the
signed estimates from the area stage, we recover good estimates on
columns of the vertical jet at the end of this interval.

We may proceed one column at a time because the horizontal costs
are handled separately, by the spectral propagation argument.

This file:

* read off the leading operator on the patch;
* set up a vertical measurement at final scale, backward-weighting
  by the diagonal damping fundamental;
* check very small residual in vertical heat with diffusivity frozen
  in space;
* check short averages of the initial record;
* apply VerticalHeat to recover the planar message.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector Principal.Fast

namespace Cooling

/-!
## Reading out leading vertical diffusion

Here we open the box of Layer.Graph and Layer.Solver in preparation
for the recovery checkpoint. The same operator coefficients and
smallness estimates that propagate horizontal bands also directly
give the scalar vertical diffusion equation as soon as we have
jet bounds on the true states. (Previously the solver was applied
to spectral proxies.)

Specifically: the leftover terms are perturbative in $C^0$, including
for the secant.

-/

section
open Principal Graph

def second (f : R3 → GS) := iteratedPartialDeriv [2, 2] f

lemma second_sub {f g : R3 → GS} {x}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    second (f-g) x = second f x - second g x :=
  iteratedPartialDeriv_sub _ hf hg

lemma through {f : Bool → R3 → GS} {x}
    (hf : ∀ b, ContDiffAt ℝ 2 (f b) x)
    (p : TierBudgets) (i : Eye) (a : ℝ) :
    i.see p (fun b => a • Solver.vert₂ (f b) x) = a • second (i.see p f) x := by
  have eq (b) : Solver.vert₂ (f b) x = second (f b) x :=
    (partialDeriv_partialDeriv_eq_fderiv 2 2 (hf b)).symm
  simp_rw [eq]
  cases i
  · rfl
  · simp only [Eye.see, step, ← smul_sub]
    rw [smul_comm, ← second_sub (hf true) (hf false)]
    exact congrArg (a • ·) (iteratedPartialDeriv_const_smul ..).symm

/-- A readout whose dynamics are close to vertical heat + damping. -/
structure Leads (s : GraphOp) (G K M E : ℝ) (f : ℝ → R3 → GS) : Prop where
  prep : s.Prep G K M E
  cx : SpatialContDiffOn 2 f (s.I ×ˢ s.win 3)
  deriv : ∀ t ∈ Ico s.t₀ s.t₁, ∀ x ∈ s.win 2, ∃ e : GS, ‖e‖ ≤ (M ^ 2)⁻¹ ∧
    HasDerivWithinAt (fun a => f a x)
      ((s.diffusivity t (x 2) * s.d t ^ 2) • second (f t) x -
        s.damp t (f t x) + e) (Ici t) t

lemma leading [ImpulseTheory] :
    ∃ C : ℕ, ∀ {s : Setup} {w g}, Admission C s true w g →
      (∀ t ∈ s.I, s.PairJet (s.d t) (g t)) →
      ∀ r : TierBudgets, r.factor = s.s → ∀ i : Eye,
        Leads (s.op true w) s.G s.Z s.M s.E (fun t => i.see r (g t)) := by
  obtain ⟨C, ready⟩ := (Setup.eventually_trivial 2).exists
  refine ⟨C, fun {s w g} ha jets r fact i => ?_⟩
  have h := ready ha.ok
  have prep := h.op_local ha.euler ha.good le_rfl (h.toOK.mono (by decide)).sep
  have act := h.op_actual (by simp) ha.good ha.actual le_rfl
  refine ⟨prep, ?_, fun t ht x hx => ?_⟩
  · cases i
    · exact act.smooth _
    · exact (cxOn_const _).smul ((act.smooth true).sub (act.smooth false))
  have ht' : t ∈ s.I := Ico_subset_Icc_self ht
  have hx' : x ∈ s.win 3 := box_mono (by norm_num) hx
  choose e eb eq using fun i => act.deriv t ht i x hx'
  have tiny : Both s.s e ((s.M ^ 4)⁻¹) ((s.M ^ 4)⁻¹) :=
    ⟨fun i => (eb i).trans (by pay [h.cash]),
     by pay [h.cash, h.secant, eb true, eb false]⟩

  let p := s.op true w
  have sub : p.near s.E x ⊆ s.win 3 :=
    fun _ hy => box_mono
      (by linarith only [show (s.E ^ 10)⁻¹ ≤ 1 by pay [prep.E_min]]) (box_trans hx hy)
  have j := jets _ ht'
  have pos := (ha.ok.scales _ ht').d_pos
  have hdef := prep.defects ht' (prep.regular j pos sub)
  have paid := (hdef.clm_apply (j.samples pos h.M_two hx')).add tiny

  -- This pays the defect and existing residual together, even for the secant.
  let z := fun b => p.defect t b (g t b) x (sample 1 (p.sig t) (g t b) x) + e b
  have le : Both s.s z ((s.M ^ 2)⁻¹) ((s.M ^ 2)⁻¹) :=
    paid.mono (by pay [prep.cheap]) (by pay [prep.cheap])
  refine ⟨i.see r z, ?_, ?_⟩
  · cases i
    · exact le.1 _
    · rw [Eye.see, step, fact]; exact le.2
  have smooth b := (act.smooth b).smooth (show (t, x) ∈ _ from ⟨ht', hx'⟩)
  rw [← through smooth, i.see_apply r (g t), ← Eye.see_map,
    ← Eye.see_sub, ← Eye.see_add]
  simp only [GraphOp.split_rhs, add_assoc] at eq
  cases i with
  | side b => exact eq b
  | sec => exact ((eq true).sub (eq false)).const_smul r.factor

end

/-! ## Restriction to the vertical line -/

open VerticalHeat

section

/-- Vertical line based at x of length d units per step. -/
def wire (x : R3) (d : ℝ) (y : Y) := x + (d * y 0) • ez

def axis : Y →L[ℝ] R3 :=
  (ContinuousLinearMap.toSpanSingleton ℝ ez).comp (EuclideanSpace.proj 0)

variable {x : R3} {d : ℝ} {y : Y}

lemma wire_eq : wire x d y = x + vertScale d (axis y) := by
  change _ = x + vertScale d (y 0 • ez)
  rw [wire, map_smul, vertScale_ez, smul_smul, mul_comm]

lemma wire_smooth {n : ℕ∞ω} : ContDiff ℝ n (wire x d) := by
  unfold wire; fun_prop

lemma wire_jet {f : R3 → GS} {k A} (h : DJetAt k d f (wire x d y) A) :
    JetBoundAt k 1 1 (fun z => f (wire x d z)) y A := by
  simp only [wire_eq] at h ⊢
  refine h.center.precomp axis ?_
  rw [mul_one]
  exact axis.opNorm_le_bound zero_le_one fun z => by
    change ‖z 0 • ez‖ ≤ _
    rw [norm_smul, norm_ez, mul_one, one_mul]
    exact PiLp.norm_apply_le _ _

lemma pd_wire {f : R3 → GS} (hf : DifferentiableAt ℝ f (wire x d y)) :
    partialDeriv 0 (fun z => f (wire x d z)) y = d • partialDeriv 2 f (wire x d y) := by
  have hw : HasFDerivAt (wire x d) (d • axis) y := by
    rw [show wire x d = fun z => x + (d • axis) z by
      ext z : 1; rw [wire, mul_smul]; rfl]
    exact (d • axis).hasFDerivAt.const_add _
  have he : axis (unitVec 0) = ez := by change ((unitVec 0 : Y) 0) • ez = _; simp
  rw [partialDeriv_comp 0 hf hw.differentiableAt,
    partialDeriv_eq_of_hasFDerivAt hw, smul_apply, he, map_smul]
  rfl

lemma wire_lap {f : R3 → GS} (hf : ContDiffAt ℝ 2 f (wire x d y)) :
    coordLaplacian (fun z => f (wire x d z)) y = d ^ 2 • second f (wire x d y) := by
  have eq : partialDeriv 0
    (fun z => f (wire x d z)) =ᶠ[𝓝 y] fun z => d • partialDeriv 2 f (wire x d z) := by
    filter_upwards [((wire_smooth (n := 1)).continuous.tendsto y).eventually
      (hf.eventually (by simp))] with z hz using pd_wire (hz.differentiableAt (by simp))
  rw [coordLaplacian, Fin.sum_univ_one, partialDeriv_eq_of_eventuallyEq eq,
    partialDeriv_const_smul, pd_wire, smul_smul, sq]
  · rfl
  · exact (contDiffAt_partialDeriv hf (m := 1) _ (by decide)).differentiableAt (by simp)

lemma second_est {f : R3 → GS} {A} (hd : 0 < d) (h : DJetAt 2 d f x A) :
    d ^ 2 * ‖second f x‖ ≤ 2 * A := by
  have hw : wire x d 0 = x := by simp [wire]
  rw [← hw] at h ⊢
  have le : ‖coordLaplacian (fun z => f (wire x d z)) 0‖ ≤ 2*A := by
    rw [coordLaplacian, Fin.sum_univ_one]
    simpa [one_add_one_eq_two] using
      (((wire_jet h).partialDeriv (k := 1) 0 zero_lt_one).partialDeriv (k := 0) 0 zero_lt_one).norm_le
  rwa [wire_lap (h.smooth hd.ne'), norm_smul, Real.norm_of_nonneg (sq_nonneg d)] at le

end

/-! ## Set up a vertical record in one patch -/

structure PatchRead where
  j : Part
  x : R3
  w : Graph.Input
  f : ℝ → R3 → GS
  L : R3 → R3

namespace PatchRead

abbrev cap (d : Rigging) := d.p.tierBudget 146000
abbrev sheet (d : Rigging) := Icc d.g d.b
abbrev span (d : Rigging) := depth d d.b
abbrev budget (d : Rigging) := d.p.V ^ (1e-7:ℝ)
abbrev seedRadius (d : Rigging) := d.p.V ^ (-0.5:ℝ)

variable (z : PatchRead) (d : Rigging)

def setup := (cooling d).setup d z.j z.x (cap d)
def op := (z.setup d).op true z.w

def coeff (t : ℝ) (x : R3) := (z.op d).diffusivity t (x 2)

def schedule : Timing :=
  ⟨d.g, d.b, fun t => z.coeff d t z.x * (depth d t / span d)^2⟩

/-- Line on the final diffusive scale. -/
def point := wire z.x (span d)

def weight := (z.op d).fund.map d.b
def message := embed ∘ z.L
def excess (t : ℝ) := z.f t - z.message
/-- What will obey the one-dimensional vertical heat equation: a
final-scale line measurement of the readout relative to the message,
multiplied by its damping from now to final time. -/
def record : Field := fun t y => z.weight d t (z.excess t (z.point d y))

/-- Patch hypotheses for cooling one readout. -/
structure Good (k : ℕ) : Prop extends
    Leads (z.op d) (d.p.tierBudget 113000) (d.p.tierBudget 152000) (budget d) (cap d) z.f where
  rig : d.OK
  hot : z.x ∈ z.j.hearth d 0.67
  jets : ∀ t ∈ sheet d, DJetOn (level 15 k) (depth d t) (z.f t)
    (z.j.hearth d 0.40) (d.p.E ^ 500)
  target : DJetOn (level 15 k) (seedRadius d) z.L univ (d.p.tierBudget 171000)
  report : Reported d.p (select ∘ z.f d.g) z.L (z.j.hearth d 0.61)

namespace Good

variable {z d} {k : ℕ} (h : z.Good d k)
include h

lemma left : d.g ∈ sheet d := h.prep.left
lemma right : d.b ∈ sheet d := h.prep.right

lemma span_pos : 0 < span d := by payfund [h.rig.r_at_b]

lemma depth_pos {t} (ht : t ∈ sheet d) : 0 < depth d t := by payfund [h.rig.r_early ht]

lemma ratio {t} (ht : t ∈ sheet d) : depth d t ≤ span d := by
  have sub : sheet d ⊆ Icc d.g d.f := Icc_subset_Icc le_rfl h.rig.bf
  payfund [h.rig.r_at_b, h.rig.anti (sub ht) (sub h.right) ht.2]

lemma point {y : Y} (hy : y ∈ patch (4 * wide d.p)) :
    z.point d y ∈ (z.op d).win 1 := by
  change z.x + (span d * y 0) • ez ∈ box z.x (z.j.width d) 1
  rw [mem_box, add_sub_cancel_left, map_smul, vertScale_ez, norm_smul, norm_smul, norm_ez]
  have : |y 0| ≤ 4 * wide d.p := (PiLp.norm_apply_le _ _).trans hy
  payfund [this, h.rig.r_at_b, z.j.width_bounds d]

lemma point_hot {y : Y} (hy : y ∈ patch (4 * wide d.p)) :
    z.point d y ∈ z.j.hearth d 0.61 :=
  z.j.shift h.rig h.hot (by norm_num) (h.point hy)

section

lemma coeff {t} (ht : t ∈ sheet d) (x) :
    (d.p.tierBudget 153000)⁻¹ ≤ z.coeff d t x ∧ z.coeff d t x ≤ d.p.tierBudget 153000 :=
  have ell := h.prep.elliptic rfl ht (x 2)
  ⟨le_trans (by payfund []) ell.1, le_trans ell.2 (by payfund [])⟩

lemma coeff_diff {t} (ht : t ∈ sheet d) {y : Y} (hy : y ∈ patch (4 * wide d.p)) :
    |z.coeff d t (z.point d y) - z.coeff d t z.x| ≤ d.p.V ^ (-1.5e-7:ℝ) := by
  -- Even at early times the pole field varies little on the final
  -- depth scale. The cross-time separation allows applying the
  -- diffusivity jet bound at this larger radius.
  have gap : budget d ^ 100 * span d ≤ (d.R t ^ 2)⁻¹ := by
    payfund [h.rig.r_at_b, h.rig.r_early ht]
  have j : JetBoundOn 1 2 (budget d ^ 2 * span d)
      ((z.op d).diffusivity t) univ (d.p.tierBudget 152000 ^ 20) :=
    fun x _ => h.prep.diffusivity_jet h.right ht gap _ x
  have : |y 0| ≤ 4 * wide d.p := (PiLp.norm_apply_le _ _).trans hy
  rw [← Real.norm_eq_abs]
  unfold PatchRead.coeff
  refine (j.norm_sub_le (by payfund [h.span_pos]) le_rfl (convex_univ) trivial trivial).trans ?_
  rw [show z.point d y 2 - z.x 2 = span d * y 0 by simp [PatchRead.point, wire]]
  payfund [this, h.span_pos]

lemma speed {t} (ht : t ∈ sheet d) :
    0 ≤ (z.schedule d).σ t ∧ (z.schedule d).σ t ≤ d.p.tierBudget 176000 := by
  dsimp only [schedule]
  constructor <;> payfund [h.coeff ht z.x, h.depth_pos ht, h.ratio ht]

lemma solvent {t} (ht : t ∈ sheet d) (le : d.b - t ≤ d.p.geo⁻¹) :
    (d.p.tierBudget 154000)⁻¹ ≤ (z.schedule d).σ t := by
  have sub : sheet d ⊆ Icc release d.f := Icc_subset_Icc h.rig.rg h.rig.bf
  have near := h.rig.clock.ratio (convex_Icc ..) (sub ht) (sub h.right) (by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    payfund [le, sub_nonneg.mpr ht.2])
  dsimp only [schedule]
  payfund [near, h.rig.r_early ht, h.rig.r_at_b, h.coeff ht z.x]

open intervalIntegral _root_.MeasureTheory

lemma healthy : Healthy d.p (z.schedule d) := by
  have depth_cont : ContinuousOn (depth d) (sheet d) :=
    (continuousOn_const.mul (h.rig.clock.smooth.continuous.continuousOn.pow 2)).inv₀
      fun t ht => by change d.p.V * d.R t ^ 2 ≠ 0; payfund [h.rig.r_early ht]
  have ct : ContinuousOn (z.schedule d).σ (sheet d) :=
    (GraphOp.cont_time h.prep.diffusivity_cx (z.x 2)).mul ((depth_cont.div_const _).pow 2)
  refine ⟨h.rig.gb, (sub_le_sub (h.rig.bf.trans h.rig.needle.end_time) h.rig.rg).trans
    (by norm_num [release]), ct, fun _ ht => h.speed ht, ?_⟩
  have l : d.g ≤ d.b - d.p.geo⁻¹ := le_sub_comm.mp h.rig.timing.early
  have r : d.b - d.p.geo⁻¹ ≤ d.b := sub_le_self _ (by payfund [])
  have sub : Icc (d.b - d.p.geo⁻¹) d.b ⊆ sheet d := Icc_subset_Icc l le_rfl
  refine le_trans ?_ (integral_mono_interval l r le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.speed (Ioc_subset_Icc_self ht)).1)
    (ct.intervalIntegrable_of_Icc h.rig.gb))
  refine le_trans ?_ (integral_mono_on r intervalIntegrable_const
    ((ct.mono sub).intervalIntegrable_of_Icc r)
    (fun _ ht => h.solvent (sub ht) (sub_le_comm.mp ht.1)))
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
  payfund []

end

/-! ## Vertical heat residual -/

section
variable {t : ℝ} {y : Y}

lemma message_jets (x) :
    DJetAt (level 15 k) (seedRadius d) z.message x (d.p.tierBudget 171000) :=
  ((h.target x trivial).map embed).weaken
    (mul_le_of_le_one_left (by payfund []) embed_le)

lemma message_two (x) : DJetAt 2 (seedRadius d) z.message x (d.p.tierBudget 171000) :=
  (h.message_jets x).order (by unfold level; omega)

lemma message_smooth (x) : ContDiffAt ℝ 2 z.message x :=
  (h.message_two x).smooth (by payfund [])

lemma excess_cx : SpatialContDiffOn 2 z.excess (sheet d ×ˢ (z.op d).win 3) :=
  h.cx.sub (cxOn_space fun _ x _ => h.message_smooth x)

lemma record_cx : SpatialContDiffOn 2 (z.record d) (sheet d ×ˢ patch (4 * wide d.p)) :=
  (cxOn_param ((h.prep.fund_cont d.b).comp continuous_fst).continuousOn).clm_apply
    (h.excess_cx.comp (cxOn_space fun _ _ _ => wire_smooth.contDiffAt)
      (fun _ m => ⟨m.1, box_mono (by norm_num) (h.point m.2)⟩))

lemma excess_jets (ht : t ∈ sheet d) (hy : y ∈ patch (4 * wide d.p)) :
    DJetAt (level 15 k) (depth d t) (z.excess t) (z.point d y) (d.p.E ^ 600) :=
  ((h.jets t ht _ (z.j.sub (by norm_num) (h.point_hot hy))).sub
    ((h.message_jets _).resize (by payfund [h.rig.r_early ht]))).weaken (by payfund [])

lemma second_size (ht : t ∈ sheet d) (hy : y ∈ patch (4 * wide d.p)) :
    depth d t ^ 2 * ‖second (z.excess t) (z.point d y)‖ ≤ 2 * d.p.E ^ 600 :=
  second_est (h.depth_pos ht) ((h.excess_jets ht hy).order (by unfold level; omega))

lemma contract (ht : t ∈ sheet d) (v : GS) :
    ‖z.weight d t v‖ ≤ ‖v‖ :=
  ((z.weight d t).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h.prep.fund_contract ht.2))

lemma record_size (ht : t ∈ sheet d) (hy : y ∈ patch (4 * wide d.p)) :
    ‖z.record d t y‖ ≤ d.p.E ^ 600 :=
  (h.contract ht _).trans (h.excess_jets ht hy).norm_le

lemma last : z.record d d.b = fun y => z.excess d.b (wire z.x (span d) y) :=
  funext fun y => by rw [PatchRead.record, weight, h.prep.fund_same]; rfl

lemma final :
    JetBoundOn (2 * level 6 k) 1 1 (z.record d d.b) (patch (4 * wide d.p)) (d.p.E ^ 600) := by
  rw [h.last]
  exact fun _ hy => wire_jet ((h.excess_jets h.right hy).order (by unfold level; omega))

lemma record_lap (ht : t ∈ sheet d) (hy : y ∈ patch (4 * wide d.p)) :
    (z.schedule d).σ t • coordLaplacian (z.record d t) y =
      z.weight d t ((z.coeff d t z.x * depth d t ^ 2) • second (z.excess t) (z.point d y)) := by
  have smooth := h.excess_cx.smooth
    (show (t, z.point d y) ∈ _ from ⟨ht, box_mono (by norm_num) (h.point hy)⟩)
  change ContDiffAt ℝ 2 _ (wire _ _ _) at smooth
  have cost : (z.schedule d).σ t * span d ^ 2 = z.coeff d t z.x * depth d t ^ 2 := by
    dsimp [schedule]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h.span_pos.ne')]
  unfold record PatchRead.point
  rw [coordLaplacian_clm, wire_lap smooth, ← map_smul, smul_smul, cost]
  exact smooth.comp y wire_smooth.contDiffAt

lemma excess_deriv (ht : t ∈ Ico d.g d.b) (hy : y ∈ patch (4 * wide d.p)) :
    let x := z.point d y
    ∃ e : GS, ‖e‖ ≤ residual d.p ∧ HasDerivWithinAt (fun a => z.excess a x)
      ((z.coeff d t z.x * depth d t ^ 2) • second (z.excess t) x -
        (z.op d).damp t (z.excess t x) + e) (Ici t) t := by
  intro x
  have time : t ∈ sheet d := Ico_subset_Icc_self ht
  obtain ⟨e, le, der⟩ := h.deriv t ht x (box_mono (by norm_num) (h.point hy))
  -- Freezing and subtracting the static message: both errors see two
  -- vertical derivatives, and the message itself does not damp.
  refine ⟨((z.coeff d t x - z.coeff d t z.x) * depth d t ^ 2) • second (z.excess t) x +
      (z.coeff d t x * depth d t ^ 2) • second z.message x + e, ?_, ?_⟩
  · dsimp only [x]
    payfund [h.coeff_diff time hy, h.coeff time (z.point d y),
      h.rig.r_early time, h.second_size time hy,
      second_est (by payfund []) (h.message_two (z.point d y)), le]
  · have smooth : ContDiffAt ℝ 2 (z.f t) x :=
      h.cx.smooth ⟨time, box_mono (by norm_num) (h.point hy)⟩
    have zero : (z.op d).damp t (z.message x) = 0 := by
      ext i; exact undamped _ t (z.L x) i
    rw [PatchRead.excess, second_sub smooth (h.message_smooth x), Pi.sub_apply, map_sub, zero,
      sub_mul, sub_smul]
    simp only [smul_sub]
    change HasDerivWithinAt _ ((z.coeff d t x * depth d t ^ 2) • _ - _ + _) _ _ at der
    exact (der.sub_const (z.message x)).congr_deriv (by abel)

lemma diffuses : Diffuses (z.schedule d) (4 * wide d.p) (residual d.p) (z.record d) where
  cx := h.record_cx
  deriv t ht y hy := by
    have time : t ∈ sheet d := Ico_subset_Icc_self ht
    obtain ⟨e, le, der⟩ := h.excess_deriv ht hy
    refine ⟨_, (h.contract time _).trans le, ?_⟩
    rw [h.record_lap time hy]
    refine ((h.prep.fund_deriv ht d.b).clm_apply der).congr_deriv ?_
    simp only [weight, ContinuousLinearMap.comp_apply, map_add, map_sub]
    abel

end

/-! ## Initial averages give final jet recovery -/

open intervalIntegral

lemma weight_g (i : Fin 10) (v : GS) :
    z.weight d d.g v i = (d.R d.b / d.R d.g) ^ GS.power i * v i := by
  change (z.op d).scale d.b i * (((z.op d).scale d.g i)⁻¹ * v i) = _
  rw [GraphOp.scale, GraphOp.scale,
    ite_eq_right (show ¬(z.op d).fast = true by change ¬false = true; decide),
    ite_eq_right (show ¬(z.op d).fast = true by change ¬false = true; decide)]
  rw [GraphOp.clamp_eq (p := z.op d) h.left, GraphOp.clamp_eq (p := z.op d) h.right]
  rw [Real.div_rpow (by payfund [h.rig.r_at_b]) (by payfund [h.rig.r_at_g]),
    div_eq_mul_inv, mul_assoc]
  rfl

lemma drop {v : GS} (hv : ‖v‖ ≤ d.p.E ^ 600)
    (hs : ‖select v‖ ≤ d.p.D ^ (0.39:ℝ)) :
    ‖z.weight d d.g v‖ ≤ d.p.D ^ (0.38:ℝ) := by
  have pt (i : Fin 10) : |z.weight d d.g v i| ≤ d.p.D ^ (0.39:ℝ) := by
    rw [h.weight_g]
    rcases weighted_slot i with flat | damp
    · rw [flat.1, Real.rpow_zero, one_mul, ← flat.2 v]
      exact (PiLp.norm_apply_le _ _).trans ((norm_embed _).le.trans hs)
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg
        (by payfund [h.rig.r_at_b, h.rig.r_at_g]) _)]
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
        (by payfund [h.rig.r_at_b, h.rig.r_at_g])
        (by payfund [h.rig.r_at_b, h.rig.r_at_g]) damp.1) (abs_nonneg _)).trans ?_
      payfund [h.rig.r_at_b, h.rig.r_at_g, show |v i| ≤ _ from (PiLp.norm_apply_le _ _).trans hv]
  refine (norm_le_sum_coord _).trans ((Finset.sum_le_sum (fun i _ => pt i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  payfund []

lemma average (y) (hy : y ∈ patch (3 * wide d.p)) :
    ‖∫ r in 0..1, z.record d d.g (tap d.p y r)‖ ≤ d.p.D ^ (0.38:ℝ) := by
  have path (r) : z.point d (tap d.p y r) =
      z.point d y + (span d * slot d.p * r) • ez := by
    simp [PatchRead.point, wire, tap, mul_add, add_smul, mul_assoc, add_assoc]
  have cont : ContinuousOn (fun r => z.excess d.g (z.point d (tap d.p y r))) (Icc (0:ℝ) 1) :=
    h.excess_cx.continuousOn.comp (f := fun r => (d.g, z.point d (tap d.p y r)))
      (continuousOn_const.prodMk (by simp_rw [path]; fun_prop))
      (fun _ hr => ⟨h.left, box_mono (by norm_num) (h.point (tap_mem hy hr))⟩)
  have ig := cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  unfold record
  rw [ContinuousLinearMap.intervalIntegral_comp_comm _ ig]
  refine h.drop ?_ ?_
  · refine (norm_integral_le_of_norm_le_const (fun r hr =>
      (h.excess_jets h.left (tap_mem hy ?_)).norm_le)).trans (by simp)
    exact Ioc_subset_Icc_self (by simpa using hr)
  rw [← select.intervalIntegral_comp_comm ig]
  simp only [PatchRead.excess, Pi.sub_apply, map_sub,
    message, Function.comp_apply, select_embed, path]
  have hp : 0 < span d * slot d.p := by payfund [h.span_pos]
  let A := fun r : ℝ => select (z.f d.g (z.point d y + r • ez)) - z.L (z.point d y + r • ez)
  change ‖∫ r in 0..1, A (span d * slot d.p * r)‖ ≤ _
  rw [integral_comp_mul_left _ hp.ne', mul_zero, mul_one, norm_smul]
  refine (mul_le_mul_of_nonneg_left (h.report _ (h.point_hot (patch_mono (by payfund []) hy))
    _ ⟨hp.le, by payfund [h.rig.r_at_b]⟩) (norm_nonneg _)).trans ?_
  payfund [h.rig.r_at_b]

lemma resolves (criterion : Criterion d.p (level 6 k)) :
    Column (level 6 k) (span d) (z.f d.b - embed ∘ z.L) z.x (d.p.D ^ (0.20:ℝ)) := by
  have thaw : JetBoundAt (level 6 k) 1 1 (z.record d d.b) 0 (d.p.D ^ (0.25:ℝ)) :=
    criterion ⟨h.healthy, h.diffuses, fun _ ht _ hy => h.record_size ht hy, h.average, h.final⟩
  unfold Column
  refine JetBoundAt.weaken ?_ (show d.p.D ^ (0.25:ℝ) ≤ _ by payfund [])
  let L : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ (unitVec 0)
  rw [h.last, ← map_zero L] at thaw
  simpa [wire, L, excess, message] using thaw.precomp L (r := 1) (by simp [L])

end Good
end PatchRead
end Cooling

/-! ## The checkpoint cooling rule -/

open Cooling

public theorem coolTheory [AdmissionTheory] [ImpulseTheory] : CoolTheory where
  cool k := by
    obtain ⟨C, lead⟩ := leading
    filter_upwards [AdmissionTheory.admitLeg k C,
      VerticalHeat.criterion (level 6 k) (by unfold level; omega)] with p report thaw
    rintro d rfl hd j u s f g play jets i L target message x hx
    have patch := report d rfl hd play x (j.sub (by norm_num) hx)
      (PatchRead.cap d) ⟨le_rfl, by payfund []⟩
    have small : ∀ t ∈ PatchRead.sheet d, ∀ r : Eye, DJetOn 4 (depth d t) (r.state d.p g u t)
        (box x (j.width d) 3) (PatchRead.budget d) := by
      intro t ht r
      exact (((jets r t ht).subset (j.shift hd hx (by norm_num))).order
        (by unfold level; omega)).weaken (by payfund [])
    have op := lead patch fun t ht =>
      ⟨fun b => small t ht (.side b), small t ht .sec⟩
    let z : PatchRead := ⟨j, x, input d j (cooling d) true u s f, i.state d.p g u, L⟩
    have h : z.Good d k :=
      ⟨op d.p rfl i, hd, hx, jets i, target, message⟩
    exact h.resolves thaw

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
