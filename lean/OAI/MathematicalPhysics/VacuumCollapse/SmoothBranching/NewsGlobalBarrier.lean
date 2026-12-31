module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shrinking spacelike barriers along a cone

For CLK §NU3: as there, we want a spacelike level set inside any
thin collar of the past cone. In our single cone chart,
we can use Q = t²−r² as defining function throughout.
A product Q exp(h(t)) with suitably fast growth works.

* For the non-strict part of causality, on the face, we use the ruling
  and normal condition of a marked collar: the lowered null generator
  there is proportional to dQ.
* Just inside, compare any future causal vector to one at its face foot
  (project at fixed x). One need only add a timelike velocity of size
  O((t−r)v₀), by local speed, metric C¹ and uniform strictness of negative
  inner product with a fixed timelike field, normalizing v₀. Evaluating dQ
  gives a gain of r at the face foot. Thus `−dQ(v) ≤ C Q v₀`, valid
  uniformly near each face point—even the vertex.
* Consequently multiplication by exp(h(t)) with h' > C gives strict
  temporality. Choose both h and h' sufficiently large to do so on the
  collar (where the resulting function is ≤ 2). Only bounds on compact
  cone caps are needed. See `BarrierGeometry.exists_barrier`.
* This construction also gives a *radial* sign. Combined with a cutoff
  in t for compact support this gives the `Cut` conditions used in local
  uniqueness; see `News.Collar.Valid.barrier_collar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

open scoped Matrix Matrix.Norms.Elementwise

@[expose] public section
noncomputable section
section
namespace NP
open Cone.Extensions SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

/-! ## Rapid growth -/

open Real in
/-- A smooth function whose value and derivative can be made as large as
we wish on each strip [n, n + 1]. -/
private theorem rapid (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      ∀ (n : ℕ) (x : ℝ), n ≤ x → c n ≤ h x ∧ c n ≤ deriv h x := by
  let f (x : ℝ) (n : ℕ) := c n * smoothTransition (x + 1 - n)
  let g (x : ℝ) := ∑' n, f x n
  have eq (x : ℝ) (m : ℕ) (hm : x + 1 ≤ m) :
      g x = ∑ n ∈ Finset.range m, f x n := tsum_eq_sum fun n hn => by
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr
      (not_lt.mp (mt Finset.mem_range.mpr hn))
    simp only [f, smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hm.trans hmn)), mul_zero]
  have cd : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun x => by
    obtain ⟨m, hm⟩ := exists_nat_gt (x + 1)
    have eq' : g =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range m, f y n := by
      filter_upwards [gt_mem_nhds (lt_sub_iff_add_lt.mpr hm)] with y hy
      exact eq y m (lt_sub_iff_add_lt.mp hy).le
    apply ContDiffAt.congr_of_eventuallyEq _ eq'
    apply ContDiff.contDiffAt
    exact ContDiff.sum fun n _ => contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).sub contDiff_const))
  have mono : Monotone g := by
    intro x y h
    obtain ⟨m, hm⟩ := exists_nat_gt (y + 1)
    rw [eq y m hm.le, eq x m ((add_le_add_left h 1).trans hm.le)]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (by gcongr)) (hc n)
  refine ⟨fun x => (x + 1) * g x, (contDiff_id.add contDiff_const).mul cd, fun n x hx => ?_⟩
  have hx' : 0 ≤ x := n.cast_nonneg.trans hx
  have h : c n ≤ g x := by
    obtain ⟨m, hm⟩ := exists_nat_gt (x + 1)
    rw [eq x m hm.le]
    have hnm : n < m := Nat.cast_lt.mp (hx.trans_lt ((lt_add_one x).trans hm))
    have hi : 1 ≤ x + 1 - n := by linarith only [hx]
    calc c n = f x n := by simp only [f, smoothTransition.one_of_one_le hi, mul_one]
         _ ≤ _ := Finset.single_le_sum (f := f x)
            (fun i _ => mul_nonneg (hc i) (smoothTransition.nonneg _))
            (Finset.mem_range.mpr hnm)
  constructor
  · exact h.trans (le_mul_of_one_le_left ((hc n).trans h) (le_add_of_nonneg_left hx'))
  · have dg := (cd.differentiable (by simp) x).hasDerivAt
    rw [(((hasDerivAt_id' x).add_const 1).fun_mul dg).deriv, one_mul]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) mono.deriv_nonneg))

/-! ## Cone speed comparison -/

/-- Lipschitz control of the future causal cone under perturbation. -/
private theorem perturb {c : Cone 4} (hc : c.Good) {e : V 4} (he : c.time e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p : Cone 4 × Cone 4 in 𝓝 (c, c), ∀ v δ, p.1.causal v →
      K * ‖p.2.g - p.1.g‖ * ‖v‖ ≤ δ → p.2.causal (v + δ • e) := by
  obtain ⟨k, hk, h⟩ := (hc.temporal_lower.mpr he).eventually_speed
  have h₁ : Tendsto Prod.fst (𝓝 (c, c)) (𝓝 c) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd (𝓝 (c, c)) (𝓝 c) := continuous_snd.tendsto _
  have h' := (h₁.prodMk_nhds (h₂.cone_g.matrix_mulVec tendsto_const_nhds).neg).eventually h
  refine ⟨16 * k, by positivity, ?_⟩
  filter_upwards [h', h₂.eventually_good hc, h₂.eventually_time_const he]
    with p cross good te v δ hv hδ
  have cross' := cross v hv
  change ‖v‖ ≤ k * ((-(p.2.g *ᵥ e)) ⬝ᵥ v) at cross'
  rw [neg_dotProduct, ← bil_eq_dot good.isSymm] at cross'
  have xneg : bil p.2.g e v ≤ 0 :=
    neg_nonneg.mp (nonneg_of_mul_nonneg_right ((norm_nonneg v).trans cross') hk)
  have hδ' : 0 ≤ δ := le_trans (by positivity) hδ
  have nege := (good.bil_time te te).le
  rw [good.causal_iff te]
  constructor
  · have ev : bil p.2.g v v ≤ δ * -bil p.2.g e v := calc
      _ ≤ bil (p.2.g - p.1.g) v v := by
        rw [sub_bil, sub_eq_add_neg]
        exact le_add_of_nonneg_right (neg_nonneg.mpr hv.1)
      _ ≤ (↑(4 : ℕ) : ℝ) ^ 2 * ‖p.2.g - p.1.g‖ * ‖v‖ * ‖v‖ :=
        (le_abs_self _).trans (abs_bil_le ..)
      _ ≤ _ * (k * -bil p.2.g e v) := mul_le_mul_of_nonneg_left cross' (by positivity)
      _ = (16 * k * ‖p.2.g - p.1.g‖ * ‖v‖) * -bil p.2.g e v := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ (neg_nonneg.mpr xneg)
    rw [bil_add_self good.isSymm, bil_smul_right, good.isSymm.bil_comm v e, bil_smul_smul]
    refine add_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) nege)
    linarith only [ev, mul_nonpos_of_nonneg_of_nonpos hδ' xneg]
  · rw [bil_add_right, bil_smul_right]
    exact add_nonpos xneg (mul_nonpos_of_nonneg_of_nonpos hδ' nege)

/-! ## Cone depth estimate -/

private def Q (z : V 4) : ℝ := (z 0) ^ 2 - rad (sp z) ^ 2

private theorem cd_Q : ContDiff ℝ ∞ Q :=
  ((contDiff_apply ℝ ℝ 0).pow _).sub (contDiff_sq_rad.comp contDiff_sp)

variable {z : V 4}

private theorem Q_fact (z : V 4) :
    Q z = (z 0 - rad (sp z)) * (z 0 + rad (sp z)) := by unfold Q; ring

private theorem Q_zero (hz : z ∈ scri) : Q z = 0 := by
  rw [Q_fact, hz.1, sub_self, zero_mul]

private theorem Q_pos (hz : z ∈ inside) : 0 < Q z := by
  rw [Q_fact]
  exact mul_pos (sub_pos.mpr hz.1)
    (add_pos_of_pos_of_nonneg ((rad_nonneg _).trans_lt hz.1) (rad_nonneg _))

private theorem dQ (z v : V 4) :
    fderiv ℝ Q z v = 2 * (z 0 * v 0 - sp z ⬝ᵥ sp v) := by
  have ht := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have hs : HasFDerivAt sp (spCLM 3) z := (spCLM 3).hasFDerivAt
  have hr := (contDiff_sq_rad (k := 1)).differentiable (by simp) (sp z)
  have h := (ht.pow 2).sub (hr.hasFDerivAt.comp z hs)
  rw [show fderiv ℝ Q z = _ from h.fderiv, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, fderiv_sq_rad]
  change (2 • z 0 ^ (2 - 1 : ℕ)) * v 0 - 2 * (sp z ⬝ᵥ sp v) = _
  rw [two_smul ℕ, show 2 - 1 = (1 : ℕ) from rfl, pow_one]
  ring

private theorem dQ_radial (z : V 4) : fderiv ℝ Q z z = 2 * Q z := by
  rw [dQ, Q, rad_sq, sq]

/-- Cone-chart hypotheses for the barrier argument. -/
structure BarrierGeometry (g : V 4 → Mat 4 4) (S : Set (V 4)) : Prop where
  isOpen : IsOpen S
  cover : scri ⊆ S
  sliced : ∀ z ∈ S, Sliced (g z)
  cd : ∀ z ∈ S, ContDiffAt ℝ 1 g z
  sign : ∀ z ∈ scri, ∀ v, (Cone.ofSlice (g z)).causal v → sp z ⬝ᵥ sp v ≤ z 0 * v 0

variable {g : V 4 → Mat 4 4} {S : Set (V 4)}

/-- One may move a velocity from x to y by adding an error
K d(y, x) v₀ e; this estimate holds locally uniformly. -/
private theorem BarrierGeometry.move (h : BarrierGeometry g S) (hz : z ∈ S) :
    ∃ (e : V 4) (K : ℝ), 0 ≤ K ∧ ∀ᶠ p in 𝓝 (z, z), ∀ v, (Cone.ofSlice (g p.1)).causal v →
      (Cone.ofSlice (g p.2)).causal (v + (K * dist p.2 p.1 * v 0) • e) := by
  obtain ⟨e, he⟩ := (h.sliced _ hz).good.exists_time
  obtain ⟨k, hk, pk⟩ := perturb (h.sliced _ hz).good he
  obtain ⟨L, u, hu, hL⟩ := (h.cd _ hz).exists_lipschitzOnWith
  have ht := (h.sliced _ hz).temporal
  obtain ⟨m, hm, pm⟩ := ht.eventually_speed
  refine ⟨e, k * L * m, by positivity, ?_⟩
  have hc : ContinuousAt (fun x => Cone.ofSlice (g x)) z :=
    (h.cd z hz).continuousAt.tendsto.cone_ofSlice (h.sliced _ hz)
      (Eventually.mono (h.isOpen.mem_nhds hz) fun x hx => (h.sliced x hx).isSymm)
  have f := continuous_fst.tendsto (z, z)
  have g' := continuous_snd.tendsto (z, z)
  have cf := hc.tendsto.comp f
  have cg := hc.tendsto.comp g'
  filter_upwards [f hu, g' hu, (cf.prodMk_nhds cg).eventually pk,
    (cf.prodMk_nhds tendsto_const_nhds).eventually pm] with p hp hp' hk' hm' v hv
  have sv := hm' v hv
  change ‖v‖ ≤ m * (Pi.single 0 1 ⬝ᵥ v) at sv
  rw [single_dotProduct, one_mul] at sv
  apply hk' v _ hv
  rw [← dist_eq_norm]
  calc _ ≤ k * (L * dist p.2 p.1) * (m * v 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hL.dist_le_mul _ hp' _ hp) hk.le)
            sv (norm_nonneg v) (by positivity)
       _ = _ := by ring

private theorem BarrierGeometry.local_bound (h : BarrierGeometry g S) (hz : z ∈ scri) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 z, x ∈ inside → ∀ v, (Cone.ofSlice (g x)).causal v → 0 ≤ v 0 →
      -fderiv ℝ Q x v ≤ C * Q x * v 0 := by
  obtain ⟨e, K, hK, he⟩ := h.move (h.cover hz)
  let foot (x : V 4) := tx (rad (sp x)) (sp x)
  have e0 : foot z = z := by unfold foot; rw [hz.1, tx_sp]
  have hf : Tendsto foot (𝓝 z) (𝓝 z) := by
    nth_rw 2 [← e0]
    exact ((continuous_rad.comp continuous_sp).tx continuous_sp).tendsto _
  let b := |e 0| + rad (sp e)
  have hb : 0 ≤ b := add_nonneg (abs_nonneg _) (rad_nonneg _)
  refine ⟨2 * K * b, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds hf).eventually he] with x hx hxi v hv hv0
  let r := rad (sp x)
  have ht : 0 ≤ x 0 := (rad_nonneg _).trans hxi.1.le
  have hd : dist (foot x) x = x 0 - r := by
    calc _ = dist (tx (x 0) (sp x)) (tx r (sp x)) := by rw [tx_sp]; exact dist_comm ..
         _ = _ := by
           rw [dist_tx, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
             abs_of_nonneg (sub_nonneg.mpr hxi.1.le)]
  have foot_zero : foot x 0 = rad (sp x) := tx_zero ..
  have he' : fderiv ℝ Q (foot x) e ≤ 2 * b * r := by
    have := neg_le_abs (sp x ⬝ᵥ sp e) |>.trans (abs_dotProduct_le ..)
    rw [dQ, sp_tx, foot_zero]
    dsimp [b, r]
    linarith only [this, mul_le_mul_of_nonneg_left (le_abs_self (e 0)) (rad_nonneg (sp x))]
  let δ := K * dist (foot x) x * v 0
  have hm : foot x ∈ scri := by
    refine ⟨?_, ?_⟩
    · rw [sp_tx, foot_zero]
    · rw [foot_zero]; exact hxi.1.trans hxi.2
  have hu : 0 ≤ fderiv ℝ Q (foot x) (v + δ • e) := by
    rw [dQ]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h.sign _ hm _ (hx _ hv)))
  calc
    _ ≤ -fderiv ℝ Q (foot x) v := by
      rw [dQ, dQ, sp_tx, foot_zero, neg_le_neg_iff]
      gcongr
      exact hxi.1.le
    _ ≤ δ * fderiv ℝ Q (foot x) e := by
      rwa [neg_le_iff_add_nonneg', ← smul_eq_mul, ← map_smul, ← map_add]
    _ ≤ δ * (2 * b * (x 0 + r)) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold δ; positivity)
      apply he'.trans
      gcongr
      exact le_add_of_nonneg_left ht
    _ = _ := by dsimp [δ]; rw [hd, Q_fact]; ring

private theorem cone_norm_le (hz : rad (sp z) ≤ z 0) : ‖z‖ ≤ z 0 := by
  calc ‖z‖ = ‖tx (z 0) (sp z)‖ := by rw [tx_sp]
       _ ≤ _ := by
         rw [norm_tx, Real.norm_of_nonneg ((rad_nonneg _).trans hz)]
         exact max_le le_rfl ((norm_le_rad _).trans hz)

theorem compact_cap (t : ℝ) : IsCompact {z : V 4 | rad (sp z) ≤ z 0 ∧ z 0 ≤ t} := by
  refine (isCompact_closedBall (0 : V 4) t).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  · rintro z ⟨hz, ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (cone_norm_le hz).trans ht

private theorem BarrierGeometry.uniform (h : BarrierGeometry g S) {t : ℝ} (ht : t < topTime) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (z ∈ inside ∧ z 0 ≤ t ∧ Q z * C ≤ 2) →
      z ∈ S ∧ ∀ v, (Cone.ofSlice (g z)).causal v → 0 ≤ v 0 → -fderiv ℝ Q z v ≤ C * Q z * v 0 := by
  refine Filter.Eventually.exists ((eventually_gt_atTop 0).and ?_)
  refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun hx => ?_
  have hcap := hx.mono fun i hi => And.intro hi.1.1.le hi.2.1
  obtain ⟨z, ⟨hz, hzt⟩, hz'⟩ := compact_lim (compact_cap t) hcap
  have hzcone : z ∈ scri := by
    refine ⟨?_, hzt.trans_lt ht⟩
    by_contra hn
    have hp := Q_pos (z := z) ⟨hz.lt_of_ne hn, hzt.trans_lt ht⟩
    have hm := Tendsto.pos_mul_atTop hp ((cd_Q.continuous.tendsto z).comp hz')
      (tendsto_id.mono_left hu)
    obtain ⟨_, h1, h2⟩ := (hx.and (hm.eventually (eventually_gt_atTop 2))).exists
    exact h1.2.2.not_gt h2
  obtain ⟨K, hK⟩ := h.local_bound hzcone
  have ge : ∀ᶠ i in u, K ≤ i := hu (eventually_ge_atTop K)
  filter_upwards [hx, hz' (h.isOpen.mem_nhds (h.cover hzcone)), hz'.eventually hK, ge]
    with i hi hm hb hg
  refine ⟨hm, fun v hv hv0 => (hb hi.1 v hv hv0).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (Q_pos hi.1).le) hv0)⟩

/-! ## The barrier -/

/-- Properties of the barrier L. The collar is L < 1. We'll use
L + t = topTime for the Cauchy level, so a causal curve starting in L + t<topTime
cannot accumulate at t=topTime before crossing the level.

The radial monotonicity facilitates both collar connectedness and
a separate energy cutoff. -/
structure IsBarrier (g : V 4 → Mat 4 4) (S : Set (V 4)) (L : V 4 → ℝ) : Prop where
  cd : ∀ z, z 0 < topTime → ContDiffAt ℝ ∞ L z
  zero : ∀ z ∈ scri, L z = 0
  pos : ∀ z ∈ inside, 0 < L z
  radial : ∀ z ∈ inside, 0 < fderiv ℝ L z z
  mem : ∀ z ∈ inside, L z ≤ 2 → z ∈ S
  time : ∀ z ∈ inside, L z ≤ 2 →
    ∀ v, (Cone.ofSlice (g z)).causal v → v ≠ 0 → 0 < fderiv ℝ L z v

private theorem BarrierGeometry.growth (h : BarrierGeometry g S) :
    ∃ b : ℝ → ℝ,
      (∀ t, t < topTime → ContDiffAt ℝ ∞ b t) ∧
      ∀ z ∈ inside, 0 < deriv b (z 0) ∧
        (Q z * b (z 0) ≤ 2 →
          z ∈ S ∧ ∀ v, (Cone.ofSlice (g z)).causal v → v ≠ 0 →
            -fderiv ℝ Q z v < deriv b (z 0) * Q z * v 0) := by
  let t (n : ℕ) : ℝ := topTime - (n + 1 : ℝ)⁻¹
  have ht (n) : t n < topTime := sub_lt_self _ (by positivity)
  choose C Cp Ch using fun n => h.uniform (ht n)
  obtain ⟨g, hg, r⟩ := rapid C (fun n => (Cp n).le)
  let T (u : ℝ) := (topTime - u)⁻¹
  refine ⟨g ∘ T, fun u hu => ?_, fun z hz => ?_⟩
  · exact hg.contDiffAt.comp _ ((contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr hu).ne')
  let u := z 0
  have p : 0 < topTime - u := sub_pos.mpr hz.2
  have q : topTime - u < 1 :=
    (sub_le_self _ ((rad_nonneg _).trans hz.1.le)).trans_lt (by norm_num [topTime])
  let n := ⌊T u⌋₊
  have un : u ≤ t n := by
    unfold t
    rw [le_sub_comm]
    exact (inv_le_comm₀ (by positivity) p).mpr (Nat.lt_floor_add_one (T u)).le
  obtain ⟨hr, hr'⟩ := r n (T u) (Nat.floor_le (inv_nonneg.mpr p.le))
  have hd : C n < deriv (g ∘ T) u := by
    have ht' : HasDerivAt T (-(0 - 1) / (topTime - u) ^ 2) u :=
      ((hasDerivAt_const u topTime).sub (hasDerivAt_id' u)).inv p.ne'
    rw [((hg.differentiable (by simp) (T u)).hasDerivAt.comp u ht').deriv]
    suffices 1 < -(0 - 1) / (topTime - u) ^ 2 from hr'.trans_lt (lt_mul_of_one_lt_right
      ((Cp n).trans_le hr') this)
    rw [lt_div_iff₀ (sq_pos_of_pos p), one_mul]
    simpa using pow_lt_one₀ p.le q (show 2 ≠ 0 by decide)
  refine ⟨(Cp n).trans hd, fun small => ?_⟩
  obtain ⟨hm, hv⟩ := Ch n z ⟨hz, un, (mul_le_mul_of_nonneg_left hr (Q_pos hz).le).trans small⟩
  refine ⟨hm, fun v hv' hne => ?_⟩
  have hp := (h.sliced _ hm).causal_pos hv' hne
  exact (hv v hv' hp.le).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hd (Q_pos hz)) hp)

/-- Construct a temporal barrier in any cone-chart neighborhood. -/
theorem BarrierGeometry.exists_barrier (h : BarrierGeometry g S) :
    ∃ L, IsBarrier g S L := by
  obtain ⟨b, cd, pb⟩ := h.growth
  let L (z : V 4) := Q z * Real.exp (b (z 0))
  have small {z : V 4} (hz : z ∈ inside) (hle : L z ≤ 2) : Q z * b (z 0) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right
      zero_le_one)) (Q_pos hz).le).trans hle
  have pos {z : V 4} (hz : z ∈ inside) (v : V 4)
      (h : -fderiv ℝ Q z v < deriv b (z 0) * Q z * v 0) :
      0 < fderiv ℝ L z v := by
    have hQ := (cd_Q.differentiable (by simp) z).hasFDerivAt
    have hb := ((cd _ hz.2).differentiableAt (by simp)).hasDerivAt
    have hb' := HasFDerivAt.comp (f := fun y : V 4 => y 0) z hb.exp.hasFDerivAt
      (hasFDerivAt_apply 0 z)
    rw [show fderiv ℝ L z = _ from (hQ.mul hb').fderiv]
    change 0 < Q z * (v 0 * (Real.exp (b (z 0)) * deriv b (z 0))) +
      Real.exp (b (z 0)) * fderiv ℝ Q z v
    linear_combination (Real.exp (b (z 0))) * h
  refine ⟨L, {
    cd := fun z hz => cd_Q.contDiffAt.mul
      (((cd _ hz).comp z (contDiff_apply ℝ ℝ 0).contDiffAt).exp)
    zero := fun z hz => by simp only [L, Q_zero hz, zero_mul]
    pos := fun _ hz => mul_pos (Q_pos hz) (Real.exp_pos _)
    radial := ?_
    mem := fun z hz hle => ((pb z hz).2 (small hz hle)).1
    time := fun z hz hle v hv hne => pos hz v (((pb z hz).2 (small hz hle)).2 v hv hne) }⟩
  intro z hz
  apply pos hz z
  rw [dQ_radial]
  have hp := Q_pos hz
  have ht := (rad_nonneg _).trans_lt hz.1
  exact (neg_neg_of_pos (by positivity)).trans (mul_pos (mul_pos (pb z hz).1 hp) ht)

/-! ## Collar topology -/

def collar (L : V 4 → ℝ) : Set (V 4) := {z | z ∈ inside ∧ L z < 1}

namespace IsBarrier

variable {L : V 4 → ℝ}

theorem eventually_collar (h : IsBarrier g S L) (hz : z ∈ scri) :
    ∀ᶠ x in 𝓝 z, x ∈ inside → x ∈ collar L := by
  have := (h.cd _ hz.2).continuousAt.eventually
    (gt_mem_nhds (show L z < 1 by rw [h.zero z hz]; exact zero_lt_one))
  exact this.mono fun _ h hx => ⟨hx, h⟩

theorem collar_subset (h : IsBarrier g S L) : collar L ⊆ S :=
  fun z hz => h.mem z hz.1 (hz.2.le.trans (by norm_num))

theorem collar_open (h : IsBarrier g S L) : IsOpen (collar L) := by
  have hi : IsOpen inside :=
    (isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  exact isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (hi.mem_nhds hz.1)
    ((h.cd z hz.1.2).continuousAt (gt_mem_nhds hz.2))

private theorem convexInside : Convex ℝ inside := by
  rw [convex_iff_openSegment_subset]
  rintro x hx y hy _ ⟨a, b, ha, hb, he, rfl⟩
  constructor
  · rw [sp_add, sp_smul, sp_smul]
    apply (rad_add_le ..).trans_lt
    rw [rad_smul, rad_smul, abs_of_pos ha, abs_of_pos hb]
    exact add_lt_add (mul_lt_mul_of_pos_left hx.1 ha) (mul_lt_mul_of_pos_left hy.1 hb)
  · calc a * x 0 + b * y 0 < a * topTime + b * topTime :=
          add_lt_add (mul_lt_mul_of_pos_left hx.2 ha) (mul_lt_mul_of_pos_left hy.2 hb)
         _ = _ := by rw [← add_mul, he, one_mul]

private theorem radial_collar (h : IsBarrier g S L) (hz : z ∈ collar L) :
    MapsTo (fun t : ℝ => t • z) (Ioc 0 1) (collar L) := by
  have hi {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : t • z ∈ inside := by
    constructor
    · rw [sp_smul, rad_smul, abs_of_pos ht.1]
      exact mul_lt_mul_of_pos_left hz.1.1 ht.1
    · exact (mul_le_of_le_one_left ((rad_nonneg _).trans hz.1.1.le) ht.2).trans_lt hz.1.2
  have hd (t) (ht : t ∈ Ioc (0 : ℝ) 1) : HasDerivAt (fun s : ℝ => L (s • z))
      (fderiv ℝ L (t • z) z) t := by
    have hg := (hasDerivAt_id' t).smul_const z
    rw [one_smul] at hg
    exact ((h.cd _ (hi ht).2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg
  have mono : MonotoneOn (fun t : ℝ => L (t • z)) (Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro x hx
    have hs := (h.radial _ (hi (interior_subset hx))).le
    rw [map_smul, smul_eq_mul] at hs
    exact nonneg_of_mul_nonneg_right hs (interior_subset hx).1
  intro t ht
  exact ⟨hi ht, (mono ht (right_mem_Ioc.mpr zero_lt_one) ht.2).trans_lt
    (by simpa only [one_smul] using hz.2)⟩

theorem collar_preconnected (h : IsBarrier g S L) : IsPreconnected (collar L) := by
  have h0 : (0 : V 4) ∈ scri := ⟨by rw [sp_zero, rad_zero]; rfl, by norm_num [topTime]⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (h.eventually_collar h0)
  let W := inside ∩ Metric.ball 0 r
  have hw : W ⊆ collar L := fun _ hx => hb hx.2 hx.1
  have cw : IsPreconnected W := (convexInside.inter (convex_ball ..)).isPreconnected
  let P (x : V 4) := (fun t : ℝ => t • x) '' Ioc 0 1
  have cp x : IsPreconnected (P x) :=
    isPreconnected_Ioc.image _ ((continuous_id'.smul continuous_const).continuousOn)
  have ps {x} (hx : x ∈ collar L) : P x ⊆ collar L := (h.radial_collar hx).image_subset
  have xp x : x ∈ P x := ⟨1, right_mem_Ioc.mpr zero_lt_one, one_smul _ _⟩
  have hit {x} (hx : x ∈ collar L) : (W ∩ P x).Nonempty := by
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      have hcx : Continuous (fun t : ℝ => t • x) := continuous_id'.smul continuous_const
      have ht := hcx.tendsto 0
      rw [zero_smul] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, hb⟩ := (Eventually.and (Ioc_mem_nhdsGT zero_lt_one)
      (ht.eventually (Metric.ball_mem_nhds _ hr))).exists
    have hp : t • x ∈ P x := ⟨t, ht, rfl⟩
    exact ⟨_, ⟨(ps hx hp).1, hb⟩, hp⟩
  refine isPreconnected_of_forall_pair fun x hx y hy =>
    ⟨W ∪ P x ∪ P y, union_subset (union_subset hw (ps hx)) (ps hy),
      Or.inl (Or.inr (xp x)), Or.inr (xp y), ?_⟩
  exact ((cw.union' (hit hx) (cp _)).union'
    ((hit hy).mono fun _ hw => ⟨Or.inl hw.1, hw.2⟩) (cp _))

end IsBarrier

/-! ## Energy cutoff

We want a compactly supported nonnegative function, with causal and
radial derivatives nonpositive on the cone. We'll compose time and a
second level function with monotone cutoffs. A compactification step allows
us to control the domain only up to those levels. -/

open Real

private theorem dtransition {f : V 4 → ℝ} {z v : V 4} (df : DifferentiableAt ℝ f z)
    {k : ℝ} (hv : 0 ≤ fderiv ℝ f z v) :
    fderiv ℝ (fun x => smoothTransition (k - f x)) z v ≤ 0 := by
  have h := (smoothTransition.contDiff (n := 1)).differentiable (by simp) (k - f z)
  have he := h.hasDerivAt.comp_hasFDerivAt z (df.hasFDerivAt.const_sub k)
  rw [show fderiv ℝ (fun x => smoothTransition (k - f x)) z = _ from he.fderiv]
  exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
    (neg_nonpos.mpr hv)

variable {K : Set (V 4)}

/-- Criterion to construct an energy cutoff. On the relevant truncated set,
the levels of W should have the right orientation in a transition region. -/
lemma Cut.exists_level (W : V 4 → ℝ) (T : ℝ) (hK : K ⊆ cone)
    (hc : IsCompact {x ∈ K | x 0 ≤ T ∧ W x ≤ 0})
    (hw : ∀ x ∈ K, x 0 ≤ T → W x ≤ 0 →
      (∀ᶠ y in 𝓝 x, y ∈ cone → y ∈ K) ∧
      ContDiffAt ℝ 1 W x ∧
      (-1 ≤ W x → ∀ v, 0 ≤ v 0 → (bil (g x) v v ≤ 0 ∨ v = x) → 0 ≤ fderiv ℝ W x v))
    (hz : z ∈ K) (ht : z 0 < T) (hwz : W z < 0) :
    ∃ c, Cut K g c ∧ 0 < c z := by
  let H := {x ∈ K | x 0 ≤ T ∧ W x ≤ 0}
  let R := {y | (y ∈ cone → y ∈ K) ∧ ContDiffAt ℝ 1 W y}
  have hi : H ⊆ interior R := by
    rintro x ⟨hx, hxt, hxw⟩
    obtain ⟨h, e, _⟩ := hw x hx hxt hxw
    exact mem_interior_iff_mem_nhds.mpr (h.and (e.eventually (by simp)))
  obtain ⟨B, hBc, hH, hB⟩ := exists_compact_between hc isOpen_interior hi
  obtain ⟨b, hb, hb', hb0⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (V 4)) (n := 1) hc.isClosed hH
  have bd : ContDiff ℝ 1 b := contMDiff_iff_contDiff.mp b.contMDiff
  have b1 {x} (hx : x ∈ H) : ∀ᶠ y in 𝓝 x, b y = 1 := nhds_le_nhdsSet hx hb
  let f₁ (x : V 4) := smoothTransition (T - x 0)
  let f₂ (x : V 4) := smoothTransition (0 - W x)
  have d₁ : ContDiff ℝ 1 f₁ := smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_apply ℝ ℝ 0))
  have d₂ {x} (hx : x ∈ B) : ContDiffAt ℝ 1 f₂ x :=
    smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (interior_subset (hB hx)).2)
  let c (x : V 4) := b x * (f₁ x * f₂ x)
  have supp : Function.support c ⊆ B := fun x hx =>
    by_contra fun hn => hx (by simp only [c, hb' x hn, zero_mul])
  have ts : tsupport c ⊆ B := closure_minimal supp hBc.isClosed
  have nn x : 0 ≤ c x := mul_nonneg (hb0 x).1 (mul_nonneg
    (smoothTransition.nonneg _) (smoothTransition.nonneg _))
  have sg x (hx : x ∈ K) v (hv : 0 ≤ v 0) (hv' : bil (g x) v v ≤ 0 ∨ v = x) :
      fderiv ℝ c x v ≤ 0 := by
    by_cases hn : c x = 0
    · have m : IsLocalMin c x := Eventually.of_forall fun y => hn.trans_le (nn y)
      rw [m.fderiv_eq_zero]
      exact le_rfl
    have hp := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
    have t : x 0 ≤ T := le_of_not_ge fun h =>
      hp.1 (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
    have w : W x ≤ 0 := le_of_not_ge fun h =>
      hp.2 (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
    have eq : c =ᶠ[𝓝 x] fun y => f₁ y * f₂ y := by
      filter_upwards [b1 (show x ∈ H from ⟨hx, t, w⟩)] with y hy
      simp only [c, hy, one_mul]
    obtain ⟨_, dx, s⟩ := hw x hx t w
    rw [eq.fderiv_eq, fderiv_fun_mul (d₁.differentiable (by simp) x)
      ((d₂ (supp hn)).differentiableAt (by simp)),
      add_apply, smul_apply, smul_apply]
    apply add_nonpos <;> apply mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
    · rcases le_or_gt (-1) (W x) with h | h
      · exact dtransition (dx.differentiableAt (by simp)) (s h v hv hv')
      · have ef : f₂ =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [dx.continuousAt.eventually (gt_mem_nhds h)] with y hy
          exact smoothTransition.one_of_one_le (by linarith only [hy])
        rw [ef.fderiv_eq, fderiv_fun_const]
        exact le_rfl
    · have dt := hasFDerivAt_apply (𝕜 := ℝ) 0 x
      apply dtransition dt.differentiableAt
      rw [dt.fderiv]
      exact hv
  refine ⟨c, {
    cd := ?_
    nonneg := nn
    compact := HasCompactSupport.of_support_subset_isCompact hBc supp
    safe := fun _ hx => (interior_subset (hB (ts hx.2))).1 hx.1
    causal := fun x hx v hv hv0 => sg x hx v hv0 (.inl hv)
    radial := fun x hx => sg x hx x ((rad_nonneg _).trans (hK hx)) (.inr rfl)
  }, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport c
    · exact bd.contDiffAt.mul (d₁.contDiffAt.mul (d₂ (ts hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  · have h1 := (b1 (show z ∈ H from ⟨hz, ht.le, hwz.le⟩)).self_of_nhds
    exact mul_pos (h1.symm ▸ zero_lt_one) (mul_pos
      (smoothTransition.pos_of_pos (sub_pos.mpr ht))
      (smoothTransition.pos_of_pos (sub_pos.mpr hwz)))

lemma IsBarrier.compact {L : V 4 → ℝ} (h : IsBarrier g S L) {T : ℝ} (ht : T < topTime) (b : ℝ) :
    IsCompact {x | (x ∈ cone ∧ x 0 ≤ T) ∧ L x ≤ b} :=
  (compact_cap T).of_isClosed_subset ((compact_cap T).isClosed.isClosed_le
    (fun _ hx => (h.cd _ (hx.2.trans_lt ht)).continuousAt.continuousWithinAt)
    continuousOn_const) (fun _ hx => hx.1)

/-- Cut off at any point of scri, inside a cone-chart neighborhood. -/
theorem BarrierGeometry.cut (h : BarrierGeometry g S) (hK : K ⊆ cone)
    {b : ℝ} (hb : b ≤ topTime) (hs : ∀ x ∈ S, x ∈ cone → x 0 < b → x ∈ K)
    (hz : z ∈ scri) (hzb : z 0 < b) : ∃ c, Cut K g c ∧ 0 < c z := by
  obtain ⟨L, hL⟩ := h.exists_barrier
  obtain ⟨u, hzu, hub⟩ := exists_between hzb
  have hut := hub.trans_le hb
  have mem {x} (hx : x ∈ cone) (hxu : x 0 ≤ u) (hxL : L x ≤ 2) : x ∈ S := by
    have ht := hxu.trans_lt hut
    rcases lt_or_eq_of_le (show rad (sp x) ≤ x 0 from hx) with lt | e
    · exact hL.mem x ⟨lt, ht⟩ hxL
    · exact h.cover ⟨e, ht⟩
  refine Cut.exists_level (fun x => L x - 2) u hK ?_ ?_ (hs z (h.cover hz) hz.1.le hzb)
    hzu (sub_neg.mpr (by rw [hL.zero z hz]; norm_num))
  · convert hL.compact hut 2 using 1
    simp only [sub_nonpos]
    exact Subset.antisymm (fun _ hx => ⟨⟨hK hx.1, hx.2.1⟩, hx.2.2⟩)
      (fun _ hx => ⟨hs _ (mem hx.1.1 hx.1.2 hx.2) hx.1.1 (hx.1.2.trans_lt hub), hx.1.2, hx.2⟩)
  intro x hxK hxu hxW
  have hx := hK hxK
  have hxL := sub_nonpos.mp hxW
  have mx := mem hx hxu hxL
  have ht := hxu.trans_lt hut
  refine ⟨?_, ((hL.cd _ ht).of_le (by simp)).sub contDiffAt_const, ?_⟩
  · filter_upwards [h.isOpen.mem_nhds mx,
      (continuous_apply 0).tendsto x (gt_mem_nhds (hxu.trans_lt hub))]
      with y hy hyb h using hs y hy h hyb
  intro hx' v hv hv'
  have hi : x ∈ inside := by
    refine ⟨lt_of_le_of_ne hx ?_, ht⟩
    intro e
    have hx0 := hL.zero x ⟨e, ht⟩
    linarith only [hx', hx0]
  rw [fderiv_sub_const]
  rcases hv' with hv' | rfl
  · by_cases hne : v = 0
    · rw [hne, map_zero]
    exact (hL.time x hi hxL v ((h.sliced x mx).causal_iff.mpr ⟨hv', hv⟩) hne).le
  · exact (hL.radial _ hi).le

/-! ## Regular defining functions on the cone -/

variable {Ω : V 4 → ℝ}

/-- At regular face points, vanishing on scri determines the differential
from one component. -/
lemma conormal (hz : z ∈ scri) (hn : z ≠ 0) (hv : ∀ x ∈ scri, Ω x = 0)
    (hd : DifferentiableAt ℝ Ω z) (v : V 4) :
    fderiv ℝ Ω z v = (pd 0 Ω z / z 0) * (z 0 * v 0 - sp z ⬝ᵥ sp v) := by
  have ht : 0 < z 0 := (norm_pos_iff.mpr hn).trans_le (cone_norm_le hz.1.le)
  have hs : sp z ≠ 0 := rad_pos_iff.mp (by rwa [hz.1])
  let d := fderiv ℝ rad (sp z) (sp v)
  let x (t : ℝ) := sp z + t • sp v
  have x0 : x 0 = sp z := by simp [x]
  have dx : HasDerivAt x (sp v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (sp v)).const_add (sp z))
  have dr : HasDerivAt (rad ∘ x) d 0 :=
    (differentiableAt_rad hs).hasFDerivAt.comp_hasDerivAt_of_eq 0 dx x0.symm
  have hm : fderiv ℝ Ω z (tx d (sp v)) = 0 := by
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dr.tx dx) ?_).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq ?_)
    · simp only [Function.comp_apply, x0, hz.1, tx_sp]
    · have r0 : (rad ∘ x) 0 < topTime := by rw [Function.comp_apply, x0, hz.1]; exact hz.2
      filter_upwards [dr.continuousAt.eventually (gt_mem_nhds r0)] with t he
      exact hv _ ⟨by rw [sp_tx]; rfl, he⟩
  have eq : (v 0 - d) • Pi.single 0 (1 : ℝ) + tx d (sp v) = v := by
    rw [←tx_single_zero, ←tx_smul, ←tx_add, mul_one, sub_add_cancel, smul_zero, zero_add, tx_sp]
  calc
    _ = (v 0 - d) * pd 0 Ω z := by
      nth_rw 1 [←eq]
      rw [map_add, map_smul, hm, add_zero]
      rfl
    _ = _ := by
      unfold d
      rw [fderiv_rad hs, dir, smul_dotProduct, hz.1, smul_eq_mul]
      field_simp

lemma pd_pos (hz : z ∈ scri) (hn : z ≠ 0) (hv : ∀ x ∈ scri, Ω x = 0)
    (hp : ∀ᶠ x in 𝓝 z, x ∈ inside → 0 < Ω x)
    (hd : DifferentiableAt ℝ Ω z) (hne : fderiv ℝ Ω z ≠ 0) :
    0 < pd 0 Ω z := by
  apply lt_of_le_of_ne
  · have he := hasDerivAt_tx_left' (z 0) (sp z)
    apply ge_of_tendsto (hd.hasFDerivAt.comp_hasDerivAt_of_eq _ he
      (tx_sp z).symm).tendsto_slope_zero_right
    have ht : Tendsto (fun t => z 0 + t) (𝓝[>] 0) (𝓝 (z 0)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := z 0)).add
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    have hw := he.continuousAt.tendsto.comp ht
    rw [tx_sp] at hw
    filter_upwards [hw.eventually hp, ht.eventually (gt_mem_nhds hz.2), self_mem_nhdsWithin]
      with t hp ht (ht' : 0 < t)
    simp only [Function.comp_apply, tx_sp, hv z hz, sub_zero, smul_eq_mul]
    have hm : tx (z 0 + t) (sp z) ∈ inside :=
      ⟨by rw [sp_tx, hz.1, tx_zero]; exact lt_add_of_pos_right _ ht', ht⟩
    exact mul_nonneg (by positivity) (hp hm).le
  · intro eq
    apply hne
    ext v
    rw [conormal hz hn hv hd, ←eq, zero_div, zero_mul]; rfl

lemma nu_dot (z v : V 4) : nu z ⬝ᵥ v = z 0 * v 0 - sp z ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [nu, dotProduct, sub_eq_add_neg]
  rfl

end NP
end

/-! ## Barriers for collar completions -/

namespace News.Collar.Valid

open NP Set Filter
open scoped Topology ContDiff

variable {X : Collar} {f : News} {z : V 4}

/-- The face generators, with tangent pointing towards the past, are null
and lower-index to a positive multiple of the cone conormal. -/
lemma generator (h : X.Valid f) {p : V 4} (hp : p ∈ cyl) :
    let z := X.z p
    let b := pd 0 X.z p
    bil (X.g z) b b = 0 ∧ ∃ k : ℝ, 0 < k ∧
      ∀ v, bil (X.g z) b v = k * (nu z ⬝ᵥ v) := by
  intro z b
  obtain ⟨hz, hn⟩ : z ∈ scri ∧ z ≠ 0 := h.parametrizes.bij.1 hp
  have ht := (norm_pos_iff.mpr hn).trans_le (cone_norm_le hz.1.le)
  have hzU := h.sub hz
  have hd := (h.cdΩ.contDiffAt (h.isOpen.mem_nhds hzU)).differentiableAt (by simp)
  have hs := h.sliced _ hzU
  obtain ⟨w, v, _, r, _⟩ := h.mark
  have hw := (r p hp).positive
  have eq : ∀ u, fderiv ℝ X.Ω z u = w p * bil (X.g z) b u := (r p hp).gradient
  have hne : fderiv ℝ X.Ω z ≠ 0 := by
    have hb : b 0 < 0 := h.parametrizes.decreasing p hp
    specialize eq ((X.g z)⁻¹ *ᵥ Pi.single 0 1)
    rw [bil_raise_right hs.det_ne, single_one_dotProduct] at eq
    intro e
    rw [e] at eq
    exact (mul_neg_of_pos_of_neg hw hb).ne' eq
  have hpd : 0 < pd 0 X.Ω z := by
    refine pd_pos hz hn h.zero ?_ hd hne
    filter_upwards [h.isOpen.mem_nhds hzU] with x hx hi
    exact h.positive x ⟨hx, hi⟩
  constructor
  · let y (u) := tx u (sp p)
    have yp : p = y (p 0) := (tx_sp _).symm
    have dy : HasDerivAt (X.z ∘ y) b (p 0) :=
      ((h.parametrizes.cd p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _
        (hasDerivAt_tx_left' ..) yp
    have d := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ dy (congrArg X.z yp)
    have e : X.Ω ∘ (X.z ∘ y) = fun _ => 0 := funext fun u =>
      h.zero (X.z (y u)) (h.parametrizes.bij.1
        (show rad (sp (y u)) = 1 by rw [sp_tx]; exact hp)).1
    rw [e, eq b] at d
    exact (mul_eq_zero.mp (d.unique (hasDerivAt_const _ _))).resolve_left hw.ne'
  · refine ⟨(pd 0 X.Ω z / z 0) / w p, div_pos (div_pos hpd ht) hw, fun u => ?_⟩
    rw [nu_dot, div_mul_eq_mul_div, ← conormal hz hn h.zero hd, eq,
      mul_div_cancel_left₀ _ hw.ne']

lemma char (h : X.Valid f) (hz : z ∈ scri) :
    bil (X.g z)⁻¹ (nu z) (nu z) = 0 := by
  by_cases hn : z = 0
  · subst z; simp [nu, bil]
  obtain ⟨p, hp, eq⟩ := h.parametrizes.bij.2.2
    (show z ∈ scri \ {0} from ⟨hz, hn⟩)
  have hs := h.sliced _ (h.sub hz)
  obtain ⟨hn, k, hk, he⟩ := h.generator hp
  rw [eq] at he hn
  have hd : nu z ⬝ᵥ pd 0 X.z p = 0 := by
    rw [he] at hn
    exact (mul_eq_zero.mp hn).resolve_left hk.ne'
  specialize he ((X.g z)⁻¹ *ᵥ nu z)
  rw [bil_raise_right hs.det_ne, hd] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hk.ne'

lemma barrier_geometry (h : X.Valid f) {S : Set (V 4)} (ho : IsOpen S)
    (hc : scri ⊆ S) (hs : S ⊆ X.U) : BarrierGeometry X.g S where
  isOpen := ho
  cover := hc
  sliced := fun z hz => h.sliced _ (hs hz)
  cd := fun z hz => (h.cdG.contDiffAt (h.isOpen.mem_nhds (hs hz))).of_le (by simp)
  sign z hz v hv := by
    by_cases hn : z = 0
    · subst z; simp
    obtain ⟨p, hp, rfl⟩ := h.parametrizes.bij.2.2
      (show z ∈ scri \ {0} from ⟨hz, hn⟩)
    obtain ⟨hn, k, hk, he⟩ := h.generator hp
    have hsl := h.sliced _ (h.sub hz)
    have hcb : (Cone.ofSlice (X.g (X.z p))).causal (-pd 0 X.z p) := by
      rw [hsl.causal_iff, bil_neg_left, bil_neg_right, hn]
      exact ⟨by simp, neg_nonneg.mpr (h.parametrizes.decreasing p hp).le⟩
    have hc := hsl.good.bil_causal hcb hv
    rw [bil_neg_left, neg_nonpos, Cone.ofSlice_g, he, nu_dot] at hc
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hc hk)

/-- A collar supplies energy cutoffs even on truncated neighborhoods. -/
theorem barrier_collar (h : X.Valid f)
    {b : ℝ} (hb : b ≤ topTime) {S : Set (V 4)} (ho : IsOpen S)
    (hc : ∀ x ∈ scri, x 0 < b → x ∈ S)
    (hz : z ∈ scri) (ht : z 0 < b) :
    ∃ c, Cut (S ∩ cone ∩ {x | x 0 < b}) X.g c ∧ 0 < c z := by
  obtain ⟨a, ha, hab⟩ := exists_between ht
  let U := X.U ∩ (S ∪ {x | a < x 0})
  have hg : BarrierGeometry X.g U := by
    refine h.barrier_geometry ?_ ?_ inter_subset_left
    · exact h.isOpen.inter (ho.union (isOpen_lt continuous_const (continuous_apply 0)))
    · intro x hx
      refine ⟨h.sub hx, ?_⟩
      rcases le_or_gt (x 0) a with hi | hi
      · exact Or.inl (hc x hx (hi.trans_lt hab))
      · exact Or.inr hi
  refine hg.cut (fun _ hx => hx.1.2) (hab.le.trans hb) ?_ hz ha
  intro x hx hx' hx''
  exact ⟨⟨hx.2.resolve_right hx''.asymm, hx'⟩, hx''.trans hab⟩

end News.Collar.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
