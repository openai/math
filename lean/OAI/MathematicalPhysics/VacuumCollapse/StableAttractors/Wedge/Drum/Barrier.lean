module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

-- internal

/-!
# Outflow in aligned coordinates ([V] H1)

Pointwise `GuardsAt` is a speed bound on candidate normals
(`FaceNormal` with a weight, degenerating only on the axis).
Geometry of a drum set is encoded in a local list of active inequalities
whose gradients belong to such a family of candidates (`HasFaces`).
Thus, for wedge/raise/full, guards imply outflow and, off axis, even strict
outflow for null vectors. Likewise for moving faces in the phase where their
dip is advected with the dilation. For other phases, or static dips, there's
still a face description (changing one rate), useful for inward cone geometry.

`Sound.encloses` is a maximum principle for horizon inclusion using outflow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped PD

open Cyl Set Aug ER Filter Topology

variable {D : Drum} {p : X 4} {m : Mat 4} {δ ε : ℝ} {G : GField}

/-! ## Gradient calculations -/

-- begin internal

private theorem flat_grad {f : X 2 → ℝ} (hf : CAt 1 f (D.θ p)) :
    grad4 (fun x => D.v x - f (D.θ x)) p =
      X.cons 0 (X.cons 1 (fun i => -pd i f (D.θ p))) := by
  funext i
  unfold grad4 v θ rel at *
  pdiff
  cases i using Fin.cases with
  | zero => simp [X.tail]
  | succ i =>
    have ne : ∀ j : Fin 2, 1 ≠ j.succ.succ := by decide
    rw [X.cons_succ]
    cases i using Fin.cases <;> simp [X.tail, ne]

private theorem high_grad (h : D.Sound) :
    grad4 (fun x => D.v x - D.hi (D.θ x)) p =
      X.cons 0 (X.cons 1 (D.tilt D.upper 0 (D.θ p))) := by
  rw [flat_grad h.hi_reg.contDiffAt]; unfold tilt hi; simp

-- A scalar residual, accounting for width variation.

private theorem change_width {d χ : ℝ → ℝ} {r : X 4 → ℝ} {k : ℝ}
    (hd : CAt 1 d (p 0)) (hp : 0 < d (p 0)) (hk : deriv d (p 0) = k * d (p 0))
    (hr : CAt 1 r p) (hc : ContDiff ℝ 1 χ) (w : ℝ) (i : Fin 4) :
    let t := r p / d (p 0)
    let s := t * deriv χ t * w
    pd i (fun x => (s - (χ (r x / d (x 0)) - χ t) * w) * r x) p =
      k * s * r p * StableAttractors.axis (X 4) i 0 := by
  have hχ : CAt 1 χ (r p / d (p 0)) := hc.contDiffAt
  have := hp.ne'
  dsimp only
  pdiff <;> try assumption
  generalize StableAttractors.axis (X 4) i 0 = z
  simp [pd_real, hk]
  field

-- end internal

/-- Gradient for an advected dip; more generally with an arbitrary
scale factor `d` of logarithmic derivative `k` at the point. -/
theorem Sound.graph_grad (h : D.Sound) {χ d : ℝ → ℝ} (hc : Dip χ)
    (hd : ContDiff ℝ 1 d) (hp : ∀ t, 0 < d t)
    {k : ℝ} (hk : deriv d (p 0) = k * d (p 0)) :
    ∃ w ∈ Icc D.lower D.upper, ∃ s : ℝ, |s| ≤ steep * (D.upper-D.lower) ∧
      D.graph χ (d (p 0)) (D.θ p) = barrier D.b w (D.θ p) ∧
      grad4 (fun x => D.v x - D.graph χ (d (x 0)) (D.θ x)) p =
        X.cons (k*s*D.ρ p) (X.cons 1 (D.tilt w s (D.θ p))) := /-impl-/ by
  let a := D.upper - D.lower
  let t := D.ρ p / d (p 0)
  let w := D.lower + χ t * a
  let s := t * deriv χ t * a
  refine ⟨w, h.width_mem hc t, s, ?_, rfl, ?_⟩
  · rw [show s = _ * a from rfl, abs_mul, abs_of_pos h.width_pos]
    exact mul_le_mul_of_nonneg_right (hc.slope t) h.width_pos.le
  -- f has the desired angular derivative; residual contributes only in time.
  let f := fun y => barrier D.b w y + s * rho D.b y
  have hw : Weights D.b := h.weights
  have hf : ContDiff ℝ 1 f := (hw.barrier_reg w).add (contDiff_const.mul hw.rho_reg)
  let e := fun x => (s - (χ (D.ρ x / d (x 0)) - χ t) * a) * D.ρ x
  have E : (fun x => (D.v x - D.graph χ (d (x 0)) (D.θ x)) - (D.v x - f (D.θ x))) = e := by
    funext x; dsimp only [f, e, w, a, graph, ρ, barrier]; ring
  funext i
  have hpd : pd i e p = (k*s*D.ρ p)*StableAttractors.axis (X 4) i 0 :=
    change_width hd.contDiffAt (hp _) hk h.ρ_reg.contDiffAt hc.reg a i
  rw [← E, pd_sub] at hpd
  · have G : pd i (fun x => D.v x - f (D.θ x)) p =
        X.cons 0 (X.cons 1 (D.tilt w s (D.θ p))) i :=
      congrFun (flat_grad hf.contDiffAt) i
    rw [sub_eq_iff_eq_add, G] at hpd
    rw [grad4, hpd]
    induction i using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero _)]
  · exact (D.v_reg.sub (h.graph_reg hc hd hp)).differentiable one_ne_zero _
  · exact (D.v_reg.sub (hf.comp D.θ_reg)).differentiable one_ne_zero _

theorem Sound.moving_deriv (h : D.Sound) {r t : ℝ} (ht : depth D.b r t ≤ D.tail) :
    deriv (D.moving r) t = D.b.κ * D.moving r t := /-impl-/ by
  have e : EqOn (D.moving r) (depth D.b r) (Iic t) := by
    intro s hs
    have : depth D.b r s ≤ depth D.b r t := by
      unfold depth; have := h.κ_pos; have : s ≤ t := hs; gcongr
    exact h.moving_eq (this.trans ht)
  have d := (D.moving_reg r).differentiable one_ne_zero t
  have u := uniqueDiffWithinAt_Iic t
  rw [e self_mem_Iic, ← d.derivWithin u]
  exact ((hasDerivAt_depth ..).hasDerivWithinAt.congr e (e self_mem_Iic)).derivWithin u

/-! ## Active faces -/

variable {k : ℝ}

/-- Family of candidate normals at a point, each with an outflow weight.
For the graph, `k` is log derivative of dip scale; the outflow test uses k=κ. -/
inductive FaceNormal (D : Drum) (p : X 4) (k : ℝ) : X 4 → ℝ → Prop where
  | rim (e : D.r p = 0) : FaceNormal D p k (grad4 D.r p) 1
  | graph {w s : ℝ} (hp : ‖D.rel p‖ ≤ D.patch) (hw : w ∈ Icc D.lower D.upper)
      (hs : |s| ≤ steep * (D.upper-D.lower)) (hv : barrier D.b w (D.θ p) ≤ D.v p) :
      FaceNormal D p k (X.cons (k*s*D.ρ p) (X.cons 1 (D.tilt w s (D.θ p))))
        (D.v p - barrier D.b w (D.θ p) + D.ρ p ^ (1 + barrierExp D.b))

/-- Local C¹ inequality description, listing only *active* faces. -/
@[expose] def HasFaces (D : Drum) (p : X 4) (k : ℝ) (U : Set (X 4)) : Prop :=
  p ∈ closure U → ∃ F : Finset (X 4 → ℝ),
    (∀ f ∈ F, CAt 1 f p ∧ f p = 0 ∧ ∃ b, D.FaceNormal p k (grad4 f p) b) ∧
    ∀ᶠ y in 𝓝 p, y ∈ U ↔ ∀ f ∈ F, f y ≤ 0

namespace Sound

variable (h : D.Sound)
include h

theorem faces_full : D.HasFaces p k D.full := /-impl-/ by
  intro hp
  have m := h.isClosed_full.closure_subset hp
  rcases m.2.eq_or_lt with e | e
  · refine ⟨{D.r}, ?_, ?_⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact ⟨h.reg p m.1, e, _, .rim e⟩
    · filter_upwards [h.tube_nhds m] with y hy
      simp [full, hy]
  · exact ⟨∅, by simp, by simpa using mem_interior_iff_mem_nhds.mp (h.mem_interior_full m e)⟩

-- begin internal

private theorem faces_below {f : ℝ → X 2 → ℝ} (hs : D.DrumSet (D.below f))
    (hc : ContDiff ℝ 1 (fun x : X 4 => f (x 0) (D.θ x)))
    (he : p ∈ D.full → ‖D.rel p‖ ∈ Icc (D.patch/2) D.patch →
      D.v p < f (p 0) (D.θ p))
    (hn : ‖D.rel p‖ ≤ D.patch → f (p 0) (D.θ p) ≤ D.v p →
      ∃ b, D.FaceNormal p k (grad4 (fun x => D.v x - f (x 0) (D.θ x)) p) b) :
    D.HasFaces p k (D.below f) := by
  intro hp
  have m := (h.closed hs).closure_subset hp
  obtain ⟨F, hF, e⟩ := h.faces_full (k := k) (subset_closure m.1)
  by_cases hx : ‖D.rel p‖ ≤ D.patch → D.v p < f (p 0) (D.θ p)
  · exact ⟨F, hF, by
      filter_upwards [(D.inactive hc.continuous hx).mem_iff, e] with y hw he using hw.trans he⟩
  push Not at hx
  have hr : ‖D.rel p‖ < D.patch := by
    by_contra! hr
    exact hx.2.not_gt (he m.1 ⟨by linarith only [hr, h.patch_pos], hx.1⟩)
  classical
  refine ⟨insert (fun x => D.v x - f (x 0) (D.θ x)) F, ?_, ?_⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨⟨(D.v_reg.sub hc).contDiffAt,
      sub_eq_zero.mpr ((m.2 hr).antisymm hx.2), hn hx.1 hx.2⟩, hF⟩
  · filter_upwards [D.rel_reg.continuous.norm.continuousAt.eventually (gt_mem_nhds hr),
      e] with y hy he
    simp [below, hy, he, and_comm]

private theorem high_normal (hp : ‖D.rel p‖ ≤ D.patch) (ha : D.hi (D.θ p) ≤ D.v p) :
    D.FaceNormal p k (grad4 (fun x => D.v x - D.hi (D.θ x)) p)
      (D.v p - D.hi (D.θ p) + D.ρ p ^ (1 + barrierExp D.b)) := by
  rw [high_grad h]
  have hs : 0 ≤ steep := by simpa using dip_step.slope 0
  simpa [hi] using FaceNormal.graph (k := k) (w := D.upper) (s := 0) hp
    ⟨(sub_pos.mp h.width_pos).le, le_rfl⟩ (by simpa using mul_nonneg hs h.width_pos.le) ha

-- end internal

theorem faces_raise {d : ℝ} (he : 0 ≤ d) : D.HasFaces p k (D.raise d) := /-impl-/ by
  have le := le_add_of_nonneg_right (a := D.hi (D.θ p)) he
  apply h.faces_below (.raise _ he) ((h.hi_reg.comp D.θ_reg).add contDiff_const)
    (fun hf hr => (h.edge p hf hr).trans_le le)
  intro hr ha
  unfold grad4 pd
  simp only [← sub_sub, fderiv_sub_const]
  exact ⟨_, h.high_normal hr (le.trans ha)⟩

theorem faces_wedge : D.HasFaces p k D.wedge := /-impl-/ by
  rw [← D.raise_zero]; exact h.faces_raise le_rfl

-- begin internal

private theorem faces_dip {χ d : ℝ → ℝ} (hc : Dip χ) (hd : ContDiff ℝ 1 d)
    (hm : ∀ t, d t ∈ Ioc 0 (2*D.tail)) (hk : deriv d (p 0) = k * d (p 0))
    (hu : D.DrumSet (D.below fun t => D.graph χ (d t))) :
    D.HasFaces p k (D.below fun t => D.graph χ (d t)) := by
  have pos t := (hm t).1
  apply h.faces_below hu (h.graph_reg hc hd pos) (h.edge_graph hc (hm _))
  intro hr ha
  obtain ⟨w, hw, s, hs, e, g⟩ := h.graph_grad hc hd pos hk
  rw [g]
  exact ⟨_, .graph hr hw hs (e.ge.trans ha)⟩

-- end internal

theorem faces_cutAt {d} (hd : d ∈ Ioc 0 (2*D.tail)) : D.HasFaces p 0 (D.cutAt d) := /-impl-/
  h.faces_dip dip_step contDiff_const (fun _ => hd) (by simp) (.cutAt _ hd)

theorem faces_morph {χ} (hc : Dip χ) {r}
    (hk : deriv (D.moving r) (p 0) = k * D.moving r (p 0)) :
    D.HasFaces p k (D.morph χ r) := /-impl-/
  h.faces_dip hc (D.moving_reg _) (h.moving_mem _) hk (.morph _ hc _)

end Sound

/-! ## Speeds and guards -/

-- begin internal

private theorem flux (ht : Temporal m) (v n : X 4) :
    n ⬝ᵥ v = v 0 * (n 0 - Ray.ham m 0 (-X.tail n)) -
      m.bil v (Ray.vel m 0 (-X.tail n)) := by
  rw [Mat.bil_eq_dot, Ray.mv_vel ht, Ray.cov, dotProduct_comm n, X.dot_tail,
    X.dot_tail v (X.cons _ _), X.cons_zero, X.tail_cons, dotProduct_neg]; ring

private theorem grad_dot (f : X 4 → ℝ) (p v : X 4) :
    grad4 f p ⬝ᵥ v = fderiv ℝ f p v := by
  rw [dotProduct_comm, fderiv_eq_sum]; rfl

private theorem flux_le (ht : Temporal m) {n v : X 4}
    (hs : δ ≤ n 0 - Ray.ham m 0 (-X.tail n)) (hv : Future m dtCov v) :
    v 0 * δ ≤ n ⬝ᵥ v := by
  have hv0 : 0 ≤ v 0 := by simpa [dtCov_dot] using hv.2
  rw [flux ht]
  exact (mul_le_mul_of_nonneg_left hs hv0).trans
    ((le_sub_self_iff _).mpr (ht.bil_nonpos hv (Ray.future_vel ht le_rfl _)))

private theorem past_min (ht : Temporal m) (n : X 4) :
    (∀ v : X 4, v 0 = 1 → Future m dtCov v → δ ≤ n ⬝ᵥ v) ↔
      δ ≤ n 0 - Ray.ham m 0 (-X.tail n) := by
  constructor
  · intro h
    let q := -X.tail n
    have eq : ∃ v : X 4, Future m dtCov v ∧ v ≠ 0 ∧ m.bil v (Ray.vel m 0 q) = 0 := by
      by_cases hz : Ray.vel m 0 q = 0
      · exact ⟨_, ht.normal_timelike.future, ht.normal_timelike.ne, by simp [hz]⟩
      · exact ⟨_, Ray.future_vel ht le_rfl q, hz,
          (Ray.bil_vel ht (Ray.radicand_nonneg ht le_rfl q)).trans neg_zero⟩
    obtain ⟨v, hv, vne, eq⟩ := eq
    have h0 := ht.coord_pos hv vne
    have he : ((v 0)⁻¹ • v) 0 = 1 := inv_mul_cancel₀ h0.ne'
    have := h _ he (hv.smul (by positivity))
    rwa [flux ht, he, one_mul, Mat.bil_smul_left, eq, smul_zero, sub_zero] at this
  · intro h v e hv
    simpa [e] using flux_le ht h hv

private theorem past_neg (ht : Temporal m) {q : X 3} {s : ℝ} (hq : Ray.ham m 0 q < s) :
    m.inv.bil (X.cons (-s) q) (X.cons (-s) q) < 0 := by
  rw [← add_zero (m.inv.bil _ _), Ray.inv_bil_cons ht (Ray.radicand_nonneg ht le_rfl q)]
  rw [mul_assoc]
  apply mul_neg_of_neg_of_pos ht.inv_zero_neg
  apply mul_pos_of_neg_of_neg (by linarith)
  have : 0 ≤ Ray.ham m 0 q + Ray.ham m 0 (-q) := by
    rw [Ray.ham_add_neg]; unfold Ray.energy; have := ht.lapse_pos; positivity
  linarith

private theorem blend_min {m₁ m₂ : Mat 4} {a b : ℝ}
    (ht : Temporal m) (h₁ : Temporal m₁) (h₂ : Temporal m₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : m.inv = a • m₁.inv + b • m₂.inv)
    (q : X 3) : Ray.ham m 0 q ≤ Ray.ham m₁ 0 q ∨ Ray.ham m 0 q ≤ Ray.ham m₂ 0 q := by
  by_contra! e
  have neg1 := past_neg h₁ e.1
  have neg2 := past_neg h₂ e.2
  have z := Ray.inv_bil_cov ht (Ray.radicand_nonneg ht le_rfl q)
  rw [he, Mat.add_bil, Mat.smul_bil, Mat.smul_bil, smul_eq_mul, smul_eq_mul, Ray.cov, neg_zero] at z
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_add] at z
    have hb' := (mul_eq_zero.mp z).resolve_right neg2.ne
    simpa [he, ← ha, hb'] using ht.inv_zero_neg
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha neg1)
      (mul_nonpos_of_nonneg_of_nonpos hb neg2.le)).ne z

-- end internal

/-- Dual formula for minimum speed among normalized future causal vectors. -/
theorem speed_iff (ht : Temporal m) (f : X 4 → ℝ) :
    (∀ v : X 4, v 0 = 1 → Future m dtCov v → δ ≤ fderiv ℝ f p v) ↔
      δ ≤ grad4 f p 0 - Ray.ham m 0 (-X.tail (grad4 f p)) := /-impl-/ by
  simp only [← grad_dot]; exact past_min ht _

variable {n : X 4} {b : ℝ}

/-- Minimum speed against any candidate normal. -/
theorem GuardsAt.face_bound (hg : D.GuardsAt δ m p) (hn : D.FaceNormal p D.b.κ n b) :
    δ * b ≤ n 0 - Ray.ham m 0 (-X.tail n) := /-impl-/ by
  cases hn with
  | rim e =>
    rw [mul_one]
    exact (speed_iff hg.temporal D.r).mp (hg.radial e)
  | graph hp hw hs hv =>
    rw [X.cons_zero, X.tail_cons, sub_eq_neg_add _ (Ray.ham ..)]
    exact hg.graphs hp _ hw _ hs (sub_nonneg.mpr hv)

-- begin internal

private theorem mkGuardsAt (ht : Temporal m)
    (h : ∀ n b, D.FaceNormal p D.b.κ n b → δ * b ≤ n 0 - Ray.ham m 0 (-X.tail n)) :
    D.GuardsAt δ m p := by
  refine ⟨ht, fun e => (speed_iff ht D.r).mpr ?_, ?_⟩
  · simpa only [mul_one] using h _ _ (.rim e)
  · intro hp w hw s hs g hv
    have := h _ _ (.graph hp hw hs (sub_nonneg.mp hv))
    rw [← sub_eq_neg_add _ (Ray.ham ..)]
    simpa only [X.cons_zero, X.tail_cons] using this

private theorem FaceNormal.weight (h : D.Sound) (hn : D.FaceNormal p k n b) :
    0 ≤ b ∧ (b = 0 → p ∉ D.punct ∧ X.tail n ≠ 0) := by
  cases hn with
  | rim => simp
  | @graph w s _ _ _ hv =>
    have hρ := Real.rpow_nonneg (h.ρ_nonneg p) (1 + barrierExp D.b)
    refine ⟨add_nonneg (sub_nonneg.mpr hv) hρ, fun e => ⟨fun hp => ?_, ?_⟩⟩
    · obtain ⟨hv, hr⟩ := (add_eq_zero_iff_of_nonneg (sub_nonneg.mpr hv) hρ).mp e
      exact (Real.rpow_pos_of_pos (h.ρ_hit hp (sub_eq_zero.mp hv)) _).ne' hr
    · rw [X.tail_cons]; intro e; simpa using congrFun e 0

-- end internal

theorem GuardsAt.weaken (h : D.Sound) (hg : D.GuardsAt δ m p) (he : ε ≤ δ) :
    D.GuardsAt ε m p := /-impl-/
  mkGuardsAt hg.temporal fun _ _ hn =>
    (mul_le_mul_of_nonneg_right he (hn.weight h).1).trans (hg.face_bound hn)

/-- Inverse-metric blends preserve guards (assuming temporal result). -/
theorem GuardsAt.blend {m₁ m₂ : Mat 4} {a b : ℝ}
    (h₁ : D.GuardsAt δ m₁ p) (h₂ : D.GuardsAt δ m₂ p)
    (ht : Temporal m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : m.inv = a • m₁.inv + b • m₂.inv) :
    D.GuardsAt δ m p := /-impl-/ by
  have hm := blend_min ht h₁.temporal h₂.temporal ha hb he
  apply mkGuardsAt ht
  intro n b hn
  rcases hm (-X.tail n) with h | h
  · exact (h₁.face_bound hn).trans (sub_le_sub_left h _)
  · exact (h₂.face_bound hn).trans (sub_le_sub_left h _)

theorem Guards.mono {s r : Set (X 4)} (h : D.Guards G s) (hr : r ⊆ s) :
    D.Guards G r := /-impl-/ by
  obtain ⟨δ, hd, h⟩ := h; exact ⟨δ, hd, fun _ hp => h _ (hr hp)⟩

/-- Guards give strict outflow across candidate faces; even for null vectors off axis. -/
theorem GuardsAt.face_pos (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    {v : X 4} (hv : Future m dtCov v) (hne : v ≠ 0) (hs : Timelike m dtCov v ∨ p ∈ D.punct)
    (hn : D.FaceNormal p D.b.κ n b) :
    0 < n ⬝ᵥ v := /-impl-/ by
  have pos := hg.temporal.coord_pos hv hne
  have lb := hg.face_bound hn
  obtain ⟨hb, e⟩ := hn.weight h
  rcases hb.lt_or_eq with hb | rfl
  · exact (mul_pos pos (mul_pos hd hb)).trans_le (flux_le hg.temporal lb hv)
  · obtain ⟨hp, hn⟩ := e rfl
    have v' := Ray.lightlike_vel hg.temporal (neg_ne_zero.mpr hn)
    rw [mul_zero] at lb
    rw [flux hg.temporal, sub_pos]
    exact (hg.temporal.bil_neg (hs.resolve_right hp) v'.future v'.ne).trans_le (mul_nonneg pos.le lb)

theorem GuardsAt.slope (h : D.Sound) (hg : D.GuardsAt δ m p)
    (hp : ‖D.rel p‖ ≤ D.patch) (ha : D.hi (D.θ p) ≤ D.v p)
    {v : X 4} (hv : Future m dtCov v) :
    v 0 * δ * (D.v p - D.hi (D.θ p) + D.ρ p ^ (1 + barrierExp D.b)) ≤
      fderiv ℝ (fun x => D.v x - D.hi (D.θ x)) p v := /-impl-/ by
  rw [← grad_dot, mul_assoc]
  exact flux_le hg.temporal (hg.face_bound (h.high_normal hp ha)) hv

theorem GuardsAt.time (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    (hp : ‖D.rel p‖ ≤ D.patch) (ha : D.hi (D.θ p) ≤ D.v p)
    (hn : p ∈ D.punct) :
    IsTime m dtCov (grad4 (fun x => D.v x - D.hi (D.θ x)) p) := /-impl-/
  hg.temporal.isTime_iff.mpr fun _ hv hv' =>
    hg.face_pos h hd hv hv' (.inr hn) (h.high_normal hp ha)

/-! ## Outflow barriers -/

variable {U : Set (X 4)}

-- begin internal

private theorem HasFaces.support (hF : D.HasFaces p k U) (hp : p ∈ frontier U) :
    ∃ f b, CAt 1 f p ∧ f p = 0 ∧ D.FaceNormal p k (grad4 f p) b ∧
      ∀ᶠ y in 𝓝 p, y ∈ U → f y ≤ 0 := by
  obtain ⟨F, h, e⟩ := hF hp.1
  obtain z | ⟨f, hf⟩ := F.eq_empty_or_nonempty
  · exact (hp.2 (mem_interior_iff_mem_nhds.mpr (by simpa [z] using e))).elim
  obtain ⟨r, z, b, hn⟩ := h f hf
  exact ⟨f, b, r, z, hn, e.mono fun _ he hy => he.mp hy f hf⟩

-- end internal

theorem GuardsAt.barrier_faces (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    (hF : D.HasFaces p D.b.κ U) (hp : p ∈ frontier U) : Barrier U m p := /-impl-/ by
  obtain ⟨f, _, hf, z, hn, e⟩ := hF.support hp
  refine ⟨f, hf.diff1, ?_, fun _ hv => ?_⟩
  · rw [eventually_nhdsWithin_iff]
    simpa only [z] using e
  · rw [← grad_dot]
    exact hg.face_pos h hd hv.future hv.ne (.inl hv) hn

theorem GuardsAt.barrier_full (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    (hp : p ∈ frontier D.full) :
    Barrier D.full m p := /-impl-/
  hg.barrier_faces h hd h.faces_full hp

theorem GuardsAt.barrier_raise (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    {d : ℝ} (he : 0 ≤ d)
    (hp : p ∈ frontier (D.raise d)) :
    Barrier (D.raise d) m p := /-impl-/
  hg.barrier_faces h hd (h.faces_raise he) hp

theorem GuardsAt.barrier_wedge (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    (hp : p ∈ frontier D.wedge) :
    Barrier D.wedge m p := /-impl-/
  hg.barrier_faces h hd h.faces_wedge hp

theorem GuardsAt.barrier_morph (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    {χ : ℝ → ℝ} (hχ : Dip χ) {τc : ℝ}
    (ht : depth D.b τc (p 0) ≤ D.tail)
    (hp : p ∈ frontier (D.morph χ τc)) :
    Barrier (D.morph χ τc) m p := /-impl-/
  hg.barrier_faces h hd (h.faces_morph hχ (h.moving_deriv ht)) hp

theorem GuardsAt.barrier_cut (h : D.Sound) (hg : D.GuardsAt δ m p) (hd : 0 < δ)
    {τc : ℝ} (ht : depth D.b τc (p 0) ≤ D.tail)
    (hp : p ∈ frontier (D.cut τc)) :
    Barrier (D.cut τc) m p := /-impl-/ hg.barrier_morph h hd dip_step ht hp

/-! ## Wrappers assuming Guards on the domain -/

theorem Guards.barrier_full (h : D.Sound)
    (hg : D.Guards G D.full) (hp : p ∈ frontier D.full) :
    Barrier D.full (G p) p := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := hg
  exact (hg p ((h.closed .full).frontier_subset hp)).barrier_full h hd hp

theorem Guards.barrier_raise (h : D.Sound)
    {d : ℝ} (he : 0 ≤ d)
    (hg : D.Guards G (D.raise d)) (hp : p ∈ frontier (D.raise d)) :
    Barrier (D.raise d) (G p) p := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := hg
  exact (hg p ((h.closed (.raise _ he)).frontier_subset hp)).barrier_raise h hd he hp

theorem Guards.barrier_wedge (h : D.Sound)
    (hg : D.Guards G D.wedge) (hp : p ∈ frontier D.wedge) :
    Barrier D.wedge (G p) p := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := hg
  exact (hg p ((h.closed .wedge).frontier_subset hp)).barrier_wedge h hd hp

theorem Guards.barrier_morph (h : D.Sound)
    {χ : ℝ → ℝ} (hχ : Dip χ) {τc : ℝ}
    (ht : depth D.b τc (p 0) ≤ D.tail)
    (hg : D.Guards G (D.morph χ τc)) (hp : p ∈ frontier (D.morph χ τc)) :
    Barrier (D.morph χ τc) (G p) p := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := hg
  exact (hg p ((h.closed (.morph _ hχ _)).frontier_subset hp)).barrier_morph h hd hχ ht hp

theorem Guards.barrier_cut (h : D.Sound)
    {τc : ℝ} (ht : depth D.b τc (p 0) ≤ D.tail)
    (hg : D.Guards G (D.cut τc)) (hp : p ∈ frontier (D.cut τc)) :
    Barrier (D.cut τc) (G p) p := /-impl-/ hg.barrier_morph h dip_step ht hp

/-- Finite description by strictly outgoing faces off axis. -/
theorem Guards.past (h : D.Sound) (hg : D.Guards G D.wedge)
    (hp : p ∈ D.wedge) (hn : p ∈ D.punct) :
    Wave.PastFace (G p) D.wedge p := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := hg
  obtain ⟨F, hF, e⟩ := h.faces_wedge (k := D.b.κ) (subset_closure hp)
  refine ⟨F, fun f hf => ?_, e⟩
  obtain ⟨r, _, _, n⟩ := hF f hf
  have g := hg p hp
  exact ⟨r, g.temporal.isTime_iff.mpr fun _ hv hv' => g.face_pos h hd hv hv' (.inr hn) n⟩

/-! ## Strict crossing -/

section
variable {x : ℝ → X 4} {v : X 4} {t : ℝ}

-- begin internal

private theorem crosses {A : Set ℝ} (hx : HasDerivWithinAt x v A t) (hn : t ∉ A)
    {f} (hc : CAt 1 f (x t)) (hz : f (x t) = 0) (pos : 0 < grad4 f (x t) ⬝ᵥ v) :
    ∀ᶠ s in 𝓝[A] t, ContinuousAt f (x s) ∧ 0 < f (x s) / (s-t) := by
  rw [grad_dot] at pos
  have e := hc.diff1.hasFDerivAt.comp_hasDerivWithinAt t hx
  rw [hasDerivWithinAt_iff_tendsto_slope' hn] at e
  filter_upwards [e.eventually (lt_mem_nhds pos),
    hx.continuousWithinAt.eventually (hc.ev (by simp))] with s hp hc'
  exact ⟨hc'.continuousAt, by simpa [slope_def_field, hz] using hp⟩

-- end internal

theorem HasFaces.earlier (faces : D.HasFaces (x t) k U) (hp : x t ∈ closure U)
    (hx : HasDerivWithinAt x v (Iio t) t)
    (hv : ∀ n b, D.FaceNormal (x t) k n b → 0 < n ⬝ᵥ v) :
    ∀ᶠ s in 𝓝[<] t, x s ∈ interior U := /-impl-/ by
  obtain ⟨F, hF, e⟩ := faces hp
  have h1 : ∀ᶠ s in 𝓝[<] t, ∀ᶠ y in 𝓝 (x s), ∀ f ∈ F, f y ≤ 0 := by
    simp only [eventually_all_finset]
    intro f hff
    obtain ⟨hc, hz, _, hn⟩ := hF f hff
    filter_upwards [crosses hx (by simp) hc hz (hv _ _ hn), self_mem_nhdsWithin] with s hc hs
    exact hc.1.eventually (ge_mem_nhds (by simpa using (lt_div_iff_of_neg (sub_neg.mpr hs)).mp hc.2))
  filter_upwards [hx.continuousWithinAt.eventually e.eventually_nhds, h1] with s he hs
  rw [mem_interior_iff_mem_nhds]; filter_upwards [he, hs] with y he using he.mpr

theorem HasFaces.later (faces : D.HasFaces (x t) k U) (hp : x t ∈ frontier U)
    (hx : HasDerivWithinAt x v (Ioi t) t)
    (hv : ∀ n b, D.FaceNormal (x t) k n b → 0 < n ⬝ᵥ v) :
    ∀ᶠ s in 𝓝[>] t, x s ∉ U := /-impl-/ by
  obtain ⟨f, _, hc, hz, hn, e⟩ := faces.support hp
  filter_upwards [hx.continuousWithinAt.eventually e,
    crosses hx (by simp) hc hz (hv _ _ hn), self_mem_nhdsWithin] with s he hc hs
  intro hw
  exact (he hw).not_gt (by simpa using (lt_div_iff₀ (sub_pos.mpr hs)).mp hc.2)

theorem GuardsAt.earlier (h : D.Sound) (hg : D.GuardsAt δ m (x t)) (hd : 0 < δ)
    (hp : x t ∈ D.wedge ∩ D.punct) (hx : HasDerivWithinAt x v (Iic t) t)
    (hf : Future m dtCov v) (hv : v ≠ 0) :
    ∀ᶠ s in 𝓝[<] t, x s ∈ interior D.wedge := /-impl-/
  h.faces_wedge.earlier (subset_closure hp.1) (hx.mono Iio_subset_Iic_self)
    (fun _ _ => hg.face_pos h hd hf hv (.inr hp.2))

theorem GuardsAt.later (h : D.Sound) (hg : D.GuardsAt δ m (x t)) (hd : 0 < δ)
    (hp : x t ∈ frontier D.wedge ∩ D.punct) (hx : HasDerivWithinAt x v (Ici t) t)
    (hf : Future m dtCov v) (hv : v ≠ 0) :
    ∀ᶠ s in 𝓝[>] t, x s ∉ D.wedge := /-impl-/
  h.faces_wedge.later hp.1 (hx.mono Ioi_subset_Ici_self)
    (fun _ _ => hg.face_pos h hd hf hv (.inr hp.2))

end

/-! ## Cavity exclusion -/

-- begin internal

private theorem line_grows {x v : X 4} {f : X 4 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hp : 0 < fderiv ℝ f x v) :
    ∀ᶠ c : ℝ in atTop, f x < f (x + c⁻¹ • v) := by
  filter_upwards [(hf.hasFDerivAt.lim_real v).eventually (lt_mem_nhds hp),
    eventually_ge_atTop 0] with c h hc
  exact sub_pos.mp (pos_of_mul_pos_right h hc)

-- end internal

/-- No relative local maximum for a time function on the closed inside. -/
theorem inside_increases {H : Horizon} {x : X 4} {f : X 4 → ℝ} (ht : Temporal (G x))
    (hh : IsHorizon 1 .inner G univ H)
    (hx : gap H x ≤ 0)
    (hf : DifferentiableAt ℝ f x)
    (hp : IsTime (G x) dtCov (grad4 f x)) :
    ∃ᶠ y in 𝓝 x, gap H y ≤ 0 ∧ f x < f y := /-impl-/ by
  have pos : ∀ v, Future (G x) dtCov v → v ≠ 0 → 0 < fderiv ℝ f x v := by
    simp only [← grad_dot]; exact ht.isTime_iff.mp hp
  have along (v : X 4) : Tendsto (fun c : ℝ => x + c⁻¹ • v) atTop (𝓝 x) := by
    have hi : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    simpa using (hi.smul_const v).const_add x
  suffices ∃ v : X 4, 0 < fderiv ℝ f x v ∧
      ∀ᶠ c : ℝ in atTop, gap H (x + c⁻¹ • v) ≤ 0 by
    obtain ⟨v, hv, e⟩ := this
    exact (along v).frequently (e.and (line_grows hf hv)).frequently
  rcases hx.lt_or_eq with h | e
  · exact ⟨_, pos _ ht.normal_timelike.future ht.normal_timelike.ne,
      ((along _).eventually (hh.open_gap_neg.eventually_mem h)).mono (fun _ hy => le_of_lt hy)⟩
  have hr : 0 < rad x := lt_trans (by norm_num) (hh.rad_mem trivial e).1
  let v := (G x).inv.mv (normal .inner H x)
  let r := X.cons 0 (ang (X.tail x))
  have hv : Lightlike (G x) dtCov v := hh.null x trivial e
  have vg : fderiv ℝ (gap H) x v = 0 := by
    rw [hh.fderiv_gap le_rfl trivial hr, ← ht.isMetric.bil_inv_mv_left, hv.1, mul_zero]
  -- Use a combination of null tangent v and inward radial -r to actually get inside.
  obtain ⟨a, ha⟩ := exists_gt (fderiv ℝ f x r / fderiv ℝ f x v)
  refine ⟨a • v - r, ?_, ?_⟩
  · rw [map_sub, map_smul, sub_pos]
    exact (div_lt_iff₀ (pos _ hv.future hv.ne)).mp ha
  have ng : 0 < fderiv ℝ (fun y => -gap H y) x (a • v - r) := by
    rw [fderiv_fun_neg, neg_apply, map_sub, map_smul, vg, hh.fderiv_gap_rad le_rfl trivial hr]
    simp
  filter_upwards [line_grows (hh.reg_gap trivial hr).diff1.neg ng] with t ht
  exact (neg_lt_neg_iff.mp ht).le.trans e.le

theorem inside_closed {H : Horizon} (hh : IsHorizon 1 .inner G univ H) :
    IsClosed {x | gap H x ≤ 0} := /-impl-/ hh.closed_gap_nonpos

/-- When the horizon interior lies inside full, it lies inside the wedge
as soon as the upper graph has strict outflow through the cavity.
If inclusion fails, the excess over the upper graph attains a positive
maximum over the closed inside in the patch (periodic). This contradicts
`inside_increases`. -/
theorem Sound.encloses (h : D.Sound) {H : Horizon} {ψ : X 4 → X 4} {L : ℝ}
    (ht : ∀ x ∈ tube 1, Temporal (G x))
    (hh : IsHorizon 1 .inner G univ H)
    (hp : Periodic H L) (hpL : 0 < L)
    (hψ : COn 1 ψ (tube 1))
    (he : ∀ x, ψ (x + X.cons L 0) = ψ x + X.cons L 0)
    (hf : ∀ x, gap H x ≤ 0 → ψ x ∈ D.full)
    (hb : ∀ x, gap H x ≤ 0 → ψ x ∉ D.wedge →
      IsTime (G x) dtCov (grad4 (fun y => D.v (ψ y) - D.hi (D.θ (ψ y))) x)) :
    ∀ x, gap H x ≤ 0 → ψ x ∈ D.wedge := /-impl-/ by
  let s := {x | gap H x ≤ 0 ∧ ‖D.rel (ψ x)‖ ≤ D.patch}
  let f := fun x => D.v (ψ x) - D.hi (D.θ (ψ x))
  have crel {x} (hx : gap H x ≤ 0) : ContinuousAt (fun y => ‖D.rel (ψ y)‖) x :=
    (D.rel_reg.continuous.continuousAt.comp (hψ x (hh.tube_of_gap hx)).continuousAt).norm
  have hc : IsClosed s :=
    (inside_closed hh).isClosed_le (fun _ hx => (crel hx).continuousWithinAt) continuousOn_const
  have hs : s ⊆ tube 1 := fun _ hx => hh.tube_of_gap hx.1
  have cs := (PeriodCompact.tube hpL 1).subset hs hc
    (fun x => by simp [s, gap_periodic hp x, he, Drum.rel])
  have reg : COn 1 f s := fun x hx =>
    (D.v_reg.sub (h.hi_reg.comp D.θ_reg)).contDiffAt.comp x (hψ x (hs hx))
  have per : Periodic f L := fun x => by simp [f, he, v, θ, Drum.rel]
  intro x hx
  refine ⟨hf x hx, fun hr => ?_⟩
  by_contra! hv
  have xs : x ∈ s := ⟨hx, hr.le⟩
  obtain ⟨y, hy, mx⟩ := cs.exists_isMaxOn ⟨x, xs⟩ per reg.continuousOn
  have vy : D.hi (D.θ (ψ y)) < D.v (ψ y) :=
    sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr hv) (mx xs))
  have ry : ‖D.rel (ψ y)‖ < D.patch := by
    by_contra! hn
    exact vy.asymm (h.edge _ (hf y hy.1) ⟨by linarith only [hn, h.patch_pos], hy.2⟩)
  have ny : ψ y ∉ D.wedge := fun h => vy.not_ge (h.2 ry)
  apply inside_increases (ht y (hs hy)) hh hy.1 (reg y hy).diff1 (hb y hy.1 ny)
  filter_upwards [(crel hy.1).eventually (gt_mem_nhds ry)] with z hz
  exact fun hz' => hz'.2.not_ge (mx ⟨hz'.1, hz.le⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
