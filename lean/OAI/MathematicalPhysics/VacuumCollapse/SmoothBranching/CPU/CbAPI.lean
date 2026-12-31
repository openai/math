module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbSound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Remaining path calculus

This module completes the basic path and soundness API. It adds the `full` extension and the composition rule
for jets on boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Grow

open Ultra Param
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ### Extension -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_extension (f : V 4 → E) (r : V 4 → ℝ) (c : Continuous r)
    (p : ∀ x, 0 < r x) :
    ∃ g : V 4 → E, ContDiff ℝ ∞ g ∧ ∀ x,
      (∀ y ∈ Metric.ball x (r x), ContDiffAt ℝ ∞ f y) → g x = f x := by
  let s := {x | ContDiffAt ℝ ∞ f x}
  let t := {x | ∀ y ∈ Metric.ball x (r x), y ∈ s}
  have ht : IsClosed t := by
    refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
    intro x hx
    change ¬ ∀ y ∈ Metric.ball x (r x), y ∈ s at hx
    push Not at hx
    obtain ⟨y, yx, hy⟩ := hx
    exact ⟨{x | dist y x < r x}, fun _ e g => hy (g _ e),
      isOpen_lt (continuous_const.dist continuous_id) c, yx⟩
  have disj : Disjoint (interior s)ᶜ t :=
    Set.disjoint_left.mpr fun {x} hx h =>
      hx (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds x (p x)) h))
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (V 4)) (n := ⊤) isOpen_interior.isClosed_compl ht disj
  refine ⟨fun x => φ x • f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ interior s
    · exact (contMDiff_iff_contDiff.mp φ.contMDiff).contDiffAt.smul (interior_subset hx)
    · change x ∈ (interior s)ᶜ at hx
      refine contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y e
      rw [e, zero_smul]
  · intro x hx
    change x ∈ t at hx
    simp [(h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]

variable [Clock] [ClockOK]

lemma full_spec (f : Hy (V 4 → E)) :
    Ev (ContDiff ℝ ∞ (full f) ∧ ∀ x,
      (∀ y ∈ Metric.ball x (hc (x 0) ^ giant (YY + 1)), ContDiffAt ℝ ∞ f y) →
        full f x = f x) := by
  filter_upwards [ClockOK.hc_smooth, ClockOK.hc_positive] with i c p
  unfold full
  exact Classical.epsilon_spec (exists_extension f (fun x => hc (x 0) ^ giant (YY + 1))
    ((c.continuous.comp (continuous_apply _)).pow _) (fun x => pow_pos (p _) _))

lemma full_cd (f : Hy (V 4 → E)) : Ev (ContDiff ℝ ∞ (full f)) :=
  (full_spec f).mono And.left

lemma full_eventually [Scale] {f : Hy (V 4 → E)} {p : Hy ℝ} {x : Hy (V 4)}
    (hp : Std YY p) (ax : Alive (x 0))
    (h : ∀ y : Hy (V 4), Mic p x y → Ev (ContDiffAt ℝ ∞ f y)) :
    Ev (full f =ᶠ[𝓝 x] f) := by
  let := ax.ok.fact
  apply Mic.eventuallyEq (p := p)
  intro y my
  have ay := ax.shift (my.time.lim.mono level_le_powb)
  have e : hc (y 0) ^ giant (YY + 1) ≺[powb] 1 := by
    refine scaleOk.negl_iff.mpr fun a ha =>
      (Budget.Bound.of_le ((hc_pos _).mono fun g => (pow_pos g _).le) ?_).trans
        ((ay.same_rpow ha).1.mono level_le_sub)
    have big : Huge YY ↑(giant (YY + 1)) :=
      huge_natCast_iff.mpr (not_std_giant (Nat.lt_succ_self YY))
    have late := ay.late
    let : Scale := ⟨hc (y 0)⟩
    filter_upwards [big a ha, late.alive.ok.pos, late.alive.ok.lt_one] with i l g u
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge g u.le l.le
  have near : Ev (∀ z ∈ Metric.ball y (hc (y 0) ^ giant (YY + 1)), ContDiffAt ℝ ∞ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun g => h z (my.trans (Mic.of_ball
      (fun k => e (k.mono level_le_powb)) (scaleOk.negl_iff.mp e p hp)
      (g.mono fun hz => Metric.ball_subset_closedBall hz)))
  filter_upwards [full_spec f, near] with i g n
  exact g.2 _ n

lemma full_eq [Scale] {f : Hy (V 4 → E)} {p : Hy ℝ} {x : Hy (V 4)}
    (hp : Std YY p) (ax : Alive (x 0))
    (h : ∀ y : Hy (V 4), Mic p x y → Ev (ContDiffAt ℝ ∞ f y)) :
    Ev (full f x = f x) :=
  (full_eventually hp ax h).mono fun g => g.eq_of_nhds

lemma full_inCh [Scale] {f : Hy (V 4 → E)} {x : Hy (V 4)} (hx : InCh x)
    (h : ∀ y : Hy (V 4), InCh y → Ev (ContDiffAt ℝ ∞ f y)) :
    Ev (full f =ᶠ[𝓝 x] f) :=
  full_eventually (.const 0) hx.alive (fun y m => h y (hx.mic m))

lemma Ch.full_of {p a : Hy ℝ} {f : Hy (V 4 → E)}
    (cd : ∀ [Scale] (x : Hy (V 4)), InCh x → Ev (ContDiffAt ℝ ∞ f x))
    (h : ∀ [Scale] (x : Hy (V 4)), InCh x → Typed p a f x) :
    Ch p a (full f) :=
  .mk (full_cd f) fun x hx => (h x hx).congr (full_inCh hx cd)

lemma ChPath.full_of [Scale] {c : Hy ℝ} {z : Hy (ℝ → V 4 → E)}
    (hz : ChPath c z)
    (cd : ∀ t : Hy ℝ, Lim t → ∀ x : Hy (V 4), InCh x → Ev (ContDiffAt ℝ ∞ (z t) x)) :
    ChPath c (fun t => full (z t)) := by
  intro x hx g
  let := hx.ok.fact
  apply (hz x hx g).congr
  exact fun t ht => (full_inCh hx (cd t ht)).mono fun e => e.eq_of_nhds.symm

end

/-! ### Composition on boxes

`CubeSmooth` directly gives a weighted box composition estimate. We want to
use jets in the original coordinates (all input and output cubes stay
there), so check the majorant sum with different costs in each degree.
-/

variable [Scale] [Fact Scale.Ok]
  {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {b : Hy Box} {p a : Hy ℝ} {x : HC E} {f : Hy (E → F)}

lemma box_of_jet_convex {s : Hy (Set E)} (hd : Std YY b.dim) (cs : Ev (Convex ℝ s))
    (hx : Ev (b.At (x ∈ s))) (osc : b.osc x ≲[sub] hh ^ p)
    (hf : ∀ y : Hy E, Ev (y ∈ s) → Jet b.dim p a f y) :
    b.N (f x) ≲[sub] hh ^ a := by
  have cd : Ev (∀ y ∈ s, ContDiffAt ℝ b.dim f y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (hf y h).cd
  obtain ⟨C, hC, -, g⟩ := sub.uniform (fun z : ℕ × E => z.1 ≤ b.dim ∧ z.2 ∈ s)
    (fun z => ‖iteratedFDeriv ℝ z.1 f z.2‖) (fun z => hh ^ (a - z.1 * p))
    (fun z h => (hf z.2 (h.mono And.right)).iter (h.mono And.left))
  let r : Hy (Finset ℕ) := Finset.range (b.dim + 1)
  let term : Hy (ℕ → ℝ) := fun j =>
    C * |hh ^ (a - j * p)| * b.osc x ^ j / j.factorial
  have e : Ev (b.N (f x) ≤ ‖∑ j ∈ r, term j‖) := by
    filter_upwards [cs, cd, g, hx] with i cv smooth g h
    refine le_trans ?_ (Real.le_norm_self _)
    exact b.N_le_of_contDiffAt cv smooth (fun j hj y hy =>
      (le_abs_self _).trans (g (j, y) ⟨hj, hy⟩)) h
  refine (Budget.Bound.of_le (.of_forall (b.N_nonneg _)) e).trans
    (Budget.Bound.norm_sum ?_)
  intro j hj
  have sj := hd.of_le (hj.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))
  have pow := osc.pow_of_closed (sub_powers sj)
  have pow' : Ev ((hh ^ p) ^ j = hh ^ (j * p)) :=
    scaleOk.pos.mono fun h => by rw [mul_comm (j : ℝ), Real.rpow_mul_natCast h.le]
  dsimp only [term]
  simp only [Real.norm_eq_abs, div_eq_mul_inv]
  have sr : Std YY (fun [UIdx] => (r.card : ℝ)) :=
    hd.map (fun k => ((Finset.range (k + 1)).card : ℝ))
  ugrow [pow, pow', sub.bound_one.mpr hC, sr.level_bound.mono level_le_sub, scaleOk.pos,
    (sj.map (fun j => (j.factorial : ℝ)⁻¹)).level_bound.mono level_le_sub]

lemma box_of_jet_mic (hd : Std YY b.dim) (hp : Ev (0 ≤ p))
    (mesh : b.mesh ≺[sub] 1) (osc : b.osc x ≲[sub] hh ^ p)
    (hf : ∀ y : Hy E, Mic p (vertex ∅ x) y → Jet b.dim p a f y) :
    b.N (f x) ≲[sub] hh ^ a := by
  refine box_of_jet_convex (s := Metric.closedBall (vertex ∅ x) (b.mesh * b.osc x)) hd
    (.of_forall (by intro; exact convex_closedBall ..)) ?_ osc ?_
  · refine .of_forall ?_
    intro
    exact onCube_iff.mpr fun s hs =>
      mem_closedBall_iff_norm.mpr (Box.vertex_sub_le_mesh_osc hs _)
  · have tiny : b.mesh * b.osc x ≺[sub] 1 := by
      ugrow [mesh, osc, scaleOk.rpow_le hp, scaleOk.pos]
    exact fun y e => hf y (Mic.of_ball (fun k => tiny (k.mono level_le_sub))
      (by ugrow [mesh, osc]) e)

lemma RegularAt.comp {z : Hy (ℝ → E)} (hz : RegularAt p z) (hp : Ev (0 ≤ p))
    (hf : ∀ t : Hy ℝ, Lim t → ∀ y : Hy E, Mic p (z t) y → Typed p a f y) :
    RegularAt a (fun t => f (z t)) := by
  refine of_boxes fun r hr =>
    box_of_jet_mic (x := z r.readTime) hr.dim hp hr.mesh
      ((Budget.Bound.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_le_N ..))).trans
        (hz.box hr)) ?_
  change ∀ y : Hy E, Mic p (z (vertex ∅ r.readTime)) y → _
  simp only [FDTest.vertex_time_empty]
  exact fun y m => hf _ hr.lim _ m _ hr.dim

lemma Regular.comp {z : Hy (ℝ → E)} (hz : Regular z)
    {Q : Hy (E → Prop)}
    (sf : Std YY f) (cd : Ev (∀ y, Q y → ContDiffAt ℝ ∞ f y))
    (warm : ∀ t : Hy ℝ, Lim t → Warm Q (z t)) :
    Regular (fun t => f (z t)) := by
  have h : RegularAt 0 z := hz.sharpen (.const _) (fun t ht => by
    simpa using (warm t ht).lim.mono level_le_sub)
  exact (h.comp (.of_forall le_rfl) (fun t ht _ m =>
    ((warm t ht).perturb m.1).typed sf cd)).regular (.const 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
