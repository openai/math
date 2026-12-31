module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Compact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Stationary zoom ([V] F1)

For a station satisfying Winds:

* compactification applies, hence `decodes`;
* axial phase is stationary and linearization triangular, for both
  sample and label (`axis_label`, `axis_label_triangle`, etc.);
* basin = tracking the mark in the past (`basin_iff`).

Stationarity of the mark
here refers to comoving dynamics at fixed reference time, after choosing
the correct momentum scale (inverse depth).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds

set_option autoImplicit false

noncomputable section

open Wedge Ray Cyl Set Filter Topology

variable {c : Source.Config} {S : Station c} (h : S.Winds)
include h

open scoped Accelerate

/-! ## Compactification theorem at stations -/

open Wedge.Zoom.Compact -- internal

/-- Station zoom decodes (in particular the basin is open). -/
public theorem decodes : S.zoom.Decodes := /-impl-/ by
  have hκ := h.rates.pos
  have hw := h.rates.weights
  apply Zoom.Compact.decodes (β := 0.4 * αs S.v 0 * S.v.κ) h.charted
  intro t p hp
  refine ⟨h.charted, hp, ?_, mul_pos (mul_pos (by norm_num) (hw 0).1) hκ, le_rfl, ?_⟩
  · intro u hu
    exact (h.charted.sample_reg (hp.flows _ hu) 0).right.right
  · intro u q hu hq
    obtain ⟨hg, hs⟩ := h.zoom_field (limit_depth hκ hu) hq hp.neg
    refine ⟨hg, ?_⟩
    simpa only [depth_rpow, sub_zero] using hs.lower (by decide : (1 : ℕ∞) ≤ 5)

/-! ## Mark and axis

The scaled Eulerian phase on the mark is periodic. `M` converts this
scaled phase to moving phase; the marked phase corresponds to a constant
axial covector. The variational slow modes, restored with their full
exponential dependence, read in the moving chart as angular translations
up to a momentum variation purely axial.
-/

-- begin internal

theorem arrived (t u) :
    Flows S.zoom.g 0 t u (S.mark.z t) ∧
    Ray.dil (depth S.v t u) (flow S.zoom.g 0 t u (S.mark.z t)) = S.mark.z u ∧
    ∀ i, Ray.dil (depth S.v t u)
      (fderiv ℝ (flow S.zoom.g 0 t u) (S.mark.z t) (S.mark.slow i t))
        = Real.exp (S.v.b i * (u - t)) • S.mark.slow i u := by
  exact h.opt.mark.slow_arrive (h.opt.markDomain h.many) t u

def amp (S : Station c) (a r t : ℝ) :=
  -a / (depth S.v r t * (S.frame 0).1.slope)

theorem amp_pos {a} (ha : a < 0) (r t) : 0 < amp S a r t :=
  div_pos (neg_pos.mpr ha) (mul_pos (depth_pos ..) (h.valid 0).pos)

def M (S : Station c) (a r t : ℝ) (z : Phase 3) :=
  S.zoom.read r t (Ray.dil (amp S a r t) z)

theorem M_mark (a r t) :
    M S a r t (S.mark.z t) = (0, X.cons a 0) := by
  rw [M, Zoom.read_dil, h.reads_mark]
  rw [Ray.dil, ← X.cons_smul, smul_zero]
  simp [amp, div_mul_cancel₀ _ (mul_ne_zero (depth_ne S.v r t) (h.valid 0).pos.ne')]

def jumpPhase (S : Station c) (t u : ℝ) (z : Phase 3) :=
  Ray.dil (depth S.v t u) (flow S.zoom.g 0 t u z)

def step (S : Station c) (r t u : ℝ) (q : Phase 3) :=
  S.zoom.sample r t (S.zoom.emit r t q) u

theorem bridge {a} (ha : a < 0) (r) {z t u}
    (hf : Flows S.zoom.g 0 t u z) :
    Flows S.zoom.g 0 t u (S.zoom.emit r t (M S a r t z)) ∧
    step S r t u (M S a r t z) = M S a r u (jumpPhase S t u z) := by
  unfold step Zoom.sample M jumpPhase
  rw [h.charted.emit_read]
  refine ⟨hf.to_dil (h.amp_pos ha r t), ?_⟩
  rw [hf.flow_dil (h.amp_pos ha r t), ← Ray.dil_mul]
  have e : amp S a r u * depth S.v t u = amp S a r t := by
    unfold amp
    rw [← depth_mul _ r t u]
    have hd := depth_ne S.v t u
    field_simp
  rw [e]

-- end internal

section
variable {q : Phase 3} {r t u a : ℝ}
variable (ha : a < 0) (hq : q = (0, X.cons a 0))
include ha hq

public theorem axis_flows :
    Flows S.zoom.g 0 t u (S.zoom.emit r t q) := /-impl-/ by
  rw [hq, ← h.M_mark a r t]
  exact (h.bridge ha r (h.arrived t u).1).1

/-- The axial phase is stationary in moving coordinates. -/
public theorem axis_sample :
    S.zoom.sample r t (S.zoom.emit r t q) u = q := /-impl-/ by
  have hs := (h.bridge ha r (h.arrived t u).1).2
  have hj : jumpPhase S t u (S.mark.z t) = S.mark.z u := (h.arrived t u).2.1
  rw [h.M_mark, hj, h.M_mark, ← hq] at hs
  exact hs

-- begin internal

theorem axis_limit :
    Tendsto (S.zoom.sample r t (S.zoom.emit r t q)) atBot (𝓝 q) :=
  tendsto_const_nhds.congr' (.of_forall fun _ => (h.axis_sample ha hq).symm)

-- end internal

public theorem axis_basin :
    S.zoom.Basin t (S.zoom.emit r t q) := /-impl-/ by
  refine Zoom.basin_of_limit (fun _ _ => h.axis_flows ha hq) (h.axis_limit ha hq) ?_
  simpa [hq]

public theorem axis_label :
    S.zoom.label r t (S.zoom.emit r t q) = q := /-impl-/ by
  exact Zoom.label_eq (h.axis_limit ha hq)
end

public theorem mark_basin (t : ℝ) : S.zoom.Basin t (S.mark.z t) := /-impl-/ by
  rw [← h.charted.emit_read 0 t (S.mark.z t)]
  exact h.axis_basin (neg_neg_of_pos (mul_pos (depth_pos ..) (h.valid 0).pos)) (h.reads_mark 0 t)

/-- First three rows of unitriangularity in z / ξ_y / y / ξ_z order. -/
@[expose] public def Tri (v w : Phase 3) : Prop :=
  w.1 0 = v.1 0 ∧
  (v.1 0 = 0 → X.tail w.2 = X.tail v.2) ∧
  (v.1 0 = 0 → X.tail v.2 = 0 → w.1 = v.1)

-- begin internal

def rise (S : Station c) (r t) (i : Fin 2) := depth S.v r t ^ αs S.v i

def mode (S : Station c) (r t) (i : Fin 2) :=
  rise S r t i • ((S.frame 0).1.axes i i • S.mark.slow i t)

theorem rise_mul (r t u i) :
    rise S r t i * Real.exp (S.v.b i * (u - t)) = rise S r u i := by
  rw [rise, rise, depth_rpow, depth_rpow, ← Real.exp_add]
  unfold αs
  rw [div_mul_cancel₀ _ h.rates.pos.ne']
  congr 1; ring

omit h in
theorem moves_dil (c : ℝ) (z v : Phase 3) :
    Moves (Ray.dil c) z v (Ray.dil c z) (Ray.dil c v) := by
  exact Moves.clm (x := z) (v := v) (Ray.dilL c)

omit h in
theorem scale_moves {f : Phase 3 → Phase 3} {z v q w} (c : ℝ)
    (hf : Moves f z v q w) : Moves f z (c • v) q (c • w) :=
  ⟨hf.diff, hf.value, by rw [map_smul, hf.velocity]⟩

theorem jump_mode (r t u i) :
    Moves (jumpPhase S t u) (S.mark.z t) (mode S r t i)
      (S.mark.z u) (mode S r u i) := by
  obtain ⟨hf, he, hv⟩ := h.arrived t u
  have hm := ((Moves.of_diff (v := S.mark.slow i t) hf.differentiableAt).trans
    (moves_dil _ _ _)).change he (hv i)
  unfold mode
  refine (scale_moves _ (scale_moves _ hm)).change rfl ?_
  rw [smul_comm ((S.frame 0).1.axes i i) (Real.exp _), smul_smul, h.rise_mul]

def Spike (v : Phase 3) (i : Fin 2) : Prop :=
  v.1 = Pi.single i.succ 1 ∧ X.tail v.2 = 0

theorem M_mode (a r t i) :
    ∃ v, Spike v i ∧
      Moves (M S a r t) (S.mark.z t) (mode S r t i) (0, X.cons a 0) v := by
  have dr (p) : DifferentiableAt ℝ (S.zoom.read r t) p :=
    (h.charted.read_reg _ trivial).right.right.diff (by decide)
  have hm := (moves_dil (amp S a r t) (S.mark.z t)
      ((S.frame 0).1.axes i i • S.mark.slow i t)).trans (.of_diff (dr _))
  refine ⟨_, ?_, (scale_moves _ hm).change (h.M_mark a r t) rfl⟩
  obtain ⟨hy, hξ⟩ := h.reads_slow r t (amp S a r t) i
  constructor
  · rw [Prod.smul_fst, hy]
    have he : rise S r t i * depth S.v r t ^ (-αs S.v i) = 1 := by
      rw [rise, ← Real.rpow_add (depth_pos ..)]; simp
    simpa only [← Pi.single_smul, smul_eq_mul] using congrArg (Pi.single i.succ) he
  · rw [Prod.smul_snd, X.tail_smul, hξ, smul_zero]

theorem step_local {q : Phase 3} {r t u}
    (hf : Flows S.zoom.g 0 t u (S.zoom.emit r t q)) :
    Flows (S.zoom.moving r) 0 t u q ∧
    step S r t u =ᶠ[𝓝 q] flow (S.zoom.moving r) 0 t u := by
  have hc : ContinuousAt (S.zoom.emit r t) q :=
    (h.charted.emit_reg _ trivial).right.right.continuousAt
  constructor
  · simpa only [h.charted.read_emit] using (h.charted.sample_flow hf r).1
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hc)).eventually
    hf.eventually] with y hy
  simpa only [h.charted.read_emit] using! (h.charted.sample_flow hy r).2

omit h in section

theorem split_taut (v w : Phase 3) :
    taut v w = v.2 0 * w.1 0 + X.tail v.2 ⬝ᵥ X.tail w.1 := X.dot_tail ..

theorem ax_taut (a : ℝ) (w : Phase 3) :
    taut (0, X.cons a 0) w = a * w.1 0 := by simp [split_taut]

theorem spike_test {v w : Phase 3} {i} (hv : Spike v i) (hw : w.1 0 = 0) :
    omega w v = X.tail w.2 i := by
  have hz : taut v w = 0 := by simp [split_taut, hw, hv.2]
  rw [omega, hz, sub_zero, taut, hv.1]
  simp [X.tail]

theorem triangle (D : Phase 3 → Phase 3)
    (ax : ∀ v, (D v).1 0 = v.1 0)
    (symp : ∀ v w, omega (D v) (D w) = omega v w)
    (sp : ∀ i, ∃ v, Spike v i ∧ Spike (D v) i)
    (v : Phase 3) : Tri v (D v) := by
  have tail (w) (hw : w.1 0 = 0) : X.tail (D w).2 = X.tail w.2 := by
    funext i
    obtain ⟨u, h₁, h₂⟩ := sp i
    rw [← spike_test h₁ hw, ← spike_test h₂ ((ax _).trans hw), symp]
  refine ⟨ax v, tail v, fun hv hξ => ?_⟩
  funext i
  refine Fin.cases (ax v) ?_ i
  intro j
  let w : Phase 3 := (0, X.cons 0 (Pi.single j 1))
  have hw : w.1 0 = 0 := rfl
  have he := symp w v
  simp only [omega, split_taut, ax, hv, hw, mul_zero, zero_add, tail v hv, tail w hw,
    hξ, zero_dotProduct, sub_zero] at he
  change X.tail (D v).1 j = X.tail v.1 j
  simpa [w] using he

end

-- end internal

section
variable {q : Phase 3} {r t u a : ℝ}
variable (ha : a < 0) (hq : q = (0, X.cons a 0))
include ha hq

/-- Triangularity of the sample map at the moving-chart axis:
linearization is unitriangular in z / ξ_y / y / ξ_z order.
Here the last diagonal entry follows directly by momentum homogeneity,
and we state the first three rows. -/
public theorem axis_sample_triangle (v : Phase 3) :
    Tri v (fderiv ℝ (fun q => S.zoom.sample r t (S.zoom.emit r t q) u) q v) := /-impl-/ by
  have hf := h.axis_flows (r := r) (t := t) (u := u) ha hq
  obtain ⟨hg, he⟩ := h.step_local hf
  have hd := he.fderiv_eq (𝕜 := ℝ)
  change Tri v (fderiv ℝ (step S r t u) q v)
  apply triangle
  · intro w
    have hw := hg.contact w
    have hstep : step S r t u q = q := h.axis_sample ha hq
    rw [← he.self_of_nhds, hstep, ← hd, hq, ax_taut, ax_taut] at hw
    rw [hq]
    exact mul_left_cancel₀ ha.ne hw
  · rw [hd]
    exact hg.symplectic
  · subst q
    intro i
    -- Spike ↦ spike: read the propagating slow mode in the two slices.
    have ds := hg.differentiableAt.congr_of_eventuallyEq he
    obtain ⟨x, hx, mx⟩ := h.M_mode a r t i
    obtain ⟨y, hy, my⟩ := h.M_mode a r u i
    refine ⟨x, hx, ?_⟩
    suffices fderiv ℝ (step S r t u) (0, X.cons a 0) x = y by rwa [this]
    refine (mx.trans (.of_diff ds)).eq ((h.jump_mode r t u i).trans my) ?_
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
        (h.arrived t u).1.eventually] with z hz
    exact (h.bridge ha r hz).2

/-- Same triangularity for label: pass to limit in the sample linearization. -/
public theorem axis_label_triangle (v : Phase 3) :
    Tri v (fderiv ℝ (fun q => S.zoom.label r t (S.zoom.emit r t q)) q v) := /-impl-/ by
  let p := S.zoom.emit r t q
  have hp := h.axis_basin (r := r) (t := t) ha hq
  have hd : DifferentiableAt ℝ (S.zoom.emit r t) q :=
    (h.charted.emit_reg _ trivial).right.right.diff (by decide)
  let w := fderiv ℝ (S.zoom.emit r t) q v
  have hl := h.decodes.sample_df hp r w
  have hs (u) : Tri v (fderiv ℝ (fun z => S.zoom.sample r t z u) p w) := by
    have hf : Flows S.zoom.g 0 t u p := h.axis_flows ha hq
    have df : DifferentiableAt ℝ (fun z => S.zoom.sample r t z u) p :=
      (h.charted.sample_reg hf r).right.right.right.diff1
    have hh := h.axis_sample_triangle (r := r) (t := t) (u := u) ha hq v
    rw [fderiv_fun_comp q df hd] at hh
    exact hh
  have hx := hl.fst_nhds
  rw [fderiv_fun_comp q (h.decodes.label_reg hp r).diff1 hd]
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((tendsto_pi_nhds.mp hx) 0)
      tendsto_const_nhds (.of_forall fun u => (hs u).1),
    fun h₀ => tendsto_nhds_unique_of_eventuallyEq
      (((X.tailL 2).continuous.continuousAt).tendsto.comp hl.snd_nhds)
      tendsto_const_nhds (.of_forall fun u => (hs u).2.1 h₀),
    fun h₀ hξ => tendsto_nhds_unique_of_eventuallyEq hx tendsto_const_nhds
      (.of_forall fun u => (hs u).2.2 h₀ hξ)⟩

end

/-! ## Resetting the zoom

Rebase a moving phase from a fixed reference to the observation slice and
restore natural momentum scale. See coast argument in
`Second.Passage.Coast` as well as our tracking criterion below.
-/

namespace Blowdown
public section
omit h

variable {b : Rates} {d : ℝ}

/-- Dilation encountered at reset; shrinks everything but axial momentum. -/
@[expose] def reset (b : Rates) (d : ℝ) (p : Phase 3) :=
  Ray.dil d (dilPhase b d p)

@[expose] def coreQ (a : ℝ) : Phase 3 := (0, X.cons a 0)

theorem reset_keep (hd : 0 < d) (p : Phase 3) :
    (reset b d p).2 0 = p.2 0 := /-impl-/ by
  change d * Wedge.dil b d⁻¹ p.2 0 = _
  rw [dil_first, mul_inv_cancel_left₀ hd.ne']

theorem reset_tail (hd : 0 < d) (p : Phase 3) (i : Fin 2) :
    (reset b d p).2 i.succ = d ^ (1 - αs b i) * p.2 i.succ := /-impl-/ by
  change d * ((d⁻¹ ^ αs b i) * _) = _
  rw [Real.inv_rpow hd.le, Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv, mul_assoc]

/-- Limit under reset (`hb` says `Weights b`). -/
theorem reset_cv {d : ℋ ℝ} {p : ℋ (Phase 3)} {p₀}
    (hb : ∀ i, αs b i ∈ Ioo 0 0.01)
    (hd : Cv d 0) (hd' : Ev (0 < d)) (hp : Cv p p₀) :
    Cv (reset b d p) (coreQ (p₀.2 0)) := /-impl-/ by
  change Weights b at hb
  have aux {a : ℝ} (ha : 0 < a) {x : ℋ ℝ} {x₀} (hx : Cv x x₀) :
      Cv (d ^ a * x) 0 := by
    simpa [Real.zero_rpow ha.ne'] using (hd.rpow_const (p := a) (.inr ha.le)).mul hx
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun i =>
      aux (hb.wt_mem i).1 (tendsto_pi_nhds.mp hp.fst_nhds i)
  · refine tendsto_pi_nhds.mpr (Fin.cases ?_ ?_)
    · exact Cv.congr_ev (tendsto_pi_nhds.mp hp.snd_nhds 0)
        (hd'.mono fun h => (reset_keep h _).symm)
    · intro i
      have ha := sub_pos.mpr ((hb i).2.trans (show (0.01:ℝ) < 1 by norm_num))
      exact Cv.congr_ev (aux ha (tendsto_pi_nhds.mp hp.snd_nhds i.succ))
        (hd'.mono fun h => (reset_tail h ..).symm)

theorem reset_emit {Z : Zoom} (hc : Z.Charted) (r u : ℝ) (p : Phase 3) :
    dir (Z.emit u u (reset Z.b (depth Z.b r u) (Z.read r u p))) = dir p := /-impl-/ by
  rw [reset, Z.emit_dil, ← Z.read_change, hc.emit_read, dir_dil (depth_pos ..)]

include h

theorem axis_emit (r u : ℝ) {a : ℝ} (ha : a < 0) :
    (S.zoom.emit r u (coreQ a)).2 ≠ 0 ∧
      dir (S.zoom.emit r u (coreQ a)) = dir (S.mark.z u) := /-impl-/ by
  refine ⟨freq_pos.mp (h.axis_basin ha rfl).freq_pos, ?_⟩
  rw [coreQ, ← h.M_mark a r u, M, h.charted.emit_read, dir_dil (h.amp_pos ha ..)]

end
end Blowdown
open Blowdown

/-! ## Intrinsic criterion: tracking the periodic marked direction -/

-- begin internal

theorem shift (u : ℋ ℝ) :
    ∃ (r : ℋ ℝ) (r₀ : ℝ), Cv r r₀ ∧ Cv (dir (S.mark.z u)) (dir (S.mark.z r₀)) ∧
      Ev (S.zoom.emit u u = S.zoom.emit r r ∧
        ∀ p, S.zoom.Basin r p → S.zoom.Basin u p) := by
  obtain ⟨n, r₀, hr⟩ := exists_cv_mod u h.opt.pos
  let r : ℋ ℝ := u - (n:ℝ) * S.L
  change Cv r r₀ at hr
  have he : Ev (r + (n:ℝ) * S.L = u) := .all (sub_add_cancel ..)
  refine ⟨r, r₀, hr, ?_, ?_⟩
  · refine Cv.post ?_ (dir_reg (h.opt.mark.ne _)).continuousAt
    refine (hr.post (h.opt.mark.deriv_z _).continuousAt).congr_ev ?_
    evt [he]
    rw [← he, h.opt.mark.periodic_z.int_mul n r]
  · evt [he]
    rw [← he]
    have hd := h.echo.zsmul n
    exact ⟨hd.emit r r, fun _ => hd.basin⟩

theorem tracks_dir {t : ℝ} {p : Phase 3} (hp : S.zoom.Basin t p) :
    Tendsto (fun u => dist (dflow S.zoom.g t u p) (dir (S.mark.z u))) atBot (𝓝 0) := by
  apply tendsto_of_follows
  intro u hu
  obtain ⟨r, r₀, hr, hm, he⟩ := h.shift u
  let a := (S.zoom.label 0 t p).2 0
  let q := coreQ a
  have hd : Cv (depth S.v 0 u) 0 := limit_depth h.rates.pos hu
  have hq : Cv (reset S.v (depth S.v 0 u) (S.zoom.sample 0 t p u)) q :=
    reset_cv h.rates.weights hd (.all (depth_pos ..)) (hp.limit.comp hu)
  obtain ⟨nh, eq⟩ := axis_emit h r₀ r₀ hp.neg
  have hc := (Cv.post (hr.prodMk_nhds (hr.prodMk_nhds hq))
    (h.charted.emit_reg (r₀, r₀, q) trivial).continuousAt).post (dir_reg nh).continuousAt
  dsimp only at hc
  rw [eq] at hc
  have ht : Cv (dflow S.zoom.g t u p) (dir (S.mark.z r₀)) := by
    refine hc.congr_ev ?_
    evt [he]
    rw [← he.1]
    exact reset_emit h.charted 0 u _
  simpa only [dist_self] using ht.dist hm

-- end internal

/-- An equivalent criterion for basin is direction tracking of the mark. -/
public theorem basin_iff {t : ℝ} {p : Phase 3}
    (hf : ∀ u ≤ t, Flows S.zoom.g 0 t u p) :
    S.zoom.Basin t p ↔
      Tendsto (fun u => dist (dflow S.zoom.g t u p) (dir (S.mark.z u))) atBot (𝓝 0) := /-impl-/ by
  refine ⟨h.tracks_dir, fun htrack => ?_⟩
  obtain ⟨u, hu, hut⟩ := exists_follows (eventually_le_atBot t).frequently
  obtain ⟨r, r₀, hr, hm, he⟩ := h.shift u
  have ht : Cv (dflow S.zoom.g t u p) (dir (S.mark.z r₀)) :=
    (tendsto_iff_of_dist (htrack.comp hu)).mpr hm
  apply Ev.const_iff.mp
  evt [hut, he, Cv.ev (hr.prodMk_nhds ht) (h.decodes.nhds (h.mark_basin r₀).dir)] with hut he hd
  have w := hf _ hut
  have hb : S.zoom.Basin u (dir (flow S.zoom.g 0 t u p)) := he.2 _ hd
  have hp := hb.dil (freq_pos.mpr w.good.snd_ne)
  rw [dil_dir] at hp
  simpa only [w.flow_symm] using hp.flow w.symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds
