module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Board.Verification
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.LocalTrace
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFrame.Readout
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-! # Reading actual dynamics in a slot frame

See also `PhysicalRecovery` (lab estimates) and `Construction` (the march).
For a mesh step at a site, we obtain an *Euler* update for vorticity
with error at most ε times the time step (and exact on a zero-time step).
This is what allows us to renew the residual aims.
Also, the vorticity transition across epoch seams is exact (though the
frame velocities can change).

Between two mesh times freeze the frame at *left* and don't boost:
this static readout `w` has a perturbed vorticity equation and inherits
regularity trace bounds. The two nodes differ from it by translations
and boosts. We pack the result in a `Slice`, so that the approximate
Euler update follows from the local estimate (see `Glide`
for that estimate, using a frame in uniform motion).

More precisely:

* `obs`: using hits, provide observations including regularity:
  smooth, solenoidal, order-`k` site jets uniformly bounded.
* `vort`: the Euler update (`Site.Vort`),
  spatially tested on the arena.
* `SlotFrame.curl_issue`, `SlotFrame.curl_survive`: pass the curl at issue.

For obs and vort we use a geometric buffering condition: on the
arena and a slight enlargement, the radial weight (epoch units)
is no smaller than the site scale up to affordable factors, and
is within the giant radius. Thus GH's jet estimates apply on little
balls, and even in site units the mesh condition absorbs all
higher-than-first order costs. For the PDE defect itself the
laboratory → site transformation costs the fourth power of (epoch
length × site length), easily absorbed in the defect allowance.
We need just left vorticity derivatives to price the increment
(including at the far endpoint); we can also take zero-time steps.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade

open Analysis.IncompressibleFlow.Cubature Set
open scoped FastVector ContDiff

open SlotFrame

/-! ## From the physical trace to a slice -/

theorem lap_vort (F : Frame) {v : R3 → R3} (hv : ContDiff ℝ 2 v) (x : R3) :
    coordLaplacian (F.vort v) x = F.l ^ 4 • transp F.R (coordLaplacian v (F.space x)) := by
  -- Vorticity pull = seat push along the inverse frame.
  have he : F.symm.seat.push = F.vort := by rw [Frame.seat_push, Frame.symm_symm]
  rw [← he, F.symm.seat.lap_push hv.contDiffAt, he, Frame.vort,
    F.symm.seat_diffuse hv.contDiffAt, Frame.l_symm, inv_inv, map_smul, smul_smul,
    ← pow_add]

theorem rate_pull (F : Frame) {v : R3 → R3}
    (hv : ContDiff ℝ ∞ v) (ν) (x) :
    rate ν (F.pull v) (curl (F.pull v)) x =
      F.l ^ 4 • transp F.R (curlRhs ν v (F.space x)) := by
  have hd := hv.differentiable (by decide)
  have hc : ContDiff ℝ 2 (curl v) := contDiff_curl hv (by decide)
  rw [Frame.curl_pull F hd, rate, lap_vort F hc, F.fderiv_pull hd,
    F.fderiv_vort (hc.differentiable (by decide)), Frame.vort, Frame.pull]
  simp only [curlRhs, advect_eq_fderiv, smul_apply, mul_apply_eq_comp,
    map_sub, map_add, map_smul, F.rot.apply_transpose]
  rw [smul_sub, smul_add, smul_comm ν, smul_smul (F.l ^ 2), ← pow_add,
    smul_smul F.l, ← pow_succ']


variable {p : GeoBudget} {F : Frame} {e : Epoch} {v : ℝ → R3 → R3} {T ε : ℝ}
    {x : R3} (H : p.toParam.Trace ε v e T) (trace : p.toParam.LocalTrace ε v e T)

include trace in
/-- Transform PDE directly to the static site frame, on the unit clock. -/
theorem rate_static (hl : F.l ≤ p.P * p.R / 32)
    {D : ℝ} (hd : 0 ≤ D) {τ} (ht : MapsTo τ (Icc 0 1) (Icc 0 T))
    (he : ∀ t, τ t = τ 0 + t * (F.l ^ 2 * D)) :
    Equation p.ν D (ε / 32) (fun s => F.pull (e.rescale v (τ s))) x := by
  rcases eq_or_lt_of_le hd with eq|pos
  · subst D
    rw [show τ = fun _ => τ 0 from funext fun t => by simpa using he t]
    exact ⟨continuousOn_const, fun t _ => ⟨0, hasDerivWithinAt_const .., by simp⟩⟩
  let σ := fun s => e.timeLab (τ s)
  let G := e.f.comp F
  let f := fun s => curl (v s) (G.space x)
  let L := G.l ^ 2 • transp G.R
  let w := fun t => F.pull (e.rescale v (τ t))
  have weq t : w t = G.pull (v (σ t)) := (Frame.pull_comp ..).symm
  have eq : EqOn (fun s => curl (w s) x) (L ∘ (f ∘ σ)) (Icc 0 1) := by
    intro s hs
    change curl (w s) x = _
    rw [weq, Frame.curl_pull G ((trace.lab_smooth (ht hs)).differentiable (by decide))]
    rfl
  have aff : σ = fun t => σ 0 + t * (G.l ^ 2 * D) := by
    funext t
    unfold σ Epoch.timeLab
    rw [he t, show G.l = e.f.l * F.l from rfl]
    ring
  have hd' t : HasDerivAt σ (G.l ^ 2 * D) t := by
    rw [aff]
    simpa using (((hasDerivAt_id' t).mul_const (G.l ^ 2 * D)).const_add (σ 0))
  have mono : StrictMono σ := by
    rw [aff]
    exact fun _ _ hs => add_lt_add_right (mul_lt_mul_of_pos_right hs
      (mul_pos (sq_pos_of_pos G.pos) pos)) _
  have hc : ContinuousOn σ (Icc 0 1) := fun t _ => (hd' t).continuousAt.continuousWithinAt
  have hf := trace.curl_time (G.space x)
  refine ⟨(L.continuous.comp_continuousOn (hf.comp hc
    (fun _ hs => trace.mem (ht hs)))).congr eq, fun t hs => ?_⟩
  have hs' : t ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
  have lt : e.t < σ t :=
    (e.timeLab_mem (ht unitInterval.zero_mem)).1.trans_lt (mono hs.1)
  obtain ⟨y, hy, err⟩ := trace.vort _ ⟨lt, (trace.mem (ht hs')).2⟩ (G.space x)
  have d := L.hasFDerivAt.comp_hasDerivWithinAt t
    (hy.scomp t (hd' t).hasDerivWithinAt (s := Iic t)
      (fun _ hs => mono.monotone hs))
  refine ⟨_, d.congr_of_eventuallyEq ?_ (eq hs'), ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.1)]
      with s hs1 hs0
    exact eq (show s ∈ Icc 0 1 from ⟨hs0.le, le_trans hs1 hs.2⟩)
  · change ‖_ - D • rate _ (w t) (curl (w t)) _‖ ≤ _
    rw [weq t, rate_pull _ (trace.lab_smooth (ht hs'))]
    simp only [L, smul_apply, map_smul, smul_smul]
    rw [show G.l ^ 2 * D * G.l ^ 2 = D * G.l ^ 4 by ring, ← smul_sub, ← map_sub,
      norm_smul_of_nonneg (mul_nonneg hd (pow_nonneg G.pos.le _)),
      G.rot.transpose.norm, show G.l = e.f.l * F.l from rfl]
    unfold σ at err
    pay [err, trace.ε_nonneg, hl, p.one_le_P, p.one_le_R, hd, F.pos, e.f.pos]

/-! ## Budgets for reading snapshots -/

namespace GeoBudget

public theorem reserve_lower (p : GeoBudget) : p.P ≤ p.reserve :=
  le_mul_of_one_le_left p.P_pos.le p.one_le_J

theorem room (p : GeoBudget) : p.B ^ 8 ≤ p.P :=
  (p.pow_le_Q (by omega)).trans p.Q_le

public theorem B_reserve (p : GeoBudget) : p.B ≤ p.reserve :=
  p.B_le_Q.trans (p.Q_le.trans p.reserve_lower)

public theorem reserve_pos (p : GeoBudget) : 0 < p.reserve :=
  p.B_pos.trans_le p.B_reserve

public theorem mesh_bound (p : GeoBudget) : p.Lmesh ≤ 1 / p.J := by
  pay [p.mesh_pos, p.mesh, p.ε_le_one, p.one_le_J, p.one_le_P]

/-- Status of a snapshot, increment, or secant field for pricing in slot frames. -/
public structure Quote (p : GeoBudget) (k : ℕ) (c : ℝ) (u : R3 → R3) : Prop where
  order : k ≤ p.k
  nonneg : 0 ≤ c
  jet : ∀ x, JetBoundAt k 1 (p.core x) u x (c * p.J / p.core x)

variable {k : ℕ}

include H in
public theorem snapshot (hk : k ≤ p.k) {t} (ht : t ∈ Icc 0 T) :
    p.Quote k 1 (e.rescale v t) :=
  ⟨hk, zero_le_one, fun x => by
    rw [one_mul]
    exact (H.jet ht (p.core.pos x) le_rfl).order hk⟩

include H in
public theorem tick (hk : k ≤ p.k - 2)
    {s t} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hd : |t - s| ≤ p.Lmesh) :
    p.Quote k p.Lmesh (e.rescale v t - e.rescale v s) :=
  ⟨by omega, p.mesh_pos.le, fun x =>
    ((H.time hs ht (p.core.pos x) le_rfl).order hk).weaken
      (by pay [hd, abs_nonneg (t - s), p.one_le_core x, p.one_le_J])⟩

variable {c : ℝ} {u : R3 → R3}

theorem zoom_at (hk : k ≤ p.k) (hc : 0 ≤ c)
    (jet : JetBoundAt k 1 (p.core x) u x (c * p.J / p.core x)) (hl : F.l ≤ 2 * p.B ^ 7 * p.core x) :
    JetBoundAt k 1 (2 * F.l) u x (p.reserve / 32 * c / F.l) := by
  have room : (p.B ^ 8) ^ k * p.B ^ 8 ≤ p.P := by
    rw [← pow_mul, ← pow_add]
    exact (p.pow_le_Q (by omega)).trans p.Q_le
  have ge : 1 ≤ p.B ^ 8 := one_le_pow₀ p.one_le_B
  refine ((jet.scale ge).shrink ?_).weaken ?_
  · pay [hl, p.B_lb, p.core.pos x]
  · unfold reserve
    pay [hl, room, pow_nonneg (pow_nonneg p.B_pos.le 8) k, p.B_lb, hc, F.pos,
      p.core.pos x, p.one_le_P, p.one_le_J]

public theorem Quote.zoom (h : p.Quote k c u) (hl : F.l ≤ 2 * p.B ^ 7 * p.core x) :
    JetBoundAt k 1 (2 * F.l) u x (p.reserve / 32 * c / F.l) :=
  zoom_at h.order h.nonneg (h.jet x) hl

end GeoBudget

namespace GeoBudget

public structure Focus (p : GeoBudget) (F : Frame) (x : R3) : Prop where
  norm : ‖x‖ ≤ p.B
  scale : F.l ≤ p.B ^ 7 * p.core (F.space x)
  boost : ‖F.boost‖ ≤ p.B

theorem Focus.pull_at {k c u} (f : p.Focus F x) (hk : k ≤ p.k) (hc : 0 ≤ c)
    (jet : JetBoundAt k 1 (p.core (F.space x)) u (F.space x) (c * p.J / p.core (F.space x))) :
    JetBoundAt k 1 1 (F.pull u) x (p.reserve / 32 * c) :=
  (F.jet_pull ((zoom_at hk hc jet (by rw [mul_assoc]; pay [f.scale, F.pos])).shrink
    (by pay [F.pos]))).weaken
    (le_of_eq (mul_div_cancel₀ _ F.pos.ne'))

public theorem Quote.pull {k c u} (h : p.Quote k c u) (f : p.Focus F x) :
    JetBoundAt k 1 1 (F.pull u) x (p.reserve / 32 * c) :=
  f.pull_at h.order h.nonneg (h.jet _)

structure LocalFocus (p : GeoBudget) (F : Frame) (x : R3) : Prop extends p.Focus F x where
  within : PhysicalRecovery.d (F.space x) ≤ p.R

theorem LocalFocus.snapshot {k} (f : p.LocalFocus F x) (h : p.toParam.LocalTrace ε v e T)
    (hk : k ≤ p.k) {t} (ht : t ∈ Icc 0 T) :
    JetBoundAt k 1 1 (F.pull (e.rescale v t)) x (p.reserve / 32 * 1) :=
  f.pull_at hk zero_le_one (by simpa only [one_mul] using (h.spatial ht f.within).order hk)

theorem LocalFocus.tick {k} (f : p.LocalFocus F x) (h : p.toParam.LocalTrace ε v e T)
    (hk : k ≤ p.k - 2) {s t} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hd : |t - s| ≤ p.Lmesh) :
    JetBoundAt k 1 1 (F.pull (e.rescale v t - e.rescale v s)) x (p.reserve / 32 * p.Lmesh) :=
  f.pull_at (by omega) p.mesh_pos.le (((h.increment hs ht f.within).order hk).weaken
    (by pay [hd, abs_nonneg (t - s), p.one_le_core (F.space x), p.one_le_J]))

end GeoBudget

open GeoBudget

public theorem Panel.Good.focus {C} {g : Panel C} {f : ℕ → Frame} (h : g.Good p f)
    {a} (ha : a ≤ p.W) (hx : x ∈ (g a).zone) : p.Focus (f a) x where
  norm := le_trans (le_add_of_nonneg_left zero_le_one) ((h.ok a ha).size x hx.1)
  scale := by
    have z := h.zone ha hx
    rw [← div_le_iff₀' (pow_pos p.B_pos _), p.core_eq]
    exact z.1.trans (le_min z.2.2 (p.d_le _))
  boost := by
    rw [Frame.boost, norm_smul_of_nonneg (Frame.pos _).le, (Frame.rot _).transpose.norm]
    exact h.placed.boost a ha

/-! ## Reading a step -/

namespace Board.Block

variable {C : Type} {d : ℕ → Panel C} {cs : ℕ → ℕ → C} (b : Block p d cs) {i a : ℕ}

local notation "r" => rig d
local notation "F[" j "]" => SlotFrame.place (rig d) (GeoBudget.W p) j a
local notation "U" => SlotFrame.u (rig d) (GeoBudget.W p) e v

include b

theorem local_focus (hi : i ≤ p.K) (ha : a ≤ p.W) (hx : x ∈ (d i a).arena)
    {y} (hy : y ∈ Metric.closedBall x (1 / p.reserve)) : p.LocalFocus F[i] y := by
  have h := ((b.year a ha).site i hi).arena_zone x hx
    (Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le p.B_pos p.B_reserve) hy)
  exact ⟨(b.panel hi).focus ha h, ((b.panel hi).zone ha h).2.2⟩

public theorem focus (hi : i ≤ p.K) (ha : a ≤ p.W) (hx : x ∈ (d i a).arena)
    {y} (hy : y ∈ Metric.closedBall x (1 / p.reserve)) : p.Focus F[i] y :=
  (b.local_focus hi ha hx hy).toFocus

include trace in
/-- Observation, including regularity and a bound local to the arena. -/
public theorem obs_local (hi : i ≤ p.K) (ha : a ≤ p.W) (ht : (r).time i ≤ T)
    (fb : Feedback p d cs v e) (hit : Hit p d v e i) :
    (d i a).Obs p a (cs i a) (U i a) := by
  have ht : (r).time i ∈ Icc 0 T := ⟨(b.good.time_mem hi).1, ht⟩
  have hs := trace.smooth ht
  unfold SlotFrame.u
  refine ⟨hit.aim a ha, (b.panel hi).ready hit.close, fun _ => fb i hi a ha,
    Frame.smooth_vel _ hs, fun x => ?_, fun x hx => ?_⟩
  · rw [Frame.divg_vel _ (hs.differentiable (by decide)), trace.sol ht, mul_zero]
  · have f := b.local_focus hi ha hx (Metric.mem_closedBall_self (one_div_pos.mpr p.reserve_pos).le)
    rw [Frame.vel_boost]
    exact ((f.snapshot trace le_rfl ht).sub (.const _)).weaken
      (by pay [f.boost, p.room, p.B_lb, p.reserve_lower])

/-- Slice time remains close to its start (same mesh bound in epoch units). -/
public theorem since_start (hi : i ≤ p.K) {t} (ht : t ∈ Icc 0 1) :
    |(r).sliceTime i t - (r).time i| ≤ p.Lmesh := by
  rw [sliceTime, add_sub_cancel_left]
  have h := b.first.site i hi
  change |t * (d i 0).duration| ≤ _
  rw [abs_of_nonneg (mul_nonneg ht.1 h.knot.nonneg)]
  exact (mul_le_of_le_one_left h.knot.nonneg ht.2).trans h.mesh

include trace

public theorem ending_local (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T) :
    curl (U (i + 1) a) = curl ((r).moving p.W e v i a 1) := by
  have hd := (trace.smooth ⟨(b.good.time_mem hi).1, ht⟩).differentiable (by decide)
  have he := b.good.advance i hi a ha
  rw [b.good.synced i hi.le a ha] at he
  rw [u, moving, curl_glide, static, sliceTime_one]
  funext x
  rw [one_smul, add_comm _ x]
  have hx : F[i + 1].space x = F[i].space (x + ((r).knots i a).duration • F[i].boost) := by
    rw [Frame.space_add, Frame.boost, map_smul, map_smul, (Frame.rot _).apply_transpose,
      he.space, smul_comm ((r).knots i a).duration F[i].l, sq, mul_smul, mul_smul]
  rw [Frame.curl_vel _ hd, Frame.curl_pull _ hd, Frame.vort, Frame.vort, hx, he.len, he.rot]

public theorem slice_local (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T)
    (hx : x ∈ (d i a).arena) :
    Slice p.reserve p.ν (d i a).duration (ε / 32) p.Lmesh
      ((r).static p.W e v i a) F[i].boost x := by
  have hm : MapsTo ((r).sliceTime i) (Icc 0 1) (Icc 0 T) :=
    fun _ hs => Icc_subset_Icc (b.good.time_mem hi.le).1 ht (b.good.sliceTime_mem hi.le hs)
  have f := b.local_focus hi.le ha hx (Metric.mem_closedBall_self (one_div_pos.mpr p.reserve_pos).le)
  have n := (b.year a ha).site i hi.le
  refine {
    large := p.B_lb.trans p.B_reserve
    visc := ⟨p.ν_pos.le, p.visc.2.trans p.reserve_lower⟩
    nonneg := n.knot.nonneg
    short := n.mesh
    small := ?_
    boost := by pay [f.boost, p.room, p.reserve_lower, p.B_lb]
    smooth := fun _ hs => (Frame.smooth_pull _ (trace.smooth (hm hs))).differentiable (by decide)
    jet := fun _ hs _ hy => ?_
    diff := fun _ hs => ?_
    pde := fun _ => ?_ }
  · unfold reserve
    pay [n.knot.nonneg, n.mesh, p.mesh, p.ε_le_one, p.one_le_J, p.one_le_P]
  · simpa only [mul_one] using!
      (b.local_focus hi.le ha hx hy).snapshot trace ((Nat.le_succ 4).trans p.order) (hm hs)
  · rw [static, static, ← Frame.pull_sub]
    exact f.tick trace (by have := p.order; omega) (hm unitInterval.zero_mem) (hm hs)
      (by rw [sliceTime_zero]; exact b.since_start hi.le hs)
  · have cap : p.core (F[i].space x) ≤ p.R := p.core.le_cap _
    refine rate_static trace ?_ n.knot.nonneg hm ?_
    · pay [f.scale, cap, p.one_le_core (F[i].space x), p.B_lb, p.room]
    · intro t
      rw [sliceTime_zero, sliceTime, b.good.synced i hi.le a ha]
      rfl

/-- Euler update in site units. -/
public theorem vort_local (err : ε ≤ p.ε)
    (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T) :
    (d i a).Vort p (U i a) (U (i + 1) a) := by
  intro x hx
  rw [b.ending_local trace hi ha ht, beginning]
  have s := b.slice_local trace hi ha ht hx
  have mesh : Real.sqrt p.Lmesh * p.reserve ^ 1000 ≤ p.ε := p.mesh
  exact s.time.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (div_le_div_of_nonneg_right err (by norm_num)) le_rfl).trans
      (by pay [mesh, p.ε_le_one, p.mesh_pos, s.large])) s.nonneg)

/-! ## Specialization to whole-space traces -/

omit trace
include H

public theorem obs (hi : i ≤ p.K) (ha : a ≤ p.W) (ht : (r).time i ≤ T)
    (fb : Feedback p d cs v e) (hit : Hit p d v e i) :
    (d i a).Obs p a (cs i a) (U i a) :=
  b.obs_local (ε := ε) H hi ha ht fb hit

public theorem ending (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T) :
    curl (U (i + 1) a) = curl ((r).moving p.W e v i a 1) :=
  b.ending_local (ε := ε) H hi ha ht

public theorem slice (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T)
    (hx : x ∈ (d i a).arena) :
    Slice p.reserve p.ν (d i a).duration (ε / 32) p.Lmesh
      ((r).static p.W e v i a) F[i].boost x :=
  b.slice_local H hi ha ht hx

public theorem vort (err : ε ≤ p.ε)
    (hi : i < p.K) (ha : a ≤ p.W) (ht : (r).time (i + 1) ≤ T) :
    (d i a).Vort p (U i a) (U (i + 1) a) :=
  b.vort_local H err hi ha ht

end Board.Block
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
