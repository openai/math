module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Negative.Patch.NegPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# From shooting stability to stability of stationarity

On a small fixed aperture:

* At the actual negative (or the clean one), take a point in phase variables
  passing the masks, with small dimensionless stationarity residuals. It
  must be close to the **clean** center, up to the cost to change negatives.
  Indeed we can regard it as a string of approximate rays in the *clean*
  medium. Only ray comparison is needed.
* Conversely, closeness to that center gives such a residual estimate.

This works also when the observer's coordinates change; we'll use that
flexibility to identify germs.

No exponential recurrence at this stage: the kick criterion applies to the
interpolated string in one go. Momentum kicks are relative; we do not
assume any bounds for the interstitial frequencies of a residual test point.

Also invert stationarity, identify germs, and complete `NegAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Negative.Patch

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Param Ch Bichar
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "yc" => Budget.level YY

lemma row_bound {b : Budget} (u : Hy (V 3)) (A : Hy (Mat 3 3)) :
    (u ᵥ* A) 0 ≲[b] ‖u‖ * ‖A‖ := by
  refine b.of_at (b.const 3) (.of_forall ?_)
  intro
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ∑ i, |u i * A i 0| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin 3, ‖u‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm u i)
        (Matrix.norm_entry_le_entrywise_sup_norm A) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

lemma LJac_in {n : ℕ} (M : Plate n) (w : W) (u : ℝ) :
    jac4 M.src (in4 w u) = M.LJac w u := by
  rw [jac4, in4, tx_zero, sp_tx]; rfl

lemma pos_in {n : ℕ} (M : Plate n) (w : W) (u : ℝ) :
    pos4 M.src (in4 w u) = M.left w u := by
  rw [pos4, in4, tx_zero, sp_tx]; rfl

lemma pos_out {n : ℕ} (M : Plate n) (w : W) :
    pos4 M.dst (out4 w) = M.right w := by
  rw [pos4, out4, tx_zero, sp_tx]; rfl

lemma grid_step {n : ℕ} (N : Plate n) (z : W) (i : ℕ) :
    i ∈ (N.grid z).steps ↔ i ≤ n :=
  (Grid.mem_steps _).trans ((and_iff_right (Nat.zero_le _)).trans Nat.lt_succ_iff)

def Plate.node {n : ℕ} (M : Plate n) (w : W) (y : Y n) : Walk :=
  fun i => (M.x w y i, y.k i)

def Plate.arr {n : ℕ} (M : Plate n) (w : W) (y : Y n) (i : ℕ) : Phase :=
  (M.x w y (i+1), M.p w y i)

def thread {n : ℕ} (N : Plate n) (z : W) (r : Walk) : ℝ → Phase :=
  r.track (metric N.c) (N.grid z)

def normalize {n : ℕ} (N : Plate n) (z : W) (r : Walk) (t : ℝ) : Phase :=
  rescale (z .q)⁻¹ (thread N z r t)

section

variable [Scale] [Gait] [Master] {n : Hy ℕ}
  {M N : Family (Plate n)} {a γ ε : Hy ℝ} {w z : Hy W} {y : Family (Y n)}

lemma Encounter.weaken (h : Encounter M N a w z γ)
    (tiny : ε ≺[sub] 1) (cost : γ ≲[sub] ε) :
    Encounter M N a w z ε :=
  { h with
    tiny := tiny, dist := h.dist.trans cost
    time := fun hi => (h.time hi).trans cost
    src := fun t c => h.src t (cost.trans c)
    dst := fun c => h.dst (cost.trans c)
    move := fun c => h.move (cost.trans c) }

lemma Encounter.q (h : Encounter M N a w z ε) : w .q - z .q ≲[sub] ε :=
  coord_le h.dist _

structure Ballot (M N : Family (Plate n)) (a : Hy ℝ) (w z : Hy W)
    (y : Family (Y n)) (ε : Hy ℝ) : Prop extends Encounter M N a w z ε where
  res : Residual M.raw a w y ε

namespace Ballot

variable (h : Ballot M N a w z y ε)
include h

lemma nz {i : Hy ℕ} (hi : Ev (i ≤ n)) : Ev (y.k i ≠ 0) :=
  filter_all _ => (¡h.res.freq) _ ¡hi

/-- Clean propagation on one link goes to the intended arrival, up to
a relative kick. -/
lemma bounce {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    PhaseGap sub ε (N.castRay z i (M.node w y i)) (M.arr w y i) := by
  have d : PhaseGap sub ε (M.pred w y i, y.k i) (M.node w y i) :=
    PhaseGap.of_parts level_le_sub (h.nz hi) h.tiny (h.res.pred hi) .norm_gap_self
  exact (h.move .rfl hi d).symm.congr (.of_forall rfl) (h.panel.arrival hi (h.nz hi))

variable [Tempo]

lemma ratio {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    ‖(N.castRay z i (M.node w y i)).2‖ ≐[yc] ‖y.k i‖ :=
  h.trip.good.art.medium.freq (h.trip.cuts.near (le_more hi)) (h.trip.span_lim hi) (h.nz hi)

lemma walk :
    Walk.Trip sub (fun _ => ε) (stage (N.time z 0) (N.time z (n+1))) (metric N.c)
      (N.grid z) (M.node w y) := by
  have cuts := h.trip.cuts
  have l := cuts.near (.of_forall (Nat.zero_le _))
  have m := h.trip.good.art.medium
  have slots (i : Hy ℕ) (hi : Ev (i ∈ (N.grid z).steps)) : Ev (i ≤ n) :=
    hi.mono fun hi => (grid_step ..).mp hi
  refine ⟨⟨m.ok, l.symm.trans (without_expected_type cuts.near (.of_forall le_rfl)), ?_, .const _, ?_⟩,
    m.rebase l, ⟨?_, cuts.sparse⟩, level_le_sub, fun _ _ _ _ _ => .rfl,
    fun i hi => h.nz (slots i hi), fun _ _ => h.tiny, ?_⟩
  · exact Budget.Bound.of_le (step_pos.mono fun h => h.le) step_le_one
  · exact .of_forall (by intro; change (1:ℝ) ≤ 1.6; norm_num)
  · filter_upwards [cuts.short] with j s
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    have e := (grid_step ..).mp hi
    exact ⟨grid_mono s _ _ (Nat.zero_le _) (Nat.le_succ_of_le e),
      (sub_pos.mp (s i e).1).le, grid_mono s _ _ (Nat.succ_le_succ e) le_rfl,
      (s i e).2⟩
  · intro i hi hj
    have le := slots i hi
    have g := h.bounce le
    have r := (h.ratio le).mono level_le_sub
    have g' : PhaseGap sub ε (M.arr w y i) (M.node w y (i+1)) :=
      PhaseGap.of_parts level_le_sub g.right h.tiny .norm_gap_self
        ((h.res.link (hj.mono fun hi => Nat.lt_of_succ_lt_succ hi)).trans
          (.mul .rfl (r.2.trans (g.ratio.1.mono level_le_sub))))
    exact (g.trans g').bound_at r.1

omit [Tempo] in
lemma window {t : Hy ℝ} (ht : Ev (t ∈ N.b.times (pose z))) :
    Ev (t ∈ (N.grid z).window) := by
  filter_upwards [ht, h.trip.first, h.trip.last] with j ht l r
  change t ∈ Set.Icc (N.time z 0) (N.time z (n+1))
  rwa [l, r]

local notation "f" => normalize N z (M.node w y)

omit [Tempo] in
lemma unscale (t : Hy ℝ) :
    Ev (rescale (z .q) (f t) = thread N z (M.node w y) t) :=
  h.trip.here.pos.mono fun hp => by
    rw [normalize, ← rescale_mul, mul_inv_cancel₀ hp.ne', rescale_one]

lemma through {t : Hy ℝ} (ht : Ev (t ∈ N.b.times (pose z))) :
    Ev (rad (f t).1 ≤ 0.13265 ∧ (f t).2 ≠ 0) := by
  have hs := h.window ht
  have hi := (h.walk.index_mem hs).mono fun hi => (grid_step ..).mp hi
  let i : Hy ℕ := (N.grid z).index t
  have reach : Ev (|t - N.time z i| ≤ step) := by
    filter_upwards [h.walk.good.fits, hs, h.trip.cuts.short, hi] with j g hs s hi
    obtain ⟨-, l, r⟩ := g.index hs
    change N.time z i ≤ t at l
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact (sub_le_sub_right r _).trans (s i hi).2
  have near := h.trip.cuts.near (le_more hi)
  have d := h.trip.good.art.rad_short (e := M.node w y i) near reach (h.nz hi)
  filter_upwards [d, le_more hi, h.res.inner, h.walk.track_nonzero hs, h.trip.here.pos]
    with j d hi hr hn hp
  refine ⟨?_, smul_ne_zero (inv_ne_zero hp.ne') hn⟩
  let x := M.x w y i
  rw [← sub_add_cancel (f t).1 x]
  exact (rad_add_le _ _).trans ((add_le_add d (hr i hi)).trans (by norm_num))

lemma kick {s t : Hy ℝ} (hs : Ev (s ∈ N.b.times (pose z)))
    (ht : Ev (t ∈ N.b.times (pose z))) (lim : Lim (t-s)) :
    phaseErr ‖(f s).2‖ (f t) (ray N.b.g s (f s) t) ≲[sub] ε := by
  have l := h.window hs
  have g := (h.walk.kick l (h.window ht) lim).scale
    (h.trip.here.pos.mono fun hp => inv_ne_zero hp.ne')
  have g' : PhaseGap sub ε (ray (metric N.c) s (f s) t) (f t) :=
    g.congr (h.trip.here.pos.mono fun hp => (ray_rescale (inv_pos.mpr hp)).symm)
      (.of_forall rfl)
  have r := h.walk.medium.freq (h.walk.near l) lim (h.through hs).right
  exact .trans (.of_ev_eq (h.trip.clean.metric.mono fun hi => by rw [hi]))
    (g'.symm.bound_at (g'.ratio.2.trans r.1 |>.mono level_le_sub))

local notation "first" => N.b.l (pose z)
local notation "last" => N.b.r (pose z)

omit [Tempo] in
lemma start : Ev (f first = rescale (z .q)⁻¹ (M.node w y 0)) := by
  filter_upwards [h.trip.first] with j hj
  rw [normalize, thread, ← hj]
  exact congrArg _ (Walk.track_start (M.node w y) (metric N.c) (N.grid z))

lemma finish : PhaseGap sub ε (M.arr w y n) (rescale (z .q) (f last)) := by
  refine ((h.bounce (i := n) (.of_forall le_rfl)).symm.trans
    (h.walk.arrival (.of_forall ((grid_step N z n).mpr le_rfl)))).congr (.of_forall rfl) ?_
  filter_upwards [h.trip.last, h.unscale last] with j l r
  rw [r, ← l]
  rfl

omit [Tempo] in
lemma chart :
    Twin M.src N.src (in4 w (y .u)) (in4 z (y .u)) ε :=
  h.src h.tiny .rfl h.res.label .gap_self

omit [Tempo] in
lemma atLeft :
    ‖(f first).1 - N.b.inPos (pose z) (y .u)‖ ≲[sub] ε := by
  refine .trans (.norm_ev_eq ?_) h.chart.pos
  filter_upwards [h.start, h.trip.clean.bow_src] with j s e
  rw [s, Bow.inPos, e, pos_in, pos_in, Plate.node, x_zero]; rfl

lemma atRight :
    ‖(f last).1 - N.b.outPos (pose z)‖ ≲[sub] ε := by
  refine h.finish.symm.xgap.norm_gap_trans
    (.trans (.norm_ev_eq ?_) (h.dst .rfl).pos)
  filter_upwards [h.trip.clean.bow_dst] with j e
  rw [Plate.arr, x_last, Bow.outPos, e, pos_out, pos_out]; rfl

omit [Tempo] in
lemma unit :
    N.b.cot (pose z) (y .u) (f first).2 0 - 1 ≲[sub] ε := by
  have dJ : ‖M.LJac w (y .u) - N.LJac z (y .u)‖ ≲[sub] ε := by
    simpa only [LJac_in] using h.chart.jac
  have drow := (row_bound (y.k 0) (M.LJac w (y .u) - N.LJac z (y .u))).trans
    ((h.res.first.1.mono level_le_sub).mul_left dJ)
  simp only [Matrix.vecMul_sub, Pi.sub_apply] at drow
  have r : (y.k 0 ᵥ* N.LJac z (y .u)) 0 - z .q ≲[sub] ε :=
    drow.gap_symm.gap_trans
      ((.gap_symm (.trans (.of_ev_eq ((h.panel.leftErr h.res.label).mono Eq.symm)) h.res.left) :
        M.lip w y 0 - w .q ≲[sub] ε).gap_trans h.toEncounter.q)
  have qi : (z .q)⁻¹ ≲[sub] 1 := by
    simpa only [inv_one] using (h.trip.here.q.inv.1.mono level_le_sub)
  refine .trans (.of_ev_eq ?_) (qi.mul_left r)
  filter_upwards [h.start, h.trip.clean.bow_src, h.trip.here.pos] with j s e hp
  rw [s, Bow.cot, e, mul_sub, inv_mul_cancel₀ hp.ne']
  change (((z .q)⁻¹ • y.k 0) ᵥ* N.LJac z (y .u)) 0 - 1 = _
  rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]

omit [Tempo] [Scale] [Gait] [Master] h in
private lemma chain {p q r s t : Phase} {a : ℝ}
    (pq : ‖p-q‖ ≤ a) (qr : ‖q-r‖ ≤ a) (rs : ‖r-s‖ ≤ a) (ts : ‖t-s‖ ≤ a) :
    ‖p-t‖ ≤ 4*a := by
  have st := (norm_sub_rev s t).trans_le ts
  have rt := (norm_sub_le_norm_sub_add_norm_sub r s t).trans (add_le_add rs st)
  have qt := (norm_sub_le_norm_sub_add_norm_sub q r t).trans (add_le_add qr rt)
  exact ((norm_sub_le_norm_sub_add_norm_sub p q t).trans (add_le_add pq qt)).trans (by linarith)

omit [Tempo] in
lemma left : Ev (N.b.rayGap (pose z) f first ≤ 4*a) := by
  have ha := h.panel.fixed
  filter_upwards [h.start, h.res.enter, ha.bounds h.mark_l, h.trip.left, ha.pos,
    h.trip.here.pos] with i s en d l hp q
  rw [Bow.rayGap, s, normed_rescale (inv_pos.mpr q), Bow.path, ray_self]
  exact chain (q := normed (M.node w y 0)) (by rw [sub_self, norm_zero]; exact hp.le) en d
    (l.trans (div_le_self hp.le (by norm_num)))

lemma right : Ev (N.b.rayGap (pose z) f last ≤ 4*a) := by
  have ha := h.panel.fixed
  have d₁ := ha.bounds ((h.finish.symm.normed_gap.trans_strict h.tiny).antitone level_le_sub)
  filter_upwards [d₁, h.res.leave, ha.bounds h.mark_r, h.trip.right, ha.pos,
    h.trip.here.pos] with i d₁ en d r hp q
  rw [normed_rescale q] at d₁
  exact chain d₁ en d (r.trans (div_le_self hp.le (by norm_num)))

lemma stable :
    (y .u - N.b.u (pose z) ≲[sub] ε) ∧
    ∀ t : Hy ℝ, Ev (t ∈ N.b.times (pose z)) →
      ‖f t - N.b.path (pose z) t‖ ≲[sub] ε := by
  obtain ⟨θ, hθ, hs⟩ := h.trip.stable
  refine hs ε f (y .u)
    ⟨h.tiny, ev_forall.mpr (fun _ => ev_imp.mpr h.through), fun _ _ => h.kick, ?_,
      filter_all _ => (¡h.left).trans ¡hθ,
      filter_all _ => (¡h.right).trans ¡hθ,
      h.atLeft, h.unit, h.atRight⟩ (by simp)
  filter_upwards [h.res.label, h.trip.label, hθ] with i l r θ
  exact ((abs_sub ..).trans (add_le_add l r)).trans
    (by have hp := (abs_nonneg _).trans l; linarith only [hp, θ])

lemma node {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    PhaseGap sub ε (M.node w y i) (N.ref z i) := by
  have ht := filter_all _ => (¡h.trip.times) _ ¡(le_more hi)
  have s := h.stable.2 (N.time z i) ht
  have fr := h.trip.goal.freq _ ht
  have g := (PhaseGap.of_diff level_le_sub fr.2 h.tiny s.norm_gap_symm).symm
  refine (h.walk.input (hi.mono fun hi => (grid_step ..).mpr hi)).trans ?_
  exact (g.scale (h.trip.here.pos.mono fun h => h.ne')).congr (h.unscale _) (.of_forall rfl)

lemma center : ‖y - N.Y₀ z‖ ≲[sub] ε := by
  refine Writes.bound (.of_forall (writes_sub M N w z y _)) h.stable.1 ?_ ?_
  · intro i hi
    have kg := (h.node hi).symm.kgap_at (h.trip.ref_freq (le_more hi)).1
    simp only [mul_one] at kg
    refine .trans (.norm_ev_eq ?_) kg.norm_gap_symm
    filter_upwards [h.trip.k, hi] with j hk hi
    rw [hk i hi]; rfl
  · intro i hi
    have le : Ev (i+1 ≤ n) := hi
    refine .trans (.norm_ev_eq ?_) (h.node le).xgap
    filter_upwards [h.trip.x, le_more le] with j hx hi
    rw [hx _ hi]; rfl

end Ballot

lemma Encounter.stable [Tempo] (h : Encounter M N a w z γ)
    (r : Residual M.raw a w y ε) (c : γ ≲[sub] ε) :
    ‖y - N.Y₀ z‖ ≲[sub] ε :=
  Ballot.center ⟨h.weaken r.tiny c, r⟩

/-! ### Propagating the cost in the other direction -/

structure Haze (M N : Family (Plate n)) (a : Hy ℝ) (w z : Hy W)
    (y : Family (Y n)) (ε : Hy ℝ) : Prop extends Encounter M N a w z ε where
  delta : ‖y - N.Y₀ z‖ ≲[sub] ε

namespace Haze

variable (h : Haze M N a w z y ε)
include h

lemma u : y .u - N.b.u (pose z) ≲[sub] ε :=
  -- coordinate estimate with varying index space
  .trans (.of_abs_le (.of_forall
    ((norm_le_pi_norm (y-N.Y₀ z) .u).trans (le_abs_self _)))) h.delta

lemma label : Ev (|y .u| ≤ a) := by
  have ha := h.panel.fixed
  have d := ha.quarter.bounds ((h.u.abs.trans_strict h.tiny).antitone level_le_sub)
  filter_upwards [d, h.trip.label, ha.pos] with i d l hp
  rw [← sub_add_cancel (y .u) (N.b.u (pose z))]
  exact (abs_add_le ..).trans ((add_le_add d l).trans (by linarith only [hp]))

lemma chart :
    Twin M.src N.src (in4 w (y .u)) (in4 z (N.b.u (pose z))) ε :=
  h.src h.tiny .rfl h.label h.u

lemma x {i : Hy ℕ} (hi : Ev (i ≤ n+1)) :
    ‖M.x w y i - N.x z (N.Y₀ z) i‖ ≲[sub] ε := by
  have cases' : Ev (i = 0 ∨ i = n+1 ∨ (0 < i ∧ i ≤ n)) := hi.mono fun _ => by omega
  simp only [ev_or] at cases'
  rcases cases' with c | c | c
  · exact .trans (.norm_ev_eq (c.mono fun e => by
      rw [e, x_zero, x_zero, pos_in, pos_in]; rfl)) h.chart.pos
  · exact .trans (.norm_ev_eq (c.mono fun e => by
      rw [e, x_last, x_last, pos_out, pos_out])) (h.dst .rfl).pos
  · refine .norm_of_le ?_ h.delta
    filter_upwards [c] with j c
    simpa only [Nat.sub_add_cancel c.1] using
      (writes_sub M N w z y (N.Y₀ z)).x_le (i-1) (by omega)

lemma x_ref {i : Hy ℕ} (hi : Ev (i ≤ n+1)) :
    ‖M.x w y i - (N.ref z i).1‖ ≲[sub] ε :=
  .trans (.norm_ev_eq (filter_all _ => by rw [(¡h.trip.x) i ¡hi])) (h.x hi)

lemma k_ref {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    ‖y.k i - (N.ref z i).2‖ ≲[sub] ε :=
  .norm_of_le (filter_all _ => by rw [← (¡h.trip.k) i ¡hi]; exact k_gap _ _ i ¡hi) h.delta

lemma start {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    PhaseGap sub ε (M.node w y i) (N.ref z i) := by
  refine (PhaseGap.of_diff level_le_sub (h.trip.ref_freq (le_more hi)).2 h.tiny
    (.norm_gap_symm ?_)).symm
  refine .norm_of_le (.of_forall ?_) ((h.x_ref (le_more hi)).add (h.k_ref hi))
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

lemma clear : Clear M a w y where
  panel := h.panel
  label := h.label
  freq hi :=
    ((h.start hi).ratio.mono level_le_sub).trans (h.trip.ref_freq (le_more hi))
  inner := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have d := ((h.x_ref hi).trans_strict h.tiny).antitone level_le_sub
    have e := OnPatch.small_lt d (.const 0.000001) (.of_forall (by norm_num))
    filter_upwards [h.trip.ref_inner, hi, e] with j hr hi e
    have s : Real.sqrt (↑(3 : ℕ)) ≤ 2 :=
      (Real.sqrt_le_iff).mpr (by norm_num)
    rw [← sub_add_cancel (M.x w y i) (N.ref z i).1]
    have d := (rad_le _).trans (mul_le_mul s e.le (norm_nonneg _) (by norm_num))
    exact (rad_add_le _ _).trans ((add_le_add d (hr i hi)).trans (by norm_num))

lemma predict {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    (‖M.pred w y i - M.x w y i‖ ≲[sub] ε) ∧
    (‖M.p w y i - (N.ref z (i+1)).2‖ ≲[sub] ε) := by
  have g := (h.move .rfl hi (h.start hi)).congr (.of_forall rfl)
    (filter_all _ => (¡h.trip.cast) i ¡hi)
  obtain ⟨pred, mom⟩ := h.clear.cast_error hi h.tiny (.of_forall rfl)
    (g.xgap.norm_gap_trans (h.x_ref (succ_more hi)).norm_gap_symm)
  have d := g.symm.kgap_at (h.trip.ref_freq (succ_more hi)).1
  simp only [mul_one] at d
  exact ⟨pred, mom.norm_gap_trans d.norm_gap_symm⟩

lemma first : ‖y.k 0‖ ≐[yc] 1 :=
  (h.start (.of_forall (Nat.zero_le _))).ratio.trans h.trip.ref_entrance

lemma finish :
    PhaseGap sub ε (M.arr w y n) (N.ref z (n+1)) := by
  have u := h.trip.ref_freq (.of_forall le_rfl)
  refine (PhaseGap.of_diff level_le_sub u.2 h.tiny (.norm_gap_symm ?_)).symm
  refine .norm_of_le (.of_forall ?_) ((h.x_ref (.of_forall le_rfl)).add
    (h.predict (.of_forall le_rfl)).2)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

lemma last : ‖M.p w y n‖ ≐[yc] 1 :=
  h.finish.ratio.trans h.trip.ref_exit

lemma stamp {p q : Hy Face} {e g e' : Hy Phase}
    (cmp : PhaseGap sub ε e g)
    (eq : Ev (normed g = normed e'))
    (mark : ‖normed (mark p) - normed (mark q)‖ ≺[yc] 1) :
    sightGap p e - sightGap q e' ≺[yc] 1 := by
  have d := ((cmp.normed_gap.trans_strict h.tiny).antitone level_le_sub).add mark
  refine Budget.Bound.trans_strict (.of_abs_le ?_) d
  filter_upwards [eq] with i eq
  unfold sightGap
  rw [← eq]
  refine (abs_norm_sub_norm_le ..).trans (LE.le.trans ?_ (le_abs_self _))
  rw [sub_sub_sub_comm]
  exact norm_sub_le ..

lemma enter_cmp : M.enter w y - sightGap N.src (N.b.start (pose z)) ≺[yc] 1 :=
  h.stamp (h.start (.of_forall (Nat.zero_le _))) h.trip.normed_l h.mark_l

lemma leave_cmp : M.leave w y - sightGap N.dst (N.b.finish (pose z)) ≺[yc] 1 :=
  h.stamp h.finish h.trip.normed_r h.mark_r

lemma settle : Settle M a w y := by
  have ht := h.panel.fixed
  have bound {p q : Hy ℝ} (c : p-q ≺[yc] 1) (hq : Ev (q ≤ a/4)) : Ev (p ≤ a) := by
    filter_upwards [ht.quarter.bounds c, hq, ht.pos] with _ h1 h2 h3
    linarith only [h1, h2, h3]
  exact ⟨h.clear, bound h.enter_cmp h.trip.left,
    bound h.leave_cmp h.trip.right, h.first⟩

lemma stamp_small (hz : ‖pose z‖ ≺[yc] 1) :
    (M.enter w y ≺[yc] 1) ∧ (M.leave w y ≺[yc] 1) := by
  obtain ⟨-, l, r⟩ := h.trip.clean.small h.trip.goal hz
  constructor
  · simpa only [sub_add_cancel] using h.enter_cmp.add l
  · simpa only [sub_add_cancel] using h.leave_cmp.add r

lemma lip :
    M.lip w y 0 - N.lip z (N.Y₀ z) 0 ≲[sub] ε := by
  have dj : ‖M.LJac w (y .u) - N.LJac z (N.Y₀ z .u)‖ ≲[sub] ε := by
    simpa only [LJac_in, Plate.Y₀, center, Y.tab_u] using h.chart.jac
  have nj : ‖N.LJac z (N.Y₀ z .u)‖ ≲[yc] 1 := by
    simpa only [LJac_in] using h.trip.clear.src.jac
  have dk := Budget.Bound.norm_of_le (.of_forall (k_gap y _ 0 (Nat.zero_le _))) h.delta
  have r := (row_bound _ _).trans ((h.first.1.mono level_le_sub).mul_left dj)
  have s := (row_bound _ _).trans (dk.mul_right (nj.mono level_le_sub))
  simp only [Matrix.vecMul_sub, Pi.sub_apply] at r
  simp only [Matrix.sub_vecMul, Pi.sub_apply] at s
  exact r.gap_trans s

lemma leftErr : M.leftErr w y ≲[sub] ε := by
  have zero := h.trip.leftErr
  have cmp := h.toEncounter.q.sub h.lip
  refine .trans (.of_ev_eq ?_) cmp
  filter_upwards [zero, h.trip.toPanel.leftErr h.trip.clear.label, h.panel.leftErr h.label]
    with i zero r s
  rw [sub_sub_sub_comm, ← r, zero, sub_zero, s]

lemma grad : ‖M.grad w y‖ ≲[sub] ε :=
  Writes.bound (h.clear.regular.mono fun hi => writes_grad M w y hi) h.leftErr
    (fun _ hi => (h.predict hi).1) fun i hi =>
      (h.predict (hi.mono fun hi => hi.le)).2.norm_gap_trans
        (h.k_ref (i := i+1) hi).norm_gap_symm

end Haze

/-! Comparisons at identical observer coordinates -/

omit [Gait] [Master] in
lemma smul_gap {x y : Hy (V 3)} {q : Hy ℝ}
    (hq : q ≐[yc] 1) (h : ‖x-y‖ ≲[sub] ε) :
    ‖q • x - q • y‖ ≲[sub] ε := by
  simp only [← smul_sub, norm_smul]
  exact (hq.1.abs.mono level_le_sub).mul_left h

namespace Haze

local notation "width" => hh ^ (1 + overshoot)

variable (h : Haze M N a z z y ε)
include h

lemma left (cost : ε ≲[sub] width) :
    ‖y.k 0 - M.leftSlope z y‖ ≲[sub] width := by
  have d := (h.trip.clean.forward_src h.trip.goal).slope.norm_gap_trans
    (h.chart.cov.norm_gap_symm.trans cost)
  refine ((h.k_ref (.of_forall (Nat.zero_le _))).trans cost).norm_gap_trans
    (.trans (.norm_ev_eq ?_) (smul_gap h.panel.here.q d))
  filter_upwards [h.trip.ref_l] with i r
  rw [r, leftSlope, time_zero, x_zero, cov4, Face.time_loc, Face.sp_loc, in4, tx_zero, sp_tx]
  rfl

lemma right (cost : ε ≲[sub] width) :
    ‖M.p z y n - M.rightSlope z y‖ ≲[sub] width := by
  have d := (h.trip.clean.forward_dst h.trip.goal).slope.norm_gap_trans
    ((h.dst .rfl).cov.norm_gap_symm.trans cost)
  refine ((h.predict (.of_forall le_rfl)).2.trans cost).norm_gap_trans
    (.trans (.norm_ev_eq ?_) (smul_gap h.panel.here.q d))
  filter_upwards [h.trip.ref_r] with i r
  rw [r, rightSlope, time_last, x_last, cov4, Face.time_loc, Face.sp_loc,
    out4, tx_zero, sp_tx]
  rfl

/-- It only remains to provide Hessian invertibility. -/
lemma contact (hit : Hit M a z y) (cost : ε ≲[sub] width)
    (unit : Ev ((M.H z y).det ≠ 0) ∧ (‖(M.H z y)⁻¹‖ ≲[sub] 1)) :
    Contact M.raw N.δ z y where
  grad := hit.grad
  leftErr := hit.left
  pred := hit.preds
  link := hit.links
  phase := hit.phase
  inner := hit.inner
  freq := hit.freq
  first := h.first
  last := h.last
  enter hz := (h.stamp_small hz).1
  leave hz := (h.stamp_small hz).2
  label := (h.u.trans cost).gap_trans h.trip.goal.label
  left := h.left cost
  right := h.right cost
  symm := h.clear.symm
  det := unit.1
  inv := unit.2

end Haze

lemma Encounter.close [Tempo] {d : Hy ℝ}
    (e : Encounter M N a z z (hh ^ d)) (hit : Hit M a z y) :
    Close M.raw N.raw d z y (N.Y₀ z) := by
  have h : Haze M N a z z y (hh ^ d) :=
    ⟨e, e.stable (hit.residual_any e.tiny) .rfl⟩
  refine ⟨e.time, h.delta, h.x, ?_⟩
  refine .trans (.of_ev_eq ?_) ((e.panel.here.q.1.mono level_le_sub).mul_left h.u)
  filter_upwards [hit.phase, e.trip.hit.phase] with i m n
  rw [m, n, ← mul_sub]
  rfl

end

/-! ### Inverting stationarity

For the nondegeneracy estimate we test the residual on a sphere of
radius wavelength in all the phase variables. This avoids linearized
shooting estimates separate from the BVP estimate.

Here we use the strong comparison cost of the actual negative.
-/

def depth : Hy ℝ := 3 * A
def fog [Scale] : Hy ℝ := hh ^ depth

lemma depth_three : Ev (3 ≤ depth) := by
  refine .of_forall ?_
  intro
  have h : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A from giant_pos _)
  unfold depth
  linarith only [h]

lemma pen_three : Ev (3 ≤ penOrd) :=
  (Std.const (k := 0) 2).lt_giant (by decide)

section proof

variable [Scale]

lemma fog_small (ok : Scale.Ok) : fog ≺[sub] hh := by
  have h := ok.rpow_le depth_three
  refine h.trans_strict ?_
  simpa only [Real.rpow_one] using (ok.rpow_lt_rpow (.const 3) (.const 1)).mpr
    (.of_forall (by norm_num))

lemma fog_tiny (ok : Scale.Ok) : fog ≺[sub] 1 :=
  (fog_small ok).trans ok.strict

lemma fog_le (ok : Scale.Ok) : fog ≲[sub] hh ^ (1 + overshoot) := by
  refine ok.rpow_le ?_
  filter_upwards [depth_three, overshoot_range] with _ h o
  linarith only [h, o.2]

lemma common_rate {x y r : Hy ℝ} (hx : x ≺[sub] r) (hy : y ≺[sub] r) :
    ∃ s : Hy ℝ, x ≲[sub] s ∧ y ≲[sub] s ∧ s ≺[sub] r := by
  rcases sub.total x y with h|h
  · exact ⟨_, h, .rfl, hy⟩
  · exact ⟨_, .rfl, h, hx⟩

variable {n : Hy ℕ} {M N : Family (Plate n)}
  {a γ ε : Hy ℝ} {w z : Hy W} {y : Family (Y n)}

lemma residual_mono {P : Family (Negative n)} {a' : Hy ℝ}
    (r : Residual P a w y ε) (le : Ev (a ≤ a')) (tiny : γ ≺[sub] 1) (c : ε ≲[sub] γ) :
    Residual P a' w y γ :=
  { r with
    tiny := tiny
    label := filter_all _ => (¡r.label).trans ¡le
    enter := filter_all _ => (¡r.enter).trans ¡le
    leave := filter_all _ => (¡r.leave).trans ¡le
    left := r.left.trans c
    pred := fun hi => (r.pred hi).trans c
    link := fun hi => (r.link hi).trans (c.mul .rfl) }

variable [Gait] [Master]

lemma Clear.low_two (h : Clear M a w y) :
    XJet 2 0 0 (Function.uncurry M.raw.grad) (w, y) :=
  h.grad_lo (.const 2) pen_three

lemma Clear.two (h : Clear M a w y) :
    VJet sub 2 1 (M.grad w) y := by
  let : Fact Scale.Ok := ⟨h.panel.good.art.ok⟩
  have pair : LocalJet 2 0 (fun v => (w, v)) y :=
    .pair (.const _) .id
  have g := XJet.comp_centered (f := fun v => (w, v)) (x := y) h.low_two pair (.const 2)
  exact XJet.zero_zero.mp g

namespace Encounter

lemma halo (h : Encounter M N a w z γ) (d : ‖y - N.Y₀ z‖ ≺[sub] 1) :
    Settle M a w y :=
  let ⟨_, c, dy, t⟩ := common_rate h.tiny d
  Haze.settle ⟨h.weaken t c, dy⟩

variable [Tempo]

lemma near (h : Encounter M N a w z γ) (r : Residual M.raw a w y ε) :
    ‖y - N.Y₀ z‖ ≺[sub] 1 :=
  let ⟨_, c, de, t⟩ := common_rate h.tiny r.tiny
  (h.stable (residual_mono r (.of_forall le_rfl) t de) c).trans_strict t

lemma haze (h : Encounter M N a w z γ) (hit : Hit M a w y) :
    Haze M N a w z y γ :=
  ⟨h, h.stable (hit.residual_any h.tiny) .rfl⟩

variable (h : Encounter M N a w z fog)
include h

lemma cage : Cage sub (M.grad w) (N.Y₀ z) hh := by
  have ok := h.panel.good.art.ok
  refine ⟨ok.pos, ok.strict, ?_, ?_, fun _ d => (h.halo d).two⟩
  · exact (Haze.grad ⟨h, .norm_gap_self⟩).trans_strict (fog_small ok)
  intro v hv
  by_contra hn
  obtain ⟨s, c, g, t⟩ := common_rate (fog_small ok) hn
  have d := (Budget.Bound.of_ev_eq hv).trans_strict ok.strict
  have r := (h.halo d).residual (t.trans ok.strict) g
  exact t (.trans (.of_ev_eq (hv.mono Eq.symm)) (h.stable r c))

lemma unit (hit : Hit M a w y) : VUnit sub (fderiv ℝ (M.grad w) y) :=
  h.cage.unit ((h.haze hit).delta.trans_strict h.tiny)

lemma precise (hit : Hit M a w y) {v : Family (Y n)}
    (r : Residual M.raw a w v ε) : ‖v-y‖ ≲[sub] ε := by
  have d := h.near r
  refine (h.cage.anti d ((h.haze hit).delta.trans_strict h.tiny)).trans ?_
  refine .trans (.norm_ev_eq ?_) ((h.halo d).bound_grad r)
  exact hit.grad.mono fun h => by rw [h, sub_zero]

end Encounter

/-- Choose a root at each point. -/
def develop {n : ℕ} (M N : Plate n) (d : ℝ) (z : W) : Y n :=
  Classical.epsilon fun y => ‖y - N.Y₀ z‖ ≤ d ∧ M.grad z y = 0

lemma Encounter.develops [Tempo] (h : Encounter M N a z z fog) :
    Hit M a z (develop M N hh z) := by
  have cage := h.cage
  obtain ⟨v, dv, eq⟩ := cage.solve
  have d := dv.trans_strict cage.seed
  have e : Ev (‖develop M N hh z - N.Y₀ z‖ ≤ hh ∧ M.grad z (develop M N hh z) = 0) := by
    filter_upwards [eq, d.strict.lt, cage.pos] with i eq le hp
    rw [abs_of_pos hp] at le
    exact Classical.epsilon_spec (p := fun y => ‖y - N.Y₀ z‖ ≤ hh ∧ M.grad z y = 0)
      ⟨v, (le_abs_self _).trans le.le, eq⟩
  exact ⟨h.halo ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) e.left).trans_strict cage.tiny),
    e.right⟩

/-! ### Implicit germs -/

structure Reel (M N : Family (Plate n)) (a r : Hy ℝ) (C : Family (W → Y n)) :
    Prop where
  field : Field M N depth a r
  fog_tiny : fog ≺[sub] 1
  fixed : Fixed r
  le : Ev (r ≤ a)
  hit (z : Hy W) : Here r z → Hit M a z (C z)

variable {C : Family (W → Y n)} {r : Hy ℝ}

omit [Scale] [Gait] [Master] in
lemma quarter_le {x : Hy ℝ} (hx : Fixed x) : Ev (x/4 ≤ x) :=
  hx.pos.mono fun hp => div_le_self hp.le (by norm_num)

omit [Scale] [Gait] [Master] in
lemma here_close (hr : Fixed r) (h : Here (r/4) z) (d : ‖w - z‖ ≺[yc] 1) :
    Here r w := by
  have qd := ((coord_le (.refl (‖w-z‖)) .q).abs.trans_strict d).trans_bound h.q.2
  have wp : Ev (0 < w .q) := by
    filter_upwards [h.pos, qd.strict.lt] with _ hp d
    rw [abs_of_pos hp, abs_abs] at d
    linarith only [(abs_lt.mp d).1]
  refine ⟨?_, wp, ?_⟩
  · filter_upwards [h.pose, hr.quarter.bounds d, hr.pos] with i zh d rp
    rw [← sub_add_cancel (pose w) (pose z)]
    exact (norm_add_le ..).trans ((add_le_add ((pose_diff ..).trans d) zh).trans
      (by linarith only [rp]))
  · have qr : ‖w .q‖ ≐[yc] ‖z .q‖ :=
      .norm_of_close (qd.trans_bound (Budget.SameOrder.abs_self _).2)
    exact ((Budget.SameOrder.abs_self _).symm.trans qr).trans
      ((Budget.SameOrder.abs_self _).trans h.q)

namespace Reel

variable (h : Reel M N a r C) (hz : Here (r/4) z)
include h hz

lemma here : Here r z :=
  here_mono hz (quarter_le h.fixed)

lemma point : Encounter M N a z z fog :=
  h.field _ _ (h.here hz) (h.here hz) _ .rfl h.fog_tiny .norm_gap_self

lemma center : Hit M a z (C z) :=
  h.hit z (h.here hz)

lemma moved (d : ‖w-z‖ ≺[sub] 1) :
    Hit M a w (C w) ∧ ∃ ε : Hy ℝ, Encounter M N a w z ε := by
  obtain ⟨ε, c, dw, t⟩ := common_rate h.fog_tiny d
  have hw := here_close h.fixed hz (d.antitone level_le_sub)
  exact ⟨h.hit _ hw, ε, h.field _ _ hw (h.here hz) ε c t dw⟩

variable [Tempo]

open scoped Topology

lemma germ : Ev (ContinuousAt C z) ∧
    Ev (∀ᶠ w in 𝓝 z, M.grad w (C w) = 0) := by
  refine Cage.germ (R := Function.uncurry M.raw.grad) (g := C) (u := z)
    (h.point hz).cage ?_ ?_
  · intro v d
    obtain ⟨s, _, e⟩ := h.moved hz d
    exact ⟨(e.haze s).delta.trans_strict e.tiny, s.grad⟩
  · intro p d
    have d₁ : ‖p.1 - z‖ ≺[sub] 1 :=
      Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (le_max_left ..))) d
    have d₂ : ‖p.2 - N.Y₀ z‖ ≺[sub] 1 :=
      Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (le_max_right ..))) d
    obtain ⟨-, _, e⟩ := h.moved hz d₁
    exact XJet.zero_zero.mp ((e.halo d₂).grad_lo (.const 1) pen_two)

lemma contact : Contact M.raw N.δ z (C z) :=
  have pt := h.point hz
  have hit := h.center hz
  (pt.haze hit).contact hit (fog_le pt.panel.good.art.ok) (matrix (pt.unit hit))

lemma stable (r' : Residual M.raw (r/4) z y ε) : ‖y-C z‖ ≲[sub] ε :=
  (h.point hz).precise (h.center hz)
    (residual_mono r' (filter_all _ => (¡(quarter_le h.fixed)).trans ¡h.le) r'.tiny .rfl)

lemma jet : XJet (giant 1419) 0 0 C z := by
  have pt := h.point hz
  have hit := h.center hz
  let : Fact Scale.Ok := ⟨pt.panel.good.art.ok⟩
  have sk₀ := std_giant (k := 1419) (by decide)
  have sk : Std YY (giant 1419) := sk₀.mono (by decide)
  have g := hit.grad_lo sk (sk₀.lt_giant (by decide))
  have j := XJet.implicit (g := C) (x := z) g (.of_forall (giant_pos _)) sk
    (pt.unit hit) (h.germ hz).1 (h.germ hz).2
  exact LocalJet.zero_cost j (.of_forall le_rfl) hit.size

lemma jet_high (t : Taller M a z) {k : Hy ℕ} (hk : Std YY k) :
    XJet k (2*penFee) (2*penFee) (fun w => C w - C z) z := by
  have pt := h.point hz
  have hit := h.center hz
  let : Fact Scale.Ok := ⟨pt.panel.good.art.ok⟩
  have sk := hk.map (·+1)
  have g := XJet.gain (f := Function.uncurry M.raw.grad) (x := (z,C z)) (.of_forall fee_pos.le)
    hit.grad hit.low_two (hit.grad_hi t sk)
  exact (XJet.implicit (g := C) (x := z) g (.of_forall (Nat.succ_pos _)) sk
    (pt.unit hit) (h.germ hz).1 (h.germ hz).2).of_le (.of_forall (Nat.le_succ _))

omit [Tempo] in
lemma temp_germ :
    Ev (∀ᶠ w in 𝓝 z, M.temperature w (C w) = 0) := by
  have ok := (h.point hz).panel.good.art.ok
  have g : Ev (∀ w ∈ Metric.ball z hh, M.temperature w (C w) = 0) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => (h.moved hz ?_).1.temp
    refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) ok.strict
    exact hv.mono fun hv => (le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hv))
  exact filter_all _ => (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self ¡ok.pos)).mono ¡g

lemma fine (t : Taller M a z) : Fine M.raw M.origin N.δ (r/4) z C :=
  ⟨(h.point hz).panel.cuts, h.contact hz, h.jet hz, h.jet_high hz t, h.stable hz⟩

end Reel

omit [Scale] [Gait] [Master] in
lemma gain_rule {D q j E l p r : Hy ℝ}
    (h : Ev (|D| * (q^2 * j) = l * (p^2 * r)))
    (hq : q ≐[yc] 1) (hj : j ≐[yc] E^2) (hl : l ≐[yc] 1) (hr : r ≐[yc] 1) :
    √|D| * E ≐[yc] p := by
  have l₁ := (Budget.SameOrder.refl |D| (b := yc)).mul ((hq.mul hq).mul hj)
  have l₂ := hl.mul ((Budget.SameOrder.refl (p^2)).mul hr)
  simp only [one_mul, mul_one, one_pow, ← pow_two] at l₁ l₂
  have root {x y : Hy ℝ} (s : x^2 ≲[yc] y^2) : x ≲[yc] y := by
    by_contra d
    simp only [sq] at s
    exact Budget.StrictBound.mul d d s
  have sqr : (√|D| * E)^2 ≐[yc] p^2 := by
    simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    exact l₁.symm.trans ((Budget.SameOrder.of_ev_eq h).trans l₂)
  exact ⟨root sqr.1, root sqr.2⟩

lemma Reel.focus [Tempo] (h : Reel N N a r N.Y₀) (hz : Here (r/4) z) :
    Focus N.raw N.origin N.b N.δ N.E (r/4) z := by
  have t := (h.point hz).trip
  refine ⟨t.goal, t.cuts, h.contact hz, t.x, t.k,
    t.recovered.mono (fun hr i hi => (hr i hi).2), h.jet hz, ?_, h.stable hz⟩
  have l : (N.LJac z (N.Y₀ z .u)).det ≐[yc] 1 := by
    simpa only [LJac_in] using t.clear.src.det
  have r' : (N.RJac z).det ≐[yc] 1 := by
    simpa only [jac4, out4, tx_zero, sp_tx, RJac] using t.dst.det
  refine gain_rule ?_ t.here.q ((Budget.SameOrder.abs_self _).trans t.goal.jac)
    ((Budget.SameOrder.abs_self _).trans l) ((Budget.SameOrder.abs_self _).trans r')
  filter_upwards [t.clear.regular, t.clean.bow_src, t.here.pos, (h.jet hz).cd,
    h.temp_germ hz] with i hr hs hp hd g
  refine Regular.normalization (b := N.b) hr hs hp.ne' (hd.differentiableAt ?_) g
  exact_mod_cast (giant_pos _).ne'

/-! ### Collecting the conclusions -/

variable [Tempo]

lemma clean (h : Clean N) :
    ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧
      ∀ z : Hy W, Here η z → Focus N.raw N.origin N.b N.δ N.E η z := by
  have t := fog_tiny h.art.ok
  obtain ⟨a, r, _, hr, le, field⟩ :=
    Choose.out (encounters h.toPre h (Edge.refl (d := depth) t))
  have reel : Reel N N a r N.Y₀ :=
    ⟨field, t, hr, le, fun z hz =>
      (field z z hz hz fog .rfl t .norm_gap_self).trip.hit⟩
  exact ⟨r/4, hr.quarter.std, hr.quarter.pos, fun _ => reel.focus⟩

lemma actual (h : Clean N) (m : High M) (e : Edge M N depth) :
    ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧ ∃ C : Family (W → Y n),
      ∀ z : Hy W, Here η z → Fine M.raw M.origin N.δ η z C ∧
        Close M.raw N.raw depth z (C z) (N.Y₀ z) := by
  have t := e.tiny
  obtain ⟨a, r, _, hr, le, field, tall⟩ :=
    Choose.out ((encounters m.toPre h e).and (tall m))
  have reel : Reel M N a r (develop M N hh) :=
    ⟨field, t, hr, le, fun z hz =>
      (field z z hz hz fog .rfl t .norm_gap_self).develops⟩
  exact ⟨r/4, hr.quarter.std, hr.quarter.pos, develop M N hh,
    fun z hz => ⟨reel.fine hz (tall z (reel.here hz)),
      Encounter.close (d := depth) (reel.point hz) (reel.center hz)⟩⟩

lemma compare {d : Hy ℝ} (h : Clean N) (m : Clean M) (e : Edge M N d) :
    ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧
      ∀ z : Hy W, Here η z → Close M.raw N.raw d z (M.Y₀ z) (N.Y₀ z) := by
  obtain ⟨a, r, _, hr, -, field, ts⟩ :=
    Choose.out ((encounters m.toPre h e).and (trips m))
  exact ⟨r, hr.std, hr.pos, fun z hz =>
    (field z z hz hz _ .rfl e.tiny .norm_gap_self).close (ts z hz).hit⟩

end proof

theorem result [Gait] [Master] [Tempo] : NegAPI := by
  constructor
  · intro _ n N o c b δ E h
    exact clean (N := ⟨N,c,o,b,δ,E⟩) h
  · intro _ n M N o c' c b δ E h m g
    exact actual (N := ⟨N,c,o,b,δ,E⟩) (M := ⟨M,c',o,b,δ,E⟩) h m
      ⟨g.art.medium, g.src, g.dst, g.tick, fog_tiny h.art.ok⟩
  · intro _ n M N o c' c b' b δ' E' δ E d h m g t
    exact compare (N := ⟨N,c,o,b,δ,E⟩) (M := ⟨M,c',o,b',δ',E'⟩) (d := d) h m
      ⟨g.art.medium, g.src, g.dst, g.tick, t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.Negative.Patch.result

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Negative.Patch
