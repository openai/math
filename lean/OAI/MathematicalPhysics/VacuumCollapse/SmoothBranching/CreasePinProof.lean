module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinSystem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESlow
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Collapse and graph theorem at deep seams

We prove `PinAPI`; see `Input` for the statement.

* Obtain collapse (Ii3.2) from trapping applied to a bi-infinite discrete
  orbit extracted from the actual rays, using both time directions.
* Obtain an infinitesimal constraint on pairwise differences (Ik1.1) by
  achronality, via a timelike displacement argument on one period.
* Transfer low order convergence and high order subexponential bounds
  from the metric to the discrete return maps.

These give the hypotheses of the abstract discrete-system theorem of Ik1; we also use blocking to arrange the linear norm bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open scoped FastInstances

/-! ## High-order bounds for slope flow -/

public section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

namespace Slope

open _root_.Filter Coord
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances.Elementwise

variable [API] {ι : Type} {l : Filter ι} {τ : ι → ℝ}
  {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
  {s t : ℝ} {z : Z} {k : ℕ∞ω}

theorem slowCAt_b (ht : TendsMetricAt k l f g (pos s z))
    (hs : SlowCAt l τ f (pos s z)) :
    SlowCAt l τ (fun i => Function.uncurry (b (f i))) (s, z) := by
  have cp := contDiff_pos (k := ∞)
  have p : Tendsto (fun q => pos q.2.1 q.2.2) (l ×ˢ 𝓝 (s, z)) (𝓝 (pos s z)) :=
    cp.continuous.continuousAt.tendsto.comp tendsto_snd
  have h : ContDiff ℝ ∞ (fun r : Z × Mat 4 4 => -bil r.2 (vec r.1) (vec r.1)) := by
    have v := (contDiff_vec (k := ∞)).comp (contDiff_fst (F := Mat 4 4))
    exact (v.dotProduct (contDiff_snd.matrix_mulVec v)).neg
  exact (slowCAt_id.snd.prodMk (cp.slowCAt.andThen p hs)).andThen
    (tendsto_snd.snd_nhds.prodMk_nhds (ht.tends.tendsto.comp (tendsto_fst.prodMk p)))
    h.slowCAt

omit [API] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.slowCAt_christ {n : ℕ} {x : V n}
    {f : ι → V n → Mat n n} {g : V n → Mat n n}
    (ht : TendsMetricAt 1 l f g x) (hs : SlowCAt l τ f x) :
    SlowCAt l τ (fun i => christ (f i)) x := by
  let ext (L : V n →L[ℝ] Mat n n) (i : Fin n) := L (Pi.single i 1)
  have ce : ContDiff ℝ ∞ ext :=
    contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
  have t := (ht.tends.fderiv_right (m := 0) le_rfl).tendsto
  have jet := hs.prodMk (hs.fderiv_right.andThen t ce.slowCAt)
  have tends := ht.tends.tendsto.prodMk_nhds
    (ce.continuous.continuousAt.tendsto.comp t)
  have ev : ∀ᶠ p in 𝓝 (g x, ext (fderiv ℝ g x)), p.1.det ≠ 0 :=
    continuous_fst.matrix_det.continuousAt.tendsto.eventually_ne ht.metric.det_ne
  exact jet.andThen tends (slowCAt_fixed (ev.mono fun _ he => contDiffAt_christAlg he))

theorem slowCAt_rhs (ht : TendsMetricAt 1 l f g (pos s z))
    (hs : SlowCAt l τ f (pos s z)) :
    SlowCAt l τ (fun i => rhs (f i)) (s, z) := by
  have cp := contDiff_pos (k := ∞)
  have p : Tendsto (fun q => pos q.2.1 q.2.2) (l ×ˢ 𝓝 (s, z)) (𝓝 (pos s z)) :=
    cp.continuous.continuousAt.tendsto.comp tendsto_snd
  have tc := (ht.christ (k := 0) le_rfl).tendsto
  let gm (r : Z × T3 4) := applyAlg (r.2, vec r.1, vec r.1)
  have cm : ContDiff ℝ ∞ gm :=
    contDiff_applyAlg.comp (contDiff_snd.prodMk
      ((contDiff_vec.comp contDiff_fst).prodMk (contDiff_vec.comp contDiff_fst)))
  have h : ContDiff ℝ ∞ (fun r : Z × T3 4 => (r.1.2, -sp (gm r) + gm r 0 • r.1.2)) :=
    contDiff_fst.snd.prodMk (cm.sp.neg.add ((contDiff_pi.mp cm 0).smul contDiff_fst.snd))
  have sc := slowCAt_christ ht hs
  have pre := slowCAt_id.snd.prodMk (cp.slowCAt.andThen p sc)
  have lim := tendsto_snd.snd_nhds.prodMk_nhds (tc.comp (tendsto_fst.prodMk p))
  exact pre.andThen lim h.slowCAt

theorem Lives.slowCAt
    (h : Lives g s z t) (ht : Along 2 l f g s z t)
    (hs : ∀ u ∈ Set.uIcc s t, SlowCAt l τ f (pos u (flow g s z u))) :
    SlowCAt l τ (fun i => (evol (f i)).flowMap) (s, z, t) := by
  apply (evol_good g).slowCAt_flowMap h (.of_forall fun i => evol_good (f i))
  · intro u hu
    have tm := ht u hu
    have tt := contDiff_pos (k := ∞)
    have tp : Tendsto (fun p => (p.1, pos p.2.1 p.2.2))
        (l ×ˢ 𝓝 (u, flow g s z u)) (l ×ˢ 𝓝 (pos u (flow g s z u))) :=
      tendsto_fst.prodMk (tt.continuous.continuousAt.tendsto.comp tendsto_snd)
    exact tp.eventually (tm.eventually_isMetricAt le_rfl (by decide))
  · exact fun u hu => tendsCAt_rhs (ht u hu)
  · exact fun u hu => slowCAt_rhs ((ht u hu).of_le (by decide)) (hs u hu)

end Slope

end

namespace Crease

open _root_.Filter _root_.Set
open scoped Topology

/-! ## Blocking

Strict expansion and contraction in the given norms need only hold for
many-step maps. This avoids changing norms or changing the period elsewhere
in the proof.
-/

private theorem eventually_blocks {p : ℕ → Prop} {m : ℕ} (hm : 0 < m)
    (h : ∀ r : ℕ, ∀ᶠ n in atTop, p (m * n + r)) : ∀ᶠ n in atTop, p n := by
  have h' : ∀ᶠ n in atTop, ∀ r ∈ Iio m, p (m * n + r) :=
    (eventually_all_finite (finite_Iio _)).mpr fun r _ => h r
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'
  filter_upwards [eventually_ge_atTop (N * m)] with n hn
  exact Nat.div_add_mod n m ▸ hN (n / m) ((Nat.le_div_iff_mul_le hm).2 hn) _ (Nat.mod_lt n hm)

private def NearPin (step : ℕ → QPX → QPX) (f : QPX → QPX) : Prop :=
  ∀ᶠ x in 𝓝 (0 : QPX), TendsCAt 1 atTop step f x ∧
    SlowCAt atTop (fun n : ℕ => (n : ℝ)) step x

private theorem pin_blocks {P : Set QPX → Prop}
    (hP : ∀ step S, PinSystem step S → ∀ᶠ n in atTop, P (S n))
    {step : ℕ → QPX → QPX} {S : ℕ → Set QPX} {f : QPX → QPX} {m : ℕ}
    (ht : NearPin step f) (h0 : f 0 = 0) (hm : 0 < m)
    (hlin : PinLinear ((fderiv ℝ f 0) ^ m))
    (stays : ∀ᶠ n in atTop, MapsTo (step n) (S n) (S (n + 1)))
    (collapse : ∀ U ∈ 𝓝 (0 : QPX), ∀ᶠ n in atTop, S n ⊆ U)
    (achr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ x ∈ S n, ∀ y ∈ S n, |(x - y).2.2| ≤ ε * ‖x - y‖) :
    ∀ᶠ n in atTop, P (S n) := by
  have df := (ht.self_of_nhds.1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  refine eventually_blocks hm fun r => ?_
  let a (n : ℕ) := m * n + r
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right ..)) tendsto_id
  have aux (j : ℕ) : ∃ g, NearPin g (f^[j]) ∧
      ∀ᶠ n in atTop, MapsTo (g n) (S (a n)) (S (a n + j)) := by
    induction j with
    | zero =>
      exact ⟨fun _ x => x,
        .of_forall fun _ => ⟨tendsCAt_id, slowCAt_id⟩,
        .of_forall fun _ _ hx => hx⟩
    | succ j ih =>
      obtain ⟨g, hg, hs⟩ := ih
      have b : Tendsto (fun n => a n + j) atTop atTop :=
        tendsto_atTop_mono (fun _ => Nat.le_add_right ..) ha
      rw [Function.iterate_succ']
      refine ⟨fun n => step (a n + j) ∘ g n, ?_,
        (hs.and (b.eventually stays)).mono fun n h => h.2.comp h.1⟩
      have t : Tendsto (f^[j]) (𝓝 0) (𝓝 0) := by
        simpa only [(Function.IsFixedPt.iterate h0 j).eq] using (df.iterate h0 j).continuousAt.tendsto
      filter_upwards [hg, t.eventually ht] with x hx hx'
      refine ⟨hx.1.andThen (hx'.1.reindex b),
        hx.2.andThen hx.1.tendsto ((hx'.2.reindex b).time_le (A := m) (B := (r : ℝ) + j)
          (by exact_mod_cast hm) (.of_forall fun n => ?_))⟩
      rw [Nat.abs_cast, Nat.abs_cast]
      simp [a, add_assoc]
  obtain ⟨g, hg, hs⟩ := aux m
  apply hP g (fun n => S (a n))
  exact {
    stays := hs.mono fun n hn => by
      have : a (n + 1) = a n + m := by unfold a; rw [Nat.mul_succ, add_right_comm]
      rw [this]; exact hn
    collapses := fun _ hu => ha.eventually (collapse _ hu)
    achronal := fun _ h => ha.eventually (achr _ h)
    model := ⟨_, hg.self_of_nhds.1, (df.iterate h0 m).fderiv.symm ▸ hlin⟩
    slow := hg.mono fun _ h => h.2
  }

open Slope
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {K : Set (V 3)} {P : ℝ} {g₀ g : V 4 → Mat 4 4} {z : Z}
  {L : ℕ → ℝ} {S : ℕ → Set Z}

variable [Slope.API]

private theorem step_shift {n : ℕ} (hn : 0 < L n) (w : Z) :
    flow (pinWindow P g L n) 0 w (-P) =
      flow g (pinTime P n) w (pinTime P (n + 1)) := by
  rw [pinWindow, flow_window hn.ne', add_zero, ← pinTime_succ]

/-- On deep seams, we may evolve by the step in window coordinates. -/
private theorem pin_step (ha : PinActual K P g₀ g L) (hr : PinRays K P g S) :
    ∀ᶠ n in atTop, ∀ w ∈ S n,
      Stays (pinWindow P g L n) 0 w (-P) K ∧
      b (pinWindow P g L n) 0 w = 0 ∧
      flow (pinWindow P g L n) 0 w (-P) ∈ S (n + 1) := by
  obtain ⟨N, h⟩ := hr.progress
  filter_upwards [ha.scale, hr.null, eventually_ge_atTop N] with n hs hb hn w hw
  obtain ⟨h1, h2⟩ := h n hn _ (Nat.le_succ_of_le hn) w hw
  rw [step_shift hs, pinWindow, stays_window hs.ne', b_window, add_zero, ← pinTime_succ,
    hb w hw, mul_zero]
  exact ⟨h1, rfl, h2⟩

/-! ## Collapse (Ii3.2) -/

/-- With arbitrary choices of points in the seam families, both the points and
the next step converge (along an ultrafilter), to a step of the station dynamics. -/
private theorem lim_step [Slope.CompactAPI]
    (hs : PinStation K P g₀ z) (ha : PinActual K P g₀ g L) (hr : PinRays K P g S)
    {u : Ultrafilter ℕ} {n : ℕ → ℕ} {w : ℕ → Z}
    (hn : Tendsto n u atTop) (hw : ∀ᶠ i in u, w i ∈ S (n i)) :
    ∃ x, Stays g₀ 0 x (-P) K ∧ b g₀ 0 x = 0 ∧ Tendsto w u (𝓝 x) ∧
      Tendsto (fun i => flow g (pinTime P (n i)) (w i) (pinTime P (n i + 1)))
        u (𝓝 (flow g₀ 0 x (-P))) := by
  let f i := pinWindow P g L (n i)
  have ht : ∀ t ∈ uIcc 0 (-P), ∀ x ∈ K, Coord.TendsMetricAt 2 u f g₀ (tx t x) :=
    fun t h x hx => (ha.tends t h x hx).reindex hn
  have hsp : ∀ t ∈ uIcc 0 (-P), ∀ x ∈ K, SpacelikeTime (g₀ (tx t x)) :=
    fun t h x hx => (hs.temporal t h x hx).spacelikeTime
  have h : ∀ᶠ i in u, Stays (f i) 0 (w i) (-P) K ∧ b (f i) 0 (w i) = 0 := by
    filter_upwards [hn.eventually (pin_step ha hr), hw] with i hi hwi
    exact ⟨(hi _ hwi).1, (hi _ hwi).2.1⟩
  obtain ⟨C, -, bd⟩ := CompactAPI.bound hs.compact ht hsp
  have hb : ∀ᶠ i in u, w i ∈ Metric.closedBall (0 : Z) C := by
    filter_upwards [bd, h] with i hi hs'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hi 0 left_mem_uIcc _ hs'.1.start hs'.2.ge).1
  obtain ⟨x, -, hx⟩ := compact_lim (isCompact_closedBall ..) hb
  have stay := stays_of_tendsto hs.compact ht hsp hx
    (h.mono fun _ hi => ⟨hi.1, hi.2.ge⟩)
  refine ⟨x, stay, ?_, hx, ?_⟩
  · have hpos : Coord.TendsMetricAt 2 u f g₀ (pos 0 x) :=
      ht 0 left_mem_uIcc _ stay.start
    exact tendsto_nhds_unique_of_eventuallyEq
      ((tendsCAt_b hpos).tendsto_apply (tendsto_const_nhds.prodMk_nhds hx))
      tendsto_const_nhds (h.mono fun _ hi => hi.2)
  · exact (stay.lives.tendsto_flow (stay.along ht) tendsto_const_nhds hx
      tendsto_const_nhds).congr' ((hn.eventually ha.scale).mono fun i hi => step_shift hi (w i))

public theorem pin_collapse [Slope.CompactAPI]
    (hs : PinStation K P g₀ z) (ha : PinActual K P g₀ g L) (hr : PinRays K P g S)
    {U : Set Z} (hU : U ∈ 𝓝 z) : ∀ᶠ n in atTop, S n ⊆ U := by
  refine ev_all_ultra fun u hu w => Ultrafilter.eventually_imp.mpr fun hw => ?_
  -- Center at n and retain both sides of the orbit.
  obtain ⟨N, h⟩ := hr.progress
  let a (k : ℤ) (n : ℕ) := ((n : ℤ) + k).toNat
  let x k n := flow g (pinTime P n) (w n) (pinTime P (a k n))
  have ta (k : ℤ) : Tendsto (a k) u atTop := by
    refine tendsto_atTop.2 fun m => hu ?_
    filter_upwards [eventually_ge_atTop (((m : ℤ) - k).toNat)] with n hn
    unfold a; omega
  have add (k : ℤ) : ∀ᶠ n in u, a k n + 1 = a (k + 1) n := by
    apply hu
    filter_upwards [eventually_ge_atTop ((-k).toNat)] with n hn
    unfold a; omega
  have prog (k : ℤ) : ∀ᶠ n in u, Lives g (pinTime P n) (w n) (pinTime P (a k n)) ∧
      x k n ∈ S (a k n) := by
    filter_upwards [hw, (eventually_ge_atTop N).filter_mono hu,
      (ta k).eventually (eventually_ge_atTop N)] with n hw' hn hk
    obtain ⟨h1,h2⟩ := h _ hn _ hk _ hw'
    exact ⟨h1.lives, h2⟩
  choose y stay null conv step using fun k =>
    lim_step hs ha hr (ta k) ((prog k).mono fun _ h => h.2)
  have eq : y 0 = z := by
    refine hs.trap y fun k => ⟨stay k, null k,
      tendsto_nhds_unique_of_eventuallyEq (step k) (conv (k+1)) ?_⟩
    filter_upwards [prog k, prog (k+1), add k] with n hk hk' hadd
    rw [hadd]
    exact hk.1.flow_flow hk'.1
  have : Tendsto w u (𝓝 z) := by
    rw [← eq]
    refine (conv 0).congr fun n => ?_
    simp [x, a, flow_self]
  exact this hU

/-! ## The achronality estimate (Ik1.1)

Without any regularity or topology of the sets S themselves, we get control
of the possible differences of pairs of their points. Only achronality at
adjacent seams enters.
-/

section

variable [Slope.AffAPI] [Lor.PathTheory]
variable (hs : PinStation K P g₀ z) (ha : PinActual K P g₀ g L) (hr : PinRays K P g S)
include hs ha hr

private theorem pin_nonneg {u : Ultrafilter ℕ} (hu : ↑u ≤ (atTop : Filter ℕ))
    {x y : ℕ → Z} (hx : ∀ᶠ n in u, x n ∈ S n) (hy : ∀ᶠ n in u, y n ∈ S n)
    (hxz : Tendsto x u (𝓝 z))
    {d : ℕ → ℝ} (hd : Tendsto d u (𝓝 0)) (hdp : ∀ᶠ n in u, 0 < d n)
    {w : ℕ → V 3} {v : V 3} (hw : Tendsto w u (𝓝 v))
    (he : ∀ᶠ n in u, (y n).1 = (x n).1 + d n • w n) :
    0 ≤ bil (g₀ (pos 0 z)) (vec z) (tx 0 v) := by
  by_contra! neg
  let I := Icc (-P) 0
  let Z₀ := flow g₀ 0 z
  let f := pinWindow P g L
  let Z' n := flow (f n) 0 (x n)
  let p n t := (Z' n t).1
  have sub : I ⊆ uIcc 0 (-P) := by
    rw [uIcc_of_ge (neg_nonpos.mpr hs.period.le)]
  have along : Along 2 (u : Filter ℕ) f g₀ 0 z (-P) :=
    hs.stays.along fun t ht a ha' =>
      (ha.tends t ht a (interior_subset ha')).reindex (tendsto_id.mono_left hu)
  have good : ∀ᶠ n in u, Stays (f n) 0 (x n) (-P) K ∧
      b (f n) 0 (x n) = 0 ∧ Z' n (-P) ∈ S (n + 1) :=
    (hx.and ((pin_step ha hr).filter_mono hu)).mono fun _ hi => hi.2 _ hi.1
  have local_ev (t : ℝ) : ∀ᶠ q in (u : Filter ℕ) ×ˢ 𝓝[I] t,
      deriv (p q.1) q.2 = (Z' q.1 q.2).2 ∧ b (f q.1) q.2 (Z' q.1 q.2) = 0 := by
    filter_upwards [tendsto_fst.eventually good,
      tendsto_snd.eventually self_mem_nhdsWithin] with q hq hmem
    have lives := hq.1.lives.sub (sub hmem)
    have hder : HasDerivAt (p q.1) (Z' q.1 q.2).2 q.2 :=
      (ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt _ lives.deriv
    exact ⟨hder.deriv, lives.b_flow.trans (by rw [hq.2.1, zero_mul])⟩
  have test : Guide.Test u (-P) 0 K g₀ Z₀ (fun _ => g) (pinTime P) L p d w v := {
    gap := neg_lt_zero.mpr hs.period
    cont := fun t ht => (hs.stays.lives.sub (sub ht)).deriv.continuousAt.continuousWithinAt
    stays := fun t ht => hs.stays.mem t (sub ht)
    null := fun t ht => neg_eq_zero.mp <| (hs.stays.lives.sub (sub ht)).b_flow.trans
      (by rw [hs.null, zero_mul])
    lorentz := fun t ht => (hs.temporal t (sub ht) _
      (interior_subset (hs.stays.mem t (sub ht)))).toLorentz
    tends := fun t ht => (along t (sub ht)).tends.of_le (by decide)
    cd := good.mono fun _ hn t ht => ((hn.1.lives.sub (sub ht)).contDiffAt.comp t
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).fst
    path := fun t ht => by
      have h : Tendsto (fun q => Z' q.1 q.2) ((u : Filter ℕ) ×ˢ 𝓝[I] t) (𝓝 (Z₀ t)) :=
        (hs.stays.lives.sub (sub ht)).tendsto_flow
          ((along.sub (sub ht)).reindex tendsto_fst) tendsto_const_nhds
          (hxz.comp tendsto_fst) (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact h.congr' ((local_ev t).mono fun _ hq => by dsimp only; rw [hq.1])
    defect := fun t _ => tendsto_const_nhds.congr' ((local_ev t).mono fun q hq => by
      dsimp only
      rw [hq.1]
      have : Guide.energy (f q.1) q.2 (p q.1 q.2) (Z' q.1 q.2).2 = 0 :=
        neg_eq_zero.mp hq.2
      exact (mul_eq_zero_of_right _ this).symm)
    size := tendsto_nhdsWithin_iff.mpr ⟨hd, hdp⟩
    direction := hw
    neg := by unfold Z₀; rw [flow_self]; exact neg
  }
  let U := {a : V 4 | a 0 < 0 ∧ sp a ∈ interior K}
  have hU : ∀ᶠ n in u, ∀ t ∈ I, ∀ a ∈ interior K, tx (pinTime P n + t) a ∈ U := by
    filter_upwards [((tendsto_pinTime hs.period).eventually (eventually_lt_atBot 0)).filter_mono hu]
      with n hn t ht a ha'
    exact ⟨add_neg_of_neg_of_nonpos hn ht.2, ha'⟩
  have chron := test.chron (fun _ => U) hU
  obtain ⟨n, hy', hg, hc, he', ha'⟩ :=
    (hy.and (good.and (chron.and (he.and (hr.achronal.filter_mono hu))))).exists
  have hx' : p n 0 = (x n).1 := congrArg Prod.fst (flow_self ..)
  rw [add_zero, ← pinTime_succ, hx', ← he'] at hc
  exact ha' _ hy' _ hg.2.2 hc

private theorem pin_achronal [Slope.CompactAPI] {e : Z ≃L[ℝ] QPX}
    (had : ∀ w : Z, bil (g₀ (pos 0 z)) (vec z) (tx 0 w.1) = (e w).2.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S n, ∀ y ∈ S n, |(e (y - x)).2.2| ≤ ε * ‖e (y - x)‖ := by
  suffices h : ∀ᶠ n in atTop, ∀ x ∈ S n, ∀ y ∈ S n, -(ε * ‖e (y - x)‖) ≤ (e (y - x)).2.2 by
    filter_upwards [h] with n hn x hx y hy
    refine abs_le.mpr ⟨hn _ hx _ hy, ?_⟩
    have := hn _ hy _ hx
    rw [← neg_sub, map_neg, norm_neg] at this
    exact neg_le_neg_iff.mp this
  refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun hx =>
    ev_all fun y => Ultrafilter.eventually_imp.mpr fun hy => ?_
  have collapse (w : ℕ → Z) (h : ∀ᶠ n in u, w n ∈ S n) : Tendsto w u (𝓝 z) :=
    fun _ hU => (h.and ((pin_collapse hs ha hr hU).filter_mono hu)).mono fun _ hi => hi.2 hi.1
  have hxz := collapse _ hx
  let δ n := e (y n - x n)
  have hz : Tendsto δ u (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      e.continuous.continuousAt.tendsto.comp ((collapse _ hy).sub hxz)
  have hd : Tendsto (fun n => ‖δ n‖) u (𝓝 0) := by
    simpa only [norm_zero] using hz.norm
  rcases u.eventually_or.mp (.of_forall fun n => eq_or_ne (δ n) 0) with he | hne
  · filter_upwards [he] with n hn
    change -(ε * ‖δ n‖) ≤ (δ n).2.2
    simp [hn]
  have hp : ∀ᶠ n in u, 0 < ‖δ n‖ := hne.mono fun _ hi => norm_pos_iff.mpr hi
  let v n := ‖δ n‖⁻¹ • δ n
  have sph : ∀ᶠ n in u, v n ∈ Metric.sphere (0 : QPX) 1 := by
    filter_upwards [hp] with n hn
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  obtain ⟨a, -, ta⟩ := compact_lim (isCompact_sphere ..) sph
  have ha' : 0 ≤ a.2.2 := by
    rw [← e.apply_symm_apply a, ← had]
    refine pin_nonneg hs ha hr hu hx hy hxz hd hp
      (e.symm.continuous.continuousAt.tendsto.comp ta).fst_nhds ?_
    filter_upwards [hp] with n hn
    change (y n).1 = (x n).1 + ‖δ n‖ • (e.symm (v n)).1
    rw [← Prod.smul_fst, ← map_smul]
    have : ‖δ n‖ • v n = e (y n - x n) := smul_inv_smul₀ hn.ne' _
    rw [this, e.symm_apply_apply, Prod.fst_sub, add_sub_cancel]
  have low := ta.snd_nhds.snd_nhds.eventually
    (le_mem_nhds ((neg_lt_zero.mpr hε).trans_le ha'))
  filter_upwards [low, hp] with n hlo hn
  rw [← neg_mul, ← le_div_iff₀ hn, div_eq_inv_mul]
  exact hlo

end

/-! ## The pin map estimates -/

open scoped _root_.ContDiff

private theorem near_pin (hs : PinStation K P g₀ z) (ha : PinActual K P g₀ g L)
    (e : Z ≃L[ℝ] QPX) (d : QPX) :
    NearPin (fun n => pinMap P (pinWindow P g L n) z e d) (pinMap P g₀ z e d) := by
  let v (x : QPX) := z + e.symm x
  let pre (x : QPX) : ℝ × Z × ℝ := (0, v x, -P)
  let pv (x : QPX) : ℝ × Z := (0, v x)
  let post (r : Z × ℝ) := e (r.1 - z) - r.2 • d
  have hv : ContDiff ℝ ∞ v := contDiff_const.add e.symm.contDiff
  have hp : ContDiff ℝ ∞ pre :=
    contDiff_const.prodMk (hv.prodMk contDiff_const)
  have hb : ContDiff ℝ ∞ pv := contDiff_const.prodMk hv
  have ho : ContDiff ℝ ∞ post :=
    (e.contDiff.comp (contDiff_fst.sub contDiff_const)).sub
      (contDiff_snd.smul contDiff_const)
  have hp0 : Tendsto pre (𝓝 0) (𝓝 (0, z, -P)) := by
    have : pre 0 = (0, z, -P) := by simp [pre, v]
    rw [← this]
    exact hp.continuous.continuousAt
  -- Nearby limiting orbits also stay in the annulus.
  have ev := hs.stays.eventually_stays (l := 𝓝 (0 : QPX)) isOpen_interior
    (hs.stays.along fun u hu x hx => (hs.metric u hu x (interior_subset hx)).tendsMetricAt)
  filter_upwards [(tendsto_id.prodMk hp0).eventually ev] with x stay
  have hstay : Stays g₀ 0 (v x) (-P) K := stay.mono interior_subset
  let f := pinWindow P g L
  let lt (n : ℕ) := (n : ℝ)
  have along := hstay.along ha.tends
  have hm : Coord.TendsMetricAt 2 atTop f g₀ (pos 0 (v x)) :=
    ha.tends _ left_mem_uIcc _ hstay.start
  have one : (1 : ℕ∞ω) ≤ ∞ := by simp
  have tp := ((hp.of_le one).contDiffAt (x := x)).tendsCAt (l := (atTop : Filter ℕ))
  have tb := ((hb.of_le one).contDiffAt (x := x)).tendsCAt (l := (atTop : Filter ℕ))
  have tt := (tp.andThen (hstay.lives.tendsCAt along)).prodMk
    (tb.andThen ((tendsCAt_b hm).of_le (by decide)))
  refine ⟨tt.andThen ((ho.of_le one).contDiffAt.tendsCAt), ?_⟩
  have sf : SlowCAt atTop lt (fun n => (evol (f n)).flowMap) (pre x) :=
    hstay.lives.slowCAt along fun u hu => ha.slow u hu _ (hstay.mem u hu)
  have sb : SlowCAt atTop lt (fun n => Function.uncurry (b (f n))) (pv x) :=
    slowCAt_b hm (ha.slow _ left_mem_uIcc _ hstay.start)
  exact ((hp.slowCAt.andThen tp.tendsto sf).prodMk
    (hb.slowCAt.andThen tb.tendsto sb)).andThen tt.tendsto ho.slowCAt

/-! ## Conclusion -/

private def OnGraph (T : Set QPX) : Prop :=
  ∃ f : V 2 → V 3 × ℝ, ∃ Ω, IsOpen Ω ∧ ContDiffOn ℝ ∞ f Ω ∧
    ∀ y ∈ T, y.1 ∈ Ω ∧ f y.1 = y.2

public theorem makePinAPI [Slope.CompactAPI] [Slope.AffAPI] [Lor.PathTheory] : PinAPI where
  pinTheorem {K} {P} {g₀} {g} {z} {L} {S} hs ha hr := by
    refine ⟨fun _ => pin_collapse hs ha hr, ?_⟩
    obtain ⟨e, d, m, hm, hlin, had⟩ := hs.adapted
    let c (x : Z) := e (x - z)
    have cont : Continuous c := e.continuous.comp (continuous_id.sub continuous_const)
    have sub (x y : Z) : c x - c y = e (x - y) := by
      simp only [c, ← map_sub, sub_sub_sub_cancel_right]
    have ret (x : Z) : z + e.symm (c x) = x := by simp [c]
    have graph : ∀ᶠ n in atTop, OnGraph (c '' S n) := by
      refine pin_blocks (fun _ _ => PinSystem.graph)
        (near_pin hs ha e d) ?_ hm hlin ?_ ?_ ?_
      · simp [pinMap, hs.fixed, hs.null]
      · filter_upwards [pin_step ha hr] with n hn
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨-, b0, fs⟩ := hn _ hx
        rw [pinMap, ret, b0, zero_smul, sub_zero]
        exact mem_image_of_mem c fs
      · intro U hU
        have hn : c ⁻¹' U ∈ 𝓝 z := cont.continuousAt (by simpa [c])
        exact (pin_collapse hs ha hr hn).mono fun _ h => image_subset_iff.mpr h
      · intro ε hε
        filter_upwards [pin_achronal hs ha hr had hε] with n hn
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [sub]
        exact hn _ hy _ hx
    filter_upwards [graph] with n hn
    obtain ⟨f, Ω, hΩ, hf, key⟩ := hn
    refine ⟨fun x => (c x).1, fun q => z + e.symm (q, f q), cont.fst, fun x hx => ?_⟩
    obtain ⟨hq, heq⟩ := key _ (mem_image_of_mem c hx)
    refine ⟨by dsimp only; rw [heq]; exact ret x, ?_⟩
    filter_upwards [hΩ.mem_nhds hq] with q hq
    exact contDiffAt_const.add (e.symm.contDiff.contDiffAt.comp q
      (contDiffAt_id.prodMk (hf.contDiffAt (hΩ.mem_nhds hq))))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.makePinAPI

end Crease

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
