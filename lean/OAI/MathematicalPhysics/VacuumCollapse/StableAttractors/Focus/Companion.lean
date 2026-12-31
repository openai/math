module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Topology.Algebra.Module.Cardinality -- internal
import Mathlib.Topology.Compactness.LocallyFinite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Packets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss

-- internal

/-!
# Extracting packets from the interior

Before the rim, in the filled wedge. Results `freckled` and `packets`.
We work in aligned variables. The focused image already has the
needed estimates (including in the echo tail near the source),
but:

* A packet is requested on a whole neighborhood, including
  through the axis and in a fill region off the wedge near axis.
  We truncate the echo tail at a very deep level so our
  oscillatory amplitude is simply zero outside and on-axis.
* The test for recovery of enclosed geometry requires second
  derivative convergence. But only densely; echoes trail through
  the wedge along countably many “lines” (rays).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Companion

set_option autoImplicit false

noncomputable section

open scoped Accelerate

-- begin internal

section
open scoped Dominance EvRW Source.Config
open Cyl Stock ER Set Aug Filter Topology Veil Gauge Wedge

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {u p : ℋ (Play c)} {x : ℋ Pt} {y : Pt} {f : ℋ Image}

/-! ## Clearance and density -/

section
variable (h : Companion v K u p)
include h

private theorem ww : j.w < 32 * j.w := by linarith only [h.guard.pos]

private theorem closed_nodes : IsClosed j.nodes :=
  h.guard.toSound.vertices_closed h.deck (h.guard.pos.trans h.ww).le

private theorem cleared (hy : y ∉ j.nodes) (hc : Cv x y) :
    Job.Away j.nodes x := by
  obtain ⟨r, hr, hw⟩ := Metric.isOpen_iff.mp h.closed_nodes.isOpen_compl _ hy
  refine ⟨r/2, half_pos hr, ?_⟩
  evt [hc (Metric.ball_mem_nhds y (half_pos hr))] with hx
  intro z hz
  have hd : r ≤ dist z y := not_lt.mp fun h => hw h hz
  linarith only [hd, dist_triangle z x y, dist_comm z x, Metric.mem_ball.mp hx]

private theorem node_buffer [c.Ready] :
    ∃ δ > 0, ∀ y ∈ j.nodes, j.root.airGap y < -δ := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < -j.root.airGap (j.vertex i) :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (neg_pos.mpr (h.guard.lineup.sight i).inside))
  obtain ⟨δ, hδ, hu⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and he).exists
  refine ⟨δ, hδ, ?_⟩
  rintro y ⟨i, n, t, he, ht⟩
  obtain rfl : t = j.tv i := sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  have hp : j.root.airGap (j.echo (-n) y) = j.root.airGap y :=
    h.deck.good.airGap_periodic.int_mul (-n) y
  rw [← hp, he]
  change j.root.airGap (j.vertex i) < _
  linarith only [hu i]

private theorem thick : j.D.wedge ⊆ closure (interior j.D.wedge) := by
  obtain ⟨δ, hs⟩ := h.deck.nest.sturdy
  rw [((hs.hCones .wedge).lip hs.pos).closure_interior]
  exact subset_closure

private theorem off_node (hy : y ∉ j.lines) : y ∉ j.nodes :=
  fun hn => hy (h.guard.toSound.vertices_tubes (h.guard.pos.trans h.ww).le hn)

omit h in
private theorem countable_slice (j : Job c) (t : ℝ) :
    {z | X.cons t z ∈ j.lines ∨ z = j.D.o}.Countable := by
  refine Set.Countable.union ?_ (countable_singleton _)
  let z (s : j.Id × ℤ) := X.tail ((j.beam s.1).a.fire j.G (j.beam s.1).o (t + s.2 * j.root.L))
  apply (countable_range z).mono
  rintro a ⟨i, n, -, x, ⟨-, hx⟩, e⟩
  obtain rfl := dist_eq_zero.mp (hx.antisymm dist_nonneg)
  refine ⟨(i, -n), ?_⟩
  simpa only [z, j.echo_time, j.echo_tail, X.cons_zero, X.tail_cons] using congrArg X.tail e

omit h in
private theorem punct_dense (j : Job c) : Dense (j.D.punct \ j.lines) := by
  intro y
  let t := y 0
  have hc : Continuous (X.cons t : X 3 → Pt) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  have hi := image_closure_subset_closure_image hc
    ⟨_, (countable_slice j t).dense_compl ℝ (X.tail y), X.cons_tail y⟩
  refine closure_mono ?_ hi
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ho, hn⟩ := not_or.mp hz
  exact ⟨by simpa [Drum.punct] using hn, ho⟩

private theorem dots :
    j.D.wedge ⊆ closure (interior j.D.wedge ∩ (j.D.punct \ j.lines)) :=
  h.thick.trans <| closure_minimal
    (fun _ hz => isOpen_interior.inter_closure ⟨hz, punct_dense j _⟩) isClosed_closure

end

/-! ## Low jet convergence -/

attribute [local ev_congr] cv_congr_ev

variable [c.Ready]

private theorem watch3 (c : Source.Config) [c.Ready] : (3 : ℕ∞) ≤ watch c := by
  budget c []

private theorem watch2 (c : Source.Config) [c.Ready] : (2 : ℕ∞) ≤ watch c :=
  le_trans (by decide) (watch3 _)

local notation "heat" => (K.val ^ (-0.1 : ℝ))

section low
variable (h : Companion v K u p)
include h

private theorem base : j.base.Charts 3 := h.baseCharts.lower ((watch3 c).trans (wm c))

private theorem new_charts : Ev (p.Charts 3 ∧ p.D = j.D.wedge) := by
  evt [h.solves, h.fixed] with hs hf
  exact ⟨hs.charts.lower ((watch3 c).trans (wm c)), by rw [hf.1]; rfl⟩

private theorem phi (hc : Cv x y) : CvJet 3 p.phi x j.base.phi y :=
  (CvJet.fixed (h.base.phi_reg _) hc).perturb_scale ((h.chart x).sub.lower (watch3 _)) (fee K j)

private theorem psi (hc : Cv x y) : CvJet 3 p.psi x j.base.psi y :=
  (CvJet.fixed (h.base.psi_reg _) hc).perturb_scale ((h.chart x).psi_sub.lower (watch3 _)) (fee K j)

private theorem base_reg : COn 2 j.base.pull j.D.wedge := fun _ hy =>
  Ev.const_iff.mp ((h.ref_pull (Ev.all hy)).uc 2 (watch2 _))

private theorem new_reg : Ev (COn 2 p.pull j.D.wedge) :=
  h.reg_pull.mono fun hr _ hx => (hr _ hx).lower (by budget c [])

/-- It suffices to subtract an oscillation `w` giving small residual jets
*before* correction. `g` can be any filled extension *after* correction. -/
private theorem fill_cv {g w : ℋ TenF} (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x y)
    (hg : Ev (EqOn g p.pull j.D.wedge ∧ CAt 2 g x))
    (hw : K.g.Sym 2 (u.pull - w - j.base.pull) x 1 heat) :
    CvJet 2 (g - w) x j.base.pull y := by
  have d : K.g.Sym 2 (g - u.pull) x 1 heat := by
    have hn : 2 < watch c := by exact_mod_cast watch3 c
    refine (h.pull_tiny hx hn (-0.1)).via_thick ?_ (hx.mono fun hx => h.thick hx) ?_
    · intro n hn
      evt [hx, hg, h.refl.new_reg] with hx hg hr
      exact CAt.lower (hg.2.sub (hr _ hx)) hn
    · evt [hg]
      filter_upwards with z hz
      simp only [Pi.sub_apply, hg.1 hz]
  have hy := hc.mem_closed h.soundD.isClosed_wedge hx
  refine (CvJet.fixed (h.base_reg y hy) hc).perturb_scale (s := heat) (K := K) ?_
    (by dominance only)
  simpa only [Pi.sub_apply, ← add_sub_assoc, sub_add_cancel] using! d.add hw

private theorem outer_sym (hf : Resolves j K u f) (ho : j.Outer x) {w : ℋ TenF}
    (he : Ev (w =ᶠ[𝓝 x] chirp K.val f.Φ f.V)) :
    K.g.Sym 2 (u.pull - w - j.base.pull) x 1 heat := by
  refine (((h.slow hf ho).lower (watch2 c)).congr ?_).mono (by dominance only [drift_mag K j])
  evt [he, hf.eval] with he hw
  rw [← hw]
  filter_upwards [he] with z hz
  simp only [Pi.sub_apply, hz, Image.wave, chirp, add_zero, add_sub_cancel_right]

private theorem dot_cv (hy : y ∈ j.D.wedge) (hn : y ∈ j.D.punct \ j.lines) :
    CvJet 2 p.g (p.phi y) j.base.g (j.base.phi y) := by
  obtain ⟨f, hf⟩ := h.image
  have ho : j.Outer y := ⟨Ev.all ⟨hy, hn.1⟩, h.cleared (h.off_node hn.2) cv_const⟩
  have dark : Ev (y ∈ f.dark) := by
    by_contra hb
    have hs := hf.support y ho (Ev.not_iff.mpr hb)
    exact hn.2 (h.guard.toSound.tubes_zero h.deck (fun _ hw => Ev.const_iff.mp (hs.2 _ hw)))
  have hw := h.outer_sym hf ho (w := 0) (by
    evt [dark] with hd
    filter_upwards [mem_interior_iff_mem_nhds.mp hd] with z hz
    simp [chirp, hz])
  have hc : CvJet 2 p.pull (p.psi (p.phi y)) j.base.pull (j.base.psi (j.base.phi y)) := by
    rw [h.base.psi_phi]
    evrw [h.new_charts.mono fun a => a.1.psi_phi y]
    simpa only [sub_zero] using h.fill_cv (g := p.pull) (Ev.all hy) cv_const
      (h.new_reg.mono fun hr => ⟨fun _ _ => rfl, hr _ hy⟩) hw
  have hg := cv_pull (h.psi (h.phi cv_const).val) hc
  unfold Play.pull at hg
  rw [h.base.pull_psi_phi (by decide)] at hg
  evrw [h.new_charts.mono fun a => a.1.pull_psi_phi (by decide) p.g] at hg
  exact hg

end low

/-! ## Truncation -/

/-- Saturate a compact set C under the relation of lying in a common leaf.
Here the leaves are the disjoint echoed tubes, closed, locally finite
except at the axis. -/
private theorem halo {I E : Type} [TopologicalSpace E] [T2Space E]
    (F : I → Set E) {G C : Set E}
    (single : ∀ ⦃x i j⦄, x ∈ F i → x ∈ F j → i = j)
    (cl : ∀ i, IsClosed (F i)) (good : ∀ i, F i ⊆ G)
    (loc : ∀ x ∈ G, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F i → x ∈ F i)
    (hc : IsCompact C) (cg : C ⊆ G) :
    ∃ U, C ⊆ U ∧ IsClosed U ∧ U ⊆ G ∧
      U ∩ interior (⋃ i, F i) ⊆ interior U := by
  let := isCompact_iff_compactSpace.mp hc
  let L (i) := (Subtype.val : C → E) ⁻¹' F i
  let S := {i | (L i).Nonempty}
  have hL : LocallyFinite L := by
    intro x
    refine ⟨_, continuous_subtype_val.continuousAt.eventually (loc x (cg x.2)), ?_⟩
    refine Set.Subsingleton.finite ?_
    rintro i ⟨_, hi, hj⟩ j ⟨_, hi', hj'⟩
    exact single (hj i hi) (hj' j hi')
  have hS : S.Finite := hL.finite_nonempty_of_compact
  let U := C ∪ ⋃ i ∈ S, F i
  have hg : U ⊆ G := union_subset cg (iUnion₂_subset fun i _ => good i)
  refine ⟨U, subset_union_left, hc.isClosed.union (hS.isClosed_biUnion (fun i _ => cl i)), hg, ?_⟩
  rintro x ⟨hx, hi⟩
  rw [mem_interior_iff_mem_nhds] at hi ⊢
  filter_upwards [hi, loc x (hg hx)] with y hy h
  obtain ⟨i, hf⟩ := mem_iUnion.mp hy
  right
  refine mem_biUnion ?_ hf
  rcases hx with hx|hx
  · exact ⟨⟨x, hx⟩, h i hf⟩
  · obtain ⟨j, hs, hj⟩ := mem_iUnion₂.mp hx
    rwa [single (h i hf) hj]

/-- We'll restrict the fast profile to a closed panel U. Smooth cutoff
unnecessary: if in U and Optic, the point is interior via `full`. The
side condition ensures we're still on the wedge wherever we'd use the
profile on the fill. -/
private structure Panel (j : Job c) (U : Set Pt) : Prop where
  cl : IsClosed U
  punct : U ⊆ j.D.punct
  side : U ∩ j.D.cove j.D.tail ⊆ j.D.wedge
  full : U ∩ interior (j.tubes (32 * j.w)) ⊆ interior U

variable (h : Companion v K u p)
include h

omit [c.Ready] in
private theorem panel {C : Set Pt} (hc : IsCompact C) (ha : C ⊆ j.arena) :
    ∃ U, Panel j U ∧ C ⊆ U := by
  let F (s : j.Id × ℤ) := j.echo (-s.2) ⁻¹' (j.beam s.1).tube j.G (32 * j.w)
  have e : j.tubes (32 * j.w) = ⋃ s, F s := by
    ext
    rw [mem_iUnion, Prod.exists]
    rfl
  let G := {x | x ∈ j.D.punct ∧ (x ∈ j.D.cove j.D.tail → x ∈ j.D.wedge)}
  have cg : C ⊆ G := fun _ hx => ⟨(ha hx).2, fun _ => (ha hx).1⟩
  refine Exists.elim (halo F ?_ ?_ ?_ ?_ hc cg) (fun U ⟨cu, cl, ug, hu⟩ =>
    ⟨U, ⟨cl, fun _ hx => (ug hx).1, fun _ hx => (ug hx.1).2 hx.2, by rwa [e]⟩, cu⟩)
  · intro x s t hs ht
    obtain ⟨hi, hn⟩ := h.guard.toSound.unique_echo (.inl hs) (.inl ht)
    exact Prod.ext hi hn
  · intro s
    exact (h.guard.toSound.beam _).tube_closed.preimage
      (continuous_iff_continuousAt.mpr fun _ => (j.echo_reg _ _).continuousAt)
  · intro s x hs
    refine ⟨h.guard.toSound.tubes_avoid ⟨s.1, s.2, hs⟩, fun hx => ?_⟩
    have hb := (h.guard.toSound.packed_tubes h.deck ⟨s.1, s.2, hs⟩ hx).2.1
    exact h.soundD.band_subset_wedge (by linarith only [h.soundD.tail_pos]) hb
  · intro x hx
    filter_upwards [h.guard.toSound.tube_local h.deck le_rfl hx.1] with y hy s
    exact hy _ _

private def hot (j : Job c) (k : ℝ) (u : Play c) : Set Pt :=
  {z | k ^ (-0.1 : ℝ) ≤ ‖tape 2 (u.pull - j.base.pull) z‖}

private theorem diff_reg : Ev (COn 2 (u.pull - j.base.pull) j.D.wedge) :=
  h.refl.new_reg.mono fun hr _ hx => (hr _ hx).sub (h.base_reg _ hx)

private theorem hot_punct : Ev (hot j K.val u ⊆ j.D.punct) := by
  suffices ht : Ev (∀ t, j.D.axis t ∉ hot j K.val u) by
    evt [ht]
    intro x hx he
    exact ht (x 0) (by rwa [Drum.axis, ← he, X.cons_tail])
  refine Ev.forall_iff.mpr fun t => Ev.not_iff.mpr fun ht => ?_
  have hd : K.g.Dom (tape 2 (u.pull - j.base.pull) (j.D.axis t)) (j.drift K.val) :=
    Sym.tape_dom (n := 2) ((h.axis t).lower (watch2 _))
  change Ev (heat ≤ ‖tape 2 (u.pull - j.base.pull) (j.D.axis t)‖) at ht
  dominance only [ht, hd, drift_mag K j]

-- Choose an internal panel keeping the hot region (so V can be
-- discarded for the metric Hessian off-panel).

private theorem truncate {C : Set Pt} (hc : IsCompact C) :
    Ev (∃ U, Panel j U ∧ C ∩ (j.D.wedge ∩ hot j K.val u) ⊆ U) := by
  evt [h.diff_reg, h.hot_punct] with hr hp
  refine h.panel (hc.inter_right ?_) (fun _ hz => ⟨hz.2.1, hp hz.2.2⟩)
  have ht : ContinuousOn (tape 2 (u.pull - j.base.pull)) j.D.wedge :=
    fun _ hx => ((hr _ hx).tape 2 (l := 0) (by decide)).continuousAt.continuousWithinAt
  exact ht.norm.preimage_isClosed_of_isClosed h.soundD.isClosed_wedge isClosed_Ici

private theorem cool (hx : Ev (x ∈ j.D.wedge)) (hs : Ev (x ∉ hot j K.val u)) :
    K.g.Sym 2 (u.pull - j.base.pull) x 1 heat := by
  refine Sym.of_tape_dom (n := 2)
    ((h.diff_reg.and hx).mono fun ⟨hr, hx⟩ => hr _ hx) (.of_le ?_)
  evt [hs]
  exact (not_le.mp hs).le.trans (le_abs_self _)

/-! ## Chirping -/

open Classical in
private def amp (U : Set Pt) (f : Image) (z : Pt × ℝ) :=
  if z.1 ∈ U then f.V z else 0

variable {U : ℋ (Set Pt)}

omit [c.Ready] in
private theorem lit (hu : Ev (Panel j U)) (ho : j.Optic x) (hin : Ev (x ∈ U)) :
    Ev (x ∈ interior U) := by
  obtain ⟨δ, hδ, he⟩ := ho.2.1
  evt [he, ho.1.1, ho.2.2, hu, hin] with he ha ht hu hin
  refine hu.full ⟨hin, h.guard.toSound.tubes_interior h.deck le_rfl h.ww ⟨⟨ht, ha⟩, ?_⟩⟩
  intro hx
  exact (he _ hx).not_gt (by rwa [dist_self])

private theorem bright (hf : Resolves j K u f) (ho : j.Optic x)
    (he : Ev (∀ᶠ y in 𝓝 x, ∀ θ, amp U f (y, θ) = f.V (y, θ))) :
    Chirp K f.Φ (amp U f) x := by
  obtain ⟨hr, hr', hc⟩ := h.rho_cost ho.1
  have large : K.g.Dom (1 : ℋ ℝ) (j.ρ x)⁻¹ := by dominance only [hr, hr']
  refine .inr ⟨((j.ρ x)⁻¹)^2, ?_, ?_, ?_⟩
  · evt [hr, hr']
    exact one_le_pow₀ ((one_le_inv₀ hr).mpr hr')
  · have hs := (h.phase_sym hf ho).cost (c' := fun _ => (j.ρ x)⁻¹) hc
    simpa only [one_mul] using! ((hs.lower le_top).cash_out (n := 2) large).drift
  · have hord : 1 ≤ j.order := by have := h.order; omega
    have hc' (i) : K.g.Dom (j.fees x i) (j.ρ x)⁻¹ := by cases i; exact hc _; exact large
    have hs := (hf.fast x (K.val * f.Φ x) ho.1).cost (c' := fun _ => (j.ρ x)⁻¹) hc'
    refine (((hs.lower le_top).cash_out (n := 2) large).mono ?_).congr ?_
    · unfold a
      dominance only [hr, hr', hord, h.deep]
    · evt [he]
      filter_upwards [continuous_fst.continuousAt.eventually he] with z hz
      exact hz z.2

private theorem kept (hf : Resolves j K u f) (hu : Ev (Panel j U))
    (ho : j.Outer x) (hin : Ev (x ∈ U)) :
    Chirp K f.Φ (amp U f) x ∧
      K.g.Sym 2 (u.pull - chirp K.val f.Φ (amp U f) - j.base.pull) x 1 heat := by
  obtain ⟨hch, he⟩ : Chirp K f.Φ (amp U f) x ∧
      Ev (∀ᶠ y in 𝓝 x, ∀ θ, amp U f (y, θ) = f.V (y, θ)) := by
    by_cases hd : Ev (x ∈ f.dark)
    · refine ⟨.inl ?_, ?_⟩ <;> evt [hd] <;>
        filter_upwards [mem_interior_iff_mem_nhds.mp hd] with y hy θ <;>
        simp [amp, hy]
    · have ht := (hf.support x ho (Ev.not_iff.mpr hd)).1
      refine (fun he => And.intro (h.bright hf ht he) he) ?_
      evt [h.lit hu ht hin] with hint
      filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy θ
      exact ite_eq_left hy
  refine ⟨hch, h.outer_sym hf ho ?_⟩
  evt [he]
  filter_upwards [he] with z hz
  simp only [chirp, hz]

/-! ## Packets for the filled wedge -/

variable {g : ℋ TenF} {d : ℋ (Set Pt)}

private theorem aligned
    (hag : Ev (EqOn g p.pull j.D.wedge ∧ COn 2 g d ∧ d \ j.D.wedge ⊆ j.D.cove j.D.tail))
    (hout : ∀ x : ℋ Pt, Ev (x ∈ d \ j.D.wedge) → ∀ z, Cv x z → CvJet 2 g x j.base.pull z)
    (hy : y ∉ j.nodes) :
    Packet g d j.base.pull y := by
  obtain ⟨f, hf⟩ := h.image
  obtain ⟨U, ht⟩ := Ev.exists_iff.mp (h.truncate (isCompact_closedBall y 1))
  have hu := ht.mono fun a => a.1
  apply Packet.chirping K f.Φ (amp U f)
  filter_upwards [Metric.ball_mem_nhds y one_pos, h.closed_nodes.isOpen_compl.mem_nhds hy]
    with z hz hn x hx hc
  have hag' : Ev (EqOn g p.pull j.D.wedge ∧ CAt 2 g x) := by
    evt [hag, hx]
    exact ⟨hag.1, hag.2.1 x hx⟩
  by_cases hi : Ev (x ∈ U)
  · have ha : Ev (x ∈ j.arena) := by
      evt [hx, hi, hu, hag]
      refine ⟨?_, hu.punct hi⟩
      by_contra hn
      exact hn (hu.side ⟨hi, hag.2.2 ⟨hx, hn⟩⟩)
    obtain ⟨hb, hw⟩ := h.kept hf hu ⟨ha, h.cleared hn hc⟩ hi
    exact ⟨hb, h.fill_cv (ha.mono fun a => a.1) hc hag' hw⟩
  · have hl := Ev.not_iff.mpr hi
    have he : Ev (∀ᶠ y in 𝓝 x, ∀ θ, amp U f (y, θ) = 0) := by
      evt [hl, hu]
      filter_upwards [hu.cl.isOpen_compl.mem_nhds hl] with z hz θ
      exact ite_eq_right hz
    suffices hlow : CvJet 2 g x j.base.pull z by
      refine ⟨.inl he, hlow.congr ?_ EventuallyEq.rfl⟩
      evt [he]
      filter_upwards [he] with z hz
      simp only [Pi.sub_apply, chirp, hz, smul_zero, sub_zero]
    by_cases hw : Ev (x ∈ j.D.wedge)
    · have hs : Ev (x ∉ hot j K.val u) := by
        evt [ht, hl, hw, hc (Metric.isOpen_ball.mem_nhds hz)] with ht hl hw hx
        exact fun hs => hl (ht.2 ⟨Metric.ball_subset_closedBall hx, hw, hs⟩)
      simpa only [sub_zero] using h.fill_cv hw hc hag' (w := 0)
        (by simpa only [sub_zero] using h.cool hw hs)
    · exact hout x (hx.and (Ev.not_iff.mpr hw)) z hc

omit h [c.Ready] in
private theorem phi_domain {q : Play c} (hm : q.Charts 3 ∧ q.D = j.D.wedge) (x : Pt) :
    q.phi x ∈ q.domain ↔ x ∈ j.D.wedge := by
  rw [hm.1.mem_domain, hm.1.psi_phi, hm.2]

private theorem lab
    (hag : Ev (EqOn g p.g p.domain ∧ COn 2 g d ∧
      MapsTo p.psi (d \ p.domain) (j.D.cove j.D.tail)))
    (hout : ∀ x : ℋ Pt, Ev (x ∈ d \ p.domain) → ∀ z, Cv x z → CvJet 2 g x j.base.g z)
    (hy : j.base.psi y ∉ j.nodes) :
    Packet g d j.base.g y := by
  have ha : Packet (pullTen p.phi g) (p.phi ⁻¹' d) j.base.pull (j.base.psi y) := by
    refine h.aligned ?_ ?_ hy
    · evt [hag, h.new_charts] with hag hm
      refine ⟨fun x hx => pullTen_congr EventuallyEq.rfl (hag.1 ((phi_domain hm x).mpr hx)),
        fun x hx => cAt_pullTen (hm.1.phi_reg x) (hag.2.1 _ hx), fun x hx => ?_⟩
      rw [← hm.1.psi_phi x]
      exact hag.2.2 ⟨hx.1, mt (phi_domain hm x).mp hx.2⟩
    · intro x hx z hc
      refine cv_pull (h.phi hc) (hout _ ?_ _ (h.phi hc).val)
      evt [hx, h.new_charts] with hx hm
      exact ⟨hx.1, mt (phi_domain hm x).mp hx.2⟩
  have hc : Packet (pullTen p.psi (pullTen p.phi g)) d j.base.g y := by
    rw [← h.base.pull_psi_phi (by decide) j.base.g]
    refine ha.pull (h.base.psi_reg _).continuousAt ?_
    filter_upwards with z x hx hs
    refine ⟨h.psi hs, ?_⟩
    evt [hx, h.new_charts] with hx hm
    rwa [mem_preimage, hm.1.phi_psi]
  refine hc.congr (Eventually.of_forall fun z x _ hx => ?_)
  evrw [h.new_charts.mono fun a => a.1.pull_psi_phi (by decide) g]
  simp only [sub_self]
  exact CvJet.fixed contDiffAt_const hx

end

-- end internal

open Cyl Stock ER Set Aug Filter

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {K : Scale}
    {a p : ℋ (Play c)} (h : Companion v K a p)
include h

/-- Density test for interior. -/
public theorem freckled (g : ℋ TenF)
    (agree : Ev (EqOn g p.g p.domain)) :
    Freckled j.root.toBackground g := /-impl-/ by
  intro z hz
  have hw : j.base.psi z ∈ j.D.wedge := h.deck.nest.inside z (le_of_lt hz)
  have hc : Continuous j.base.phi := h.base.homeo.continuous
  refine closure_mono ?_ (image_closure_subset_closure_image hc
    ⟨_, h.dots hw, h.base.phi_psi z⟩)
  rintro _ ⟨y, ⟨hy, hn⟩, rfl⟩
  refine ⟨_, (h.phi cv_const).val, (h.dot_cv (interior_subset hy) hn).congr ?_ EventuallyEq.rfl⟩
  evt [agree, h.new_charts] with ha hm
  have ht := (hm.1.psi_reg (p.phi y)).continuousAt.tendsto
  rw [hm.1.psi_phi] at ht
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hy)] with z hz
  exact ha (hm.1.mem_domain.mpr (by rwa [hm.2]))

/-- Packet criterion up to a small collar inside the base horizon,
for a fill supported off the wedge only sufficiently near the axis,
assuming jet convergence there. The collar has clearance from nodes. -/
public theorem packets :
    ∃ δ > 0, ∀ (g : ℋ TenF) (d : ℋ (Set (X 4))),
      Ev (EqOn g p.g p.domain ∧ COn 2 g d ∧
        ∀ x ∈ d \ p.domain, ‖j.D.rel (p.psi x)‖ ≤ δ) →
      (∀ x : ℋ (X 4), Ev (x ∈ d \ p.domain) → ∀ y, Cv x y →
        CvJet 2 g x (j.root.g .inner) y) →
      ∀ y ∈ tube 1, -δ ≤ gap (j.root.H .inner) y →
        Packet g d (j.root.g .inner) y := /-impl-/ by
  obtain ⟨r, hr, hc⟩ := h.soundD.cove_ball h.soundD.tail_pos
  obtain ⟨s, hs, hn⟩ := h.node_buffer
  refine ⟨min r s, lt_min hr hs, fun g d hag hout y _ hy => h.lab ?_ hout ?_⟩
  · evt [hag]
    exact ⟨hag.1, hag.2.1, fun x hx =>
      interior_subset (hc _ ((hag.2.2 x hx).trans (min_le_left ..)))⟩
  · intro hmem
    apply (hn _ hmem).not_ge
    change -s ≤ Cyl.gap (j.root.H .inner) (j.base.phi (j.base.psi y))
    rw [h.base.phi_psi]
    exact (neg_le_neg (min_le_right ..)).trans hy

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Companion
