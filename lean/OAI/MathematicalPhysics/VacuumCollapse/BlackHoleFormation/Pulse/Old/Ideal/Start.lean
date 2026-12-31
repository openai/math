module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Paste
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Flatten
import Mathlib.Analysis.Calculus.Darboux

/-!
# The stage assembled (VI §JC2)

Now finish one exact `Stage`, building the slab and passing to
its final coordinates, in particular horizontalizing the base
of the late part. We verify:

* `shape`: regions with boundary markings and identifications,
  including along the cut with AP. This includes agreement of the
  early and late sides at the seam; both read back to the same base.
* `atlas`: fields in these coordinates and transitions. Also check
  the time orientation in AP by following each generator.
* `start`: final verification for a single stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

private lemma slope {l r : ℝ} (hl : l < r) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Icc l r, f' x ≠ 0) (he : f l ≤ f r) :
    ∀ x ∈ Icc l r, 0 < f' x := by
  obtain ⟨c, h, e⟩ := exists_hasDerivAt_eq_slope f f' hl
    (fun x h => (hd x h).continuousAt.continuousWithinAt) (fun x h => hd x (Ioo_subset_Icc_self h))
  refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc l r) (fun x h =>
    (hd x h).hasDerivWithinAt) hn).resolve_left ?_
  exact fun g => (g _ (Ioo_subset_Icc_self h)).not_ge (e.symm ▸
    div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le))

namespace Stage
open SmoothBranching
open SmoothBranching.ADS Canvas SmoothBranching.Coord
variable {a : Canvas} {r : NP.Rig} {m δ : ℝ} {s : Shot}
variable (b : Stage a r m δ s)
variable {q z : V 4} {x n : V 3}

open Side

def late : Part where
  K := a.out '' b.trim
  f := b.tag ∘ a.out.symm
  χ := a.out ∘ b.χ

def slab : Slab where
  toCut := b.cut
  past := b.past.patch
  late := b.late
  h := a.horizon

def fields : Fields where
  g := r.g0
  Ω := r.Ω0
  G := a.world
  a := b.μ
  R := b.past.factor

lemma edge_eq (hx : x ≠ 0) : depthEdge m s.ε b.slab x = b.last (dir x) := by
  change depth m s.ε (b.cut.edge (dir x)) = _
  rw [b.edge (rad_dir hx), depth_level s]

lemma late_χ (z) : b.late.χ z = a.out (b.χ z) := rfl

lemma out_mem : a.out q ∈ b.late.K ↔ q ∈ b.trim :=
  a.out.injective.mem_set_image

lemma late_f (q) : b.late.f (a.out q) = b.tag q := congrArg b.tag (a.out.symm_apply_apply _)

lemma late_h (q) : b.slab.h (a.out q) = a.h q := a.horizon_out _

variable [Static.API] [Quiet.EdgeAPI]

lemma bottom : tx 0 x ∈ b.late.K ↔ a.u.base x ∈ b.trim := by
  rw [← a.out_base, b.out_mem]

/-!
## Marked late face

Match the after-seam part `hi` of the AP cut to the face on
the canvas and thus (via `out`) to the face in the final slab.
This must be bijective. We can invert by looking at canvas time:
it distinguishes middle (static appended part) and top (affine
collar), up to shared points at launch.
-/

variable [CurvatureAPI] [BianchiAPI]

lemma mark_seam (hz : z ∈ b.cut.hi) :
    a.u.depth (b.χ z) = 0 ↔ W z = s.seam := by
  rcases b.hi_cover hz with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
  · rw [b.χ_fly h, a.atbase (h.zone b.aim).outer, h.base b.aim, (h.dom b.aim).fly_W]
  · rw [h.wide.χ_frame, h.wide.frame_W]
    exact iff_of_false h.good.high.ne' (b.aim.seam_strict.trans_le h.wide.above).ne'

lemma mark_edge (hz : z ∈ b.cut.hi) :
    a.h (b.χ z) = 0 ↔ W z = b.cut.edge (N z) := by
  rcases b.hi_cover hz with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
  · rw [b.χ_fly h]
    exact iff_of_false (a.h_add (a.add_bent.mpr h.toApron)).ne
      ((h.fly_mem b.aim).2.2.trans_lt (b.edge_strict (rad_N hz.1.2.1))).ne
  · rw [h.wide.χ_frame, h.hit, h.wide.frame_W, h.wide.frame_N, b.edge h.unit,
      (b.mono h.unit).eq_iff_eq h.wide.range.2 (b.last_top h.unit).wide.range.2]

lemma edge_form (hz : z ∈ b.cut.hi) (he : a.h (b.χ z) = 0) :
    z = b.frame (b.last (N z)) (N z) := by
  rw [frame, ← b.edge (rad_N hz.1.2.1), ← (b.mark_edge hz).mp he,
    ← show z 0 = 0 from hz.1.1, ap_WN]

lemma late_time (hz : z ∈ b.cut.hi) : b.late.χ z 0 = 0 ↔ W z = s.seam := by
  rw [late_χ, a.clock_zero, b.mark_seam hz]

lemma seam (hl : z ∈ b.cut.lo) (hh : z ∈ b.cut.hi) : ∀ᶠ q in 𝓝 z,
    (r.F (b.past.χ q) = 0 ↔ b.late.χ q 0 = 0) ∧
    (b.late.χ q 0 = 0 → r.σ (sp (b.late.χ q)) = b.past.χ q) := by
  have hw := le_antisymm hl.2 hh.2
  have hg := b.past.seam (b.lo ▸ hl) hw
  obtain ⟨p, h, rfl⟩ := b.aim.middle_cover (p := z)
    ⟨hl.1.1, hh.2, hl.2.trans b.aim.seam_strict.le⟩
  filter_upwards [hg, (b.static_mid h).χ, (h.dom b.aim).right_ev] with q hs e hq
  rw [late_χ, e, a.clock_zero, sp_out, inlet, Function.comp_apply, sp_bent, a.atbase hq.1.zone.outer]
  exact hs

variable [Box.NewsAPI]

lemma χ_bij : BijOn b.χ b.cut.hi b.face := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases b.hi_cover hz with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
    · rw [b.χ_fly h]; exact b.mem_mid h
    · rw [h.wide.χ_frame]; exact h.mem
  · let f (q : V 4) := if q 0 ≤ 0 then s.fly future (a.bent q) else b.sail (a.decode q)
    refine LeftInvOn.injOn (f₁' := f) ?_
    intro z hz
    dsimp only [f]
    rcases b.hi_cover hz with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
    · rw [b.χ_fly h, ite_eq_left (a.add_bent.mpr h.toApron).time, bent_bent]
    · rw [h.wide.χ_frame, ← b.sail_cell h.unit]
      split
      · have e := h.time.mp ‹_›
        subst d
        exact (b.joint_rim h.unit).align.2
      · rw [h.good.decode]
  · intro q hq
    rcases b.cover hq with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
    · exact ⟨_, b.fly_hi h, b.χ_fly h⟩
    · exact ⟨_, h.hi, h.wide.χ_frame⟩

lemma inc_edge (hz : z ∈ b.cut.hi) (he : a.h (b.χ z) = 0) :
    0 < fderiv ℝ (a.h ∘ b.χ) z (inward z) := by
  have dh := (a.label (b.χ_bij.mapsTo hz).1.1).2.2 he
  have c := ((dh.of_le a.nj).comp z (b.contact hz).self_of_nhds.chart.cd)
    |>.differentiableAt a.nz
  obtain ⟨n, hn, rfl⟩ : ∃ n, rad n = 1 ∧ z = b.frame (b.last n) n :=
    ⟨_, rad_N hz.1.2.1, b.edge_form hz he⟩
  have t := b.last_top hn
  rw [t.wide.χ_frame] at he
  have u := t.wide.upperHere
  rw [← b.sail_cell hn] at u c ⊢
  have h := t.wide.sea
  have g := (u.χ.comp_tendsto h.chart.cont).trans h.upper_germ
  apply pos_of_mul_pos_right _ (mul_pos s.pos (pow_pos h.w_pos 2)).le
  rw [← smul_eq_mul, ← map_smul, ← h.d_inward,
    eval_chain (h := a.hit) c h.chart.diff (g.fun_comp a.h)]
  exact t.good.inc he

/-!
## Horizontal shape of the ideal stage
-/

lemma late_label : Label a.k b.late.K b.late.f := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨l, o, c⟩ := b.tag_label hq
  rw [b.late_f]
  have cb := a.back_chart (a.out q)
  refine ⟨l, fun hn => cb.cont.eventually (by rw [Homeomorph.symm_apply_apply]; exact o hn), ?_⟩
  exact fun e => ContDiffAt.comp (f := a.out.symm) (g := b.tag) _
    (by rw [Homeomorph.symm_apply_apply]; exact c e) (cb.cd.of_le a.k_top)

lemma late_bij : BijOn b.late.χ b.cut.hi {q ∈ b.late.K | b.late.f q = 0} := by
  change BijOn (a.out ∘ b.χ) _ _
  refine BijOn.comp ?_ b.χ_bij
  refine ⟨fun q h => ⟨b.out_mem.mpr h.1, (b.late_f q).trans h.2⟩, a.out.injective.injOn, ?_⟩
  rintro _ ⟨⟨q, h, rfl⟩, e⟩
  exact ⟨q, ⟨h, (b.late_f q).symm.trans e⟩, rfl⟩

lemma late_chart (hz : z ∈ b.cut.hi) : Chart a.n b.late.χ z :=
  (a.out_n _).comp (b.contact hz).self_of_nhds.chart

lemma late_ok : b.late.Ok a.k 0 b.cut.hi where
  compact := b.compact.image a.out.continuous
  label := b.late_label
  cut := b.late_bij
  calibration hz := by
    filter_upwards [b.contact hz] with p h
    rw [late_χ, late_f, h.tag, sub_zero]
  chart hz := ⟨(b.late_chart hz).cd.of_le a.kn, (b.late_chart hz).det⟩

lemma late_local (hq : q ∈ b.late.K) : ∀ᶠ p in 𝓝 q,
    p ∈ b.late.K ↔ 0 ≤ p 0 ∧ b.slab.h p ≤ 0 ∧ b.late.f p ≤ 0 := by
  obtain ⟨q, h, rfl⟩ := hq
  apply (a.out_chart _).transfer
  filter_upwards [b.local_iff h] with p hp
  rw [b.out_mem, a.clock_nonneg, b.late_h, b.late_f, hp]

lemma later : b.slab.Later a.k where
  toOk := b.late_ok
  local_iff := b.late_local
  label_h := by
    rintro _ ⟨q, h, rfl⟩
    exact a.horizon_label ⟨q, h.1, rfl⟩
  bottom_cut := b.late_time
  horizon_cut {z} hz := by
    change b.slab.h (a.out (b.χ z)) = 0 ↔ _
    rw [late_h]
    exact b.mark_edge hz
  inc_edge {z} hz he := by
    rw [show b.slab.h ∘ b.slab.late.χ = a.h ∘ b.χ from funext fun z => b.late_h (b.χ z)]
    exact b.inc_edge hz ((b.late_h _).symm.trans he)

lemma shape : b.slab.Shape a.k r a.row.sample.sec where
  cut := b.regular
  past := b.past.early a.k_top rfl b.lo rfl rfl
  late := b.later
  bottom x := b.bottom.trans (b.base.trans (and_comm.trans
    (and_congr_left' (b.past.bottom x).symm)))
  mark {x} hx := by
    rw [← a.out_base, b.late_h]
    exact a.base_mark (b.bottom.mp hx).1
  seam := b.seam

/-!
## Stage metric and orientation
-/

lemma vacuum : FutureVac a.k b.slab a.world where
  vacuum := by
    rintro _ ⟨q, h, rfl⟩
    exact (a.world_regular h.1 (b.pos h)).mono fun _ g =>
      ⟨g.1.metric.contDiffAt, g.2, g.1.ricci⟩
  optical := by
    rintro _ ⟨q, h, rfl⟩ e
    exact a.world_optical h.1 ((b.late_h q).symm.trans e) (b.pos h)

lemma match_late (hz : z ∈ b.cut.hi) :
    ∀ᶠ q in 𝓝 z, b.μ q = (s.ε * W q) ^ 2 • pullback b.late.χ a.world q := by
  filter_upwards [b.contact hz] with q h
  change b.μ q = _ • pullback (a.out ∘ b.χ) _ _
  rw [h.atlas, pullback_comp (a.out_chart _).diff h.chart.diff,
    pull_eq (a.world_out _)]

/-- Time component in late slab coordinates of the AP inward
vector. To check orientation, this component is nonzero (time
slices spacelike), so increases time since we started at the base. -/
def push (z) := fderiv ℝ b.late.χ z (inward z) 0

lemma push_ne (hz : z ∈ b.cut.hi) : b.push z ≠ 0 := by
  have hk := (b.late_bij.mapsTo hz).1
  have hs : Sliced (a.world (b.late.χ z)) :=
    (b.vacuum.vacuum hk).self_of_nhds.2.1
  have cr := (b.contact hz).self_of_nhds.valid.cross
  rw [(b.match_late hz).self_of_nhds] at cr
  simp only [smul_bil, Ideal.bil_pull] at cr
  have hn : fderiv ℝ b.late.χ z (inward z) ≠ 0 := by
    intro e
    simpa [e, bil, eq_comm] using cr (tx 1 0)
  have hp := s.seam_pos.trans_le hz.2
  intro he
  exact (mul_pos (pow_pos (mul_pos s.pos hp) 2) (hs.bil_pos he hn)).ne'
    ((cr _).trans neg_zero)

lemma push_all (hn : rad n = 1) :
    ∀ w ∈ Icc s.seam (b.cut.edge n), 0 < b.push (ap 0 w n) := by
  obtain ⟨-, hl, he⟩ := b.regular.bounds hn
  change s.seam < _ at hl
  have mem {w} (hw : w ∈ Icc s.seam (b.cut.edge n)) : ap 0 w n ∈ b.cut.hi :=
    b.regular.ap_hi hn hw
  refine slope hl (f := fun w => b.late.χ (ap 0 w n) 0) ?_ (fun _ h => b.push_ne (mem h)) ?_
  · exact fun w h => hasDerivAt_pi.mp
      ((b.late_chart (mem h)).diff.hasFDerivAt.comp_hasDerivAt w
        (ap_hasDerivAt 0 (h.2.trans_lt he) hn)) 0
  · have l := mem (left_mem_Icc.mpr hl.le)
    have u := mem (right_mem_Icc.mpr hl.le)
    rw [(b.late_time l).mpr (W_ap _ (hl.trans he) hn)]
    have k := (b.late_bij.mapsTo u).1
    exact ((b.late_local k).self_of_nhds.mp k).1

lemma atlas : Match a.k s.ε b.slab b.fields where
  future := b.vacuum
  early {z} hz := by
    have l : z ∈ s.lower := b.lo ▸ hz
    exact (b.past.metric_pool (Or.inl l) (b.static_lo hz).μ).mono fun _ h =>
      ⟨h.1.of_le a.k_top, h.2.1, h.2.2.1⟩
  later := b.match_late
  early_time hz := b.past.time (b.lo ▸ hz)
  later_time {z} hz := by
    change 0 < b.push z
    rw [← ap_WN z, hz.1.1]
    exact b.push_all (rad_N hz.1.2.1) _ ⟨hz.2, hz.1.2.2.2⟩
  scri {z} hz _ := by
    have l : z ∈ b.past.pool := Or.inl (b.lo ▸ hz)
    filter_upwards [(b.past.chart_pool l).cds, b.past.metric_pool l (b.static_lo hz).μ] with q c h
    exact ⟨c, h.1, h.2.2.2.1.metric.contDiffAt⟩
  null {z} hz := by
    rcases le_total (W z) s.seam with l | h
    · exact (b.model_lo ⟨hz, l⟩).mono fun _ h _ => h.1.cross
    · exact (b.contact ⟨hz, h⟩).mono fun _ h _ => h.valid.cross

lemma start [SecondAPI] : Start a.k m s.ε b.slab b.fields b.nominal δ r a.row.sample a.row.mass where
  shape := b.shape
  atlas := b.atlas
  joins := a.joins (fun _ h => (b.bottom.mp h).1) b.data rfl
  ref := ⟨rfl, rfl⟩
  buffered := b.buffered
  edge hn := by
    rw [b.edge_eq (unit_ne hn), dir_eq hn]
    exact ⟨b.last_pos hn, b.last_lt hn⟩
  tail := ⟨_, b.past.tail rfl rfl rfl rfl rfl fun _ hz => (b.static_zero hz).μ⟩

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
