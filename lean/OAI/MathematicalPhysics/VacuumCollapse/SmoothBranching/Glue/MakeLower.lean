module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelLower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Stamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# The two chambers up to the rounded fold

We assemble a panel and a past piece (Za5, Am2). Here the two
chambers, with their chosen trim and any repair on E already
done, are given. We also prepare the attachment of the upper
solution and smooth chart choice in the resulting workspace.

Map:

* `World.Panel.{Coords,Region}`: fold coordinates, roof (rounded
  min of τ,t), trim, core shape, labels. We *truncate* the
  zero-thickness edges of the rounding bump by radial clock
  r ≤ 1/2. Thus e.g. on τ=0 the panel meets the past over a disk
  extending out onto the common leg just up to there.
* combine chamber metrics, using the I chart even
  in E via the radial switch involution. Temporalities and
  spacelikeness, including the roof (Za5.1). Upper data formula.
* `Stamp`: fold data regularity, constraints and comparisons on
  a fixed width; trims for through-horizon matching in actual
  launches may vary. Cf. Am1.3. The comparison result
  `FoldsOK` is logically separate from the actual gluing.
* `Lower`: layout and matching API. We use **closed cores in
  open margins** even at sides, working with an ambient space
  (`Tab`) well before deleting any unused pieces. Thus e.g.
  tiles have closed interfaces and crossings, also at temporary
  sides. Atlases at this stage need only high finite order.
* This file proves the API, in particular `lowerAPI` and
  `widePayload`.

Steps:

1. From chamber hypotheses (`Fills`), we have a vacuum panel
   and matching data both at the bottom and along the rounded
   fold (`Payload`). Smooth data away from blemishes in the
   rear. No uniform widths assumed here.
2. Solution through the rounded cut: splice to the past by
   matching data, then treat the new fold surface including
   its leg out beyond the panel. The layout is locally below
   this surface. In particular, at merger we may use the
   panel's own collar for **both** the bottom and fold cut
   (`roof_past`; cf. Za5.2, Am2.1).
3. Local causal properties of the layout. We use the sharp
   chamber boundaries: sealing the rounding bump off as a
   separate tile helps record the incidences and crossing
   properties needed downstream. Even peripheral points
   not destined for the physical spacetime are included in
   the crossing tests. We track a stronger outgoing condition
   on E when using the full trim with radial outflow.
4. Atlas management for smoothness (cf. Am2.2). We must
   respect chamber charts *and* realize intrinsic smoothness
   where needed elsewhere, in one ambient smooth atlas.
   Consequently we defer smoothing to the very end of the
   gluing: the above layout may be copied into a larger
   assembly, then we correct a single panel chart there
   (recovering both chamber charts with their properties,
   realizing smoothness outside the recorded panel
   exceptions). We check the details including cone
   matching at both the pointwise and germ levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.MakeLower

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith
open Set Filter
open scoped Topology ContDiff

open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open World World.Panel

variable {Λ : ℝ} {k : ℕ∞ω} {gi ge : Metric} {s : Trim} {d t f : Data}
  {u : Under} {Y : Tab} {l : Lower u Y}
  {z : V 3} {q p : V 4}

/-! ## Panel metric -/

theorem either_core (hq : q ∈ core s.ann) :
    radius q ≤ 1 / 2 ∨ switch q ∈ s.ann := by
  rcases hq with hi | he | hb
  · exact Or.inl ((i_iff.mp hi).2.trans (by rarith))
  · exact Or.inr he
  · exact Or.inl hb.2.2.2

theorem lift_slice (h : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ k gi y ∧ Sliced (gi y))
    (hv : ∀ᶠ y in 𝓝 q, Coord.ricci gi y = Λ • gi y) :
    ∃ U, q ∈ U ∧ (Lor.ofSlice gi).Einstein Λ k U := by
  obtain ⟨U, hq, hg⟩ := regular_near h
  obtain ⟨V, hs, ho, hq⟩ := mem_nhds_iff.mp (inter_mem (hg.isOpen.mem_nhds hq) hv)
  exact ⟨V, hq, Lor.einstein_flat.mpr ⟨hg.mono ho fun _ hx => (hs hx).1,
    fun _ hx => (hs hx).2⟩⟩

theorem lift_congr {g g' : Lor (flat 4)}
    (e : g'.cone =ᶠ[𝓝 q] g.cone)
    (h : ∃ U, q ∈ U ∧ g.Einstein Λ k U) :
    ∃ U, q ∈ U ∧ g'.Einstein Λ k U := by
  obtain ⟨U, hq, hg⟩ := h
  obtain ⟨V, hs, ho, hq⟩ := mem_nhds_iff.mp (inter_mem (hg.isOpen.mem_nhds hq) e)
  exact ⟨V, hq, (hg.mono ho (fun _ hx => (hs hx).1)).congr fun _ hx => (hs hx).2⟩

/-- The two chamber estimates give vacuum metric through the panel. -/
theorem vacuum [CurvatureAPI] [Lor.PathTheory]
    (h : Fills Λ k gi ge s d t) (hk : 2 ≤ k) (hl : k ≤ ∞) (hq : q ∈ core s.ann) :
    ∃ U, q ∈ U ∧ (fabric gi ge).Einstein Λ k U := by
  rcases either_core hq with hi | he
  · have ht := h.trim.extent.tau_core hq
    have hr := hi.trans (by rarith : (1 : ℝ) / 2 ≤ 1)
    exact lift_congr (fabric_i hi) (lift_slice ((h.smooth _ ht hr).mono
      fun _ hy => ⟨hy.1.of_le hl, hy.2⟩) (h.ric _ ht hr))
  refine lift_congr (h.wear.agree_e he) ?_
  have hh := h.region _ he
  obtain ⟨U, hp, hv⟩ := lift_slice (hh.mono fun _ hy => ⟨hy.1, hy.2.1⟩)
    (hh.mono fun _ hy => hy.2.2)
  have hi := ((isoEmb_switch_symm (Lor.ofSlice ge)).toLocalIso.of_le hl).mono
    (hv.isOpen.preimage continuous_switch) (subset_univ _) (mapsTo_preimage switch U)
  exact ⟨_, hp, hi.einstein hk hv reg_flat⟩

theorem getBed [CurvatureAPI] [Lor.PathTheory] [Lor.PushAPI]
    (h : Fills Λ k gi ge s d t) (hk : 30 ≤ k) (hl : k ≤ ∞) :
    BedOk Λ k gi ge s := by
  let U : Set (V 4) := {q | ∃ V, q ∈ V ∧ (fabric gi ge).Einstein Λ k V}
  have ho : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ ⟨_, hq, hv⟩ =>
      mem_of_superset (hv.isOpen.mem_nhds hq) fun _ hy => ⟨_, hy, hv⟩
  have hg := Lor.einstein_of_locally reg_flat ho (fun _ hq => hq)
  have hok : (bed gi ge).Ok Λ k U := {
    min := hk
    max := hl
    reg := reg_flat
    isOpen := ho
    good := hg.toGoodOn
    push := (hg.toRegular.of_le ((by decide : (1 : ℕ∞ω) ≤ 30).trans hk)).pushOn
    cd := fun _ _ => cdAt_const
    einstein := by
      rw [bed_g, show (bed gi ge).Region U = U from
        Set.ext fun _ => and_iff_left one_pos]
      exact hg }
  exact ⟨h.wear, hok.margin (fun _ => vacuum h
    ((by decide : (2 : ℕ∞ω) ≤ 30).trans hk) hl) h.trim.closed_core⟩

theorem fine [Lor.PathTheory] (h : BedOk Λ k gi ge s)
    (hq : q ∈ core s.ann) (hn : q ∉ blemish ge s) :
    ∃ U, q ∈ U ∧ (fabric gi ge).Regular ∞ U := by
  suffices he : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (fabric gi ge).mat y by
    obtain ⟨U, hu, hs, -⟩ := h.margin
    obtain ⟨V, hsub, ho, hq⟩ := mem_nhds_iff.mp (inter_mem (hu.isOpen.mem_nhds (hs hq)) he)
    exact ⟨V, hq, Lor.regular_flat.mpr ⟨hu.good.mono fun _ hy => (hsub hy).1, ho,
      fun _ hy => ContDiffAt.contDiffWithinAt (hsub hy).2⟩⟩
  rcases lt_or_ge (radius q) (5 / 8) with hi | hr
  · have e : (fabric gi ge).mat =ᶠ[𝓝 q] gi := by
      filter_upwards [contDiff_radius.continuous.continuousAt (gt_mem_nhds hi)] with y hy
      exact congrArg Cone.g (ite_eq_left (hy.le.trans (by rarith)))
    filter_upwards [e.eventuallyEq_nhds,
      h.smooth _ (h.trim.extent.tau_core hq) (by rarith [hi])] with y he hs
    exact hs.1.congr_of_eventuallyEq he
  have he := (either_core hq).resolve_left (by rarith [hr])
  have hf : IsFineE ge (switch q) := by_contra fun hf => hn ⟨he, hr, hf⟩
  filter_upwards [(h.agree_e he).eventuallyEq_nhds, continuous_switch.continuousAt.eventually hf]
    with y he hs
  have hg := Coord.contDiffAt_pullback hs (contDiff_switch.contDiffAt.of_le (by decide))
  exact hg.congr_of_eventuallyEq (he.fun_comp Cone.g)

/-! ## Panel data -/

theorem mark_ok [Lor.PathTheory] (h : Wear gi ge s)
    (hz : z ∈ labels s.ann) (hd : z ∈ baseDisk) :
    ((fabric gi ge).first (flat 3) mark z).PosDef ∧ (bed gi ge).Clock mark z roof :=
  have hl := radClock_of_mem_labels s.ann_subset hz
  have hq := h.trim.extent.mark_core hz hd
  have ht := h.roof_zero hq (roof_mark hl.le)
  ⟨spacelike_mark hl (h.good hq) ht, ht, eventually_roof_mark hl⟩

section

variable [SurfaceAPI] [SecondAPI]

theorem bottom (h : Fills Λ k gi ge s d t) (hz : z ∈ baseDisk) :
    (bed gi ge).DataAt (tx 0) d z := by
  have hu : radClock z < 1 := hz.trans_lt (by rarith)
  have he : (fabric gi ge).induced (tx 0) =ᶠ[𝓝 z] (Lor.ofSlice gi).induced (tx 0) :=
    germ_induced (fabric_i (by rwa [radius_tx])) (.refl ..) (cd_cut 0 z).continuousAt
  have hs x (hx : radClock x ≤ 1) : Sliced (gi (tx 0 x)) :=
    h.sliced _ (by rw [tau_tx]) (by rwa [radius_tx])
  refine ⟨(cd_cut 0 z).of_le (by decide), .refl .., ?_, ?_⟩
  · rw [bed_g]
    change ((fabric gi ge).induced _ _).1.PosDef
    rw [he.eq_of_nhds, ← Coord.sliceData_eq_induced (hs _ hu.le)]
    exact (hs _ hu.le).sliceMetric_posDef
  rw [bed_g]
  refine he.trans ?_
  filter_upwards [continuous_radClock.continuousAt (gt_mem_nhds hu)] with x hx
  rw [← Coord.sliceData_eq_induced (hs _ hx.le), h.bottom _ hx.le]

variable [Lor.PathTheory]

theorem top (h : Fills Λ k gi ge s d t) (hk : 1 ≤ k)
    (hz : z ∈ labels s.ann) (hd : z ∈ baseDisk) :
    (bed gi ge).DataAt mark (foldData d gi t) z := by
  rcases lt_or_ge (1 / 4) (radClock z) with hr | hr
  · exact (bottom h hd).congr (eventually_mark_leg (by rarith [hr])) (germ_leg hr)
  refine ⟨(cd_mark _).of_le (by decide), .refl ..,
    by rw [bed_g]; exact (mark_ok h.wear hz hd).1, ?_⟩
  rw [bed_g]
  have hl := radClock_of_mem_labels s.ann_subset hz
  rcases lt_or_ge (radClock z) (-(1 / 4)) with hi | hi
  · exact (h.fabric_top hk hl (by rarith [hi])
      (invert_of_mem_labels s.ann_subset hz (by rarith [hi]))).trans (germ_top hi).symm
  exact (fabric_bent (radius_mark_le hl.le (by rarith) (by rarith [hi]) hd)).trans
    (h.germ_bent hk ⟨by rarith [hi], by rarith [hr]⟩).symm

theorem payload [CurvatureAPI] [Lor.PushAPI] (h : Fills Λ k gi ge s d t)
    (hk : 30 ≤ k) (hl : k ≤ ∞) : Payload Λ k gi ge s d (foldData d gi t) :=
  ⟨getBed h hk hl, fun _ => bottom h,
    fun _ => top h ((by decide : (1 : ℕ∞ω) ≤ 30).trans hk), fun _ => foldData_leg⟩

end

theorem smooth_top [Lor.PathTheory] [SurfaceAPI] (h : Payload Λ k gi ge s d f)
    (hz : z ∈ labels s.ann) (hd : z ∈ baseDisk)
    (hn : mark z ∉ blemish ge s) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
  have hq := h.trim.extent.mark_core hz hd
  obtain ⟨U, hq', hg⟩ := fine h.toBedOk hq hn
  rw [← bed_g] at hg
  obtain ⟨_, hu, hs, -⟩ := h.margin
  filter_upwards [(cd_mark _).continuousAt (hg.isOpen.mem_nhds hq'),
    (h.top _ hz hd).eventually hu (hs hq)] with y hy ha
  have hi := Lor.Regular.contDiffAt_induced (k := ∞) (hg.of_le (by decide))
    ((cd_mark y).of_le (by decide)) hy ha.space
  exact hi.congr_of_eventuallyEq ha.eq.symm

/-! ## Splice -/

theorem tau_clock (h : Wear gi ge s) (hz : z ∈ baseDisk) :
    (bed gi ge).Clock (tx 0) z tau :=
  ⟨h.inner (h.trim.extent.slice_mem.mpr hz) (by rwa [radius_tx]),
    .of_forall fun _ => tau_tx ..⟩

theorem compact_proper {N : Type*} [TopologicalSpace N] [T2Space N]
    {m : V 3 → N} {A : Set (V 3)}
    (hc : IsCompact A) (hm : ContinuousOn m A)
    {x : N} {S : Set (V 3)} (hx : x ∈ closure (m '' (A ∩ S))) :
    ∃ z ∈ A, m z = x ∧ z ∈ closure S := by
  have hh : IsClosed (m '' (A ∩ closure S)) :=
    ((hc.inter_right isClosed_closure).image_of_continuousOn (hm.mono inter_subset_left)).isClosed
  have hx' := closure_minimal (image_mono (inter_subset_inter_right _ subset_closure)) hh hx
  obtain ⟨z, ⟨hz, hs⟩, rfl⟩ := hx'
  exact ⟨z, hz, rfl, hs⟩

theorem above (h : Payload Λ k gi ge s d f) :
    (bed gi ge).Above (core s.ann) (tx 0) baseDisk where
  maps _ := h.trim.extent.slice_mem.mpr
  cd z _ := (cd_cut 0 z).of_le (by decide)
  space _ hz := by
    have hh := (h.bottom _ hz).space
    rw [bed_g] at hh
    exact hh
  proper _ _ _ := compact_proper compact_baseDisk ((cd_cut 0).continuous.continuousOn)
  inj _ _ _ _ he := by simpa using congrArg sp he
  clock _ hz := ⟨tau, tau_clock h.toWear hz, .of_forall fun _ hq =>
    ⟨h.trim.extent.tau_core hq, h.trim.extent.slice_label hq⟩⟩

theorem lower [SpliceAPI] (h : Payload Λ k gi ge s d f) (hu : u.Ok Λ k)
    (data : ∀ z ∈ baseDisk, u.X.DataAt u.σ d z) :
    ∃ (Y : Tab) (l : Lower u Y), l.Ok Λ k gi ge s := by
  have hb : u.X.Below u.K u.σ baseDisk :=
    hu.below.subset (fun _ => hu.mem)
      (inter_subset_left.trans compact_baseDisk.isClosed.closure_subset)
  obtain ⟨Y, e, b, hok, hs⟩ := SpliceAPI.splice hu.margin h.margin hb (above h)
    ⟨_, zero_baseDisk⟩ (fun z hz => ⟨_, data z hz, h.bottom z hz⟩)
  exact ⟨Y, ⟨e, b⟩, h.toBedOk, hu, hok, hs⟩

/-! ## Below -/

section

variable (h : l.Ok Λ k gi ge s)
include h

theorem iso : (fabric gi ge).IsoEmb Y.h k l.b.source l.b.target l.b :=
  h.splice.right.iso

theorem injective : InjOn l.mark (topics u s.ann) := by
  intro z hz w hw he
  have e : z ∈ baseDisk ↔ w ∈ baseDisk := by rw [← h.mark_panel hz, ← h.mark_panel hw, he]
  by_cases hd : z ∈ baseDisk
  · rw [h.mark_disk hd, h.mark_disk (e.mp hd)] at he
    have he := h.inj (h.trim.extent.mark_core hz.1 hd)
      (h.trim.extent.mark_core hw.1 (e.mp hd)) he
    rw [← label_mark z, he, label_mark]
  have hr {z} (hn : z ∉ baseDisk) : 1 / 4 < radClock z :=
    (show (1 : ℝ) / 4 < 1 / 2 by rarith).trans (lt_of_not_ge hn)
  rw [l.mark_leg (hr hd), l.mark_leg (hr (e.not.mp hd))] at he
  exact h.σ_inj hz.2 hw.2 he

variable [SurfaceAPI] [Lor.PathTheory]

theorem past : Y.Below l.past l.σ u.Z :=
  h.under.below.map h.splice.left.toCopy h.splice.left.source

/-- The roof clock is nonpositive on the past piece near the seam,
since it is bounded by the unbent τ clock. -/
theorem roof_past [SpliceAPI] (hq : q ∈ core s.ann) :
    ∀ᶠ x in 𝓝 (l.b q), x ∈ l.past → roof (l.b.symm x) ≤ 0 := by
  by_cases hx : l.b q ∈ l.past
  · obtain ⟨w, hw, rfl⟩ := h.trim.extent.slice_label hq ((h.past_iff hq).mp hx)
    have hw' := h.under.mem hw
    rw [← h.σ_disk hw]
    have ht := ((tau_clock h.toWear hw).map h.splice.right.toCopy (h.source hq)
      (cd_cut 0 w).continuousAt).congr (h.σ_germ hw)
    have hp := past h
    obtain ⟨c, hc, hs⟩ := hp.clock _ hw'
    have sign := SpliceAPI.clock_sign hc ht (hp.cd _ hw') (hp.space _ hw')
      (h.ok.good.good _ (mem_univ _))
    filter_upwards [hs, sign] with x h1 h2 hx
    exact (roof_le_tau _).trans (h2.1.mp (h1 hx))
  filter_upwards [h.closed_past.isOpen_compl.mem_nhds hx] with x hn hx
  exact (hn hx).elim

theorem at_fold [SpliceAPI] (hz : z ∈ topics u s.ann) :
    l.mark z ∈ l.kernel s ∧
    CdAt (flat 3) Y.N 1 l.mark z ∧
    (Y.h.first (flat 3) l.mark z).PosDef ∧
    ∃ t, Y.Clock l.mark z t ∧ ∀ᶠ x in 𝓝 (l.mark z), x ∈ l.kernel s → t x ≤ 0 := by
  rcases le_or_gt (radClock z) (1 / 2) with hd | hd
  · have hq := h.trim.extent.mark_core hz.1 hd
    have hs := h.source hq
    have hi := iso h
    obtain ⟨hp, ht⟩ := mark_ok h.toWear hz.1 hd
    have hm := (cd_mark z).of_le (by decide : 1 ≤ (∞ : ℕ∞ω))
    have he := h.mark_germ hd
    refine ⟨Or.inr ((h.mark_panel hz).mpr hd),
      ((hi.cdAt_one hs).comp _ hm).congr_of_eventuallyEq he,
      ?_, roof ∘ l.b.symm, (ht.map h.splice.right.toCopy hs hm.continuousAt).congr he, ?_⟩
    · rw [Lor.first_congr (M := flat 3) (g := Y.h) (.refl ..) he, hi.first_comp hm hs]
      exact hp
    rw [h.mark_disk hd]
    filter_upwards [roof_past h hq] with x hx
    rintro (hp | ⟨p, hp, rfl⟩)
    · exact hx hp
    · rw [Function.comp_apply, l.b.left_inv (h.source hp)]
      exact h.trim.extent.roof_core hp
  have he := l.eventually_mark_leg (z := z) (by rarith [hd])
  have hp := past h
  obtain ⟨t, ht, hs⟩ := hp.clock _ hz.2
  refine ⟨Or.inl (he.eq_of_nhds.symm ▸ hp.maps hz.2),
    (hp.cd _ hz.2).congr_of_eventuallyEq he, ?_, t, ht.congr he, ?_⟩
  · rw [Lor.first_congr (M := flat 3) (g := Y.h) (.refl ..) he]
    exact hp.space _ hz.2
  rw [he.eq_of_nhds]
  filter_upwards [hs, h.closed_panel.isOpen_compl.mem_nhds
    ((h.σ_panel hz.2).not.mpr hd.not_ge)] with y hy hn hk
  exact hy (Or.resolve_right hk hn)

theorem below [SpliceAPI] : Y.Below (l.kernel s) l.mark (topics u s.ann) where
  maps _ hz := (at_fold h hz).1
  cd _ hz := (at_fold h hz).2.1
  space _ hz := (at_fold h hz).2.2.1
  clock _ hz := (at_fold h hz).2.2.2
  inj := injective h
  proper x _ S hx := by
    let A := baseDisk ∩ topics u s.ann
    let B := topics u s.ann ∩ {z | 1 / 2 ≤ radClock z}
    have he : EqOn l.mark l.σ B :=
      fun _ hz => l.mark_leg ((show (1 : ℝ) / 4 < 1 / 2 by rarith).trans_le hz.2)
    have hc := h.under.closed_topics h.trim
    have hb : IsClosed B := hc.inter (isClosed_le continuous_const continuous_radClock)
    have hp := (past h).subset (B := B) (fun _ hz => hz.1.2)
      (inter_subset_left.trans hb.closure_subset)
    have hs : l.mark '' (topics u s.ann ∩ S) ⊆ l.mark '' (A ∩ S) ∪ l.σ '' (B ∩ S) := by
      rintro _ ⟨z, ⟨hz, hs⟩, rfl⟩
      rcases le_total (radClock z) (1 / 2) with hd | hd
      · exact Or.inl ⟨_, ⟨⟨hd, hz⟩, hs⟩, rfl⟩
      exact Or.inr ⟨_, ⟨⟨hz, hd⟩, hs⟩, (he ⟨hz, hd⟩).symm⟩
    have hx := closure_mono hs hx
    rw [closure_union] at hx
    rcases hx with hx | hx
    · have hm : ContinuousOn l.mark A :=
        fun _ hz => (at_fold h hz.2).2.1.continuousAt.continuousWithinAt
      obtain ⟨z, hz, hm⟩ := compact_proper (compact_baseDisk.inter_right hc) hm hx
      exact ⟨z, hz.2, hm⟩
    · have hx' := closure_minimal (hp.maps.mono_left inter_subset_left).image_subset
        h.closed_past hx
      obtain ⟨z, hz, rfl, hs⟩ := hp.proper _ hx' S hx
      exact ⟨_, hz.1, he hz, hs⟩

end

/-! ## Tiles -/

section

variable {W : Set (V 4)} {F : V 4 → ℝ} {a : ℝ}

theorem lower_bound (cf : Continuous F) (hp : a < F q) :
    ∀ᶠ y in 𝓝 q, a ≤ F y :=
  (cf.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hy => hy.le

theorem upper_bound (cf : Continuous F) (hp : F q < a) :
    ∀ᶠ y in 𝓝 q, F y ≤ a :=
  (cf.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ hy => hy.le

variable [Lor.PathTheory] (h : BedOk Λ k gi ge s)
include h

theorem earlier (hq : q ∈ core s.ann) (ht : (fabric gi ge).TemporalAt F q) :
    ∀ᶠ y in (fabric gi ge).before q, y = q ∨ F y < F q := by
  obtain ⟨_, hu, hs, -⟩ := h.margin
  exact ht.before hu.good (hu.isOpen.mem_nhds (hs hq))

theorem later (hq : q ∈ core s.ann) (ht : (fabric gi ge).TemporalAt F q) :
    ∀ᶠ y in (fabric gi ge).after q, y = q ∨ F q < F y := by
  obtain ⟨_, hu, hs, -⟩ := h.margin
  exact ht.after hu.good (hu.isOpen.mem_nhds (hs hq))

theorem block_in (hq : q ∈ core s.ann)
    (ht : (fabric gi ge).TemporalAt F q) (e : F q = 0)
    (hn : ∀ y ∈ W, 0 ≤ F y) :
    ∀ᶠ y in (fabric gi ge).before q, y ∈ W → y = q :=
  (earlier h hq ht).mono fun _ ht hy => ht.resolve_right (not_lt.mpr (e.trans_le (hn _ hy)))

theorem block_out (hq : q ∈ core s.ann)
    (ht : (fabric gi ge).TemporalAt F q) (e : F q = 0)
    (hn : ∀ y ∈ W, F y ≤ 0) :
    ∀ᶠ y in (fabric gi ge).after q, y ∈ W → y = q :=
  (later h hq ht).mono fun _ ht hy => ht.resolve_right ((hn _ hy).trans_eq e.symm).not_gt

theorem earlier_bound (hq : q ∈ core s.ann)
    (cf : Continuous F) (hp : F q ≤ a)
    (ht : F q = a → (fabric gi ge).TemporalAt F q) :
    ∀ᶠ y in (fabric gi ge).before q, F y ≤ a := by
  rcases hp.eq_or_lt with e | e
  · exact (earlier h hq (ht e)).mono fun _ he =>
      he.elim (fun e => e.symm ▸ hp) (fun h => h.le.trans hp)
  · exact (upper_bound cf e).filter_mono Lor.before_le

theorem later_bound (hq : q ∈ core s.ann)
    (cf : Continuous F) (hp : a ≤ F q)
    (ht : F q = a → (fabric gi ge).TemporalAt F q) :
    ∀ᶠ y in (fabric gi ge).after q, a ≤ F y := by
  rcases hp.eq_or_lt with e | e
  · exact (later h hq (ht e.symm)).mono fun _ he =>
      he.elim (fun e => e.symm ▸ hp) (fun h => hp.trans h.le)
  · exact (lower_bound cf e).filter_mono Lor.after_le

theorem i_ok : bedI.Ok (fabric gi ge) := by
  refine Tile.Ok.of_fill (fun _ h => h.1) (fun _ h => h.1) ?_ ?_ ?_ ?_
  · rintro q ⟨hq, e⟩
    exact block_in h (i_core _ hq) (h.i hq) e fun _ h => h.1
  · rintro q ⟨hq, e⟩
    exact block_out h (i_core _ hq) (h.rim (i_core _ hq) e) e fun _ h => (i_iff.mp h).2
  · rintro q ⟨hq, hn⟩
    have hx := i_core s.ann hq
    have ht : 0 < tau q := hq.1.lt_of_ne fun e => hn ⟨hq, e.symm⟩
    filter_upwards [(lower_bound contDiff_tau.continuous ht).filter_mono Lor.before_le,
      earlier_bound h hx contDiff_radius.continuous (i_iff.mp hq).2 (h.rim hx)]
      with y ht hr using i_iff.mpr ⟨ht, hr⟩
  · rintro q ⟨hq, hn⟩
    have hr := (i_iff.mp hq).2.lt_of_ne fun e => hn ⟨hq, e⟩
    filter_upwards [later_bound h (i_core _ hq) contDiff_tau.continuous hq.1 (fun _ => h.i hq),
      (upper_bound contDiff_radius.continuous hr).filter_mono Lor.after_le]
      with y ht hr using i_iff.mpr ⟨ht, hr⟩

theorem b_ok : bedB.Ok (fabric gi ge) := by
  refine Tile.Ok.of_fill (fun _ h => h.1) (fun _ h => h.1) ?_ ?_ ?_ ?_
  · rintro q ⟨hq, e | e⟩
    · exact block_in h (bump_core _ hq) (h.tau_bump hq) e fun _ h => h.1
    · exact block_in h (bump_core _ hq) (h.time_bump hq) e fun _ h => h.2.1
  · rintro q ⟨hq, e⟩
    exact block_out h (bump_core _ hq) (h.roof_bump hq) e fun _ h => h.2.2.1
  · rintro q ⟨hq, hn⟩
    have ha := hq.1.lt_of_ne fun e => hn ⟨hq, .inl e.symm⟩
    have hb := hq.2.1.lt_of_ne fun e => hn ⟨hq, .inr e.symm⟩
    filter_upwards [(bump_local hq (.inl ⟨ha, hb⟩)).filter_mono Lor.before_le,
      (lower_bound contDiff_tau.continuous ha).filter_mono Lor.before_le,
      (lower_bound contDiff_time.continuous hb).filter_mono Lor.before_le,
      earlier_bound h (bump_core _ hq) contDiff_roof.continuous hq.2.2.1 (fun _ => h.roof_bump hq)]
      with y hh a b r using hh a b r
  · rintro q ⟨hq, hn⟩
    have hx := bump_core s.ann hq
    have hr := hq.2.2.1.lt_of_ne fun e => hn ⟨hq, e⟩
    filter_upwards [(bump_local hq (.inr hr)).filter_mono Lor.after_le,
      later_bound h hx contDiff_tau.continuous hq.1 (fun _ => h.tau_bump hq),
      later_bound h hx contDiff_time.continuous hq.2.1 (fun _ => h.time_bump hq),
      (upper_bound contDiff_roof.continuous hr).filter_mono Lor.after_le]
      with y hh a b r using hh a b r

theorem e_prev (hq : switch q ∈ s.ann) (hn : q ∉ (bedE s).entry) :
    ∀ᶠ y in (fabric gi ge).before q, time y ≤ 0 ∧ 0 ≤ radius y :=
  have hy := h.trim.extent.switch_bounds hq
  have hr := hy.2.lt_of_ne fun e => hn ⟨hq, e.symm⟩
  (earlier_bound h (core_of_switch hq) contDiff_time.continuous hy.1 (fun _ => h.e hq)).and
    ((lower_bound contDiff_radius.continuous hr).filter_mono Lor.before_le)

theorem e_ok : (bedE s).Ok (fabric gi ge) := by
  have ho (q) (hq : q ∈ (bedE s).D) : (bedE s).D ∈ 𝓝[(bedE s).W] q :=
    (continuous_switch.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => s.ann_subset h)) (h.trim.neigh_phys hq)
  refine ⟨fun _ h => s.phys_subset h, Subset.rfl, (fun _ h => h.1), (fun _ h => h.1),
    ho, ho, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨hq, e⟩
    exact block_in h (core_of_switch hq) (h.rim (core_of_switch hq) e) e
      fun _ hy => (h.trim.extent.switch_bounds hy).2
  · rintro q ⟨hq, e⟩
    exact block_out h (core_of_switch hq) (h.e hq) e fun _ hy =>
      (h.trim.extent.switch_bounds hy).1
  · rintro q ⟨hq, hn⟩
    filter_upwards [(h.trim.phys_local hq).filter_mono Lor.before_le,
      e_prev h (s.phys_subset hq) hn] with y hh p using s.phys_subset (hh p.1 p.2)
  · rintro q ⟨hq, hn⟩
    have hp := s.phys_subset hq
    have hx := core_of_switch hp
    have hy := h.trim.extent.switch_bounds hp
    have ht := hy.1.lt_of_ne fun e => hn ⟨hp, e⟩
    filter_upwards [(h.trim.phys_local hq).filter_mono Lor.after_le,
      (upper_bound contDiff_time.continuous ht).filter_mono Lor.after_le,
      later_bound h hx contDiff_radius.continuous hy.2 (h.rim hx)]
      with y hh ht hr using s.phys_subset (hh ht hr)

/-- On the full trim, include even the far radial face in the
past-germ containments, when it too has the outward orientation. -/
theorem e_full (hs : s = Trim.full) (hr : Geometry.Radial ge stop) :
    (bedE s).Full (fabric gi ge) := by
  subst s
  let F := fun p : V 4 => rad (sp p)
  have ht {q} (hq : switch q ∈ Trim.full.ann) (he : F (switch q) = stop) :
      (fabric gi ge).TemporalAt (F ∘ switch) q := by
    have hp : (Lor.ofSlice ge).TemporalAt F (switch q) := by
      refine temporalAt_iff.mpr ⟨(contDiffAt_rad (rad_pos_iff.mp
        (stop_pos.trans_eq he.symm))).comp _ contDiff_sp.contDiffAt, ?_⟩
      simp_rw [← grad_dot]
      exact hr _ he
    exact temporalAt_congr
      ((isoEmb_switch_symm _).pull_temporalAt (mem_univ q) hp)
      (h.agree_e hq).eq_of_nhds
  have cf : Continuous (F ∘ switch) :=
    continuous_rad.comp (continuous_sp.comp continuous_switch)
  refine ⟨fun _ hx => (hx.2 hx.1).elim, ?_, ?_⟩
  · rintro q ⟨hq, hn⟩
    have hp := Trim.full.ann_subset hq
    have hl : stop ≤ F (switch q) :=
      le_of_not_gt fun hh => hn ⟨hp, sub_neg.mpr hh⟩
    filter_upwards [later_bound h (core_of_switch hq) cf hl (ht hq)]
      with y hy hw using hy.not_gt (h.trim.phys_lt_stop hw)
  · rintro q ⟨hq, hn⟩
    have hu := (Trim.full.ann_subset hq).2.2
    filter_upwards [earlier_bound h (core_of_switch hq) cf hu (ht hq), e_prev h hq hn]
      with y hu p
    refine ⟨⟨p.1, ?_, hu⟩, sub_nonpos.mpr hu⟩
    rw [sp_switch]
    exact radClock_nonneg.mp p.2

end

theorem tiles [Lor.PathTheory] [Lor.LimitAPI] (h : l.Ok Λ k gi ge s) :
    l.Tiles ge s := by
  have hb := h.toBedOk
  have hi := (iso h).toLocalIso
  have si := (i_core _).trans h.source
  have sb := (bump_core _).trans h.source
  have se : (bedE s).W ⊆ l.b.source := fun _ hq => h.source (core_of_switch hq)
  have he := e_ok hb
  have ok : l.bTile.Ok Y.h := (b_ok hb).image hi sb
  have ht : Y.h.TemporalOn (tau ∘ l.b.symm) l.bTile.W := by
    rintro _ ⟨q, hq, rfl⟩
    apply hi.symm.pull_temporalAt (l.b.map_source (sb hq))
    rw [l.b.left_inv (sb hq)]
    exact h.tau_bump hq
  have sw := Tile.sweep_compact h.compact_b (h.ok.good.mono (subset_univ _)) ht
  refine ⟨(i_ok hb).image hi si, he.image hi se, ok, ?_, ?_,
    ok.reach (Tile.Ok.full_fill ok) sw.sweep h.closed_b h.ok.good, sw,
    fun hs hr => (e_full hb hs hr).image he hi se⟩
  · refine Tile.Reach.image ?_ si
    intro q hq
    obtain ⟨x, hx, e⟩ := i_reach hq
    have sub := connectedComponentIn_subset iCoords q
    exact ⟨x, ⟨sub hx, e⟩, _, sub, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hq, hx⟩
  · refine Tile.Reach.image ?_ (he.PW.trans se)
    intro q hq
    obtain ⟨x, hx, e⟩ := e_reach hq
    have sub := connectedComponentIn_subset (bedE s).P q
    exact ⟨x, ⟨he.PW (sub hx), e⟩, _, sub, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hq, hx⟩

/-! ## Final atlas -/

theorem phys (h : l.Ok Λ k gi ge s) :
    (fabric gi ge).IsoEmb Y.g k l.b.source l.b.target l.b := by
  have hi := h.splice.right.phys
  rw [bed_g] at hi
  exact hi

/-- In the panel chart the cone agrees, including through a
margin. So any bad set is confined to the blemishes. -/
theorem good_b [Lor.PathTheory] (h : l.Ok Λ k gi ge s)
    (hq : q ∈ core s.ann) (hn : q ∉ blemish ge s) :
    l.b q ∉ Y.bad l.b.symm (l.b '' core s.ann) := by
  obtain ⟨U, hu, hg⟩ := fine h.toBedOk hq hn
  have hs := h.source hq
  intro hbad
  apply hbad.2
  rw [l.b.left_inv hs]
  exact ⟨U ∩ l.b.source, ⟨hu, hs⟩,
    (hg.mono (hg.isOpen.inter l.b.open_source) inter_subset_left).congr
      (fun _ hy => (phys h).cone _ hy.2)⟩

section

variable {L : BaseLayout u Y}

theorem echarts (hc : IsChart Y.N ∞ L.ic) : IsChart Y.N ∞ L.ec :=
  ⟨fun x hx => ((cd_switch _).comp x (hc.cdAt hx.1)).cdWithinAt,
    fun x hx => ((hc.symm_cdAt hx.2).comp _ (cd_switch x)).cdWithinAt⟩

theorem switch_ic (hc : IsChart Y.N ∞ L.ic) (hp : p ∈ L.ec.target) :
    (Y.g.inChart L.ec).cone =ᶠ[𝓝 p] (switched (Y.g.inChart L.ic)).cone := by
  have hk : 1 ≤ (∞ : ℕ∞ω) := by decide
  filter_upwards [L.ec.open_target.mem_nhds hp] with p hp
  change (Y.g.cone _).pull (jac (flat 4) Y.N (L.ic.symm ∘ switch) p) = _
  have hq : switch p ∈ L.ic.target := hp.2
  rw [jac_comp (M := flat 4) p ((hc.of_le hk).symm_cdAt hq) (cd_switch.of_le hk p), Cone.pull_mul]
  rfl

/-- When the inverse agrees as a germ in the corrected panel chart,
so does the cone. -/
theorem germ_ic (h : L.toLower.Ok Λ k gi ge s)
    (dom : L.ic.source = L.b.target)
    (hq : q ∈ core s.ann) (he : L.ic ∘ L.b =ᶠ[𝓝 q] id) :
    (Y.g.inChart L.ic).cone =ᶠ[𝓝 q] (fabric gi ge).cone := by
  have hs := L.b.open_source.mem_nhds (h.source hq)
  have ee : L.ic.symm =ᶠ[𝓝 q] L.b := by
    filter_upwards [hs, he] with y hy e
    exact (congrArg L.ic.symm e.symm).trans (L.ic.left_inv (by rw [dom]; exact L.b.map_source hy))
  filter_upwards [hs, ee.eventuallyEq_nhds] with y hy e
  change (Y.g.cone (L.ic.symm y)).pull (jac (flat 4) Y.N L.ic.symm y) = _
  rw [jac_congr e, e.eq_of_nhds]
  exact (phys h).cone _ hy

/-- It suffices to correct a **single** chart, preserving the
germ on the regular part and obtaining pointwise metric match on
the whole core. -/
theorem finish [Lor.PathTheory] (h : L.toLower.Ok Λ k gi ge s)
    (reg : Reg Y.N ∞)
    (lift : ∀ x, 0 < Y.Ω x → Y.g.TrueSmooth x → x ∉ L.b '' blemish ge s →
      ∃ U, x ∈ U ∧ Y.g.Regular ∞ U)
    (wall : ∀ a, IsChart Y.N (k + 1) a → (Y.h.inChart a).Regular ∞ a.target →
      CdOn (flat 4) line ∞ (Y.Ω ∘ a.symm) a.target →
      Disjoint a.source (L.b '' blemish ge s) → IsChart Y.N ∞ a)
    (hc : IsChart Y.N ∞ L.ic)
    (dom : L.ic.source = L.b.target)
    (eq : LeftInvOn L.ic L.b (core s.ann))
    (germ : ∀ q ∈ core s.ann \ blemish ge s, L.ic ∘ L.b =ᶠ[𝓝 q] id)
    (point : EqOn (Y.g.inChart L.ic).cone (fabric gi ge).cone (core s.ann)) :
    L.Ok Λ k gi ge s := by
  have hs {q} (hq : q ∈ core s.ann) : L.b q ∈ L.ic.source :=
    dom.symm ▸ L.b.map_source (h.source hq)
  have ht {q} (hq : q ∈ core s.ann) : q ∈ L.ic.target :=
    eq hq ▸ L.ic.map_source (hs hq)
  have hu : s.ann ⊆ L.ec.target := fun _ hp => ⟨mem_univ _, ht (switch_core hp)⟩
  have inv {q} (hq : q ∈ core s.ann) : L.ic.symm q = L.b q :=
    (congrArg L.ic.symm (eq hq).symm).trans (L.ic.left_inv (hs hq))
  refine ⟨h, reg, lift, ?_, wall, dom, eq, germ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨hq, hn⟩
    refine lift _ (by rw [h.omega hq]; exact one_pos) ?_ ((h.fault_iff hq).not.mpr hn)
    obtain ⟨U, hu, hg⟩ := fine h.toBedOk hq hn
    have hk : 1 ≤ k := (by decide : (1 : ℕ∞ω) ≤ 30).trans h.ok.min
    exact ((phys h).trueSmooth_iff hk (h.source hq)).mpr (hg.trueSmooth hu)
  · exact ⟨fun _ hi => ht (i_core _ hi), image_congr (fun _ hi => inv (i_core _ hi)), hc,
      h.closed_i, closed_iCoords, fun _ hi => hi.2.trans rim_lt_stop.le⟩
  · refine ⟨hu, ?_, echarts hc, h.closed_e, h.trim.closed_ann,
      fun _ hp => (s.ann_subset hp).2.2⟩
    have e : switch '' s.ann = switch ⁻¹' s.ann := by
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        rwa [mem_preimage, switch_switch]
      · exact fun q hq => ⟨_, hq, switch_switch q⟩
    change _ = L.b '' (switch ⁻¹' s.ann)
    rw [← e, ← image_comp]
    exact image_congr fun _ hp => inv (switch_core hp)
  · intro q hi
    have hq := i_core s.ann hi
    have hr := (i_iff.mp hi).2.trans (by rarith : (0 : ℝ) ≤ 1 / 2)
    exact (germ_ic h dom hq (germ _ ⟨hq, not_blemish hr⟩)).trans (fabric_i hr)
  · intro p hp
    rw [(switch_ic hc (hu hp)).eq_of_nhds, ← (h.agree_switch hp).eq_of_nhds]
    exact switched_congr (point (switch_core hp))
  · rintro p ⟨hp, hf⟩
    have hq := switch_core hp
    refine (switch_ic hc (hu hp)).trans (EventuallyEq.trans ?_ (h.agree_switch hp))
    exact switched_congr_nhds (germ_ic h dom hq (germ _ ⟨hq, hf.not_blemish⟩))

end

theorem correct [Lor.PathTheory] [SpliceAPI] (h : l.Ok Λ k gi ge s) :
    ∃ (Z : Tab) (a : OpenPartialHomeomorph Y.N Z.N) (ic : OpenPartialHomeomorph Z.N (V 4)),
      Y.Patch Z k univ a ∧ a.target = univ ∧
      (BaseLayout.mk (l.copy a) ic).Ok Λ k gi ge s := by
  have hi := (phys h).toLocalIso
  have hc : IsChart Y.N (k + 1) l.b.symm := ⟨hi.symm.cd, hi.cd⟩
  have hp : l.b.symm.source ⊆ Y.Region univ :=
    fun _ hx => ⟨mem_univ _, by rw [h.omega_target hx]; exact one_pos⟩
  have hs : l.b '' core s.ann ⊆ l.b.symm.source :=
    image_subset_iff.mpr (fun _ hq => l.b.map_source (h.source hq))
  obtain ⟨Z, a, ic, hz, ha⟩ := SpliceAPI.correct h.ok hc hp h.closed_panel hs
  have ok : (l.copy a).Ok Λ k gi ge s :=
    ⟨h.toBedOk, h.under, hz, h.splice.trans ha.toPatch (subset_univ _)⟩
  have bad : a '' (Y.bad l.b.symm (l.b '' core s.ann)) ⊆
      (l.copy a).b '' blemish ge s := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hx.1
    exact ⟨q, by_contra (fun hn => good_b h hq hn hx), rfl⟩
  refine ⟨Z, a, ic, ha.toPatch, ha.target, finish ok ha.reg
    (fun _ hp ht hn => ha.smooth _ hp ht (fun hb => hn (bad hb)))
    ?_ ha.chart ?_ ?_ ?_ ?_⟩
  · exact fun _ hc hg ht hd => ha.chart_wall _ hc hg ht (hd.mono_right bad)
  · change ic.source = (l.b.trans a).target
    rw [ha.dom, OpenPartialHomeomorph.trans_target'', ha.source_eq, univ_inter]
    rfl
  · exact fun _ hq =>
      (ha.eq (mem_image_of_mem _ hq)).trans (l.b.left_inv (h.source hq))
  · rintro q ⟨hq, hn⟩
    have e := ha.germ _ ⟨mem_image_of_mem _ hq, good_b h hq hn⟩
    filter_upwards [(l.b.continuousAt (h.source hq)).eventually e,
      l.b.open_source.mem_nhds (h.source hq)] with y he hy
    exact he.trans (l.b.left_inv hy)
  · intro q hq
    have hx := mem_image_of_mem l.b hq
    have e := ha.cone (hc.of_le le_add_self) hx (hs hx)
    rw [l.b.left_inv (h.source hq)] at e
    exact e.trans (hi.cone _ (h.source hq))

/-! ## Exports -/

public theorem lowerAPI [Lor.PathTheory] [SpliceAPI] [Lor.PushAPI] [Lor.LimitAPI]
    [CurvatureAPI] [SurfaceAPI] [SecondAPI] :
    LowerAPI :=
  ⟨payload, smooth_top, lower, (fun h => below h), tiles, correct⟩

public theorem widePayload [LowerAPI]
    [BaseStation] [ECore] [Run] [FlatRun] [Chambers] [Rear] [Folds] [WideTrims]
    [FoldEvidence] : WidePayload := by
  obtain ⟨T, -, he, hf⟩ := FoldEvidence.tops
  constructor
  filter_upwards [hf] with n p k hk hl
  obtain ⟨h, -⟩ := p
  rw [FlatRun.zero] at h
  rw [he]
  exact (h.narrow hl h.trim Subset.rfl).payload hk (hl.trans (finite_order _))

open Merger
open scoped Assembly.Target Assembly.Merger

public theorem clearRear [BaseStation] [BaseOK] [Stride] [Run] [ECore] [StopCore]
    [IField] [EField] [BiSeries] [BiGauge] [EBase] [ESuccess] :
    @ClearRear Crease.rear := by
  let := Crease.rear
  constructor
  filter_upwards [through_sealed] with n h p hp
  have hs : stop ≤ ECore.through := le_add_of_nonneg_right EBase.clearance_pos.le
  exact (h p (hp.1.trans_lt EField.o_pos) ⟨hp.2.1, hp.2.2.trans hs⟩).mono fun _ hy => hy.1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.MakeLower.lowerAPI SmoothBranching.Glue.MakeLower.widePayload

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Glue.MakeLower.clearRear

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.MakeLower
