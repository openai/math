module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-! Late-region causal comparison and compactness. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
section
namespace Physical.Deck
open SmoothBranching
open Set Filter Topology Kerr Optics SmoothBranching.Lor
open scoped Matrix.Norms.Elementwise
variable {S : Scene} {D : Deck S} {z w : V 4} {p q : S.N}

/-! ## Cap and edge compactness -/

lemma closed_cyl (D : Deck S) : IsClosed D.cyl.dom :=
  (isClosed_Ici.preimage (continuous_apply _)).inter (isClosed_Icc.preimage continuous_x)

lemma compact_cyl (D : Deck S) (T : ℝ) : IsCompact {z ∈ D.cyl.dom | z 0 ≤ T} := by
  have hs : IsClosed {z ∈ D.cyl.dom | z 0 ≤ T} :=
    D.closed_cyl.inter (isClosed_Iic.preimage (continuous_apply _))
  have hc := ((isCompact_Icc (a := 0) (b := T)).prod (isCompact_rad_le 2)).image
    (txCLE 3).continuous
  refine hc.of_isClosed_subset hs (fun z hz => ⟨(z 0, sp z), ?_, tx_sp z⟩)
  exact ⟨⟨hz.1.1, hz.2⟩, sub_nonneg.mp hz.1.2.1⟩

lemma compact_base (D : Deck S) : IsCompact {z ∈ D.cyl.dom | z 0 = 0} :=
  (D.compact_cyl 0).of_isClosed_subset
    (D.closed_cyl.inter (isClosed_eq (continuous_apply _) continuous_const))
    fun _ hz => ⟨hz.1, hz.2.le⟩

lemma x_lt (hz : z ∈ D.cyl.dom) : x z < 2 :=
  hz.2.2.trans_lt wallX_lt_two

namespace Late
variable (h : D.Late)
include h

lemma cont_f : ContinuousOn (D.f ∘ ang) {z ∈ D.cyl.dom | z 0 = 0} :=
  fun _ hz => (h.edge.smooth _ (rad_ang (x_lt hz.1))).continuousAt.comp_continuousWithinAt
    (differentiableAt_ang (x_lt hz.1)).continuousAt.continuousWithinAt

lemma compact_cap : IsCompact D.cap := by
  have e : D.cap = {z | (z ∈ D.cyl.dom ∧ z 0 = 0) ∧ D.f (ang z) ≤ x z} :=
    ext fun _ => and_assoc.symm
  rw [e]
  exact D.compact_base.of_isClosed_subset
    (D.compact_base.isClosed.isClosed_le h.cont_f continuous_x.continuousOn) (fun _ hz => hz.1)

lemma dense {n : V 3} (hn : rad n = 1) :
    D.edgeAt n ∈ closure (S.G ∩ S.E0) := by
  -- radial approach
  let p := fun r => polar 0 r n
  have cp : Continuous p :=
    (contDiff_polar (k := 0) contDiff_const contDiff_id contDiff_const).continuous
  have ht : p (D.f n) ∈ D.c.target := h.target_half (h.edge_half hn)
  have cc : ContinuousAt (D.c.symm ∘ p) (D.f n) :=
    (D.c.continuousAt_symm ht).comp cp.continuousAt
  have hv := h.edge.val _ hn
  have hm : D.f n ∈ closure (Ioo 0 (D.f n)) :=
    closure_Ioo hv.1.ne ▸ right_mem_Icc.mpr hv.1.le
  refine closure_mono (image_subset_iff.mpr ?_) (mem_closure_image (f := D.c.symm ∘ p) (x := D.f n) cc hm)
  intro r hr
  have hrw := hr.2.trans hv.2
  have hx := hrw.trans wallX_lt_two
  have hp : p r ∈ D.half := by
    rw [mem_half, show x (p r) = _ from x_polar _ hx hn]
    exact ⟨le_rfl, hr.1.le, hrw⟩
  have hg := (h.G_symm hp).mpr rfl
  refine ⟨hg, (h.E0_iff hg).mpr ?_⟩
  rw [h.right hp, show x (p r) = _ from x_polar _ hx hn, show ang (p r) = _ from ang_polar _ hx hn]
  exact hr.2

lemma seam :
    closure (S.G ∩ S.E0) = S.G ∩ S.E0 ∪ D.edgeAt '' {n | rad n = 1} ∧
    IsCompact (closure (S.G ∩ S.E0)) := by
  let K := {z | (z ∈ D.cyl.dom ∧ z 0 = 0) ∧ x z ≤ D.f (ang z)}
  have kc : IsCompact K :=
    D.compact_base.of_isClosed_subset
      (D.compact_base.isClosed.isClosed_le continuous_x.continuousOn h.cont_f) (fun _ hz => hz.1)
  have im := kc.image_of_continuousOn
    (D.c.continuousOn_symm.mono (fun _ hz => h.target hz.1.1))
  have sub : closure (S.G ∩ S.E0) ⊆ D.c.symm '' K := by
    refine closure_minimal ?_ im.isClosed
    rintro p ⟨hp, he⟩
    exact ⟨_, ⟨⟨(h.halfL hp.2).1, (h.E_iff hp.2).mp hp.1⟩, ((h.E0_iff hp).mp he).le⟩,
      h.left hp.2⟩
  refine ⟨(sub.trans ?_).antisymm (union_subset subset_closure
    (image_subset_iff.mpr (fun _ hn => h.dense hn))), im.of_isClosed_subset isClosed_closure sub⟩
  rintro _ ⟨z, ⟨⟨hz, ht⟩, hx⟩, rfl⟩
  have hn := rad_ang (x_lt hz)
  have hw := hx.trans_lt (h.edge.val _ hn).2
  rcases hx.lt_or_eq with hl | he
  · have hg := (h.G_symm ⟨hz, hw⟩).mpr ht
    exact .inl ⟨hg, (h.E0_iff hg).mpr (by rwa [h.right ⟨hz, hw⟩])⟩
  · right
    exact ⟨_, hn, by rw [edgeAt, edgePt, ← he, ← ht, polar_repr]⟩

/-! ## The cylinder -/

lemma sliced : ∀ z ∈ D.cyl.dom, Sliced (D.m z) :=
  fun _ hz => (h.ambient hz).2.self_of_nhds

lemma good : D.cyl.lor.GoodOn D.cyl.dom :=
  goodOn_ofSlice h.sliced (fun _ hz => (h.ambient hz).1.continuousAt.continuousWithinAt)

lemma time : D.cyl.lor.TemporalOn (fun z : V 4 => z 0) D.cyl.dom :=
  temporalOn_ofSlice h.sliced

lemma wall (hz : z ∈ D.cyl.dom) (he : x z = wallX) :
    D.cyl.lor.TemporalAt x z := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_x (x_lt hz)), ?_⟩
  rw [jac_eq_fderiv]
  exact h.edge.out _ hz he

lemma past [PathTheory] : D.cyl.lor.PastSet D.cyl.dom D.half := by
  intro _ _ hw
  refine hw.of_local (fun a b => b ∈ D.half → a ∈ D.half) (fun hab hbc hc => hab (hbc hc)) ?_
  intro z hz
  rcases hz.2.2.lt_or_eq with hl | he
  · exact ⟨_, continuous_x.continuousAt (gt_mem_nhds hl),
      fun _ _ hab _ => ⟨hab.left_mem.1, hab.left_mem.2⟩⟩
  · exact ⟨_, eventually_nhdsWithin_iff.mp ((h.wall hz he).eventually h.good hz),
      fun _ _ hab hb => ⟨hab.left_mem.1,
        lt_of_le_of_lt (hab.temporal_le (fun _ ha => ha.2 ha.1)) hb.2⟩⟩

lemma compact_past [PathTheory] [LimitAPI] {K : Set (V 4)} (hK : IsCompact K) (s : K ⊆ D.cyl.dom) :
    IsCompact (D.cyl.lor.past D.cyl.dom K) := by
  rw [← reverse_future]
  refine h.good.reverse.isCompact_future_of_no_ray D.closed_cyl.isLocallyClosed hK s ?_
  intro f hf _
  have ev := hf.escapes (h.time.stronglyCausal h.good).reverse
    (D.compact_cyl (f 0 0)) (fun _ hz => hz.1)
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop (0 : ℝ)).and ev).exists
  exact hn ⟨hf.mapsTo ht, (hf.causal le_rfl ht).of_reverse.temporal_le h.time⟩

lemma gh [PathTheory] [LimitAPI] : D.cyl.lor.GH D.cyl.dom :=
  (h.time.stronglyCausal h.good).gh_of_precompact h.good
    (fun _ hK s => ⟨_, h.compact_past hK s, past_subset, inter_subset_right⟩)

/-! ## Chart isometries -/

lemma iso_aux {g : Lor S.N} {m : Lor (flat 4)} {A : Set (V 4)} {B : Set S.N}
    (s : A ⊆ D.c.target)
    (k : ∀ z ∈ A, ∀ᶠ w in 𝓝 z, D.c.symm w ∈ B ∧ m.cone w = (g.inChart D.c).cone w) :
    ∃ U, A ⊆ U ∧ U ⊆ D.c.target ∧ m.IsoEmb g 40 U B D.c.symm := by
  let T := {w | D.c.symm w ∈ B ∧ m.cone w = (g.inChart D.c).cone w}
  refine ⟨D.c.target ∩ interior T,
    fun _ hz => ⟨s hz, mem_interior_iff_mem_nhds.mpr (k _ hz)⟩, inter_subset_left, ?_⟩
  exact ((g.isoEmb_chart_symm h.chart).mono (D.c.open_target.inter isOpen_interior)
    inter_subset_left (fun _ ha => (interior_subset ha.2).1)).congr_cone
    (fun _ ha => (interior_subset ha.2).2) (fun _ _ => rfl)

lemma unphys :
    ∃ U, D.cyl.dom ⊆ U ∧ U ⊆ D.c.target ∧ D.cyl.lor.IsoEmb S.h 40 U univ D.c.symm :=
  h.iso_aux h.target fun z hz => (h.metric z hz).mono fun _ he => ⟨trivial, he.symm⟩

lemma forward :
    ∃ V U, S.L ⊆ V ∧ S.h.IsoEmb D.cyl.lor 40 V U D.c := by
  obtain ⟨U, s, t, i⟩ := h.unphys
  have j := i.inverse (s := D.c) (fun _ hz => D.c.right_inv (t hz))
  exact ⟨D.c.symm '' U, _, fun _ hp => ⟨_, s (h.halfL hp).1, h.left hp⟩, j⟩

lemma time_L [PathTheory] : S.h.TemporalOn (fun p => D.c p 0) S.L := by
  obtain ⟨_, _, s, i⟩ := h.forward
  exact fun _ hp => i.pull_temporalAt (s hp) (h.time _ (h.halfL hp).1)

end Late
namespace Ok
variable (h : D.Ok)
include h

lemma physical :
    ∃ U, {z ∈ D.half | 0 < x z} ⊆ U ∧ U ⊆ D.c.target ∧
      D.phys.IsoEmb S.g 40 U (S.A ∩ S.W) D.c.symm := by
  refine h.iso_aux (fun _ hz => h.target hz.1.1) ?_
  rintro z ⟨hz, hx⟩
  have hs : D.c.symm z ∈ S.A ∩ S.W := ⟨S.LA (h.late hz), (h.W_symm hz).mpr hx⟩
  filter_upwards [D.c.continuousAt_symm (h.target hz.1) (h.regular.isOpen.mem_nhds hs),
    continuous_x.continuousAt (lt_mem_nhds hx),
    h.metric _ hz.1, h.omega _ hz.1] with w hw hwx me om
  change D.c.symm w ∈ S.A ∩ S.W at hw
  change 0 < x w at hwx
  change S.Ω (D.c.symm w) = _ at om
  refine ⟨hw, ?_⟩
  -- Compare conformally in the chart.
  have hf : S.h.cone (D.c.symm w) =
      (S.g.cone (D.c.symm w)).scale ((x w / D.R) ^ 2) := by
    rw [← om]
    exact Cone.ext (h.conformal _ hw) (congrFun h.same.time _)
  have e : Cone.ofSlice (D.m w) =
      ((S.g.inChart D.c).cone w).scale ((x w / D.R) ^ 2) := by
    change D.cyl.lor.cone w = _
    rw [← me]
    change (S.h.cone (D.c.symm w)).pull _ = _
    rw [hf, Cone.pull_scale]
    rfl
  change (Cone.ofSlice ((x w)⁻¹ ^ 2 • D.m w)).scale (D.R ^ 2) = _
  have h1 : (D.R ^ 2 * (x w)⁻¹ ^ 2) * ((x w / D.R) ^ 2) = 1 := by
    have := h.R_pos
    field_simp
  rw [Cone.ofSlice_smul (by positivity), Cone.scale_scale, e, Cone.scale_scale, h1, Cone.scale_one]

/-! ## Causal comparison and consequences in L -/

variable [PathTheory]

lemma causal_compare (hp : p ∈ S.L) (hq : q ∈ S.L) :
    S.h.Causal S.A p q ↔ D.cyl.Causal (D.c p) (D.c q) := by
  constructor <;> intro hc
  · obtain ⟨_, _, s, i⟩ := h.forward
    exact i.map_causal' s (fun _ ha => (h.halfL ha).1) (h.causalL hc hp)
  · obtain ⟨_, s, _, i⟩ := h.unphys
    rw [← h.left hp, ← h.left hq]
    exact i.map_causal' (U' := D.half) (fun _ ha => s ha.1) (fun _ ha => S.LA (h.late ha))
      (h.past.causal hc (h.halfL hq))

lemma chron_compare (hp : p ∈ S.L) (hq : q ∈ S.L) :
    S.h.Chron S.A p q ↔ D.cyl.Chron (D.c p) (D.c q) := by
  constructor <;> intro hc
  · obtain ⟨_, _, s, i⟩ := h.forward
    exact i.map_chron' s (fun _ ha => (h.halfL ha).1) (h.chronL hc hp)
  · obtain ⟨_, s, _, i⟩ := h.unphys
    rw [← h.left hp, ← h.left hq]
    exact i.map_chron' (U' := D.half) (fun _ ha => s ha.1) (fun _ ha => S.LA (h.late ha))
      (h.past.chron h.good hc (h.halfL hq))

variable [LimitAPI]

lemma cap_closed (hp : p ∈ S.L) (hc : p ∈ closure (S.h.future S.L S.cap)) :
    p ∈ S.h.future S.L S.cap := by
  -- Compute in the wall-inclusive cylinder, where the *whole* cap is compact.
  have sub : D.c '' (S.h.future S.L S.cap) ⊆ D.cyl.future D.cap := by
    rintro _ ⟨_, ⟨q, hq, hqa⟩, rfl⟩
    exact ⟨_, (h.cap_iff hq.1.2).mp hq,
      (h.causal_compare hq.1.2 hqa.right_mem).mp (hqa.mono S.LA)⟩
  obtain ⟨z, hz, hzp⟩ := h.gh.relClosed_future h.compact_cap (fun _ ha => ha.1)
    ⟨(h.halfL hp).1, closure_mono sub (mem_closure_image (D.c.continuousAt (h.source hp)) hc)⟩
  have hw := h.past hzp (h.halfL hp)
  refine ⟨_, (h.cap_symm hw).mpr hz, h.causalL ?_ (h.late hw)⟩
  rwa [h.causal_compare (h.late hw) hp, h.right hw]

lemma past_bound {K : Set S.N} (hK : IsCompact K) (s : K ⊆ S.L) :
    ∃ C, IsCompact C ∧ C ⊆ S.L ∧ S.h.past S.L K ⊆ C := by
  have im := hK.image_of_continuousOn (D.c.continuousOn.mono (fun _ ha => h.source (s ha)))
  let P := D.cyl.lor.past D.cyl.dom (D.c '' K)
  have t : D.c '' K ⊆ D.half := image_subset_iff.mpr fun _ ha => h.halfL (s ha)
  have pc : IsCompact P := h.compact_past im (fun _ ha => (t ha).1)
  have sub : P ⊆ D.half := by
    rintro _ ⟨_, ha, hc⟩
    exact h.past hc (t ha)
  refine ⟨D.c.symm '' P, pc.image_of_continuousOn
    (D.c.continuousOn_symm.mono (sub.trans h.target_half)),
    image_subset_iff.mpr (fun _ ha => h.late (sub ha)), ?_⟩
  rintro _ ⟨a, ha, hc⟩
  exact ⟨_, ⟨D.c a, mem_image_of_mem _ ha,
    (h.causal_compare hc.left_mem (s ha)).mp (hc.mono S.LA)⟩, h.left hc.left_mem⟩

lemma gh_L : S.h.GH S.L := by
  have g := h.goodOn.mono S.LA
  refine (h.time_L.stronglyCausal g).gh_of_precompact g (fun _ hK s => ?_)
  obtain ⟨C, c, t, sub⟩ := h.past_bound hK s
  exact ⟨C, c, t, inter_subset_right.trans sub⟩

lemma no_ray (f) : ¬ S.h.reverse.Ray S.L f := by
  intro hf
  obtain ⟨_, c, t, sub⟩ := h.past_bound isCompact_singleton
    (singleton_subset_iff.mpr hf.zero_mem)
  have ev := hf.escapes h.gh_L.strong.reverse c t
  obtain ⟨u, hu, hn⟩ := ((eventually_ge_atTop (0 : ℝ)).and ev).exists
  exact hn (sub ⟨_, rfl, (hf.causal le_rfl hu).of_reverse⟩)

end Ok

public theorem provider [PathTheory] [LimitAPI] : API where
  gh_late h := h.gh_L
  retain h := ⟨h.toShape, (fun _ ha => h.cap_closed ha.2 ha.1), h.no_ray⟩
  past_half h := h.past
  causal_iff h := h.causal_compare
  chron_iff h := h.chron_compare
  temporal h := h.time_L
  iso h := h.unphys
  iso_phys h := h.physical
  edge_closure h := h.dense
  closure_G h := h.seam.1
  compact_G h := h.seam.2

end Physical.Deck
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Deck.provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
