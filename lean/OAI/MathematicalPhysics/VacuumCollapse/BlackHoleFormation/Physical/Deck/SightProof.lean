module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Fly
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalGuard
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalReception
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI

/-!
# Visibility theorem

* Rim correspondence in the late cylinder
* Qualitative dichotomy for signals, from delay estimates
* Emitter and tip visibility
* Assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching

set_option autoImplicit false

/-!
## Rim correspondence

On the open cylinder after the seam, visibility is computed entirely
within the cylinder. Properness near infinity (including near the
deleted part) then gives the escape condition for late horizon fans.
-/

section
namespace Physical.Deck.Ok
open Set Filter Topology Kerr SmoothBranching.Lor

variable {S : Scene} {D : Deck S} {p : Place S.N} {f : News}
variable {x : S.N} {z : V 4} [API] [PathTheory] (h : D.Ok)
include h

private lemma ok (hx : x ∈ S.L) :
    D.c x ∈ D.cyl.ok D.cap ↔ x ∈ S.R \ S.E := by
  rw [Set.mem_sdiff, h.R_iff hx, h.E_iff hx]
  have hx' := h.halfL hx
  exact ⟨fun hz => ⟨⟨hz.2, hz.1.2.1⟩, hz.1.1.ne'⟩, fun hz =>
    ⟨⟨lt_of_le_of_ne hx'.1.1 (Ne.symm hz.2), hz.1.2, hx'.2⟩, hz.1.1⟩⟩

omit h [API] [PathTheory] in
private lemma half_ok (hz : z ∈ D.cyl.ok D.cap) : z ∈ D.half :=
  mem_half.mpr ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2⟩

private lemma in_R (hz : z ∈ D.cyl.ok D.cap) : D.c.symm z ∈ S.R \ S.E :=
  (h.ok (h.late (half_ok hz))).mp (by rwa [h.right (half_ok hz)])

lemma iso_rim [SkyAPI] (r : S.Restored p f) :
    D.phys.IsoEmb p.g 40 (D.cyl.ok D.cap) univ (p.e ∘ D.c.symm) := by
  obtain ⟨_, sub, _, _, hi⟩ := h.mg_iso r.iso
  refine hi.restrict ?_ (fun _ hz => sub ⟨⟨half_ok hz, hz.1.2.1⟩, hz.2⟩)
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hr := h.in_R hz
  have hl := h.late (half_ok hz)
  rw [← h.right (half_ok hz), ← D.c.map_nhds_eq (h.source hl), mem_map]
  filter_upwards [r.openR.mem_nhds hr.1, h.nhds_notE (S.LA hl) hr.2] with _ hy hn
  exact (h.ok ((h.RA hy).resolve_left hn)).mpr ⟨hy, hn⟩

variable (s : (D.sky p).Signal p.g univ)
include s

lemma seen_late (hx : x ∈ S.L) (hw : x ∈ S.W) :
    x ∈ (D.sky p).seen ↔ D.c x ∈ D.cyl.vis D.cap := by
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have hl := h.futureL (((hxy.causal s.continuous).mono h.DA).reverse) hx
    exact ⟨_, (h.scri_iff hl).mp ⟨S.LA hl, fun hw => hy.2 ⟨hy.1, hw⟩⟩,
      (h.D_iff hl).mp hy.1, (h.causalD_iff hx hl hy.1).mp (hxy.causal s.continuous)⟩
  · rintro ⟨Q, hq, hn, hc⟩
    have hh : Q ∈ D.half := ⟨hc.right_mem, hq.trans_lt wallX_pos⟩
    have hd := (h.D_symm hh).mpr hn
    have hxy := (h.causalD_iff hx (h.late hh) hd).mpr (by rwa [h.right hh])
    exact s.seen_of_causal ⟨hxy.left_mem, hw⟩
      ⟨hd, fun hp => ((h.scri_symm hh).mpr hq).2 hp.2⟩ hxy

variable [PushAPI]

lemma hor_late (hx : x ∈ S.L) (hn : x ∉ S.E) :
    x ∈ (D.sky p).hor ↔ D.c x ∈ D.cyl.rim D.cap := by
  by_cases hr : x ∈ S.R
  · have k : ∀ᶠ y in 𝓝 x, y ∈ (D.sky p).seen ↔ D.c y ∈ D.cyl.vis D.cap := by
      filter_upwards [s.regular.isOpen.mem_nhds hr, h.nhds_notE (S.LA hx) hn] with _ hy hm
      exact h.seen_late s ((h.RA hy).resolve_left hm) hy.2
    change x ∈ (D.sky p).P at hr
    rw [Bridge.hor, s.open_seen.frontier_eq, mem_inter_iff, and_iff_left hr,
      Optics.Cyl.rim, Set.mem_sdiff, Set.mem_sdiff, mem_inter_iff, and_iff_right ((h.ok hx).mpr ⟨hr, hn⟩),
      k.self_of_nhds, mem_closure_iff_frequently, mem_closure_iff_frequently,
      ← D.c.map_nhds_eq (h.source hx), frequently_map, frequently_congr k]
  · exact iff_of_false (fun hh => hr hh.2) fun hh => hr ((h.ok hx).mp hh.1.1).1

lemma rim : MapsTo (p.e ∘ D.c.symm) (D.cyl.rim D.cap) ((D.sky p).horizon univ) := by
  intro z hz
  have hr := h.in_R hz.1.1
  have hh := half_ok hz.1.1
  exact (s.map_horizon hr.1).mpr
    ((h.hor_late s (h.late hh) hr.2).mpr (by rwa [h.right hh]))

omit s [PushAPI] in
lemma escape_rim (prop : D.Proper p) :
    Fan.Escape D.cyl D.cap (p.e ∘ D.c.symm) := by
  intro Q hq hz K hk
  have hh : Q ∈ D.half := ⟨hq, hz.trans_lt wallX_pos⟩
  have hy := (h.scri_symm hh).mpr hz
  have he : ∀ᶠ z in 𝓝 (D.c.symm Q), ∀ m ∈ K, z ∈ S.R → p.e z ≠ m := by
    refine hk.eventually_forall_of_forall_eventually fun m _ => ?_
    obtain ⟨_, hu, hs⟩ := prop.separated m _ ⟨hy.1, fun hr => hy.2 hr.2⟩
    rw [nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually (eventually_nhdsWithin_iff.mp hs), tendsto_snd hu]
      with _ he hu'
    exact fun hr eq => he hr (eq.symm ▸ hu')
  exact ((D.c.symm.continuousAt (h.target hq)).eventually he).mono
    fun _ he' hr hm => he' _ hm (h.in_R hr.1.1).1 rfl

end Physical.Deck.Ok
end

/-!
## Course to Scri in late coordinates

Elementary consequences of red-shift delay and the position of
the edge. For qualitative visibility in the complete case only
the *sign* of the gap is needed.
-/

section
namespace Physical.Deck
open Set Filter Topology Kerr Optics SmoothBranching.Lor

variable {S : Scene}

/-- Input from late cylinder analysis. -/
structure Course (D : Deck S) (d : Backdrop) (b B C : ℝ) : Prop
    extends D.Ok where
  phase : d.Phase D.f b B C
  match_cyl : D.cyl = d.cyl
  nice : D.cyl.Good 6 100
  bound_height {t n} : 0 ≤ t → d.h (t,n) ∈ Ioo 0 0.5000001
  outside {P Q} : D.cyl.Causal P Q → 0 < d.h.gap Q → 0 < d.h.gap P
  access {P} : P ∈ D.cyl.dom → 0 < x P → 0 < d.h.gap P →
    ∃ T, ∀ Q ∈ D.cyl.dom, T ≤ Q 0 → D.cyl.Chron P Q

namespace Course

variable {D : Deck S} {d : Backdrop} {b B C : ℝ} (h : D.Course d b B C)
variable {p : Place S.N}
include h

lemma strict {P Q} (cpq : D.cyl.Causal P Q) (hx : x Q = 0) : 0 < d.h.gap P :=
  h.outside cpq (sub_pos.mpr (hx.trans_lt (h.bound_height cpq.right_mem.1).1))

lemma complete [SkyAPI] (hl : C ≤ b) :
    D.cut.Complete ∧ S.scri ⊆ S.D := h.last_complete (by
  rintro _ _ hx ⟨P, ⟨hp, he, hf⟩, hc⟩
  have gg := sub_pos.mp (h.strict hc hx)
  rw [he] at gg
  exact gg.not_ge ((h.phase.long hl _ (rad_ang (hp.2.2.trans_lt wallX_lt_two))).trans hf))

variable [API] [PathTheory]

/-- Positive maximum ⇒ finite last cut. -/
lemma base (hb : b < C) : Fan.Base D.cyl D.f := by
  refine ⟨⟨_, h.nice⟩, rfl, h.match_cyl.symm ▸ h.phase.edge, ?_⟩
  obtain ⟨m, hm, hf⟩ := h.phase.short hb
  have hv := h.edge.val _ hm
  have hm' := hv.2.trans wallX_lt_two
  have hh := h.edge_half hm
  obtain ⟨T, hT⟩ := h.access hh.1
    ((h.W_symm hh).mp (h.edge_W hm))
    (by rw [edgePt, d.h.gap_polar _ hm' hm]; exact sub_pos.mpr hf)
  have cp := (h.cap_symm hh).mp (h.edge_cap hm)
  intro s _ n hn
  let Q := D.cyl.face s (max 0 T) n
  have hx : x Q = 0 := Scri.x_toFace (rad_pos_iff.mp (hn.symm ▸ zero_lt_one))
  have hq : Q ∈ D.half := mem_half.mpr ⟨le_max_left _ _, hx.ge, hx.trans_lt wallX_pos⟩
  exact ⟨max 0 T, le_max_left 0 T, _, cp, (h.causal_symm hh hq).mp
    (((h.chron_symm hh hq).mpr (hT _ hq.1 (le_max_right _ _))).causal h.goodOn)⟩

lemma finite [SkyAPI] (hb : b < C) :
    ∃ l : sph 2 → ℝ, Continuous l ∧ ∀ θ, (D.sky p).last θ = l θ :=
  h.last_finite ((h.base hb).full 0 self_mem_Ici)

lemma pos_seen {y} (hy : y ∈ S.L) (hs : y ∈ (D.sky p).seen) :
    0 < d.h.gap (D.c y) := by
  obtain ⟨_, z, hz, hyz⟩ := hs
  have c := ((hyz.mono h.DA).causal h.goodOn)
  have hl := h.futureL c.reverse hy
  exact h.strict ((h.causal_iff hy hl).mp c) ((h.scri_iff hl).mp
    ⟨S.LA hl, fun hw => hz.2 ⟨hz.1, hw⟩⟩)

lemma away_of_seam
    (margin : ∃ r, r < wallX ∧ ∀ y ∈ S.G ∩ S.E0, x (D.c y) ≤ r) :
    D.Away (closure (D.sky p).seen ∩ S.R) := by
  obtain ⟨r, hr, hm⟩ := margin
  refine ⟨max r 0.5000001, max_lt hr (by norm_num [wallX]), ?_⟩
  rintro y ⟨⟨hy, hd⟩, hl⟩
  by_cases he : y ∈ S.E
  · exact (hm y ⟨⟨he, hl⟩, (S.D_early he).mp hd.1⟩).trans (le_max_left _ _)
  refine le_max_of_le_right (le_of_not_gt fun hn => ?_)
  obtain ⟨z, hz, hz', hx⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    ((eventually_mem_set.mpr (h.nhds_notE (S.LA hl) he)).and (((continuous_x.tendsto _).comp
      (D.c.continuousAt (h.source hl))).eventually (lt_mem_nhds hn)))).exists
  have zl := (h.RA hz.1).resolve_left hz'
  exact (sub_pos.mp (h.pos_seen zl hz)).not_ge
    ((h.bound_height (h.halfL zl).1.1).2.trans hx).le

variable [PushAPI] [SkyAPI] (s : (D.sky p).Signal p.g univ)
include s

omit [API] in
lemma seam {y} (he : y ∈ S.E) (hs : y ∈ (D.sky p).seen) :
    ∃ z ∈ S.G ∩ (D.sky p).seen, S.h.Causal S.D y z := by
  obtain ⟨_, w, hw, hyw⟩ := hs
  rw [← s.frame.image] at hw
  obtain ⟨⟨u, θ⟩, hu, rfl⟩ := hw
  -- Step to a later point on the generator so it belongs to strict L.
  have hm : (max 0 u, θ) ∈ (D.sky p).dom := by
    rcases le_total 0 u with hn | hn
    · rw [max_eq_right hn]; exact hu
    · rw [max_eq_left hn]; exact h.zero_lt_last θ
  obtain ⟨v, hv, hvd⟩ := Bondi.higher hm
  obtain ⟨hvp, huv⟩ := max_lt_iff.mp hv
  have hy : S.h.Chron S.D y (D.e (v, θ)) :=
    s.outflow.pushUp.left hyw (s.frame.causal s.collar huv.le hvd)
  have hl := h.e_late (p := (v, θ)) hvp.le
  have hn : D.e (v, θ) ∉ S.E := by
    rw [h.E_iff hl, h.time_chart hvp.le]
    exact ((h.zero θ).ge.trans_lt ((D.tau θ).strictMono hvp)).ne'
  obtain ⟨γ, c, m, rfl, eq⟩ := hy
  obtain ⟨t, ht, ht'⟩ := h.hitsG zero_le_one c.continuousOn (m.mono_right h.DA) he
    (eq.symm ▸ hl)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun k => hn (by rw [← eq, ← k]; exact ht'.1)
  have hc := c.chron_of_lt m ht1 (Icc_subset_Icc ht.1 le_rfl)
  rw [eq] at hc
  refine ⟨_, ⟨ht', s.seen_of_chron hc (s.frame.mem hvd)⟩, ?_⟩
  rcases ht.1.eq_or_lt with hk|hk
  · rw [← hk]; exact .refl (m (left_mem_Icc.mpr zero_le_one))
  exact (c.chron_of_lt m hk (Icc_subset_Icc le_rfl ht.2)).causal s.continuous

omit s [PushAPI] in
private lemma access_e (hbc : C ≤ b) {y}
    (hl : y ∈ S.L) (hw : y ∈ S.W) (hg : 0 < d.h.gap (D.c y)) :
    ∀ᶠ u in atTop, ∀ θ, S.h.Chron S.D y (D.e (u, θ)) := by
  obtain ⟨T, hT⟩ := h.access (h.halfL hl).1 ((h.W_iff hl).mp hw) hg
  filter_upwards [eventually_ge_atTop (0:ℝ), h.eventually_time T] with u hu ht θ
  have el := h.e_late (p := (u, θ)) hu
  exact (h.chronD_iff hl el ((h.complete hbc).2 (h.e_scri _))).mpr
    (hT _ (h.halfL el).1 (by rw [h.time_chart hu]; exact ht θ))

omit [PushAPI] in
lemma seen_gap (hbc : C ≤ b) (y) (hy : y ∈ S.L ∩ S.W) :
    y ∈ (D.sky p).seen ↔ 0 < d.h.gap (D.c y) := by
  refine ⟨h.pos_seen hy.1, fun hg => ?_⟩
  obtain ⟨u, hu⟩ := (h.access_e hbc hy.1 hy.2 hg).exists
  obtain ⟨θ⟩ := (inferInstance : Nonempty (sph 2))
  exact s.seen_of_chron (hu θ)
    (s.frame.mem ((h.mem_cut _).mpr ((h.complete hbc).2 (h.e_scri _))))

lemma full (hbc : C ≤ b) : (D.sky p).Full := by
  refine ⟨(h.complete hbc).1, ?_⟩
  rintro _ ⟨y, hs, rfl⟩
  obtain ⟨z, hl, hz, hyz⟩ : ∃ z ∈ S.L, z ∈ (D.sky p).seen ∧ S.h.Causal S.D y z := by
    rcases h.RA hs.1 with he | hl
    · obtain ⟨_, hy, c⟩ := h.seam s he hs
      exact ⟨_, hy.1.2, hy.2, c⟩
    · exact ⟨_, hl, hs, .refl hs.1.1⟩
  filter_upwards [h.access_e hbc hl hz.1.2 (h.pos_seen hl hz)] with u hu θ
  exact ⟨(h.mem_cut _).mpr (hu θ).right_mem, y, hs.1, rfl,
    s.outflow.pushUp.right hyz (hu θ)⟩

end Course
end Physical.Deck
end

/-!
## Exposure of the singularity

Suppose an interior point can signal chronologically to the whole
deleted seam edge (we formulate it in terms of access to CH on
the seam). Then:

* At contact move just off the edge to a positive-gap seam point,
  hence into visibility.
* In the finite-last-cut regime, the predecessor on the seam of a
  point of the last cut can be taken on CH. Thus one can signal to
  each generator a little before the last cut.

Apply this both to emitters and to general causal curves escaping
through the tip (the latter needed to account for horizon rays).
-/

section
namespace Physical.Deck.Course
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology Kerr Optics SmoothBranching.Lor

variable {S : Scene} {D : Deck S} {d : Backdrop} {b B C : ℝ}
variable [PathTheory] [PushAPI] (h : D.Course d b B C)
include h

/-- Variant of `Shape.reaches_frontier` for late deleted points. -/
private lemma seam_predecessor {y} (hy : y ∈ S.L)
    (hc : y ∈ closure S.D) (hn : y ∉ S.D) :
    ∃ z ∈ S.CH ∩ S.G, S.h.Causal S.A z y := by
  obtain ⟨z, hz, c⟩ := not_not.mp ((h.D_late hy).not.mp hn)
  refine ⟨z, ⟨⟨⟨mem_closure_iff_frequently.mpr ?_, hz.1.1⟩, hz.2⟩, hz.1⟩, c.mono S.LA⟩
  refine (h.outflow.frequent (S.LA hz.1.2)).mono fun w cw => ?_
  have wy := h.outflow.pushUp.left cw (c.mono S.LA)
  obtain ⟨_, hd, ch⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right wy))).exists
  exact (S.D_early (h.pastE (cw.causal h.goodOn) hz.1.1)).mp
    (h.pastD ((ch (h.DA hd)).causal h.goodOn) hd)

variable [API] [SkyAPI]

omit [API] in
private lemma finite_path {y}
    (reach : ∀ z ∈ S.CH ∩ S.G, S.h.Chron S.A y z)
    (θ : sph 2) (u : ℝ) (hu : D.last θ = u) :
    ∃ v, S.h.Chron S.D y (D.e (v, θ)) := by
  have hl : D.e (u, θ) ∈ S.L :=
    h.e_late (WithTop.coe_le_coe.mp (hu ▸ (h.zero_lt_last θ).le))
  have iff (t : ℝ) : D.e (t, θ) ∈ S.D ↔ t < u :=
    (h.mem_cut _).symm.trans (show (↑t < D.last θ) ↔ t < u by rw [hu, WithTop.coe_lt_coe])
  have ht : Tendsto (fun t => D.e (t, θ)) (𝓝[<] u) (𝓝 (D.e (u, θ))) :=
    (h.emb.continuous.tendsto _).comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have hd : ∀ᶠ t in 𝓝[<] u, D.e (t, θ) ∈ S.D :=
    eventually_mem_nhdsWithin.mono fun _ => (iff _).mpr
  obtain ⟨z, hz, c⟩ := h.seam_predecessor hl (mem_closure_of_tendsto ht hd)
    (fun k => lt_irrefl u ((iff u).mp k))
  have cy := h.outflow.pushUp.left (reach z hz) c
  obtain ⟨t, td, ty⟩ := (hd.and (ht.eventually
    (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right cy)))).exists
  exact ⟨t, h.pastD.chron h.goodOn (ty (h.DA td)) td⟩

variable {p : Place S.N} (s : (D.sky p).Signal p.g univ)
include s

private lemma contact (hc : b = C) {y}
    (reach : ∀ z ∈ S.CH ∩ S.G, S.h.Chron S.A y z) :
    y ∈ (D.sky p).seen := by
  obtain ⟨n, hn, he⟩ := h.phase.contact hc
  have hz := h.edge_cap hn
  have zv := h.edge.val _ hn
  have c := reach (D.edgeAt n)
    ⟨⟨⟨closure_mono inter_subset_right (h.edge_closure hn), hz.1.1⟩, hz.2⟩, hz.1⟩
  let Z (r : ℝ) := polar 0 r n
  have ht : Tendsto (fun r => D.c.symm (Z r)) (𝓝[<] (D.f n)) (𝓝 (D.edgeAt n)) :=
    (D.c.symm.continuousAt (h.target_half (h.edge_half hn))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds ((show Continuous Z from
        continuous_const.tx ((continuous_const.sub continuous_id).smul continuous_const)).tendsto _))
  obtain ⟨r, hr, cr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zv.1)).and
    (ht.eventually (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right c)))).exists
  have rw' := hr.2.trans zv.2
  have rt := rw'.trans wallX_lt_two
  have hx : x (Z r) = r := x_polar _ rt hn
  have hh := mem_half (D := D) |>.mpr
    (show 0 ≤ Z r 0 ∧ 0 ≤ x (Z r) ∧ x (Z r) < wallX from
      ⟨le_refl (0:ℝ), hr.1.le.trans hx.ge, hx.trans_lt rw'⟩)
  have k := h.seen_gap s hc.ge (D.c.symm (Z r))
    ⟨h.late hh, (h.W_symm hh).mpr (hr.1.trans_le hx.ge)⟩
  rw [h.right hh] at k
  have hg : 0 < d.h.gap (Z r) := by
    rw [show Z r = polar 0 r n from rfl, d.h.gap_polar _ rt hn, (he n hn).mpr rfl]
    exact sub_pos.mpr hr.2
  have hs := k.mpr hg
  exact s.past_seen (h.pastD.causal ((cr (h.RA hs.1)).causal h.goodOn) hs.1.1) hs

private lemma reaches (hb : b ≤ C) {y} (hr : y ∈ S.R)
    (reach : ∀ z ∈ S.CH ∩ S.G, S.h.Chron S.A y z) (θ : sph 2) :
    ∃ u, (D.sky p).sends (p.e y) (u, θ) := by
  rcases hb.eq_or_lt with hc | hlt
  · have hy := h.contact s hc reach
    obtain ⟨u, hu⟩ := ((h.full s hc.ge).2 _ ((s.map_visible hr).mpr hy)).exists
    exact ⟨u, s.sends (hu θ)⟩
  · obtain ⟨l, _, hl⟩ := h.finite (p := p) hlt
    obtain ⟨v, cv⟩ := h.finite_path reach _ _ (hl θ)
    exact ⟨v, s.sends ⟨(h.mem_cut _).mpr cv.right_mem, y, hr, rfl, cv⟩⟩

variable (m : S.Morning)
include m

lemma exposed (hb : b ≤ C) (i) (t) (ht : t ∈ S.I i) (x)
    (hc : p.g.Causal univ x (p.e (S.emit i t))) :
    x ∈ (D.sky p).visible ∧ ∀ θ, ∃ u, (D.sky p).first x θ u := by
  have k (θ : sph 2) : ∃ u, (D.sky p).first x θ u := by
    obtain ⟨_, hh⟩ := h.reaches s hb (h.emit_R _ ht) (fun _ hz => m.reaches _ _ ht _ hz.1) θ
    exact s.exists_first (s.prior hc hh)
  obtain ⟨θ⟩ := (inferInstance : Nonempty (sph 2))
  obtain ⟨_, hf⟩ := k θ
  exact ⟨s.visible_iff.mpr ⟨_, hf.1⟩, k⟩

lemma tip (hb : b ≤ C) (q) (hq : S.IsTip q) (_ : q 0 ∈ S.R) :
    q 0 ∈ (D.sky p).seen := by
  obtain ⟨θ⟩ := (inferInstance : Nonempty (sph 2))
  obtain ⟨_, ht, hd, hr⟩ := ((eventually_ge_atTop (0:ℝ)).and (m.tip_reaches _ hq)).exists
  obtain ⟨_, hh⟩ := h.reaches s hb (S.dawnR hd) hr θ
  exact s.past_seen ((hq.1.causal le_rfl ht).mono S.E0D)
    ((s.map_visible (S.dawnR hd)).mp (s.visible_iff.mpr ⟨_, hh⟩))

end Physical.Deck.Course
end

/-! ## Assembly -/

section
namespace Physical.Deck
open Set Filter Kerr SmoothBranching.Lor

variable {S : Scene} {D : Deck S} {p : Place S.N} {f : News} {d : Backdrop} {b B C : ℝ}

private lemma sep (h : D.Ok) (pr : D.Proper p) : (D.sky p).Separated univ :=
  fun _ _ _ hy => pr.separated _ _ ⟨h.DA hy.1, hy.2⟩

variable [SkyAPI]

private lemma extra (h : D.Ok) (pr : D.Proper p)
    (account : (D.sky p).Account S.scri) :
    (D.sky p).Extra univ S.A (S.A ∩ S.W) := by
  have eq : S.A \ (S.A ∩ S.W) = S.scri := sdiff_self_inter ..
  refine ⟨h.full_sound, inter_subset_inter_left _ h.DA,
    fun _ _ _ hy => pr.separated _ _ ⟨hy.1.1, hy.2⟩, ?_, eq.symm ▸ account⟩
  rw [eq]
  intro y hy
  exact closure_mono (sdiff_subset_sdiff_right (closure_mono S.RD))
    (h.beyond ⟨hy.1, fun hd => hy.2 ⟨hd, fun hr => hy.1.2 hr.2⟩⟩)

variable [API] [ArrivalsAPI] [GeoAPI] [NormalAPI]
variable [PathTheory] [PushAPI] [KAPI] [LimitAPI]

private lemma sight (h : D.Course d b B C) (r : S.Restored p f)
    (em : Emission S.g S.R S.a S.γ) (pr : D.Proper p) :
    D.Sight p d b C := by
  have aw := h.away_of_seam (p := p) h.seam_bound
  have s : (D.sky p).Signal p.g univ := {
    collar := h.sound.toGood
    reg := h.sound.reg
    iso := r.iso.of_le (by decide)
    past := r.past
    frame := h.cut_frame
    spacetime := r.regularM.of_le (by decide)
    gh := r.ghD
    reception := .of_sound h.sound r.outD.pushUp
    closure_visible := by
      obtain ⟨_, hr, hm⟩ := aw
      exact inter_subset_left.trans (pr.closed _ (Bridge.seen_subset (a := (D.sky p).toBridge))
        ⟨_, hr, fun _ hy => hm _ ⟨⟨subset_closure hy.1, hy.1.1⟩, hy.2⟩⟩)
  }
  obtain ⟨_, k⟩ := GuardConstruction.make h.toOk r pr s
  exact {
    signal := s
    separated := sep h.toOk pr
    shield := k.shield s
    full := h.full s
    extra := extra h.toOk pr
    finite := h.finite
    away := aw
    compact := fun _ ht => k.compact_horizon s ht.cauchy
    black := fun _ ht => k.black s ht.cauchy
    seen_gap := h.seen_gap s
    seen_late := h.seen_late s
    hor_late := h.hor_late s
    rim := h.rim s
    iso := h.iso_rim r
    escape := h.escape_rim pr
    base := h.base
    tip := h.tip s r.toMorning
    exposed := h.exposed s r.toMorning
    approach := fun i => s.approach h.sound (em.emits i)
    seam := h.seam s
  }

public theorem sightAPI [HorizonAPI] [Backdrop.DelayAPI] [Backdrop.ScriAPI] : SightAPI where
  sight := by
    obtain ⟨_, hd⟩ := Backdrop.DelayAPI.delay
    obtain ⟨_, _, hh⟩ := Backdrop.eventually_horizon
    refine ⟨_, Backdrop.spinning_le (hd.and (hh.and Backdrop.ScriAPI.regular)), ?_⟩
    rintro S D p d b B C f ⟨delay, height, nice, _⟩ hm phase ok
    have e : D.cyl = d.cyl := congrArg stage hm
    refine sight (B := B) {
      toOk := ok
      phase := phase
      match_cyl := e
      nice := e.symm ▸ nice
      bound_height := fun ht =>
        let hr := height.range (lt_of_lt_of_le (by norm_num) ht)
        ⟨lt_trans (by norm_num) hr.1, hr.2⟩
      outside := by
        rw [e]
        exact fun cpq hq => lt_of_not_ge fun hp =>
          hq.not_ge ((delay.inside cpq hp).trans
            (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hp))
      access := by rw [e]; exact fun hp => delay.access hp
    }

end Physical.Deck
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Deck.sightAPI
end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
