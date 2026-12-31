module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.SkyTestFoundation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve.Stage

/-!
# Visible accounts for every stage; exterior preservation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open SmoothBranching

/-!
## Compact barriers transfer; event horizon completeness and area

Envelop a compact set of interest by all its shadows, along with a margin
around B. This controls even limits of rays, via closure of smaller domains.

-/

section
namespace Joint.Preserve.Stage
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus
variable {X Y : Mission} {k : Kit X} (s : Stage k Y)
variable [PathTheory] [LimitAPI]

private lemma envelope (k : Kit X) {K} (hk : IsCompact K) (h : K ⊆ X.U) :
    ∃ L, IsCompact L ∧ k.B ⊆ interior L ∧ X.domain Lᶜ ⊆ exterior X.toRegion K := by
  obtain ⟨L, c, u⟩ := exists_compact_superset (k.compact.union (k.x.compact_shadows hk h))
  refine ⟨L, c, subset_union_left.trans u, fun x hx => ⟨hx.1, ?_⟩⟩
  have d {y} (hy : y ∈ K) : ¬(X.shadow x ∩ X.shadow y).Nonempty :=
    fun ⟨_, px, py⟩ => hx.2 px (interior_subset (u (.inr (mem_iUnion₂.mpr ⟨_, hy, py⟩))))
  rintro (⟨_, hy, c⟩|⟨_, hy, c⟩)
  · exact d hy (k.x.shadow_overlap c)
  · exact d hy (by rw [inter_comm]; exact k.x.shadow_overlap c)

private lemma ray_after {p} (r : k.a.h.Ray k.P p) :
    ∀ᶠ t in atTop, p t ∈ X.after := by
  rw [← k.good.same.ray] at r
  have ca := k.good.iso.map_causalOn (r.mapsTo.mono_right k.trim.subset) r.causalOn
  rw [k.c.id_map] at ca
  have r' : X.g.Ray k.P p := ⟨ca, r.mapsTo, r.future⟩
  have g : X.g.GoodOn k.P := k.x.toGoodOn.mono Mission.domain_sub
  have c : X.g.Cauchy k.P _ := k.x.cauchy_domain
  have e := r'.escapes (c.gh g k.open_P).strong
    (c.isCompact_future_inter_past g k.open_P isCompact_singleton
      (singleton_subset_iff.mpr r'.zero_mem))
    (inter_subset_left.trans future_subset)
  filter_upwards [e, eventually_ge_atTop 0] with t n ht
  rcases c.past_or_future g k.open_P (r'.mapsTo ht) with h|⟨_, m, ca⟩
  · exact (n ⟨⟨_, rfl, r'.causal le_rfl ht⟩, h⟩).elim
  · exact ⟨_, image_subset_range _ _ m, ca.mono Mission.domain_sub⟩

variable [PushAPI]

private lemma shield : s.sky.ExternalShield Y.g Y.U s.R := by
  obtain ⟨K, h, hk, _, sh⟩ := k.c.shield
  obtain ⟨L, c, m, ext⟩ := envelope k hk h
  refine ⟨Y.σ '' L, image_subset_iff.mpr (fun _ _ => s.y.mem _),
    c.image s.y.embedding.continuous, ?_, ?_⟩
  · rw [s.image, s.eq_Q]
    rintro y ⟨hy, ny⟩
    exact future_mono (image_mono (m.trans interior_subset))
      (of_not_not (fun n => ny ⟨hy, n⟩))
  intro p r avoid
  change k.a.h.Ray k.P p at r
  have late : ∀ᶠ t in atTop, p t ∈ X.domain Lᶜ := by
    filter_upwards [ray_after r, eventually_ge_atTop 0] with t a ht
    have v := r.mapsTo ht
    have ay := (s.f_after v).mpr a
    exact (s.f_domain v _).mp ⟨Mission.after_sub ay, fun z hz l =>
      avoid t ht ⟨_, mem_image_of_mem _ l, (s.y.shadow_after ay).mp hz⟩⟩
  have ra : k.a.h.Ray k.a.P p := by
    refine ⟨r.causalOn, r.mapsTo.mono_right k.trim.subset, ?_⟩
    intro x hx t
    apply r.future x _ t
    exact k.self.margin m
      ⟨isClosed_closure.mem_of_tendsto t (late.mono (fun _ h => subset_closure h)), k.mem.mp hx⟩
  obtain ⟨a, n⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and late)
  have ha := (n a le_rfl).1
  rw [k.c.id_map] at sh
  obtain ⟨y, hy, t⟩ := sh _ (ra.shift ha) (fun _ ht f =>
    (ext (n _ (le_add_of_nonneg_left ht)).2).2 (.inr f))
  exact ⟨y, k.trim.scri.symm.subset hy, by rwa [← map_add_atTop_eq a, tendsto_map'_iff]⟩

variable [ArrivalsAPI] [GeoAPI] [NormalAPI]

lemma total [Attachment.TotalAPI] : s.sky.Total Y.g Y.U := by
  obtain ⟨_, p⟩ := s.protection
  exact Attachment.TotalAPI.total (s.y.toRegular.of_le (by decide)) s.y.gh s.tail s.signal
    s.separated s.polished.toSound s.shield (k.trim.extra k.signal k.c.extra p)

lemma capture : ∃ L, IsCompact L ∧ Y.domain Lᶜ ⊆ s.vis := by
  obtain ⟨K, h, hk, e⟩ := k.c.capture
  obtain ⟨L, c, m, ext⟩ := envelope k hk h
  refine ⟨L, c, fun y hy => ?_⟩
  have q : y ∈ s.Q := Mission.domain_mono (compl_subset_compl.mpr (m.trans interior_subset)) hy
  have v := s.link.right.iso.mapsTo q
  have w := s.link.inverse.2 q
  have b := (s.f_domain v Lᶜ).mp (by rwa [w])
  exact w ▸ (s.map_vis v).mpr (e (ext b))

lemma compact : IsCompact (Y.σ ⁻¹' (Y.U \ s.vis)) := by
  have eq : Y.σ ⁻¹' (Y.U \ s.vis) = (Y.σ ⁻¹' s.vis)ᶜ :=
    Set.ext fun _ => and_iff_right (s.y.mem _)
  rw [eq]
  obtain ⟨_, c, sub⟩ := s.capture
  exact c.of_isClosed_subset (s.open_vis.preimage s.y.embedding.continuous).isClosed_compl
    (fun p n => of_not_not fun b => n (sub (s.y.domain_mark.mpr b)))

lemma generators [GeneratorsAPI] : Generators Y.g Y.U s.eh := by
  have g := s.y.toGoodOn
  refine GeneratorsAPI.all s.y s.sub s.open_vis s.past_vis ?_ ?_
  · exact fun _ h => (s.later h).imp fun _ hz => ⟨hz.1, hz.2.causal g⟩
  rintro y ⟨a, hy⟩
  have q := s.horizon_after ⟨hy, a⟩
  change y ∈ s.eh at hy
  obtain ⟨x, m, rfl⟩ : y ∈ s.f '' k.P := s.image.symm.subset q
  have ax := (s.f_after m).mp a
  obtain ⟨p, rfl, l, life, maps⟩ := k.c.generators x ((s.map_eh m).mp hy)
  have stays : MapsTo (X.g.pos X.U p) (Ici 0) k.P := by
    intro t ht
    have c := k.regular.causal_pos l.1 (life self_mem_Ici) (life ht) ht
    rw [pos_zero] at c
    obtain ⟨_, z, zx⟩ := ax
    exact k.horizon_after ⟨maps ht, _, z, zx.trans c⟩
  have live {t} (ht : t ∈ Ici 0) : X.g.Lives k.P p t :=
    Lives.restrict (life ht) k.regular (stays.mono_left (by
      rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
  have i0 := s.iso.toLocalIso.of_le (k' := 1) (by decide)
  have i : X.g.LocalIso Y.g 1 k.P Y.U s.f :=
    { i0 with mapsTo := i0.mapsTo.mono_right Mission.domain_sub }
  have r := k.regular.mono k.open_P Mission.domain_sub
  have r' := s.y.toRegular.of_le (k' := 2) (by decide)
  refine ⟨_, rfl, l.map i m, fun _ ht => i.lives r r' (live ht), ?_⟩
  intro t ht
  rw [← i.map_pos r r' (live ht), ← (live ht).pos_mono k.regular Mission.domain_sub]
  exact (s.map_eh (stays ht)).mpr (maps ht)

open Physical

lemma grows [Fan.ExpandsAPI] : Area.MiddleLower Y.g Y.U s.eh := by
  have i : X.g.LocalIso Y.g ∞ k.P Y.U s.f :=
    { s.iso.toLocalIso with mapsTo := s.iso.mapsTo.mono_right Mission.domain_sub }
  let D := X.g.chronFuture X.U X.slice ∩ k.a.hor
  have a : D ⊆ X.after := fun _ ⟨⟨_, z, c⟩, _⟩ => ⟨_, z, c.causal k.x.toGoodOn⟩
  have u : D ⊆ k.P := fun _ h => k.horizon_after ⟨h.2, a h⟩
  have m : MapsTo s.f D s.eh := fun _ h => (s.map_eh (u h)).mpr h.2
  refine Fan.ExpandsAPI.large (Fan.ExpandsAPI.transfer k.c.expands k.x.toGoodOn
    k.x.isOpen k.x.cauchy i u (s.iso.injOn.mono u) m ?_) s.y.toGoodOn s.y.isOpen
  intro K h hk
  -- bound inverse via compact intersection with narrower domain
  let C := closure (Y.domain k.wideᶜ)
  have q : K ∩ C ⊆ s.Q := fun _ hy =>
    s.margin (k.sub.trans k.open_wide.interior_eq.symm.subset) ⟨hy.2, h hy.1⟩
  have cl : IsClosed C := isClosed_closure
  refine ⟨_, image_subset_iff.mpr (fun _ hy => (s.link.right.iso.mapsTo (q hy)).1),
    (hk.inter_right cl).image_of_continuousOn (s.link.right.iso.cd.continuousOn.mono q), ?_⟩
  rintro x ⟨hx, hf⟩
  exact ⟨s.f x, ⟨hf, subset_closure (s.closure_far (frontier_subset_closure (m hx).1)
    ((s.f_after (u hx)).mpr (a hx)))⟩, s.link.inverse.1 (u hx)⟩

lemma horizonW [GeneratorsAPI] : Area.HorizonW Y.g Y.U s.eh where
  subset := inter_subset_right
  closed := fun _ h => ⟨closure_minimal inter_subset_left isClosed_frontier h.1, h.2⟩
  achronal x hx y hy c := by
    have g := s.y.toGoodOn
    obtain ⟨_, v, t⟩ :=
      ((mem_closure_iff_frequently.mp (frontier_subset_closure hy.1)).and_eventually
        (c.eventually_right g s.y.isOpen)).exists
    exact (s.open_vis.frontier_eq.subset hx.1).2 (s.past_vis (t.causal g) v)
  more x hx := by
    obtain ⟨p, rfl, ⟨ca, _, ne⟩, l, m⟩ := s.generators x hx
    have r := s.y.toRegular.of_le (k' := 2) (by decide)
    have z := l self_mem_Ici
    obtain ⟨t, u, _, h, d⟩ := r.exists_pos_ne ne z (l (mem_Ici.mpr zero_le_one)) zero_lt_one
    rw [← pos_zero Y.g Y.U p]
    exact ⟨_, m u.le, d, r.causal_pos ca z h u.le⟩
  compact S c := by
    obtain ⟨L, hL, e⟩ := s.capture
    have g := s.y.toGoodOn
    have cl := hL.image s.y.embedding.continuous
    have m : Y.σ '' L ⊆ Y.U := image_subset_iff.mpr (fun _ _ => s.y.mem _)
    have k := (c.cauchy.isCompact_past_inter g s.y.isOpen cl m).union
      (c.cauchy.isCompact_future_inter g s.y.isOpen cl m)
    rw [← union_inter_distrib_right] at k
    rw [← Kit.region] at e
    refine Eq.mp (congrArg IsCompact (Subset.antisymm ?_ ?_))
      (k.inter_right (isClosed_frontier (s := s.vis)))
    · exact fun x h => ⟨h.1.2, h.2, c.cauchy.subset h.1.2⟩
    · exact fun x h => ⟨⟨of_not_not (fun n => (s.open_vis.frontier_eq.subset h.2.1).2
          (e ⟨h.2.2, n⟩)), h.1⟩, h.2.1⟩

end Joint.Preserve.Stage
end

/-!
## Continue the emitters back to the slice
-/

section
namespace Joint.Preserve
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

section
variable {N : Mfd 4} {g : Lor N} {u v : ℝ} {d : Bool} {γ δ : ℝ → Tangent N}

private lemma collapse (c : g.JacobiCollapse d u γ) (hu : u < 0)
    (eq : γ =ᶠ[𝓝[<] 0] δ) : g.JacobiCollapse d v δ := by
  intro b _ hb k hk J fields orth
  obtain ⟨a, ha, ea⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp eq
  have nb : max u (max a b) < 0 := max_lt hu (max_lt ha hb)
  have s : Ioo (max u (max a b)) 0 ⊆ Ioo b 0 := Ioo_subset_Ioo_left (by simp)
  have E : EqOn γ δ (Ioo (max u (max a b)) 0) :=
    fun _ ht => ea (Ioo_subset_Ioo_left (by simp) ht)
  refine (c _ (le_max_left ..) nb k hk J ?_ ?_).congr' (eq.mono ?_)
  · intro i
    obtain ⟨D, F, o, m, t, g, r⟩ := fields i
    refine ⟨D, F, o, ?_, t, g, fun e he => ⟨(r e he).1, ?_⟩⟩
    · intro x hx; rw [E hx]; exact m x (s hx)
    · intro x hx; rw [E hx]; exact (r e he).2 x (s hx)
  · intro i x hx; rw [E hx]; exact orth i x (s hx)
  · intro x hx; rw [hx]

variable [PathTheory] [LimitAPI] [GeoAPI] {U Z S : Set N}

private lemma extend (c : g.Cauchy U S) (r : g.Regular 2 U)
    (e : g.IsEmitter Z false d u γ)
    (tail : ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∈ g.future U S) :
    ∃ v δ, g.IsEmitter U false d v δ ∧ γ =ᶠ[𝓝[<] 0] δ ∧
      ∃ t ∈ Ioo v 0, (δ t).base ∈ S := by
  obtain ⟨a, ha, t⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (tail.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT e.neg)))
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr (show a < 0 from ha)
  have segment := e.geo.mono (show Ioo a 0 ⊆ Ioo u 0 from fun _ h => (t h).2)
  have maps : MapsTo (fun t => (γ t).base) (Ioo a 0) U :=
    fun _ h => future_subset (t h).1
  have live {z} (hz : z ∈ Ioo a 0) : g.Lives U (γ s) (-s + z) :=
    (sub_eq_neg_add z s) ▸ segment.lives maps (ordConnected_Ioo.uIcc_subset hs hz)
  obtain ⟨fs, es⟩ := t hs
  have ca := e.causal s es
  have ne := e.ne s es
  obtain ⟨l, le, ll, m⟩ := c.exists_pos_mem_of_future r fs ca ne
  obtain ⟨b, lt, lb⟩ := (eventually_mem_nhdsWithin (s := Iio l) |>.and
    (mem_nhdsWithin_of_mem_nhds ((r.isOpen_life _).eventually_mem ll))).exists
  have lt₁ := add_lt_add_right (show b < l from lt) s
  have lt₂ := add_neg_of_neg_of_nonpos hs.2 le
  have survives {z} (hz : z ∈ Ioo (s + b) 0) : g.Lives U (γ s) (-s + z) := by
    obtain ⟨t, ma, n⟩ := exists_between (max_lt (show a < 0 from ha) hz.2)
    obtain ⟨at', zt⟩ := max_lt_iff.mp ma
    exact (g.life_ordConnected _ _).out lb (live ⟨at', n⟩)
      ⟨(le_neg_add_iff_add_le.mpr hz.1.le), by gcongr⟩
  let δ z := g.flow U (γ s) (-s + z)
  have eq : γ =ᶠ[𝓝[<] 0] δ := (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).mono fun z hz =>
    show _ = g.flow U (γ s) (-s + z) from
      (sub_eq_neg_add z s) ▸ (segment.flow_sub r maps (ordConnected_Ioo.uIcc_subset hs hz)).symm
  refine ⟨_, δ, ?_, eq, s + l, ⟨lt₁, lt₂⟩, ?_⟩
  · exact {
      neg := lt₁.trans lt₂
      geo := (r.geoOn_flow _).shift (-s) (fun _ => survives)
      mem := fun _ hz => (survives hz).pos_mem
      causal := fun _ hz => (survives hz).isCausal r ca
      ne := fun _ hz => (survives hz).flow_vec_ne_zero r ne
      norm := fun _ hz => (GeoAPI.normSq_flow (survives hz) r).trans (e.norm s es)
      jacobi := collapse e.jacobi e.neg eq
      k_fast := fun B => ((e.k_fast B).and_eventually eq).mono fun _ h => h.2 ▸ h.1
      winds := by simp
    }
  · simpa [δ, pos] using m

lemma launch (c : g.Cauchy U S) (r : g.Regular 2 U)
    {s γ} (e : Emission g Z s γ)
    (tail : ∀ d, ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ d t).base ∈ g.future U S) :
    ∃ v δ, Emission g U v δ ∧ (∀ d, γ d =ᶠ[𝓝[<] 0] δ d) ∧
      ∀ d, ∃ t ∈ Ioo (v d) 0, (δ d t).base ∈ S := by
  choose v δ h eq sl using fun d => extend c r (e.emits d) (tail d)
  exact ⟨v, δ, ⟨h,
    fun d K => ((e.high d K).and_eventually (eq d)).mono fun _ y => y.2 ▸ y.1,
    fun d K => ((e.low d K).and_eventually (eq d)).mono fun _ y => y.2 ▸ y.1⟩,
    eq, sl⟩
end

variable {X Y : Mission}

namespace Kit
variable (k : Kit X) (d : Bool)

lemma escapes : X.g.ConEscape k.P
    (map (fun t => (k.γ d t).base) (𝓝[<] (0 : ℝ))) := by
  rw [P, ← region]
  exact k.c.escape d _ (image_subset_iff.mpr k.sub)
    (k.compact.image k.x.embedding.continuous)

variable [PathTheory] [LimitAPI]

private lemma avoids {K} (hk : IsCompact K) (s : K ⊆ k.a.D) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), (k.γ d t).base ∉ K := by
  obtain ⟨V, hv, r⟩ := k.good.reg
  have e : X.g.ConEmb k.a.h k.P V id := by
    have p := (isoEmb_id X.g k.x.isOpen k.x.reg).conEmb
    have q := p.rescale (h' := k.a.h) (fun x hx =>
      ⟨_, pow_pos (k.good.pos _ (k.mem.mpr hx)) 2, by
        rw [← k.c.equal hx]
        exact Cone.ext (k.good.conformal _ (k.mem.mpr hx)) (congrFun k.good.same.time.symm x)⟩)
    exact q.mono k.open_P Mission.domain_sub
      (fun _ hx => hv (k.good.subset (k.mem.mpr hx.1)))
  by_contra! hf
  obtain ⟨x, hx, c⟩ := hk.exists_clusterPt_of_frequently
    (l := map (fun t => (k.γ d t).base) _) (frequently_map.mpr hf)
  have dis := k.escapes d e r.isOpen r.toGoodOn x (hv (s hx))
  rw [map_id] at dis
  exact c.neBot.ne dis.symm.eq_bot

omit [LimitAPI] in
private lemma arc {t u} (ht : t ∈ Ioo (k.s d) 0) (hu : u ∈ Ioo (k.s d) 0) (le : t ≤ u) :
    X.g.Causal X.U (k.γ d t).base (k.γ d u).base :=
  let e := k.c.emission.emits d
  (e.geo.causalOn e.causal).causal_of_le (fun _ => e.mem _) le (ordConnected_Ioo.out ht hu)

omit [LimitAPI] in
private lemma origin :
    ∃ x ∈ X.U, ∀ᶠ t in 𝓝[<] (0 : ℝ), X.g.Causal X.U x (k.γ d t).base := by
  have e := k.c.emission.emits d
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr e.neg
  exact ⟨_, e.mem _ hu,
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hu.2)).mono fun _ ht =>
    k.arc d hu ⟨hu.1.trans ht.1, ht.2⟩ ht.1.le⟩

private lemma post : ∀ᶠ t in 𝓝[<] (0 : ℝ), (k.γ d t).base ∈ X.after := by
  obtain ⟨x, hx, n⟩ := k.origin d
  have a := k.avoids d
    (k.x.cauchy.isCompact_future_inter_past k.x.toGoodOn k.x.isOpen
      isCompact_singleton (singleton_subset_iff.mpr hx))
    (fun _ hy => k.good.subset (k.mem.mpr (future_subset hy.1)))
  exact (a.and n).mono fun _ ⟨o, c⟩ =>
    (k.x.either c.right_mem).resolve_right (fun b => o ⟨⟨_, rfl, c⟩, b⟩)

open SmoothBranching.Cau.Plus
variable [PushAPI]

lemma approach {K} (s : K ⊆ k.a.dom) (hk : IsCompact K) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ u, k.a.sends (k.γ d t).base (u, p.2) → p.1 < u := by
  obtain ⟨x, hx, n⟩ := k.origin d
  have px := k.mem.mpr hx
  have a := k.avoids d
    (k.c.gh.diamond isCompact_singleton (singleton_subset_iff.mpr (k.good.subset px))
      (hk.image_of_continuousOn (fun _ hp => (k.c.frame.continuousAt (s hp)).continuousWithinAt))
      (image_subset_iff.mpr (fun _ hp => (k.c.frame.mem (s hp)).1)))
    (inter_subset_left.trans future_subset)
  filter_upwards [a, n] with t out c p hp u sent
  obtain ⟨_, y, py, eq, cy⟩ := sent
  rw [k.c.id_map, id_eq] at eq
  subst y
  by_contra! le
  have z := k.c.frame.causal k.good.collar le (s hp)
  have m := k.good.map_causal px py
  rw [k.c.id_map] at m
  exact out ⟨⟨_, rfl, m.mp c⟩, _, mem_image_of_mem _ hp, cy.trans z⟩

end Kit

structure Launch {X : Mission} (k : Kit X) where
  start : Bool → ℝ
  γ : Bool → ℝ → Tangent X.M
  time : Bool → ℝ
  valid : Emission X.g k.P start γ
  eq : ∀ d, k.γ d =ᶠ[𝓝[<] 0] γ d
  crossing : ∀ d, time d ∈ Ioo (start d) 0 ∧ (γ d (time d)).base ∈ X.slice

open SmoothBranching.Cau.Plus

lemma Kit.ready [PathTheory] [LimitAPI] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI]
    (k : Kit X) : Nonempty (Launch k) := by
  have tail d : ∀ᶠ t in 𝓝[<] (0 : ℝ), (k.γ d t).base ∈ X.g.future k.P (X.σ '' k.Bᶜ) := by
    filter_upwards [k.post d, Ioo_mem_nhdsLT (k.c.emission.emits d).neg] with t a ht
    obtain ⟨u, ⟨v, hv⟩, hu⟩ := ((k.c.access d (Classical.ofNonempty)).and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2))).exists
    have seen := k.signal.visible_iff.mpr
      ⟨_, k.signal.prior (k.arc d ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1.le) hv⟩
    rw [k.visible] at seen
    have m := k.wide_P (k.far seen a)
    obtain ⟨_, ⟨p, rfl⟩, c⟩ := a
    have hp := m.2 (Or.inl c)
    exact ⟨_, mem_image_of_mem _ hp,
      (Mission.domain_causal (k.x.domain_mark.mpr hp) m).mpr c⟩
  obtain ⟨v, δ, e, eq, c⟩ := launch k.x.cauchy_domain
    (k.regular.mono k.open_P Mission.domain_sub) k.c.emission tail
  choose t ht using c
  exact ⟨v, δ, t, e, eq, fun d => ⟨(ht d).1, image_subset_range _ _ (ht d).2⟩⟩

end Joint.Preserve
end

/-! ## Assembly -/

section
namespace Joint.Preserve
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus Physical

variable {X Y : Mission} {k : Kit X} (l : Launch k)

namespace Stage
variable (s : Stage k Y)

def account : Account Y where
  N := X.M
  sky := s.sky
  start := l.start
  launch := l.time
  γ d := tangentMap X.M Y.M s.f ∘ l.γ d

private lemma embed : X.g.IsoEmb Y.g 2 k.P Y.U s.f :=
  { s.iso.of_le (by decide) with mapsTo := s.iso.mapsTo.mono_right Mission.domain_sub }

private lemma escape (d) : Y.g.ConEscape Y.U ((s.account l).tail d) := by
  have h : Y.g.ConEscape Y.U _ := ConEscape.map (k.escapes d) s.embed.conEmb
  rw [map_map] at h
  rwa [Account.tail, map_congr (show (s.account l).emit d =ᶠ[𝓝[<] 0]
    (s.f ∘ fun t => (k.γ d t).base) from (l.eq d).mono fun _ e =>
      congrArg (fun p : Tangent X.M => s.f p.base) e.symm)]

variable [PathTheory] [LimitAPI] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI]

private lemma sends_emit (d) (t) (ht : t ∈ Ioo (l.start d) 0) (θ) :
    ∃ u, s.sky.sends ((s.account l).emit d t) (u, θ) := by
  obtain ⟨v, ⟨u, h⟩, e, hv⟩ := ((k.c.access d θ).and_eventually
    ((l.eq d).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)))).exists
  rw [e] at h
  have z := l.valid.emits d
  have c := (z.geo.causalOn z.causal).causal_of_le (fun _ => z.mem _) hv.1.le
    (ordConnected_Ioo.out ht ⟨ht.1.trans hv.1, hv.2⟩)
  exact ⟨u, (s.sends_image (z.mem t ht) _).mpr
    (k.signal.prior (c.mono Mission.domain_sub) h)⟩

lemma room {K} (hK : K ⊆ k.wide) : (s.account l).Room K := by
  have dom : closure s.vis ∩ Y.after ⊆ Y.domain Kᶜ :=
    fun _ h => Mission.domain_mono (compl_subset_compl.mpr hK) (s.closure_far h.1 h.2)
  exact ⟨dom, fun p hp => ⟨s.y.mem _, fun v => (s.y.domain_mark.mp (dom ⟨subset_closure v,
    s.y.slice_after (mem_range_self p)⟩)) hp⟩⟩

omit [PathTheory] [LimitAPI] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI] in
private lemma sets {T : Set X.M} {T' : Set Y.M}
    (h : T ∩ X.after ⊆ k.P) (h' : T' ∩ Y.after ⊆ s.Q)
    (e : ∀ x ∈ k.P, s.f x ∈ T' ↔ x ∈ T) :
    s.f '' (T ∩ X.after) = T' ∩ Y.after := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(e x (h hx)).mpr hx.1, (s.f_after (h hx)).mpr hx.2⟩
  · intro y hy
    obtain ⟨x, m, rfl⟩ : y ∈ s.f '' k.P := s.image.symm.subset (h' hy)
    exact ⟨x, ⟨(e x m).mp hy.1, (s.f_after m).mp hy.2⟩, rfl⟩

lemma matches_old : (k.self.account l).Match (s.account l) := by
  refine ⟨_, _, _, k.compact.isClosed.isOpen_compl, s.link, k.self.covers, s.covers, ?_, ?_, ?_, rfl, ?_⟩
  · exact s.sets
      (fun _ h => k.self.covers ⟨subset_closure h.1, h.2⟩)
      (fun _ h => s.covers ⟨subset_closure h.1, h.2⟩)
      (fun _ h => (s.map_vis h).trans (k.self.map_vis h).symm)
  · exact s.sets k.self.horizon_after s.horizon_after
      (fun _ h => (s.map_eh h).trans (k.self.map_eh h).symm)
  · exact ⟨mapsTo_id _, rfl, rfl⟩
  · intro d t _
    change tangentMap _ _ _ (tangentMap X.M X.M id _) = _
    rw [tangentMap_id]
    rfl

lemma visible_account [Attachment.TotalAPI] [EmissionAPI] [GeneratorsAPI] [Fan.ExpandsAPI] [Area.API] :
    (s.account l).Visible := by
  have e : Emission Y.g Y.U l.start (s.account l).γ :=
    EmissionAPI.map l.valid (k.regular.mono k.open_P Mission.domain_sub)
      (s.y.toRegular.of_le (by decide)) s.embed
  have launches d : (s.account l).emit d (l.time d) ∈ Y.slice := by
    obtain ⟨p, hp⟩ := (l.crossing d).2
    have b := k.x.domain_mark.mp (hp.symm ▸ (l.valid.emits d).mem _ (l.crossing d).1)
    exact ⟨p, (s.link.left.marking p b).symm.trans (congrArg s.f hp)⟩
  refine {
    signal := ⟨_, s.tail, s.signal⟩
    separated := s.separated
    polished := s.polished
    round := k.c.round
    total := s.total
    cut := k.c.cut
    sends := s.sends
    emission := e
    launches := fun d => ⟨(l.crossing d).1, launches d⟩
    escape := s.escape l
    exposes := ?_
    light := fun _ _ _ => s.signal.light
    approach := ?_
    open_vis := s.open_vis
    past := s.past_vis
    generators := s.generators
    compact := s.compact
    frontier := ?_
    cofinal := Area.API.cofinal s.y.toRegular s.y.cauchy
    finite := Area.API.small s.y.toRegular s.horizonW
    grows := s.grows
  }
  · intro d t ht
    have n := (l.crossing d).1
    have tm : t ∈ Ioo (l.start d) 0 := ⟨n.1.trans_le ht.1, ht.2⟩
    have v := e.emits d
    have c := (v.geo.causalOn v.causal).causal_of_le (fun _ => v.mem _) ht.1
      (ordConnected_Ioo.out n tm)
    obtain ⟨_, z⟩ := s.sends_emit l d t tm Classical.ofNonempty
    exact ⟨⟨⟨_, launches d, c⟩, s.visible_sub (s.signal.visible_iff.mpr ⟨_, z⟩)⟩,
      fun θ => (s.sends_emit l d t tm θ).elim fun _ => s.signal.exists_first⟩
  · intro d K h hk
    have v := l.valid.emits d
    filter_upwards [l.eq d, k.approach d h hk, Ioo_mem_nhdsLT v.neg] with t eq a ht p hp u c
    apply a p hp u
    rw [eq]
    exact (s.sends_image (v.mem t ht) _).mp c
  · have eq : Y.σ ⁻¹' (s.account l).black = (Y.σ ⁻¹' s.vis)ᶜ :=
      Set.ext fun _ => and_iff_right (s.y.mem _)
    rw [eq, frontier_compl]
    exact fun _ h => ⟨s.y.embedding.continuous.frontier_preimage_subset _ h, s.y.mem _⟩

end Stage

public theorem provide [PathTheory] [LimitAPI] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI]
    [Attachment.TotalAPI] [EmissionAPI] [GeneratorsAPI] [Fan.ExpandsAPI] [Area.API]
    [Mission.API] : API where
  expose {X D a A W s γ} x c := by
    let k : Kit X := ⟨x, a, D, A, W, s, γ, c, ∅, isCompact_empty, empty_subset _⟩
    obtain ⟨l⟩ := k.ready
    refine ⟨_, k.self.visible_account l, ?_⟩
    change k.self.vis = k.a.seen
    ext z
    by_cases h : z ∈ X.U
    · exact k.self.map_vis ⟨h, fun _ _ => id⟩
    · exact iff_of_false (fun v => h (k.self.sub v)) (fun v => h (k.mem.mp v.1))
  resolve {X D K B} x payload m b c h := by
    obtain ⟨a, A, W, s, γ, v⟩ := payload
    let k : Kit X := ⟨x, a, D, A, W, s, γ, v, B, c, b.trans m⟩
    obtain ⟨l⟩ := k.ready
    refine ⟨_, k.self.visible_account l, k.self.room l m, ?_⟩
    intro Y y eq
    obtain ⟨f, g, r⟩ := Mission.API.links x y c.isClosed.isOpen_compl h eq
    let t : Stage k Y := ⟨y, f, g, r⟩
    exact ⟨_, t.visible_account l, t.room l m, t.matches_old l⟩

end Joint.Preserve
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Preserve.provide
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
