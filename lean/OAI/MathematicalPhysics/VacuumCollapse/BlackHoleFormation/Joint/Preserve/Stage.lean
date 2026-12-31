module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalTrim
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalReception
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# A preservation kit on marked data and the stage for running preservation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus

lemma sub_polished {N : Mfd 4} {c : Collar N} {P D : Set N} (p : Polished c)
    (s : Subcollar c P D) : Polished { c with P, D } where
  toSound := s.sound p.toSound
  holder x hx := p.holder x (s.face hx)
  chart3 x hx := (p.chart3 x (s.face hx)).imp (fun _ k => ⟨s.chart p.toGood hx.1 k.1, k.2⟩)

lemma self_good {N : Mfd 4} {a : Attachment N N} {g : Lor N} {U : Set N}
    (p : a.Sound) (e : a.map = id) (s : a.P = U) (eq : EqOn a.g.cone g.cone U) :
    a.toBridge.Good g U where
  collar := p.toGood
  reg := p.reg
  iso := by
    subst U
    rw [e]
    exact (isoEmb_id _ p.regular.isOpen p.regular.reg).congr_cone (eqOn_refl ..) eq.symm
  past := by
    rw [e, s, image_id]
    exact fun _ _ c _ => c.left_mem

/-- On X we have the payload, and we choose a compact set of surgery data. -/
structure Kit (X : Mission) where
  x : X.Valid
  a : Attachment X.M X.M
  D : Set X.M
  A : Set X.M
  W : Set X.M
  s : Bool → ℝ
  γ : Bool → ℝ → Tangent X.M
  c : Certificate X.toRegion D a A W s γ
  B : Set (V 3)
  compact : IsCompact B
  sub : B ⊆ X.σ ⁻¹' D

variable {X Y : Mission}

/-- Mission Y receives the visible future via a surgery over B. -/
structure Stage (k : Kit X) (Y : Mission) where
  y : Y.Valid
  f : X.M → Y.M
  g : Y.M → X.M
  link : X.Links Y k.Bᶜ f g

namespace Kit
variable (k : Kit X)

abbrev P := X.domain k.Bᶜ

lemma good : k.a.toBridge.Good X.g X.U :=
  self_good k.c.polished.toSound k.c.id_map k.c.interior k.c.equal

lemma visible : k.a.visible = k.a.seen := by
  rw [← Bridge.image_seen, k.c.id_map, image_id]

lemma mem {x} : x ∈ k.a.P ↔ x ∈ X.U := by rw [k.c.interior]

include k in
lemma regular : X.g.Regular 2 X.U := k.x.toRegular.of_le (by decide)

lemma signal [PathTheory] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI] :
    k.a.Signal X.g X.U where
  bridge := k.good
  frame := k.c.frame
  spacetime := k.regular
  gh := k.c.gh
  reception := .of_sound k.c.polished.toSound k.good.outflow.pushUp
  closure_visible := by
    rw [k.c.id_map, k.c.interior, image_id]
    exact inter_subset_right

def wide := X.σ ⁻¹' k.D

lemma open_wide : IsOpen k.wide := k.c.open_D.preimage k.x.embedding.continuous

lemma region (C) : exterior X.toRegion (X.σ '' C) = X.domain Cᶜ := by
  ext x
  constructor
  · rintro ⟨hx, n⟩
    refine ⟨hx, fun p hp h => n ?_⟩
    rcases hp with hp|hp
    · exact .inr ⟨_, mem_image_of_mem _ h, hp⟩
    · exact .inl ⟨_, mem_image_of_mem _ h, hp⟩
  · intro hx
    refine ⟨hx.1, ?_⟩
    rintro (⟨_, ⟨p, hp, rfl⟩, c⟩|⟨_, ⟨p, hp, rfl⟩, c⟩)
    · exact hx.2 (.inr c) hp
    · exact hx.2 (.inl c) hp

lemma near {y} (hy : y ∈ k.a.scri ∪ ((k.A \ k.W) ∩ closure k.a.seen))
    {C} (hc : IsCompact C) (s : C ⊆ k.wide) : X.domain Cᶜ ∈ 𝓝[k.a.P] y := by
  rw [k.c.interior, ← region]
  exact k.c.protected_face y hy _ (image_subset_iff.mpr s) (hc.image k.x.embedding.continuous)

lemma wide_P : X.domain k.wideᶜ ⊆ k.P := Mission.domain_mono (compl_subset_compl.mpr k.sub)

variable [PathTheory] [LimitAPI]

lemma open_P : IsOpen k.P := k.x.open_domain k.compact.isClosed.isOpen_compl

variable [PushAPI]

omit [LimitAPI] in
lemma far {x} (hx : x ∈ k.a.seen) (ha : x ∈ X.after) : x ∈ X.domain k.wideᶜ := by
  rw [← k.visible] at hx
  refine ⟨Mission.after_sub ha, fun p hp w => (k.c.dark w).2 ?_⟩
  rw [← k.visible]
  exact k.good.past_visible ((k.x.shadow_after ha).mp hp) hx

omit [PushAPI] in
lemma trim : k.a.GoodTrim k.P where
  subset := k.c.interior.symm ▸ Mission.domain_sub
  isOpen := k.open_P
  near _ hy := k.near (.inl hy) k.compact k.sub
  convex := by
    intro x y z c d hx hz
    have c' := k.good.iso.map_causal c
    have d' := k.good.iso.map_causal d
    rw [k.c.id_map] at c' d'
    exact Mission.domain_convex hx hz c' d'

omit [PushAPI] in
def self : Stage k X where
  y := k.x
  f := id
  g := id
  link := by
    have L : X.Link X k.Bᶜ id :=
      ⟨isoEmb_id _ k.open_P (k.x.reg.mono Mission.domain_sub), fun _ _ => rfl, fun _ => rfl,
       fun _ => .rfl, fun _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩
    exact ⟨L, L, fun _ _ => rfl, fun _ _ => rfl⟩

end Kit

namespace Stage
variable {k : Kit X} (s : Stage k Y)

abbrev sky := k.a.trim k.P s.f

def vis := s.sky.visibleFrom Y.g Y.U
def eh := frontier s.vis ∩ Y.U

abbrev Q (_ : Stage k Y) := Y.domain k.Bᶜ

def bad (_ : Stage k Y) := Y.σ '' k.B

/-- Outside the past cone of changed data. -/
def R := Y.U \ Y.g.past Y.U s.bad

lemma compact_bad : IsCompact s.bad := k.compact.image s.y.embedding.continuous

lemma bad_sub : s.bad ⊆ Y.U := image_subset_iff.mpr (fun _ _ => s.y.mem _)

lemma tail : Tail Y.g Y.U s.R where
  subset := sdiff_subset
  future _ _ c hx := ⟨c.right_mem, fun ⟨_, hm, h⟩ => hx.2 ⟨_, hm, c.trans h⟩⟩
  bounded := ⟨s.bad, s.compact_bad, s.bad_sub,
    fun _ h => of_not_not (fun n => h.2 ⟨h.1, n⟩)⟩

lemma eq_Q : s.Q = s.R \ Y.g.future Y.U s.bad := by
  change Y.domain _ = _
  rw [← Kit.region, R, sdiff_sdiff, exterior]
  rfl

lemma Q_sub : s.Q ⊆ s.R := s.eq_Q.symm ▸ sdiff_subset

lemma past_Q : Y.g.PastSet s.R s.Q := by
  rw [s.eq_Q]
  exact fun _ _ c h => ⟨c.left_mem, fun ⟨_, p, a⟩ => h.2 ⟨_, p, a.trans (c.mono s.tail.subset)⟩⟩

lemma before_Q {y} (hr : y ∈ s.R) (hb : y ∈ Y.before) : y ∈ s.Q :=
  ⟨hr.1, fun _ hp b => hr.2 ⟨_, mem_image_of_mem _ b, (s.y.shadow_before hb).mp hp⟩⟩

lemma after_Q {y z} (hy : y ∈ Y.after) (c : Y.g.Causal Y.U y z) (hz : z ∈ s.Q) : y ∈ s.Q :=
  ⟨c.left_mem, (s.y.shadow_sub_after hy c).trans hz.2⟩

lemma image : s.sky.map '' s.sky.P = s.Q :=
  Subset.antisymm s.link.left.iso.mapsTo.image_subset
    (fun _ h => ⟨_, s.link.right.iso.mapsTo h, s.link.inverse.2 h⟩)

lemma iso : X.g.IsoEmb Y.g ∞ k.P s.Q s.f := s.link.left.iso

lemma f_after {x} (hx : x ∈ k.P) : s.f x ∈ Y.after ↔ x ∈ X.after := s.link.left.after hx

lemma f_domain {x} (hx : x ∈ k.P) (E) : s.f x ∈ Y.domain E ↔ x ∈ X.domain E :=
  and_congr (iff_of_true (s.iso.mapsTo hx).1 hx.1) (by rw [s.link.left.shadow hx])

variable [PathTheory] [LimitAPI]

lemma open_R : IsOpen s.R := by
  refine isOpen_iff_mem_nhds.mpr fun y h => ?_
  have n : y ∉ closure (Y.g.past Y.U s.bad) := fun c =>
    h.2 (s.y.gh.relClosed_past s.compact_bad s.bad_sub ⟨h.1, c⟩)
  exact inter_mem (s.y.isOpen.mem_nhds h.1) (by simpa [mem_closure_iff_frequently] using! n)

lemma open_Q : IsOpen s.Q := s.y.open_domain k.compact.isClosed.isOpen_compl

variable [PushAPI]

lemma margin {C : Set (V 3)} (m : k.B ⊆ interior C) :
    closure (Y.domain Cᶜ) ∩ Y.U ⊆ s.Q :=
  s.y.closure_domain.trans (Mission.domain_mono (by rwa [closure_compl, compl_subset_compl]))

lemma escapes {C : Set (V 3)} (m : k.B ⊆ interior C) {x y}
    (hx : x ∉ X.U) (n : X.domain Cᶜ ∈ 𝓝[k.a.P] x) (hy : y ∈ Y.U) :
    ∃ U ∈ 𝓝 y, ∀ᶠ z in 𝓝[k.P] x, s.f z ∉ U := by
  by_cases c : y ∈ closure (Y.domain Cᶜ)
  · have h := s.margin m ⟨c, hy⟩
    obtain ⟨U, V, u, v, hx', hy', d⟩ := t2_separation (show x ≠ s.g y from fun e =>
      hx (e.symm ▸ (s.link.right.iso.mapsTo h).1))
    refine ⟨_, (s.link.right.iso.cd.continuousOn.continuousAt (s.open_Q.mem_nhds h)) (v.mem_nhds hy'), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (u.mem_nhds hx')] with z hz zu
    rw [mem_preimage, s.link.inverse.1 hz]
    exact disjoint_left.mp d zu
  · refine ⟨_, isClosed_closure.isOpen_compl.mem_nhds c, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x k.trim.subset n] with z hz e
    exact fun h => h (subset_closure ((s.f_domain hz _).mpr e))

lemma protection : ∃ O, k.a.Protected k.P s.f s.R k.A k.W O := by
  obtain ⟨C, hc, m, sub⟩ := exists_compact_between k.compact k.open_wide k.sub
  let O := interior {x | x ∈ k.a.P → x ∈ X.domain Cᶜ}
  have e (x) : x ∈ O ↔ X.domain Cᶜ ∈ 𝓝[k.a.P] x := by
    rw [mem_interior_iff_mem_nhds]
    exact mem_nhdsWithin_iff_eventually.symm
  refine ⟨O, isOpen_interior, fun x hx => (e x).mpr (k.near (.inr hx) hc sub), ?_, ?_⟩
  · rintro x ⟨h, q⟩
    have d := interior_subset q h
    exact Mission.domain_mono (compl_subset_compl.mpr (m.trans interior_subset)) d
  · rintro x ⟨⟨_, h⟩, q⟩ y hy
    exact s.escapes m (h ∘ k.mem.mpr) ((e x).mp q) hy.1

lemma separated : s.sky.Separated Y.U := by
  obtain ⟨C, hc, m, sub⟩ := exists_compact_between k.compact k.open_wide k.sub
  intro y hy x hx
  have h : x ∈ k.a.scri := hx.1.resolve_left hx.2
  exact s.escapes m (h.2 ∘ k.mem.mpr) (k.near (.inl h) hc sub) hy

end Stage
end

/-!
## Visibility after surgery and its match with visibility before surgery

The part in the future of data (including slice) is entirely governed by the
trimmed bridge. We do **not** assume this about visible points before the slice.

Closure is controlled by shadow margins. In particular to handle closure from
before the slice: every visible point reaches a later visible point; their
shadows overlap. Thus no visible point can be determined entirely by the wide
black data. The open domain of those data contains the corresponding slice
points, so closure misses them.

-/

open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus
variable {X Y : Mission}

namespace Stage
variable {k : Kit X} (s : Stage k Y) {x : X.M} {y : Y.M}

lemma sub : s.vis ⊆ Y.U := past_subset

lemma past_vis : Y.g.PastSet Y.U s.vis := by
  rintro _ _ c ⟨z, hz, d⟩
  exact ⟨z, hz, c.trans d⟩

variable [PathTheory] [LimitAPI] [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI]

lemma visible : s.sky.visible = s.f '' (k.P ∩ k.a.seen) :=
  k.trim.visible k.signal

lemma portion : s.sky.visible ⊆ s.Q :=
  s.visible.symm ▸ ((s.iso.mapsTo.mono_left inter_subset_left).image_subset)

lemma visible_sub : s.sky.visible ⊆ s.vis := subset_past (s.portion.trans Mission.domain_sub)

lemma map_vis (hx : x ∈ k.P) : s.f x ∈ s.vis ↔ x ∈ k.a.seen := by
  constructor
  · rintro ⟨z, hz, c⟩
    rw [s.visible, ← k.visible] at hz
    obtain ⟨w, ⟨hw, hv⟩, rfl⟩ := hz
    rw [← k.visible]
    exact k.good.past_visible ((s.link.left.causal hx hw).mp c) hv
  · intro v
    exact s.visible_sub (s.visible.symm ▸ mem_image_of_mem s.f ⟨hx, v⟩)

lemma on_Q (h : y ∈ s.vis) (q : y ∈ s.Q) : y ∈ s.sky.visible := by
  have m := s.link.right.iso.mapsTo q
  rw [s.visible]
  exact ⟨_, ⟨m, (s.map_vis m).mp (by rwa [s.link.inverse.2 q])⟩, s.link.inverse.2 q⟩

lemma far (h : y ∈ s.vis) (a : y ∈ Y.after) : y ∈ Y.domain k.wideᶜ := by
  obtain ⟨z, hz, c⟩ := h
  have q := s.after_Q a c (s.portion hz)
  have v := s.on_Q ⟨_, hz, c⟩ q
  rw [s.visible] at v
  obtain ⟨_, ⟨m, v⟩, rfl⟩ := v
  exact (s.f_domain m _).mpr (k.far v ((s.f_after m).mp a))

lemma later (h : y ∈ s.vis) : ∃ z ∈ Y.after ∩ s.vis, Y.g.Chron Y.U y z := by
  obtain ⟨_, hv, c⟩ := h
  rw [s.visible] at hv
  obtain ⟨x, ⟨m, hx, w, hw, kx⟩, rfl⟩ := hv
  have cl := (k.x.cauchy.isCompact_future_inter_past k.x.toGoodOn k.x.isOpen
    isCompact_singleton (singleton_subset_iff.mpr m.1)).isClosed
  have n := cl.isOpen_compl.eventually_mem
    (fun v => hw.2 (k.mem.mpr (future_subset v.1)))
  have e := eventually_nhdsWithin_iff.mp (k.good.outflow.eventually_right kx)
  obtain ⟨z, kz, nz, xz⟩ :=
    ((k.good.outflow.frequent hw.1).and_eventually (n.and e)).exists
  have vz := k.good.seen_of_chron kz hw
  have t := (k.good.map_chron k.x.toGoodOn hx vz.1).mpr (xz kz.left_mem)
  rw [k.c.id_map, id_eq, id_eq] at t
  have a := (k.x.either t.right_mem).resolve_right (fun b =>
    nz ⟨⟨_, rfl, t.causal k.x.toGoodOn⟩, b⟩)
  have mz := k.wide_P (k.far vz a)
  exact ⟨_, ⟨(s.f_after mz).mpr a, (s.map_vis mz).mpr vz⟩,
    (s.y.toRegular.of_le (by decide)).pushUp.right c ((s.link.left.chron m mz).mpr t)⟩

lemma open_vis : IsOpen s.vis := by
  refine isOpen_iff_mem_nhds.mpr fun y h => ?_
  obtain ⟨z, ⟨_, v⟩, c⟩ := s.later h
  exact (c.eventually_left s.y.toGoodOn s.y.isOpen).mono
    (fun _ k => s.past_vis (k.causal s.y.toGoodOn) v)

/-- A wide foot in the shadow of post-slice y gives an earlier chronological
event in the open domain of dependence of the wide set. -/
lemma closure_far (h : y ∈ closure s.vis) (a : y ∈ Y.after) :
    y ∈ Y.domain k.wideᶜ := by
  refine ⟨Mission.after_sub a, fun p hp w => ?_⟩
  have c := (s.y.shadow_after a).mp hp
  have n := (s.y.open_domain k.open_wide).eventually_mem (s.y.domain_mark.mpr w)
  have g := s.y.toGoodOn
  obtain ⟨x, cx, m⟩ := ((g.frequent_chron (s.y.isOpen.mem_nhds c.left_mem)).2.and_eventually n).exists
  have kxy := (s.y.toRegular.of_le (by decide)).pushUp.left cx c
  obtain ⟨u, vu, t⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (kxy.eventually_right g s.y.isOpen)).exists
  obtain ⟨z, ⟨az, vz⟩, l⟩ := s.later vu
  obtain ⟨q, sx, sz⟩ := s.y.shadow_overlap ((t.causal g).trans (l.causal g))
  exact (s.far vz az).2 sz (m.2 sx)

lemma covers : closure s.vis ∩ Y.after ⊆ s.Q :=
  fun _ h => Mission.domain_mono (compl_subset_compl.mpr k.sub) (s.closure_far h.1 h.2)

lemma horizon_after : s.eh ∩ Y.after ⊆ s.Q :=
  fun _ h => s.covers ⟨frontier_subset_closure h.1.1, h.2⟩

lemma map_eh (hx : x ∈ k.P) : s.f x ∈ s.eh ↔ x ∈ k.a.hor := by
  rw [eh, Bridge.hor, mem_inter_iff, mem_inter_iff,
    and_iff_left (s.iso.mapsTo hx).1, and_iff_left (k.mem.mpr hx.1),
    s.open_vis.frontier_eq, k.good.open_seen.frontier_eq, Set.mem_sdiff, Set.mem_sdiff, s.map_vis hx,
    mem_closure_iff_frequently, ← s.iso.map_nhds hx, frequently_map, mem_closure_iff_frequently]
  exact and_congr (frequently_congr ((k.open_P.eventually_mem hx).mono
    fun _ h => s.map_vis h)) Iff.rfl

omit [PushAPI] [ArrivalsAPI] [GeoAPI] [NormalAPI] in
lemma polished : Polished s.sky.toCollar :=
  sub_polished k.c.polished (k.trim.toTrim.subcollar k.c.polished.toGood)

lemma signal : s.sky.Signal Y.g s.R := by
  have reg := (s.y.toRegular.of_le (k' := 2) (by decide)).mono s.open_R s.tail.subset
  refine k.trim.signal k.signal reg ?_ ?_ ?_
  · have i := (s.iso.of_le (k' := 2) (by decide)).congr_cone
      (k.c.equal.mono Mission.domain_sub) (eqOn_refl ..)
    exact { i with mapsTo := i.mapsTo.mono_right s.Q_sub }
  · exact s.image.symm ▸ s.past_Q
  · rw [← s.visible]
    change _ ⊆ s.sky.map '' s.sky.P
    rw [s.image]
    intro z hz
    rcases s.y.either hz.2.1 with a|b
    · exact s.covers ⟨closure_mono s.visible_sub hz.1, a⟩
    · exact s.before_Q hz.2 b

lemma sends {p} (hy : y ∈ Y.after) (hp : p ∈ s.sky.dom) :
    s.sky.toCollarPoint Y.g Y.U y (s.sky.e p) ↔ s.sky.sends y p := by
  constructor
  · rintro ⟨x, hx, c, d⟩
    have q := s.after_Q hy c (s.iso.mapsTo hx)
    obtain ⟨z, hz, rfl⟩ := s.image.symm.subset q
    have cr := (Mission.domain_causal q (s.iso.mapsTo hx)).mpr c
    exact ⟨hp, z, hz, rfl, ((s.signal.map_causal hz hx).mp (cr.mono s.Q_sub)).trans d⟩
  · rintro ⟨_, x, hx, rfl, c⟩
    exact ⟨x, hx, .refl (Mission.after_sub hy), c⟩

lemma sends_image (hx : x ∈ k.P) (p) : s.sky.sends (s.f x) p ↔ k.a.sends x p := by
  constructor
  · rintro ⟨hp, z, hz, e, c⟩
    obtain rfl := s.iso.injOn hz hx e
    exact ⟨hp, z, k.mem.mpr hx.1, by rw [k.c.id_map]; rfl,
      (k.trim.causal k.signal c.left_mem c.right_mem).mp c⟩
  · rintro ⟨hp, z, _, e, c⟩
    rw [k.c.id_map, id_eq] at e
    subst z
    exact ⟨hp, x, hx, rfl, (k.trim.causal k.signal (Or.inl hx) (Or.inr (k.c.frame.mem hp))).mpr c⟩

end Stage

namespace Kit
variable [PathTheory] [PushAPI]

lemma horizon_after (k : Kit X) : k.a.hor ∩ X.after ⊆ k.P := by
  rintro x ⟨⟨h, hx⟩, a⟩
  refine ⟨k.mem.mp hx, fun p hp b => ?_⟩
  have c := (k.x.shadow_after a).mp hp
  have g := k.x.toGoodOn
  obtain ⟨z, t, d⟩ := ((g.frequent_chron (k.x.isOpen.mem_nhds c.left_mem)).2.and_eventually
    (k.c.open_D.eventually_mem (k.sub b))).exists
  have r := (k.x.toRegular.of_le (by decide)).pushUp.left t c
  obtain ⟨y, v, j⟩ :=
    ((mem_closure_iff_frequently.mp (frontier_subset_closure h)).and_eventually
      (r.eventually_right g k.x.isOpen)).exists
  apply (k.c.dark d).2
  rw [← k.visible] at v ⊢
  exact k.good.past_visible (j.causal g) v

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve
