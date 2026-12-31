module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalCanonical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Sky
import Mathlib.Topology.LocallyClosed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# A compact guard for infinity and spatial compactness of the black region

Take a compact set whose future catches any ray that does not
escape to the retained boundary. If a causal path from a black
point before the guard's future strikes the guard's null cone,
its first strike is itself black and lies in a fixed compact
set. This controls the black region on any Cauchy slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
public section
open SmoothBranching

section
namespace Attachment

open Set Filter Topology SmoothBranching.Lor

variable {M N : Mfd 4}

structure Guard (a : Attachment M N) (g : Lor M) (R : Set M) (K : Set N) : Prop where
  subset : K ⊆ a.P
  compact : IsCompact K
  outside : R \ a.map '' a.P ⊆ g.future R (a.map '' K)
  catches (γ) : a.h.Ray a.D γ → ∃ t ≥ 0, γ t ∈ a.h.chronFuture a.D K

namespace Guard

variable {g : Lor M} {R : Set M} {a : Attachment M N} {K : Set N}
variable (k : a.Guard g R K) (s : a.Signal g R)
include k s

private lemma inD : K ⊆ a.D := k.subset.trans s.subset

variable [PathTheory]

lemma arrives {γ} (hr : a.h.Ray a.P γ)
    (hn : ∀ t, 0 ≤ t → γ t ∉ a.h.future a.D K) :
    ∃ y ∈ a.scri, Tendsto γ atTop (𝓝 y) := by
  by_contra! miss
  obtain ⟨t, ht, h⟩ := k.catches γ ⟨hr.causalOn, hr.mapsTo.mono_right s.subset,
    fun y hy ht => miss y ⟨hy, fun hp => hr.future _ hp ht⟩ ht⟩
  exact hn _ ht (s.continuous.chronFuture_subset_future h)

variable [PushAPI]

omit k [PathTheory] [PushAPI] in
private lemma cpt {J : Set N} (hj : IsCompact J) (hp : J ⊆ a.P) : IsCompact (a.map '' J) :=
  hj.image_of_continuousOn fun _ hx =>
    ContinuousAt.continuousWithinAt (s.iso.map_nhds (hp hx)).le

private lemma sent {y} (hy : y ∈ a.P) : y ∈ a.h.future a.D K →
    a.map y ∈ g.future R (a.map '' K) :=
  fun ⟨_, hx, h⟩ => ⟨_, mem_image_of_mem _ hx, (s.map_causal (k.subset hx) hy).mpr h⟩

lemma shield : a.Shield g R :=
  ⟨_, (s.iso.mapsTo.mono_left k.subset).image_subset, cpt s k.compact k.subset, k.outside,
    fun _ hr hn => k.arrives s hr fun _ ht h => hn _ ht (k.sent s (hr.mapsTo ht) h)⟩

omit k in
private lemma closed : closure (a.D \ a.h.chronFuture a.D K) ∩ a.D ⊆
    a.D \ a.h.chronFuture a.D K :=
  fun _ hx => ⟨hx.2, fun ⟨_, hy, h⟩ => mem_closure_iff_frequently.mp hx.1
    ((eventually_nhdsWithin_iff.mp (s.outflow.eventually_right h)).mono
      fun _ hz hz' => hz'.2 ⟨_, hy, hz hz'.1⟩)⟩

variable [LimitAPI]

private lemma cone : IsCompact (a.h.future a.D K \ a.h.chronFuture a.D K) := by
  let X := a.D \ a.h.chronFuture a.D K
  have xd : X ⊆ a.D := sdiff_subset
  have xc : closure X ∩ a.D ⊆ X := closed s
  have xl : IsLocallyClosed X :=
    (xc.antisymm (subset_inter subset_closure xd)) ▸
      isClosed_closure.isLocallyClosed.inter s.outflow.locallyClosed
  have xk : IsCompact (K ∩ X) := by
    have e : K ∩ closure X = K ∩ X := subset_antisymm
      (fun _ hz => ⟨hz.1, xc ⟨hz.2, k.inD s hz.1⟩⟩)
      fun _ hz => ⟨hz.1, subset_closure hz.2⟩
    exact e ▸ k.compact.inter_right isClosed_closure
  have xp : a.h.PastSet a.D X := fun _ _ hxy hy =>
    ⟨hxy.left_mem, fun ⟨_, hz, hzx⟩ => hy.2 ⟨_, hz, s.outflow.pushUp.left hzx hxy⟩⟩
  rw [show a.h.future a.D K \ a.h.chronFuture a.D K = a.h.future a.D K ∩ X from
      (inter_sdiff_assoc _ _ _ ▸ by rw [inter_eq_left.mpr future_subset]),
    xp.future_inter xd]
  refine (s.continuous.mono xd).isCompact_future_of_no_ray xl xk inter_subset_right ?_
  intro γ hr _
  obtain ⟨_, ht, h⟩ := k.catches γ (hr.of_closed xd xc)
  exact (hr.mapsTo ht).2 h

private lemma rel_complement {x} (hx : x ∈ a.P) (hn : x ∉ a.seen)
    (hx' : x ∉ a.h.future a.D K) :
    ∃ y ∈ (a.h.future a.D K \ a.h.chronFuture a.D K) ∩ (a.P \ a.seen), a.h.Causal a.D x y := by
  obtain ⟨γ, hr, rfl⟩ :=
    (s.continuous.mono s.subset).exists_ray s.regular.isOpen hx
  have ca := fun {t} ht => (hr.causal le_rfl (show 0 ≤ t from ht)).mono s.subset
  have avoids {t} (ht : 0 ≤ t) : γ t ∉ a.seen := mt (s.past_seen (ca ht)) hn
  obtain ⟨t, ht, h⟩ : ∃ t ≥ 0, γ t ∈ a.h.future a.D K := by
    by_contra! h
    obtain ⟨y, hy, ht⟩ := k.arrives s hr h
    obtain ⟨_, ht', hy'⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually
      (eventually_nhdsWithin_iff.mp (s.eventually_seen hy)))).exists
    exact avoids ht' (hy' (hr.mapsTo ht'))
  obtain ⟨_, ⟨_, hu, rfl⟩, hf, he⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Ici.image γ hr.causalOn.continuousOn)
    (closure (a.h.future a.D K)) (closure (a.D \ a.h.chronFuture a.D K))
    isClosed_closure isClosed_closure (by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hg : γ u ∈ a.h.chronFuture a.D K
      · exact .inl (subset_closure (s.continuous.chronFuture_subset_future hg))
      · exact .inr (subset_closure ⟨s.subset (hr.mapsTo hu), hg⟩))
    ⟨_, ⟨t, ht, rfl⟩, subset_closure h⟩
    ⟨_, ⟨0, self_mem_Ici, rfl⟩, subset_closure
      ⟨s.subset hx, fun hm => hx' (s.continuous.chronFuture_subset_future hm)⟩⟩
  have hd := s.subset (hr.mapsTo hu)
  exact ⟨_, ⟨⟨s.gh.relClosed_future k.compact (k.inD s) ⟨hd, hf⟩, (closed s ⟨he, hd⟩).2⟩,
    hr.mapsTo hu, avoids hu⟩, ca hu⟩

lemma black {C} (hc : g.Cauchy R C) : IsCompact (C \ a.visible) := by
  let J := (a.h.future a.D K \ a.h.chronFuture a.D K) ∩ closure (a.P \ a.seen)
  have hj : IsCompact J := (k.cone s).inter_right isClosed_closure
  have jp : J ⊆ a.P := by
    intro x hx
    by_contra hn
    exact mem_closure_iff_frequently.mp hx.2 ((eventually_nhdsWithin_iff.mp
      (s.eventually_seen ⟨future_subset hx.1.1, hn⟩)).mono fun _ h hy => hy.2 (h hy.1))
  have hg := s.spacetime.toGoodOn
  have ho := s.spacetime.isOpen
  have h := ((hc.isCompact_future_inter hg ho (cpt s k.compact k.subset)
      (s.iso.mapsTo.mono_left k.subset).image_subset).union
    (hc.isCompact_past_inter hg ho (cpt s hj jp)
      (s.iso.mapsTo.mono_left jp).image_subset)).diff s.open_visible
  convert h using 1
  rw [← union_inter_distrib_right]
  refine subset_antisymm ?_ (fun _ hx => ⟨hx.1.2, hx.2⟩)
  refine fun _ hx => ⟨⟨?_, hx.1⟩, hx.2⟩
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨x, hm, rfl⟩ := not_not.mp (fun miss => hn (k.outside ⟨hc.subset hx.1, miss⟩))
  obtain ⟨y, ⟨hy, hb⟩, hxy⟩ :=
    k.rel_complement s hm (mt (s.map_visible hm).mpr hx.2) (mt (k.sent s hm) hn)
  exact ⟨_, mem_image_of_mem _ (show y ∈ J from ⟨hy, subset_closure hb⟩),
    (s.map_causal hm hb.1).mpr hxy⟩

lemma compact_horizon {C} (hc : g.Cauchy R C) : IsCompact (C ∩ a.horizon R) := by
  convert (k.black s hc).inter_right isClosed_frontier using 1
  exact subset_antisymm
    (fun _ hx => ⟨⟨hx.1, (s.open_visible.frontier_eq ▸ hx.2.1).2⟩, hx.2.1⟩)
    fun _ hx => ⟨hx.1.1, hx.2, hc.subset hx.1.1⟩

end Guard

end Attachment
end

/-!
## Guard construction

Enlarge the compact set furnished at the early stage to account for
the interface to the late cylinder. The only noncompactness of that
interface (including its Scri cut) is where it is clipped by the
Cauchy horizon.
-/

namespace Physical.Deck
open Set Filter Topology Kerr SmoothBranching.Lor

variable {S : Scene} {D : Deck S} {p : Place S.N} {f : News}

/-- Uniform inner-wall margin at retained seam points. -/
lemma Ok.seam_bound [API] (h : D.Ok) :
    ∃ r, r < wallX ∧ ∀ y ∈ S.G ∩ S.E0, x (D.c y) ≤ r := by
  have sub : closure (S.G ∩ S.E0) ⊆ S.L := by
    rw [h.closure_G]
    rintro _ (hy | ⟨_, hn, rfl⟩)
    · exact hy.1.2
    · exact (h.edge_cap hn).1.2
  have ht : ContinuousOn (x ∘ D.c) (closure (S.G ∩ S.E0)) :=
    continuous_x.comp_continuousOn (D.c.continuousOn.mono (fun _ hy => h.source (sub hy)))
  rcases (S.G ∩ S.E0).eq_empty_or_nonempty with he|hne
  · obtain ⟨_, hr⟩ := exists_lt wallX
    simp only [he]
    exact ⟨_, hr, fun _ hy => hy.elim⟩
  · obtain ⟨_, hy, hmax⟩ := h.compact_G.exists_isMaxOn hne.closure ht
    exact ⟨_, (h.halfL (sub hy)).2, fun _ hm => hmax (subset_closure hm)⟩

namespace GuardConstruction

variable [PathTheory] [PushAPI]

/-- By compactness, finitely many points below the seam suffice. -/
private lemma cover [API] (h : D.Ok) :
    ∃ K ⊆ S.R, IsCompact K ∧ S.G ∩ S.D ⊆ S.h.chronFuture S.D K := by
  let V (x : S.R) := interior {y | y ∈ S.A → S.h.Chron S.A x y}
  have cv : closure (S.G ∩ S.E0) ⊆ ⋃ x, V x := by
    intro y hy
    have ya : y ∈ S.A := by
      rcases h.closure_G ▸ hy with hm|⟨_, hn, rfl⟩
      · exact S.LA hm.1.2
      · exact S.LA (h.edge_cap hn).1.2
    obtain ⟨x, hxy⟩ := (h.outflow.frequent ya).exists
    have hn := eventually_nhdsWithin_iff.mp (h.outflow.eventually_right hxy)
    obtain ⟨_, hz, hxz⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually hn).exists
    have xr : x ∈ S.R :=
      ⟨h.pastD ((hxz (S.LA hz.1.2)).causal h.goodOn) (S.E0D hz.2), h.outflow.pos hxy⟩
    exact mem_iUnion.mpr ⟨⟨x, xr⟩, mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨T, hc⟩ := h.compact_G.elim_finite_subcover V (fun _ => isOpen_interior) cv
  refine ⟨_, image_subset_iff.mpr (fun x _ => x.property),
    (T.finite_toSet.image Subtype.val).isCompact, ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp
    (hc (subset_closure ⟨hy.1, (S.D_early hy.1.1).mp hy.2⟩))
  exact ⟨_, mem_image_of_mem _ hx, h.pastD.chron h.goodOn
    (interior_subset hxy (S.LA hy.1.2)) hy.2⟩

/-- Every point in D has a predecessor in the strict early piece. -/
private lemma below (r : S.Restored p f)
    (s : (D.sky p).Signal p.g univ)
    {y : S.N} (hy : y ∈ S.D) : ∃ x ∈ S.dawn, S.h.Causal S.D x y := by
  obtain ⟨z, hzy⟩ := (r.outD.frequent hy).exists
  obtain ⟨x, hx, hxz⟩ := r.after (p.e z)
  exact ⟨x, hx, ((s.map_causal (S.dawnR hx) (s.phys_of_chron hzy)).mp hxz).trans
    (hzy.causal s.continuous)⟩

omit [PathTheory] [PushAPI] in
/-- Every point not covered by the sky interior has been through the seam. -/
private lemma leaves (r : S.Restored p f) (proper : D.Proper p)
    {x} (hx : x ∉ p.e '' S.R) :
    ∃ y ∈ S.G ∩ S.R, p.g.Causal univ (p.e y) x := by
  have ho := (r.iso.restrict r.openDawn S.dawnR).isOpen_image
  have aw : D.Away S.dawn :=
    ⟨_, sub_one_lt _, fun _ hm => (hm.1.1.2 hm.2).elim⟩
  obtain ⟨z, hz, γ, c, m, e, rfl⟩ := r.after x
  obtain ⟨t, ht, hf, _⟩ := firstExit c.continuousOn zero_le_one ho
    ⟨z, hz, e.symm⟩ (fun hk => hx (image_mono S.dawnR hk))
  rw [ho.frontier_eq] at hf
  obtain ⟨y, hy, he⟩ := proper.closed _ S.dawnR aw hf.1
  refine ⟨y, ⟨?_, hy⟩, he.symm ▸ c.causal_of_le m ht.2 (Icc_subset_Icc ht.1.le le_rfl)⟩
  rw [← he] at hf
  have ye : y ∈ S.E := by
    by_contra hn
    apply mem_closure_iff_frequently.mp hf.1
    rw [← r.iso.map_nhds hy, eventually_map]
    filter_upwards [r.nhds_notE (r.RA hy) hn, r.openR.mem_nhds hy] with _ hh hm
    rintro ⟨_, hd, he'⟩
    exact hh (r.iso.injOn (S.dawnR hd) hm he' ▸ r.subE0 hd.1.1)
  exact ⟨ye, by_contra fun hn => hf.2
    ⟨y, ⟨⟨(S.D_early ye).mp hy.1, hn⟩, hy.2⟩, rfl⟩⟩

lemma make [API] (h : D.Ok) (r : S.Restored p f) (proper : D.Proper p)
    (s : (D.sky p).Signal p.g univ) :
    ∃ K, (D.sky p).Guard p.g univ K := by
  obtain ⟨K, kr, kc, cv⟩ := cover h
  obtain ⟨J, jd, jc, _, catchJ⟩ := r.compact
  refine ⟨K ∪ J, union_subset kr (jd.trans S.dawnR), kc.union jc, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := leaves r proper hx.2
    obtain ⟨z, hz, hzy⟩ := cv ⟨hy.1, hy.2.1⟩
    exact ⟨_, ⟨z, .inl hz, rfl⟩,
      ((s.map_causal (kr hz) hy.2).mpr (hzy.causal s.continuous)).trans hyx⟩
  · intro γ hr
    change S.h.Ray S.D γ at hr
    by_cases m : MapsTo γ (Ici 0) S.E0
    · obtain ⟨t, ht, z, hz, hzt⟩ := catchJ γ (hr.mono S.E0D m)
      exact ⟨t, ht, z, .inr hz, h.pastD.chron h.goodOn hzt (hr.mapsTo ht)⟩
    · unfold MapsTo at m
      push Not at m
      obtain ⟨t, ht, hn⟩ := m
      have hd := hr.mapsTo ht
      obtain ⟨x, hx, hxt⟩ := below r s hd
      obtain ⟨y, hy, _, hyt⟩ := h.causal_split (hxt.mono h.DA)
        (h.subE0 hx.1.1) (hd.resolve_left hn).1
      have hyt' := h.pastD.causal (hyt.mono S.LA) hd
      obtain ⟨z, hz, hzy⟩ := cv ⟨hy, hyt'.left_mem⟩
      exact ⟨t, ht, z, .inl hz, r.outD.pushUp.left hzy hyt'⟩

end GuardConstruction
end Physical.Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
