module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalFull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Causal properties across the two patches

For the collar based over a tail R of the physical spacetime U:

* Early-start paths have compact gates for reaching Scri.
* Approaches to Scri cannot continue towards a compact interior target.
* Hence causal closedness across U and D and full representation.
* If the collar has compact diamonds then so does the full attachment.

The special case R = U applies in the main VI statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Lor

variable {M N : Mfd 4} {R U : Set M} {g : Lor M}

lemma Tail.self (g : Lor M) (U : Set M) : Tail g U U :=
  ⟨Subset.rfl, fun _ _ k _ => k.right_mem,
    ∅, isCompact_empty, empty_subset _, by rw [sdiff_self]; exact empty_subset _⟩

lemma Tail.causal (t : Tail g U R) {x y} (hx : x ∈ R) (k : g.Causal U x y) :
    g.Causal R x y :=
  k.restrict fun _ c _ => t.future c hx

lemma Bridge.Separated.escape {a : Bridge M N} (s : a.Separated U)
    {K} (hk : IsCompact K) (sub : K ⊆ U) {y} (hy : y ∈ a.scri) :
    ∀ᶠ z in 𝓝[a.P] y, a.map z ∉ K := by
  by_contra n
  obtain ⟨x, hx, c⟩ := hk.exists_clusterPt_of_frequently (frequently_map.mpr n)
  obtain ⟨_, u, e⟩ := s (sub hx) hy
  exact frequently_map.mp (c.frequently u) e

variable [PathTheory] [PushAPI]

lemma Bridge.Good.no_return {a : Bridge M N} (h : a.Good g R)
    (ru : R ⊆ U) (s : a.Separated U) (gh : g.GH U)
    {K} (hk : IsCompact K) (sub : K ⊆ U) {y} (hy : y ∈ a.scri) :
    ∀ᶠ z in 𝓝[a.P] y, a.map z ∉ g.past U K := by
  obtain ⟨w, c⟩ := (h.outflow.frequent hy.1).exists
  have hw := h.phys_of_chron c
  have d := gh.diamond isCompact_singleton (singleton_subset_iff.mpr (ru (h.iso.mapsTo hw))) hk sub
  filter_upwards [self_mem_nhdsWithin, s.escape d (fun _ hz => future_subset hz.1) hy,
    (h.outflow.eventually_right c).filter_mono (nhdsWithin_mono _ h.subset)] with z hz esc k
  exact fun p => esc
    ⟨⟨_, rfl, ((h.map_causal hw hz).mpr (k.causal h.continuous)).mono ru⟩, p⟩

namespace Attachment

variable {a : Attachment M N}

/-- Assumptions for viewing the attachment over the full spacetime. -/
structure Global (a : Attachment M N) (g : Lor M) (U R : Set M) : Prop
    extends good : a.Good g R where
  tail : Tail g U R
  regular_phys : g.Regular 2 U
  gh : g.GH U
  sep : a.Separated U

/-- Insert a visible interior point near Scri along any such path. -/
private lemma insertNear {x y} (h : a.Good g R)
    (hx : x ∈ a.P) (hy : y ∈ a.scri) (k : a.h.Causal a.D x y)
    (S : Set N) (s : ∀ z ∈ a.scri, S ∈ 𝓝[a.P] z) :
    ∃ w ∈ S, w ∈ a.seen ∧ a.h.Causal a.D x w ∧ a.h.Causal a.D w y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := k
  have o := h.regular.isOpen
  obtain ⟨t, ⟨lt, le⟩, fr, before⟩ := firstExit hp.continuousOn zero_le_one o hx hy.2
  have ht := And.intro lt.le le
  have hpt : p t ∈ a.scri := ⟨m ht, (o.frontier_eq ▸ fr).2⟩
  have l : 𝓝[<] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_le_of_mem
    (mem_of_superset (Ico_mem_nhdsLT lt) fun _ r => ⟨r.1, r.2.le.trans le⟩)
  have tend : Tendsto p (𝓝[<] t) (𝓝[a.P] (p t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hp.continuousOn t ht).mono_left l,
      mem_of_superset (Ico_mem_nhdsLT lt) before⟩
  obtain ⟨u, hs, hu, m'⟩ := ((tend.eventually (eventually_mem_set.mpr (s _ hpt))).and
    ((tend.eventually (h.eventually_seen hpt)).and
      (eventually_mem_set.mpr (l self_mem_nhdsWithin)))).exists
  exact ⟨_, hs, hu, hp.causal_of_le m m'.1 (Icc_subset_Icc le_rfl m'.2),
    hp.causal_of_le m m'.2 (Icc_subset_Icc m'.1 le_rfl)⟩

lemma Good.sees (h : a.Good g R) {x y} (hx : x ∈ a.P) (hy : y ∈ a.scri)
    (c : a.h.Causal a.D x y) : x ∈ a.seen :=
  (insertNear h hx hy c univ (fun _ _ => univ_mem)).elim fun _ m =>
    h.past_seen m.2.2.1 m.2.1

/-- Any causal signal to Scri implies visibility (timelike access).
In particular points in the black region have no causal access either. -/
theorem Good.visible_of_sends (h : a.Good g R) {x p} (c : a.sends x p) : x ∈ a.visible := by
  obtain ⟨hp, _, hy, rfl, c⟩ := c
  exact ⟨_, h.sees hy (h.frame.mem hp) c, rfl⟩

namespace Global
variable (h : a.Global g U R) {x : M} {y z : N}
include h

lemma physical (hy : y ∈ a.P) :
    a.toCollarPoint g U x y ↔ g.Causal U x (a.map y) := by
  constructor
  · rintro ⟨_, hz, k, l⟩
    exact k.trans (((h.map_causal hz hy).mpr l).mono h.tail.subset)
  · exact fun k => ⟨_, hy, k, .refl (h.subset hy)⟩

lemma within (hx : x ∈ R) :
    a.toCollarPoint g U x y ↔ ∃ z ∈ a.P, a.map z = x ∧ a.h.Causal a.D z y := by
  constructor
  · rintro ⟨_, hz, k, l⟩
    have r := h.tail.causal hx k
    obtain ⟨w, hw, rfl⟩ := h.past r (mem_image_of_mem _ hz)
    exact ⟨_, hw, rfl, ((h.map_causal hw hz).mp r).trans l⟩
  · rintro ⟨_, hz, rfl, l⟩
    exact ⟨_, hz, .refl (h.tail.subset hx), l⟩

lemma visibleFrom_iff :
    x ∈ a.visibleFrom g U ↔ ∃ y ∈ a.scri, a.toCollarPoint g U x y := by
  constructor
  · rintro ⟨_, ⟨_, ⟨hz, _, hy, c⟩, rfl⟩, k⟩
    exact ⟨_, hy, _, hz, k, c.causal h.continuous⟩
  · rintro ⟨_, hy, _, hz, k, c⟩
    exact ⟨_, ⟨_, h.good.sees hz hy c, rfl⟩, k⟩

lemma visibleFrom_within (hx : x ∈ R) :
    x ∈ a.visibleFrom g U ↔ x ∈ a.visible :=
  ⟨fun ⟨_, v, k⟩ => h.past_visible (h.tail.causal hx k) v,
    fun v => ⟨_, v, .refl (h.tail.subset hx)⟩⟩

lemma visibleFrom_chron : a.visibleFrom g U = g.chronPast U a.visible := by
  have r := h.regular_phys
  refine subset_antisymm ?_ r.toGoodOn.chronPast_subset_past
  rintro x ⟨y, v, k⟩
  obtain ⟨z, c, w⟩ := ((r.toGoodOn.frequent_chron (r.isOpen.mem_nhds k.right_mem)).1.and_eventually
    (h.open_visible.eventually_mem v)).exists
  exact ⟨_, w, (r.of_le (by decide)).pushUp.right k c⟩

lemma open_visibleFrom : IsOpen (a.visibleFrom g U) := by
  rw [h.visibleFrom_chron]
  exact h.regular_phys.toGoodOn.isOpen_chronPast h.regular_phys.isOpen

/-!
## Gates

Given an initial compact K, choose a compact buffer B so that paths
starting in K are in R upon leaving the buffer. If they can reach Scri,
they are then even in the overlap with the collar. Exits lie in a compact
subset of the overlap ("gate").
-/

private lemma gates {K} (hk : IsCompact K) (ku : K ⊆ U) :
    ∃ B G, IsCompact B ∧ B ⊆ U ∧ (g.future U K) \ B ⊆ R ∧
      IsCompact G ∧ G ⊆ a.P ∧
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, a.toCollarPoint g U x y →
        (y ∈ a.P → y ∈ a.seen ∧ a.map y ∉ B) →
          ∃ z ∈ G, g.Causal U x (a.map z) ∧ a.h.Causal a.D z y := by
  obtain ⟨J, cj, ju, bounded⟩ := h.tail.bounded
  obtain ⟨B, cb, b, bu⟩ := exists_compact_between (hk.union (h.gh.diamond hk ku cj ju))
    h.regular_phys.isOpen (union_subset ku (inter_subset_left.trans future_subset))
  have ready {z} (m : z ∈ g.future U K) (n : z ∉ interior B) : z ∈ R := by
    by_contra nr
    exact n (b (Or.inr ⟨m, bounded ⟨future_subset m, nr⟩⟩))
  let L := (g.future U K ∩ (B \ interior B)) ∩ closure a.visible
  have cl : IsCompact L := (h.gh.isCompact_future_inter hk ku
    (cb.diff isOpen_interior) (sdiff_subset.trans bu)).inter_right isClosed_closure
  let : Nonempty N := ⟨h.connected.nonempty.some⟩
  let f := h.iso.toOpenPartialHomeomorph
  have m : L ⊆ f.target := fun _ hz => h.closure_visible ⟨hz.2, ready hz.1.1 hz.1.2.2⟩
  refine ⟨B, f.symm '' L, cb, bu, fun _ hz => ready hz.1 (fun i => hz.2 (interior_subset i)),
    cl.image_of_continuousOn (f.symm.continuousOn.mono m),
    (f.symm.mapsTo.mono_left m).image_subset, ?_⟩
  intro x hx y send cond
  obtain ⟨w, hw, out, c, d⟩ : ∃ w ∈ a.seen, a.map w ∉ B ∧
      g.Causal U x (a.map w) ∧ a.h.Causal a.D w y := by
    by_cases hp : y ∈ a.P
    · exact ⟨y, (cond hp).1, (cond hp).2, (h.physical hp).mp send, .refl (h.subset hp)⟩
    obtain ⟨_, hp', k, k'⟩ := send
    obtain ⟨_, out, hw, c, d⟩ := insertNear h.good hp' ⟨k'.right_mem, hp⟩ k' {w | a.map w ∉ B}
      (fun _ => h.sep.escape cb bu)
    exact ⟨_, hw, out, k.trans (((h.map_causal hp' hw.1).mpr c).mono h.tail.subset), d⟩
  obtain ⟨z, fr, c, k⟩ := c.exit isOpen_interior (b (Or.inl hx)) (fun i => out (interior_subset i))
  rw [isOpen_interior.frontier_eq] at fr
  have c' := c.mono inter_subset_left
  have mz : z ∈ g.future U K := ⟨x, hx, c'⟩
  have r := h.tail.causal (ready mz fr.2) k
  obtain ⟨v, hv, rfl⟩ := h.past_visible r ⟨_, hw, rfl⟩
  exact ⟨v, ⟨_, ⟨⟨mz, closure_minimal interior_subset cb.isClosed fr.1, fr.2⟩,
    subset_closure ⟨_, hv, rfl⟩⟩, f.left_inv hv.1⟩, c',
    ((h.map_causal hv.1 hw.1).mp r).trans d⟩

lemma mixed (gh : a.h.GH a.D) : a.MixedDiamonds g U := by
  intro A ua ca D ud cd
  obtain ⟨B, G, cb, bu, ready, cg, m, gate⟩ := h.gates ca ua
  have sub := ud.trans (union_subset sdiff_subset (fun _ hw => h.subset hw.1))
  refine ⟨B, _, cb, bu, gh.diamond cg (m.trans h.subset) cd sub,
    inter_subset_left.trans future_subset, fun x hx y hy => ⟨?_, ?_⟩⟩
  · intro z c send
    by_cases hz : z ∈ B
    · left; exact hz
    obtain ⟨w, hw, rfl, d⟩ := (h.within (ready ⟨⟨_, hx, c⟩, hz⟩)).mp send
    have see : w ∈ a.seen := (ud hy).elim (fun f => h.good.sees hw f d) (h.past_seen d)
    obtain ⟨_, mem, _, k⟩ := gate hx ((h.physical hw).mpr c) (fun _ => ⟨see, hz⟩)
    exact Or.inr ⟨w, ⟨hw, ⟨_, mem, k⟩, _, hy, d⟩, rfl⟩
  · intro z hz send d
    obtain ⟨_, mem, _, k⟩ := gate hx send (fun hp => (hz.2 hp).elim)
    exact ⟨⟨_, mem, k⟩, _, hy, d⟩

lemma represents_full : ∀ K ⊆ U, IsCompact K → ∃ y ∈ a.scri, ∀ x ∈ K, ¬a.toCollarPoint g U x y := by
  intro K ku hk
  obtain ⟨_, G, _, _, _, cg, m, gate⟩ := h.gates hk ku
  obtain ⟨y, hy, n⟩ := h.good.represents (a.map '' G)
    (h.iso.mapsTo.mono_left m).image_subset (cg.image_of_continuousOn (h.iso.continuousOn.mono m))
  refine ⟨y, hy, fun x hx send => ?_⟩
  obtain ⟨_, mz, _, k⟩ := gate hx send (fun hp => (hy.2 hp).elim)
  exact n _ (m mz) (mem_image_of_mem _ mz) k

lemma closedRelation : a.ClosedRelation g U := by
  have phys : IsClosed {p : U × U | g.Causal U p.1 p.2} := IsSeqClosed.isClosed fun _ p c t =>
    h.gh.causal_of_tendsto p.1.2 p.2.2 (tendsto_subtype_rng.mp t.fst_nhds)
      (tendsto_subtype_rng.mp t.snd_nhds) (.of_forall c)
  refine ⟨phys, h.good.closed, IsSeqClosed.isClosed ?_, IsSeqClosed.isClosed ?_⟩
  · intro q p c t
    have tx := tendsto_subtype_rng.mp t.fst_nhds
    have ty := tendsto_subtype_rng.mp t.snd_nhds
    by_cases hp : p.2.1 ∈ a.P
    · refine (h.physical hp).mpr (h.gh.causal_of_tendsto p.1.2
        (h.tail.subset (h.iso.mapsTo hp)) tx ((h.iso.continuousAt hp).tendsto.comp ty) ?_)
      filter_upwards [ty.eventually (h.regular.isOpen.eventually_mem hp)] with i hi
      exact (h.physical hi).mp (c i)
    obtain ⟨B, G, cb, bu, _, cg, m, gate⟩ := h.gates tx.isCompact_insert_range
      (insert_subset p.1.2 (range_subset_iff.mpr fun i => (q i).1.2))
    let S : Set ((U × a.D) × G) :=
      {r | g.Causal U r.1.1 (a.map r.2) ∧ a.h.Causal a.D r.2 r.1.2}
    let f : G → U := fun z => ⟨a.map z, h.tail.subset (h.iso.mapsTo (m z.2))⟩
    let j := inclusion (m.trans h.subset)
    have cf : Continuous f :=
      (h.iso.continuousOn.mono m).domRestrict.subtype_mk _
    have cj : Continuous j := continuous_inclusion _
    have cs : IsClosed S :=
      (phys.preimage (continuous_fst.fst.prodMk (cf.comp continuous_snd))).inter
      (h.good.closed.preimage ((cj.comp continuous_snd).prodMk continuous_fst.snd))
    have hy : p.2.1 ∈ a.scri := ⟨p.2.2, hp⟩
    have : CompactSpace G := isCompact_iff_compactSpace.mp cg
    have mp : p ∈ Prod.fst '' S := by
      apply (isClosedMap_fst_of_compactSpace S cs).mem_of_tendsto t
      filter_upwards [ty.eventually (eventually_nhdsWithin_iff.mp
        ((h.eventually_seen hy).and (h.sep.escape cb bu hy)))] with i e
      obtain ⟨z, mz, k⟩ := gate (Or.inr (mem_range_self i)) (c i) e
      exact ⟨(q i, ⟨z, mz⟩), k, rfl⟩
    obtain ⟨⟨_, z⟩, k, rfl⟩ := mp
    exact ⟨_, m z.2, k⟩
  · intro q p c t
    have tx := tendsto_subtype_rng.mp t.fst_nhds
    have ty := tendsto_subtype_rng.mp t.snd_nhds
    have hx : p.1.1 ∈ a.P := by
      by_contra n
      obtain ⟨i, e⟩ := (tx.eventually (eventually_nhdsWithin_iff.mp
        (h.bridge.no_return h.tail.subset h.sep h.gh ty.isCompact_insert_range
          (insert_subset p.2.2 (range_subset_iff.mpr fun i => (q i).2.2))
          ⟨p.1.2, n⟩))).exists
      exact e (c i).1 ⟨_, Or.inr (mem_range_self i), (c i).2⟩
    exact ⟨hx, h.gh.causal_of_tendsto (h.tail.subset (h.iso.mapsTo hx)) p.2.2
      ((h.iso.continuousAt hx).tendsto.comp tx) ty (.of_forall fun i => (c i).2)⟩

end Global

lemma Good.closedRelation (h : a.Good g R) (reg : g.Regular 2 R) (gh : g.GH R) :
    a.ClosedRelation g R :=
  Global.closedRelation ⟨h, Tail.self g R, reg, gh, h.separated⟩

omit [PushAPI] in
lemma Signal.toGlobal (s : a.Signal g R) (t : Tail g U R) (reg : g.Regular 2 U)
    (gh : g.GH U) (sep : a.Separated U) : a.Global g U R :=
  ⟨s.good (fun _ hx => sep (t.subset hx)), t, reg, gh, sep⟩

end Attachment

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
