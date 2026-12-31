module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.BridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI

/-!
# Team assembly of no-trap exclusion

If the conclusion of JT fails for a fixed team and parameter segment,
there are bad amplitudes converging to birth. The edge stays outside the
horizon at these parameters, giving `Late` and hence seeds. This is just
the sequence for the bridge obstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

section
open SmoothBranching

open Kerr Optics Barrier SmoothBranching.Lor

section One

variable {a : Hearth} {lamp : Law.Beacon} {c : Case a lamp} {r B C : ℝ}

lemma ch [Deck.API] (hc : c.OK r B C) {n : V 3} (hn : rad n = 1) :
    CHReach c.scene where
  nonempty := by
    have hd : c.deck.Ok := hc.ready.deck
    have hz : edgePt c.deck.f n ∈ c.b.topCH := by
      refine ⟨(hd.edge_half hn).1, rfl, ?_⟩
      obtain ⟨hx, ha⟩ := edge_eval hd.toLate hn
      rw [hx, ha]
      rfl
    exact hc.ready.incidence.eq_front.symm ▸ (Set.nonempty_of_mem hz).image _
  reaches p hp := by
    obtain ⟨y, hy, hpy⟩ := hc.ready.incidence.reach_front p hp
    refine ⟨y, ⟨?_, hy.2⟩, hpy⟩
    obtain ⟨z, hz, rfl⟩ := hc.ready.incidence.eq_front ▸ hy
    have hm := rad_ang (hz.1.2.2.trans_lt wallX_lt_two)
    have he : edgePt c.deck.f (ang z) = z := edge_eq hz.2.1 hz.2.2
    change c.deck.c.symm z ∈ _
    rw [← he]
    exact edge_mem_closure hc.ready.deck hm

lemma auxLate [Deck.API] (hc : c.OK r B C) (ho : c.deck.Outside c.d) :
    Barrier.Late c.scene where
  closed _ h₁ h₂ := by
    rw [inter_comm]
    exact hc.ready.deck.gh_late.relClosed_future h₂ h₁
  ricci p hp := hc.ready.vacuum.ricci p hp.2
  escapes p hp he := by
    obtain ⟨y, hy, hxy⟩ := ho.escapes p ⟨hp, (hc.ready.deck.DA hp.1).resolve_left he⟩
    exact ⟨y, hy.1, hxy.mono c.scene.LA⟩

lemma visible (hc : c.OK r B C) (hr : r ≤ B) :
    ∀ p ∈ c.scene.R, ∃ q ∈ c.scene.D ∩ c.scene.scri, c.scene.h.Chron c.scene.A p q := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := hc.all_visible hr p hp
  exact ⟨q, hq, hpq.mono hc.ready.deck.DA⟩

end One

structure Lane (t : Team) (y : V 3) : Prop where
  ok : t.OK
  hy : y ∈ t.disk
  outside {x} (hx : x ∈ Ioo t.l 1) :
    (t.plan.d (x, y)).Easy (t.run.edge (x, y)) →
    (t.get (x, y)).deck.Outside (t.get (x, y)).d

namespace Lane

variable {t : Team} {y : V 3} (h : Lane t y) {x : ℝ}
include h

lemma seg : t.plan.Segment t.run t.l y := h.ok.scenario.segment _ h.hy

lemma each (hx : x ∈ Ioo t.l 1) :
    (t.get (x, y)).OK x (t.plan.B y) (t.plan.C y) :=
  h.ok.each _ ⟨hx, h.hy⟩

lemma early [SeedAPI] (hx : x ∈ Ioo t.l 1) (hb : x ≤ t.plan.B y) :
    (t.get (x, y)).p.g.NoWeakTrap univ :=
  let hc := h.each hx
  SeedAPI.early hc.restored hc.ready.deck
    (hc.proper.onto (h.outside hx ((h.seg.phase _ hx).outside hb)).away)
    (visible hc hb)

lemma birth : t.plan.B y ∈ Ioo t.l 1 :=
  ⟨h.seg.left, h.seg.between.trans h.seg.right⟩

lemma edge (hx : x ∈ Ioo t.l 1) :
    (t.get (x, y)).deck.f = t.run.edge (x, y) :=
  h.ok.route.edge _ ⟨hx, h.hy⟩

lemma cyl (x : ℝ) :
    (t.get (x, y)).deck.cyl = (t.plan.d (x, y)).cyl :=
  congrArg Backdrop.cyl (congrFun h.ok.backs _)

lemma wins [Cyl.API] {n : V 3} (hx : x ∈ Ioo t.l 1)
    (hw : Winning (t.plan.d (x, y)) (t.run.edge (x, y)) n) :
    WinsAt (t.get (x, y)).deck n := by
  obtain ⟨r, hr, hs⟩ := hw
  have hg := (h.seg.cyl _ hx).limit
  refine ⟨r.dst, ?_⟩
  simp only [Deck.cap, h.cyl, h.edge hx, ← hs]
  exact ⟨hr.front hg, hr.causal hg⟩

lemma rare [Cyl.API] (U) (hU : U ∈ 𝓝 (t.plan.birth y)) :
    ∀ᶠ x in 𝓝 (t.plan.B y), ∀ m, rad m = 1 → m ∉ U → WinsAt (t.get (x, y)).deck m := by
  let K : Set (V 3) := {n | rad n = 1} \ interior U
  have hK : IsCompact K := (isCompact_rad_eq 1).diff isOpen_interior
  have e : ∀ᶠ x in 𝓝 (t.plan.B y), ∀ n ∈ K, rad n = 1 →
      Winning (t.plan.d (x, y)) (t.run.edge (x, y)) n :=
    hK.eventually_forall_of_forall_eventually fun n hn =>
      h.seg.stable_win n hn.1 (fun he => hn.2 (he.symm ▸ mem_interior_iff_mem_nhds.mpr hU))
  filter_upwards [e, isOpen_Ioo.mem_nhds h.birth] with x he hx n hn hnu
  exact h.wins hx (he n ⟨hn, fun hi => hnu (interior_subset hi)⟩ hn)

/-- Assemble a sequence of seeds into the impossible bridge. We only
need seeds after the anchor; the anchor itself uses the empty set. -/
lemma blocked [Cyl.API] [BridgeAPI] (r : ℕ → ℝ)
    (hr : ∀ i, r i ∈ Ioo t.l 1) (hr0 : r 0 = t.plan.B y)
    (ht : Tendsto r beam (𝓝 (r 0)))
    (hs : ∀ i, 0 < i → ∃ K, Seed (t.get (r i, y)).scene K) : False := by
  let c (i) := t.get (r i, y)
  have hk (i) : ∃ K ⊆ (c i).scene.R, IsCompact K ∧ Weak (c i).scene.g K ∧
      (0 < i → Seed (c i).scene K) := by
    by_cases hi : 0 < i
    · obtain ⟨K, hK⟩ := hs i hi
      exact ⟨K, hK.sub, hK.compact, hK.weak, fun _ => hK⟩
    · exact ⟨∅, empty_subset _, isCompact_empty, by simp [Weak], fun e => (hi e).elim⟩
  choose K sub compact weak se using hk
  let n := t.plan.birth y
  let z : Bridge :=
    { a := t.a
      lamp := t.beacon
      b i := (c i).b
      u i := (c i).s
      f i := (c i).f
      d i := (c i).d.cyl.g
      K := K
      n := n }
  have hc (i) := h.each (hr i)
  have hd := h.ok.route.series _ h.hy
  have ec (i) : (z.deck i).cyl = (t.plan.d (r i, y)).cyl := h.cyl _
  have ef (i) : (z.deck i).f = t.run.edge (r i, y) := h.edge (hr i)
  have near : NearBirth z.deck n := by
    refine ⟨fun i => (hc i).ready.deck, ?_, ?_, ?_, visible (hc 0) hr0.le, ?_, ?_⟩
    · simp only [ec]
      exact (h.seg.cyl _ (hr 0)).reindex ht
    · simp only [ec, ef]
      exact (h.seg.edge _ (hr 0)).reindex ht
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (hd.stationary (hr 0) (hr i)).1)
    · intro U hU
      rw [hr0] at ht
      exact ht.eventually (h.rare U hU)
    · exact Nat.hyperfilter_le_atTop ((eventually_gt_atTop 0).mono se)
  apply BridgeAPI.blocked z
  refine ⟨fun i => (hc i).ready, ⟨_, _, r, hd, ht, hr, rfl⟩, h.seg.birth,
    ⟨fun i => (hc i).restored.toRetain, sub, compact, weak⟩,
    near, ⟨_, h.ok.success.echo⟩, ?_⟩
  intro hu
  apply h.ok.success.partners hu
  have ha : ((c 0).b.addr n) = t.plan.birthAddress t.run y := calc
    _ = t.run.A ((r 0, y), n) := h.ok.route.addr _ ⟨hr _, h.hy⟩ n h.seg.birth
    _ = _ := by rw [hr0]; rfl
  change t.a.b.addr t.a.f.G ((c 0).b.addr n) ∈ t.w.safe
  rw [ha]
  exact h.ok.birth _ h.hy

lemma around [Deck.API] [SeedAPI] [Cyl.API] [BridgeAPI] :
    ∀ᶠ x in 𝓝 (t.plan.B y), (t.get (x, y)).p.g.NoWeakTrap univ := by
  by_contra! hf
  have freq : ∃ᶠ x in 𝓝 (t.plan.B y), x ∈ Ioo t.l 1 ∧
      ∃ K, Seed (t.get (x, y)).scene K := by
    refine (hf.and_eventually ((isOpen_Ioo.eventually_mem h.birth).and
      h.seg.stable_outside)).mono ?_
    rintro x ⟨hn, hx, hs⟩
    have hc := h.each hx
    have ho := h.outside hx hs
    exact ⟨hx, SeedAPI.seed hc.restored hc.ready.deck (hc.proper.onto ho.away)
      (ch hc h.seg.birth) (auxLate hc ho) hn⟩
  obtain ⟨r, ht, hs⟩ := exists_seq_forall_of_frequently freq
  let u (i : ℕ) : ℝ := Nat.casesOn i (t.plan.B y) r
  apply h.blocked u
  · rintro (_|i)
    · exact h.birth
    · exact (hs i).1
  · rfl
  · exact ((tendsto_add_atTop_iff_nat 1).mp ht).mono_left Nat.hyperfilter_le_atTop
  · rintro (_|i) hi
    · exact (lt_irrefl _ hi).elim
    · exact (hs i).2

end Lane

public theorem jtAPI [Deck.API] [SeedAPI] [ReachAPI] [Cyl.API] [BridgeAPI] : API where
  result := by
    obtain ⟨D, hD, hd⟩ := eventually_iff_exists_mem.mp ReachAPI.reach
    refine ⟨D, hD, ?_⟩
    intro t ht hon y hy
    have h : Lane t y := by
      refine ⟨ht, hy, ?_⟩
      intro x hx hs
      have hm : (x, y) ∈ t.dom := ⟨hx, hy⟩
      apply (hd _ (hon _ hm) (ht.each _ hm).ready.deck rfl).2
      have ed : (t.get (x, y)).d = t.plan.d (x, y) := congrFun ht.backs _
      have ef : (t.get (x, y)).deck.f = t.run.edge (x, y) := ht.route.edge _ hm
      change (t.get (x, y)).d.Easy (t.get (x, y)).deck.f
      rwa [ef, ed]
    obtain ⟨a, r, ⟨ha, hr⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h.around
    refine ⟨r, hr, fun x hx hxr => ?_⟩
    rcases le_total x (t.plan.B y) with hb | hb
    · exact h.early hx hb
    · exact hs (show x ∈ Ioo a r from ⟨ha.trans_le hb, hxr⟩)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.JT.jtAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
