module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ContinuationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEHAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Produce
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Conceal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.SeedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Slice.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Settling

/-!
# Assembling an experiment

Combines the individual-case argument with both family arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

section
namespace Physical
open SmoothBranching
open Set Filter SmoothBranching.Lor
open scoped Topology

/-! ## Restoring to the maximal development -/

public theorem restoration [PathTheory] [PushAPI] [Deck.API] [RetainAPI]
    [Provisions.API] [Setup.API] : RestoreAPI where
  build {a v b f m} h := by
    obtain ⟨s, hs⟩ := Provisions.API.input h
    have ready := Setup.ready hs
    have retain := ready.deck.retain
    have restore : s.scene.Restore f :=
      { retain, ready.morning with
        vacuum := ready.vacuum.mono retain.openR inter_subset_right
        sourced := ready.sourced }
    obtain ⟨p, r⟩ := RetainAPI.restore restore
    exact ⟨s, p, ready, r⟩

/-!
## Assembling one spacetime

The geometric conclusions, except for two issues left to family arguments:
trap exclusion and (for concealment) the curvature bound.
-/
namespace Case

structure Progress {a : Hearth} {beacon : Law.Beacon} (c : Case a beacon)
    (j : ℕ) (x B C : ℝ) : Prop extends c.OK x B C where
  finish : (C < x → ∃ K, ∀ q ∈ c.sol.sky.visible, |c.sol.g.kretsch q| ≤ K) →
    c.sol.Valid j c.f x B C
  easy : x < C → c.d.Easy c.b.f → c.p.g.NoWeakTrap univ → c.sol.Easy

lemma scri {S : Scene} {D : Deck S} (h : D.Ok) {y}
    (hy : y ∈ S.D \ S.R) : y ∈ S.scri :=
  ⟨h.DA hy.1, fun hw => hy.2 ⟨hy.1, hw⟩⟩

lemma dark [Barrier.SeedAPI] {S : Scene} {D : Deck S} {p : Place S.N} {f : News}
    (r : S.Restored p f) (d : D.Ok) {P : Mfd 2} {i : P → p.M}
    (wt : p.g.WeakTrap univ P i) (ret : range i ⊆ p.e '' S.R) :
    range i ⊆ (D.sky p).black univ := by
  rintro q hq
  refine ⟨trivial, ?_⟩
  rintro ⟨x, ⟨hx, y, hy, c⟩, rfl⟩
  exact Barrier.SeedAPI.dark r d wt ret x hx hq y ⟨hy.1, scri d hy⟩ (c.mono d.DA)

lemma safe [Barrier.SeedAPI] {S : Scene} {D : Deck S} {p : Place S.N} {f : News}
    (r : S.Restored p f) (d : D.Ok) :
    p.g.NoWeakTrap (D.sky p).visible := by
  rintro ⟨P, i, wt⟩
  have ret : range i ⊆ p.e '' S.R := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, hx, e⟩ := wt.mem q
    exact ⟨x, hx.1, e⟩
  obtain ⟨q⟩ := wt.nonempty
  exact (dark r d { wt with mem := fun _ => trivial } ret ⟨q, rfl⟩).2 (wt.mem q)

lemma weak {M : Mfd 4} {g : Lor M} {i} (s : TrappedSphere g univ i) :
    g.WeakTrap univ (sph 2) i :=
  ⟨inferInstance, isCompact_univ, sph.reg _ _, s.cd, s.mem, s.spacelike,
    fun _ _ a b c d => (s.trap _ _ a b c d).le⟩

section

variable [PathTheory] [PushAPI] [LimitAPI] [GeoAPI] [NormalAPI] [KAPI] [Fan.API]
variable {a : Hearth} {v : Law.Beacon} {c : Case a v} {x B C : ℝ}

/-- Up to birth, the unique-arrival obstruction kills any late horizon,
hence the whole horizon by the ruling from early to late. -/
lemma visible
    (ready : c.s.Ready c.f c.d.cyl.g)
    (restored : c.scene.Restored c.p c.f)
    (phase : c.d.Phase c.b.f x B C)
    (sight : c.deck.Sight c.p c.d x C)
    (hx : x ≤ B) : c.sol.R ⊆ c.sol.sky.visible := by
  have hxc : x < C := hx.trans_lt phase.lt
  refine sight.signal.visible_of_no_hor restored.mg.choose_spec.connected.isPreconnected ?_
  rintro ⟨q, hq⟩
  have base : EH.Base c.deck c.p c.f := ⟨restored, ready.emission, sight.signal⟩
  obtain ⟨y, ⟨hy, he⟩, -⟩ := base.reach (sight.tip hxc.le) hq
  have hl : y ∈ c.scene.L := (ready.deck.RA hy.2).resolve_left he
  have rim := (sight.hor_late hl he).mp hy
  exact (Fan.API.empty (sight.base hxc) (phase.single hx)).subset rim

lemma conclude [EmissionAPI] [Deck.SkyAPI] [Area.API] [Attachment.CanonicalAPI]
    [Barrier.SeedAPI]
    {j : ℕ} (ready : c.s.Ready c.f c.d.cyl.g)
    (restored : c.scene.Restored c.p c.f)
    (mg : c.p.g.MG univ c.σ)
    (proper : c.deck.Proper c.p)
    (phase : c.d.Phase c.b.f x B C)
    (sight : c.deck.Sight c.p c.d x C)
    (eh : EH.Consequences c.deck c.p x C)
    (away : c.d.Easy c.b.f → c.deck.Away c.scene.R)
    (ext : DistinctExtensions c.p.g univ (range c.σ) j) :
    c.Progress j x B C := by
  have all := visible ready restored phase sight
  have em : Emission c.sol.g c.sol.R c.sol.a c.sol.γ :=
    EmissionAPI.map ready.emission (restored.vacuum.toRegular.of_le (by decide))
      (mg.toRegular.of_le (by decide)) (restored.iso.of_le (by decide))
  refine
    { ready, restored, proper, phase, sight
      easy := fun h d t => ⟨t, eh.incomplete h (away d)⟩
      all_visible := ?_
      finish := fun bound => ?_ }
  · intro hx q hq
    obtain ⟨_, r, hr, hqr⟩ := (sight.signal.map_visible hq).mp (all hx (mem_univ _))
    exact ⟨r, ⟨hr.1, scri ready.deck hr⟩, hqr⟩
  refine
    { mg
      retarded := restored.retarded
      past := restored.complete
      emission := em
      attachment := Attachment.CanonicalAPI.valid sight.signal sight.separated
        ready.deck.sound sight.shield ?_
      chart3 := ready.deck.chart3
      extensions := ext
      visible_slice := Area.API.visible restored.retarded sight.signal.past_visible sight.black
      cofinal := Area.API.cofinal mg.toRegular mg.cauchy
      visible := all
      interior_black := fun h => sight.signal.black_of_hor ?_
      middle_area := fun h =>
        ⟨fun _ => (Area.API.small mg.toRegular (sight.signal.horizonW sight.compact)).finite
            (mg.toRegular.of_le (by decide)),
          (Fan.API.large (sight.base h.2) (phase.gap h) ready.deck.R_pos sight.iso
            sight.rim sight.escape mg.toGoodOn).late⟩
      final_area := ?_
      finite := sight.finite
      complete := fun h => (sight.full h).1
      first_light := fun _ _ _ => sight.signal.light
      exposed := sight.exposed
      approach := fun _ => sight.approach
      hidden := fun h => sight.signal.hidden em (bound h)
      bounded := bound
      safe := safe restored ready.deck
      trapped := ?_ }
  · rcases le_or_gt C x with le|lt
    · exact .inl ⟨le.not_gt, sight.full le⟩
    · exact .inr ⟨_, _, sight.extra (eh.account lt)⟩
  · rcases le_or_gt C x with le|lt
    · exact eh.black le
    obtain ⟨z, hz⟩ := Fan.API.made (sight.base lt) (phase.gap ⟨h, lt⟩)
    obtain ⟨y, hy, -⟩ := sight.signal.image_hor.symm ▸ sight.rim hz
    exact ⟨y, hy⟩
  · intro h
    obtain ⟨L, q, settling, horizon, late⟩ := eh.late h
    have a := Area.API.area mg.toVacuum mg.cauchy horizon late
    exact ⟨L, q, settling, settling.sectorial.finite,
      a.sup_eq (mg.toRegular.of_le (by decide)) settling.sectorial⟩
  · intro h
    obtain ⟨i, s, ret⟩ := eh.trapped h
    exact ⟨i, s, dark restored ready.deck (weak s) ret⟩

end

end Case

/-! ## Assembling a team -/

open SmoothBranching.World SmoothBranching.World.Panel in
open scoped ContDiff in
/-- A common region for experiments with fixed early data. -/
lemma Team.OK.common [CurvatureAPI] {t : Team} (h : t.OK) :
    ∃ X : Source, ∀ z ∈ t.dom, X.Embeds (t.exp.sol z) ∞ := by
  let X : Source :=
    ⟨⟨flat 4, Lor.ofSlice t.a.c.gi, interior iCoords⟩, t.beacon.emit, t.beacon.a⟩
  have reg : (Lor.ofSlice t.a.c.gi).Regular ∞ (interior iCoords) := by
    refine Lor.regular_of_locally reg_flat isOpen_interior ?_
    intro p hp
    have hboth := i_iff.mp (interior_subset hp)
    exact regular_near (h.hearth.fuel.payload.smooth _ hboth.1 (hboth.2.trans zero_le_one))
  refine ⟨X, fun z hz => ?_⟩
  have hc := h.each z hz
  have i := hc.ready.isoI
  have iso := hc.restored.iso.comp (i.maps (fun _ hx => Scene.dawnR _ (i.mapsTo hx)))
  have full := (iso.of_le (by decide : (1 : ℕ∞ω) ≤ 40)).upgrade
    (by decide) reg hc.restored.regularM
  have cv : Convex ℝ iCoords := by
    intro x hx y hy a b ha hb ab
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    change rad (a • sp x + b • sp y) ≤ rim
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (convex_Iic rim) hx.2 hy.2 ha hb ab
  have e := h.beacon.emitter true
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr e.neg
  have conn := cv.interior.isConnected ⟨_, e.mem s hs⟩
  exact ⟨reg, conn, rfl, _, full, fun d u hu => ⟨(h.beacon.emitter d).mem u hu, rfl⟩⟩

lemma phase {d : Backdrop} {f x B C m} (h : Optics.Regime d f x B C m)
    (hl : B < C) (hm : rad m = 1) : d.Phase f x B C where
  lt := hl
  edge := h.edge
  single := h.single
  gap hx := h.gap hx.1 hx.2
  short := h.escape
  long hx n hn := by
    rcases hx.lt_or_eq with hx'|hx'
    · exact (h.strict hx n hn (.inl hx')).le
    · by_cases he : n = m
      · rw [he, h.touch hx'.symm]
      · exact (h.strict hx n hn (.inr he)).le
  contact hx := ⟨m, hm, fun n hn =>
    ⟨fun he => by_contra fun hne => (h.strict hx.ge n hn (.inr hne)).ne he,
      fun he => he ▸ (h.touch hx).symm⟩⟩
  deep hx n hn := h.strict hx.le n hn (.inl hx)

/-- Fill out function values outside the parameter domain. Keep given Ferry
coordinates everywhere, for ease using family smoothness. -/
lemma dummy (a : Hearth) (v : Law.Beacon) (b : Pulse.Ferry)
    (d : Backdrop) (f : News) :
    ∃ c : Case a v, c.b = b ∧ c.d = d ∧ c.f = f := by
  let m := Lor.ofSlice (0 : V 4 → Mat 4 4)
  let e := OpenPartialHomeomorph.refl (V 4)
  let s : Setup a v b := ⟨⟨flat 4, m, 0⟩, ⟨e, e, e⟩, ⟨e, e⟩⟩
  exact ⟨⟨b, d, f, s, ⟨flat 4, m, id⟩, fun _ => (0 : V 4)⟩, rfl, rfl, rfl⟩

lemma finish [CurvatureAPI] {t : Team} {j : ℕ}
    (h : t.OK)
    (cases : ∀ z ∈ t.dom, (t.get z).Progress j z.1 (t.plan.B z.2) (t.plan.C z.2))
    (bound : ∀ z ∈ t.dom, t.plan.C z.2 < z.1 →
      ∃ K, ∀ q ∈ (t.get z).sol.sky.visible, |(t.get z).sol.g.kretsch q| ≤ K)
    (safe : ∀ y ∈ t.disk, ∃ r > t.plan.B y, ∀ x ∈ Ioo t.l 1, x < r →
      (t.get (x, y)).p.g.NoWeakTrap univ) :
    t.exp.Valid j t.l t.disk (fun z => (t.get z).f) where
  order y hy := let s := h.scenario.segment y hy; ⟨s.left, s.between, s.right⟩
  solutions z hz := (cases z hz).finish (bound z hz)
  common := h.common
  easy y hy := by
    have s := h.scenario.segment y hy
    obtain ⟨r, hr, htrap⟩ := safe y hy
    obtain ⟨l, u, hi, hout⟩ := mem_nhds_iff_exists_Ioo_subset.mp s.stable_outside
    refine ⟨min (t.plan.C y) (min r u),
      lt_min s.between (lt_min hr hi.2), fun x hx hxlt => ?_⟩
    obtain ⟨hc, hr, hu⟩ : x < t.plan.C y ∧ x < r ∧ x < u := by
      rw [← lt_min_iff, ← lt_min_iff]
      exact hxlt
    refine (cases (x, y) ⟨hx, hy⟩).easy hc ?_ (htrap x hx hr)
    have he : (t.get (x, y)).d = t.plan.d (x, y) := congrFun h.backs (x, y)
    rw [he, h.route.edge (x, y) ⟨hx, hy⟩]
    rcases le_or_gt x (t.plan.B y) with le|lt
    · exact (s.phase x hx).outside le
    · exact hout ⟨hi.1.trans lt, hu⟩

/-! ## Production -/

variable
    [PathTheory] [PushAPI] [LimitAPI] [GeoAPI] [NormalAPI] [KAPI] [EmissionAPI]
    [Deck.SkyAPI] [RestoreAPI] [ProperAPI] [ReachAPI] [ContinuationAPI]
    [Deck.SightAPI] [EH.API] [Fan.API] [Area.API] [Attachment.CanonicalAPI]
    [Barrier.SeedAPI]

namespace Case

lemma produce : ∃ D ∈ Backdrop.spinning, ∀ {j : ℕ} {a : Hearth}
    {beacon : Law.Beacon} {b : Pulse.Ferry} {d : Backdrop} {f : News} {x B C : ℝ},
    200 ≤ j → a.c.lam = 0 → CoreOut.Windowable a.c j →
    d ∈ D → d.Phase b.f x B C → Provisions a beacon b f d.cyl.g →
    ∃ s : Setup a beacon b, ∃ p σ, Progress ⟨b, d, f, s, p, σ⟩ j x B C := by
  obtain ⟨U, hU, makeSight⟩ := Deck.SightAPI.sight
  obtain ⟨V, hV, consequences⟩ := EH.API.consequences
  refine ⟨_, inter_mem (inter_mem hU hV) (Backdrop.spinning_le ReachAPI.reach), ?_⟩
  intro j a v b d f x B C hj hzero high hd phase h

  -- Restore to the maximal development.
  obtain ⟨s, p, ready, r⟩ := RestoreAPI.build h
  obtain ⟨σ, mg⟩ := r.mg

  -- Properness and visibility.
  obtain ⟨access, outside⟩ := hd.2 ready.deck rfl
  have proper := ProperAPI.proper r ready.emission ready.deck access
  have sight := makeSight hd.1.1 rfl phase ready.deck r ready.emission proper
  have eh := consequences hd.1.2 rfl phase ready.deck r ready.emission proper sight

  -- Continue.
  have ext := ContinuationAPI.distinct hj hzero high ready r mg proper
  exact ⟨s, p, σ, conclude ready r mg proper phase sight eh (fun h => (outside h).away) ext⟩

end Case

public theorem build [CurvatureAPI]
    [Law.ConcealAPI] [JT.API] [Slice.API] : ProduceAPI where
  experiment := by
    -- Combine requests on the backdrop.
    obtain ⟨D, hD, prod⟩ := Case.produce
    obtain ⟨D₁, hD₁, law⟩ := Law.ConcealAPI.result
    obtain ⟨D₂, hD₂, safe⟩ := JT.API.result
    refine ⟨D ∩ (D₁ ∩ D₂), inter_mem hD (inter_mem hD₁ (Backdrop.spinning_le hD₂)), ?_⟩
    intro j w a l disk R S f B hj ha hzero cert high hw ho hne box shape hS late birth cloak route
    obtain ⟨beacon, hb⟩ := hw.beacon

    -- Run each case.
    let Ω := Ioo l 1 ×ˢ disk
    have one (z) : ∃ c : Case a beacon, c.b = B z ∧ c.d = S.d z ∧ c.f = f z ∧
        (z ∈ Ω → c.Progress j z.1 (S.B z.2) (S.C z.2)) := by
      by_cases hz : z ∈ Ω
      · have seg := hS.segment _ hz.2
        have ph : (S.d z).Phase (B z).f z.1 (S.B z.2) (S.C z.2) := by
          rw [route.edge _ hz]
          exact phase (seg.phase _ hz.1) seg.between seg.contact
        have prov : Provisions a beacon (B z) (f z) (S.d z).cyl.g :=
          ⟨ha, route.available _ hz, route.matchAP _ hz, route.reads _ hz, cert,
            hb.toLive, hw.steep, route.finale _ hz, ⟨ph.edge.out, ph.edge.time, ph.edge.val,
            fun n hn => (ph.edge.smooth n hn).of_le (by decide)⟩⟩
        obtain ⟨s, p, σ, ok⟩ := prod hj hzero high (late _ hz).1 ph prov
        exact ⟨_, rfl, rfl, rfl, fun _ => ok⟩
      · obtain ⟨c, e₁, e₂, e₃⟩ := dummy a beacon (B z) (S.d z) (f z)
        exact ⟨c, e₁, e₂, e₃, fun h => (hz h).elim⟩

    -- Recognize a team.
    choose get eB ed ef ok using one
    let t : Team := ⟨a, beacon, w, R, S, l, disk, get⟩
    have news : (fun z => (t.get z).f) = f := funext ef
    have ferry : (fun z => (t.get z).b) = B := funext eB
    have ht : t.OK :=
      ⟨ha, hzero, cert, hw, hb, ⟨ho, hne⟩, shape, box, hS, birth, cloak, funext ed,
        by rw [news, ferry]; exact route, fun z hz => (ok z hz).toOK⟩
    have on : t.On (D₁ ∩ D₂) := by
      intro z hz
      change (get z).d ∈ _
      rw [ed]
      exact (late _ hz).2

    -- Apply the family arguments.
    obtain ⟨laws, bound⟩ := law t ht (fun z hz => (on z hz).1)
    have done := finish ht ok bound (safe t ht (fun z hz => (on z hz).2))
    rw [news] at done
    refine ⟨t.exp.sol, done, laws, ?_⟩

    -- Read ADM momentum.
    intro z hz P zeroTT arrives
    have each := ht.each z hz
    apply Slice.read each.ready each.restored
    rw [show (t.get z).b = B z from eB z]
    exact arrives

end Physical
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.restoration
attribute [scoped instance] BlackHoleFormation.Physical.build
end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
