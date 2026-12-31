module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalClosedRelation
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalInvariant
import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalCanonicalEndpoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.VIPhysicalCanonicalRuling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalCanonicalFlare
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalForever
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalTrim

/-!
# Canonical Scri: maximality proof and providers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching

set_option autoImplicit false

/-!
## Continuing the identification

Common blazing launches are open among those blazing through a competitor
and form a nonempty subset by the spatial-end representation condition and
the shield. By connectedness, it suffices that a limit launch (still
blazing through the competitor) also arrives at our boundary. We set up
that limit question here; it admits two rather different answers depending
on completeness of null infinity.
-/

section
namespace Attachment
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N X : Mfd 4}

/-- Miss a whole future. In the external comparison K may be a
compact set in the full spacetime rather than just the tail. -/
def Origin (b : Bridge M X) (g : Lor M) (U : Set M) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ y ∈ b.scri, ∀ x ∈ b.P, b.h.Causal b.D x y → b.map x ∉ g.future U K

lemma origin [PathTheory] [PushAPI]
    {g : Lor M} {U : Set M} {b : Bridge M X} (hb : b.End g U) : Origin b g U := by
  intro K hk ck
  obtain ⟨y, hy, avoid⟩ := hb.represents K hk ck
  refine ⟨y, hy, ?_⟩
  rintro x hx k ⟨_, hz, c⟩
  obtain ⟨_, hw, rfl⟩ := hb.past c (mem_image_of_mem _ hx)
  exact avoid _ hw hz (((hb.bridge.map_causal hw hx).mp c).trans k)

/-- One side (`a`, left) is the candidate canonical infinity; `b`, right,
is any competitor. Adjacent claims use the two hinted finite/complete
eventualities; this base case records hypotheses common to both. -/
structure Trial (g : Lor M) (R : Set M) (a : Attachment M N) (b : Bridge M X) : Prop where
  s : a.Signal g R
  sound : a.Sound
  shield : ∃ U, a.ExternalShield g U R ∧ Origin b g U
  hb : b.End g R

namespace Trial

variable [Nonempty N] [Nonempty X]

/-- Limit launch of the continuation problem. -/
structure Limit (a : Attachment M N) (b : Bridge M X)
    (p : Tangent M) (q : Tangent X) : Prop where
  flare : b.Flare p q
  limit : p ∈ closure (a.flame ∩ b.flame)

variable {g : Lor M} {R : Set M} {a : Attachment M N} {b : Bridge M X}
  {p : Tangent M} {q : Tangent X}

variable (t : Trial g R a b) [GeoAPI]
include t

section Continuation

lemma escapes (fl : b.Flare p q) (run : a.Runs g R p)
    {x} (hx : x ∈ a.P) :
    ¬ Tendsto (a.g.pos a.P (a.liftRay p)) atTop (𝓝 x) := by
  obtain ⟨U, hu, sep⟩ := t.hb.separated (t.s.iso.mapsTo hx) fl.face
  have right := fl.runs t.hb.bridge t.s.spacetime
  have lim : Tendsto (fun u => b.pick (g.pos R p u)) atTop (𝓝[b.P] q.base) :=
    tendsto_nhdsWithin_iff.mpr ⟨fl.limit t.hb.bridge t.s.spacetime,
      (eventually_ge_atTop 0).mono fun _ ht => t.hb.bridge.pick_mem (right.path ht)⟩
  intro tend
  obtain ⟨u, un, hz, he⟩ := ((eventually_ge_atTop 0).and
    ((lim.eventually sep).and (tend (t.s.iso.continuousAt hx hu)))).exists
  apply hz
  rw [t.hb.bridge.map_pick (right.path un), ← t.s.bridge.map_pick (run.path un),
    run.pos t.s.bridge t.s.spacetime un]
  exact he

omit [Nonempty X] in
lemma flame [ConnectAPI] [CurvatureAPI] (run : a.Runs g R p)
    {y} (hy : y ∈ a.scri)
    (tend : Tendsto (a.g.pos a.P (a.liftRay p)) atTop (𝓝 y)) :
    p ∈ a.flame := by
  have r := run.ray t.s.bridge
  rw [← Collar.sky_upper (run.lift_life t.s.bridge t.s.spacetime)] at tend
  obtain ⟨_, _, bl⟩ := t.sound.blaze r.1 r.2.causal hy tend
  exact ⟨_, run.mem, bl⟩

variable [PathTheory] [LimitAPI]

omit [Nonempty X] in
lemma visible {z} (fl : a.Flare p z) {u} (hu : 0 ≤ u) :
    g.pos R p u ∈ a.visible := by
  have m := (fl.runs t.s.bridge t.s.spacetime).path hu
  exact ⟨_, t.s.seen_of_causal (t.s.bridge.pick_mem m) fl.face
    (fl.reaches t.s.bridge t.s.spacetime hu), t.s.bridge.map_pick m⟩

lemma visible_limit (h : Limit a b p q) {u} (hu : 0 ≤ u) :
    g.pos R p u ∈ closure a.visible := by
  have life : g.Lives R p u := (h.flare.runs t.hb.bridge t.s.spacetime).life hu
  let := mem_closure_iff_nhdsWithin_neBot.mp h.limit
  have lt := (life.continuousAt_pos t.s.spacetime).tendsto.comp
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := a.flame ∩ b.flame))).prodMk_nhds
      tendsto_const_nhds)
  refine isClosed_closure.mem_of_tendsto lt ?_
  filter_upwards [self_mem_nhdsWithin]
  rintro _ ⟨⟨_, fl⟩, _⟩
  exact subset_closure (t.visible fl hu)

lemma runs (h : Limit a b p q) : a.Runs g R p := by
  have right := h.flare.runs t.hb.bridge t.s.spacetime
  exact ⟨right.light, right.life, fun _ hu => t.s.closure_visible
    ⟨t.visible_limit h hu, Lor.mapsTo_pos (right.life hu)⟩⟩

lemma limit_seen (h : Limit a b p q) :
    MapsTo (a.g.pos a.P (a.liftRay p)) (Ici 0) (closure a.seen) := by
  intro u hu
  have m := (t.runs h).path hu
  rw [← (t.runs h).pos t.s.bridge t.s.spacetime hu,
    ← t.s.bridge.map_closure_visible (t.s.bridge.pick_mem m), t.s.bridge.map_pick m]
  exact t.visible_limit h hu

section
variable [PushAPI]

lemma transfer_causal {x v} (L : a.Flare p v) (H : b.Flare p q)
    (hx : x ∈ b.patch) (k : b.h.Causal b.D (b.pick x) q.base) :
    x ∈ a.patch ∧ a.h.Causal a.D (a.pick x) v.base := by
  obtain ⟨u, hu, eu⟩ := t.s.frame.image.symm.subset L.face
  suffices a.sends x u by
    obtain ⟨_, _, hz, rfl, c⟩ := this
    rw [t.s.bridge.pick_map hz, ← eu]
    exact ⟨mem_image_of_mem _ hz, c⟩
  by_contra n
  have xr := t.hb.bridge.patch_sub hx
  have ev : ∀ᶠ z in 𝓝 x, ¬a.sends z u :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (t.s.eventually_not_sends xr hu n)
  have g := t.s.spacetime.toGoodOn
  obtain ⟨z, zx, m, ne⟩ := ((g.frequent_chron (t.s.spacetime.isOpen.mem_nhds xr)).2.and_eventually
    ((t.hb.bridge.patch_open.eventually_mem hx).and ev)).exists
  obtain ⟨m', c⟩ := Bridge.transfer_chron t.hb.bridge t.s.bridge t.s.spacetime H L m
    (t.hb.bridge.outflow.pushUp.left ((t.hb.bridge.pick_chron g m hx).mpr zx) k)
  exact ne ⟨hu, _, t.s.bridge.pick_mem m', t.s.bridge.map_pick m',
    eu.symm ▸ c.causal t.s.continuous⟩

lemma transfer {p' q' v v'} (L : a.Flare p v) (H : b.Flare p q)
    (L' : a.Flare p' v') (H' : b.Flare p' q') (k : b.h.Causal b.D q.base q'.base) :
    a.h.Causal a.D v.base v'.base := by
  refine t.s.closed.limit L.face.1 L'.face.1 (L.limit t.s.bridge t.s.spacetime)
    tendsto_const_nhds ?_
  exact (eventually_ge_atTop 0).frequently.mono fun _ hu =>
    (t.transfer_causal L' H' ((H.runs t.hb.bridge t.s.spacetime).path hu)
      ((H.reaches t.hb.bridge t.s.spacetime hu).trans k)).2

end

variable [ConnectAPI] [CurvatureAPI]

/-- Competitor endpoint unreachable from the shield has an arrival by
some ray. This ray can have no causal point in the future of the shield
and thus arrives in both collars. -/
lemma first :
    ∃ w q, b.Blaze w q ∧ b.pushRay w ∈ a.flame := by
  obtain ⟨U, ⟨K, hk, cmp, away, ends⟩, start⟩ := t.shield
  obtain ⟨y, hy, avoid⟩ := start K hk cmp
  obtain ⟨_, tar⟩ := t.hb.collar.exists_target hy
  obtain ⟨w, bl⟩ := t.hb.collar.cover tar
  refine ⟨_, _, bl, ?_⟩
  let p := b.pushRay w
  have fl := t.hb.bridge.push_flare bl
  have right := fl.runs t.hb.bridge t.s.spacetime
  have ok {u} (hu : 0 ≤ u) : g.pos R p u ∉ g.future U K := by
    rw [← t.hb.bridge.map_pick (right.path hu)]
    exact avoid _ (t.hb.bridge.pick_mem (right.path hu)) (fl.reaches t.hb.bridge t.s.spacetime hu)
  have left : a.Runs g R p :=
    ⟨right.light, right.life, fun _ hu => by_contra fun n =>
      ok hu (away ⟨Lor.mapsTo_pos (right.life hu), n⟩)⟩
  have ray : a.h.Ray a.P (a.g.pos a.P (a.liftRay p)) :=
    ⟨left.lift_causal t.s.bridge t.s.spacetime, left.lift_path t.s.bridge t.s.spacetime,
      fun _ hx => t.escapes fl left hx⟩
  have off (u) (hu : 0 ≤ u) : a.map (a.g.pos a.P (a.liftRay p) u) ∉ g.future U K := by
    rw [← left.pos t.s.bridge t.s.spacetime hu, t.s.bridge.map_pick (left.path hu)]
    exact ok hu
  obtain ⟨_, hy, tend⟩ := ends _ ray off
  exact t.flame left hy tend

/-- If continuation fails, the unsuccessful ray leaves the past of any compact
set such as a late cut (otherwise it would arrive, by diamond compactness). -/
lemma leave (fl : b.Flare p q) (left : a.Runs g R p) (bad : p ∉ a.flame)
    {K : Set N} (cmp : IsCompact K) (kd : K ⊆ a.D) :
    ∃ u, 0 ≤ u ∧ a.pick (g.pos R p u) ∉ a.h.past a.D K := by
  by_contra! k
  let γ := a.g.pos a.P (a.liftRay p)
  have ca := left.lift_causal t.s.bridge t.s.spacetime
  have m : MapsTo γ (Ici 0) a.D :=
    (left.lift_path t.s.bridge t.s.spacetime).mono_right t.s.subset
  have cp := t.s.gh.diamond isCompact_singleton (singleton_subset_iff.mpr (m self_mem_Ici)) cmp kd
  obtain ⟨x, hx, lim⟩ := t.s.gh.strong.tendsto_upper ca ordConnected_Ici m cp
    (inter_subset_left.trans future_subset) (by
      rw [upperEnd_Ici]
      exact (eventually_ge_atTop 0).frequently.mono fun u hu =>
        ⟨⟨_, rfl, ca.causal_of_le m hu Icc_subset_Ici_self⟩,
          left.pos t.s.bridge t.s.spacetime hu ▸ k u hu⟩)
  rw [upperEnd_Ici] at lim
  exact bad (t.flame left ⟨future_subset hx.1, fun hp => t.escapes fl left hp lim⟩ lim)

variable [PushAPI]

/-- Common arrival is a property of the right endpoint, not the ray.
In fact if an arrival endpoint precedes a common one, then that entire
ray stays (also on the left) in the past of a common endpoint. -/
lemma share {p' q'} (f : b.Flare p q) (H : b.Flare p' q')
    (k : b.h.Causal b.D q.base q'.base) (success : p' ∈ a.flame) : p ∈ a.flame := by
  obtain ⟨_, L⟩ := success
  have right := f.runs t.hb.bridge t.s.spacetime
  have near {u} (hu : 0 ≤ u) := t.transfer_causal L H (right.path hu)
    ((f.reaches t.hb.bridge t.s.spacetime hu).trans k)
  by_contra n
  have left : a.Runs g R p := ⟨right.light, right.life, fun _ hu => (near hu).1⟩
  obtain ⟨_, hu, out⟩ := t.leave f left n isCompact_singleton (singleton_subset_iff.mpr L.face.1)
  exact out ⟨_, rfl, (near hu).2⟩

lemma inclusion (close : ∀ p q, Limit a b p q → p ∈ a.flame) :
    b.flame ⊆ a.flame := by
  rintro p ⟨q, fl⟩
  rw [← t.hb.bridge.push_lift fl.mem]
  refine t.hb.collar.propagate t.hb.connected.isPreconnected (fun w => b.pushRay w ∈ a.flame)
    ?_ (fun _ _ _ _ l r e => t.share (t.hb.bridge.push_flare r)
      (t.hb.bridge.push_flare l) (by rw [e]; exact .refl r.target.face.1)) t.first fl.blaze
  intro w q bl
  have lim : Tendsto b.pushRay (𝓝[b.rays] w) (𝓝 (b.pushRay w)) :=
    (t.hb.bridge.push_cont bl.ray.1).continuousWithinAt
  have ok : ∀ᶠ r in 𝓝[b.rays] w, b.pushRay r ∈ b.flame := by
    filter_upwards [bl.eventually_blaze t.hb.collar]
    rintro _ ⟨_, bl⟩; exact (t.hb.bridge.push_flare bl).flame
  by_cases l : b.pushRay w ∈ a.flame
  · have light : ∀ᶠ r in 𝓝[b.rays] w, Light g (b.pushRay r) := by
      filter_upwards [ok]; rintro _ ⟨_, k⟩; exact k.light t.hb.bridge
    obtain ⟨_, k⟩ := l
    exact ((tendsto_nhdsWithin_iff.mpr ⟨lim, light⟩).eventually (k.stable t.s.bridge)).mono
      fun _ z => iff_of_true z k.flame
  · have n : b.pushRay w ∉ closure (a.flame ∩ b.flame) :=
      fun c => l (close _ _ ⟨t.hb.bridge.push_flare bl, c⟩)
    filter_upwards [ok, lim.eventually (isClosed_closure.isOpen_compl.eventually_mem n)] with _ m z
    exact iff_of_false (fun l => z (subset_closure ⟨l, m⟩)) l

end Continuation

/-!
## Comparison with a finite last cut

Two exclusions. A transverse endpoint does not admit the "thin"
behavior: transverse timelike paths run arbitrarily long. And if the
endpoint is at a cut, use the strength of the larger collar to vary it
beyond the cut -- the varied ray would have to remain in the pre-cut
region, a contradiction.
-/

section Short

section
variable [PathTheory] [LimitAPI] [PushAPI]

lemma thick (h : Limit a b p q) :
    ¬ a.Thin (a.g.pos a.P (a.liftRay p)) := by
  -- x (in the left collar) would be chronologically before q (on the right).
  rintro ⟨x, hx, before, f, bound⟩
  have L := t.runs h
  have H := h.flare.runs t.hb.bridge t.s.spacetime
  have m : a.map x ∈ b.patch ∧ b.h.Chron b.D (b.pick (a.map x)) q.base := by
    obtain ⟨u, hu, k⟩ := ((eventually_ge_atTop 0).and before).exists
    rw [← L.pos t.s.bridge t.s.spacetime hu] at k
    have lm := L.path hu
    have hx' : a.map x ∈ a.patch := mem_image_of_mem _ hx
    have ch : g.Chron R (a.map x) (g.pos R p u) :=
      (t.s.bridge.pick_chron t.s.spacetime.toGoodOn hx' lm).mp (by
        rw [t.s.bridge.pick_map hx]; exact k.mono t.s.subset)
    have mz := t.hb.past (ch.causal t.s.spacetime.toGoodOn) (H.path hu)
    exact ⟨mz, t.hb.bridge.outflow.pushUp.left
      ((t.hb.bridge.pick_chron t.s.spacetime.toGoodOn mz (H.path hu)).mpr ch)
      (h.flare.reaches t.hb.bridge t.s.spacetime hu)⟩
  -- A transverse timelike path ending at q has infinite length. Every point
  -- on a tail of it is between x and some point arbitrarily late on the ray.
  have out := t.hb.bridge.outflow
  obtain ⟨z, forever, lim, ev⟩ := out.forever t.hb.same.symm
    (fun _ hd pos => t.hb.conformal _ (t.hb.collar.mem_pos hd pos))
    h.flare.face.1 (t.hb.collar.zero h.flare.face)
  let y := b.map ∘ z
  have mem := ev.mono fun _ k => t.hb.bridge.phys_of_chron k
  have long : g.Forever y := forever.map t.hb.iso.toLocalIso mem
  have lim' : Tendsto z atTop (𝓝[b.D] q.base) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, ev.mono fun _ k => k.left_mem⟩
  have limray : Tendsto (fun u => b.pick (g.pos R p u)) atTop (𝓝[b.D] q.base) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.flare.limit t.hb.bridge t.s.spacetime,
      (eventually_ge_atTop 0).mono fun _ hu => t.hb.subset (t.hb.bridge.pick_mem (H.path hu))⟩
  have between : ∀ᶠ s in atTop, g.Causal R (a.map x) (y s) ∧
      ∀ᶠ u in atTop, g.Causal R (y s) (g.pos R p u) := by
    filter_upwards [ev, mem, lim'.eventually (out.eventually_right m.2)] with s k hz k'
    have hy : y s ∈ b.patch := mem_image_of_mem _ hz
    have eq : b.pick (y s) = z s := t.hb.bridge.pick_map hz
    refine ⟨(t.hb.bridge.pick_causal m.1 hy).mp ?_, ?_⟩
    · rw [eq]; exact k'.causal t.hb.continuous
    filter_upwards [eventually_ge_atTop 0, limray.eventually (out.eventually_right k)] with u hu kk
    apply (t.hb.bridge.pick_causal hy (H.path hu)).mp
    rw [eq]; exact kk.causal t.hb.continuous
  have inL : ∀ᶠ s in atTop, y s ∈ a.patch := by
    filter_upwards [between] with s bt
    obtain ⟨_, k, hu⟩ := (bt.2.and (eventually_ge_atTop 0)).exists
    exact t.s.past k (L.path hu)
  -- Pull the path back to the left: bound would apply all along it.
  have pull {x y} (hx : x ∈ a.patch) (hy : y ∈ a.patch) (k : g.Causal R x y) :
      a.h.Causal a.P (a.pick x) (a.pick y) :=
    t.s.bridge.past_phys.causal ((t.s.bridge.pick_causal hx hy).mpr k)
      (t.s.bridge.pick_mem hy)
  apply (long.map t.s.bridge.pick_iso.toLocalIso inL).not_bounded f 0
  filter_upwards [between, inL] with s bt m
  obtain ⟨u, k, hu, hb⟩ := (bt.2.and ((eventually_ge_atTop 0).and bound)).exists
  rw [← L.pos t.s.bridge t.s.spacetime hu] at hb
  exact hb _ (by
    rw [← t.s.bridge.pick_map hx]
    exact pull (mem_image_of_mem _ hx) m bt.1) (pull m (L.path hu) k)

end

variable {A W : Set N} (e : a.Extra R A W)
include e

omit [Nonempty N] in
/-- The varied ray could not exit a.P in the larger collar. An exit would
be at finite parameter and the spacetime projection would have a limit by
completeness; this contradicts separation. -/
lemma stays {r : Tangent N} (hr : r.base ∈ a.P)
    (long : a.pushRay r ∈ b.flame)
    (life : ∀ u, 0 ≤ u → a.g.Lives W r u) :
    MapsTo (a.g.pos W r) (Ici 0) a.P := by
  have reg : a.g.Regular 2 W := e.sound.regular
  intro u hu
  by_contra n
  obtain ⟨v, hv, fr, m⟩ := firstExit (p := a.g.pos W r)
    (fun _ h => ((life _ h.1).continuousAt_path reg).continuousWithinAt) hu t.s.regular.isOpen
    (by rwa [Lor.pos_zero]) n
  rw [t.s.regular.isOpen.frontier_eq] at fr
  obtain ⟨_, fl⟩ := long
  have l : g.Lives R (a.pushRay r) v := (fl.runs t.hb.bridge t.s.spacetime).life hv.1.le
  have w := life v hv.1.le
  obtain ⟨U, nb, esc⟩ := e.escape _ l.pos_mem _ ⟨w.pos_mem, fr.2⟩
  have ev : ∀ᶠ s in 𝓝[<] v, s ∈ Ico 0 v :=
    mem_of_superset (Ioo_mem_nhdsLT hv.1) Ioo_subset_Ico_self
  have lim : Tendsto (a.g.pos W r) (𝓝[<] v) (𝓝[a.P] (a.g.pos W r v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(w.continuousAt_path reg).continuousWithinAt,
      ev.mono fun _ hs => m hs⟩
  obtain ⟨s, hs, away, near⟩ := (ev.and ((lim.eventually esc).and
    (mem_nhdsWithin_of_mem_nhds (l.continuousAt_path t.s.spacetime nb)))).exists
  apply away
  have live := (life s hs.1).restrict reg
    (m.mono_left (by rw [uIcc_of_le hs.1]; exact fun _ h => ⟨h.1, h.2.trans_lt hs.2⟩))
  rw [live.pos_mono reg e.subset,
    (t.s.iso.of_le (by decide)).map_pos t.s.regular t.s.spacetime live]
  exact near

variable [PathTheory] [PushAPI] [LimitAPI] [ConnectAPI] [CurvatureAPI]

lemma short : b.flame ⊆ a.flame := by
  apply t.inclusion
  intro p q h
  let c : Collar N := ⟨a.g, a.h, a.Ω, W, A⟩
  let r := a.liftRay p
  have L := t.runs h
  have hr := L.ray t.s.bridge
  have ll := L.lift_life t.s.bridge t.s.spacetime
  obtain ⟨x, hx, lim⟩ := (e.account r hr.2 ll (t.limit_seen h)).resolve_left (t.thick h)
  suffices x ∈ a.scri from t.flame L this lim
  by_contra n
  have freq := mem_closure_iff_frequently.mp (e.beyond x ⟨hx, n⟩)
  have reg : a.g.Regular 2 W := e.sound.regular
  have life : Ici 0 ⊆ a.g.life W r := fun _ hu => Lives.mono (ll hu) e.subset
  have tend : Tendsto (a.g.pos W r) (upperEnd (a.g.life W r)) (𝓝 x) := by
    rw [Collar.sky_upper life]
    exact lim.congr' ((eventually_ge_atTop 0).mono fun _ hu =>
      (Lives.pos_mono (ll hu) reg e.subset).symm)
  obtain ⟨y, ey, bl⟩ := e.sound.blaze (p := r) (e.subset hr.1) hr.2.causal hx tend
  have m : ∀ᶠ z in 𝓝[c.rays] r, z.base ∈ a.P :=
    Tangent.continuous_base.continuousWithinAt (t.s.regular.isOpen.mem_nhds hr.1)
  have toward : Tendsto a.pushRay (𝓝[c.rays] r) (𝓝[{z | Light g z}] p) := by
    have lim : Tendsto a.pushRay (𝓝[c.rays] r) (𝓝 (a.pushRay r)) :=
      (t.s.bridge.push_cont hr.1).continuousWithinAt
    rw [t.s.bridge.push_lift L.mem] at lim
    refine tendsto_nhdsWithin_iff.mpr ⟨lim, ?_⟩
    filter_upwards [m, self_mem_nhdsWithin] with z hm hz
    exact (show Light a.g z from hz.2).map t.s.iso.toLocalIso hm
  have var := e.sound.strong.vary bl
    (m.and (toward.eventually (h.flare.stable t.hb.bridge)))
  rw [ey, eventually_nhdsWithin_iff] at var
  obtain ⟨x', ⟨hx', out⟩, hit⟩ := (freq.and_eventually var).exists
  obtain ⟨z, ⟨mz, bz⟩, y', bl', rfl⟩ := hit hx'
  exact out (isClosed_closure.mem_of_tendsto bl'.pos_lim
    ((eventually_ge_atTop 0).mono fun _ hu =>
      subset_closure (t.stays e mz bz (fun _ h => bl'.live h) hu)))

end Short

/-!
## Comparison in the complete regime

Suppose a limit launch arrives on the right but not on the left. By diamond
compactness on the left, nearby shared launches must arrive at late times
there. This would force *all* shared endpoints below the right endpoint
(by late-Scri accessibility and causal closedness on the right).
But shared endpoints can vary in a transverse family, and they are not all
comparable.
-/

omit t [Nonempty N] [GeoAPI] in
lemma dom (full : a.Full) (p : ℝ × sph 2) : p ∈ a.dom :=
  lt_of_lt_of_eq (WithTop.coe_lt_top _) (full.1 _).symm

variable [PathTheory] [LimitAPI] [ConnectAPI] [CurvatureAPI]
  (full : a.Full) (h : Limit a b p q) (bad : p ∉ a.flame)

include h bad

include full

lemma late (T : ℝ) :
    ∀ᶠ z in 𝓝 p, ∀ w, a.Flare z w → ∃ v : ℝ × sph 2, a.e v = w.base ∧ T < v.1 := by
  let K := range (fun θ => a.e (T, θ))
  have frame := t.s.frame
  have cmp : IsCompact K := isCompact_range <| continuous_iff_continuousAt.mpr fun θ =>
    (frame.continuousAt (dom full (T, θ))).comp (continuousAt_const.prodMk continuousAt_id)
  have kd : K ⊆ a.D := range_subset_iff.mpr fun _ => (frame.mem (dom full _)).1
  obtain ⟨u, hu, out⟩ := t.leave h.flare (t.runs h) bad cmp kd
  have m := (t.runs h).path hu
  have avoid : a.pick (g.pos R p u) ∉ closure (a.h.past a.D K) := fun hz =>
    out (t.s.gh.relClosed_past cmp kd ⟨t.s.subset (t.s.bridge.pick_mem m), hz⟩)
  have life : g.Lives R p u := (t.runs h).life hu
  have po : Tendsto (fun z => g.pos R z u) (𝓝 p) (𝓝 (g.pos R p u)) := by
    have k := (life.continuousAt_pos t.s.spacetime).tendsto.comp
      ((tendsto_id (x := 𝓝 p)).prodMk_nhds (tendsto_const_nhds (x := u)))
    exact k
  have tend := (t.s.bridge.pick_iso.continuousAt m).tendsto.comp po
  filter_upwards [tend.eventually (isClosed_closure.isOpen_compl.eventually_mem avoid)]
    with z hz w fl
  obtain ⟨⟨s, θ⟩, _, eq⟩ := frame.image.symm.subset fl.face
  refine ⟨(s, θ), eq, lt_of_not_ge fun le => hz (subset_closure ?_)⟩
  have cut : a.e (T, θ) ∈ K := mem_range_self θ
  refine ⟨_, cut, (fl.reaches t.s.bridge t.s.spacetime hu).trans ?_⟩
  rw [← eq]
  exact frame.causal t.s.collar le (dom full _)

variable [PushAPI] (cl : b.Closed)
include cl

lemma above {x} (hx : x ∈ a.visible) (hx' : x ∈ b.patch) :
    b.h.Causal b.D (b.pick x) q.base := by
  have hx0 : x ∈ a.patch := t.s.closure_visible ⟨subset_closure hx, t.s.bridge.visible_subset hx⟩
  obtain ⟨T, bound⟩ := eventually_atTop.mp (full.2 _ hx)
  let l := 𝓝[a.flame ∩ b.flame] p
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp h.limit
  have ev : ∀ᶠ z in l, z ∈ a.flame ∩ b.flame := self_mem_nhdsWithin
  obtain ⟨Q, eq⟩ := Collar.choose_eventually (f := fun z w => b.Flare z w)
    (ev.mono fun _ h => h.2)
  refine cl.limit (t.hb.subset (t.hb.bridge.pick_mem hx')) h.flare.face.1 tendsto_const_nhds
    (h.flare.face_limit t.hb.bridge (tendsto_id.mono_left nhdsWithin_le_nhds) eq)
    (Eventually.frequently ?_)
  filter_upwards [eq, ev, (t.late full h bad T).filter_mono nhdsWithin_le_nhds] with z fq m late
  obtain ⟨w, fl⟩ := m.1
  obtain ⟨⟨u, θ⟩, ew, high⟩ := late _ fl
  refine (Bridge.transfer_chron t.s.bridge t.hb.bridge t.s.spacetime fl fq hx0 ?_).2.causal
    t.hb.continuous
  rw [← ew, ← t.s.map_sendsChron (t.s.bridge.pick_mem hx0) (dom full _), t.s.bridge.map_pick hx0]
  exact bound _ high.le θ

lemma above_shared {p' u v} (L : a.Flare p' u) (H : b.Flare p' v) :
    b.h.Causal b.D v.base q.base := by
  refine cl.limit H.face.1 h.flare.face.1 (H.limit t.hb.bridge t.s.spacetime)
    tendsto_const_nhds ?_
  exact (eventually_ge_atTop 0).frequently.mono fun _ hu =>
    t.above full h bad cl (t.visible L hu) ((H.runs t.hb.bridge t.s.spacetime).path hu)

/-- With a common future for two right endpoints, one precedes the other.
This transfers to the left endpoints so they must have the same angle. -/
lemma same_angle {p₁ u₁ v₁ p₂ u₂ v₂ x y}
    (L₁ : a.Flare p₁ u₁) (H₁ : b.Flare p₁ v₁) (ex : a.e x = u₁.base)
    (L₂ : a.Flare p₂ u₂) (H₂ : b.Flare p₂ v₂) (ey : a.e y = u₂.base) :
    x.2 = y.2 := by
  have ca : a.Clear := ⟨t.s.collar, t.s.reg⟩
  have cb : b.Clear := ⟨t.hb.collar, t.hb.reg⟩
  rcases cb.order H₁.face H₂.face (t.above_shared full h bad cl L₁ H₁)
      (t.above_shared full h bad cl L₂ H₂) with k | k
  · refine (ca.ruling t.s.frame (dom full _) (dom full _) ?_).1
    rw [ex, ey]
    exact t.transfer L₁ H₁ L₂ H₂ k
  · refine (ca.ruling t.s.frame (dom full _) (dom full _) ?_).1.symm
    rw [ey, ex]
    exact t.transfer L₂ H₂ L₁ H₁ k

/-- Shared endpoints cannot all have the same angle since they contain
an open set, by the endpoint variation lemma. -/
lemma false : False := by
  obtain ⟨p', ⟨u, L⟩, ⟨v, H⟩⟩ := (mem_closure_iff_frequently.mp h.limit).exists
  obtain ⟨⟨r, θ⟩, _, eu⟩ := t.s.frame.image.symm.subset L.face
  have back : Tendsto a.pushRay (𝓝[a.rays] (a.liftRay p')) (𝓝 p') := by
    have k := (t.s.bridge.push_cont L.blaze.ray.1).tendsto
    rw [t.s.bridge.push_lift L.mem] at k
    exact k.mono_left nhdsWithin_le_nhds
  have light : ∀ᶠ z in 𝓝[a.rays] (a.liftRay p'), Light g (a.pushRay z) :=
    eventually_mem_nhdsWithin.mono fun _ hz => hz.2.map t.s.iso.toLocalIso hz.1
  have patch := (tendsto_nhdsWithin_iff.mpr ⟨back, light⟩).eventually (H.stable t.hb.bridge)
  have tend : Tendsto (fun φ => a.e (r, φ)) (𝓝 θ) (𝓝[a.scri] u.base) := by
    rw [← eu]
    exact tendsto_nhdsWithin_iff.mpr ⟨(t.s.frame.continuousAt (dom full _)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id), .of_forall fun _ => t.s.frame.mem (dom full _)⟩
  have var := tend.eventually (t.sound.strong.vary L.blaze patch)
  have eq : ∀ᶠ φ in 𝓝 θ, φ = θ := by
    filter_upwards [var]
    rintro φ ⟨_, ⟨_, H'⟩, _, bl, e⟩
    exact t.same_angle full h bad cl (t.s.bridge.push_flare bl) H' e.symm L H eu
  let e := (sph 2).chart θ
  have flat : ∀ᶠ z in 𝓝 (e θ), z = e θ := by
    rw [← e.map_nhds_eq ((sph 2).mem θ), eventually_map]
    exact eq.mono fun _ => congrArg e
  exact (frequently_mem_iff_neBot.mpr (inferInstance : (𝓝[≠] (e θ)).NeBot))
    (flat.mono fun _ hz ne => ne hz)

omit h bad in
lemma long : b.flame ⊆ a.flame :=
  t.inclusion fun _ _ h => by_contra fun bad => t.false full h bad cl

end Trial
end Attachment
end

/-!
## Affine change of Bondi time

Evaluate the transported metric on a nonzero angular vector: the square
of the would-be change of speed is constant by roundness.
-/

section
namespace Bridge.Match
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped Matrix

local notation "C" => line ×ᵐ sph 2
variable {M N X : Mfd 4}
variable {a : Attachment M N} {b : Bridge M X} {S : Set N} {f : N → X} {j : X → N} {r : N → ℝ}
variable (h : a.toBridge.Match b S f j r) (k : a.toBondi.Frame a.toCollar)
include h k

lemma affine (tr : b.Transport) : a.Affine S r := by
  let U := a.dom ∩ a.e ⁻¹' S
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have d := k.isOpen.eventually_mem hp.1
    have m : Tendsto a.e (𝓝 p) (𝓝[a.D] (a.e p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨k.continuousAt hp.1, d.mono fun _ t => (k.mem t).1⟩
    exact inter_mem d (m (h.open_left (a.e p) hp.2))
  have maps : MapsTo a.e U S := fun _ hp => hp.2
  have chain (p) (hp : p ∈ U) : jac C X (f ∘ a.e) p =
      jacWithin N X f S (a.e p) * jac C N a.e p :=
    ((((h.cd (a.e p) hp.2).hasJacWithinAt le_rfl).comp (M := C) (f := a.e) p
      ((k.cd.cdAt (k.isOpen.mem_nhds hp.1)).hasJacAt le_rfl).hasJacWithinAt
      maps).hasJacAt (op.mem_nhds hp)).jac
  have face : MapsTo (f ∘ a.e) U b.scri := fun p hp =>
    ⟨(h.maps (show a.e p ∈ S from hp.2)).1, (h.mem (a.e p) hp.2).not.mpr (k.mem hp.1).2⟩
  let d p := r (a.e p) / a.scale (a.e p)
  have normal (p) (hp : p ∈ U) :
      (jac C X (f ∘ a.e) p).col 0 = d p • b.normal ((f ∘ a.e) p) := by
    unfold d
    apply smul_right_injective (V 4) (k.scale_pos p hp.1).ne'
    dsimp only [Function.comp_apply]
    rw [← Matrix.mulVec_single_one, chain p hp, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      ← Matrix.mulVec_smul, k.normalization p hp.1, h.normal (a.e p) ⟨hp.2, k.mem hp.1⟩,
      ← mul_smul, mul_div_cancel₀ _ (k.scale_pos p hp.1).ne']
  obtain ⟨w, ne⟩ := exists_ne (0 : V 2)
  let v := vprod 1 2 (0, w)
  have round (p) (hp : p ∈ U) :
      bil (pull (b.h.mat ((f ∘ a.e) p)) (jac C X (f ∘ a.e) p)) v v =
        d p ^ 2 * bil (sph.round p.2) w w := by
    have eq : pull (b.h.mat (f (a.e p))) (jacWithin N X f S (a.e p)) =
        r (a.e p) ^ 2 • a.h.mat (a.e p) := h.conformal (a.e p) hp.2
    have src := k.round p hp.1 v v
    dsimp only at src
    rw [ContinuousLinearEquiv.symm_apply_apply] at src
    rw [bil_pull, chain p hp, ← Matrix.mulVec_mulVec, Function.comp_apply, ← bil_pull,
      eq, smul_bil, ← src]
    unfold d
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (k.scale_pos p hp.1).ne')]
  have pos (p) (hp : p ∈ U) : 0 ≤ d p :=
    (div_pos (h.pos (a.e p) hp.2) (k.scale_pos p hp.1)).le
  intro p hp hs
  have hu : p ∈ U := ⟨hp, hs⟩
  have transport := tr U op _ face (h.cd.comp (k.cd.mono inter_subset_left) maps)
    (fun p hp => ⟨_, normal p hp⟩) p hu
  filter_upwards [transport, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (op.eventually_mem hu)] with t eq ht
  exact (sq_eq_sq₀ (pos _ ht) (pos _ hu)).mp
    (mul_right_cancel₀ (sph.round_pos p.2 ne).ne' <|
      (round _ ht).symm.trans ((congrArg (fun g => bil g v v) eq).trans (round _ hu)))

end Bridge.Match
end

/-!
## Invariance of visibility
-/

section
namespace Bridge
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor
open scoped ContDiff

variable {M N N' : Mfd 4} {a : Bridge M N} {b : Bridge M N'}
variable {S : Set N} {f : N → N'} {j : N' → N} {r : N → ℝ}

/-- Each point visible through the competitor is already visible. -/
lemma Match.visible [PathTheory] [PushAPI] {g : Lor M} {R : Set M}
    (h : a.Match b S f j r)
    (ha : a.Good g R) (hb : b.Good g R) : b.visible ⊆ a.visible := by
  rintro _ ⟨x, ⟨hx, y, hy, xy⟩, rfl⟩
  have joint : y ∈ a.joint b := ⟨hy.1, fun hp => (hy.2 hp).elim⟩
  have jy := h.maps_inv joint
  have face : j y ∈ a.scri :=
    ⟨h.subset jy, mt (h.mem _ jy).mpr (by rw [h.inv.2 joint]; exact hy.2)⟩
  have lim := (h.cd.continuousOn _ jy).tendsto
  rw [h.inv.2 joint] at lim
  have incl := nhdsWithin_mono (j y) ha.subset
  have op := incl (h.open_left _ jy)
  have := ha.collar.neBot face.1
  obtain ⟨z, seen, mz, after⟩ := ((ha.eventually_seen face).and
    ((eventually_mem_set.mpr op).and ((lim.mono_left (nhdsWithin_le_of_mem op)).eventually
      (eventually_nhdsWithin_iff.mp (hb.outflow.eventually_right xy))))).exists
  exact ha.past_visible
    ((hb.map_causal hx ((h.mem _ mz).mpr seen.1)).mpr
      ((after (h.maps mz).1).causal hb.continuous))
    ⟨_, seen, (h.agree _ mz seen.1).symm⟩

variable {M' : Mfd 4} {g : Lor M} {g' : Lor M'} {R : Set M} {R' : Set M'}
  {F : M → M'} {G : M' → M}

/-- Change the physical identification. -/
def push (a : Bridge M N) (F : M → M') : Bridge M' N :=
  { a with map := F ∘ a.map }

lemma push_end [PathTheory] (h : a.End g R)
    (hf : g.IsoEmb g' ∞ R R' F) (hg : g'.IsoEmb g ∞ R' R G) (inv : InvOn G F R R') :
    (a.push F).End g' R' := by
  have eq {x} (hx : x ∈ a.P) : G ((a.push F).map x) = a.map x :=
    inv.1 (h.iso.mapsTo hx)
  refine {
    collar := h.bridge.collar
    reg := h.reg
    iso := (hf.of_le (by decide)).comp h.iso
    past := ?_
    separated := ?_
    connected := h.connected
    represents := ?_
  }
  · rintro x _ xy ⟨z, hz, rfl⟩
    obtain ⟨w, hw, ew⟩ := h.past (hg.map_causal xy) ⟨z, hz, (eq hz).symm⟩
    exact ⟨w, hw, (congrArg F ew).trans (inv.2 xy.left_mem)⟩
  · intro x hx y hy
    obtain ⟨U, hu, he⟩ := h.separated (hg.mapsTo hx) hy
    refine ⟨G ⁻¹' U, hg.continuousAt hx hu, ?_⟩
    filter_upwards [he, self_mem_nhdsWithin] with z hz hp
    rwa [mem_preimage, eq hp]
  · intro K hk hc
    obtain ⟨y, hy, he⟩ := h.represents (G '' K) (hg.mapsTo.mono_left hk).image_subset
      (hc.image_of_continuousOn (hg.continuousOn.mono hk))
    exact ⟨y, hy, fun x hx k => he x hx ⟨_, k, eq hx⟩⟩

lemma transfer_visible [PathTheory] [PushAPI]
    {a : Attachment M N} {a' : Attachment M' N'} {s s' : Prop}
    (hf : g.IsoEmb g' ∞ R R' F) (hg : g'.IsoEmb g ∞ R' R G) (inv : InvOn G F R R')
    (ha : a.Valid g R s) (ha' : a'.Valid g' R' s') :
    MapsTo F a.visible a'.visible := by
  have e := push_end ha.toEnd hf hg inv
  obtain ⟨_, _, _, _, h, _⟩ := ha'.comparison _ e (.inr ha.closed)
  rintro _ ⟨x, hx, rfl⟩
  exact h.visible ha'.bridge e.bridge ⟨x, hx, rfl⟩

end Bridge
end

/-!
## Canonical Scri: providers
-/

namespace Assembly.Main

open SmoothBranching BlackHoleFormation SmoothBranching.Lor SmoothBranching.Cau.Plus

public scoped instance arrivals [LimitAPI] [ConnectAPI] [CurvatureAPI] [GeoAPI] [PathTheory] [PushAPI] :
    ArrivalsAPI where
  arrivals s _ hp ca _ hx tend := by
    obtain ⟨q, rfl, b⟩ := s.blaze hp ca hx tend
    exact ⟨b.ray.2, b.live, fun _ => Collar.Clear.shortcut ⟨s.toGood, s.reg⟩ b⟩
  ruling g r := Collar.Clear.ruling ⟨g, r⟩

open Set in
public scoped instance invariant [PathTheory] [PushAPI] [KAPI] : InvariantAPI where
  equiv {M M' N N' g g' R R' F G a a' s s'} _ reg hf hg inv ha ha' := by
    have eq : F '' a.visible = a'.visible :=
      subset_antisymm (Bridge.transfer_visible hf hg inv ha ha').image_subset
        (fun _ hx => ⟨_, Bridge.transfer_visible hg hf inv.symm ha' ha hx,
          inv.2 (ha'.bridge.visible_subset hx)⟩)
    refine ⟨eq, ?_⟩
    rw [← eq, ← image_comp]
    exact EqOn.image_eq (fun _ hx => ((hf.of_le (by decide)).kretsch_iso
      (reg.of_le (by decide)) (ha.bridge.visible_subset hx)).symm)

public scoped instance canonical [ConnectAPI] [CurvatureAPI] [GeoAPI] [PathTheory] [PushAPI]
    [LimitAPI] : Attachment.CanonicalAPI where
  valid {M N g R a short} s sep sound shield cases' := by
    refine ⟨s.good sep, ?_⟩
    intro X b hb hb'
    have : Nonempty N := ⟨s.frame.connected.nonempty.some⟩
    have : Nonempty X := ⟨hb.connected.nonempty.some⟩
    have t : Attachment.Trial g R a b := ⟨s, sound, ⟨R, shield, Attachment.origin hb⟩, hb⟩
    have inc : b.flame ⊆ a.flame := by
      rcases cases' with ⟨ns, full⟩ | ⟨_, _, e⟩
      · exact t.long full (hb'.resolve_left ns)
      · exact t.short e
    obtain ⟨_, _, _, _, m⟩ := Bridge.identify s.bridge hb.bridge sound.strong inc
    exact ⟨_, _, _, _, m, m.affine s.frame⟩

end Assembly.Main

/-!
## Comparison over a tail

On trimming a competitor to R, every Scri point retains a full
neighborhood. Use the external shield and compare on R. The joint
region used in the identification is unchanged.
-/

section
namespace Attachment
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N X : Mfd 4} {g : Lor M} {R U : Set M}
variable {a : Attachment M N} {b : Bridge M X}

variable [PathTheory] [PushAPI]

lemma competitor (s : a.Signal g R) (tail : Tail g U R) (gh : g.GH U)
    (hb : b.End g U) :
    let P := b.P ∩ b.map ⁻¹' R
    let c := b.trim P b.map
    c.End g R ∧ Origin c g U ∧
      ∀ ⦃S f j r⦄, a.toBridge.Match c S f j r → a.toBridge.Match b S f j r := by
  intro P c
  have t : Trim b.toCollar P := by
    refine ⟨inter_subset_left, isOpen_iff_mem_nhds.mpr fun _ hx =>
      inter_mem (hb.regular.isOpen.mem_nhds hx.1) (hb.iso.continuousAt hx.1
        (s.spacetime.isOpen.mem_nhds hx.2)), ?_⟩
    obtain ⟨_, ck, ku, bounded⟩ := tail.bounded
    intro y hy
    filter_upwards [self_mem_nhdsWithin,
      hb.bridge.no_return Subset.rfl hb.separated gh ck ku hy] with x hx n
    exact ⟨hx, by_contra fun nr => n (bounded ⟨hb.iso.mapsTo hx, nr⟩)⟩
  have face : c.scri = b.scri := t.scri
  have sub : Subcollar b.toCollar c.P c.D := t.subcollar hb.collar
  refine ⟨{
    collar := sub.good hb.collar
    reg := hb.reg.imp fun _ h => ⟨sub.d.trans h.1, h.2⟩
    iso := (hb.iso.restrict t.isOpen t.subset).maps (fun _ hx => hx.2)
    past := ?_
    separated := ?_
    connected := face.symm ▸ hb.connected
    represents := ?_
  }, ?_, ?_⟩
  · rintro x _ k ⟨y, hy, rfl⟩
    obtain ⟨_, hx, rfl⟩ := hb.past (k.mono tail.subset) (mem_image_of_mem _ (sub.p hy))
    exact ⟨_, ⟨hx, k.left_mem⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨_, m, e⟩ := hb.separated (tail.subset hx) (face.subset hy)
    exact ⟨_, m, e.filter_mono (nhdsWithin_mono _ sub.p)⟩
  · intro K hk ck
    obtain ⟨_, hy, avoid⟩ := hb.represents K (hk.trans tail.subset) ck
    exact ⟨_, face.symm.subset hy, fun x hx m k => avoid x (sub.p hx) m (k.mono sub.d)⟩
  · intro K hk ck
    obtain ⟨_, hy, avoid⟩ := origin hb K hk ck
    exact ⟨_, face.symm.subset hy, fun x hx k => avoid x (sub.p hx) (k.mono sub.d)⟩
  · intro S f j r m
    have eq : a.joint b = a.joint c := by
      ext x
      constructor
      · intro h
        refine ⟨?_, fun hp => h.2 (sub.p hp)⟩
        by_cases hp : x ∈ b.P
        · exact sub.inside ⟨hp, s.bridge.patch_sub (h.2 hp)⟩
        · exact Or.inr ⟨h.1, hp⟩
      · exact fun h => ⟨sub.d h.1, fun hp => h.2 (sub.full ⟨h.1, hp⟩)⟩
    exact {
      m with
      open_right := by
        rw [eq]
        intro y hy
        exact nhdsWithin_le_of_mem (sub.nhds hy.1) (m.open_right y hy)
      maps := eq.symm ▸ m.maps
      maps_inv := eq.symm ▸ m.maps_inv
      inv := eq.symm ▸ m.inv
      cd_inv := eq.symm ▸ m.cd_inv
      mem := fun x hx =>
        (Iff.intro (fun hp => sub.full ⟨(m.maps hx).1, hp⟩) (fun hp => sub.p hp)).trans
          (m.mem x hx)
    }

end Attachment
end

namespace Assembly.Main
open SmoothBranching BlackHoleFormation SmoothBranching.Lor SmoothBranching.Cau.Plus Set

public scoped instance total [ConnectAPI] [CurvatureAPI] [GeoAPI] [PathTheory] [PushAPI]
    [LimitAPI] : Attachment.TotalAPI where
  total {M N g U R a A W} reg gh tail s sep sound shield e := by
    have h := s.toGlobal tail reg gh sep
    refine ⟨h.closedRelation, h.mixed s.gh, h.represents_full, ?_⟩
    intro X b hb
    have : Nonempty N := ⟨s.frame.connected.nonempty.some⟩
    have : Nonempty X := ⟨hb.connected.nonempty.some⟩
    let c := b.trim (b.P ∩ b.map ⁻¹' R) b.map
    obtain ⟨hc, o, lift⟩ := Attachment.competitor s tail gh hb
    have t : Attachment.Trial g R a c := ⟨s, sound, ⟨_, shield, o⟩, hc⟩
    obtain ⟨_, _, _, _, m⟩ := Bridge.identify s.bridge hc.bridge sound.strong (t.short e)
    exact ⟨_, _, _, _, lift m, (lift m).affine s.frame⟩

end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
