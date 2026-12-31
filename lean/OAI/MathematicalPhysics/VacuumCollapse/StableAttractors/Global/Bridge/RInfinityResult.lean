module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RSea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityVisibility
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityCoast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinitySlack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge.Sea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI

-- internal

/-!
# The infinity and visibility theorem (drawing from V.R2.2–R5)

Combines `Coast` (arrivals, no trapping) and `Slack` (canonicity),
working from the bridge hypotheses including exhaustion
and the far rectangle (`Sea`).

Use an attachment ending beyond the cut to simultaneously supply
the enlarged rectangle needed for comparison and the actual continuation
in Theorem A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge

set_option autoImplicit false

noncomputable section

open Set Filter Topology

variable {S : ST} {base : Set S} {P : CollapsePatch S} {J : ℕ}
  {ev : S → ℝ → Prop} {F : Far} {d : ℝ} {B : Bridge S} {water : X 4 → B.world}

-- begin internal

open Far
open Cyl (rad)

-- Wide rectangle set W: physical part with gate and horizon.
-- Strip off those. Water places W in bridge; place the strip in spacetime.

local notation "W" => F.region preBand
local notation "place" => B.into ∘ water

namespace Infinity

variable (h : B.Sea base P J ev F d water) (stage : S.Stage base 0 J)
  {x : X 4} {n : X 3} {a : ℝ}

lemma off_edge (hx : x ∈ F.strip 0) : 1 < rad x := by simpa using hx.2

lemma wide (hx : x ∈ F.strip 0) : x ∈ W :=
  ⟨⟨hx.1.1.le, hx.1.2⟩, (off_edge hx).le⟩

include h

lemma inside (hx : x ∈ F.strip 0) : water x ∈ B.inside :=
  ⟨h.closedPiece.emb.maps (wide hx), fun e =>
    (off_edge hx).ne' ((h.edge_far _ (wide hx)).mp e)⟩

lemma wide_strip (hx : x ∈ W) (hi : water x ∈ B.inside) (lo : -F.gate < x 0) :
    x ∈ F.strip 0 := by
  refine ⟨⟨lo, hx.1.2⟩, ?_⟩
  rw [sub_zero]
  exact lt_of_le_of_ne hx.2 (fun e => hi.2 ((h.edge_far _ hx).mpr e.symm))

include stage

lemma invariant (hx : x ∈ F.strip 0) {q} (le : S.Le (place x) q) :
    q ∈ place '' F.strip 0 := by
  have qr : q ∈ B.region := by
    rw [h.exhaust]
    exact le.mem_J (h.above ⟨_, inside h hx, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := qr
  obtain ⟨y, hy, rfl, mono⟩ := h.future (wide hx)
    ((h.le_iff stage.regular (inside h hx) hp).mp le)
  exact ⟨y, wide_strip h hy hp (hx.1.1.trans_le mono), rfl⟩

lemma terraces : F.ClosedTerraces 0 place := by
  intro a ha
  have cw := h.closedPiece.relClosed.trans (h.closedPiece.emb.relEmbedding.image_relClosed
    (relClosed_inter (show IsClosed {x : X 4 | a ≤ x 0} from
      isClosed_le continuous_const (continuous_apply 0))))
  have e : water '' F.terrace 0 a =
      B.inside ∩ water '' (W ∩ {x | a ≤ x 0}) := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx, l⟩, rfl⟩
      exact ⟨inside h hx, x, ⟨wide hx, l⟩, rfl⟩
    · rintro ⟨i, x, ⟨w, l⟩, rfl⟩
      exact ⟨x, ⟨wide_strip h w i (ha.1.trans_le l), l⟩, rfl⟩
  have cr : RelClosed S.pts B.region := by
    rw [h.exhaust]
    exact stage.cauchy.relClosed_J stage.regular.rOne stage.open_ stage.sc
  rw [image_comp, e]
  exact cr.trans (h.isoEmb.emb.relEmbedding.image_relClosed (cw.restrict (fun _ hx => hx.1)))

/-- Access to a horizon event with direction n gives access to the
generator labeled n. Perturb the target slightly: use the route
back from that generator on a vertical null segment. -/
lemma perturbs {p : B.world} (hn : n ∈ shell 3) (ha : a ∈ Ioo (-F.gate) 0)
    (l : water (X.cons a n) ∈ B.edge → B.world.Lt p (water (X.cons a n))) :
    ∃ t < 0, ∃ x ∈ F.strip 0, S.Lt (B.into p) (place x) ∧
      (F.collar 0).Le x (F.line n t) := by
  let z := fun t => move (F.line n t) a
  have e : z 0 = X.cons a n := by simp [z, move, line_zero]
  have r : rad (z 0) = 1 := by rw [e, rad, X.tail_cons]; exact hn
  have z0 : z 0 ∈ W :=
    ⟨⟨by simpa [z] using ha.1.le, by simpa [z] using ha.2⟩, r.ge⟩
  rw [← e] at l
  have cut := l ((h.edge_far _ z0).mpr r)
  have neg : ∀ t < 0, z t ∈ F.strip 0 := fun t ht =>
    move_strip (h.far.pre.top_deck (h.far.line_top hn ht)) ha
  have c : ContinuousAt z 0 :=
    move_cont.continuousAt.comp (f := fun t => (F.line n t, a))
      (((h.far.line_cont hn le_rfl).comp (f := fun t => (n, t))
        (continuousAt_const.prodMk continuousAt_id)).prodMk continuousAt_const)
  have tz : Tendsto z (𝓝[<] 0) (𝓝[W] (z 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨c.continuousWithinAt, eventually_mem_nhdsWithin.mono fun _ ht =>
      wide (neg _ ht)⟩
  obtain ⟨t, ht, L⟩ := (eventually_mem_nhdsWithin.and
    (((h.closedPiece.emb.relEmbedding.tendsto z0).comp tz).eventually
      (cut.eventually_right h.reg.rOne h.gated))).exists
  refine ⟨t, ht, z t, neg t ht, h.lt stage.regular L (inside h (neg t ht)), ?_⟩
  have top := h.far.line_top hn ht
  have w := strip_deck (neg t ht)
  have endpt : move (z t) 0 = F.line n t := by simp [z, ← top.1]
  simpa only [endpt] using h.far.pre.ascend w

lemma access (p : S) (hp : p ∈ S.pts) : ∃ x ∈ F.strip 0, S.Lt p (place x) := by
  have sr := stage.regular.rOne
  obtain ⟨q, hq, pq⟩ : ∃ q ∈ B.region, S.Le p q := by
    rw [h.exhaust, stage.cauchy.J_eq sr stage.open_ stage.sc]
    rcases stage.cauchy.split sr stage.open_ stage.sc hp with a | b | ⟨q, hq, L⟩
    · exact ⟨_, .inl a, .refl hp⟩
    · exact ⟨_, .inr b, .refl hp⟩
    exact ⟨_, .inl hq, L.unrev.le sr⟩
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨y, hy, r, L⟩ := h.access b hb
  have hn : X.tail y ∈ shell 3 := r
  obtain ⟨_, _, x, hx, lt, _⟩ := perturbs h stage hn hy.1
    (fun _ => by simpa using L)
  exact ⟨x, hx, pq.trans_lt sr (sr.gated stage.open_) lt⟩

lemma coast (pl : F.Placed d 0 place) : F.Coast d place where
  toPlaced := pl
  op := stage.open_
  gh := stage.cauchy.gh pl.reg1 stage.open_ stage.sc
  terraces := terraces h stage
  invariant := fun _ _ hx le => invariant h stage hx le
  access := access h stage
  height := by
    intro K sub comp
    obtain ⟨c, b⟩ := h.height _ sub comp
    refine ⟨c, ?_⟩
    rintro x hx ⟨p, hp, le⟩
    exact b p hp x (wide hx) (off_edge hx) le

lemma visible (c : F.Coast d place) (g : (F.scri place).Good) :
    (F.scri place).Visible ev where
  good := g
  noTrap := c.noTrap (stage.regular.of_le (by decide)) stage.vac
  signal := fun _ hp => c.signal hp
  first := by
    intro p τ ep n hn
    obtain ⟨b, _, rfl, L⟩ := h.send _ _ ep
    obtain ⟨a, lo, hi⟩ := exists_between (neg_lt_zero.mpr h.far.gate_pos)
    obtain ⟨t, ht, x, hx, lt, le⟩ := perturbs h stage hn ⟨lo, hi⟩ (L _)
    exact c.earliest ⟨(c.gen hn place).1 ht,
      x, c.inner place hx, lt.le c.reg1, le⟩ (c.label_line hn ht.le)
  final := by
    obtain ⟨K, kb, ck, b⟩ := h.compact
    apply c.final (kb.trans stage.slice.sub) ck (fun _ _ ep => b _ _ (h.located ep))
    · rintro p τ ep ⟨x, hx, rfl⟩
      exact h.not_far x (wide hx) (off_edge hx) τ (h.located ep)
    · exact fun M sub comp => (h.escape M sub comp).mono fun _ l p ep => l p (h.located ep)

omit h stage in
/-- Continuity of depth in attachment, for Hausdorff separation
of the extended infinity. -/
lemma depth_ext {T : ST} {incl : S → T} {f : X 4 → S} {more : X 4 → T}
    (s : F.Slack d f incl more)
    (cover : incl '' S.pts ∪ more '' F.strip d = T.pts)
    (op : RelOpen T.pts (incl '' S.pts))
    (c : ContinuousOn (F.depth 0 f) S.pts) :
    ContinuousOn (F.depth d more) T.pts := by
  have eq : EqOn (F.depth d more ∘ incl) (F.depth 0 f) S.pts := by
    intro p hp
    rw [Function.comp_apply]
    by_cases m : p ∈ f '' F.strip 0
    · obtain ⟨x, hx, rfl⟩ := m
      rw [s.pre.depth_place hx, ← show more x = incl (f x) from s.eq hx,
        s.full.depth_place (strip_sub s.pre.le hx)]
    have n : incl p ∉ more '' F.strip d := by
      rintro ⟨x, hx, e⟩
      have xs := s.original x hx ⟨p, hp, e.symm⟩
      exact m ⟨x, xs, s.iso.emb.inj (s.pre.maps xs) hp ((s.eq xs).symm.trans e)⟩
    rw [depth, ite_eq_right n, depth, ite_eq_right m]
  intro q hq
  rw [← cover] at hq
  rcases hq with ⟨p, hp, rfl⟩ | m
  · apply Tendsto.mono_left _ (s.iso.emb.relEmbedding.onto_of_mem hp (op.2 _ ⟨p, hp, rfl⟩))
    rw [tendsto_map'_iff]
    exact c.congr eq p hp
  · exact s.full.depth_here m

lemma original_iso {T : ST} {incl : S → T} {more : X 4 → T}
    (ie : S.IsoEmb T incl)
    (full : F.Placed d d more)
    (agree : EqOn more (incl ∘ place) (F.strip 0)) :
    (F.core 0).IsoEmb S place := by
  have sub : F.strip 0 ⊆ F.strip d := strip_sub h.far.d_pos.le
  have inc : (F.core 0).IsoEmb (F.core d) id :=
    (ST.pieceCoordIncl (k := 1) thick_strip thick_strip sub).toIsoEmb
  have sr := h.far.pre.core_one
  apply ie.of_comp sr stage.regular full.regular
    (fun _ hx => h.isoEmb.emb.maps (inside h hx))
  exact (full.iso.comp inc sr full.core_one full.regular).congr sr agree.symm

end Infinity
open Infinity

-- end internal

/-- Infinity, visibility, and continuation beyond the cut. -/
public theorem Sea.visibility (h : B.Sea base P J ev F d water)
    (stage : S.Stage base 0 J) (hJ : 200 ≤ J) :
    ∃ s : Scri S, s.Visible ev ∧
      ∃ e : Continuation S, e.Good base 0 J ∧ s.Beyond ev base e.T e.incl := /-impl-/ by
  obtain ⟨e, more, ge, piece, agree, orig, cover, last⟩ := h.attach hJ stage
  have full : F.Placed d d more := ⟨h.far.full, ge.regular.rTwo, piece.toIsoEmb⟩
  have pre : F.Placed d 0 place :=
    ⟨h.far.pre, stage.regular.rTwo, original_iso h stage ge.iso full agree⟩
  have c := coast h stage pre
  have s : F.Slack d place e.incl more :=
    ⟨pre, full, stage.vac, ge.iso, agree, fun x hx => (orig x hx).mp,
      fun geo => h.light ordConnected_Ici (not_bddAbove_Ici _) geo⟩
  have good := s.good (pre.separated c.depthC)
  have cont := s.continues (full.separated (depth_ext s cover ge.open_image c.depthC))
  refine ⟨_, visible h stage c good, e, ge, d, more, cont,
    fun x hx r => (last x (full.to_strip hx) r).1, ?_⟩
  -- Exhibit a new event on the far horizon.
  obtain ⟨a, lo, hi⟩ := exists_between (neg_lt_zero.mpr h.far.gate_pos)
  let x := X.cons a (axis (X 3) 0)
  have r : rad x = 1 := by simp [x, rad]
  have xd : x ∈ F.strip d :=
    ⟨by simp [x, lo, hi], (sub_lt_self _ h.far.d_pos).trans_eq r.symm⟩
  have n : more x ∉ e.old := fun hy => (off_edge ((orig x xd).mp hy)).ne' r
  exact ⟨_, ⟨full.maps xd, n⟩, full.at_visible ge.open_manifold xd, (last x xd r).2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge
