module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Blaze
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalTrim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Extension

/-!
# Comparing collars via common transverse rays
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

open SmoothBranching

set_option autoImplicit false

/-!
## Rays in the spacetime arriving at an attachment

To compare two (possibly different) past-set collars, push both sets of
blazing launches to the spacetime. We work directly with membership and
positions in the spacetime, using the inverse embeddings on both sides.
-/

@[expose] public section

noncomputable section

namespace BlackHoleFormation.Bridge
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor
open scoped Matrix

variable {M N : Mfd 4} [Nonempty N] {g : Lor M} {R : Set M} (a : Bridge M N)

/-- Footprint. -/
abbrev patch := a.map '' a.P

def pick : M → N := Function.invFunOn a.map a.P
abbrev liftRay := tangentMap M N a.pick
abbrev pushRay := tangentMap N M a.map

/-- A null geodesic blazing to the endpoint q. -/
structure Flare (p : Tangent M) (q : Tangent N) : Prop where
  mem : p.base ∈ a.patch
  blaze : a.Blaze (a.liftRay p) q

def flame : Set (Tangent M) := {p | ∃ q, a.Flare p q}

variable {a} {p : Tangent M} {q : Tangent N} {x y : M}

omit [Nonempty N] in
private lemma cancel {u : Tangent M} {f : M → N} {b : N → M}
    (hf : CdAt M N 1 f u.base) (hb : CdAt N M 1 b (f u.base))
    (eq : b ∘ f =ᶠ[𝓝 u.base] id) :
    tangentMap N M b (tangentMap M N f u) = u := by
  refine Tangent.ext eq.self_of_nhds ?_
  change jac N M b (f u.base) *ᵥ (jac M N f u.base *ᵥ u.vec) = _
  rw [Matrix.mulVec_mulVec, jac_left_inv hf hb eq, Matrix.one_mulVec]

namespace Good

variable (h : a.Good g R)
include h

lemma pick_iso : g.IsoEmb a.g 2 a.patch a.P a.pick := h.iso.invFunOn

lemma pick_mem : MapsTo a.pick a.patch a.P := h.pick_iso.mapsTo

lemma pick_map {z} (hz : z ∈ a.P) : a.pick (a.map z) = z :=
  h.iso.injOn.leftInvOn_invFunOn hz

lemma map_pick (hx : x ∈ a.patch) : a.map (a.pick x) = x := by
  obtain ⟨z, hz, rfl⟩ := hx; rw [h.pick_map hz]

omit [Nonempty N] in
lemma patch_open : IsOpen a.patch := h.iso.isOpen_image

omit [Nonempty N] in
lemma patch_sub : a.patch ⊆ R := h.iso.mapsTo.image_subset

lemma lift_push (hq : q.base ∈ a.P) : a.liftRay (a.pushRay q) = q :=
  cancel ((h.iso.cdAt hq).of_le (by decide))
    ((h.pick_iso.cdAt (mem_image_of_mem _ hq)).of_le (by decide))
    ((h.regular.isOpen.eventually_mem hq).mono fun _ => h.pick_map)

lemma push_lift (hp : p.base ∈ a.patch) : a.pushRay (a.liftRay p) = p :=
  cancel ((h.pick_iso.cdAt hp).of_le (by decide))
    ((h.iso.cdAt (h.pick_mem hp)).of_le (by decide))
    ((h.patch_open.eventually_mem hp).mono fun _ => h.map_pick)

omit [Nonempty N] in
lemma push_cont (hq : q.base ∈ a.P) : ContinuousAt a.pushRay q :=
  continuousAt_tangentMap ((h.iso.cdAt hq).of_le (by decide))

lemma lift_cont (hp : p.base ∈ a.patch) : ContinuousAt a.liftRay p :=
  continuousAt_tangentMap ((h.pick_iso.cdAt hp).of_le (by decide))

lemma push_flare {z} (blaze : a.Blaze z q) : a.Flare (a.pushRay z) q :=
  ⟨mem_image_of_mem _ blaze.ray.1, by rwa [h.lift_push blaze.ray.1]⟩

lemma lift_ray (hp : p.base ∈ a.patch) (l : Light g p) : a.liftRay p ∈ a.rays :=
  ⟨h.pick_mem hp, l.map h.pick_iso.toLocalIso hp⟩

lemma nhds_lift (hp : p.base ∈ a.patch) :
    Tendsto a.liftRay (𝓝[{z | Light g z}] p) (𝓝[a.rays] (a.liftRay p)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(h.lift_cont hp).continuousWithinAt,
    eventually_nhdsWithin_iff.mpr
      ((Tangent.continuous_base.continuousAt.eventually (h.patch_open.eventually_mem hp)).mono
        fun _ hz => h.lift_ray hz)⟩

variable [PathTheory] [PushAPI]

lemma pick_causal (hx : x ∈ a.patch) (hy : y ∈ a.patch) :
    a.h.Causal a.D (a.pick x) (a.pick y) ↔ g.Causal R x y := by
  rw [← h.map_causal (h.pick_mem hx) (h.pick_mem hy), h.map_pick hx, h.map_pick hy]

lemma pick_chron (reg : g.GoodOn R) (hx : x ∈ a.patch) (hy : y ∈ a.patch) :
    a.h.Chron a.D (a.pick x) (a.pick y) ↔ g.Chron R x y := by
  rw [← h.map_chron reg (h.pick_mem hx) (h.pick_mem hy), h.map_pick hx, h.map_pick hy]

end Good

/-- The light launch p is future complete and runs entirely within the patch. -/
structure Runs (a : Bridge M N) (g : Lor M) (R : Set M) (p : Tangent M) : Prop where
  light : Light g p
  life : Ici 0 ⊆ g.life R p
  path : MapsTo (g.pos R p) (Ici 0) a.patch

namespace Runs

variable (b : a.Runs g R p) (h : a.Good g R) (reg : g.Regular 2 R)
include b

omit [Nonempty N] in
lemma mem : p.base ∈ a.patch := by
  simpa only [Lor.pos_zero] using b.path self_mem_Ici

include h

lemma ray : a.liftRay p ∈ a.rays := h.lift_ray b.mem b.light

variable [GeoAPI]
include reg

lemma corresponds {t} (ht : 0 ≤ t) :
    a.live (a.liftRay p) t ∧
      a.pick (g.pos R p t) = a.g.pos a.P (a.liftRay p) t := by
  have u := (show g.Lives R p t from b.life ht).restrict reg
    (b.path.mono_left (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
  have regp := reg.mono h.patch_open h.patch_sub
  have k := h.pick_iso.of_le (k' := 1) (by decide)
  rw [u.pos_mono reg h.patch_sub]
  exact ⟨k.lives regp h.regular u, k.map_pos regp h.regular u⟩

lemma pos {t} (ht : 0 ≤ t) : a.pick (g.pos R p t) = a.g.pos a.P (a.liftRay p) t :=
  (b.corresponds h reg ht).2

lemma lift_life : Ici 0 ⊆ a.g.life a.P (a.liftRay p) :=
  fun _ ht => (b.corresponds h reg ht).1

lemma lift_causal [PathTheory] : a.h.CausalOn (a.g.pos a.P (a.liftRay p)) (Ici 0) := by
  rw [← h.same.causalOn]
  exact (h.regular.causalOn_pos (b.ray h).2.causal).mono (b.lift_life h reg)

lemma lift_path : MapsTo (a.g.pos a.P (a.liftRay p)) (Ici 0) a.P :=
  Lor.mapsTo_pos.mono_left (b.lift_life h reg)

end Runs

namespace Flare
open SmoothBranching.Cau.Plus.Collar.Extensions
variable (b : a.Flare p q) (h : a.Good g R) (reg : g.Regular 2 R)
include b

lemma flame : p ∈ a.flame := ⟨_, b⟩
lemma face : q.base ∈ a.scri := b.blaze.target.face

include h

lemma light : Light g p :=
  h.push_lift b.mem ▸ b.blaze.ray.2.map h.iso.toLocalIso b.blaze.ray.1

variable [GeoAPI]
include reg

lemma runs : a.Runs g R p := by
  have i := h.iso.of_le (k' := 1) (by decide)
  refine ⟨b.light h, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← h.push_lift b.mem]
    exact i.lives h.regular reg (b.blaze.live ht)
  · rw [← h.push_lift b.mem, ← i.map_pos h.regular reg (b.blaze.live ht)]
    exact mem_image_of_mem _ (b.blaze.live ht).pos_mem

lemma limit : Tendsto (fun t => a.pick (g.pos R p t)) atTop (𝓝 q.base) :=
  b.blaze.pos_lim.congr' ((eventually_ge_atTop _).mono
    fun _ ht => ((b.runs h reg).pos h reg ht).symm)

lemma reaches [PathTheory] [LimitAPI] {t} (ht : 0 ≤ t) :
    a.h.Causal a.D (a.pick (g.pos R p t)) q.base := by
  have k := b.runs h reg
  rw [k.pos h reg ht]
  exact LimitAPI.causal_upper (k.lift_causal h reg) ordConnected_Ici
    ((k.lift_path h reg).mono_right h.subset) ht (by rw [upperEnd_Ici]; exact b.blaze.pos_lim)
    b.face.1

variable [ConnectAPI] [CurvatureAPI]
omit reg

lemma stable :
    ∀ᶠ z in 𝓝[{z | Light g z}] p, z ∈ a.flame := by
  have mem := Tangent.continuous_base.continuousAt.eventually (h.patch_open.eventually_mem b.mem)
  filter_upwards [mem.filter_mono nhdsWithin_le_nhds,
    (h.nhds_lift b.mem).eventually (b.blaze.eventually_blaze h.collar)] with _ m ⟨_, bl⟩
  exact ⟨_, m, bl⟩

lemma face_limit {ι : Type*} {l : Filter ι} {P : ι → Tangent M} {Q : ι → Tangent N}
    (tp : Tendsto P l (𝓝 p)) (bs : ∀ᶠ i in l, a.Flare (P i) (Q i)) :
    Tendsto (fun i => (Q i).base) l (𝓝 q.base) :=
  (b.blaze.face_limit h.collar ((h.lift_cont b.mem).tendsto.comp tp)
    (bs.mono fun _ => Flare.blaze)).skyBase

end Flare
end BlackHoleFormation.Bridge

end
end

/-!
## Identifying the collars

Flame inclusion (every launch blazing through b also blazes through a)
gives a Match of b into a. Restrict b to the overlap with a's physical
part, then apply the SmoothBranching identification theorem there.
-/

section
namespace BlackHoleFormation.Bridge
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N X : Mfd 4} {g : Lor M} {R : Set M}
variable {a : Bridge M N} {b : Bridge M X}

private def lap (a : Bridge M N) (b : Bridge M X) := b.P ∩ b.map ⁻¹' a.patch

private def jointCollar (a : Bridge M N) (b : Bridge M X) : Collar X :=
  { b with P := a.lap b, D := a.joint b }

variable [GeoAPI] [ConnectAPI] [CurvatureAPI]

private lemma near_face (hb : b.Good g R) {y} (hy : y ∈ b.scri) :
    ∀ᶠ z in 𝓝[b.P] y, ∃ p q, b.Blaze p q ∧ p.base = z := by
  have h := hb.collar
  obtain ⟨_, t⟩ := h.exists_target hy
  obtain ⟨Q, base, tq, m⟩ := h.field t.mem
  obtain ⟨_, _, _, hu, _, _, k⟩ := h.trap t univ_mem
  have lim := h.field_inner base tq m
  filter_upwards [lim.eventually self_mem_nhdsWithin,
    lim (nhdsWithin_mono _ h.rays_sky hu)] with z hz uz
  obtain ⟨_, _, bl⟩ := k.blaze_zero h (h.lower_mem hz) (by rw [h.lift_lower hz.1]; exact uz)
  exact ⟨_, _, bl, base z⟩

omit [ConnectAPI] [CurvatureAPI] in
private lemma joint_blaze (hb : b.Good g R) {p q} (bl : (a.jointCollar b).Blaze p q) :
    b.Blaze p q := by
  have sub : a.lap b ⊆ b.P := inter_subset_left
  have life {t} (ht : 0 ≤ t) : b.g.Lives (a.lap b) p t := bl.live ht
  refine ⟨⟨sub bl.ray.1, bl.ray.2⟩, fun _ ht => (life ht).mono sub,
    ⟨⟨bl.target.face.1.1, fun hm => bl.target.face.2 ⟨hm, bl.target.face.1.2 hm⟩⟩,
      bl.target.light, bl.target.neg⟩, bl.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact congrArg b.raise ((life ht).flow_mono hb.regular sub).symm

public lemma identify [Nonempty N] [Nonempty X]
    (ha : a.Good g R) (hb : b.Good g R) (s : a.Strong) (inc : b.flame ⊆ a.flame) :
    ∃ S f j r, a.Match b S f j r := by
  let c := a.jointCollar b
  have sub : a.lap b ⊆ b.P := inter_subset_left
  have op : IsOpen (a.lap b) := isOpen_iff_mem_nhds.mpr fun _ hy =>
    inter_mem (hb.iso.isOpen.mem_nhds hy.1) (hb.iso.continuousAt hy.1 (ha.patch_open.mem_nhds hy.2))
  have near {y} (hy : y ∈ a.joint b) :
      ∀ᶠ z in 𝓝 y, z ∈ b.P → b.map z ∈ a.patch := by
    by_cases hp : y ∈ b.P
    · exact (op.eventually_mem ⟨hp, hy.2 hp⟩).mono fun _ h _ => h.2
    refine eventually_nhdsWithin_iff.mp ?_
    filter_upwards [near_face hb ⟨hy.1, hp⟩]
    rintro _ ⟨_, _, bl, rfl⟩
    obtain ⟨_, fl⟩ := inc (hb.push_flare bl).flame
    exact fl.mem
  have sc : Subcollar b.toCollar (a.lap b) (a.joint b) := {
    inside := fun _ hy => ⟨hb.subset hy.1, fun _ => hy.2⟩
    p := sub
    d := fun _ hy => hy.1
    full := fun _ hy => ⟨hy.2, hy.1.2 hy.2⟩
    op := op
    nhds := fun _ hy => eventually_nhdsWithin_iff.mpr
      ((near hy).mono fun _ hn d => ⟨d, hn⟩)
  }
  have good : c.Good := sc.good hb.collar
  have iso := ha.pick_iso.comp ((hb.iso.restrict op sub).maps (fun _ hy => hy.2))
  have all : ∀ ⦃p q⦄, c.Blaze p q → ∃ r, a.Blaze (tangentMap X N (a.pick ∘ b.map) p) r := by
    intro p q bl
    obtain ⟨r, fl⟩ := inc (hb.push_flare (joint_blaze hb bl)).flame
    rw [tangentMap_comp (f := b.map) p ((ha.pick_iso.cdAt fl.mem).of_le (by decide))
      ((hb.iso.cdAt bl.ray.1.1).of_le (by decide))]
    exact ⟨r, fl.blaze⟩
  obtain ⟨S, f, r, m⟩ := Collar.match_of_blaze s good (iso.of_le (by decide)) all
  obtain ⟨j, mj, inv, cj, _⟩ := m.inverse
  refine ⟨S, f, j, r, {
    subset := m.subset
    open_left _ hx := m.nhds hx
    open_right _ hy := sc.nhds hy
    maps := m.maps
    maps_inv := mj
    inv := inv
    cd := m.cd
    cd_inv := cj
    mem _ hx := ⟨fun hp => (m.mem hx).mp ⟨hp, (m.maps hx).2 hp⟩,
      fun hp => sub ((m.mem hx).mpr hp)⟩
    agree _ hx hp := ?_
    cont := m.continuous
    pos _ hx := m.pos hx
    ratio _ hx := m.ratio hx
    conformal _ := m.conformal
    normal _ hx := m.normal hx.1 hx.2
  }⟩
  exact (ha.map_pick ((m.mem hx).mpr hp).2).symm.trans (congrArg a.map (m.inv_left ⟨hx, hp⟩))

end BlackHoleFormation.Bridge
end

/-!
## Transfer between collars

At endpoints of rays arriving on both sides one can compare causal
reachability. This does not yet assume identification of the endpoints.
Also: on a strong collar the endpoint can be varied.
-/

open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N X : Mfd 4}

namespace SmoothBranching.Cau.Plus.Collar

variable [GeoAPI] [ConnectAPI] [CurvatureAPI] {c : Collar N}

/-- Launch variation covers a whole neighborhood of a boundary point
provided we vary around every launch reaching that point with the same
terminal phase (in fact one launch per ray suffices). -/
lemma Good.vary_cover (h : c.Good) {q} (hq : c.Target q) {U : Set (Tangent N)}
    (cover : ∀ r, c.Blaze r q → ∃ s, c.live r s ∧ U ∈ 𝓝[c.rays] (c.go r s)) :
    ∀ᶠ x in 𝓝[c.face] q.base, ∃ r ∈ U, ∃ y, c.Blaze r y ∧ y.base = x := by
  obtain ⟨Q, base, lim, sky⟩ := h.field hq.mem
  have tend : Tendsto Q (𝓝[c.face] q.base) (𝓝[c.sky] q) :=
    (tendsto_nhdsWithin_iff.mpr ⟨lim, sky⟩).mono_left (nhdsWithin_mono _ sdiff_subset)
  filter_upwards [self_mem_nhdsWithin, tend.eventually (h.pin_face_cover hq cover)] with x hx pin
  obtain ⟨_, ru, br⟩ := pin (by rw [base]; exact hx.2)
  exact ⟨_, ru, _, br, base x⟩

public lemma Strong.vary (h : c.Strong) {p q} (bl : c.Blaze p q)
    {U : Set (Tangent N)} (u : U ∈ 𝓝[c.rays] p) :
    ∀ᶠ x in 𝓝[c.face] q.base, ∃ r ∈ U, ∃ y, c.Blaze r y ∧ y.base = x := by
  refine h.toGood.vary_cover bl.target fun _ b => ?_
  obtain ⟨s, l, e⟩ := h.uniqueness b bl
  exact ⟨s, l, by rwa [e]⟩

/-- A locally constant property of launches, if determined by
the endpoint, is constant when the boundary is connected. -/
public lemma Good.propagate (h : c.Good) (con : IsPreconnected c.face) (P : Tangent N → Prop)
    (loc : ∀ p q, c.Blaze p q → ∀ᶠ r in 𝓝[c.rays] p, P r ↔ P p)
    (share : ∀ ⦃p q p' q'⦄, c.Blaze p q → c.Blaze p' q' → q.base = q'.base → P p → P p')
    (start : ∃ p q, c.Blaze p q ∧ P p) {p q} (b : c.Blaze p q) : P p := by
  classical
  let F (x : N) := ∃ p q, c.Blaze p q ∧ q.base = x ∧ P p
  have all {p q} (k : c.Blaze p q) : F q.base ↔ P p :=
    ⟨fun ⟨_, _, k', e, hp⟩ => share k' k e hp, fun hp => ⟨p, q, k, rfl, hp⟩⟩
  have cont : ContinuousOn (fun x => decide (F x)) c.face := by
    intro x hx
    obtain ⟨v, t⟩ := h.exists_target hx
    have cover (r) (k : c.Blaze r ⟨x, v⟩) :
        ∃ s, c.live r s ∧ {p | F x ↔ P p} ∈ 𝓝[c.rays] (c.go r s) := by
      refine ⟨0, k.live le_rfl, ?_⟩
      rw [go, flow_zero]
      exact (loc _ _ k).mono fun _ e => (all k).trans e.symm
    refine tendsto_const_nhds.congr' ((h.vary_cover t cover).mono ?_)
    rintro _ ⟨_, e, _, k, rfl⟩
    exact decide_eq_decide.mpr (e.trans (all k).symm)
  obtain ⟨_, _, k, hp⟩ := start
  have eq := decide_eq_decide.mp (con.constant cont k.target.face b.target.face)
  exact (all b).mp (eq.mp ((all k).mpr hp))

end SmoothBranching.Cau.Plus.Collar

namespace BlackHoleFormation.Bridge

variable {a : Bridge M N} {b : Bridge M X}

public lemma Closed.limit (cl : a.Closed) {ι : Type*} {l : Filter ι}
    {A B : ι → N} {x y}
    (hx : x ∈ a.D) (hy : y ∈ a.D)
    (sx : Tendsto A l (𝓝 x)) (sy : Tendsto B l (𝓝 y))
    (k : ∃ᶠ i in l, a.h.Causal a.D (A i) (B i)) :
    a.h.Causal a.D x y := by
  obtain ⟨C, c, eq⟩ := ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).isClosed_iff).mp cl
  refine (Set.ext_iff.mp eq (⟨x, hx⟩, ⟨y, hy⟩)).mp ?_
  exact c.mem_of_frequently_of_tendsto (k.mono fun i h =>
    (Set.ext_iff.mp eq (⟨_, h.left_mem⟩, ⟨_, h.right_mem⟩)).mpr h) (sx.prodMk_nhds sy)

variable [PathTheory] [PushAPI] [GeoAPI] [Nonempty N] [Nonempty X]
  {g : Lor M} {R : Set M} {p : Tangent M} {u : Tangent N} {v : Tangent X}
  (ha : a.Good g R) (hb : b.Good g R) (reg : g.Regular 2 R)
  (L : a.Flare p u) (H : b.Flare p v)
include ha hb reg L H

variable [LimitAPI]

public lemma transfer_chron {x} (hx : x ∈ a.patch)
    (k : a.h.Chron a.D (a.pick x) u.base) :
    x ∈ b.patch ∧ b.h.Chron b.D (b.pick x) v.base := by
  have d : ∀ᶠ t in atTop, a.pick (g.pos R p t) ∈ a.D :=
    (eventually_ge_atTop 0).mono fun _ ht => ha.subset (ha.pick_mem ((L.runs ha reg).path ht))
  obtain ⟨t, ht, kk⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_nhdsWithin_iff.mpr ⟨L.limit ha reg, d⟩).eventually
      (ha.outflow.eventually_right k))).exists
  have m := (ha.pick_chron reg.toGoodOn hx ((L.runs ha reg).path ht)).mp kk
  have hx' := hb.past (m.causal reg.toGoodOn) ((H.runs hb reg).path ht)
  refine ⟨hx', ?_⟩
  exact hb.outflow.pushUp.left
    ((hb.pick_chron reg.toGoodOn hx' ((H.runs hb reg).path ht)).mpr m) (H.reaches hb reg ht)

end BlackHoleFormation.Bridge

end OAI.MathematicalPhysics.VacuumCollapse
