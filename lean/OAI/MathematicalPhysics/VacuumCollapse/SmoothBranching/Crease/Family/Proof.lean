module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Compact families of horizon generators

This file applies the pin theorem to horizon generator segments arriving in
a fixed compact subset of the **physical** horizon. The key output (`Param`)
is parametrization by two coordinates and a time, on a compact parameter set,
with multiple preimages implying a crease. This is the mechanism used downstream
for panels and the crease obstruction. We also get the past approach to the pin
needed to signal to any physical horizon point.

Compare Ii2.2 (generator compactness), Ii3.2, Ik1–Ik2 of the manuscript. Here:

* We need only finite segments (`Seg`). Causally related points of the horizon
  are linked by null segments within it, by achronality and causal convexity.
  Every point has such an incoming segment, by existence of ancestors. Thus
  by no-corner any outgoing tangent ray is unique.
* A `Shot` is a segment shot from an early seam, parametrized by its slope
  state there. Consider all shots reaching a compact piece of horizon. They
  yield a family of states across the early seams, invariant under the slope
  flow, by tangent ray uniqueness and the geodesic equations in the chamber.
* Now `PinAPI` gives uniform approach of these states to the pin and smooth
  graph containment with two coordinates. (This is where in the manuscript
  one works with whole backwards tails.)
* One sufficiently early seam now works to parametrize the compact piece,
  by these coordinates plus affine time. We obtain compactness in these
  parameters directly, using compactness of the causal diamond and escape
  of causal geodesics from it. This substantiates the backwards parameter
  continuity used in Ik2. Here no generator compactness up to Scri is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family

set_option autoImplicit false

noncomputable section

section
namespace Input
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Slope
open scoped Topology _root_.Matrix _root_.ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {N : Mfd 4} {g : Lor N} {P H : Set N}
  {e : OpenPartialHomeomorph N (V 4)} {A : Set (V 3)}
  {m : V 4 → Mat 4 4} {τ : N → ℝ} (i : Input g P H e A m τ)
  {p q : Tangent N} {u v s t : ℝ} {x y : N} {K : Set N} {z : Z}

/-! ## Chamber geometry -/

include i

def slab (_i : Input g P H e A m τ) : Set (V 4) := {w | w 0 < 0 ∧ sp w ∈ interior A}

lemma target : i.slab ⊆ e.target := fun _ h => (i.chamber _ h.1 h.2).1

lemma toAmbient : (Lor.ofSlice m).IsoEmb g ∞ i.slab P e.symm := by
  have hopen : IsOpen i.slab :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_interior.preimage continuous_sp)
  apply ((g.isoEmb_chart_symm (k := ∞) i.chart).mono hopen i.target
    (fun _ h => (i.chamber _ h.1 h.2).2.1)).congr_cone
  · exact fun _ h => (i.chamber _ h.1 h.2).2.2.1.symm
  · exact fun _ _ => rfl

lemma coordRegular : (Lor.ofSlice m).Regular 2 i.slab :=
  i.toAmbient.two.regular i.regular.two reg_flat

def earlySet : Set N := e.symm '' i.slab

lemma toCoords : g.IsoEmb (Lor.ofSlice m) ∞ i.earlySet i.slab e :=
  i.toAmbient.inverse (fun _ h => e.right_inv (i.target h))

lemma mem_early (hx : x ∈ H) (hx0 : τ x < 0) : x ∈ i.earlySet := by
  obtain ⟨h1, h2, h3⟩ := i.early hx hx0
  exact ⟨_, ⟨h2.trans_lt hx0, h3⟩, e.left_inv h1⟩

def seed (_i : Input g P H e A m τ) (t : ℝ) (z : Z) : Tangent N :=
  tangentMap (flat 4) N e.symm ⟨pos t z, vec z⟩

def velocity (_i : Input g P H e A m τ) (p : Tangent N) : V 4 :=
  jac N (flat 4) e p.base *ᵥ p.vec

def state (p : Tangent N) : Z := Slope.state (e p.base) (i.velocity p)

lemma chart_one : IsChart N 1 e := i.chart.of_le (by decide)

lemma velocity_pos (hp : p.base ∈ i.earlySet) (hc : g.IsCausal p) (hn : p.vec ≠ 0) :
    0 < i.velocity p 0 := by
  have ht := i.toCoords.mapsTo hp
  apply (i.chamber _ ht.1 ht.2).2.2.2.causal_pos ((i.toCoords.causal_iff hp).mpr hc)
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (i.toCoords.det _ hp)))
  exact fun he => hn (hi (he.trans (Matrix.mulVec_zero _).symm))

lemma velocity_seed (hz : pos t z ∈ i.slab) : i.velocity (i.seed t z) = vec z := by
  have hj := i.chart_one.jac_right_inv (e.map_target (i.target hz))
  rw [e.right_inv (i.target hz)] at hj
  unfold velocity seed
  rw [tangentMap_base, tangentMap_vec]
  rw [Matrix.mulVec_mulVec, hj, Matrix.one_mulVec]

lemma seed_ne (hz : pos t z ∈ i.slab) : (i.seed t z).vec ≠ 0 := by
  intro he
  have hv := congrFun (i.velocity_seed hz) 0
  rw [velocity, he, Matrix.mulVec_zero, vec, tx_zero] at hv
  exact zero_ne_one hv

lemma state_seed (hz : pos t z ∈ i.slab) : i.state (i.seed t z) = z := by
  rw [state, i.velocity_seed hz]
  change Slope.state (e (e.symm (pos t z))) _ = _
  rw [e.right_inv (i.target hz)]
  simp only [Slope.state, pos, vec, tx_zero, sp_tx, inv_one, one_smul]

lemma state_eq (hp : p.vec ≠ 0) (hq : q.vec ≠ 0) (he : p.base = q.base)
    (hr : SameRay ℝ p.vec q.vec) : i.state p = i.state q := by
  obtain ⟨r, hr, hv⟩ := hr.exists_pos_right hp hq
  have hd : i.velocity p = r • i.velocity q := by
    rw [velocity, velocity, he, hv, Matrix.mulVec_smul]
  unfold state Slope.state
  rw [he, hd, Pi.smul_apply, smul_eq_mul, sp_smul, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

lemma seed_state [Slope.GeoAPI] (h : p.base ∈ e.source) (hp : e p.base 0 = t)
    (hv : 0 < i.velocity p 0) :
    i.seed t (i.state p) = (i.velocity p 0)⁻¹ • p := by
  rw [← hp, seed, state, Slope.pos_state, Slope.vec_state _ hv.ne']
  refine Tangent.ext (e.left_inv h) ?_
  change jac (flat 4) N e.symm (e p.base) *ᵥ (_ • i.velocity p) = _ • p.vec
  rw [Matrix.mulVec_smul, velocity, Matrix.mulVec_mulVec, i.chart_one.jac_left_inv h,
    Matrix.one_mulVec]

lemma cd_seed (hz : pos t z ∈ i.slab) :
    CdAt (flat 3 ×ᵐ flat 3) (N.TM i.regular.reg₂) ∞ (i.seed t) z := by
  let f (w : Z) : Tangent (flat 4) := ⟨pos t w, vec w⟩
  have hf : CdAt (flat 3 ×ᵐ flat 3) ((flat 4).TM reg_flat) ∞ f z := by
    apply cdAt_tangent_iff.mpr
    constructor
    · exact (cdAt_iff_contDiffAt (flat 3 ×ᵐ flat 3) (flat 4)).mpr
        (contDiffAt_const.tx contDiffAt_fst)
    · intro p _
      have he : Tangent.coord (flat 4) ((flat 4).chart p) ∘ f = vec :=
        funext fun w => Tangent.coord_self (f w)
      rw [he]
      exact (cdAt_iff_contDiffAt (flat 3 ×ᵐ flat 3) (flat 4)).mpr
        (contDiffAt_const.tx contDiffAt_snd)
  have hd := (i.toAmbient.cdAt hz).tangentMap (k := ∞) (p := f z) reg_flat i.regular.reg₂
  exact hd.comp (M := flat 3 ×ᵐ flat 3) (N := (flat 4).TM reg_flat) (f := f) z hf

/-! ## Horizon segments -/

/-- A causal geodesic segment of positive affine duration in the horizon,
given by initial tangent `p` and final affine time `u`. -/
structure Seg (_i : Input g P H e A m τ) (p : Tangent N) (u : ℝ) : Prop where
  start : p.base ∈ H
  causal : g.IsCausal p
  ne : p.vec ≠ 0
  pos : 0 < u
  lives : g.Lives P p u
  finish : g.pos P p u ∈ H

-- Bring in all further internal API classes together.

set_option linter.unusedSectionVars false

variable [Lor.PathTheory] [Lor.GeoAPI] [Lor.NormalAPI] [Lor.LimitAPI]
  [Slope.API] [Slope.GeoAPI]

lemma exists_seg (hx : x ∈ H) (hy : y ∈ H) (hc : g.Causal P x y) (ht : τ x < τ y) :
    ∃ p, p.base = x ∧ i.Seg p 1 ∧ g.pos P p 1 = y := by
  obtain ⟨v, hn, hv, _, hl, he⟩ :=
    i.regular.two.exists_null hc (i.achronal hx hy) (ne_of_apply_ne τ ht.ne)
  change g.pos P _ _ = y at he
  exact ⟨⟨x, v⟩, rfl, ⟨hx, hv, hn, zero_lt_one, hl, he.symm ▸ hy⟩, he⟩

lemma exists_arriving (hy : y ∈ H) : ∃ p, i.Seg p 1 ∧ g.pos P p 1 = y := by
  obtain ⟨t, ht⟩ := exists_lt (min 0 (τ y))
  obtain ⟨x, hx, hxt, hc⟩ := i.ancestor hy t (lt_min_iff.mp ht).1 (lt_min_iff.mp ht).2
  obtain ⟨p, _, hp⟩ := i.exists_seg hx hy hc (hxt.trans_lt (lt_min_iff.mp ht).2)
  exact ⟨p, hp⟩

namespace Seg

variable {i} (h : i.Seg p u)
include h

lemma sub : Icc 0 u ⊆ g.life P p :=
  Icc_subset_uIcc.trans h.lives.uIcc_subset

lemma geo : g.GeoOn (g.flow P p) (Icc 0 u) :=
  (i.regular.two.geoOn_flow _).mono h.sub

lemma left (hv : v ∈ Icc 0 u) : g.Causal P p.base (g.pos P p v) :=
  Lor.Lives.causal (h.sub hv) i.regular.two h.causal hv.1

lemma right (hv : v ∈ Icc 0 u) : g.Causal P (g.pos P p v) (g.pos P p u) :=
  i.regular.two.causal_pos h.causal (h.sub hv) h.lives hv.2

lemma mem (hv : v ∈ Icc 0 u) : g.pos P p v ∈ H :=
  i.convex h.start h.finish (h.left hv) (h.right hv)

lemma null : g.normSq p = 0 :=
  (i.regular.good _ h.lives.base_mem).bil_zero h.causal
    (fun ht => i.achronal h.start h.finish (h.lives.chron i.regular.two ht h.pos))

lemma incoming : g.Incoming H (g.pos P p u) (g.flow P p u).vec where
  causal := h.lives.isCausal i.regular.two h.causal
  null := (h.lives.normSq_flow i.regular.two).trans h.null
  ne := h.lives.flow_vec_ne_zero i.regular.two h.ne
  seg := ⟨g.flow P p, u, h.pos, h.geo, rfl, fun _ => h.mem⟩

lemma state_match (h' : i.Seg q v) (he : g.pos P p u = q.base) :
    i.state (g.flow P p u) = i.state q :=
  i.state_eq h.incoming.ne h'.ne he (i.regular.two.no_corner h.pos h'.pos
    h.causal h'.causal h.lives h'.lives he (i.achronal h.start h'.finish))

lemma state_unique (h' : i.Seg q v) (he : p.base = q.base) : i.state p = i.state q := by
  obtain ⟨a, ha, ha'⟩ := i.exists_arriving h.start
  exact (ha.state_match h ha').symm.trans (ha.state_match h' (ha'.trans he))

lemma cont : ContinuousOn (fun r => τ (g.pos P p r)) (Icc 0 u) :=
  i.cont.comp (fun _ hr => (Lor.Lives.continuousAt_path (h.sub hr)
    i.regular.two).continuousWithinAt) (fun _ => h.mem)

lemma early (hn : τ (g.pos P p u) < 0) (hv : v ∈ Icc 0 u) : τ (g.pos P p v) < 0 := by
  by_cases he : g.pos P p v = g.pos P p u
  · rwa [he]
  · exact (i.strict (h.mem hv) h.finish (h.right hv) he hn).trans hn

lemma ivt (ht : t ∈ uIcc (τ p.base) (τ (g.pos P p u))) :
    ∃ r ∈ Icc 0 u, τ (g.pos P p r) = t := by
  rw [← uIcc_of_le h.pos.le]
  exact intermediate_value_uIcc (show ContinuousOn (fun r => τ (g.pos P p r)) _ by
    rw [uIcc_of_le h.pos.le]; exact h.cont) (by simpa only [Lor.pos_zero] using ht)

lemma link (hn : τ (g.pos P p u) < 0) :
    Stays m (τ p.base) (i.state p) (τ (g.pos P p u)) A ∧
    flow m (τ p.base) (i.state p) (τ (g.pos P p u)) = i.state (g.flow P p u) := by
  let γ := g.flow P p
  let x (r : ℝ) := e (γ r).base
  let w (r : ℝ) := i.velocity (γ r)
  have hmem r hr := i.mem_early (h.mem (v := r) hr) (h.early hn hr)
  have ht r hr : x r 0 = τ (γ r).base := (i.early (h.mem hr) (h.early hn hr)).2.1
  have hgeo : Geo m x w (Icc 0 u) := by
    have hg := (i.toCoords.of_le (show 1 ≤ ∞ by decide)).geoOn
      (i.regular.two.mono i.toCoords.isOpen i.toAmbient.mapsTo.image_subset)
      i.coordRegular h.geo (fun r => hmem r)
    exact fun r hr => ⟨i.coordRegular.isMetricAt_flat (i.toCoords.mapsTo (hmem r hr)),
      (Lor.geoOn_flat_iff _).mp hg r hr⟩
  have hv r (hr : r ∈ Icc 0 u) : 0 < w r 0 := by
    have hl : g.Lives P p r := h.sub hr
    exact i.velocity_pos (hmem r hr) (hl.isCausal i.regular.two h.causal)
      (hl.flow_vec_ne_zero i.regular.two h.ne)
  have hs r (hr : r ∈ Icc 0 u) :
      Lives m (τ p.base) (i.state p) (τ (g.pos P p r)) ∧
      flow m (τ p.base) (i.state p) (τ (g.pos P p r)) = i.state (γ r) := by
    have hsub : uIcc 0 r ⊆ Icc 0 u :=
      (uIcc_of_le hr.1).symm ▸ Icc_subset_Icc le_rfl hr.2
    obtain ⟨hl, he, _⟩ := hgeo.toSlope hsub (fun r' hr' => hv _ (hsub hr'))
    rw [ht 0 (left_mem_Icc.mpr h.pos.le), ht r hr] at hl he
    have h0 : γ 0 = p := g.flow_zero ..
    simpa only [x, w, h0, Input.state] using And.intro hl he
  obtain ⟨hl, he⟩ := hs u (right_mem_Icc.mpr h.pos.le)
  refine ⟨⟨hl, ?_⟩, he⟩
  intro t ht'
  obtain ⟨r, hr, rfl⟩ := h.ivt ht'
  rw [(hs r hr).2]
  exact interior_subset (i.toCoords.mapsTo (hmem r hr)).2

end Seg

/-! ## Shots from early seams -/

/-- The state `z` on seam `t` reaches `K` on the horizon in affine time `u`.
The normalization is unit coordinate time velocity at the seam. -/
structure Shot (K : Set N) (t : ℝ) (z : Z) (u : ℝ) : Prop where
  slab : pos t z ∈ i.slab
  seam : τ (i.seed t z).base = t
  seg : i.Seg (i.seed t z) u
  target : g.pos P (i.seed t z) u ∈ K

def states (K : Set N) (t : ℝ) : Set Z := {z | ∃ u, i.Shot K t z u}

structure Deep (_i : Input g P H e A m τ) (K : Set N) (t : ℝ) : Prop where
  neg : t < 0
  lt : ∀ x ∈ K, t < τ x

/-- Shoot to `y` from a given ancestor. -/
lemma shot (hx : x ∈ H) (hy : y ∈ H) (hyK : y ∈ K) (hc : g.Causal P x y)
    (hd : i.Deep K t) (ht : τ x = t) :
    ∃ z u, i.Shot K t z u ∧ (i.seed t z).base = x ∧ g.pos P (i.seed t z) u = y := by
  obtain ⟨p, rfl, hp, he⟩ := i.exists_seg hx hy hc (ht.trans_lt (hd.lt y hyK))
  have h0 := ht.trans_lt hd.neg
  have hm := i.mem_early hx h0
  obtain ⟨hs, hτ, _⟩ := i.early hx h0
  let z := i.state p
  let u := i.velocity p 0
  have hu : 0 < u := i.velocity_pos hm hp.causal hp.ne
  have hslab : pos t z ∈ i.slab := by
    rw [show t = e p.base 0 from (hτ.trans ht).symm]
    simpa only [z, state, Slope.pos_state] using i.toCoords.mapsTo hm
  have hv : i.seed t z = u⁻¹ • p := i.seed_state hs (hτ.trans ht) hu
  have hb : (i.seed t z).base = p.base := by rw [hv]; rfl
  have hl : g.Lives P p (u⁻¹ * u) := by rw [inv_mul_cancel₀ hu.ne']; exact hp.lives
  have he' : g.pos P (i.seed t z) u = y := by
    rw [hv, Lor.pos, hl.flow_smul i.regular.two, inv_mul_cancel₀ hu.ne']
    exact he
  refine ⟨z, u, ⟨hslab, hb.symm ▸ ht, ?_, he'.symm ▸ hyK⟩, hb, he'⟩
  refine ⟨hb.symm ▸ hx, ?_, i.seed_ne hslab, hu, hv.symm ▸ hl.smul, he'.symm ▸ hy⟩
  rw [hv]
  exact hp.causal.smul (inv_nonneg.mpr hu.le)

lemma hits (hd : i.Deep K t) (hK : K ⊆ H) (hy : y ∈ K) :
    ∃ z u, i.Shot K t z u ∧ g.pos P (i.seed t z) u = y := by
  obtain ⟨x, hx, ht, hc⟩ := i.ancestor (hK hy) t hd.neg (hd.lt _ hy)
  obtain ⟨z, u, hz, _, he⟩ := i.shot hx (hK hy) hy hc hd ht
  exact ⟨z, u, hz, he⟩

namespace Shot

variable {w : Z} {i} (h : i.Shot K t z u)
include h

lemma reaches : g.Causal P (i.seed t z).base (g.pos P (i.seed t z) u) :=
  h.seg.left (right_mem_Icc.mpr h.seg.pos.le)

lemma state : i.state (i.seed t z) = z := i.state_seed h.slab

lemma null : b m t z = 0 :=
  neg_eq_zero.mpr ((i.toAmbient.bil h.slab _ _).symm.trans h.seg.null)

lemma neg : t < 0 := by simpa only [Slope.pos, tx_zero] using h.slab.1

lemma link (h' : i.Shot K s w v) (hts : t < s)
    (hc : g.Causal P (i.seed t z).base (i.seed s w).base) :
    Stays m t z s A ∧ flow m t z s = w := by
  obtain ⟨p, hb, hp, he⟩ := i.exists_seg h.seg.start h'.seg.start hc
    (by rw [h.seam, h'.seam]; exact hts)
  have hm := hp.link (by rw [he, h'.seam]; exact h'.neg)
  rw [hb, he, h.seam, h'.seam, hp.state_unique h.seg hb, hp.state_match h'.seg he,
    h.state, h'.state] at hm
  exact hm

lemma spatial : z.1 ∈ interior A := by simpa only [Slope.pos, sp_tx] using h.slab.2

/-- Shot states are invariant from one early seam to another. We only
need finite segments: pass to an ancestor or an intermediate point, then
shoot afresh toward the target. No-corner guarantees matching states. -/
lemma progress (hd : i.Deep K s) :
    Stays m t z s A ∧ flow m t z s ∈ i.states K s := by
  rcases lt_trichotomy t s with hts | rfl | hst
  · obtain ⟨r, hr, ht⟩ := h.seg.ivt (Icc_subset_uIcc
      ⟨(h.seam.trans_lt hts).le, (hd.lt _ h.target).le⟩)
    obtain ⟨w, v, h', hb, _⟩ :=
      i.shot (h.seg.mem hr) h.seg.finish h.target (h.seg.right hr) hd ht
    obtain ⟨hs, he⟩ := h.link h' hts (by rw [hb]; exact h.seg.left hr)
    exact ⟨hs, he.symm ▸ ⟨v, h'⟩⟩
  · rw [flow_self]
    refine ⟨⟨Lives.refl (i.coordRegular.isMetricAt_flat h.slab), ?_⟩, ⟨u, h⟩⟩
    rw [uIcc_self]
    intro r hr
    rw [mem_singleton_iff.mp hr, flow_self]
    exact interior_subset h.spatial
  · obtain ⟨x, hx, ht, hc⟩ :=
      i.ancestor h.seg.start s hd.neg (by rw [h.seam]; exact hst)
    obtain ⟨w, v, h', hb, _⟩ :=
      i.shot hx h.seg.finish h.target (hc.trans h.reaches) hd ht
    obtain ⟨hs, he⟩ := h'.link h hst (by rw [hb]; exact hc)
    rw [← he, hs.lives.flow_back]
    exact ⟨hs.symm, ⟨v, h'⟩⟩

end Shot

variable {period : ℝ}

lemma eventually_deep (hk : IsCompact K) (hK : K ⊆ H) (hpos : 0 < period) :
    ∀ᶠ n in atTop, i.Deep K (pinTime period n) := by
  obtain ⟨b, hb⟩ := hk.bddBelow_image (i.cont.mono hK)
  filter_upwards [(tendsto_pinTime hpos).eventually (eventually_lt_atBot (min 0 b))] with n hn
  obtain ⟨hn0, hnb⟩ := lt_min_iff.mp hn
  exact ⟨hn0, fun x hx => hnb.trans_le (hb ⟨x, hx, rfl⟩)⟩

lemma rays (hk : IsCompact K) (hK : K ⊆ H) (hpos : 0 < period) :
    PinRays A period m (fun n => i.states K (pinTime period n)) where
  progress := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (i.eventually_deep hk hK hpos)
    refine ⟨N, ?_⟩
    rintro n _ k hk z ⟨u, h⟩
    exact h.progress (hN k hk)
  null := Eventually.of_forall fun _ _ ⟨_, h⟩ => h.null
  achronal := by
    refine Eventually.of_forall ?_
    rintro n z ⟨u, h⟩ w ⟨v, h'⟩ hc
    exact i.achronal h'.seg.start h.seg.start (hc.map i.toAmbient.mapsTo
      (fun _ => i.toAmbient.cdAt_one)
      (fun _ hw _ => (i.toAmbient.time_iff hw).mpr))

/-! ## Compactness and crease detection -/

def shots (K : Set N) (t : ℝ) : Set (Z × ℝ) := {d | i.Shot K t d.1 d.2}

/-- Compactness including the final affine time. Starting states converge
(subsequentially, expressed here via an ultrafilter) in a compact subset of
the chamber. The geodesic started at the limit escapes a compact diamond,
so shot times stay in a closed interval of its domain. -/
lemma compact (hk : IsCompact K) (hK : K ⊆ H) (hd : i.Deep K t) {B : Set Z}
    (hb : IsCompact B) (hB : ∀ z ∈ B, pos t z ∈ i.slab) (hsub : i.states K t ⊆ B) :
    IsCompact (i.shots K t) := by
  let C := {x ∈ H | τ x = t}
  have hc : IsCompact C := i.slice t hd.neg
  let D := g.future P C ∩ g.past P K
  have hD : IsCompact D := i.diamond hc (fun _ h => h.1) hk hK
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro f hf
  let l : Filter (Z × ℝ) := f
  change ∀ᶠ d in l, i.Shot K t d.1 d.2 at hf
  obtain ⟨z, hz, hz'⟩ := hb.ultrafilter_le_nhds' (f.map Prod.fst)
    (hf.mono fun d h => hsub ⟨_, h⟩)
  change Tendsto Prod.fst l (𝓝 z) at hz'
  let p := i.seed t z
  have hzB := hB z hz
  have hp : Tendsto (fun d => i.seed t d.1) l (𝓝 p) :=
    (i.cd_seed hzB).continuousAt.tendsto.comp hz'
  have hpC : p.base ∈ C := hc.isClosed.mem_of_tendsto
    ((Tangent.continuous_base.tendsto p).comp hp)
    (hf.mono fun _ h => ⟨h.seg.start, h.seam⟩)
  have hpP := i.sub hpC.1
  have hpne : p.vec ≠ 0 := i.seed_ne hzB
  have hpc : g.IsCausal p := by
    by_contra hn
    obtain ⟨_, h, hn'⟩ := (hf.and (hp.eventually
      ((i.regular.isOpen_not_causal i.regular.isOpen).eventually_mem ⟨hpP, hn⟩))).exists
    exact hn'.2 h.seg.causal
  obtain ⟨s, hs, hl, hout⟩ := i.strong.exists_pos_notMem i.regular.two hpP hpc hpne hD
    (inter_subset_left.trans Lor.future_subset)
  have hlim := (hl.continuousAt_pos i.regular.two).tendsto.comp
    (hp.prodMk_nhds tendsto_const_nhds)
  have hbound : ∀ᶠ d in l, d.2 ∈ Icc 0 s := by
    filter_upwards [hf, hlim.eventually (hD.isClosed.isOpen_compl.eventually_mem hout)] with d h hn
    refine ⟨h.seg.pos.le, le_of_not_gt (fun hv => hn ?_)⟩
    have hs' : s ∈ Icc 0 d.2 := ⟨hs.le, hv.le⟩
    exact ⟨⟨_, ⟨h.seg.start, h.seam⟩, h.seg.left hs'⟩, ⟨_, h.target, h.seg.right hs'⟩⟩
  obtain ⟨u, hu, hu'⟩ := isCompact_Icc.ultrafilter_le_nhds' (f.map Prod.snd) hbound
  change Tendsto Prod.snd l (𝓝 u) at hu'
  have hlu := hl.of_mem (Icc_subset_uIcc hu)
  have huK : g.pos P p u ∈ K := hk.isClosed.mem_of_tendsto
    ((hlu.continuousAt_pos i.regular.two).tendsto.comp (hp.prodMk_nhds hu'))
    (hf.mono fun _ h => h.target)
  have hpos : 0 < u := by
    by_contra! hn
    rw [le_antisymm hn hu.1, Lor.pos_zero] at huK
    exact (hd.lt _ huK).ne hpC.2.symm
  refine ⟨(z, u), ⟨hzB, hpC.2, ⟨hpC.1, hpc, hpne, hpos, hlu, hK huK⟩, huK⟩, ?_⟩
  exact tendsto_id'.mp (hz'.prodMk_nhds hu')

lemma comparable (hc : g.IsCausal p) (hu : g.Lives P p u) (hv : g.Lives P p v) :
    g.Causal P (g.pos P p u) (g.pos P p v) ∨ g.Causal P (g.pos P p v) (g.pos P p u) :=
  (le_total u v).imp (i.regular.two.causal_pos hc hu hv) (i.regular.two.causal_pos hc hv hu)

section
variable {i} {w : Z}

lemma Seg.comparable_start (h : i.Seg p u) (h' : i.Seg q v)
    (he : g.pos P p u = g.pos P q v)
    (hr : SameRay ℝ (g.flow P p u).vec (g.flow P q v).vec) :
    g.Causal P p.base q.base ∨ g.Causal P q.base p.base := by
  obtain ⟨r, _, hr⟩ := hr.exists_pos_left h.incoming.ne h'.incoming.ne
  have ht : r • g.flow P p u = g.flow P q v := Tangent.ext he hr
  have hl := i.regular.two.lives_smul.mp
    (show g.Lives P (r • g.flow P p u) (-v) by
      rw [ht]; exact h'.lives.back i.regular.two)
  have hb : g.pos P (g.flow P p u) (r * -v) = q.base := by
    have hf := (hl.flow_smul i.regular.two).symm
    rw [ht, h'.lives.flow_back i.regular.two] at hf
    have hbase := congrArg Tangent.base hf
    exact hbase
  have hc := i.comparable (h.lives.isCausal i.regular.two h.causal)
    (h.lives.back i.regular.two) hl
  rwa [hb, Lor.pos, h.lives.flow_back i.regular.two] at hc

lemma Shot.unique (h : i.Shot K t z u) (h' : i.Shot K t w v)
    (hc : g.Causal P (i.seed t z).base (i.seed t w).base) : z = w := by
  have hb : (i.seed t z).base = (i.seed t w).base := by
    by_contra hn
    have ht := i.strict h.seg.start h'.seg.start hc hn (h'.seam.trans_lt h'.neg)
    rw [h.seam, h'.seam] at ht
    exact lt_irrefl _ ht
  have he := h.seg.state_unique h'.seg hb
  rwa [h.state, h'.state] at he

lemma Shot.crease (h : i.Shot K t z u) (h' : i.Shot K t w v)
    (he : g.pos P (i.seed t z) u = g.pos P (i.seed t w) v)
    (hn : (z, u) ≠ (w, v)) : g.CreaseAt H (g.pos P (i.seed t z) u) := by
  have ha := h'.seg.incoming
  rw [← he] at ha
  refine ⟨_, _, h.seg.incoming, ha, fun hr => hn ?_⟩
  have hw : z = w := (h.seg.comparable_start h'.seg he hr).elim
    (h.unique h') (fun hc => (h'.unique h hc).symm)
  subst w
  have ht := i.strong.injOn_pos i.regular.two h.seg.causal h.seg.ne h.seg.lives h'.seg.lives he
  rw [ht]

end

/-! ## Parametrization and approach -/

lemma exists_param (hK : K ⊆ H) (hd : i.Deep K t) (hc : IsCompact (i.shots K t))
    (hg : HasPinGraph (i.states K t)) : ∃ D F, IsParam g P H K D F := by
  obtain ⟨π, σ, hπ, hσ⟩ := hg
  let D := Prod.map π id '' i.shots K t
  have mem (a : V 2 × ℝ) (ha : a ∈ D) :
      i.Shot K t (σ a.1) a.2 ∧ π (σ a.1) = a.1 ∧ ContDiffAt ℝ ∞ σ a.1 := by
    obtain ⟨⟨z, u⟩, h, rfl⟩ := ha
    obtain ⟨he, hs⟩ := hσ z ⟨u, h⟩
    change i.Shot K t (σ (π z)) u ∧ π (σ (π z)) = π z ∧ ContDiffAt ℝ ∞ σ (π z)
    rw [he]
    exact ⟨h, rfl, hs.self_of_nhds⟩
  refine ⟨D, fun a => g.pos P (i.seed t (σ a.1)) a.2, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hc.image (hπ.prodMap continuous_id)
  · apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact (mem a ha).1.target
    · intro x hx
      obtain ⟨z, u, h, he⟩ := i.hits hd hK hx
      refine ⟨(π z, u), ⟨(z, u), h, rfl⟩, ?_⟩
      change g.pos P (i.seed t (σ (π z))) u = x
      rwa [(hσ z ⟨u, h⟩).1]
  · intro a ha
    obtain ⟨h, _, hs⟩ := mem a ha
    have hs' := (cdAt_iff_contDiffAt (flat 2) (flat 3 ×ᵐ flat 3)).mpr hs
    have hseed := (i.cd_seed h.slab).comp (M := flat 2) (N := flat 3 ×ᵐ flat 3) a.1 hs'
    have hprod := CdAt.prodMap (M := flat 2) (N := line) a hseed (reg_line (k := ∞) a.2)
    exact (h.seg.lives.cdAt_pos_infty i.regular).comp (M := flat 2 ×ᵐ line)
      (N := N.TM i.regular.reg₂ ×ᵐ line) (f := Prod.map _ _) a hprod
  · intro a ha b hb he hn
    apply (mem a ha).1.crease (mem b hb).1 he
    intro he'
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    exact hn (Prod.ext ((mem a ha).2.1.symm.trans ((congrArg π h1).trans (mem b hb).2.1)) h2)
  · intro a ha b hb he
    have h := (mem a ha).1
    rw [he] at h ⊢
    exact i.comparable h.seg.causal h.seg.lives (mem b hb).1.seg.lives

end Input

public theorem makeAPI [Lor.PathTheory] [Lor.GeoAPI] [Lor.NormalAPI] [Lor.LimitAPI]
    [Slope.API] [Slope.GeoAPI] [PinAPI] : API where
  param_and_approach {N g P H e A m₀ m τ period z L} i hs ha := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨p, h, rfl⟩ := i.exists_arriving hx
      exact ⟨_, h.incoming⟩
    · intro K hk hK
      obtain ⟨hc, hg⟩ := PinAPI.pinTheorem hs ha (i.rays hk hK hs.period)
      have hz : z ∈ Prod.fst ⁻¹' (interior A) := hs.stays.start
      obtain ⟨B, hb, hzB, hB⟩ := exists_compact_subset (isOpen_interior.preimage continuous_fst) hz
      obtain ⟨n, hd, hsub, hgraph⟩ := ((i.eventually_deep hk hK hs.period).and
        ((hc B (mem_interior_iff_mem_nhds.mp hzB)).and hg)).exists
      refine i.exists_param hK hd (i.compact hk hK hd hb ?_ hsub) hgraph
      intro w hw
      exact ⟨by simpa only [Slope.pos, tx_zero] using hd.neg, by
        simpa only [Slope.pos, sp_tx] using (show w.1 ∈ interior A from hB hw)⟩
    · intro x hx U hU
      have hk : IsCompact ({x} : Set N) := isCompact_singleton
      have hK : ({x} : Set N) ⊆ H := Set.singleton_subset_iff.mpr hx
      have hc := (PinAPI.pinTheorem hs ha (i.rays hk hK hs.period)).1
        (Prod.fst ⁻¹' U) (continuous_fst.continuousAt hU)
      filter_upwards [i.eventually_deep hk hK hs.period, hc] with n hd hc'
      obtain ⟨w, u, h, he⟩ := i.hits hd hK (Set.mem_singleton x)
      exact ⟨w.1, h.spatial, hc' ⟨u, h⟩, h.seg.start, he ▸ h.reaches⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.Family.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family
