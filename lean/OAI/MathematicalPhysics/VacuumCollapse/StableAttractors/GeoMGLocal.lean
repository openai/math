module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRigidity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalThicken

/-!
# Choquet–Bruhat–Geroch: local theory

Internal to `Geo.MG.API`.

Here we set up partial developments of any part of the initial data,
especially one-sided developments. We flatten the markings and use the
local PDE results ([V] A6.4) for local existence, geometric uniqueness,
and recovery of regularity.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

namespace CBG

/-! ## Bundled developments -/

/-- Initial problem, with no constraint/validity hypotheses yet. -/
structure Prob where
  M : Atlas 3
  good : M.Good ⊤
  openM : M.Open
  Λ : ℝ
  d : CData M

variable {P : Prob} {S T : ST}

/-- Realization of initial data at a point. -/
structure RealAt (P : Prob) (S : ST) (m : P.M → S) (x : P.M) : Prop where
  mem : x ∈ P.M.pts
  map : P.M.MapAt S.toAtlas 40 m x
  space : S.SpacelikeAt P.M m x
  eq : (S.induced P.M m).eval x = P.d.eval x

/-- Local part of the development structure: only an open subset (`src`) of the
initial manifold need be marked. No Cauchy property. -/
structure Core (P : Prob) extends Dev P.M where
  reg : toST.Regular 40
  vac : toST.Vacuum P.Λ
  src : Set P.M
  srcOpen : RelOpen P.M.pts src
  emb : RelEmbedding src toST.pts mark
  real : ∀ ⦃x⦄, x ∈ src → RealAt P toST mark x

instance : CoeSort (Core P) Type where coe A := A.Pt

/-- Image of the marking. -/
def Core.seam (A : Core P) : Set A := A.mark '' A.src

/-- Partial two-sided development. -/
structure Full (P : Prob) extends Core P where
  op : toST.Open
  sc : toST.SC
  cauchy : toST.Cauchy toCore.seam

/-- Partial one-sided development. -/
structure Side (P : Prob) extends Core P where
  sc : toST.SC
  baseOk : toST.Base toCore.seam
  based : toST.Based

instance : CoeSort (Full P) Type where coe A := A.Pt
instance : CoeSort (Side P) Type where coe A := A.Pt
instance : CoeOut (Full P) (Core P) where coe := Full.toCore
instance : CoeOut (Side P) (Core P) where coe := Side.toCore

abbrev Prob.rev (P : Prob) : Prob := { P with d := (P.d.1, -P.d.2) }

theorem k1 : (1 : ℕ∞) ≤ 40 := by decide
theorem k2 : (2 : ℕ∞) ≤ 40 := by decide
theorem ks : (40 : ℕ∞) ≤ 40+1 := by decide

theorem Prob.g40 (P : Prob) : P.M.Good 40 := P.good.of_le le_top
theorem Prob.g2 (P : Prob) : P.M.Good 2 := P.good.of_le le_top

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Regular.lo (hs : S.Regular 40) :
    S.toAtlas.Good 40 := hs.good.of_le ks

namespace RealAt

variable {x : P.M} {m : P.M → S}

theorem pt (h : RealAt P S m x) : m x ∈ S.pts := h.map.mem_pts h.mem

theorem congr (h : RealAt P S m x) {m' : P.M → S} (he : m' =ᶠ[𝓝[P.M.pts] x] m) :
    RealAt P S m' x :=
  ⟨h.mem, h.map.congr P.good h.mem he, h.space.congr P.good h.mem he,
    (ST.induced_congr P.good h.mem he).trans h.eq⟩

theorem post (h : RealAt P S m x) {f : S → T} (hf : S.PieceAt T 40 f (m x))
    (hs : S.Regular 40) (ht : T.Regular 40) : RealAt P T (f ∘ m) x :=
  ⟨h.mem, (hf.reg.of_le ks).comp h.map P.g40 hs.lo ht.lo h.mem,
    (hf.spacelikeAt_iff (h.map.of_le k1) P.good hs ht h.mem).mpr h.space,
    (hf.induced_map h.space (h.map.of_le k2) P.g2 (hs.of_le k1) (ht.of_le k1) h.mem).trans h.eq⟩

theorem sub (h : RealAt P S m x) (hs : S.Regular 40) {D : Set S} (hD : S.ThickSub D)
    (hd : ∀ᶠ y in 𝓝[P.M.pts] x, m y ∈ D) : RealAt P (S.sub D) m x := by
  have hm : P.M.MapAt (S.sub D).toAtlas 40 m x := h.map.sub_cod hd
  have ht := hs.sub hD
  have hi := ((hs.of_le k1).isoEmb_incl hD).isoAt (hm.mem_pts h.mem)
  have hsp := (hi.spacelikeAt_iff (hm.of_le k1) P.good ht hs h.mem).mp h.space
  exact ⟨h.mem, hm, hsp, (hi.induced_map hsp (hm.of_le k2) P.g2 (ht.of_le k1)
    (hs.of_le k1) h.mem).symm.trans h.eq⟩

theorem rev (h : RealAt P S m x) (hs : S.Regular 40) : RealAt P.rev S.rev m x := by
  -- Metric unchanged, second form switches sign.
  refine ⟨h.mem, h.map, h.space, ?_⟩
  change (S.rev.induced P.M m).eval x = (P.d.1 x, -(P.d.2 x))
  rw [CData.eval, h.space.induced_rev hs h.pt]
  exact congrArg (fun p => (p.1, -p.2)) h.eq

end RealAt

namespace Core

variable (A : Core P) {x : P.M}

theorem r1 : A.Regular 1 := A.reg.of_le k1
theorem r2 : A.Regular 2 := A.reg.of_le k2
theorem good : A.Good (40+1) := A.reg.good

theorem mem (hx : x ∈ A.src) : x ∈ P.M.pts := A.srcOpen.1 hx
theorem mark_mem (hx : x ∈ A.src) : A.mark x ∈ A.seam := mem_image_of_mem _ hx
theorem seam_sub : A.seam ⊆ A.pts := A.emb.maps.image_subset
theorem pt (hx : x ∈ A.src) : A.mark x ∈ A.pts := (A.real hx).pt

theorem ev (hx : x ∈ A.src) : ∀ᶠ y in 𝓝[P.M.pts] x, y ∈ A.src := A.srcOpen.2 _ hx

theorem tendsto (hx : x ∈ A.src) : Tendsto A.mark (𝓝[P.M.pts] x) (𝓝[A.pts] (A.mark x)) :=
  (A.real hx).map.tendsto

theorem seam_map (hx : x ∈ A.src) :
    map A.mark (𝓝[P.M.pts] x) = 𝓝[A.seam] (A.mark x) := by
  rw [← A.srcOpen.nhdsWithin_eq hx]
  exact A.emb.map_nhdsWithin hx

end Core

def Full.flip (A : Full P) : Full P.rev where
  toST := A.rev
  mark := A.mark
  src := A.src
  reg := A.reg.rev
  vac := A.vac
  srcOpen := A.srcOpen
  emb := A.emb
  real _ hx := (A.real hx).rev A.reg
  op := A.op
  sc := A.sc
  cauchy := A.cauchy.rev A.r1

/-! ## One-sided causality and descent -/

-- The causal relation is reflexive.

def Side.past (A : Side P) (p : A) : Set A := {q | A.Le q p}

namespace Side

variable (A : Side P) {p q : A}

theorem gated : A.Gated := A.baseOk.gated A.r1
theorem lc : A.LC := A.gated.lc
theorem gh : A.GH := A.based.gh A.r1 A.lc A.sc
theorem past_sub (p : A) : A.past p ⊆ A.pts :=
  fun _ (h : A.Le _ _) => h.left

theorem compact (hp : p ∈ A.pts) : IsCompact (A.past p) := by
  have e : A.past p = A.rev.J {p} := by
    ext q
    rw [ST.mem_J_singleton, ST.rev_le A.r1]
    rfl
  rw [e]
  exact A.based.compact_past A.r1 A.lc A.sc (singleton_subset_iff.mpr hp) isCompact_singleton

/-- Induction on compact past for an open property. -/
theorem descend (hp : p ∈ A.pts) (R : A → Prop)
    (openR : ∀ q, A.Le q p → R q → ∀ᶠ x in 𝓝[A.pts] q, R x)
    (step : ∀ q, A.Le q p → (∀ r, A.Le r q → r ≠ q → R r) → R q) :
    R p := by
  by_contra hn
  let U := A.past p ∩ {q | R q}
  have op : RelOpen (A.past p) U :=
    ⟨inter_subset_left, fun q h => inter_mem self_mem_nhdsWithin
      (nhdsWithin_mono q (A.past_sub p) (openR q h.1 h.2))⟩
  obtain ⟨q, ⟨hq, hqn⟩, hmin⟩ := A.gh.minimal (sdiff_subset.trans (A.past_sub p))
    (op.relClosed_diff.isCompact (A.compact hp))
    ⟨p, ST.Le.refl hp, fun h => hn h.2⟩
  refine hqn ⟨hq, step q hq (fun r hr ne => ?_)⟩
  by_contra hf
  exact ne (hmin r ⟨hr.trans hq, fun h => hf h.2⟩ hr)

theorem minimal (hp : p ∈ A.seam) (hq : A.Le q p) : q = p :=
  (A.baseOk.face _ hp).minimal A.r1 hq

theorem foot (hp : p ∈ A.pts) : p ∈ A.J A.seam :=
  A.based.mem_J A.r1 A.baseOk A.sc hp

theorem ne (h : A.Lt p q) : p ≠ q := by
  rintro rfl
  exact A.gh.strong.asymm A.r1 h (h.le A.r1)

/-- Upper semicontinuity of causal past. -/
theorem upper (hp : p ∈ A.pts) {R : A → Prop}
    (hR : ∀ q, A.Le q p → ∀ᶠ x in 𝓝[A.pts] q, R x) :
    ∀ᶠ x in 𝓝[A.pts] p, ∀ q, A.Le q x → R q := by
  have ev := eventually_of_closed_image A.Le (fun _ => A.based.relClosed_J A.r1 A.lc A.sc)
    hp (fun q _ => hR q)
  exact ev.mono fun _ e _ le => e _ le.left le

theorem small (hp : p ∈ A.seam) {R : A → Prop} (hR : ∀ᶠ x in 𝓝[A.pts] p, R x) :
    ∀ᶠ x in 𝓝[A.pts] p, ∀ q, A.Le q x → R q :=
  A.upper (A.seam_sub hp) (fun _ le => (A.minimal hp le).symm ▸ hR)

end Side

/-! ## Temporal charts

We keep 35 orders here. This leaves room for charts coming from
exponential maps in the closed graph argument. "Rep" means regular
representative through a possible boundary.
-/

abbrev Core.metric (A : Core P) (c : Chart 4 A) : X 4 → Mat 4 := c.repMetric 35 A.g

/-- A temporal chart at a point. -/
structure Tube (A : Core P) (c : Chart 4 A) (x : X 4) : Prop where
  chart : A.IsChart (35+1) c
  mem : x ∈ c.box
  time : IsTime (c.metric A.g x) (c.cov A.τ x) dtCov

namespace Tube

variable {A B : Core P} {c : Chart 4 A} {b : Chart 4 B} {x : X 4} (h : Tube A c x)
include h

theorem chart2 : A.IsChart 2 c := h.chart.of_le (by decide)

theorem rep : c.RepMetricAt 35 A.g x (A.metric c) :=
  ((A.reg.of_le (by decide)).repMetric h.chart).repAt h.mem

theorem eq : A.metric c x = c.metric A.g x := h.rep.eq_at h.mem

theorem ori : Oriented (c.metric A.g x) (c.cov A.τ x) :=
  A.reg.oriented_chart h.chart.toValid h.mem

theorem temp : TemporalAt 35 (A.metric c) x :=
  TemporalAt.of_metricAt h.rep.metricAt (by rw [h.eq]; exact h.ori.oriented h.time)

theorem eventually : ∀ᶠ y in 𝓝[c.box] x, Tube A c y := by
  have hs := A.r1.chart h.chart2
  filter_upwards [eventually_mem_nhdsWithin,
    hs.isTime_coord h.mem h.time tendsto_id tendsto_const_nhds]
    with y hy ht using ⟨h.chart, hy, ht⟩

/-- Around an interior point we have tube coordinates through a full neighborhood. -/
theorem eventually_of_interior (hi : A.Interior (c.pt x)) : ∀ᶠ y in 𝓝 x, Tube A c y := by
  have hb := (h.chart.interior_iff A.good (h.chart.inv_maps h.mem)).mp hi
  rw [h.chart.right h.mem] at hb
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hb)]
  exact h.eventually

theorem vac : Loc.Einstein P.Λ (A.metric c) x :=
  A.vac.chart A.r2 h.chart2 h.mem (h.rep.of_le (by decide))

private theorem future_chart (v) :
    (A.inChart c).Future x v ↔ Future (A.metric c x) dtCov v := by
  rw [h.eq]
  exact h.ori.future_iff h.time

private theorem reg : (A.inChart c).Regular 1 := A.r1.chart h.chart2

/-- Lift a coordinate isometry germ. -/
theorem lift {p : A} (hp : p ∈ c.dom) (ex : c.coord p = x) {F : X 4 → X 4}
    (hb : Tube B b (F x)) (hf : CAt 2 F x)
    (hm : ∀ᶠ y in 𝓝[c.box] x, F y ∈ b.box)
    (hi : ∀ᶠ y in 𝓝[c.box] x, Loc.Iso (A.metric c) (B.metric b) F y) :
    A.IsoAt B.toST (b.pt ∘ F ∘ c.coord) p := by
  have map : (A.inChart c).MapAt (B.inChart b).toAtlas 2 F x :=
    (Atlas.mapAt_from_euclid h.mem).mpr ((Atlas.plotAt_euclid h.mem).mpr
      ⟨hm, .of_cAt hf (by decide)⟩)
  have hj := eventually_eJac_eq h.chart.thick (hf.of_le (by decide)) .rfl
  have coord : (A.inChart c).IsoAt (B.inChart b) F x := by
    apply And.elim (ST.IsoAt.mk map)
    apply eventually_and.mp
    filter_upwards [hi, hj, h.eventually, map.tendsto.eventually hb.eventually]
      with y iso ej ha hb
    have e : (A.inChart c).diff (B.inChart b).toAtlas F y = jac F y :=
      (Atlas.diff_euclid ha.mem hb.mem).trans ej
    rw [Atlas.pull, e]
    constructor
    · rw [← ha.eq, ← hb.eq]
      exact iso.pull
    exact fun v hv => (hb.future_chart _).mpr ((iso.future _).mpr ((ha.future_chart v).mp hv))
  have post := (B.r1.isoEmb_pt hb.chart2).isoAt hb.mem
  subst x
  exact (post.comp coord h.reg hb.reg B.r1 h.mem).comp
    (A.r1.isoAt_coord h.chart2 hp) A.r1 h.reg B.r1 (h.chart.mem hp)

private theorem tempo {p : A} (hp : p ∈ c.dom) (ex : c.coord p = x) :
    A.TempoAt (fun q => c.coord q 0) p := by
  subst x
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have pt := h.chart.mem hp
  have cone := (A.r1.isoAt_coord h.chart2 hp).coneIsoAt A.r1 h.reg pt
  refine ST.TempoAt.comp (g := L) ?_ A.r1 h.reg pt cone.toConeMapAt
  refine (ST.tempoAt_coord h.reg h.mem L.contDiff.contDiffAt).mpr (fun v hv hn => ?_)
  rw [L.fderiv]
  exact h.temp.temporal.coord_pos ((h.future_chart v).mp hv) hn

end Tube

/-- Lift causal precedence in a temporal chart with the representative metric. -/
theorem tube_le {A : Core P} {c : Chart 4 A} {s : Set (X 4)} (hs : IsOpen s)
    (h : ∀ x ∈ s, Tube A c x) {x y} (le : (ST.coord s (A.metric c)).Le x y) :
    A.Le (c.pt x) (c.pt y) := by
  have reg := ST.regular_coord_temporal (thick_of_isOpen hs) (fun x hx => (h x hx).temp)
  have r := reg.of_le (by decide : (1 : ℕ∞) ≤ 35)
  have hi := (h x le.left).chart2.inner A.good (relOpen_inter hs)
  have iso : (ST.coord (c.inner s).box (A.metric c)).IsoEmb A.toST c.pt :=
    A.r1.isoEmb_rep hi (fun _ hz => (h _ hz.2).eq) (fun _ hz => (h _ hz.2).time)
  have box : (c.inner s).box = s :=
    inter_eq_self_of_subset_right (fun _ hz => (h _ hz).mem)
  rw [box] at iso
  exact le.map_le r A.r1 fun _ hz => ((iso.isoAt hz).coneIsoAt r A.r1 hz).toConeMapAt

/-! ## Flattening

We put the seam in the standard slice t = 0 of a temporal chart
(any prescribed initial coordinates). We keep just order 40 here,
since the marking might be only that regular.
-/

def e0 : X 4 := X.cons 1 0

/-- A chart b flattening the marking. -/
structure Flat (A : Core P) (c : Chart 3 P.M) (b : Chart 4 A) (x : P.M) : Prop where
  src : x ∈ A.src
  base : P.M.IsChart ⊤ c
  chart : A.IsChart 40 b
  mem : x ∈ c.dom
  dom : A.mark x ∈ b.dom
  eq : b.coord ∘ A.mark =ᶠ[𝓝[P.M.pts] x] X.cons 0 ∘ c.coord
  time : Timelike (b.metric A.g (b.coord (A.mark x))) (b.cov A.τ (b.coord (A.mark x))) e0

private theorem finite40 : (40 : ℕ∞) ≠ ⊤ := by decide

private theorem n40 : ((40 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private theorem consReg {k : WithTop ℕ∞} : ContDiff ℝ k (X.cons 0 : X 3 → X 4) :=
  X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)

private theorem consCont : Continuous (X.cons 0 : X 3 → X 4) :=
  (consReg (k := 1)).continuous

private theorem tail_tendsto (x : X 3) : Tendsto X.tail (𝓝 (X.cons 0 x)) (𝓝 x) := by
  nth_rw 2 [← X.tail_cons 0 x]
  exact (X.tailL 3).continuous.continuousAt

-- Invert φ to obtain new coordinates even if there is a boundary.

private theorem new_chart (hs : S.Regular 40) {p : S} {c : Chart 4 S}
    (hc : S.IsChart 40 c) (hp : p ∈ c.dom)
    {φ : X 4 → X 4} {x : X 4} (hr : CAt 40 φ x)
    (hd : (jac φ x).det ≠ 0) (he : c.coord p = φ x)
    {v : X 4} (hv : (jac φ x).mv e0 = (c.jac p).mv v) :
    ∃ b ψ, S.IsChart 40 b ∧ p ∈ b.dom ∧ b.coord = ψ ∘ c.coord ∧
      ψ ∘ φ =ᶠ[𝓝 x] id ∧ (b.jac p).mv v = e0 := by
  have hd' : (eJac univ φ x).det ≠ 0 := by
    rwa [eJac_of_cAt thick_univ (mem_univ _) (hr.of_le (WithTop.coe_le_coe.mpr k1))]
  obtain ⟨ψ, hψ⟩ := (CNearAt.of_cAt hr finite40).exists_inverse thick_univ
    (mem_univ _) (Mat.mv_injective hd') k1
  rw [nhdsWithin_univ] at hψ
  have e : ψ ∘ φ =ᶠ[𝓝 x] id := hψ.mono fun _ h => h.1
  have h := jac_congr e
  rw [jac_comp (hψ.self_of_nhds.2.differentiableAt n40) (hr.differentiableAt n40),
    jac_id, ← he] at h
  have hdψ : (jac ψ (c.coord p)).det ≠ 0 := by
    refine left_ne_zero_of_mul (b := (jac φ x).det) ?_
    rw [← Mat.det_mm, h, Mat.det_one]
    exact one_ne_zero
  have rψ : CAt 40 ψ (c.coord p) := he.symm ▸ hψ.self_of_nhds.2
  have coord := hc.funcAt_coord hp
  have reg := coord.post_local hs.lo (rψ.eventually (by simp))
  have formula (u) :
      S.deriv (ψ ∘ c.coord) p u = (jac ψ (c.coord p)).mv ((c.jac p).mv u) := by
    rw [(coord.of_le k1).deriv_post hs.lo (hc.mem hp)
      (rψ.of_le (WithTop.coe_le_coe.mpr k1)), hc.deriv_coord hs.lo hp, jac_mv]
  have hi : Function.Injective (S.deriv (ψ ∘ c.coord) p) := by
    intro u w eq
    rw [formula, formula] at eq
    exact Mat.mv_injective (hc.det p hp) (Mat.mv_injective hdψ eq)
  obtain ⟨b, hb, hp', he'⟩ := reg.exists_chart hs.lo k1 (hc.mem hp) hi
  refine ⟨b, ψ, hb, hp', he', e, ?_⟩
  rw [← hb.deriv_coord hs.lo hp', he', formula, ← hv, ← Mat.mm_mv, h, Mat.one_mv]

-- In any original chart, take the new inverse coordinates φ
-- by translating the marking representing function F in fixed timelike
-- direction v. Spacelikeness gives a nonsingular derivative.

private theorem flatten (A : Core P) {c : Chart 3 P.M} (hc : P.M.IsChart ⊤ c)
    {x} (hx : x ∈ A.src) (hxc : x ∈ c.dom) :
    ∃ b, Flat A c b x := by
  obtain ⟨a, ha, hp⟩ := A.good.exists_chart (A.pt hx)
  obtain ⟨F, hF⟩ :=
    (A.real hx).map.exists_rep P.good A.good (hc.of_le le_top) (ha.of_le ks) hxc hp
  have e := hF.coord_map hc.toValid hxc
  have rep := A.reg.repMetricAt ha hp
  have pos := (ST.spacelikeAt_chart ((A.real hx).map.of_le k1) P.good A.reg hc ha hxc hp
    (hF.of_le k1) rep).mp (A.real hx).space
  rw [pullMetric, e, rep.eq_at (ha.maps hp)] at pos
  obtain ⟨v, hv⟩ : ∃ v, A.Timelike (A.mark x) v :=
    ⟨_, (A.reg.oriented _ (A.pt hx)).timelike_dual⟩
  have ht := (ST.timelike_chart ha.toValid hp v).mpr hv
  obtain ⟨φ, hr, hφ, det, j0⟩ := exists_thickening k1 hF.reg pos ht.1
  obtain ⟨b, ψ, hb, hp', eb, ei, ej⟩ := new_chart A.reg (ha.of_le ks) hp hr
    det (by rw [hφ, e]) j0
  refine ⟨b, hx, hc, hb, hxc, hp', ?_, ?_⟩
  · rw [eb]
    have t := hc.coord_tendsto hxc
    have t' := consCont.continuousAt.tendsto.comp (t.mono_right nhdsWithin_le_nhds)
    filter_upwards [t.eventually (hF.eventually finite40), hc.dom_mem hxc,
      t'.eventually ei] with y hF hy ey
    show ψ (a.coord (A.mark y)) = _
    rw [← hF.coord_map hc.toValid hy, ← hφ]
    exact ey
  · rw [← ej]
    exact (ST.timelike_chart hb.toValid hp' v).mpr hv

-- In temporal coordinates flattening m, realizing at x becomes an
-- identity of coordinate data. Also used in reverse for seed creation.

private theorem real_iff {m : P.M → S} {x : P.M} {c : Chart 3 P.M} {b : Chart 4 S}
    {G : X 4 → Mat 4} (hs : S.Regular 1)
    (hc : P.M.IsChart 2 c) (hb : S.IsChart 2 b)
    (hx : x ∈ c.dom) (hp : m x ∈ b.dom)
    (hm : P.M.MapAt S.toAtlas 40 m x)
    (rep : RepAt 2 (b.coord ∘ m ∘ c.pt) c.box (c.coord x) (X.cons 0))
    (hg : b.RepMetricAt 1 S.g (b.coord (m x)) G)
    (ht : (S.inChart b).IsTime (b.coord (m x)) dtCov) :
    RealAt P S m x ↔ Loc.data G 0 (c.coord x) = (c.data P.d).eval (c.coord x) := by
  have temp : Temporal (G (X.cons 0 (c.coord x))) := by
    rw [rep.coord_map hc.toValid hx, hg.eq_at (hb.maps hp)]
    exact (hs.oriented_chart hb.toValid (hb.maps hp)).oriented ht
  have space : S.SpacelikeAt P.M m x := by
    rw [ST.spacelikeAt_chart (hm.of_le k1) P.good hs hc hb hx hp (rep.of_le (by decide)) hg,
      pullMetric_cons]
    exact temp.slice_posDef
  rw [← induced_cons temp, ← space.induced_chart_time (τ := fun _ => dtCov)
    (hm.of_le k2) P.g2 hs hc hb hx hp rep hg ht,
    hc.data_inj (hc.maps hx), hc.left hx]
  exact ⟨fun h => h.eq, fun e => ⟨hc.mem hx, hm, space, e⟩⟩

namespace Flat

variable {A : Core P} {c : Chart 3 P.M} {b : Chart 4 A} {x : P.M}
  (h : Flat A c b x)
include h

private theorem eqn : b.coord (A.mark x) = X.cons 0 (c.coord x) :=
  h.eq.self_of_nhdsWithin (A.mem h.src)

private theorem map : map c.coord (𝓝[P.M.pts] x) = 𝓝 (c.coord x) := by
  rw [h.base.coord_map h.mem,
    (h.base.open_box P.good P.openM).nhdsWithin_eq (h.base.maps h.mem)]

private theorem rep :
    RepAt 2 (b.coord ∘ A.mark ∘ c.pt) c.box (c.coord x) (X.cons 0) := by
  refine ⟨?_, consReg.contDiffAt⟩
  filter_upwards [(h.base.pt_tendsto' h.mem).eventually h.eq, eventually_mem_nhdsWithin]
    with y e hy
  exact (congrArg _ (h.base.right hy).symm).trans e.symm

-- Temporal because e₀ is future timelike and the zero slice spacelike.

private theorem tube_coord : Tube A b (b.coord (A.mark x)) := by
  have hc := h.chart.of_le (by decide : (35 : ℕ∞) + 1 ≤ 40)
  have hv := hc.toValid
  have mem := hv.maps h.dom
  refine ⟨hc, mem, ?_⟩
  have hr := (A.reg.of_le (by decide)).repMetricAt hc h.dom
  have pos := (ST.spacelikeAt_chart ((A.real h.src).map.of_le k1) P.good A.reg h.base hc
    h.mem h.dom (h.rep.of_le (by decide)) hr).mp (A.real h.src).space
  rw [pullMetric_cons, ← h.eqn, hr.eq_at mem] at pos
  have ho := A.reg.oriented_chart hv mem
  exact ho.isTime_of_pos (ho.lorentz.temporal pos) h.time.future (by
    rw [dtCov_dot, e0, X.cons_zero]; exact zero_lt_one)

private theorem tube : Tube A b (X.cons 0 (c.coord x)) := h.eqn ▸ h.tube_coord

private theorem eventually : ∀ᶠ y in 𝓝[P.M.pts] x, Flat A c b y := by
  have t := A.tendsto h.src
  have tv := h.tube_coord.reg.timelike_coord h.tube_coord.mem h.time
    ((h.chart.coord_tendsto h.dom).comp t) tendsto_const_nhds
  filter_upwards [A.ev h.src, h.base.dom_mem h.mem, t.eventually (h.chart.dom_mem h.dom),
    eventually_eventually_nhdsWithin.mpr h.eq, tv] with y hy hym hyd he ht
  exact ⟨hy, h.base, h.chart, hym, hyd, he, ht⟩

private theorem data : ∀ᶠ y in 𝓝 (c.coord x),
    Loc.data (A.metric b) 0 y = (c.data P.d).eval y := by
  rw [← h.map, eventually_map]
  filter_upwards [h.eventually] with y k
  have ht := k.tube_coord
  exact (real_iff A.r1 (k.base.of_le le_top) ht.chart2 k.mem k.dom
    (A.real k.src).map k.rep (ht.rep.of_le (by decide)) ht.time).mp (A.real k.src)

-- The zero slice locally defines the seam.

private theorem defines :
    ∀ᶠ q in 𝓝[A.pts] (A.mark x), q ∈ A.seam ↔ b.coord q 0 = 0 := by
  have forward : ∀ᶠ q in 𝓝[A.seam] (A.mark x), b.coord q 0 = 0 := by
    rw [← A.seam_map h.src, eventually_map]
    exact h.eq.mono fun _ e => (congrFun e _).trans (X.cons_zero ..)
  have back : ∀ᶠ y in 𝓝 (c.coord x), b.pt (X.cons 0 y) ∈ A.seam := by
    rw [← h.map, eventually_map]
    filter_upwards [h.eventually] with y k
    rw [← k.eqn, h.chart.left k.dom]
    exact A.mark_mem k.src
  have t := (h.chart.coord_tendsto h.dom).mono_right nhdsWithin_le_nhds
  rw [h.eqn] at t
  filter_upwards [(eventually_nhdsWithin_iff.mp forward).filter_mono nhdsWithin_le_nhds,
    ((tail_tendsto _).comp t).eventually back, h.chart.dom_mem h.dom] with q hf hw hq
  refine ⟨hf, fun e => ?_⟩
  rwa [Function.comp_apply, ← e, X.cons_tail, h.chart.left hq] at hw

end Flat

/-- The seam is locally defined by a temporal function. -/
theorem Core.slice (A : Core P) : A.Slice A.seam := by
  refine ⟨A.seam_sub, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hxc⟩ := P.good.exists_chart (A.mem hx)
  obtain ⟨b, h⟩ := flatten A hc hx hxc
  exact ⟨_, h.tube.tempo h.dom h.eqn, h.defines⟩

/-! ## One-sided boundary

In a flattened chart on a Side at the seam, the box is locally the
closed upper half-space. Indeed time is a temporal defining
function there; it must be nonnegative because of connectivity
to the seam by (nearby) causal paths.
-/

private theorem Side.face (A : Side P) {p : A} (hp : p ∈ A.seam) {f : A → ℝ}
    (ht : A.TempoAt f p) (hd : ∀ᶠ q in 𝓝[A.pts] p, q ∈ A.seam ↔ f q = 0) :
    A.InFace A.seam f p := by
  have pm := A.seam_sub hp
  obtain ⟨_, h, -⟩ := A.baseOk.face p hp
  have v := (A.reg.oriented _ pm).timelike_dual
  refine ⟨pm, hp, ht.reg, ⟨_, (ht.pos _ v.future v.ne).ne'⟩, hd, ?_, h.lc, h.interior⟩
  filter_upwards [A.small hp (hd.and (ht.eventually A.r1 pm)), eventually_mem_nhdsWithin]
    with q hq qm
  obtain ⟨a, ha, le⟩ := A.foot qm
  have r : A.LeIn (A.past q) a q := le.shrink fun _ _ h => h
  rw [← (hq _ le).1.mp ha]
  exact r.tempo fun _ h => (hq _ h).2

private theorem Flat.half {A : Side P} {c : Chart 3 P.M} {b : Chart 4 A} {x : P.M}
    (h : Flat A c b x) :
    ∀ᶠ y in 𝓝 (X.cons 0 (c.coord x)), y ∈ b.box ↔ 0 ≤ y 0 := by
  rw [← h.eqn]
  let f : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (A.face (A.mark_mem h.src) (h.tube.tempo h.dom h.eqn) h.defines).box A.r1 h.chart.one
    h.dom f.contDiff.contDiffAt (eventually_mem_nhdsWithin.mono fun _ hy =>
      (congrFun (h.chart.right hy) _).symm)

theorem Side.interior (A : Side P) {p : A} (hp : p ∈ A.pts) :
    A.Interior p ↔ p ∉ A.seam :=
  ⟨fun h hm => (A.baseOk.face _ hm).not_interior A.r1 h, A.baseOk.interior _ hp⟩

/-- The short-path condition for Whitney extension (and rigidity). -/
theorem Side.round (A : Side P) {p : A} (hp : p ∈ A.pts) : A.RoundAt p := by
  by_cases hm : p ∈ A.seam
  · obtain ⟨x, hx, rfl⟩ := hm
    obtain ⟨c, hc, hxc⟩ := P.good.exists_chart (A.mem hx)
    obtain ⟨b, h⟩ := flatten A hc hx hxc
    refine Atlas.roundAt_of_isChart A.good h.chart h.dom ?_
    have hb := h.half
    rw [← h.eqn] at hb
    let f : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hc' : IsClosed {y : X 4 | 0 ≤ y 0} := isClosed_le continuous_const f.continuous
    have hv : Convex ℝ {y : X 4 | 0 ≤ y 0} := convex_halfSpace_ge f.isLinear 0
    exact (roundAt_of_convex hc' hv).congr (h.chart.maps h.dom)
      (hb.mono fun _ hy => propext hy.symm)
  exact ((A.interior hp).mpr hm).roundAt

theorem Side.upgrade (A : Side P) {f : A → T} {p : A} (hf : A.IsoAt T f p)
    (ht : T.Regular 40) (hp : p ∈ A.pts) : A.PieceAt T 40 f p :=
  ⟨hf, hf.reg_round A.reg ht finite40 hp (A.round hp)⟩

theorem Full.int (A : Full P) {p : A} (hp : p ∈ A.pts) : A.Interior p :=
  A.op.interior A.good hp

/-! ## Geometric uniqueness at the seam -/

/-- Germ of marked isometry. -/
structure Germ (A B : Core P) (f : A → B) (x : P.M) : Prop where
  left : x ∈ A.src
  right : x ∈ B.src
  piece : A.PieceAt B.toST 40 f (A.mark x)
  marks : f ∘ A.mark =ᶠ[𝓝[P.M.pts] x] B.mark

namespace Germ

variable {A B C : Core P} {x : P.M} {f : A → B}

theorem eq (h : Germ A B f x) : f (A.mark x) = B.mark x :=
  h.marks.self_of_nhdsWithin (A.mem h.left)

theorem tendsto (h : Germ A B f x) :
    Tendsto f (𝓝[A.pts] (A.mark x)) (𝓝[B.pts] (B.mark x)) := by
  rw [← h.eq]
  exact h.piece.reg.tendsto

theorem eventually (h : Germ A B f x) : ∀ᶠ y in 𝓝[P.M.pts] x, Germ A B f y := by
  have he := (A.tendsto h.left).eventually
    (h.piece.eventually A.reg B.reg k1 (A.pt h.left))
  filter_upwards [A.ev h.left, B.ev h.right, he, eventually_eventually_nhdsWithin.mpr h.marks]
    with y hy hy' hp hm using ⟨hy, hy', hp, hm⟩

theorem comp {g : B → C} (hg : Germ B C g x) (hf : Germ A B f x) :
    Germ A C (g ∘ f) x := by
  have hr := hg.piece
  rw [← hf.eq] at hr
  exact ⟨hf.left, hg.right, hr.comp hf.piece A.reg B.reg C.reg k1 (A.pt hf.left),
    (hf.marks.fun_comp g).trans hg.marks⟩

theorem agree (hf : Germ A B f x) {g : A → B} (hg : Germ A B g x)
    (hr : A.RoundAt (A.mark x)) : f =ᶠ[𝓝[A.pts] (A.mark x)] g :=
  hf.piece.rigid_space hg.piece.toIsoAt A.r2 B.r2 P.good.one (A.mem hf.left)
    ((A.real hf.left).map.of_le k1) (A.real hf.left).space hr
    (hf.marks.trans hg.marks.symm)

theorem refl (hx : x ∈ A.src) : Germ A A id x :=
  ⟨hx, hx, (A.reg.openPiece_id k1).pieceAt (A.pt hx), .rfl⟩

end Germ

namespace Flat

variable {A B : Core P} {x : P.M} {c : Chart 3 P.M} {a : Chart 4 A} {b : Chart 4 B}

-- In both the two-sided and one-sided cases, we apply coordinate
-- uniqueness then lift the isometry germ and bootstrap its regularity.

private theorem germ (ha : Flat A c a x) (hb : Flat B c b x)
    (hr : A.RoundAt (A.mark x)) {F : X 4 → X 4}
    (hf : CAt 2 F (X.cons 0 (c.coord x)))
    (fix : ∀ᶠ y in 𝓝 (c.coord x), F (X.cons 0 y) = X.cons 0 y)
    (hi : ∀ᶠ y in 𝓝[a.box] (X.cons 0 (c.coord x)), F y ∈ b.box ∧
      Loc.Iso (A.metric a) (B.metric b) F y) :
    ∃ f, Germ A B f x := by
  obtain ⟨hm, hi⟩ := eventually_and.mp hi
  have iso := ha.tube.lift ha.dom ha.eqn (fix.self_of_nhds.symm ▸ hb.tube) hf hm hi
  refine ⟨_, ha.src, hb.src,
    ⟨iso, iso.reg_round A.reg B.reg finite40 (A.pt ha.src) hr⟩, ?_⟩
  rw [← ha.map, eventually_map] at fix
  filter_upwards [ha.eventually, hb.eventually, fix] with y ka kb ey
  change b.pt (F (a.coord (A.mark y))) = _
  rw [ka.eqn, ey, ← kb.eqn, kb.chart.left kb.dom]

private theorem same_data (ha : Flat A c a x) (hb : Flat B c b x) :
    ∀ᶠ y in 𝓝 (c.coord x), Loc.data (A.metric a) 0 y = Loc.data (B.metric b) 0 y :=
  (ha.data.and hb.data).mono fun _ h => h.1.trans h.2.symm

private theorem pair (hx : x ∈ A.src) (hx' : x ∈ B.src) :
    ∃ c a b, Flat A c a x ∧ Flat B c b x := by
  obtain ⟨c, hc, hxc⟩ := P.good.exists_chart (A.mem hx)
  obtain ⟨a, ha⟩ := flatten A hc hx hxc
  obtain ⟨b, hb⟩ := flatten B hc hx' hxc
  exact ⟨c, a, b, ha, hb⟩

end Flat

/-- Two-sided geometric uniqueness at the seam. -/
theorem Core.germ (A B : Core P) (oa : A.Open) (ob : B.Open)
    {x : P.M} (hx : x ∈ A.src) (hx' : x ∈ B.src) : ∃ f, Germ A B f x := by
  obtain ⟨c, a, b, ha, hb⟩ := Flat.pair hx hx'
  have ea := ha.tube.eventually_of_interior
    (oa.interior A.good (ha.chart.pt_mem ha.tube.mem))
  have eb := hb.tube.eventually_of_interior
    (ob.interior B.good (hb.chart.pt_mem hb.tube.mem))
  obtain ⟨F, hr, fix, hi⟩ := Loc.unique_solution ha.tube.temp hb.tube.temp (ha.same_data hb)
    ((ea.and eb).mono fun _ h => ⟨h.1.vac, h.2.vac⟩)
  have t := hr.continuousAt.tendsto
  rw [fix.self_of_nhds] at t
  exact ha.germ hb (oa.interior A.good (A.pt hx)).roundAt hr fix
    (((t.eventually (eb.mono fun _ h => h.mem)).and hi).filter_mono nhdsWithin_le_nhds)

/-- One-sided geometric uniqueness at the seam. -/
theorem Side.germ (A B : Side P) {x : P.M} (hx : x ∈ A.src) (hx' : x ∈ B.src) :
    ∃ f, Germ A B f x := by
  obtain ⟨c, a, b, ha, hb⟩ := Flat.pair hx hx'
  have vac : ∀ᶠ y in 𝓝 (X.cons 0 (c.coord x)), 0 ≤ y 0 →
      Loc.Einstein P.Λ (A.metric a) y ∧ Loc.Einstein P.Λ (B.metric b) y := by
    filter_upwards [ha.half, hb.half, eventually_nhdsWithin_iff.mp ha.tube.eventually,
      eventually_nhdsWithin_iff.mp hb.tube.eventually] with y ma mb ea eb hy
    exact ⟨(ea (ma.mpr hy)).vac, (eb (mb.mpr hy)).vac⟩
  obtain ⟨F, hr, fix, hi⟩ :=
    Loc.unique_future le_rfl ha.tube.temp hb.tube.temp (ha.same_data hb) vac
  have t := hr.continuousAt.tendsto
  rw [fix.self_of_nhds] at t
  refine ha.germ hb (A.round (A.pt hx)) (hr.of_le (by decide)) fix ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ha.half, t.eventually hb.half, hi] with y ma mb h hy
  exact ⟨mb.mpr (h.1.mpr (ma.mp hy)), h.2 (ma.mp hy)⟩

theorem Germ.openSide {A B : Side P} {f : A → B} {x : P.M} (h : Germ A B f x) :
    A.OpenPieceAt B.toST 40 f (A.mark x) := by
  obtain ⟨g, hg⟩ := B.germ A h.right h.left
  have e := (h.comp hg).agree (.refl h.right) (B.round (B.pt h.right))
  refine ⟨h.piece, ?_⟩
  rw [h.eq]
  have le := map_mono (m := f) hg.tendsto
  rwa [map_map, Filter.map_congr e, map_id] at le

/-! ## Restricting and splitting -/

def Core.restrict (A : Core P) {D : Set A} (hD : A.ThickSub D)
    {U} (hU : RelOpen A.src U) (hm : MapsTo A.mark U D) : Core P where
  toST := A.sub D
  mark := A.mark
  src := U
  reg := A.reg.sub hD
  vac := A.vac.sub A.r2 hD
  srcOpen := A.srcOpen.trans hU
  emb := A.emb.restrict hU.1 (fun _ hx => ⟨A.pt (hU.1 hx), hm hx⟩)
  real _ hx := (A.real (hU.1 hx)).sub A.reg hD
    (mem_of_superset ((A.srcOpen.trans hU).nhds hx) (fun _ hy => hm hy))

theorem sc_sub (h : S.SC) {D : Set S} : (S.sub D).SC := by
  have : SecondCountableTopology S.pts := h
  exact (Topology.IsEmbedding.inclusion
    (show (S.sub D).pts ⊆ S.pts from inter_subset_left)).secondCountableTopology

namespace Full

variable (A : Full P) {p q : A}

def future : Set A := A.J A.seam

theorem closed : RelClosed A.pts A.future :=
  A.cauchy.relClosed_J A.r1 A.op A.sc

theorem thick : A.ThickSub A.future :=
  A.cauchy.thickSub_J A.r1 A.op A.sc

theorem baseFuture : (A.sub A.future).Base A.seam :=
  A.cauchy.base A.r1 A.op A.sc A.slice

/-- Restrict to the future half. -/
def cut : Side P where
  toCore := A.restrict A.thick relOpen_self (fun _ hx => (A.baseFuture.sub (A.mark_mem hx)).2)
  sc := sc_sub A.sc
  baseOk := A.baseFuture
  based := A.cauchy.based A.r1 A.op A.sc

theorem pts_cut : A.cut.pts = A.future :=
  inter_eq_self_of_subset_right A.closed.1

theorem split (hp : p ∈ A.pts) : p ∈ A.cut.pts ∨ p ∈ A.flip.cut.pts := by
  rw [A.pts_cut, A.flip.pts_cut]
  change p ∈ A.J A.seam ∪ A.rev.J A.seam
  rwa [A.cauchy.union A.r1 A.op A.sc]

theorem inter_cut : A.cut.pts ∩ A.flip.cut.pts = A.seam := by
  rw [A.pts_cut, A.flip.pts_cut]
  exact A.cauchy.inter A.r1

theorem closed_cut : RelClosed A.pts A.cut.pts := by rw [A.pts_cut]; exact A.closed

theorem cut_nhds (hp : p ∈ A.cut.pts) (hn : p ∉ A.seam) : A.cut.pts ∈ 𝓝[A.pts] p := by
  rw [← A.inter_cut] at hn
  have hx : p ∉ A.flip.cut.pts := fun h => hn ⟨hp, h⟩
  exact mem_of_superset (A.flip.closed_cut.relOpen_diff.2 p ⟨hp.1, hx⟩)
    (fun _ h => (A.split h.1).resolve_right h.2)

theorem le_cut (hp : p ∈ A.future) (h : A.Le p q) : A.cut.Le p q :=
  (ST.sub_le A.r1 A.cut.r1).mpr (h.shrink fun _ hr _ => hr.le.mem_J hp)

end Full

/-! ## Seeds

Construct a two-sided solution around each initial point, get
attainment of regularity there in any full development by local
uniqueness, and restrict to a small Cauchy patch.
-/

private theorem Core.patch (A : Core P) (oa : A.Open) (sc : A.SC)
    {x} (hx : x ∈ A.src) : ∃ B : Full P, x ∈ B.src := by
  have hp := A.pt hx
  have hm := A.mark_mem hx
  obtain ⟨f, hf, defeq⟩ := A.slice.defines _ hm
  obtain ⟨D, hD, hd, he, ca⟩ :=
    hf.exists_cauchy A.r1 hp ((A.r1.gated oa).lc _ hp) defeq
  rw [((he hd).mp hm)] at ca
  let core := A.restrict hD.thickSub (hD.preimage A.emb.maps A.emb.cont) (fun _ h => h.2)
  have seam : core.seam = {q | q ∈ D ∧ f q = 0} := by
    change A.mark '' (A.src ∩ A.mark ⁻¹' D) = _
    rw [image_inter_preimage, inter_comm]
    exact Set.ext fun _ => and_congr_right (fun h => he h)
  rw [← seam] at ca
  exact ⟨⟨core, oa.sub A.good hD, sc_sub sc, ca⟩, hx, hd⟩

variable {J : ℕ∞}

def Adapted (A : Full P) (J : ℕ∞) (c : Chart 3 P.M) (x : P.M) : Prop :=
  ∃ b, A.LevelChart J b ∧ A.mark x ∈ b.dom ∧
    b.coord ∘ A.mark =ᶠ[𝓝[P.M.pts] x] X.cons 0 ∘ c.coord

private theorem coordinate_real {c : Chart 3 P.M} {x : P.M} {G : Loc.Field4} {U : Set (X 4)}
    (hc : P.M.IsChart ⊤ c) (hx : x ∈ c.dom)
    (hu : IsOpen U) (hp : X.cons 0 (c.coord x) ∈ U)
    (hg : TemporalAt 40 G (X.cons 0 (c.coord x)))
    (hr : (ST.coord U G).Regular 40)
    (hd : Loc.data G 0 (c.coord x) = (c.data P.d).eval (c.coord x)) :
    RealAt P (ST.coord U G) (X.cons 0 ∘ c.coord) x := by
  let b := Chart.euclid U
  have hb : (ST.coord U G).IsChart 40 b := hr.lo.isChart Atlas.euclid_mem
  have rep : RepAt 40 (b.coord ∘ (X.cons 0 ∘ c.coord) ∘ c.pt)
      c.box (c.coord x) (X.cons 0) :=
    ⟨eventually_mem_nhdsWithin.mono fun _ hy => congrArg _ (hc.right hy).symm,
      consReg.contDiffAt⟩
  have t := consCont.continuousAt.tendsto.comp
    ((hc.coord_tendsto hx).mono_right nhdsWithin_le_nhds)
  have hm : P.M.MapAt (ST.coord U G).toAtlas 40 (X.cons 0 ∘ c.coord) x := by
    refine .of_chart P.good hr.lo (hc.of_le le_top) hb hx ?_ (rep.near finite40)
    exact t.eventually (hu.mem_nhds hp)
  refine (real_iff (hr.of_le k1) (hc.of_le le_top) (hb.of_le k2) hx hp hm (rep.of_le k2)
    (Chart.repMetricAt_euclid (hg.of_le k1).metricAt) ?_).mpr hd
  change IsTime ((Chart.euclid U).metric G _) ((Chart.euclid U).cov _ _) dtCov
  rw [Chart.euclid_metric, Chart.euclid_cov]
  exact hg.temporal.isTime

/-- Local existence and regularity at an initial point, in any given coordinates. -/
theorem Prob.seed (P : Prob) (hJ : 100 ≤ J) (hd : P.d.Valid P.M P.Λ J)
    {c} (hc : c ∈ P.M.charts) {x} (hx : x ∈ c.dom) :
    (∃ A : Full P, x ∈ A.src) ∧ ∀ A : Full P, x ∈ A.src → Adapted A J c x := by
  have cv := P.good.valid hc
  have hy := cv.maps hx
  have box := (P.openM c hc).mem_nhds hy
  obtain ⟨G, hg, hl, he, hv⟩ := Loc.exists_solution hJ
    (hd.hreg c hc _ hy) (hd.kreg c hc _ hy) (Λ := P.Λ) (by
      filter_upwards [box] with z hz
      exact ⟨(cv.metric_posDef hz).mpr (hd.pos _ (cv.pt_mem hz)),
        (hd.symm _ (cv.pt_mem hz)).pull _, hd.constraints c hc z hz⟩) 0
  -- Use a neighborhood U on which the metric is classical vacuum
  -- and induces the data on the zero slice (in c.box).
  obtain ⟨U, h, hu, hp⟩ := mem_nhds_iff.mp
    (((hg.eventually finite40).and hv).and ((tail_tendsto _).eventually he))
  have hs : (ST.coord U G).Regular 40 :=
    ST.regular_coord_temporal (thick_of_isOpen hu) (fun _ hy => (h hy).1.1)
  have e : RelEmbedding c.dom univ (X.cons 0 ∘ c.coord) :=
    (RelEmbedding.of_leftInv (mapsTo_univ _ _) consCont.continuousOn
      (X.tailL 3).continuous.continuousOn (fun z _ => X.tail_cons 0 z)).comp
      cv.toHomeoOn.relEmbedding
  let B : Core P := {
    toST := ST.coord U G
    mark := X.cons 0 ∘ c.coord
    reg := hs
    vac := ((hs.of_le k2).vacuum_coord (fun _ hy => ((h hy).1.1.of_le k2).metricAt)).mpr
      (fun _ hy => (h hy).1.2)
    src := c.dom ∩ (X.cons 0 ∘ c.coord) ⁻¹' U
    srcOpen := cv.isOpen.trans ((relOpen_of_open hu (subset_univ U)).preimage e.maps e.cont)
    emb := e.restrict inter_subset_left (fun _ hy => hy.2)
    real := by
      rintro y ⟨hy, hz : X.cons 0 (c.coord y) ∈ U⟩
      refine coordinate_real (P.good.isChart hc) hy hu hz (h hz).1.1 hs ?_
      have h' := (h hz).2
      rwa [X.tail_cons] at h' }
  have hx' : x ∈ B.src := ⟨hx, hp⟩
  have op : B.Open := Atlas.open_euclid hu
  refine ⟨B.patch op (inferInstanceAs (SecondCountableTopology U)) hx', fun A hxa => ?_⟩
  -- Transport the good coordinates from B.
  obtain ⟨f, hf⟩ := B.germ A op A.op hx' hxa
  obtain ⟨b, hb, hxB, e⟩ := ST.levelChart_of_coordIso A.reg hs
    (hu.interior_eq.symm ▸ hp) hf.piece.toIsoAt hl
  have t : Tendsto B.mark (𝓝[P.M.pts] x) (𝓝 (X.cons 0 (c.coord x))) :=
    (B.tendsto hx').mono_right nhdsWithin_le_nhds
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← hf.eq]
    exact hxB
  · exact (hf.marks.symm.fun_comp b.coord).trans (e.comp_tendsto t)

/-! ## Connectedness -/

theorem attached {s : Set S} {p : S} (h : p ∈ S.J s) :
    ∃ t ⊆ S.pts, IsPreconnected t ∧ p ∈ t ∧ (s ∩ t).Nonempty := by
  obtain ⟨a, ha, x, hx, -, rfl, rfl⟩ := h
  exact ⟨_, hx.maps.image_subset, isPreconnected_Icc.image x hx.cont,
    mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one),
    x 0, ha, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩

theorem Full.connected (U : Full P) (h : IsConnected U.src) : IsConnected U.pts := by
  have hs : IsConnected U.seam := h.image _ U.emb.cont
  obtain ⟨a, ha⟩ := hs.nonempty
  refine ⟨⟨a, U.seam_sub ha⟩, isPreconnected_of_forall a (fun p hp => ?_)⟩
  have hat : ∃ t ⊆ U.pts, IsPreconnected t ∧ p ∈ t ∧ (U.seam ∩ t).Nonempty := by
    rcases U.split hp with hp | hp
    · exact attached hp.2
    · exact attached (S := U.rev) hp.2
  obtain ⟨_, ht, hc, hpt, hn⟩ := hat
  exact ⟨_, union_subset U.seam_sub ht, .inl ha, .inr hpt, hs.2.union' hn hc⟩

/-! ## Attainment of regularity -/

private theorem rev_level {p : S} : S.rev.LevelAt J p ↔ S.LevelAt J p := by
  constructor <;> rintro ⟨c, ⟨h, h', h''⟩, hp⟩ <;> exact ⟨c, ⟨h, h', h''⟩, hp⟩

namespace Full

private theorem level_side (A : Full P) (hJ : 100 ≤ J)
    (h : ∀ p ∈ A.seam, A.LevelAt J p) {p : A} (hp : p ∈ A.cut.pts) :
    A.LevelAt J p := by
  refine A.cut.descend hp (A.LevelAt J)
    (fun q _ hq => hq.eventually.filter_mono (nhdsWithin_mono q A.closed_cut.1))
    (fun q hq ih => ?_)
  by_cases hm : q ∈ A.seam
  · exact h q hm
  refine ST.levelAt_of_past hJ A.reg A.vac (A.int hq.left.1) ?_
  filter_upwards [A.cut_nhds hq.left hm] with r hr ne le using ih r (A.le_cut hr.2 le) ne

/-- The higher regularity from the seed charts propagates by
compact past induction in each half. -/
theorem level (A : Full P) (hJ : 100 ≤ J) (hd : P.d.Valid P.M P.Λ J) :
    A.Level J := by
  have h : ∀ p ∈ A.seam, A.LevelAt J p := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := P.good.cover _ (A.mem hx)
    obtain ⟨b, hb, hp, -⟩ := (P.seed hJ hd hc hxc).2 A hx
    exact ⟨b, hb, hp⟩
  apply ST.Level.of_cover hJ A.reg
  intro p hp
  rcases A.split hp with hp | hp
  · exact A.level_side hJ h hp
  · exact rev_level.mp (A.flip.level_side hJ (fun q hq => rev_level.mpr (h q hq)) hp)

end Full

end CBG

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
