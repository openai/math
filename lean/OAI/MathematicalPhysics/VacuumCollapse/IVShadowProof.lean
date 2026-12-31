module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ShadowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open SmoothBranching
open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Site marks in the shadow

Preserve a ray-network marking under a change of geometry which
is invisible on the shadow (closed, inward side) of the sheet.
This is a deterministic comparison.
-/

set_option autoImplicit false

/-!
## Locality in the shadow of the sheet: ray comparison

Basic segment comparison, transfer of bridge ends, and
transfer of the classification of trapped rays.
-/

section
namespace Stabilization
open Stabilization.Branching

open Filter SmoothBranching.Geometry SmoothBranching.Bichar Set Stabilization.Branching.Cal
open SmoothBranching.Hb hiding Phase
open scoped Topology

/-- Common geometry in the closed shadow; kept symmetric to allow
two-way transfer. -/
structure Shade (P R : ℝ) (h : Sheet) (g a : Met) : Prop where
  src : h.Setting g P 0 R
  dst : h.Setting a P 0 R
  eq : ∀ z, h.gap z ≤ 0 → a =ᶠ[𝓝 z] g

namespace Shade
open SmoothBranching.Extensions

abbrev Inside (h : Sheet) (t : ℝ) (e : Phase) := h.gap (tx t e.1) ≤ 0
abbrev shadow (h : Sheet) : Set (V 4) := {z | h.gap z ≤ 0}

structure Span (P : ℝ) (h : Sheet) (g : Met) (b : Phase) : Prop where
  closed : ClosedRay P g b
  inside : ∀ t, h.gap (tx t (pRay g 0 b t).1) < 0

variable {P R : ℝ} {h : Sheet} {g a : Met} (d : Shade P R h g a)
  {s : End} {t u : ℝ} {e b : Phase}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG.span {c B} (hg : DAG c P R g h B)
    {x} (hx : x ∈ c.nodes) : Span P h g (B x) :=
  ⟨hg.closedRay hx, hg.inside x hx⟩

lemma gap_echo (hs : h.Setting g P 0 R) (x) (n : ℤ) :
    h.gap (tx (t + n * P) x) = h.gap (tx t x) := by
  have a := congrFun (h.shift_gap (n • P)) (tx t x)
  rw [Sheet.shift_zsmul hs.periodic.sheet, tx_shift, zsmul_eq_mul] at a
  exact a.symm

lemma seg (hs : h.Setting g P 0 R)
    (l : Lives g t e u) (i : Inside h t e) (j : Inside h u (pRay g t e u)) :
    Through g (shadow h) t e u := by
  refine ⟨l, fun v hv => ?_⟩
  rcases mem_uIcc.mp hv with h₁|h₁
  · exact hs.valid.nonpos_before hs.facing l (l.sub hv) h₁.2 j
  · apply hs.valid.nonpos_before hs.facing (l.sub left_mem_uIcc) (l.sub hv) h₁.2
    simpa only [event, ray_self] using i

lemma past_seg (hs : h.Setting g P 0 R)
    (l : Lives g t e u) (ut : u ≤ t) (i : Inside h t e) : Through g (shadow h) t e u := by
  apply seg hs l i
  apply hs.valid.nonpos_before hs.facing (l.sub left_mem_uIcc) l ut
  simpa only [event, ray_self] using i

lemma Span.seg [EndAPI] (hb : Span P h g b) (t) :
    Through g (shadow h) 0 b t :=
  ⟨hb.closed.complete _, fun _ _ => (hb.inside _).le⟩

/-- A point with a stable end stays in the shadow all along its ray. -/
lemma Span.stable [EndAPI] (hb : Span P h g b) (hs : h.Setting g P 0 R)
    (e₁ : EndsAt g .stable b t e) (l : Lives g t e u) :
    Inside h u (pRay g t e u) := by
  obtain ⟨hl,he⟩ := (EndAPI.endsAt_sample hb.closed 0).mp e₁
  have ct : Continuous fun e : Phase => tx 0 e.1 := continuous_const.tx continuous_fst
  have neg := ((ct.tendsto _).comp he).eventually
    (hs.valid.radGraph_reg.eventually_neg trivial (hb.inside 0))
  have big : Tendsto (fun i : ℤ => 0 + i * P) atTop atTop := by
    simp only [zero_add]
    exact tendsto_intCast_atTop_atTop.atTop_mul_const hb.closed.pos
  simp only [End.towards] at hl neg
  obtain ⟨i, hi, ge, hneg⟩ := (hl.and ((big.eventually (eventually_ge_atTop u)).and neg)).exists
  apply hs.valid.nonpos_before hs.facing hi l ge
  unfold event
  rw [gap_echo hs]
  exact hneg.le

lemma Span.here [EndAPI] (hb : Span P h g b) (hs : h.Setting g P 0 R)
    (e₁ : EndsAt g .stable b t e) : Inside h t e := by
  simpa only [pRay_self, Inside, normed_fst] using hb.stable hs e₁ (e₁.lives t le_rfl)

lemma Span.half [EndAPI] (hb : Span P h g b) (hs : h.Setting g P 0 R)
    (i : Inside h t e) (e₁ : EndsAt g s b t e) (hu : signed s t ≤ signed s u) :
    Through g (shadow h) t e u := by
  have l := e₁.lives u hu
  cases s
  · exact Shade.seg hs l i (hb.stable hs e₁ l)
  · exact past_seg hs l (neg_le_neg_iff.mp hu) i

lemma towards (s : End) (t : ℝ) : ∀ᶠ u in s.limit, signed s t ≤ signed s u := by
  cases s
  · exact eventually_ge_atTop _
  · exact (eventually_le_atBot _).mono fun _ => neg_le_neg

section
include d

lemma symm : Shade P R h a g := ⟨d.dst, d.src, fun _ hz => (d.eq _ hz).symm⟩

lemma through (l : Through g (shadow h) t e u) :
    Through a (shadow h) t e u :=
  (l.congr d.eq).1

lemma p_eq (l : Through g (shadow h) t e u) : pRay a t e u = pRay g t e u :=
  congrArg normed (l.congr d.eq).2

lemma carry {U} (l : Through g U t e u) (m : Through g (shadow h) t e u) :
    Through a U t e u :=
  ⟨(d.through m).lives, fun v hv => by
    rw [((m.sub hv).congr d.eq).2]; exact l.mem _ hv⟩

lemma approaches (i : Inside h t e) (y : h.Approaches g t e) :
    h.Approaches a t e where
  lives u hu := (d.through (past_seg d.src (y.lives u hu) hu i)).lives
  defect := y.defect.congr' (by
    filter_upwards [eventually_le_atBot t] with u hu
    rw [d.p_eq (past_seg d.src (y.lives u hu) hu i)])

variable [EndAPI] (hb : Span P h g b)
include hb

lemma span : Span P h a b where
  closed := {
    unit := hb.closed.unit
    lives := (d.through (hb.seg P)).lives
    fixed := ((hb.seg P).congr d.eq).2.trans hb.closed.fixed
    pos := hb.closed.pos
    per := fun z => congrFun d.dst.periodic.metric z }
  inside t := by rw [d.p_eq (hb.seg t)]; exact hb.inside t

lemma ends (i : Inside h t e) (e₁ : EndsAt g s b t e) : EndsAt a s b t e where
  lives _ hu := (d.through (hb.half d.src i e₁ hu)).lives
  tends := e₁.tends.congr' (by
    filter_upwards [towards s t] with u hu
    rw [d.p_eq (hb.half d.src i e₁ hu), d.p_eq (hb.seg u)])

lemma peeled (i : Inside h t e) (e₁ : Peeled g s b t e) : Peeled a s b t e where
  toEndsAt := d.ends hb i e₁.toEndsAt
  slow hy := e₁.slow (hy.congr' (by
    filter_upwards [towards s t] with u hu
    rw [d.p_eq (hb.half d.src i e₁.toEndsAt hu), d.p_eq (hb.seg u)]))

lemma ends_iff (i : Inside h t e) : EndsAt a s b t e ↔ EndsAt g s b t e :=
  ⟨d.symm.ends (d.span hb) i, d.ends hb i⟩

lemma stable_iff : EndsAt a .stable b t e ↔ EndsAt g .stable b t e :=
  ⟨fun y => (d.ends_iff hb ((d.span hb).here d.dst y)).mp y,
   fun y => d.ends hb (hb.here d.src y) y⟩

end

/-! ## Exterior arms of trapped rays -/

/-- Gentleness and comparison fill on the destination side. -/
structure Filled (P R : ℝ) (h : Sheet) (a f : Met) (ξ : ℝ) : Prop where
  gentle : h.Gentle a (-1) ξ
  arena : h.Arena f P R ξ
  eq : ∀ z, z ∈ shell 0 R ∧ 0 < h.gap z → f =ᶠ[𝓝 z] a

lemma core [SiteCore] [HeaderFace] {φ r s} (hs : Header φ r s)
    {z} (hz : rad (sp z) ≤ φ.rho) : s.sheet.gap z ≤ 0 :=
  sub_nonpos.mpr ((hz.trans hs.farm.rho_lt.le).trans
    ((show (0.001 : ℝ) ≤ 0.0995 by norm_num).trans (hs.front.band _ _).1.le))

lemma filled [SiteCore] [HeaderFace] {φ r s} (hs : Header φ r s) :
    Filled s.P Sector.R s.sheet s.i s.fi s.κ :=
  ⟨hs.gentle, hs.arena_f, fun _ hz =>
    (hs.eq_i (le_of_not_ge (fun hr => hz.2.not_ge (core hs hr)))
      (hz.1.2.trans (by norm_num [Sector.R]))).symm⟩

variable {f : Met} {ξ : ℝ} (hf : Filled P R h a f ξ)
include hf

lemma Filled.carry (l : Through a (shell 0 R) t e u)
    (out : ∀ v ∈ uIcc t u, ¬ Inside h v (pRay a t e v)) :
    Through f (shell 0 R) t e u ∧ pRay f t e u = pRay a t e u := by
  have lt : Through a {z | z ∈ shell 0 R ∧ 0 < h.gap z} t e u :=
    ⟨l.lives, fun v hv => ⟨l.mem v hv, lt_of_not_ge (out _ hv)⟩⟩
  obtain ⟨lf, he⟩ := lt.congr hf.eq
  exact ⟨lf.mono fun _ hz => hz.1, congrArg normed he⟩

variable [Sheet.BasinAPI]

lemma Filled.past (l : ∀ u ≤ t, Through a (shell 0 R) t e u)
    (out : ∀ u ≤ t, ¬ Inside h u (pRay a t e u)) :
    h.Approaches a t e := by
  have hl := l t le_rfl
  have ah := hf.arena.approaches t (by simpa using hl.start.2) hl.lives.start.2
  refine ⟨fun _ hu => (l _ hu).lives, ah.defect.congr' ?_⟩
  filter_upwards [eventually_le_atBot t] with u hu
  rw [(hf.carry (l u hu) ?_).2]
  rw [uIcc_of_ge hu]
  exact fun _ hv => out _ hv.2

lemma Filled.future (hs : h.Setting a P 0 R)
    (l : ∀ u ≥ t, Through a (shell 0 R) t e u) : Inside h t e := by
  have hl := l t le_rfl
  by_contra no
  have nz : h.defect t (normed e) ≠ 0 := by
    intro hz
    apply no
    exact ge_of_eq ((congrArg Prod.fst hz).symm.trans (h.defect_fst t (normed e)))
  obtain ⟨T,hT,-,-,never⟩ :=
    hf.arena.escape (by simpa using hl.start.2) hl.lives.start.2 nz
  obtain ⟨u,hu⟩ := exists_gt T
  have tu := hT.trans hu.le
  refine never u hu (hf.carry (l _ tu) ?_).1
  rw [uIcc_of_le tu]
  intro v hv i
  apply no
  simpa only [event, ray_self] using
    hs.valid.nonpos_before hs.facing (l v hv.1).lives hl.lives hv.1 i

/-! ## Trapping classification -/

variable [EndAPI] [Sheet.LabelAPI]
include d

theorem dag {c B} (hg : DAG c P R g h B) : DAG c P R a h B where
  setting := d.dst
  gentle := ⟨_, hf.gentle⟩
  bridge _ hx := (d.span (hg.span hx)).closed.toRoundTrip
  distinct := hg.distinct
  inside _ hx := (d.span (hg.span hx)).inside
  past t e he l := by
    by_cases hit : ∃ u ≤ t, Inside h u (pRay a t e u)
    · obtain ⟨u,hu,i⟩ := hit
      have lu := l _ hu
      have past := hg.past u _ lu.lives.rad_pRay (fun v hv =>
        let lv := lu.p_iff.mpr (l v (hv.trans hu))
        d.symm.carry lv (past_seg d.dst lv.lives hv i))
      rcases past with y | ⟨x,hx,y⟩
      · left
        have ah := Sheet.LabelAPI.approaches_pRay (d.approaches i y) lu.lives.p_rev
        rwa [lu.lives.p_back, normed_eq he] at ah
      · exact .inr ⟨x,hx,(EndAPI.endsAt_pRay lu.lives).mp (d.ends (hg.span hx) i y)⟩
    · exact .inl (hf.past l (fun _ hu i => hit ⟨_,hu,i⟩))
  future t e he l := by
    have i := hf.future d.dst l
    have future := hg.future t e he (fun u hu =>
      let lu := l u hu
      d.symm.carry lu (seg d.dst lu.lives i
        (hf.future d.dst fun v hv => lu.p_iff.mpr (l v (le_trans hu hv)))))
    refine future.imp_right ?_
    rintro ⟨x,hx,y⟩
    exact ⟨x,hx,d.ends (hg.span hx) i y⟩
  links t e he x hx y hy X Y := by
    have bx := hg.span hx
    have by' := hg.span hy
    have i := (d.span by').here d.dst Y
    rw [d.p_eq (bx.seg t)]
    refine (hg.links t e he x hx y hy
      ((d.ends_iff bx i).mp X) ((d.ends_iff by' i).mp Y)).imp_right ?_
    rintro ⟨adj,p,q⟩
    exact ⟨adj,d.peeled bx i p,d.peeled by' i q⟩

end Shade
end Stabilization
end

/-!
## Locality in the shadow: marked geometry

Every meeting test used for isolation has a stable landing or
an endpoint in the closed shadow. Thus even though the rays can in
general continue outside the shadow, these tests are protected.
-/

section
namespace Stabilization.Shade
open Stabilization.Branching

open Filter SmoothBranching.Geometry SmoothBranching.Bichar Set Stabilization.Branching.Cal SmoothBranching.Code
open SmoothBranching.Hb hiding Phase
open scoped Topology

variable {P R : ℝ} {h : Sheet} {g a : Met} (d : Shade P R h g a)
  {c : Circuit} {src sink : ℝ → V 3} {p : Program} {t : ℝ}
  {i : Terminal} {k : Gate} {w : Cord}

lemma in_mem (hi : i ∈ c.terms) : inCord i ∈ c.cords :=
  c.arm_mem_cords.mpr (c.into_mem_arms.mpr hi)

lemma out_mem (hk : k ∈ c.emitters) : outCord k ∈ c.cords :=
  c.arm_mem_cords.mpr (c.away_mem_arms.mpr hk)

include d

lemma step (s x t) : h.step a s x t = h.step g s x t := by
  unfold Sheet.step
  rw [d.p_eq]
  apply seg d.src (d.src.valid.lives _ _ _) (d.src.valid.gap_pt s x).le
  rw [d.src.valid.invariant]
  exact (d.src.valid.gap_pt t _).le

lemma orbit {q} (y : h.Orbit g q) : h.Orbit a q :=
  ⟨y.rad, fun _ _ => (d.step ..).trans (y.step ..)⟩

lemma orbit_eq : h.Orbit a = h.Orbit g :=
  funext fun _ => propext ⟨d.symm.orbit, d.orbit⟩

lemma follows (ctr : Inside h (p.time w) (p.ray w))
    (l : p.followsTo g w t) (j : Inside h t (p.along g w t)) :
    p.followsTo a w t ∧ p.along a w t = p.along g w t :=
  let m := seg d.src l ctr j
  ⟨(d.through m).lives, d.p_eq m⟩

lemma onSheet (ctr : Inside h (p.time w) (p.ray w)) (y : p.OnSheet g h w t) :
    p.OnSheet a h w t ∧ p.along a w t = p.along g w t := by
  obtain ⟨l,e⟩ := d.follows ctr y.lives y.gap.le
  exact ⟨⟨l, by rw [e]; exact y.gap⟩,e⟩

lemma isolated [EndAPI] {B} (hg : DAG c P R g h B)
    (hi : Isolated c g B) : Isolated c a B := by
  intro t e f he hf x hx y hy X Y both eq
  have Y' := (d.stable_iff (hg.span hy)).mp Y
  have j := (hg.span hy).here d.src Y'
  have j' : Inside h t e := by unfold Inside; rw [eq]; exact j
  refine hi t e f he hf x hx y hy ((d.ends_iff (hg.span hx) j').mp X) Y' ?_ eq
  rcases both with ⟨z,hz,Z⟩ | ⟨z,hz,Z⟩
  · exact .inl ⟨z,hz,(d.ends_iff (hg.span hz) j').mp Z⟩
  · exact .inr ⟨z,hz,(d.ends_iff (hg.span hz) j).mp Z⟩

variable [DAGAPI] (m : MarkedGeo c P R g h src sink p)
include m

omit d in
lemma center (hw : w ∈ c.cords) : Inside h (p.time w) (p.ray w) := by
  obtain ⟨x,rfl⟩ : ∃ x : Socket, x.cord = w := by
    cases w with
    | arm a => exact ⟨.arm a,rfl⟩
    | link l => exact ⟨.link l .stable,rfl⟩
  have y := (m.socket (c.mem_sockets.mpr hw)).gap le_rfl
  rw [(m.cord hw).self] at y
  exact y

lemma cross (hi : i ∈ c.terms) : p.crossTime a h i = p.crossTime g h i := by
  have ctr := center m (in_mem hi)
  exact congrArg Classical.epsilon (funext fun _ =>
    propext ⟨fun y => (d.symm.onSheet ctr y).1,
             fun y => (d.onSheet ctr y).1⟩)

theorem geo [EndAPI] [Sheet.LabelAPI] [Sheet.BasinAPI]
    {f ξ} (hf : Filled P R h a f ξ)
    (poles : TwoPoles P a h src sink)
    (marks : RayMarks c P a p) : MarkedGeo c P R a h src sink p where
  valid := m.valid
  dag := d.dag hf m.dag
  isolated := d.isolated m.dag m.isolated
  poles := poles
  source := m.source
  marks := marks
  target k hk := by
    obtain ⟨_, hg⟩ := m.dag.gentle
    have y := m.target k hk
    obtain ⟨ay,e,_⟩ := Sheet.LabelAPI.agree
      (d.src.labeling hg) (d.dst.labeling hf.gentle)
      (fun s x => d.eq _ (d.src.valid.gap_pt s x).le) y.1
      (fun t ht => d.eq _ (past_seg d.src (y.1.lives t ht) ht
        (center m (out_mem hk))).finish)
    exact ⟨ay,e.symm ▸ y.2⟩
  input i hi := by
    obtain ⟨t,y,off⟩ := m.input i hi
    obtain ⟨u,e⟩ := d.onSheet (center m (in_mem hi)) y
    exact ⟨t,u, by rw [e]; exact off⟩
  distinct_crossing i hi j hj n t y z eq := by
    obtain ⟨u,eu⟩ := d.symm.onSheet (center m (in_mem hi)) y
    obtain ⟨v,ev⟩ := d.symm.onSheet (center m (in_mem hj)) z
    exact m.distinct_crossing i hi j hj n t u v (by rwa [eu, ev])
  distinct w hw y hy n l eq := by
    obtain ⟨lg,e⟩ := d.symm.follows (center m hw) l (by
      rw [eq, Inside, gap_echo d.dst]
      exact center m hy)
    exact m.distinct w hw y hy n lg (e.trans eq)
  isolated_gate i hi k hk n t l u eq := by
    have hx : Socket.arm (.away k) ∈ c.sockets := c.mem_sockets.mpr (out_mem hk)
    have b := m.dag.span (m.valid.socket_bridge hx)
    have j : Inside h _ (p.along a (outCord k) (t + n * P)) :=
      (d.span b).stable d.dst (marks.socket _ hx).toEndsAt u
    obtain ⟨ug,eu⟩ := d.symm.follows (center m (out_mem hk)) u j
    obtain ⟨lg,el⟩ := d.symm.follows (center m (in_mem hi)) l (by
      rw [Inside, eq, ← gap_echo d.dst _ n]; exact j)
    exact m.isolated_gate i hi k hk n t lg ug (by rwa [el, eu])

end Stabilization.Shade
end

/-!
## Locality in the shadow: optical projection

At an input crossing we need *some* visible cell representation.
Build a tiny cell in the common neighborhood along the bridge.
In the old geometry, intrinsic transfer gives a representation
even in this cell. In the new geometry obtain a valid representation
there by the preserved peeled condition. Then privacy conveys
visibility across metrics between these two representations.
-/

section
namespace Stabilization.Shade
open Stabilization.Branching

open Filter SmoothBranching.Geometry SmoothBranching.Bichar Set Stabilization.Branching.Cal SmoothBranching.Code
open SmoothBranching.Hb hiding Phase
open scoped Topology

open scoped Matrix.Norms.Elementwise

section
variable [EndAPI] {P R : ℝ} {h : Sheet} {g a : Met} (d : Shade P R h g a)
  {b : Phase} (hb : Span P h g b)

include d hb

lemma common [Skill] [SkillAPI] {k} (atB : AtBridge P g b k)
    (reg : ∀ z ∈ shadow h, ContDiffAt ℝ 60 g z) :
    ∃ C : Cell, C.About P g b ∧ C.About P a b := by
  have tiny : Through g (interior (shadow h)) 0 b P :=
    ⟨hb.closed.lives, fun t _ =>
      mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (d.src.valid.radGraph_reg.eventually_neg trivial (hb.inside t))
          (fun z hz => show h.gap z ≤ 0 from le_of_lt hz))⟩
  obtain ⟨s,w,-,-,-,keep,-,pg,dir,zero⟩ :=
    SkillAPI.build 0 atB (tests := univ) (by simp) ((hb.seg P).mono reg) tiny univ_mem
  obtain ⟨pa,e⟩ := w.localized pg (fun _ hz => (d.eq _ (keep hz)).symm)
  exact ⟨s.cell g, ⟨⟨w.valid pg,zero,hb.closed.per⟩,dir⟩,
    ⟨⟨by rw [e]; exact w.valid pa, zero, (d.span hb).closed.per⟩,dir⟩⟩

lemma visible [TransferAPI] {C : Cell}
    (cg : C.About P g b) (ca : C.About P a b)
    {x : Address} (vx : x.Visible C P g .unstable) {e t}
    (et : x.x.1 = t) (ee : x.direction C P g .unstable = e)
    (i : Inside h t e) (unit : rad e.2 = 1) :
    ∃ y : Address, y.Visible C P a .unstable ∧ y.x.1 = t ∧ y.direction C P a .unstable = e := by
  subst t e
  have pg := EndAPI.toPeel vx.valid cg
  have late := EndAPI.late_valid (d.peeled hb i pg) ca
  simp only [End.towards, normed_eq unit] at late
  obtain ⟨k,vy,ey⟩ := late.exists
  have sub : shadow h ⊆ {z | g =ᶠ[𝓝 z] a} := fun _ hz => (d.eq _ hz).symm
  have priv := TransferAPI.privacy cg.toPinned ca.toPinned rfl rfl rfl (by
    rw [cg.center]; exact (hb.seg P).mono sub)
  refine ⟨C.decode .., ?_, by rfl, ey⟩
  refine (priv.agreement ⟨vx.valid,vy,rfl,ey.symm⟩ ?_).visible.mp vx
  intro t ht
  exact (hb.half d.src i pg.toEndsAt (by simpa [signed] using ht)).mono sub

end

variable [Skill] [SkillAPI] [EndAPI] [DAGAPI] [TransferAPI] [GraphPersistenceAPI]
  {j : Job} {R : ℝ} {h : Sheet} {g a : Met} {src sink : ℝ → V 3} {p : Program}

lemma clear (d : Shade j.P R h g a)
    (m : MarkedGeo j.c j.P R g h src sink p)
    (hm : IsMarked j g p)
    (reg : ∀ z ∈ shadow h, ContDiffAt ℝ 60 g z)
    (hc : ClearCrossing j.c j.P g h p) : ClearCrossing j.c j.P a h p := by
  intro i hi _
  have tip : j.c.tip i ∈ j.c.nodes :=
    m.valid.socket_bridge (x := .arm (.into i)) (j.c.mem_sockets.mpr (in_mem hi))
  have hb := m.dag.span tip
  obtain ⟨_,_,atB⟩ := hm.bridge _ tip
  obtain ⟨C,cg,ca⟩ := d.common hb atB reg
  obtain ⟨_,vx,ee⟩ := (hc.late_visible m hm hi cg).exists
  have on : p.OnSheet g h (inCord i) (p.crossTime g h i) := by
    obtain ⟨_,on,_⟩ := m.input i hi
    exact Classical.epsilon_spec ⟨_,on⟩
  rw [d.cross m hi, (d.onSheet (center m (in_mem hi)) on).2]
  obtain ⟨y,vy⟩ := d.visible hb cg ca vx rfl ee on.gap.le (Lives.rad_pRay on.lives)
  exact ⟨C,y,ca.toPinned,ca.center,vy⟩

end Stabilization.Shade
end

/-! ## Marks -/

namespace Stabilization.Shade
open scoped SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Filter SmoothBranching.Geometry SmoothBranching.Bichar Set Stabilization.Branching.Cal SmoothBranching.Code
open SmoothBranching.Hb hiding Phase
open scoped Topology

lemma incidence {P R : ℝ} {h : Sheet} {g a : Met} (d : Shade P R h g a)
    {D z v y} (inc : Incidence g R D z v y)
    (i : h.gap z ≤ 0) (j : h.gap y ≤ 0) : Incidence a R D z v y := by
  have l := seg d.src inc.through.lives
    (by simpa only [Inside, tx_sp] using i)
    (by simpa only [Inside, pRay_fst, inc.pos, tx_sp] using j)
  exact ⟨inc.unit, inc.sign, d.carry inc.through l, by
    rw [(l.congr d.eq).2]
    exact inc.pos⟩

variable [SiteCore] [HeaderFace]

section
variable {φ : Farm} {r : ℝ} {g a : Shell} (hg : Header φ r g)
  (d : Shade g.P Sector.R g.sheet g.i a.i)
  (f : Shade g.P Sector.R g.sheet g.fi a.fi) (dirty : a.dirty = g.dirty)

include hg f dirty

lemma port {z} (hp : Port φ g z) : Port φ a z := by
  obtain ⟨hz,p,s⟩ := hp
  refine ⟨hz,p,s.tube,s.ne,s.score, ?_⟩
  intro D hD y inc hy
  rw [dirty] at hy
  have iy := core hg (show rad (sp y) < φ.rho from hg.clean hy).le
  exact s.clean hD (f.symm.incidence inc (core hg s.tube) iy) hy

include d

lemma hits [EndAPI] {c : Circuit} {p : Program}
    (dag : DAG c g.P Sector.R g.i g.sheet p.bridge) (old : Hits φ c g p) :
    Hits φ c a p where
  bridge i hi := by
    obtain ⟨t,hp⟩ := old.bridge i hi
    refine ⟨t, ?_⟩
    rw [Program.bridgePoint, Frame.point, (((dag.span hi).seg t).congr d.eq).2]
    exact f.port hg dirty hp
  link l hl := f.port hg dirty (old.link l hl)

end

variable [EndAPI] [DAGAPI] [Sheet.BasinAPI] [Sheet.LabelAPI]
variable [Skill] [SkillAPI] [TransferAPI] [GraphPersistenceAPI]
open scoped Matrix.Norms.Elementwise

public theorem provide : ShadowAPI where
  marks {e g a p _ _ _} hg ha period sheet dirty eq eqf hm hp := by
    have d : Shade g.P Sector.R g.sheet g.i a.i :=
      ⟨hg.setting, sheet ▸ period ▸ ha.setting, eq⟩
    have f : Shade g.P Sector.R g.sheet g.fi a.fi :=
      ⟨hg.front.setting_f, sheet ▸ period ▸ ha.front.setting_f, eqf⟩
    have orbits : (readSheet a.i).Orbit a.i = (readSheet g.i).Orbit g.i :=
      (congrArg (Sheet.Orbit · a.i) sheet).trans d.orbit_eq
    have src : a.src = g.src := by unfold Shell.src readSrc; rw [orbits]
    have sink : a.sink = g.sink := by unfold Shell.sink readSink; rw [orbits]
    refine ⟨hp, ?_, ?_, d.hits hg f dirty hm.geo.dag hm.hits⟩
    · change MarkedGeo _ a.P _ _ a.sheet a.src a.sink _
      have poles : TwoPoles a.P a.i a.sheet a.src a.sink :=
        ⟨ha.ns, ha.periodic_src, ha.periodic_sink⟩
      rw [sheet, src, sink, period] at poles ⊢
      rw [period] at hp
      exact d.geo hm.geo (sheet ▸ period ▸ filled ha) poles hp.rayMarks
    · change ClearCrossing _ a.P _ a.sheet _
      rw [sheet, period]
      refine clear (j := e.job g.P) d hm.geo hm.marked (fun _ _ =>
        hg.cd_i.contDiffAt.of_le ?_) hm.crossing
      exact_mod_cast (show 60 ≤ e.farm.j by upar at hg.farm.turf.tower)

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Shade.provide

end
end Stabilization.Shade

end OAI.MathematicalPhysics.VacuumCollapse
