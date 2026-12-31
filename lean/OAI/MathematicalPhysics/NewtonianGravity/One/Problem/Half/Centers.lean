module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.HalfSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Stamp
public import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Reset
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI

/-!
# Actual references

The match conditions give the stamp criterion, including at limits,
for both endpoints. Hence centers are in the good domain of the kit.
The predicted ellipses there agree exactly in common units.

Here we also define the two kit prescriptions (`kit` for the synthetic,
`realKit` for actual processor data), pointing out the consequences
of kit identities for these prescriptions. And we check label
invariance on resetting the group frame and velocity similarity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half

open Geographic Filter Topology
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord
open scoped HalfChartCache LaunchCache

set_option maxSynthPendingDepth 3

variable {P : Problem}

/-- Hypotheses for this stage. -/
structure Setup (P : Problem) : Prop where
  k : K.Spec
  layouts : P.Layouts
  legible : P.Legible
  back : P.Backstage
  input : P.GoodInput
  terminals : P.Terminals

variable {s : Side}

section
variable (h : P.Half s)

@[expose] section

def booth : Booth P := (h.q.site, h.q.flip)

def stamp : Stamp P :=
  (((P.m, h.q.y), h.q.vel s),
    ((h.q.spin, h.tip.yaw), h.tip.pole), h.tip.orbit.2)

/-- Synthetic: stick at angular level, individual tip pole. -/
def kit (x : Args P.D) : Kit P :=
  (((P.m, h.y x), x.1, x.c.gr, Spinor.yaw (h.p.angle s) (h.spin + x.c.beta)), x.ticket)

/-- Actual processor convention for sticking and spin. -/
def realKit (x : Args P.D) : Kit P :=
  (((P.m, h.r.y x.2.1.1 x.c), x.1, x.c.gr,
    Spinor.yaw (h.p.angle s) (h.r.w₀ + x.c.beta)), x.ticket)

structure Centered : Prop where
  exact : h.q.Exact
  y_ref (g) : h.y (h.ref g) = g.act h.q.y
  spin : h.r.w₀.I = h.q.spin
  pole : ‖h.tip.pole - (h.p.tip .past).pole‖ ≤ h.q.L⁻¹
  valid : h.stamp.Valid s h.booth (P.tipMargin h.q.k)
  look : h.stamp.look h.booth = h.p.look s
  ray :
    (h.stamp.image s h.booth).2 =
      let e := (h.q.rays h.p s).2
      (e.1, h.circ • e.2)

end

variable (x : Args P.D)

lemma kit_look : (h.kit x).look s h.booth = h.look x := rfl

lemma kit_J : (h.kit x).w.J = (h.spin + x.c.beta).J :=
  Spinor.J_yaw P.D.hd _ _

lemma kit_ell : (h.kit x).ell = h.ellipse x := by
  rw [Kit.ell, h.kit_J]; rfl

lemma kit_show : h.showEllipse x = showRay h.gain.2 (h.kit x).ray := by
  rw [showRay, showEllipse, ← h.kit_ell, Kit.ray]
  simp only [mul_inv, mul_smul]
  rfl

lemma unshow_eq (hk : (h.kit x).Good s h.booth) :
    unshow x.c.gr (h.showEllipse x) =
      h.gain.2⁻¹ • (Ell.mom (h.spin + x.c.beta).J x.ticket.1 x.ticket.2,
        ⟪axis _ 0, x.ticket.2⟫) := by
  rw [h.kit_show, ← h.kit_J]
  exact hk.unshow_showRay _

-- Keep heavy formulas folded through definitional comparisons.
attribute [local irreducible] Spinor.mul Train.image makeY

private lemma real_spinor : (h.realKit x).spinor = h.q.shifted h.p s x.c := by
  rw [Query.shifted, Enc.w, map_smul, Spinor.yaw_mul P.D.hd]
  rfl

lemma real_emit :
    (h.realKit x).emit s h.booth (h.look x) = h.q.image h.p s (h.call x) := by
  rw [Kit.emit, h.real_spinor]
  rfl

/-! ### Reset -/

private lemma reset_units {g : Gr P.D.d} (r : g.Ready x.c.gr) :
    h.localUnits (g.resetView x) = h.localUnits x := by
  have he : (g.resetView x).1 = g.sigma⁻¹ ^ 2 * x.1 := by
    rw [inv_pow, ← div_eq_inv_mul]; rfl
  have hs : (Args.c (g.resetView x)).gr.sigma = g.sigma⁻¹ * x.c.gr.sigma :=
    g.reset_sigma _
  have hy : h.y (g.resetView x) = Y.act g.R (Y.scale (g.sigma^2) g.sigma⁻¹ (h.y x)) :=
    r.reset_makeY P.D.hd _ _ _
  simp only [localUnits, he, hs, hy,
    units_act_scale _ _ (g.isRot_R P.D.hd).isOrth _ (inv_pos.mpr r.pos),
    Triple.Scale.mass, Triple.Scale.speed,
    mul_div_mul_left _ _ (inv_pos.mpr r.pos).ne']

lemma reset_call {g : Gr P.D.d} (r : g.Ready x.c.gr) :
    h.call (g.resetView x) = g.resetView (h.call x) := by
  have hl : h.look (g.resetView x) = h.look x := by
    rw [look, h.reset_units x r]
    rfl
  rw [call, hl]; rfl

end

/-! ### At centers -/

@[expose] def realInk (h : P.Half s) : Ink P.D.d :=
  (h.stamp.ink.1, (h.p.tip .past).pole)

attribute [local irreducible] Match.Tip.rays Train.circ Leg.step

namespace Centered

variable {h : P.Half s} (c : h.Centered)
include c

private lemma ticket_ray : (h.stamp.image s h.booth).2 = h.refEllipse := by
  rw [refEllipse_def, c.spin]
  exact c.ray

lemma ticket : h.stamp.ticket s h.booth = h.ticket := by
  rw [Stamp.ticket, c.ticket_ray]; rfl

omit c in
private lemma yaw (h : P.Half s) (u : Spinor P.D.d) (r : ℝ) :
    Spinor.yaw (h.p.angle s) (r • Spinor.yaw (h.p.tip .past).level u) =
      r • Spinor.yaw h.tip.yaw u := by
  rw [map_smul, ← Spinor.yaw_add P.D.hd, Panel.angle, sub_add_cancel]

lemma yaw_spin : Spinor.yaw (h.p.angle s) h.spin = h.stamp.ink.w := by
  rw [spin_def, yaw, c.spin]; rfl

lemma w (x : Args P.D) :
    (h.kit x).w = h.stamp.ink.w + Spinor.yaw (h.p.angle s) x.c.beta := by
  rw [← c.yaw_spin, ← map_add]; rfl

omit c in
lemma real_w (h : P.Half s) (x : Args P.D) :
    (h.realKit x).w = h.realInk.w + Spinor.yaw (h.p.angle s) x.c.beta := by
  have hy : Spinor.yaw (h.p.angle s) h.r.w₀ = h.realInk.w :=
    yaw h (Spinor.meridian (h.p.tip .past).pole) (2 * Real.sqrt h.q.spin)
  rw [← hy, ← map_add]; rfl

lemma ink_dist : dist h.stamp.ink h.realInk ≤ h.q.L⁻¹ := by
  rw [realInk, Prod.dist_eq]
  dsimp only
  rw [dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  exact c.pole

lemma kit (g : Gr P.D.d) :
    h.kit (h.ref g) = h.stamp.kit s h.booth g := by
  rw [Half.kit, Stamp.kit, c.ticket, c.y_ref,
    show (h.ref g).c.beta = 0 from rfl, add_zero, c.yaw_spin]
  rfl

lemma call {g : Gr P.D.d} (hg : g ∈ box P.D.d) :
    h.call (h.ref g) = h.p.call s g := by
  rw [Half.call, ← h.kit_look, c.kit, c.valid.kit_look hg, c.look]
  rfl

lemma ellipse (g : Gr P.D.d) :
    h.ellipse (h.ref g) =
      let e := (h.q.rays h.p s).2
      (e.1, h.circ • e.2) := by
  rw [← h.kit_ell, c.kit, c.valid.kit_ell, c.ray]

end Centered

private lemma edge_circ (l : Leg P.D.p) {g : Gain} (hg : g.Pos)
    {t : ℝ} (ht : 0 < t) {y y' : Y P.D.Ext P.D.d} {v v' : V P.D.d}
    (hv : l.splitV P.sep t y = v) (hv' : l.endV t y = g.2 • v')
    (hy : l.step P.sep g t y = y') :
    P.t.circ P.m l.dst y' 0 v' = g.2 * P.t.circ P.m l.src y 0 v := by
  replace hv' : g.2⁻¹ • l.endV t y = v' := by rw [hv', inv_smul_smul₀ hg.2.ne']
  rw [← hy, ← hv, ← hv']
  exact P.t.circ_step l P.m_pos hg ht y

private lemma agree {h : P.Half .future} {h' : P.Half .past}
    (hq : h'.q = h.q.next)
    (hc : h.Centered) (hc' : h'.Centered)
    (he : (h.q.rays h.p .future).2 = (h'.q.rays h'.p .past).2) :
    AgreeEllipse h h' := by
  have e := hc.exact
  have hr : h'.circ = h.q.gain.2 * h.circ := by
    have hv : h.q.leg.splitV P.sep h.q.time h.q.y = h.q.vel .future := rfl
    have hl := edge_circ _ e.gain_pos e.time_pos hv e.endV e.step
    rw [e.src, e.dst] at hl
    rw [circ, hq]
    exact hl
  have hg : h'.gain = h.q.gain := by
    change h'.q.prev.gain = _
    rw [hq, Query.next_prev]
  intro g _
  have cg {s} (f : P.Half s) : (f.ref g).c.gr = g := rfl
  rw [showEllipse, showEllipse, cg, cg, hc.ellipse, hc'.ellipse, he, hg, hr,
    show h.gain.2 = 1 from rfl]
  dsimp only
  rw [one_mul, mul_inv_rev, mul_smul, map_smul _ (h.q.gain.2 * _)]
  rw [mul_smul, inv_smul_smul₀ e.gain_pos.2.ne', map_smul]

/-! ### Compact stamp pool (before matching) -/

namespace Pool

open Set Metric

variable (cap c : ℝ) (K : Set ℝ)

private def Yset (b : Booth P) : Set (Y P.D.Ext P.D.d) :=
  closedBall 0 cap ∩ {y | cap⁻¹ ≤ (P.t.units P.m b.site y 0).speed}

private def Vset (d : ℕ) : Set (V d) :=
  closedBall 0 cap ∩ {v | c⁻¹ ≤ |⟪axis _ 0, v⟫|}

private def poles (d : ℕ) : Set (Biv d) :=
  {p | ‖p‖ = 1} ∩ closedBall (Match.poleSeed d) 0.01

private def pool (b : Booth P) : Set (Stamp P) :=
  (({P.m} ×ˢ Yset cap b) ×ˢ Vset cap c _) ×ˢ
    (((K ×ˢ Icc (-10) 10) ×ˢ poles _) ×ˢ closedBall 0 0.1)

private lemma compactY (b : Booth P) : IsCompact (Yset cap b) := by
  refine (isCompact_closedBall ..).inter_right (isClosed_le continuous_const ?_)
  exact ((((Y.contDiff_kinetic (n := 1) _).continuous.sub continuous_const).const_mul
    2).div_const _).sqrt

private lemma compact (hK : IsCompact K) (b : Booth P) :
    IsCompact (pool cap c K b) := by
  have hv : IsCompact (Vset cap c P.D.d) :=
    (isCompact_closedBall ..).inter_right
      (isClosed_le continuous_const ((continuous_const.inner continuous_id').abs))
  have hp : IsCompact (poles P.D.d) :=
    (isCompact_closedBall ..).inter_left (isClosed_eq continuous_norm continuous_const)
  exact ((isCompact_singleton.prod (compactY ..)).prod hv).prod
    (((hK.prod isCompact_Icc).prod hp).prod (isCompact_closedBall ..))

variable {cap c K}

private lemma kinetic {b : Booth P} (hp : 0 < cap) {y} (hy : y ∈ Yset cap b) :
    0 < Y.kinetic (Y.joined (P.t.sep P.m) b.site) y := by
  have hs := (inv_pos.mpr hp).trans_le hy.2
  dsimp only [Triple.Scale.speed, Train.units] at hs
  est [hs, Y.joined_pos (P.t.sep_pos P.m_pos) b.site b.site]

private lemma fresh {b : Booth P} (hp : 0 < cap) (hc : 0 < c) (hK : K ⊆ Ioi 0)
    {x} (hx : x ∈ pool cap c K b) : Stamp.Fresh b x := by
  obtain ⟨⟨⟨hm, hy⟩, hv⟩, ⟨⟨hj, _⟩, hu, hn⟩, _⟩ := hx
  change x.m = P.m at hm
  refine ⟨⟨hK hj, hu, ?_⟩, hm.symm ▸ P.m_pos, hm.symm ▸ kinetic hp hy,
    abs_pos.mp ((inv_pos.mpr hc).trans_le hv.2)⟩
  exact (dist_eq_norm ..).symm.trans_le hn

private lemma v_mem (h : P.Half s) (he : h.q.Exact) (hc : h.q.Clear c) :
    h.q.vel s ∈ Vset (P.layoutCap h.q.k) c P.D.d := by
  have ha : ‖axis P.D.d 0‖ = 1 := norm_axis (by have := P.D.hd; omega)
  exact ⟨mem_closedBall_zero_iff.mpr (he.cap s).vel.2,
    (hc.cones s ha (by rw [real_inner_self_eq_norm_sq, ha]; norm_num)).speed⟩

private lemma member (h : P.Half s) (ht : h.q.Performs h.p) (he : h.q.Exact)
    (hc : h.q.Clear c) (hj : h.q.spin ∈ K) :
    h.stamp ∈ pool (P.layoutCap h.q.k) c K h.booth :=
  let hit := ht.hit s
  let u := he.cap s
  ⟨⟨⟨rfl, mem_closedBall_zero_iff.mpr u.norm, u.speed.1⟩, v_mem h he hc⟩,
    ⟨⟨hj, abs_le.mp hit.yaw⟩, hit.unit, (dist_eq_norm ..).trans_le hit.pole⟩,
    mem_closedBall_zero_iff.mpr hit.shape⟩

end Pool

private lemma centered (h : P.Half s) (ht : h.q.Performs h.p) (he : h.q.Exact)
    (hy : ∀ g, h.y (h.ref g) = g.act h.q.y) (hi : h.r.w₀.I = h.q.spin)
    (hf : h.stamp.Fresh h.booth) :
    h.Centered := by
  obtain ⟨v, l, r⟩ := hf.from_hit ht.margin h.tip rfl rfl rfl (s := s) (ht.hit s)
  refine ⟨he, hy, hi, ?_, v, l, r⟩
  cases s
  · exact ht.pole
  · rw [tip, sub_self, norm_zero]
    exact (inv_pos.mpr h.q.L_pos).le

variable {α : Type} {l : Filter α} {h : α → P.Half s}

@[expose] section

abbrev qs (h : α → P.Half s) := fun i => (h i).q
abbrev design (h : α → P.Half s) := fun i => (h i).q.o
abbrev panels (h : α → P.Half s) := fun i => (h i).p

end

lemma Active.batch (a : Active l h) {g} (hg : ∀ᶠ i in l, g i ∈ box P.D.d) :
    Seating.Batch l (qs h) (panels h) g :=
  ⟨a.query, a.panel, hg.mono fun _ hi => subset_box _ hi⟩

lemma Active.perform (a : Active l h) (w : Setup P) :
    ∀ᶠ i in l, (h i).q.Performs (h i).p :=
  ((a.query.eventually w.back.perform).and a.panel).mono fun _ hi => hi.1 _ hi.2

namespace Active

variable (a : Active l h) (w : Setup P)
include a w

private lemma pool :
    ∃ pool : P.Outer → Booth P → Set (Stamp P),
      (∀ o b, IsCompact (pool o b) ∧ ∀ x ∈ pool o b, x.Fresh b) ∧
      ∀ᶠ i in l, (h i).stamp ∈ pool (design h i) (h i).booth ∧ (h i).Centered := by
  have seats := w.input.tame (a.batch (g := fun _ => gb P.D.d)
    (Eventually.of_forall fun _ => center_box _))
  obtain ⟨K, hK, hm⟩ := seats.spin
  obtain ⟨C, hc⟩ := w.layouts.clear
  let pool (o : P.Outer) := Pool.pool (P := P) (P.layoutCap o.k) (max 1 (C o.k)) (K o)
  have hp (o b) : IsCompact (pool o b) ∧ ∀ x ∈ pool o b, x.Fresh b :=
    ⟨Pool.compact _ _ _ (hK o).1 _, fun _ =>
      Pool.fresh (P.layoutCap_pos _) (lt_max_of_lt_left zero_lt_one) (hK o).2⟩
  refine ⟨pool, hp, ?_⟩
  filter_upwards [a.perform w, a.query.eventually w.layouts.exact, a.query.eventually hc,
    hm, a.query.eventually w.layouts.fit.tall.gram, seats.I] with i ht he hc hm hy hi
  have mem : (h i).stamp ∈ pool (design h i) (h i).booth := by
    unfold pool
    rw [max_eq_right hc.one]
    exact Pool.member _ ht he hc hm
  exact ⟨mem, Half.centered _ ht he (Gauge.makeY_center P.D.hd hy he.angular) hi
    ((hp ..).2 _ mem)⟩

lemma centered : ∀ᶠ i in l, (h i).Centered :=
  let ⟨_, _, he⟩ := a.pool w
  he.mono fun _ => And.right

end Active

lemma compact_limit {E : Type} [TopologicalSpace E] {u : Ultrafilter α} {K : Set E}
    (hK : IsCompact K) {x : α → E} (hx : ∀ᶠ i in u, x i ∈ K) :
    ∃ z ∈ K, Tendsto x u (𝓝 z) :=
  isCompact_iff_ultrafilter_le_nhds.mp hK (u.map x) (le_principal_iff.mpr hx)

lemma finite_limit {E : Type} [Finite E] (u : Ultrafilter α) (x : α → E) :
    ∃ z, ∀ᶠ i in u, x i = z := by
  have hx : ∀ᶠ i in u, ∃ z ∈ Set.univ, x i = z :=
    Eventually.of_forall fun _ => ⟨_, trivial, rfl⟩
  obtain ⟨z, _, hz⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp hx
  exact ⟨z, hz⟩

@[expose] section

abbrev booths (h : α → P.Half s) := fun i => (h i).booth
abbrev stamps (h : α → P.Half s) := fun i => (h i).stamp

end

namespace Active

variable (a : Active l h) (w : Setup P)
include a w

/-- Compact stamp limits on the valid locus. -/
lemma limits : ∀ᶠ u in fibers l (design h), ∃ b x δ,
    (∀ᶠ i in u.2, booths h i = b) ∧ Tendsto (stamps h) u.2 (𝓝 x) ∧ x.Valid s b δ := by
  obtain ⟨pool, hp, hm⟩ := a.pool w
  filter_upwards [fibers_self l (design h), fibers_eventually (design h) hm] with u hd hm
  obtain ⟨b, hb⟩ := finite_limit u.2 (booths h)
  obtain ⟨hc, hf⟩ := hp u.1 b
  have hS : ∀ᶠ i in u.2,
      stamps h i ∈ pool u.1 b ∧ (stamps h i).Valid s b (P.tipMargin u.1.k) := by
    filter_upwards [hd, hm, hb] with i hd hm hb
    rw [← hd, ← hb]
    exact ⟨hm.1, hm.2.valid⟩
  obtain ⟨x, hx, hz⟩ := compact_limit hc (hS.mono fun _ => And.left)
  exact ⟨b, x, _, hb, hz, (hf x hx).valid hz (hS.mono fun _ => And.right)⟩

lemma ticket_bound : OuterBound l (design h) (fun i => (h i).ticket) := by
  apply OuterBound.of_lim
  filter_upwards [a.limits w, fibers_eventually (design h) (a.centered w)] with u hu hc
  obtain ⟨b, x, _, hb, hx, hv⟩ := hu
  refine ⟨_, (hv.nc_ticket.continuousAt.tendsto.comp hx).congr' ?_⟩
  filter_upwards [hb, hc] with i hb hc
  dsimp only [Function.comp_apply]
  rw [← hb]
  exact hc.ticket

end Active

lemma Setup.agree (w : Setup P) :
    ∀ᶠ q in P.queries, ∀ ζ, AgreeEllipse ⟨q, q.panel ζ⟩ ⟨q.next, q.next.panel ζ⟩ := by
  have hall (s : Side) : ∀ᶠ q in P.queries, ∀ ζ, Centered (s := s) ⟨q, q.panel ζ⟩ := by
    let z (i : P.Query × ℝ) : P.Half s := ⟨i.1, i.1.panel i.2⟩
    have ha : Active (comap Prod.fst P.queries) z :=
      ⟨tendsto_comap (f := Prod.fst), Eventually.of_forall fun i => ⟨i.2, rfl⟩⟩
    exact (eventually_comap.mp (ha.centered w)).mono fun q h ζ => h (q, ζ) rfl
  filter_upwards [hall .future, P.tendsto_next.eventually (hall .past), w.back.shape]
    with q hc hc' he ζ
  exact Half.agree rfl (hc ζ) (hc' ζ) (he ζ)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
