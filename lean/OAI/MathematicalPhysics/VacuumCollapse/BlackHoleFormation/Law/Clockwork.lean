module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawExactLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A patch of infalling clocks

We calibrate reception at late infinity by an increasing depth coordinate.
Near a regular wall a point can send just if the depth exceeds minus log of
a horizon defining function (to within bounded errors).

Find an open set of clocks falling through this patch, with the
threshold expressed in terms of minus log of remaining proper time.
First arrivals are also estimated by the threshold. Working **at**
any late reception point, take in turn the last time on the clock from
which a signal reaches it. This matches by first arrival, uniquely so.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Clockwork

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Lor
open scoped Topology

@[expose] public section Definitions

variable (s : Solution) (depth : sph 2 → ℝ → ℝ)

/-- Calibration by thresholds, up to a fixed error. -/
def Price (C : ℝ) (x : s.M) (k : ℝ) : Prop :=
  ∀ θ u, 0 ≤ depth θ u →
    (k + C ≤ depth θ u → s.sky.sendsChron x (u, θ)) ∧
    (depth θ u ≤ k - C → ¬ s.sky.sendsChron x (u, θ))

/-- Local characterization and pricing in terms of `f`. -/
structure Wall (f : s.M → ℝ) (C : ℝ) (y : s.M) : Prop where
  cd : CdAt s.M line 1 f y
  regular : jac s.M line f y ≠ 0
  visible : y ∈ s.sky.visible ↔ 0 < f y
  price : 0 < f y → Price s depth C y (-Real.log (f y))

/-- One patch of the regular event horizon also enjoys a threshold. -/
def Patch (Z : Set s.M) : Prop :=
  ∃ x ∈ s.R, ∃ f : s.M → ℝ, f x = 0 ∧
    ∃ C, ∀ᶠ y in 𝓝 x, y ∈ Z ∧ Wall s depth f C y

end Definitions

/-! ## Matching by first arrival -/

section Matching

variable {s : Solution} {depth : sph 2 → ℝ → ℝ} {p : s.Clock} {τ : ℝ}

variable [PathTheory] (hs : s.sky.Signal s.g s.R) (hc : s.sky.Complete)
variable (test : ∀ n, StrictMono (depth n) ∧ Function.Surjective (depth n))
variable {θ : sph 2} {C k u : ℝ} {x : s.M}

omit [PathTheory] in
include hc in
private lemma dom (u : ℝ) (θ : sph 2) : (u, θ) ∈ s.sky.dom := by
  show ↑u < s.sky.last θ
  rw [hc]
  exact WithTop.coe_lt_top u

include hs hc test in
private lemma depth_lower (hp : Price s depth C x k) (hu : s.sky.first x θ u)
    (hk : 0 ≤ k - C) : k - C ≤ depth θ u := by
  obtain ⟨v, hv⟩ := (test θ).2 (k - C)
  rw [← hv]
  refine (test θ).1.monotone (le_of_not_gt fun lt => ?_)
  exact (hp θ v (hv.symm ▸ hk)).2 hv.le (hs.later hu.1 lt (dom hc v θ))

variable [PushAPI]

include hs hc test in
private lemma depth_bound (hp : Price s depth C x k) (hu : s.sky.first x θ u)
    (hd : 0 ≤ depth θ u) : |depth θ u - k| ≤ C := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (le_of_not_gt fun lt =>
      (hs.first_iff.mp hu).2 ((hp θ u hd).1 lt.le))
  · apply sub_le_comm.mp
    by_cases hk : 0 ≤ k - C
    · exact depth_lower hs hc test hp hu hk
    · exact (le_of_not_ge hk).trans hd

omit [PushAPI] in
include hs test in
private lemma some_first (hp : Price s depth C x k) (θ : sph 2) :
    ∃ u, s.sky.first x θ u := by
  obtain ⟨u, hu⟩ := (test θ).2 (max (k + C) 0)
  exact hs.exists_first (hs.sends ((hp θ u ((le_max_right _ _).trans_eq hu.symm)).1
    ((le_max_left _ _).trans_eq hu.symm)))

variable [GeoAPI]
include hs

/-- Intermediate value argument at the last emission reaching `(u,θ)`. -/
private lemma get_match {l : ℝ} (hlτ : l < τ) (hl : s.g.Lives s.R p l)
    (hτ : s.Crosses p τ)
    (hu : s.sky.sends (s.g.pos s.R p l) (u, θ)) :
    ∃ t ∈ Ico l τ, s.g.Lives s.R p t ∧ s.sky.first (s.g.pos s.R p t) θ u := by
  let z := s.g.pos s.R p
  let A := {x | s.sky.sends x (u, θ)}
  have hn : z τ ∉ A := by
    have h := hτ.center_horizon.1
    rw [hs.bridge.open_visible.frontier_eq] at h
    exact fun hx => h.2 (hs.visible_iff.mpr ⟨_, hx⟩)
  have live : ∀ t ∈ Icc l τ, s.g.Lives s.R p t :=
    fun _ ht => (s.g.life_ordConnected s.R p).out hl hτ.live ht
  have cz : ContinuousOn z (Icc l τ) :=
    fun _ ht => ((live _ ht).continuousAt_path hs.spacetime).continuousWithinAt
  obtain ⟨_, ⟨t, ht, rfl⟩, h, h'⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc.image z cz) (closure A) (closure Aᶜ)
      isClosed_closure isClosed_closure
      (fun x _ => (em (x ∈ A)).imp (fun ha => subset_closure ha) (fun ha => subset_closure ha))
      ⟨_, ⟨l, left_mem_Icc.mpr hlτ.le, rfl⟩, subset_closure hu⟩
      ⟨_, ⟨τ, right_mem_Icc.mpr hlτ.le, rfl⟩, subset_closure hn⟩
  have ct : Tendsto (fun x => (x, (u, θ))) (𝓝 (z t)) (𝓝 (z t, (u, θ))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have htA : z t ∈ A := by
    by_contra hx
    exact mem_closure_iff_frequently.mp h <|
      ct.eventually (hs.eventually_not_sends (live _ ht).pos_mem hu.1 hx)
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne (fun e => hn (e ▸ htA))⟩, live _ ht,
    hs.first_iff.mpr ⟨htA, fun hx => ?_⟩⟩
  exact mem_closure_iff_frequently.mp h' <|
    (ct.eventually (hs.open_sendsChron hx)).mono fun _ hc hn => hn (hs.sends hc)

private lemma unique_match {t t' : ℝ} (lt : s.g.Lives s.R p t)
    (lt' : s.g.Lives s.R p t') (h : s.sky.first (s.g.pos s.R p t) θ u)
    (h' : s.sky.first (s.g.pos s.R p t') θ u) : t = t' := by
  apply le_antisymm
  · exact le_of_not_gt fun e => (hs.first_iff.mp h').2
      (hs.prior_left (hs.spacetime.chron_pos p.property.2.1 lt' lt e) h.1)
  · exact le_of_not_gt fun e => (hs.first_iff.mp h).2
      (hs.prior_left (hs.spacetime.chron_pos p.property.2.1 lt lt' e) h'.1)

end Matching

/-! ## Crossing the horizon -/

open scoped Matrix
variable {s : Solution} {depth : sph 2 → ℝ → ℝ} {f : s.M → ℝ} {C : ℝ}

section Falling

variable [PathTheory] [PushAPI] [GeoAPI] (hs : s.sky.Signal s.g s.R)
include hs

/-- By visibility, `-df` is nonnegative on future timelike vectors.
As a nonzero covector, it's then strictly positive on this cone. -/
private lemma transverse {x} (hx : x ∈ s.R)
    (h : ∀ᶠ y in 𝓝 x, Wall s depth f C y)
    (zero : f x = 0) {v} (hv : s.g.time x v) :
    jac s.M line f x 0 ⬝ᵥ v < 0 := by
  have wx := h.self_of_nhds
  have reg := hs.spacetime
  have good := reg.good x hx
  rw [← neg_pos, ← neg_dotProduct]
  refine good.mono_dot_pos (good.mono_iff_forall_time.mpr ?_) (neg_ne_zero.mpr ?_) hv
  · intro w hw
    rw [neg_dotProduct, neg_nonneg]
    let p : Tangent s.M := ⟨x, w⟩
    have l := reg.lives_zero (p := p) hx
    have z : s.g.pos s.R p 0 = x := s.g.pos_zero ..
    have vel := l.hasVelAt_pos reg
    rw [flow_zero] at vel
    have hd := hasVelAt_line_iff.mp <|
      ((z.symm ▸ wx.cd).hasJacAt le_rfl).comp_hasVelAt _ vel
    rw [z] at hd
    apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    have hp := (l.continuousAt_path reg).tendsto
    rw [z] at hp
    filter_upwards [eventually_mem_nhdsWithin,
      ((l.eventually_time reg).and (hp.eventually h)).filter_mono nhdsWithin_le_nhds]
      with t ht ⟨lt, wt⟩
    have reach := (reg.chron_pos hw l lt ht).causal reg.toGoodOn
    rw [z] at reach
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, z, zero, sub_zero, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hy => ?_) (le_of_lt ht)
    exact zero.not_gt (wx.visible.mp (hs.bridge.past_visible reach (wt.visible.mpr hy)))
  · intro e
    refine wx.regular ?_
    ext i j
    rw [Subsingleton.elim i 0, e]
    rfl

end Falling

private lemma Price.adjust {x : s.M} {u v B : ℝ} (h : Price s depth C x (-u))
    (e : |u - v| ≤ B) :
    Price s depth (B + C) x (-v) := by
  intro θ w hw
  rw [abs_sub_le_iff] at e
  exact ⟨fun hi => (h θ w hw).1 (by linarith only [hi, e.2]),
    fun hi => (h θ w hw).2 (by linarith only [hi, e.1])⟩

variable [PathTheory] [PushAPI] [GeoAPI] (hs : s.sky.Signal s.g s.R)
include hs

omit hs [PathTheory] [PushAPI] [GeoAPI] in
private lemma rate_cont {p : Tangent s.M} (cd : CdAt s.M line 1 f p.base) :
    ContinuousAt (fun q : Tangent s.M => jac s.M line f q.base 0 ⬝ᵥ q.vec) p := by
  have h := continuousAt_tangentMap (p := p) cd
  have eq : ∀ a, Tangent.coord line (line.chart a) = Tangent.vec :=
    fun _ => funext fun v => v.coord_self
  have c := ((Tangent.tendsto_iff _ (line.mem _)).mp h).2
  rw [eq] at c
  exact (continuous_apply 0).continuousAt.tendsto.comp c

omit hs [PathTheory] [PushAPI] [GeoAPI] in
/-- A transverse zero persists with uniform linear bounds from the left. -/
private lemma persists {X : Type*} [TopologicalSpace X] {p : X} {τ : ℝ}
    {g d : X × ℝ → ℝ} {P : X × ℝ → Prop} {B : ℝ}
    (zero : g (p, τ) = 0)
    (h : ∀ᶠ a in 𝓝 (p, τ), P a ∧ ContinuousAt g a ∧
      HasDerivAt (fun t => g (a.1, t)) (d a) a.2 ∧ d a < 0 ∧ |Real.log (-d a)| ≤ B) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 p, ∃ t, P (x, t) ∧ g (x, t) = 0 ∧
      ∀ s ∈ Ico (t - ε) t, P (x, s) ∧ 0 < g (x, s) ∧
        |Real.log (g (x, s)) - Real.log (t - s)| ≤ B := by
  obtain ⟨U, hu, V, hv, safe⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let a := τ - r
  let b := τ + r
  rw [Real.closedBall_eq_Icc] at sub
  have ha : a < τ := sub_lt_self _ hr
  have hb : τ < b := lt_add_of_pos_right _ hr
  have slope {x} (hx : x ∈ U) {s t} (as' : a ≤ s) (st : s < t) (tb : t ≤ b) :
      0 < g (x, s) - g (x, t) ∧
      |Real.log (g (x, s) - g (x, t)) - Real.log (t - s)| ≤ B := by
    have H {u} (hu : u ∈ Icc s t) := safe (a := (x, u))
      ⟨hx, sub ⟨as'.trans hu.1, hu.2.trans tb⟩⟩
    have D {u} (hu : u ∈ Icc s t) : HasDerivAt (fun v => g (x, v)) (d (x, u)) u :=
      (H hu).2.2.1
    obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope _ (fun v => d (x, v)) st
      (fun _ hv => (D hv).continuousAt.continuousWithinAt)
      (fun _ hv => D (Ioo_subset_Icc_self hv))
    obtain ⟨neg, bd⟩ := (H (Ioo_subset_Icc_self hu)).2.2.2
    have w := sub_pos.mpr st
    rw [e] at neg bd
    rw [div_lt_iff₀ w, zero_mul] at neg
    rw [← neg_div, neg_sub, Real.log_div (sub_pos.mpr (sub_neg.mp neg)).ne' w.ne'] at bd
    exact ⟨sub_pos.mpr (sub_neg.mp neg), bd⟩
  obtain ⟨c, ac, ct⟩ := exists_between ha
  have hp := mem_of_mem_nhds hu
  have pos := (slope hp ac.le ct hb.le).1
  have neg := (slope hp ha.le hb le_rfl).1
  rw [sub_pos, zero] at pos neg
  have ab := (ha.trans hb).le
  have cb := (ct.trans hb).le
  have cont {s} (hs : s ∈ Icc a b) : Tendsto (fun x => g (x, s)) (𝓝 p) (𝓝 (g (p, s))) :=
    ((safe (a := (p, s)) ⟨hp, sub hs⟩).2.1.tendsto).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine ⟨_, sub_pos.mpr ac, ?_⟩
  filter_upwards [hu, (cont ⟨ac.le, cb⟩).eventually (lt_mem_nhds pos),
    (cont ⟨ab, le_rfl⟩).eventually (gt_mem_nhds neg)]
    with x hx (left : 0 < _) (right : _ < 0)
  have H {s} (l : a ≤ s) (r : s ≤ b) := safe (a := (x, s)) ⟨hx, sub ⟨l, r⟩⟩
  have cx : ContinuousOn (fun t => g (x, t)) (Icc c b) := fun _ hu =>
    (H (ac.le.trans hu.1) hu.2).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' cb cx ⟨right.le, left.le⟩
  refine ⟨t, (H (ac.le.trans ht.1) ht.2).1, e, fun s hs => ?_⟩
  have l : a ≤ s := by linarith only [ht.1, hs.1]
  exact ⟨(H l (hs.2.le.trans ht.2)).1, by simpa only [e, sub_zero] using slope hx l hs.2 ht.2⟩

private def OnTime (s : Solution) (depth : sph 2 → ℝ → ℝ)
    (ε C : ℝ) (p : s.Clock) (τ : ℝ) : Prop :=
  s.Crosses p τ ∧ ∀ t ∈ Ico (τ - ε) τ, s.g.Lives s.R p t ∧
    Price s depth C (s.g.pos s.R p t) (-Real.log (τ - t))

private lemma crosses {p : s.Clock} {τ ε : ℝ} (pos : 0 < τ)
    (l : s.g.Lives s.R p τ)
    (hn : s.g.pos s.R p τ ∉ s.sky.visible) (e : 0 < ε)
    (left : ∀ t ∈ Ico (τ - ε) τ, s.g.pos s.R p t ∈ s.sky.visible) :
    s.Crosses p τ := by
  have reg := hs.spacetime
  have g := reg.toGoodOn
  have hz : s.g.pos s.R p τ ∈ closure s.sky.visible := by
    refine mem_closure_of_tendsto
      ((l.continuousAt_path reg).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))) ?_
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self τ e)] using left
  refine ⟨pos, l, ?_, ⟨⟨hz, fun e => hn (interior_subset e)⟩, l.pos_mem⟩, ?_⟩
  · intro t lt ht
    obtain ⟨_, hx, hc⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      ((reg.chron_pos p.property.2.1 lt l ht).eventually_right g reg.isOpen)).exists
    exact hs.bridge.past_visible (hc.causal g) hx
  · intro t lt ht
    apply mem_interior_iff_mem_nhds.mpr
    exact ((reg.chron_pos p.property.2.1 l lt ht).eventually_right g reg.isOpen).mono
      fun _ hc => ⟨hc.right_mem, mt (hs.bridge.past_visible (hc.causal g)) hn⟩

variable {Z : Set s.M}

/-- Crossing is robust to perturbing the marked clock. -/
private lemma robust {p : s.Clock} {τ : ℝ} (pos : 0 < τ) (l : s.g.Lives s.R p τ)
    (h : ∀ᶠ y in 𝓝 (s.g.pos s.R p τ), Wall s depth f C y)
    (zero : f (s.g.pos s.R p τ) = 0)
    (zone : Z ∈ 𝓝 (s.g.pos s.R p τ)) :
    ∃ ε > 0, ∃ D, ∀ᶠ q : s.Clock in 𝓝 p,
      ∃ t, s.g.pos s.R q t ∈ Z ∧ OnTime s depth ε D q t := by
  have reg := hs.spacetime
  let forget (a : s.Clock × ℝ) := (a.1.val, a.2)
  let z := Function.uncurry (s.g.pos s.R) ∘ forget
  let d a := jac s.M line f (z a) 0 ⬝ᵥ (s.g.flow s.R a.1 a.2).vec
  have c : Continuous forget :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cz (a : s.Clock × ℝ) (la : s.g.Lives s.R a.1 a.2) : ContinuousAt z a :=
    (la.continuousAt_pos reg).comp (x := a) (f := forget) c.continuousAt
  have neg : d (p, τ) < 0 :=
    transverse hs l.pos_mem h zero (l.time reg p.property.2.1)
  have cd : Tendsto d (𝓝 (p, τ)) (𝓝 (d (p, τ))) :=
    (rate_cont (p := s.g.flow s.R p τ) h.self_of_nhds.cd).tendsto.comp
      ((l.continuousAt_flow reg).tendsto.comp (c.tendsto (p, τ)))
  obtain ⟨B, hi⟩ := exists_gt |Real.log (-d (p, τ))|
  obtain ⟨ε, e, ev⟩ := persists (g := f ∘ z) (d := d) (B := B)
    (P := fun a => z a ∈ Z ∧ 0 < a.2 ∧ s.g.Lives s.R a.1 a.2 ∧ Wall s depth f C (z a))
    (p := p) (τ := τ) zero (by
      filter_upwards [(c.tendsto (p, τ)).eventually (l.eventually reg),
        (cz (p, τ) l).eventually h,
        (cz (p, τ) l).tendsto zone,
        (continuous_snd.tendsto (p, τ)).eventually (lt_mem_nhds pos),
        cd.eventually (gt_mem_nhds neg),
        (cd.neg.log (neg_pos.mpr neg).ne').abs.eventually (gt_mem_nhds hi)]
        with a la wa za pa na (ba : _ < B)
      exact ⟨⟨za, pa, la, wa⟩, wa.cd.continuousAt.comp (cz a la),
        hasVelAt_line_iff.mp ((wa.cd.hasJacAt le_rfl).comp_hasVelAt _ (la.hasVelAt_pos reg)),
        na, ba.le⟩)
  refine ⟨ε, e, B + C, ?_⟩
  filter_upwards [ev] with q pass
  obtain ⟨t, ⟨inZ, pt, lt, w⟩, zt, before⟩ := pass
  refine ⟨t, inZ, crosses hs pt lt (fun x => zt.not_gt (w.visible.mp x)) e ?_, ?_⟩
  · intro u hu
    obtain ⟨⟨-, -, -, wu⟩, pu, -⟩ := before u hu
    exact wu.visible.mpr pu
  · intro u hu
    obtain ⟨⟨-, -, lu, wu⟩, pu, bu⟩ := before u hu
    exact ⟨lu, (wu.price pu).adjust bu⟩

private lemma clocks (hp : Patch s depth Z) :
    ∃ ε > 0, ∃ D, ∃ U : Set s.Clock, IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, ∃ τ, s.g.pos s.R p τ ∈ Z ∧ OnTime s depth ε D p τ := by
  obtain ⟨x, hx, f, hf, C, h⟩ := hp
  have g := hs.spacetime
  obtain ⟨v, hv⟩ := (g.good x hx).exists_time_unit
  let p : Tangent s.M := ⟨x, v⟩
  have l0 := g.lives_zero (p := p) hx
  obtain ⟨t, ht, l⟩ := (eventually_mem_nhdsWithin.and
    ((l0.eventually_time g).filter_mono (nhdsWithin_le_nhds (s := Iio 0)))).exists
  let q : s.Clock := ⟨s.g.flow s.R p t, l.pos_mem, l.unitTime g hv⟩
  have back : s.g.pos s.R q (-t) = x := congrArg Tangent.base (l.flow_back g)
  obtain ⟨ε, e, D, ev⟩ := robust hs (p := q) (neg_pos.mpr ht)
    (l.back g) (back.symm ▸ h.mono fun _ => And.right) (back.symm ▸ hf)
    (back.symm ▸ h.mono fun _ => And.left)
  obtain ⟨U, u, op, non⟩ := mem_nhds_iff.mp ev
  exact ⟨ε, e, D, U, op, ⟨q, non⟩, fun _ => @u _⟩

omit hs in
public lemma patch (l : Line) {Z : Set (l.s 0).M}
    (h : (l.s 0).sky.Signal (l.s 0).g (l.s 0).R)
    (hc : (l.s 0).sky.Complete)
    (test : ∀ n, StrictMono (l.depth 0 n) ∧ Function.Surjective (l.depth 0 n))
    (hp : Patch (l.s 0) (l.depth 0) Z) :
    ∃ p : l.Patch, p.Valid ∧
      ∀ x ∈ p.set, (l.s 0).g.pos (l.s 0).R x.val (p.τ x) ∈ Z := by
  obtain ⟨ε, e, D, U, op, non, use'⟩ := clocks h hp
  choose! τ ht using use'
  let p : l.Patch := ⟨U, τ⟩
  refine ⟨p, ?_, fun x hx => (ht x hx).1⟩
  replace ht := fun x hx => (ht x hx).2
  refine ⟨op, non, fun x hx => (ht x hx).1, ⟨D, ?_⟩,
    ⟨D, max 0 (-Real.log ε + D), ?_⟩⟩
  · filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds e),
      eventually_ge_atTop D] with d (lt : _ < ε) hi
    intro x hx n
    obtain ⟨live, pr⟩ := (ht x hx).2 (τ x + -Real.exp (-d))
      ⟨sub_le_sub_left lt.le _, sub_lt_self _ (Real.exp_pos _)⟩
    rw [← sub_eq_add_neg, sub_sub_cancel, Real.log_exp, neg_neg] at pr
    obtain ⟨u, hu⟩ := some_first h test pr n
    have hd := sub_nonneg.mpr hi
    exact ⟨u, ⟨live, hu⟩, depth_bound h hc test pr hu (hd.trans (depth_lower h hc test pr hu hd))⟩
  · intro x hx n u hd
    rw [max_le_iff] at hd
    obtain ⟨cross, pass⟩ := ht x hx
    have lt := sub_lt_self (τ x) e
    obtain ⟨live, pr⟩ := pass _ ⟨le_rfl, lt⟩
    rw [sub_sub_cancel] at pr
    obtain ⟨t, tt, live', first⟩ := get_match h lt live cross
      (h.sends ((pr n u hd.1).1 hd.2))
    refine ⟨t - τ x, fun t' => ?_, sub_neg.mpr tt.2, ?_⟩
    · rw [Line.Patch.First, eq_sub_iff_add_eq, add_comm, show p.τ = τ from rfl]
      exact ⟨fun w => unique_match h w.1 live' w.2 first, fun et => by rw [et]; exact ⟨live', first⟩⟩
    · rw [neg_sub, ← sub_neg_eq_add]
      exact depth_bound h hc test (pass _ tt).2 first hd.1

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Clockwork
