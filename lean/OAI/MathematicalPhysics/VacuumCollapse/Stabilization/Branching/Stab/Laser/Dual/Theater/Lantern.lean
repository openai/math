module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserDualCommerce
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.DualReceipt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegLocalBoot
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater

open scoped Names

open_stabilization_methods

/-!
# Testing prices by retarded launches

For effort from zero data:
* sources in the strict exterior are short-lived and cause no response on
  the red ray, giving safety outside;
* away from the ray launch solutions have spacetime regularity via the
  equation and high spatial estimates;
* for launches from a point, we can arrange this and causal support
  throughout the regular region.

Here we use a standard causal closure principle as hypothesis `ClosedLight`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast _root_.ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground Life
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

public section

variable [Cusp.Engine] [Tracks] {δ a b z : ℝ}

@[expose] def excess (N : Theater e) (x) := max (N.R.h.gap x) 0

omit [Cusp.Engine] [Tracks] in
lemma excess_ge (h : 0 < δ) {x} : δ ≤ N.excess x ↔ δ ≤ N.R.h.gap x :=
  le_max_iff.trans (or_iff_left h.not_ge)

namespace Stage

variable (g : N.Stage)
include g

lemma gap_src (t) : N.R.h.gap (N.src t) = 0 := by
  rw [src, Frame.Slot.pt, Geometry.Sheet.gap, RadGraph.gap_tx]
  exact congrArg Prod.fst (g.ok.match_ray t)

lemma cont_excess : Continuous N.excess := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := g.ok.setting.valid.radGraph_reg
  by_cases hx : sp x = 0
  · exact continuousAt_const.congr ((h.eventually_neg_axis trivial hx).mono
      fun _ e => (max_eq_right e.le).symm)
  exact (h.cd_gap trivial hx).continuousAt.max continuousAt_const

lemma tip_limit {s : Hy ℝ} {t} (ht : Near (𝓝 t) s) : Near (𝓝 (N.src t)) (N.tip s) := by
  apply (ht.map_nhds (g.src_diff t).continuousAt).trans_dist
  apply near_zero_iff.mpr
  simpa only [dist_comm (N.src _) _, dist_eq_norm] using g.tip_close s

lemma tip_excess (h : 0 < δ) (a z) :
    Ev (∀ t ∈ Icc a z, N.excess (N.tip t) < δ) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨_, _, nt⟩ := isCompact_Icc.exists_near ht
  exact ((g.tip_limit nt).map_nhds g.cont_excess.continuousAt).open
    isOpen_Iio (by simpa [excess, g.gap_src])

lemma exterior_margin {E : Type*} [Zero E] {f : Hy (V 4 → E)} (h : Fits f N.outside) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ x ∈ tsupport f, δ ≤ N.excess x) :=
  h.separate (fun _ _ => g.cont_excess.continuousAt)
    (fun _ hx => lt_max_of_lt_left hx)

end Stage

variable {T : Set ℝ} {j : ℝ} {s : Hy (Song e.θ)} {f : Hy Script}

/-- On the reference chamber. -/
@[expose] def ChamberEq (N : Theater e) (T : Set ℝ) (u : Hy Field) (f : Hy Script) : Prop :=
  Ev (∀ x ∈ N.R.chamber, x 0 ∈ T → (N.τ.linF false u).uncurry x = f x)

lemma Effort.solve [LawAPI] (h : N.Effort T s j) (g : N.Stage) :
    N.ChamberEq T s.u s.force.uncurry :=
  g.eqn h.funded (.of_forall rfl)

lemma Reads.at_chamber (r : Reads T s f) (g : N.Stage) :
    Ev (∀ x ∈ N.R.chamber, x 0 ∈ T → s.force.uncurry x = f x) :=
  r.mono fun r x hx ht => (r _ ht _ (g.mem_chamber.mp hx)).trans (by rw [tx_sp])

lemma Launches.solve [LawAPI] (h : N.Launches a z f s j) (g : N.Stage) :
    N.ChamberEq (Icc a z) s.u f :=
  ((h.work.solve g).and (h.reads.at_chamber g)).mono fun e _ hx ht =>
    (e.1 _ hx ht).trans (e.2 _ hx ht)

lemma Solo.solve [LawAPI] (h : N.Solo T j s) (g : N.Stage) :
    N.ChamberEq T s.u 0 := by
  filter_upwards [g.eqn h.1 h.2] with i e x hx ht
  rw [e _ hx ht, map_zero]
  rfl

variable [MoldAPI] [LifeAPI]

lemma Launches.dawns (h : N.Launches a z f s j) (g : N.Stage)
    (w : Window f a z) (az : a < z) :
    Ev (s.slots a = 0 ∧ s.u.pair a = 0) := by
  obtain ⟨_, p, r⟩ := g.wedge_room
  filter_upwards [g.clear, g.wedge_cl_sub, g.tip_wedge, r,
    h.work.funded.flow, h.work.rates, h.work.tape, h.start, h.reads.at_chamber g, w.actual]
    with i c sub t r flow rates tape init d w
  have nw : N.tip a ∉ tsupport f := fun hw => (lt_irrefl a) (w hw).1
  have bare := LifeAPI.source c az .free flow rates tape r p (t a)
    (init.symm ▸ Blank.zero)
    ((notMem_tsupport_iff_eventuallyEq.mp nw).mono fun _ e hx ht =>
      (d _ (sub hx) ht).trans e)
  exact ⟨bare.slots, by rw [← bare.pair, init, map_zero]⟩

@[expose] def Dark (N : Theater e) (T : Set ℝ) (u : Hy Field) : Prop :=
  Ev (∀ t ∈ T, jnorm (Cusp.buffer e.θ) u.uncurry (N.tip t) = 0)

omit [MoldAPI] in
lemma Effort.tail (h : N.Effort (Icc a z) s j) (g : N.Stage) (az : a < z)
    (ic : Ev (s.slots a = 0)) (d : N.Dark (Icc a z) s.u) :
    Ev (∀ t ∈ Icc a z, Life.Bare N.τ s t) := by
  filter_upwards [g.clear, h.funded.flow, h.rates, h.tape, ic, d]
    with i c flow rates tape ic d
  exact LifeAPI.tail c az .free flow rates tape ic d

omit [LifeAPI] in
lemma stage_dark [MoldStencilAPI] (g : N.Stage) (az : a < z) {u : Hy Field}
    (hu : Ev (u.Class (depth e.θ) (Icc a z)))
    (gone : Ev (∀ t ∈ Icc a z, ∀ᶠ y in 𝓝 (N.tip t),
      y ∈ N.wedge → y 0 ∈ Ioo a z → u.uncurry y = 0)) :
    N.Dark (Icc a z) u := by
  obtain ⟨_, p, r⟩ := g.wedge_room
  filter_upwards [hu, gone, g.tip_wedge, r] with i hu d t r v hv
  exact slab_flat r p (t v) az hv (hu.of_le ((Nat.le_add_right ..).trans g.deep)) (d v hv)

/-- Burn a raw field, not necessarily a solution. -/
@[expose] def Fuse (N : Theater e) (δ b c : ℝ) : Prop :=
  ∀ {a z}, a < z → c ≤ z → ∀ {u : Hy Field},
    Ev (u.Class (depth e.θ) (Icc a z)) →
    Ev (PairZero N.wedge a (u.pair a)) →
    Ev (∀ x ∈ closure N.wedge, x 0 ∈ Icc a z →
      (N.τ.linF false u).uncurry x ≠ 0 → x 0 ≤ b ∧ δ ≤ N.excess x) →
    N.Dark (Icc a z) u ∧ Ev (PairZero N.wedge z (u.pair z))

lemma Stage.fuse [MoldStencilAPI] (g : N.Stage) (h : 0 < δ) (b : ℝ) :
    ∃ c, N.Fuse δ b c := by
  obtain ⟨L, η, p, d⟩ := g.ok.lifetime h g.wedge_cl_sub
    (fun _ hx => g.chamber ((g.wedge_cl_sub.and hx).mono fun e => e.1 e.2))
  refine ⟨L+b+1, ?_⟩
  intro a z az cz u hu ic cost
  obtain ⟨_, _, w⟩ := g.ward_wedge
  have high := g.deep
  have spend : Ev (∀ y ∈ closure N.wedge, y 0 ∈ Icc a z →
      u.j1.uncurry y ≠ 0 → y 0 < z ∧ η ≤ N.excess y) := by
    filter_upwards [g.clear, w, hu, ic, cost, d] with i cl w hu ic cost d y hy t ne
    obtain ⟨x, hx, s, causal, nx⟩ := predecessor cl (w.toYard.mono (subset_univ _))
      (hu.of_le (by omega)) ic hy t ne
    obtain ⟨e, k⟩ := cost _ hx s nx
    obtain ⟨f, j⟩ := d x y ((excess_ge h).mp k) (causal.mono fun _ hv => hv.1)
    exact ⟨by linarith only [cz, e, j], (excess_ge p).mpr f⟩
  constructor
  · apply stage_dark g az hu
    filter_upwards [spend, g.tip_excess p a z] with i s t v hv
    filter_upwards [g.cont_excess.continuousAt.eventually
      (isOpen_Iio.eventually_mem (t v hv))] with y e hy ht
    have h : u.j1.uncurry y = 0 := by
      by_contra ne
      exact not_lt_of_ge (s y (subset_closure hy) (Ioo_subset_Icc_self ht) ne).2 e
    rw [uncurry_j1] at h
    exact congrArg Prod.fst h
  filter_upwards [hu, spend] with i hu s
  apply shore_pair (hu.of_le (by omega)) ⟨az.le, le_rfl⟩
  intro y hy e
  by_contra ne
  exact (s y hy (by rw [e]; exact ⟨az.le, le_rfl⟩) ne).1.ne e

variable [LawAPI]

omit [MoldAPI] [LifeAPI] in
lemma blank_of_bare {t : ℝ}
    (b : Ev (Life.Bare N.τ s t)) (p : Ev (PairZero N.wedge t (s.u.pair t))) :
    Ev (Life.Blank N.wedge t (N.τ.slice t s)) := by
  filter_upwards [b, p] with i b p
  exact ⟨(LawAPI.slice_slots ..).trans b.slots, by rwa [b.pair]⟩

lemma Launches.short {c} (h : N.Launches a z f s j) (g : N.Stage)
    (az : a < z) (w : Window f a z)
    (F : N.Fuse δ b c) (cz : c ≤ z)
    (cost : Ev (∀ x ∈ tsupport f, x 0 ≤ b ∧ δ ≤ N.excess x)) :
    N.Hush (N.τ.slice z s) z := by
  have d := h.dawns g w az
  obtain ⟨dark, p⟩ := F az cz (h.work.baseline g (.Icc az)).cd
    (d.mono fun d => by rw [d.2]; exact fun _ _ => ⟨rfl, rfl⟩)
    (by
      filter_upwards [h.solve g, g.wedge_cl_sub, cost] with i e k c x hx ht
      rw [e _ (k hx) ht]
      exact fun ne => c x (subset_tsupport _ ne))
  exact .of_blank (blank_of_bare
    ((h.work.tail g az (d.mono And.left) dark).mono fun t => t z ⟨az.le, le_rfl⟩) p)

structure House (N : Theater e) (ℓ : Hy (Cash e.θ)) : Prop extends N.Backstage where
  ledger : N.Ledger ℓ
  trade : N.Trade ℓ
  ext : N.Exterior ℓ

namespace House

variable [StateAPI] [Take.LawMajor]
  {ℓ : Hy (Cash e.θ)} (g : N.House ℓ)
include g

lemma pay {m n : ℤ} (mn : m ≤ n)
    (w : Window f (N.mark m) (N.mark n))
    (h : N.Launches (N.mark m) (N.mark n) f s)
    (d : N.Hush (N.τ.slice (N.mark n) s) (N.mark n)) :
    Cheap N.ω (N.price ℓ) (ink ∘ f) :=
  (g.trade.cheap_iff g.toStage mn w h).mpr
    (Exterior.at_mark g.ext g.toStage g.ledger
      (h.work.slice (right_mem_Icc.mpr (g.mark_mono.monotone mn))) d)

variable [MoldStencilAPI] [RegAPI]

lemma safety (hs : Fits f (N.region ∩ N.outside)) (hf : Dual.Reg N.ω N.pitch.m f (N.region ∩ N.outside)) :
    Cheap N.ω (N.price ℓ) (ink ∘ f) := by
  obtain ⟨δ, p, k⟩ := g.exterior_margin (hs.mono inter_subset_right)
  obtain ⟨a, b, w⟩ := hs.window
  obtain ⟨c, F⟩ := g.fuse p b
  obtain ⟨m,n,mn,hm,hn⟩ := g.expand a (max b c)
  obtain ⟨s, h⟩ := g.launchpad (hs.mono inter_subset_left) (hf.extend hs _) (g.mark_mono mn)
  have W := w.widen hm ((le_max_left ..).trans hn)
  apply g.pay mn.le W h
  apply h.short g.toStage (g.mark_mono mn) W F ((le_max_right ..).trans hn)
  exact (w.actual.and k).mono fun e x hx => ⟨(e.1 hx).2.le, e.2 x hx⟩

lemma safe : Safe N.ω (N.price ℓ) N.pitch.m (N.region ∩ N.outside) :=
  fun _ hs hf => .of_tint fun _ => g.safety (hs.tinted _) (hf.tinted _)

end House

end
end

/-! ## Bootstrapping away from the source -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast _root_.ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances.Normed Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

public section

variable {T : Set ℝ} {k : ℕ}

section

variable {b : Budget} {t : Hy ℝ} {x : Hy (V 3)}

@[expose] def Lit (b : Budget) (k : ℕ) (u : Hy Field) (t : Hy ℝ) (x : Hy (V 3)) :=
  JetAt b (k+2) 1 (u t) x ∧ JetAt b (k+1) 1 (u.dt t) x

lemma Lit.congr {u v : Hy Field} (h : Lit b k u t x) (e : Ev (v = u)) :
    Lit b k v t x :=
  ⟨h.1.congr (e.mono fun e => by simp [e]), h.2.congr (e.mono fun e => by simp [e])⟩

/-- Mixed chain rule as in Fill: through moving parameters with only one derivative. -/
lemma lit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Hy (V 4 × E → Ten ℝ)} {w : Hy (ℝ → E)}
    (h : JetAt b (k+2) 1 L (tx t x, w t))
    (g : JetAt b 1 1 w t) (ht : ‖t‖ ≲[b] 1) (hx : ‖x‖ ≲[b] 1) :
    Lit b k (fun t x => L (tx t x, w t)) t x := by
  have j (k : ℕ) : JetAt b k 1 (fun x => (tx t x, w t)) x :=
    .prodMk (((JetAt.const ht).prodMk (.id hx)).map (txCLE 3).toContinuousLinearMap)
      (.const g.val)
  refine ⟨(j _).comp_left h (.const _), ?_⟩
  have v := ((g.fderiv (k := 0)).map (ContinuousLinearMap.apply ℝ E (1 : ℝ))).val
  have d := ((j _).comp_left h.fderiv (.const _)).clm_apply
    (.prodMk (.const (.const ‖tx 1 (0 : V 3)‖)) (.const v)) (.const _)
  simp only [mul_one] at d
  apply d.congr
  filter_upwards [h.cd, g.cd, (j 0).cd] with i h g j
  filter_upwards [j.continuousAt.eventually
    (h.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _)))] with y hy
  have r := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have c : HasDerivAt (fun t => tx t y) (tx 1 0) t :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt t r
  have v := c.prodMk (g.differentiableAt (by simp)).hasDerivAt
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t v).deriv
end

variable [Cusp.Engine] [Tracks]

variable {s : Hy (Song e.θ)} {j : ℝ} {t : Hy ℝ}

namespace Backstage

variable (g : N.Backstage)
include g

lemma dview [RegAPI] [LawAPI] (h : N.Effort T s j) (sp : Span T)
    (ht : Ev (t ∈ interior T)) (b : ‖t‖ ≲[N.poly] 1) :
    JetAt N.poly 1 1 N.τ.tip.view t ∧
    JetAt N.poly 1 1 (N.τ.tip.dview (Song.tip s)) t := by
  obtain ⟨_, hs⟩ := g.stack
  have q : JetAt N.poly 1 1 N.τ.slots t :=
    hs.seat.band.of_const_box.cube_jet (.of_forall isOpen_univ) (.of_forall trivial)
  have x : JetAt N.poly 1 1 N.τ.tip.tip t :=
    ((JetAt.id b).prodMk (q.fst.map ((Frame.Slot.lin_X 0).mk' _).toContinuousLinearMap)).map
      (txCLE 3).toContinuousLinearMap
  have v : JetAt N.poly 2 1 N.τ.u.uncurry (N.τ.tip.tip t) := by
    apply GBound.iso_univ_jet
    apply GBound.rg_iso
    apply GBound.ws_rg
    apply hs.low.of_const_box.ws_of_le
    · unfold Turf.xlo; upar at g.valid.tower
    · unfold Turf.xt; upar at g.valid.tower
  refine ⟨.prodMk (.const (gbound_ofNorm_iff.mp hs.seat.rates.of_const_box))
    (.prodMk q (x.comp_left (v.of_le (.of_forall (by omega))) (.const _))), ?_⟩
  have l : 2 ≤ e.θ.S * 96 / 100 := by upar at g.valid.tower
  have r : JetAt N.poly 1 1 s.slots t :=
    GBound.cube_jet (h.funded.slots.map (.of_forall fun _ g =>
      Gauge.cube_mono (Gauge.cube_of_le g l) interior_subset))
      (.of_forall isOpen_interior) ht
  have u : JetAt N.poly 1 1 s.u.uncurry (N.τ.tip.tip t) :=
    ((h.baseline g.toStage sp).jet (N.τ.tip.tip t) (ht.mono fun h => interior_subset h)).of_le
      (.of_forall (by have := g.deep; omega))
  have b : ‖s.rates‖ ≲[N.poly] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (h.rates.mono fun e => by simp [e])
  refine .prodMk (.const b) (.prodMk r ((x.comp_left u (.const _)).add ?_))
  simpa only [mul_one] using!
    (x.comp_left v.fderiv (.const _)).clm_apply
      (r.fst.map ((Cusp.Input.lin_pt (θ := e.θ)).mk' _).toContinuousLinearMap) (.const _)

lemma sleeve :
    ∃ (c : ℝ) (K : Set (Cusp.View e.θ)), IsCompact K ∧ (∀ w ∈ K, w.Well c) ∧
      Ev (N.τ.cut = c ∧ ∀ t, N.τ.tip.view t ∈ K) := by
  obtain ⟨_, s⟩ := g.stack
  obtain ⟨c, hc, K, hK, w, m⟩ := s.seat.sleeve
  refine ⟨c, _, hK.image Cusp.Lens.viewL.continuous, ?_, ?_⟩
  · rintro _ ⟨_, ha, rfl⟩
    exact w _ ha
  filter_upwards [hc, m] with i e h
  exact ⟨@e ⟨∅⟩ (Finset.empty_subset _), fun t =>
    ⟨_, @h ⟨∅⟩ (Finset.empty_subset _) t trivial, N.τ.tip.view_lens⟩⟩

lemma separated {z : Hy (V 4)} (hz : Here N.region z) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (‖sp z‖ ≤ 0.6 ∧ δ ≤ dist (sp z) (sp (N.tip (z 0)))) := by
  obtain ⟨x, hx, n⟩ := hz
  have p : sp x ≠ sp (N.src (x 0)) := by
    intro h
    have : x = N.src (x 0) := (tx_sp x).symm.trans (congrArg _ h)
    exact g.src_out _ (this ▸ hx)
  obtain ⟨δ, d, q⟩ := exists_between (dist_pos.mpr p)
  have a := n.map_nhds continuous_sp.continuousAt
  have b := g.tip_limit (n.map_nhds (continuous_apply 0).continuousAt)

  have r : ‖sp x‖ < 0.6 :=
    ((norm_le_rad _).trans (g.mem_chamber.mp (g.region_sub hx))).trans_lt (by norm_num)
  refine ⟨δ,d, ?_⟩
  exact (Tendsto.eventually a.norm (ge_mem_nhds r)).and
    ((Tendsto.dist a (b.map_nhds continuous_sp.continuousAt)).eventually (le_mem_nhds q))

variable [Cusp.EmitAPI]

open Branching.Cusp SmoothBranching.Cusp in
lemma emit_jet (l : k ≤ e.θ.S^2) {z : Hy (V 4)} (hz : Here N.region z) :
    JetAt N.poly k 1 (emit e.θ N.τ.cut N.τ.P (fun _ => N.τ.tape))
      (z, N.τ.tip.view (z 0)) := by
  obtain ⟨δ, d, s⟩ := g.separated hz
  obtain ⟨_, _, c, w, m⟩ := g.sleeve
  obtain ⟨_, p⟩ := g.stack
  obtain ⟨R, r, h⟩ := p.tape
  obtain ⟨C, off⟩ := Cusp.EmitAPI.off g.valid g.pos r c w d le_rfl (by norm_num)
  obtain ⟨b, h, hb⟩ := h.of_const_box
  apply JetAt.of_bound (show C * b ≲[N.poly] 1 by ugrow [hb])
  filter_upwards [s, m, h, g.period] with i s m h e
  rw [m.1, e]
  have a := off _ (m.2 (z 0)) z s.1 s.2 (fun _ => N.τ.tape) b (fun _ => by simpa)
  exact ⟨(a k l).1, jnorm_le_iff.mpr fun j hj => by simpa using (a j (hj.trans l)).2⟩

open Branching.Cusp SmoothBranching.Cusp in
lemma lit_cusp [LawAPI] [RegAPI] (h : N.Effort T s j) (p : Span T) (l : k+3 ≤ e.θ.S^2)
    {x : Hy (V 3)} (ht : Ev (t ∈ interior T)) (hx : Here N.region (tx t x)) :
    Lit N.poly k (N.τ.dcusp s) t x := by
  have b : ‖tx t x‖ ≲[N.poly] 1 :=
    let ⟨_, _, n⟩ := hx
    (JetAt.of_near (k := 0) contDiffAt_id n).val
  have m := b
  simp only [norm_tx] at m
  have bt : ‖t‖ ≲[N.poly] 1 := .trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))) m
  have bx : ‖x‖ ≲[N.poly] 1 := .trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))) m
  obtain ⟨u, v⟩ := g.dview h p ht bt
  let f : Hy (V 4 × Cusp.View e.θ → Ten ℝ) := emit e.θ N.τ.cut N.τ.P (fun _ => N.τ.tape)
  let L : Hy (V 4 × Cusp.View e.θ × Cusp.View e.θ → Ten ℝ) :=
    fun y => fderiv ℝ f (y.1, y.2.1) (0, y.2.2)
  refine (lit (L := L) ?_ (u.prodMk v) bt bx).congr ?_
  · let y : Hy (V 4 × Cusp.View e.θ × Cusp.View e.θ) :=
      (tx t x, N.τ.tip.view t, N.τ.tip.dview (Song.tip s) t)
    have i := JetAt.id (k := k+2) (show ‖y‖ ≲[N.poly] 1 from
      ((JetAt.const (x := t) b).prodMk (u.prodMk v)).val)
    simpa only [mul_one] using!
      ((i.fst.prodMk i.snd.fst).comp_left (g.emit_jet l hx).fderiv (.const _)).clm_apply
        (.prodMk .zero i.snd.snd) (.const _)
  obtain ⟨_, _, _, w, c⟩ := g.sleeve
  filter_upwards [g.period, h.tape, c] with i e t c
  funext a x
  change N.τ.tip.dplay (Song.tip s) N.τ.cut N.τ.P (fun _ => N.τ.tape) s.tape a x = _
  rw [Cusp.EmitAPI.dplay g.valid (e.trans_gt g.pos) _ _ (c.1.symm ▸ w _ (c.2 a)),
    t, map_zero, Pi.zero_apply, add_zero]

end Backstage

omit [Cusp.Engine] [Tracks] in
lemma patch_exists {x : V 4} {S} (h : S ∈ 𝓝 x) :
    ∃ I X, IsOpen I ∧ Span I ∧ IsOpen X ∧ Convex ℝ X ∧ x ∈ slabOn I X ∧ slabOn I X ⊆ S := by
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨Metric.ball (x 0) r, Metric.ball (sp x) r, Metric.isOpen_ball,
    by rw [Real.ball_eq_Ioo]; exact .Ioo (by linarith), Metric.isOpen_ball, convex_ball ..,
    ⟨Metric.mem_ball_self p, Metric.mem_ball_self p⟩, fun y hy => s (by
      rw [Metric.mem_ball, dist_eq_norm, ← tx_sp (y-x), norm_tx]
      exact max_lt (by rw [Pi.sub_apply, ← dist_eq_norm]; exact hy.1)
        (by change ‖sp y - sp x‖ < _; rw [← dist_eq_norm]; exact hy.2))⟩

variable [StateAPI] [LawAPI] [RegAPI] [Cusp.EmitAPI]

lemma Effort.seed (h : N.Effort T s j) (g : N.Backstage) (p : Span T) (l : k+3 ≤ e.θ.S^2)
    (hj : k+4 ≤ j) {I X} (ht : I ⊆ interior T) (hx : IsOpen X) (hv : Convex ℝ X)
    (sub : ∀ z : Hy (V 4), Ev (z ∈ slabOn I X) → Here N.region z) :
    s.u ≲g[N.poly, RgOn (k+2) 0 I X] 1 ∧ s.u.dt ≲g[N.poly, RgOn (k+1) 0 I X] 1 := by
  let c : Hy Field := N.τ.dcusp s
  have rem : s.u-c ≲g[N.poly, Wave j T] 1 := h.funded.wave g.basic p
  have here {t : Hy ℝ} {x : Hy (V 3)} (a : Ev (t ∈ I)) (b : Ev (x ∈ X)) : Lit N.poly k c t x :=
    g.lit_cusp h p l (a.mono fun a => ht a) (sub _ ((a.and b).mono fun e => tx_mem_slabOn.mpr e))
  have st := ht.trans interior_subset
  have lift {v u : Hy Field} {m : ℕ} {i}
      (lit : ∀ {t : Hy ℝ} {x : Hy (V 3)}, Ev (t ∈ I) → Ev (x ∈ X) →
        JetAt N.poly m 1 (v t) x)
      (b : u ≲g[N.poly, WS i 0 T] 1) (mi : m+2 ≤ i) :
      v+u ≲g[N.poly, RgOn m 0 I X] 1 := by
    refine RgOn_evValid.add ?_ ((b.ws_of_le mi le_rfl).ws_rg.rgOn_mono
      (.of_forall fun a => st a) (.of_forall fun _ => trivial))
    have q (t : Hy ℝ) (a : Ev (t ∈ I)) : v t ≲g[N.poly, Gauge.ofNorm.cube m X] 1 :=
      GBound.cube_of_jet (.of_forall hx) (.of_forall fun [_] => hv) fun _ => lit a
    obtain ⟨r, hr, hp, h⟩ := (Gauge.ofNorm_valid.evValid.cube m X).uniform_const
      (· ∈ I) v 1 q
    exact ⟨r,(hp.and h).mono fun h => Gauge.cube_zero_iff.mpr h,hr⟩
  constructor
  · have r : s.u-c ≲g[N.poly, WS j 0 T] 1 :=
      rem.map (.of_forall fun _ h => Gauge.cube_zero_iff.mpr
        ⟨h.nonneg, fun _ ht => (h.pair _ ht).1⟩)
    simpa using lift (fun a b => (here a b).1) r (by push_cast; linarith)
  have r : (s.u-c).dt ≲g[N.poly, WS (j-1) 0 T] 1 :=
    rem.map (.of_forall fun _ h => Gauge.cube_zero_iff.mpr
      ⟨h.nonneg, fun _ ht => (h.pair _ ht).2⟩)
  refine (lift (fun a b => (here a b).2) r (by push_cast; linarith)).rgOn_congr ?_
  filter_upwards [rem.mem, (h.baseline g.toStage p).cd_two g.toStage] with i ⟨_, w⟩ cd t a
  have e := (cd.of_le (by decide)).dt_sub w.smooth (st a)
  rw [sub_sub_cancel, Pi.sub_apply] at e
  rw [Pi.add_apply, e, sub_add_cancel]
  exact fun _ _ => rfl

@[expose] def isle (N : Theater e) (T : Set ℝ) := N.region ∩ {x | x 0 ∈ interior T}

variable [MoldAPI]

omit [StateAPI] [LawAPI] [RegAPI] [Cusp.EmitAPI] in
lemma Stage.isle_open (g : N.Stage) (T) : IsOpen (N.isle T) :=
  g.region_open.inter (isOpen_interior.preimage (continuous_apply 0))

lemma Effort.reg (h : N.Effort T s j) (g : N.Backstage) (p : Span T)
    (hj : k+4 ≤ j) (hk : k ≤ e.θ.S + 2000)
    {f : Hy Script} (eq : N.ChamberEq T s.u f) (hf : Dual.Reg N.ω k f N.region) :
    Dual.Reg N.ω (k+1) s.u.uncurry (N.isle T) := by
  rintro y ⟨x,hx,n⟩
  obtain ⟨K,c,xk,sub⟩ := exists_compact_subset (g.isle_open T) hx
  obtain ⟨I,X,oi,pi,o,v,m,b⟩ := patch_exists (mem_interior_iff_mem_nhds.mp xk)
  have t : I ⊆ interior T := fun a ha =>
    (sub (b (tx_mem_slabOn.mpr ⟨ha,m.2⟩))).2
  have here (z : Hy (V 4)) (hz : Ev (z ∈ slabOn I X)) : Here N.region z :=
    let ⟨_,w,n⟩ := c.exists_near (hz.mono fun h => b h)
    ⟨_,(sub w).1,n⟩
  obtain ⟨seed,vel⟩ := h.seed g p
    ((Nat.add_le_add_right hk 3).trans (by upar at g.valid.tower)) hj t o v here
  have ch : slabOn I X ⊆ N.R.chamber := fun _ hz => g.region_sub (sub (b hz)).1
  have hl : N.τ.scene.lc N.τ.u ≲g[N.poly, IsoOn k I X] 1 :=
    GBound.isoOn_of_jet (.of_forall pi) (.of_forall o) (.of_forall fun [_] => v)
      fun z hz => (g.reg_real z (here z hz)).of_le (.of_forall hk)
  have st := t.trans interior_subset
  refine GBound.isoOn_jet ?_ (.of_forall oi) (.of_forall o)
    (n.open (isOpen_slabOn oi o) m)
  refine seed.local_boot_actual vel
    (((h.baseline g.toStage p).cd_two g.toStage).mono fun cd _ ht _ _ => cd _ (st ht) _)
    (.of_forall pi) (.of_forall o) ?_ hl ?_
  · filter_upwards [g.good_real] with i w t ht x hx
    simpa only [real, uncurry_tx] using (w _ (ch (tx_mem_slabOn.mpr ⟨ht,hx⟩))).2
  apply GBound.isoOn_of_jet (.of_forall pi) (.of_forall o) (.of_forall fun [_] => v)
  intro z hz
  apply (hf z (here z hz)).congr
  filter_upwards [hz, eq, g.off] with i hz e k
  filter_upwards [(isOpen_slabOn oi o).eventually_mem hz] with u hu
  rw [← e _ (ch hu) (st hu.1), resid_free k]
  exact Micro.WaveChoice.op_actual ..

end
end

/-! ## Retarded launch -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast _root_.ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground Life
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

public section

variable {θ : Turf} {a b c d : ℝ}

structure Ret (τ : Take θ) (U : Set (V 4)) (a b : ℝ) (f : Script) (u : Field) : Prop where
  cd : u.Class 2 (Icc a b)
  ic : PairZero U a (u.pair a)
  solves : ∀ x ∈ closure U, x 0 ∈ Icc a b → (τ.linF false u).uncurry x = f x

namespace Ret

variable {τ : Take θ} {U : Set (V 4)} {f g : Script} {u v : Field}

lemma sub (h : Ret τ U a b f u) (k : Ret τ U a b g v) (ab : a ≤ b) (off : τ.k = 0) :
    Ret τ U a b (f-g) (u-v) := by
  refine ⟨h.cd.sub k.cd, ?_, fun x hx ht =>
    by rw [resid_sub off h.cd k.cd ht, h.solves _ hx ht, k.solves _ hx ht]; rfl⟩
  rw [pair_sub (h.cd.of_le (by decide)) (k.cd.of_le (by decide)) (left_mem_Icc.mpr ab)]
  intro x hx
  exact ⟨sub_eq_zero.mpr ((h.ic _ hx).1.trans (k.ic _ hx).1.symm),
         sub_eq_zero.mpr ((h.ic _ hx).2.trans (k.ic _ hx).2.symm)⟩

lemma short (h : Ret τ U a b f u) (cb : c ≤ b) : Ret τ U a c f u :=
  ⟨h.cd.mono (Icc_subset_Icc_right cb), h.ic, fun _ hx ht =>
    h.solves _ hx (Icc_subset_Icc_right cb ht)⟩

variable [Cusp.Engine] [Tracks] [MoldStencilAPI] [LifeAPI] {ε : ℝ}
  (h : Ret τ U a b f u) (cl : Life.Clear τ) (w : Yard τ ε U univ)
include h cl w

lemma zero (z : ∀ x, x 0 ∈ Icc a b → f x = 0)
    (x) (hx : x ∈ closure U) (ht : x 0 ∈ Icc a b) : u.j1.uncurry x = 0 := by
  by_contra n
  obtain ⟨y,hy,t,_,e⟩ := predecessor cl (w.mono (subset_univ _)) h.cd h.ic hx ht n
  exact e ((h.solves _ hy t).trans (z _ t))

lemma narrow (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) (z : ∀ x, x 0 ≤ c → f x = 0) :
    Ret τ U c d f u :=
  have cb := cd.trans db
  ⟨h.cd.mono (Icc_subset_Icc ac db),
    shore_pair (h.cd.of_le (by decide)) ⟨ac,cb⟩ fun x hx e =>
      (h.short cb).zero cl w (fun x ht => z x ht.2)
        x hx (by rw [e]; exact ⟨ac, le_rfl⟩),
    fun _ hx ht => h.solves _ hx (Icc_subset_Icc ac db ht)⟩

lemma unique (k : Ret τ U a b f v) (ab : a ≤ b) (off : τ.k = 0)
    (x) (hx : x ∈ closure U) (ht : x 0 ∈ Icc a b) : u.uncurry x = v.uncurry x := by
  have z := (h.sub k ab off).zero cl w (by simp) x hx ht
  exact sub_eq_zero.mp (congrArg Prod.fst z)

end Ret

@[expose] def Retarded (N : Theater e) (f : Hy Script) (u : Hy Field) :=
  ∀ {a b}, a < b → Window f a b → Ev (Ret N.τ N.wedge a b f u)

variable [Cusp.Engine] [Tracks] [LifeAPI] [MoldAPI]
  {f : Hy Script} {u : Hy Field} {s : Hy (Song e.θ)} {j : ℝ}

lemma Launches.ret [LawAPI] (h : N.Launches a b f s j) (g : N.Stage) (ab : a < b)
    (w : Window f a b) :
    Ev (Ret N.τ N.wedge a b f s.u) := by
  filter_upwards [(h.work.baseline g (.Icc ab)).cd_two g, h.dawns g w ab,
    h.solve g, g.wedge_cl_sub] with i c d e sub
  exact ⟨c, by rw [d.2]; exact fun _ _ => ⟨rfl,rfl⟩, fun _ hx => e _ (sub hx)⟩

variable [MoldStencilAPI]

lemma Stage.retarded [LawAPI] [RegAPI] [StateAPI] (g : N.Stage)
    (hs : Fits f N.region) (hf : Dual.Reg N.ω N.pitch.m f N.region) :
    ∃ u, N.Retarded f u := by
  obtain ⟨a,b,w⟩ := hs.window
  obtain ⟨m, t, h⟩ := overspill
      (fun m => ∃ u, Ret N.τ N.wedge (min a (-(m:ℝ)-1)) (max b m) f u)
    (fun m =>
      have h : min a (-(m:ℝ)-1) < max b m := lt_of_le_of_lt (min_le_right ..)
        (lt_of_lt_of_le (by linarith) (le_max_right b (m:ℝ)))
      let ⟨s,p⟩ := g.launchpad hs hf h
      ev_exists.mpr ⟨_, p.ret g h (w.widen (min_le_left ..) (le_max_left ..))⟩)
  obtain ⟨u,h⟩ := ev_exists.mp h
  obtain ⟨_,_,p⟩ := g.ward_wedge
  refine ⟨u, fun {c d} cd w => ?_⟩
  obtain ⟨n,q⟩ := exists_nat_gt (max d (-c))
  filter_upwards [h, g.clear, p, near_atTop.mp t n, w.actual] with i h g p s w
  obtain ⟨l,r⟩ := max_lt_iff.mp (q.trans_le (Nat.cast_le.mpr s))
  refine h.narrow g p.toYard ((min_le_right ..).trans (by linarith only [r]))
    cd.le (l.le.trans (le_max_right ..)) ?_
  intro x hx
  by_contra ne
  exact (w (subset_tsupport _ ne)).1.not_ge hx

omit [LifeAPI] [MoldStencilAPI] in
lemma Stage.watch (g : N.Stage) (hs : Fits f N.region) {y : Hy (V 4)} (hy : Here N.region y) :
    ∃ a b, a < b ∧ Window f a b ∧ Here (N.isle (Icc a b)) y ∧
      Ev (y ∈ N.wedge ∧ y 0 ∈ Ioo a b) := by
  obtain ⟨c,d,w⟩ := hs.window
  obtain ⟨x,hx,n⟩ := hy
  obtain ⟨a,r⟩ := exists_lt (min c (x 0))
  obtain ⟨b,s⟩ := exists_gt (max d (x 0))
  obtain ⟨l,m⟩ := lt_min_iff.mp r
  obtain ⟨p,q⟩ := max_lt_iff.mp s
  exact ⟨_,_,m.trans q,w.widen l.le p.le,
    ⟨x,⟨hx,by rw [interior_Icc]; exact ⟨m,q⟩⟩,n⟩,
    (g.wedge_mem ⟨x,hx,n⟩).and ((n.map_nhds (continuous_apply 0).continuousAt).open
      isOpen_Ioo ⟨m,q⟩)⟩

lemma Retarded.reg [RegAPI] [LawAPI] [StateAPI] [Cusp.EmitAPI]
    (h : N.Retarded f u) (g : N.Backstage)
    {n : ℕ} (hl : N.pitch.m ≤ n) (hk : n ≤ N.pitch.m+150)
    (hs : Fits f N.region) (hf : Dual.Reg N.ω (n+40) f N.region) :
    Dual.Reg N.ω n u.uncurry N.region := by
  intro y hy
  obtain ⟨a,b,l,w,m,x⟩ := g.watch hs hy
  change e.θ.S + 1050 ≤ n at hl
  change n ≤ e.θ.S + 1050 + 150 at hk
  obtain ⟨s,r⟩ := g.load (k := n+39) l hs hf (by omega) le_rfl
    (by unfold Turf.Level; upar at g.valid.tower [hl, hk])
  have z := r.work.reg (k := n) g (.Icc l) (by push_cast; linarith)
    (by omega) (r.solve g.toStage) (hf.le (by omega)) y m
  apply (z.of_le (.of_forall (by omega))).congr
  obtain ⟨_,_,p⟩ := g.ward_wedge
  filter_upwards [h l w, r.ret g.toStage l w, g.off, g.clear, p, x] with i h r k c p x
  filter_upwards [p.roomy.isOpen.eventually_mem x.1, (continuous_apply 0).continuousAt.eventually
    (isOpen_Ioo.eventually_mem x.2)] with x hx ht
  exact h.unique c p.toYard r l.le k _ (subset_closure hx) (Ioo_subset_Icc_self ht)

open SmoothBranching.Bichar

/-- Closure principle for causality on compact sets. -/
@[expose] def ClosedLight : Prop :=
  ∀ {K : Set (V 4)} {g : Met} {G : Hy Met} {x y : Hy (V 4)} {p q},
    IsCompact K → (∀ z ∈ K, Regular g z) → Ev (∀ z ∈ K, Regular G z) →
    TendstoLocallyUniformlyOn @G g uf K →
    Ev ((Lor.ofSlice G).Causal K x y) →
    Near (𝓝 p) x → Near (𝓝 q) y → (Lor.ofSlice g).Causal K p q

omit [LifeAPI] [MoldStencilAPI] [MoldAPI] in
lemma Stage.limit_light (g : N.Stage) (L : ClosedLight)
    {K : Set (V 4)} (c : IsCompact K) (sub : K ⊆ N.R.chamber)
    {x y : Hy (V 4)} {p q} (hx : Near (𝓝 p) x) (hy : Near (𝓝 q) y)
    (h : Ev ((Lor.ofSlice N.τ.I).Causal K x y)) : N.caus p q := by
  have hg (x) (m : x ∈ K) : Regular N.R.g x :=
    g.ok.setting.setup.reg x (by rw [Geometry.tube_univ]; exact sub m)
  unfold caus
  rw [← g.chamber_eq]
  refine (L c hg ?_ ?_ h hx hy).mono sub
  · filter_upwards [g.basic] with i b x m
    have r : ContDiffAt ℝ 2 N.τ.u.uncurry x :=
      (b.smooth.of_le (show 2 ≤ _ by unfold Turf.xt; upar at g.valid.tower)).at trivial
    refine ⟨Reduced.decode_cd r, ?_⟩
    have u := b.studio.good (x 0) _ (g.mem_chamber.mp (sub m))
    exact (r.continuousAt.eventually (Reduced.isOpen_good.eventually_mem u)).mono
      fun _ => (Reduced.sliced_decode _).mpr
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε e =>
    ev_forall.mpr fun z => ev_imp.mpr fun m => ?_
  obtain ⟨_, k, n⟩ := c.exists_near m
  exact ((n.map_nhds (hg _ k).cd.continuousAt).dist
    (g.chamber_limit n (sub k) (m.mono fun m => sub m))).eventually (gt_mem_nhds (by simpa))

variable {p q : V 4}

lemma Retarded.shadow (h : N.Retarded f u) (g : N.Stage) (L : ClosedLight)
    (hp : p ∈ N.region) (hs : Fits f {p}) {y : Hy (V 4)}
    (hq : q ∈ N.region) (n : Near (𝓝 q) y)
    (nc : ¬ N.caus p q) : Ev (u.uncurry y = 0) := by
  by_contra ne
  obtain ⟨a,b,l,w,_,m⟩ := g.watch (hs.mono (singleton_subset_iff.mpr hp)) ⟨q,hq,n⟩
  let K := {x | x ∈ N.R.chamber ∧ x 0 ∈ Icc a b}
  have k : Ev (∃ x ∈ tsupport f, (Lor.ofSlice N.τ.I).Causal K x y) := by
    obtain ⟨_,_,p⟩ := g.ward_wedge
    filter_upwards [ev_not.mpr ne, m, h l w, g.clear, p, g.wedge_cl_sub] with i ne m h c p sub
    obtain ⟨x,xw,t,C,r⟩ := predecessor c (p.toYard.mono (subset_univ _)) h.cd h.ic
      (subset_closure m.1) (Ioo_subset_Icc_self m.2) (fun e => ne (congrArg Prod.fst e))
    rw [h.solves _ xw t] at r
    exact ⟨x,subset_tsupport _ r,C.mono fun _ z => ⟨sub z.1,z.2⟩⟩
  obtain ⟨x,c⟩ := ev_exists.mp k
  exact nc (g.limit_light L (g.compact a b) (fun _ z => z.1)
    (hs _ (c.mono And.left)).near n (c.mono And.right))

section
omit [Cusp.Engine] [Tracks] [LifeAPI] [MoldAPI] [MoldStencilAPI]

@[expose] def glow (N : Theater e) [UIdx] (v : Script) : Script :=
  fun x => (N.real x).resid (WJ.j2 v x)

open Branching.WJ SmoothBranching.WJ in
lemma tint_resid (L : ℂ →L[ℝ] ℝ) (A : LC SymIx ℝ) {v : Signal SymIx} {x}
    (hv : ContDiffAt ℝ 2 v x) :
    tint L (A.toComplex.resid (WJ.j2 v x)) = A.resid (WJ.j2 (tint L ∘ v) x) := by
  have e i : pd i (tint L ∘ v) =ᶠ[𝓝 x] tint L ∘ pd i v :=
    (hv.eventually (by decide)).mono fun _ h =>
      pd_clm_comp _ (h.differentiableAt (by decide))
  have e2 i j : pd i (pd j (tint L ∘ v)) x = tint L (pd i (pd j v) x) :=
    (e j).pd_eq.trans (pd_clm_comp _ ((hv.pd j (m := 1) (by decide)).differentiableAt (by decide)))
  funext k
  have t v i : tint L v i = L (v i) := rfl
  simp only [LC.resid, boxJet, WJ.j2, hess, WJ.j1, grad, LC.lower, e2, (e _).eq_of_nhds]
  simp [t, LC.toComplex, LC.a, LC.b, LC.c, Matrix.mulVec, dotProduct, ← Complex.real_smul]

lemma tint_wave [UIdx] (L : ℂ →L[ℝ] ℝ) {v : Signal SymIx} {x}
    (e : N.eqn x = (N.real x).toComplex) (hv : ContDiffAt ℝ 2 v x) :
    tint L (wave N.eqn v x) = N.glow (tint L ∘ v) x := by
  rw [wave, e]
  exact tint_resid _ _ hv

lemma free_glow [UIdx] (k : N.τ.k = 0) (u : Field) :
    (N.τ.linF false u).uncurry = N.glow u.uncurry := by
  funext x
  rw [resid_free k, uncurry_j2]
  rfl

@[expose] def color : Ten ℝ × Ten ℝ →L[ℝ] Ten ℂ :=
  ink.comp (.fst ..) + Complex.I • (ink.comp (.snd ..))

lemma lit_parts (u v : Script) :
    let f := fun x => color (u x, v x)
    tint Complex.reCLM ∘ f = u ∧ tint Complex.imCLM ∘ f = v := by
  constructor <;> funext x i
  · exact show (↑(u x i) + Complex.I * (v x i)).re = u x i by simp
  · exact show (↑(u x i) + Complex.I * (v x i)).im = v x i by simp

end

omit [MoldStencilAPI] [LifeAPI] in
lemma Retarded.glow (h : N.Retarded f u) (g : N.Stage)
    (hs : Fits f N.region) {y : Hy (V 4)} (hy : Here N.region y) :
    Ev (N.glow u.uncurry y = f y) := by
  obtain ⟨a,b,l,w,_,m⟩ := g.watch hs hy
  filter_upwards [h l w,m,g.off] with i h m k
  rw [← free_glow k]
  exact h.solves _ (subset_closure m.1) (Ioo_subset_Icc_self m.2)

lemma Backstage.launch [RegAPI] [LawAPI] [StateAPI] [Cusp.EmitAPI]
    (g : N.Backstage) (L : ClosedLight) : Launch N.pitch := by
  intro n hl hk p hp f hs hf
  have hn : 2 ≤ n := le_trans (by change 2 ≤ _ + 1050; omega) hl
  have s : Fits f N.region := hs.mono (singleton_subset_iff.mpr hp)
  have r : Dual.Reg N.ω (n+40) f N.region := hf.extend hs _
  have q := r.le (hl.trans (Nat.le_add_right ..))
  obtain ⟨u,h⟩ := g.retarded (s.tinted (tint Complex.reCLM)) (q.tinted _)
  obtain ⟨v,k⟩ := g.retarded (s.tinted (tint Complex.imCLM)) (q.tinted _)
  let w : Hy (Signal SymIx) := fun x => color (u.uncurry x,v.uncurry x)
  have rw : Dual.Reg N.ω n w N.region := fun x hx =>
    ((h.reg g hl hk (s.tinted _) (r.tinted _) x hx).prodMk
      (k.reg g hl hk (s.tinted _) (r.tinted _) x hx)).map color
  refine ⟨w,rw,?_,?_⟩
  · intro x hx
    filter_upwards [((rw.le hn) x hx).cd,g.wave,h.glow g.toStage (s.tinted _) hx,
      k.glow g.toStage (s.tinted _) hx] with i c e a b
    obtain ⟨m,n⟩ := lit_parts u.uncurry v.uncurry
    rw [← m, ← tint_wave _ (e _) c] at a
    rw [← n, ← tint_wave _ (e _) c] at b
    exact funext fun i => Complex.ext (congrFun a i) (congrFun b i)
  rintro x hx ⟨y,ny,ne⟩
  by_contra nc
  obtain ⟨S,m,z⟩ := exists_set_of_near (l := 𝓝 x) (fun y => w y = 0) fun _ n => by
    filter_upwards [h.shadow g.toStage L hp (hs.tinted _) hx n nc,
      k.shadow g.toStage L hp (hs.tinted _) hx n nc] with i a b
    unfold w; rw [a,b]; exact color.map_zero
  obtain ⟨i,z,n⟩ := (z.and (ne.and (ny.mem (interior_mem_nhds.mpr m)))).exists
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (Eventually.mono (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp n.2)) z) n.1

end
end

/-!
# Rebate at red crossings

Test the price on coupons: an approximate wave for the force in question,
compact in time, that should leave no significant slot receipt after its
passage. Compare it with a launch and see that the price is cheap.

Use this for compactly supported waves in the regular region, and for
transverse crossing shards, using the unreadability of their jets at the tip.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast _root_.ContDiff

variable {e : Cal.Env} {N : Theater e}

open Life Branching.Ground SmoothBranching.Ground _root_.Cross SmoothBranching.Stab.Laser.Cross
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)
local notation "Film" => Signal SymIx

structure Coupon (N : Theater e) (a z : ℝ) (f u : Hy Film) : Prop where
  cont (x : Hy (V 4)) : Ev (ContinuousAt f x)
  win : Window u a z
  jet (x : Hy (V 4)) : JetAt N.poly (depth e.θ) 1 u x
  error (x : Hy (V 4)) : Ev (x ∈ N.wedge) → ‖f x - wave N.eqn u x‖ ≺[N.poly] 1
  post (l : List (Fin 4)) (_ : l.length ≤ Receipt.depth e.θ) :
    ∃ v : Hy (ℝ → SymIx → ℂ), Unread N.poly a z v ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → Ev (pds l u (N.tip t) = v t)

variable [Cusp.Engine] [Tracks] {T : Set ℝ} {a z : ℝ}
  {s : Hy (Song e.θ)} {f u : Hy Film}

omit [Cusp.Engine] [Tracks] in
lemma tiny_cl {B : Budget} {S : Hy (Set (V 4))} {x : Hy (V 4)} {p : Hy (V 4 → ℝ)}
    (h : ∀ x : Hy (V 4), Ev (x ∈ S) → p x ≺[B] 1)
    (hx : Ev (x ∈ closure S)) (hc : Ev (ContinuousAt p x)) :
    p x ≺[B] 1 := by
  by_cases e : Ev (p x = 0)
  · exact Negligible.zero e
  obtain ⟨y, hy⟩ : ∃ y : Hy (V 4), Ev (y ∈ S ∧ |p x| ≤ 2 * |p y|) := by
    apply (ev_exists (P := fun y => y ∈ S ∧ |p x| ≤ 2 * |p y|)).mp
    filter_upwards [hx, hc, ev_not.mpr e] with i hx hc ne
    have el : |p x| < 2 * |p x| := by linarith only [abs_pos.mpr ne]
    exact ((mem_closure_iff_frequently.mp hx).and_eventually
      ((continuousAt_const.mul hc.abs).eventually (eventually_ge_nhds el))).exists
  ugrow [hy.right, h y hy.left]

lemma Backstage.eqn_cont (g : N.Backstage) {x : Hy (V 4)} (hx : Ev (x ∈ N.R.chamber)) :
    Ev (ContinuousAt N.eqn x) := by
  have l : 2 ≤ e.θ.xt / 10 := by unfold Turf.xt; upar at g.valid.tower
  filter_upwards [hx,g.basic,g.shape,g.wave] with i hx b k e
  have s : ContinuousAt (N.τ.scene.state N.τ.u).uncurry x :=
    ((k.of_le (j := 0+1) le_top).env Ha.orthodox _).cd.continuous.continuousAt.prodMk
      ((b.smooth.of_le l).j2.at trivial).continuousAt

  have c : ContinuousAt N.real x :=
    ((Reduced.form_smoothAt (b.studio.good _ _ (g.mem_chamber.mp hx))).lin
      (z := (N.τ.scene.state N.τ.u).uncurry x)).continuousAt.comp s
  rw [funext e]
  exact complexLC.continuous.continuousAt.comp c

namespace Coupon

variable (q : N.Coupon a z f u) (g : N.Backstage) {x : Hy (V 4)}
include q g

lemma cd (x : Hy (V 4)) : Ev (ContDiffAt ℝ 2 u x) := by
  have l : 2 ≤ depth e.θ := (by omega : 2 ≤ Cusp.buffer e.θ + 1000).trans g.deep
  exact ((q.jet x).of_le (.of_forall l)).cd

lemma cl [MoldAPI] (hx : Ev (x ∈ closure N.wedge)) :
    ‖f x - wave N.eqn u x‖ ≺[N.poly] 1 := by
  apply tiny_cl (p := fun x => ‖f x - wave N.eqn u x‖) q.error hx
  have c := g.eqn_cont ((g.wedge_cl_sub.and hx).mono fun e => e.1 e.2)
  filter_upwards [q.cont x, q.cd g x, c] with i hf hu hc
  exact (hf.sub (((WJ.LC.residL _ _).continuous.continuousAt.comp hc).clm_apply
    (WJ.j2_cd (m := 0) hu (by decide)).continuousAt)).norm

variable (L : ℂ →L[ℝ] ℝ)

omit q g in
def copy (L : ℂ →L[ℝ] ℝ) (u : Film) : Field := Ground.curry (tint L ∘ u)

omit g [Cusp.Engine] [Tracks] in
lemma baseline : N.Baseline T (copy L u) := by
  unfold copy
  exact ⟨fun x _ => by simp only [uncurry_curry]; exact (q.jet x).map _⟩

omit g [Cusp.Engine] [Tracks] in
lemma gone {x : Hy (V 4)} (hx : Ev (x 0 ∉ Ioo a z)) :
    Ev ((copy L u).uncurry =ᶠ[𝓝 x] fun _ => 0) := by
  unfold copy
  simp only [uncurry_curry]
  filter_upwards [q.win.actual,hx] with i w hx
  exact (notMem_tsupport_iff_eventuallyEq.mp (fun e => hx (w e))).mono
    fun y e => by rw [Function.comp_apply, e]; exact map_zero _

variable [MoldAPI]

lemma resid (hx : Ev (x ∈ closure N.wedge)) :
    ‖tint L (f x) - (N.τ.linF false (copy L u)).uncurry x‖ ≺[N.poly] 1 := by
  have e : Ev (tint L (f x) - (N.τ.linF false (copy L u)).uncurry x =
      tint L (f x - wave N.eqn u x)) := by
    filter_upwards [g.wave, g.off, q.cd g x] with i e k c
    rw [map_sub, tint_wave L (e x) c, free_glow k, copy, uncurry_curry]
  refine Negligible.congr (e.mono (congrArg norm)) ?_
  ugrow [q.cl g hx, show Ev (‖tint L (f x - wave N.eqn u x)‖ ≤ ‖tint L‖ * ‖f x - wave N.eqn u x‖)
    from .of_forall ((tint L).le_opNorm _)]

omit g [Cusp.Engine] [Tracks] [MoldAPI] in
lemma diff_out (v : Hy Field) (hx : Ev (x 0 ∉ Ioo a z)) :
    Ev ((v - copy L u).uncurry =ᶠ[𝓝 x] v.uncurry) :=
  (q.gone L hx).mono fun h => h.mono fun _ e => sub_eq_self.mpr e

omit g [Cusp.Engine] [Tracks] [MoldAPI] in
lemma initial (v : Hy Field) :
    Ev ((v - copy L u).pair a = v.pair a) := by
  have h : Ev (∀ x, (fun r => (v-copy L u) r x) =ᶠ[𝓝 a] fun r => v r x) := by
    refine ev_forall.mpr fun x => ?_
    filter_upwards [q.diff_out L v (x := tx a x) (.of_forall (by intro; simp))] with i e
    filter_upwards [(continuous_id.tx continuous_const).continuousAt.eventually e] with r he
    simpa only [id_eq, uncurry_tx] using he
  exact h.mono fun h => Prod.ext (funext fun x => (h x).self_of_nhds)
    (funext fun x => (h x).deriv_eq)

variable [LawAPI] [LifeAPI] [LicenseStackAPI] {L : ℂ →L[ℝ] ℝ}
  (az : a < z) (w : Window (tint L ∘ f) a z)
  (h : N.Launches a z (tint L ∘ f) s)
include az w h

lemma diff (hx : Ev (x ∈ closure N.wedge)) (ht : Ev (x 0 ∈ Icc a z)) :
    TinyJet N.ω (depth e.θ - 1) (s.u - copy L u).uncurry x := by
  have b := h.work.baseline g.toStage (.Icc az)
  have c := q.baseline L (T := Icc a z)
  refine ⟨(((b.sub c).jet x ht).of_le (.of_forall (Nat.sub_le ..))).cd, ?_⟩
  obtain ⟨_, _, y⟩ := g.ward_wedge
  have deep := g.deep
  refine g.license.wave (fb := false) az (.of_forall .free)
    (y.mono fun y => y.toYard.mono (subset_univ _)) (by simp) (by omega)
    ((b.sub c).toLocal ?_) (.of_zero _ ?_) x hx ht
  · intro x hx ht
    refine Negligible.congr ?_ (q.resid g L hx)
    filter_upwards [hx, ht, g.wedge_cl_sub, h.solve g.toStage, g.off, b.cd_two g.toStage,
      c.cd_two g.toStage] with i hx ht sub e k b c
    rw [resid_sub k b c ht, e _ (sub hx) ht]; rfl
  · filter_upwards [h.dawns g.toStage w az, q.initial L s.u] with i d e
    rw [e,d.2]
    exact fun _ _ => ⟨rfl,rfl⟩

omit q g az w h [Cusp.Engine] [Tracks] [MoldAPI] [LawAPI] [LifeAPI] [LicenseStackAPI] in
lemma pds_tiny {v : Hy Script} {m : ℕ}
    (d : TinyJet N.ω m v x) (l : List (Fin 4)) (hl : l.length ≤ m) :
    ‖pds l v x‖ ≺[N.poly] 1 :=
  Negligible.of_le (.of_forall (norm_nonneg _)) (d.cd.mono fun c => norm_pds_le_jnorm c hl) d.tiny

lemma tip (l : List (Fin 4)) (hl : l.length ≤ Receipt.depth e.θ) :
    ∃ v : Hy (ℝ → Ten ℝ), Unread N.poly a z v ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc a z) →
        ‖pds l s.u.uncurry (N.tip t) - v t‖ ≺[N.poly] 1 := by
  have b := h.work.baseline g.toStage (.Icc az)
  obtain ⟨v,r,p⟩ := q.post l hl
  have deep := g.deep
  have m : l.length ≤ depth e.θ - 1 := by
    unfold Cusp.buffer at deep
    unfold Receipt.depth at hl; omega
  have n : l.length ≤ depth e.θ := by omega
  refine ⟨_, r.map (tint L), ?_⟩
  intro t ht
  have d := q.diff g az w h (g.tip_wedge.all t) ht
  refine Negligible.congr ?_ (pds_tiny d l m)
  filter_upwards [p t ht, ((b.jet (N.tip t) ht).of_le (.of_forall n)).cd,
    ((q.jet (N.tip t)).of_le (.of_forall n)).cd] with i e c k

  change _ = ‖pds l (s.u.uncurry - (copy L u).uncurry) _‖
  rw [copy, uncurry_curry, pds_sub c ((tint L).contDiff.contDiffAt.comp _ k), ← e, ← pds_clm_comp (tint L) k]
  rfl

omit q w [MoldAPI] [LifeAPI] [LicenseStackAPI] in
lemma smooth :
    Ev (s.u.Class (Cusp.buffer e.θ) (Icc a z)) :=
  (h.work.baseline g.toStage (.Icc az)).cd.mono fun b => b.of_le
    ((Nat.le_add_right ..).trans g.deep)

lemma endJet {m} (low : m ≤ depth e.θ - 1) (hx : Ev (x ∈ closure N.wedge)) (hxz : Ev (x 0 = z)) :
    TinyJet N.ω m s.u.uncurry x := by
  have d := q.diff g az w h hx (hxz.mono fun e => e.symm ▸ right_mem_Icc.mpr az.le)
  exact tiny_jet d.tiny (((tiny_view d).of_le (.of_forall low)).congr
    ((q.diff_out L s.u (hxz.mono fun e ht => ht.2.ne e)).mono fun e => e.symm))

variable [Receipt.Register] (c : Receipt.Clear N.τ.tip)
include c

lemma slot : ‖s.slots z‖ ≺[N.poly] 1 := by
  choose v r p using fun k : Receipt.Key e.θ => q.tip g az w h _ (Receipt.key_length k)
  have ur : Unread N.poly a z (fun t k => v k t) := .pi r
  have up : Unread N.poly a z (fun t => ((0,0,fun k => v k t) : Receipt.Post e.θ)) :=
    (ur.map (ContinuousLinearMap.inr ℝ (Receipt.Key e.θ → PDE.Ein.Settings) _)).map
      (ContinuousLinearMap.inr ℝ Frame.Rates _)
  refine Receipt.test (v := s.tip) g.valid az.le ?_
    (.of_exact (g.timely h.work.funded (.Icc az)).law) c up ?_ ?_
  · filter_upwards [g.basic, smooth g az h] with i b hu
    exact ⟨b.reg.toFine.mono (subset_univ _), b.reg.base.mono (subset_univ _), .mk .zero hu⟩
  · intro t ht
    refine Receipt.tiny_post ?_ (fun k => ?_) (fun k => p k t ht)
    · change ‖s.rates - 0‖ ≺[N.poly] 1
      exact Negligible.zero (h.work.rates.mono fun e => by rw [e, sub_self, norm_zero])
    · change ‖pds _ 0 _ - (0 : PDE.Ein.Settings)‖ ≺[N.poly] 1
      exact Negligible.zero (.of_forall (by intro; rw [pds_zero, sub_self, norm_zero]))
  · change ‖s.slots a‖ ≺[N.poly] 1
    exact Negligible.zero ((h.dawns g.toStage w az).mono fun e => by rw [e.1,norm_zero])

lemma hush : N.Hush (N.τ.slice z s) z := by
  have d := g.deep
  have b := q.endJet g az w h (by omega : Cusp.buffer e.θ ≤ _)
    (g.tip_wedge.all z) (.of_forall rfl)
  have faint := g.license.faint az
    (.of_tune _ (h.work.funded.tune g.basic) h.work.rates h.work.tape)
    (smooth g az h) (.of_forall (right_mem_Icc.mpr az.le)) (q.slot g az w h c) b.tiny
  apply faint.blank_iff.mpr
  intro x hx
  have e := q.endJet g az w h (by omega : 1 ≤ _) hx (.of_forall rfl)
  change ‖s.u z x‖ ≺[N.poly] 1 ∧ ‖s.u.dt z x‖ ≺[N.poly] 1
  constructor
  · refine Negligible.congr ?_ (pds_tiny e [] (by decide))
    exact .of_forall (by intro; rw [← uncurry_tx s.u z x]; rfl)
  · refine Negligible.congr ?_ (pds_tiny e [0] (by decide))
    filter_upwards [e.cd] with i cd
    have p := uncurry_derivSlice_eq (cd.differentiableAt (by decide)) 0
    rw [← uncurry_tx s.u.dt z x]
    exact congrArg norm p

end Coupon

lemma Stage.coupon_depth (g : N.Stage) : depth e.θ ≤ N.pitch.r := by
  change _ ≤ e.θ.S / 10
  unfold depth Turf.xt
  upar at g.valid.tower

section
variable [MoldAPI] [LifeAPI] [LawAPI] [StateAPI] [Take.LawMajor] [RegAPI]
  [LicenseStackAPI] [Receipt.Register]
  {ℓ : Hy (Cash e.θ)} (g : N.House ℓ) (c : Receipt.Clear N.τ.tip)
include g c

lemma House.rebate (hs : Fits f N.region) (hf : Dual.Reg N.ω N.pitch.m f N.region)
    (q : ∀ r y, r ≤ a → z ≤ y → N.Coupon r y f u) :
    Cheap N.ω (N.price ℓ) f := by
  obtain ⟨r, y, w⟩ := hs.window
  obtain ⟨m,n,mn,b,d⟩ := g.expand (min a r) (max z y)
  have w := w.widen (le_min_iff.mp b).2 (max_le_iff.mp d).2
  have q := q _ _ (le_min_iff.mp b).1 (max_le_iff.mp d).1
  refine .of_tint fun L => ?_
  obtain ⟨s,h⟩ := g.launchpad (hs.tinted (tint L)) (hf.tinted _) (g.mark_mono mn)
  exact g.pay mn.le (w.tinted _) h (q.hush g.toBackstage (g.mark_mono mn) (w.tinted _) h c)

lemma House.solves : Solves N.ω (N.price ℓ) N.eqn N.pitch.m N.region := by
  intro u s h
  obtain ⟨a,z,w⟩ := s.window
  have f := s.wave N.eqn
  have k := h.wave (g.reg.le (show e.θ.S + 1050 ≤ _ by omega))
  apply g.rebate (a := a) (z := z) (u := u) c f k
  intro r y ra zy
  refine ⟨fun x => (k.all f x).cd.mono fun c => c.continuousAt, w.widen ra zy, ?_, ?_, ?_⟩
  · exact fun x => (h.all s x).of_le (.of_forall (g.coupon_depth.trans
      (show e.θ.S / 10 ≤ e.θ.S + 1050 + 2 by omega)))
  · exact fun _ _ => Negligible.zero (.of_forall (by intro; rw [sub_self, norm_zero]))
  · intro l _
    refine ⟨_,.zero,fun t ht => ?_⟩
    obtain ⟨t₀,_,n⟩ := isCompact_Icc.exists_near ht
    exact (s.gone (fun hh => g.src_out t₀ (hh.mem (g.tip_limit n)))).mono
      fun e => e.pds_eq.trans pds_zero

end

/-! ## Transversality -/

def srcMap {m : ℕ} : ℝ × Frame.Slot m →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).prod
      (((Frame.Slot.lin_X 0).mk' _).toContinuousLinearMap.comp (.snd ℝ _ _)))

omit [Cusp.Engine] [Tracks] in
lemma kernel (c : Receipt.Clear N.τ.tip) : KernelOn a z N.tip := by
  intro t ht
  have ts := time_bound ht
  have tn : ‖t‖ ≲[.base] 1 := by ugrow [ts]
  exact ((AllJetAt.id tn).prodMk (c t ts).2.snd.fst).map srcMap

omit [Cusp.Engine] [Tracks] in
lemma src_deriv {m : ℕ} {s : ℝ → Frame.Slot m} {t}
    (hs : DifferentiableAt ℝ s t) :
    deriv (fun v => (s v).pt v) t = srcMap (1, deriv s t) :=
  (srcMap.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hs.hasDerivAt)).deriv

section
variable [Frame.ReadingAPI]

lemma Stage.deriv_near (g : N.Stage) {t} {r : Hy ℝ} (h : Near (𝓝 t) r) :
    Near (𝓝 (deriv N.src t)) (deriv N.tip r) := by
  have n := h.map_nhds (g.ok.aligned.facts.cd.continuous_deriv (by decide)).continuousAt
  have v : Near (𝓝 (deriv N.R.s t)) (deriv N.slot r) := n.trans_dist (near_zero_iff.mpr (by
    simpa only [dist_comm (deriv N.R.s _) _, dist_eq_norm] using g.closeSlots.derivative r))
  unfold src
  rw [src_deriv (g.ok.aligned.hasDerivAt t).differentiableAt]
  exact (((Near.const 1).prodMk v).map_nhds srcMap.continuous.continuousAt).congr
    (g.closeSlots.diff.mono fun h => (src_deriv (h r)).symm)

open scoped _root_.Matrix

lemma Stage.transverse (g : N.Stage) {t p}
    (ne : p ⬝ᵥ deriv N.src t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (r : Hy ℝ) (q : Hy (V 4)), Ev (dist r t < δ) → Ev (dist q p < δ) →
        1 ≲ q ⬝ᵥ deriv N.tip r := by
  obtain ⟨d,d₁,d₂⟩ := exists_between (abs_pos.mpr ne)
  obtain ⟨S,h,b⟩ := exists_set_of_near (l := 𝓝 (t,p))
    (fun y => d ≤ |y.2 ⬝ᵥ deriv N.tip y.1|)
    (fun y ny => ((ny.snd.prodMk (g.deriv_near ny.fst)).map_nhds
      ((continuous_fst.continuousAt.dotProduct continuous_snd.continuousAt).abs)).ev
        (eventually_ge_nhds d₂))
  obtain ⟨δ,k,m⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,k,fun r q hr hq => ?_⟩
  have b := ev_imp.mp (b.all (r,q)) ((hr.and hq).mono fun h =>
    m (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt h.1 h.2))
  ugrow [b,d₁]

end

open scoped _root_.Matrix

variable {P : Passage} {r : Hy ℝ} {y : Hy (V 4)}

omit [Cusp.Engine] [Tracks] in
lemma at_passage (g : P.Good) {b} (hb : b ∈ Icc 0 P.H) (hr : Near (𝓝 b) r)
    (h : P.Halo (tx r y)) : Near (𝓝 (P.x b)) y := by
  apply (hr.map_nhds (g.cont _ hb)).trans_dist
  apply near_zero_iff.mpr
  simpa only [Passage.dist, sp_tx, tx_zero, dist_comm (P.x _) _, dist_eq_norm] using h.2

structure Route (N : Theater e) (P : Passage) (l h : ℝ) : Prop where
  good : P.Good
  window (r : Hy ℝ) (y : Hy (V 4)) : P.Halo (tx r y) → Here {x | x 0 ∈ Ioo l h} y
  angle (r t : Hy ℝ) : P.Halo (tx r (N.tip t)) → 1 ≲ P.p r ⬝ᵥ deriv N.tip t

lemma Stage.route [Frame.ReadingAPI] (g : N.Stage) {t p}
    (ne : p ⬝ᵥ deriv N.src t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Passage, P.Good →
      (∀ b ∈ Icc 0 P.H, dist (P.x b) (N.src t) < δ ∧ dist (P.p b) p < δ) →
      N.Route P (t-δ) (t+δ) := by
  obtain ⟨δ,k,h⟩ := g.transverse ne
  refine ⟨δ,k,?_⟩
  intro P good m
  have pos {r : Hy ℝ} {y : Hy (V 4)} (hy : P.Halo (tx r y)) :
      Here {x | dist (x 0) t < δ} y := by
    obtain ⟨b,hb,n⟩ := isCompact_Icc.exists_near hy.1
    exact ⟨P.x b,(dist_le_pi_dist _ _ 0).trans_lt (m b hb).1,at_passage good hb n hy⟩
  refine ⟨good, fun _ _ hy => (pos hy).mono ?_, ?_⟩
  · intro x d
    show x 0 ∈ Ioo _ _
    rw [← Real.ball_eq_Ioo]
    exact d
  · intro r s hy
    obtain ⟨x,d,n⟩ := pos hy
    exact h s _ ((n.map_nhds (continuous_apply 0).continuousAt).open Metric.isOpen_ball d)
      (hy.1.mono fun e => (m r e).2)

variable {l h : ℝ}

namespace Route

variable (v : N.Route P l h)
include v

variable {b : Hy ℝ} {ξ : Hy (V 4 → ℝ)} {d : Hy Film} {w : Hy (Wavelet SymIx)}
    (k : Shard N.ω P false {N.pitch.r} N.wedge N.eqn b ξ d w)
include k

omit [Cusp.Engine] [Tracks] in
lemma err (out : ∀ y : Hy (V 4), Near (𝓝 (P.x P.H)) y → Ev (y ∉ N.wedge))
    (hy : Ev (y ∈ N.wedge)) :
    ‖-start b ξ d y - wave N.eqn (w.u P b) y‖ ≺[N.poly] 1 := by
  have a := k.error N.pitch.r rfl y hy
  refine Negligible.congr ?_ (Negligible.down (tiny_view a).val a.tiny)
  have he : P.H ∈ Icc 0 P.H := right_mem_Icc.mpr v.good.pos.le
  have ne : Ev (tx P.H y ∉ tsupport w.r) :=
    ev_not.mpr fun m => ev_not.mp (out y (at_passage v.good he (.const _)
      (k.supp _ (.of_forall he) m))) hy
  filter_upwards [k.launch, ne] with i s n
  rw [Wavelet.err, s, Wavelet.q, image_eq_zero_of_notMem_tsupport n,
    smul_zero, add_zero, crossOp, wave, neg_sub_comm]

lemma coupon [ProbeAPI] (g : N.Stage) (c : Receipt.Clear N.τ.tip)
    (out : ∀ y : Hy (V 4), Near (𝓝 (P.x P.H)) y → Ev (y ∉ N.wedge))
    (mid : Mid N.ω b) (B : Beamlet N.ω (P.x 0) (P.p 0) (start b ξ d))
    (clean : ∀ z : Hy (V 5), P.Here z → Ev (sp (N.Z (sp z)) = 0) → Clean N.ω w z)
    (a z : ℝ) (ha : a ≤ l) (hz : h ≤ z) :
    N.Coupon a z (-start b ξ d) (w.u P b) where
  cont x := ((B.reg 0 _).all B.fits x).cd.mono fun c => c.continuousAt.neg
  win := Window.widen (fun y m =>
    let ⟨_, p⟩ := k.supp_u y m
    v.window _ _ p) ha hz
  jet x := (k.jet_u _ rfl x).of_le (.of_forall (g.coupon_depth.trans (Nat.le_add_right ..)))
  error _ := v.err k out
  post j hj := by
    have high : j.length ≤ N.pitch.r + 2 := by
      have close := g.coupon_depth
      have deep := g.deep
      unfold Cusp.buffer at deep
      unfold Receipt.depth at hj; omega
    refine ⟨_, shard_unread k v.good mid (n := N.pitch.r) rfl (kernel c) ?_ j high,
      fun _ _ => .of_forall rfl⟩
    intro t _ r p
    refine ⟨?_, v.angle r t p, clean _ p.1 ?_⟩
    · obtain ⟨x,d,n⟩ := v.window _ _ p
      exact (n.map_nhds (continuous_apply 0).continuousAt).open isOpen_Ioo
        (Ioo_subset_Ioo ha hz d)
    · filter_upwards [g.slot_ok] with i s
      rw [sp_tx,Z,Frame.unchart,sp_tx]
      change (N.slot t).inv (sp (tx t ((N.slot t).X 0))) = _
      rw [sp_tx,(s t).inv_X]

end Route

variable [MoldAPI] [LifeAPI] [LawAPI] [StateAPI] [Take.LawMajor] [RegAPI]
  [LicenseStackAPI] [Receipt.Register] [Frame.ReadingAPI] [ProbeAPI]
  {ℓ : Hy (Cash e.θ)} (g : N.House ℓ) (c : Receipt.Clear N.τ.tip)
include g c

lemma House.refund : Refund N.pitch (N.price ℓ) := by
  intro t p ne
  obtain ⟨δ,k,D⟩ := g.route ne
  refine ⟨δ,k,?_⟩
  rintro P good m x out pass ⟨_,f,⟨b,q,d,mid,nq,d₁,fe⟩,ne⟩
  obtain ⟨w,s,clean⟩ := pass b q d mid nq d₁
  have B : Beamlet N.ω (P.x 0) (P.p 0) (start b (q ⬝ᵥ ·) d) :=
    ⟨_,_,_,mid,nq,d₁,.of_forall rfl⟩
  have ch := g.rebate c ?_ ?_ ((D P good m).coupon s g.toStage c out mid B clean)
  · exact ne (ch.neg.congr (fe.mono fun e => (neg_neg _).trans e.symm))
  · exact (B.fits.mono (singleton_subset_iff.mpr x)).of_subset
      (.of_forall fun i => by rwa [tsupport_neg] at i)
  · exact fun y hy => (B.reg _ _ y hy).neg

public lemma House.paid [MoldStencilAPI] [Cusp.EmitAPI] (L : ClosedLight) :
    Paid N.pitch (N.price ℓ) :=
  let s := g.trade.sound g.toStage g.ledger g.launchpad
  ⟨s, g.solves c, g.echo, quiet_of_smooth s g.trade.soft_complex, g.safe, g.launch L, g.refund c⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater
