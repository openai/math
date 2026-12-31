module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorExact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Residual transfer details for EXLow and nonlinear continuation

`Balance` exposes the results for EXLow. This file:

* The station solves the stripped local equation on solution zones;
  feedback and stress terms out of range (`quiet_zone`).
* Settings transform exactly on overlap (`Respect`).
* Value estimates, notably `jet_diff_bd`.
* Hence overlap propagation of small acceleration residuals even
  with negligible mismatch (`transfer`).

The later vacuum and continuation proofs reuse the overlap and value estimates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open ER Cyl Filter Set
open scoped Topology

variable [Epoch]

/-! ## Quiet zone -/

private theorem quiet [Cur] (hs : station.Good) {s : Side} {x : X 4} (hx : x ∈ tube 1)
    (ha : (station.frozen s).a =ᶠ[𝓝 x] (stationX s).a)
    (hf : (station.frozen s).f x = 0) :
    (stationX s).F (station.g s) x = 0 := by
  have e : (station.frozen s).F (station.g s) x = 0 := hs.bg.solved s x hx
  have hg : grad4 (station.frozen s).a x = grad4 (stationX s).a x :=
    funext fun i => pd_congr i ha
  have hl : (station.frozen s).lam x = 0 := by
    change ((station.par s).Lambda * _) * _ = 0
    rw [(par_periodic hs.bg s).Lambda, zero_mul, zero_mul]
  rw [Frozen.F, hg, ha.self_of_nhds, hl, hf] at e
  exact e

public theorem aux_periodic (r : Reference) : Ev (∀ s, Periodic (stationX s).a Δ) := by
  evt [r.moving, r.moving_period] with hs e
  rw [←e]
  exact fun s x => congrFun (par_periodic hs.bg s).base_a x

private theorem inner_quiet [Cur] (hs : station.Good) (e : station.L = Δ)
    {A C : ℝ} (r : RimAt A) (mk : MarkerPointX C)
    {x : X 4} (hx : x ∈ zoneX .inner 0.25 0.01) :
    (stationX .inner).F (station.g .inner) x = 0 := by
  let D := {y : X 4 | y ∈ tube 1 ∧ 0.15 < startX .inner y}
  have hx1 := (show (0.15:ℝ) < 0.25 by norm_num).trans_le hx.2.1
  have hxD : D ∈ 𝓝 x :=
    Filter.inter_mem (zone_inside mk (by norm_num) le_rfl hx)
      ((mk.start_reg .inner x trivial).continuousAt.eventually (lt_mem_nhds hx1))
  -- D lies past room, even modulo repetition.
  have off (y : X 4) (hy : y ∈ D) (n : ℤ) :
      y + X.cons (n * station.L) 0 ∉ room 0 station.L (station.H .inner) := by
    let z := y + X.cons (n * station.L) 0
    intro hin
    have hg := (r.work 0.1 ⟨le_rfl, by norm_num⟩).inside z hin.2.1.le
    have hA := r.one_le
    have hz : z ∈ work 0.1 :=
      interior_subset (hg (Metric.mem_closedBall_self (by price only [hA, r.delta])))
    have hs : 0.15 < startX .inner z := by
      unfold z
      rw [e, (mk.start .inner).time.int_mul n y]
      exact hy.2
    rw [mk.start_annulus, lt_div_iff₀ r.delta] at hs
    price only [hs, hz.2, r.delta]
  have setup := hs.bg.setup.inner
  obtain ⟨_, _, hw⟩ := setup.channels
  have hl : COn 1 (station.par .inner).ell D :=
    fun y hy => ((hs.smooth _).ell y hy.1).lower le_add_self
  have bare := hw.repeated_bare setup.scale 0 station.L off hl
    (by rw [setup.f]; exact fun _ _ => rfl) (station.g .inner)
  refine quiet hs hx.1 ?_ (bare.f x (mem_of_mem_nhds hxD))
  filter_upwards [hxD] with y hy
  exact bare.a y hy

/-- Joint support of external forcing and cap actuators. -/
private def voice (p : Settings) :=
  tsupport p.f ∪ ⋃ χ ∈ p.cap, tsupport χ.act

private theorem mute (r : Reference) (m : MarkersX) :
    ∃ d : ℝ, 0 < d ∧ Ev (∀ y ∈ Cyl.slab (Icc 0 Δ), postX .outer y < d →
      y ∉ voice (station.par .outer)) := by
  let S := Cyl.slab (Icc 0 Δ) ∩ voice (flatStation.par .outer)
  have hc : IsCompact S := (slab_compact isCompact_Icc).inter_right
    ((isClosed_tsupport _).union
      ((List.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_tsupport _))
  have hp := r.flat.bg.setup.cap
  obtain ⟨_, _, hw⟩ := hp.channels
  obtain ⟨d, hd, h⟩ := tail_post r m hc (fun _ hx => hx.1.1) (by
    intro x hx
    rcases hx.2 with hg | hg
    · exact hp.supported hg
    · obtain ⟨χ, hχ, hx⟩ := mem_iUnion₂.mp hg
      exact ((hw.cap _ hχ).actSupp hx).2)
  refine ⟨d, hd, ?_⟩
  evt [h, r.cv.par] with h e
  rw [e]
  exact fun y hy hlt hv => hlt.not_ge (h y ⟨hy, hv⟩)

private theorem outer_quiet [Cur] (hs : station.Good) (e : station.L = Δ) (pos : 0 < Δ)
    {C d : ℝ} (mk : MarkerPointX C)
    (off : ∀ y ∈ Cyl.slab (Icc 0 Δ), postX .outer y < d →
      y ∉ voice (station.par .outer))
    {x : X 4} (hx : x ∈ tube 1) (hp : postX .outer x < d) :
    (stationX .outer).F (station.g .outer) x = 0 := by
  have cap := hs.bg.setup.cap
  let p := station.par .outer
  let y := x + X.cons (-shiftBlock 0 station.L x) 0
  have hy : y ∈ Cyl.slab (Icc 0 Δ) := by
    constructor
    · exact tube_time.mpr hx
    · dsimp only [y]
      rw [e, Pi.add_apply, X.cons_zero, ←sub_eq_add_neg]
      exact Ico_subset_Icc_self (by simpa using shiftBlock_back 0 x pos)
  let n : ℤ := -⌊(x 0 - 0)/station.L⌋
  have he : y = x + X.cons (n * station.L) 0 := by simp [n, y, shiftBlock]
  have ho := off y hy (by rw [he, e, (mk.post .outer).time.int_mul n x]; exact hp)
  have hf : p.f x = 0 := by
    have hper : Periodic p.f station.L := fun _ => congrFun cap.periodic.f _
    rw [← hper.int_mul n x, ← he]
    exact image_eq_zero_of_notMem_tsupport (fun h => ho (.inl h))
  let g := station.g .outer
  have hz : responseRep 0 station.L p.cap g x = 0 :=
    (response_zero_near (x := y) _ (fun χ hχ hg =>
      ho (.inr (mem_iUnion₂.mpr ⟨χ, hχ, hg⟩)))).eq_of_nhds
  refine quiet hs hx (EventuallyEq.of_eq (cap.freeze_a _)) ?_
  change p.f x + responseRep 0 station.L p.cap g x -
    responseRep 0 station.L p.constraint ((station.law .outer).C g) x = 0
  rw [hf, hz, show p.constraint = [] from cap.constraint]
  simp [responseRep, response_nil, shift]

/-- The station residual vanishes exactly in solution zones. -/
public theorem quiet_zone (r : Reference) (ri : Rims) (m : MarkersX)
    (b : ℋ ℝ) (hb : Cv b 0) :
    Ev (∀ s, ∀ x ∈ zoneX s 0.25 b, (stationX s).F (station.g s) x = 0) := by
  obtain ⟨d, hd, h⟩ := mute r m
  obtain ⟨_, _, mk⟩ := m.point
  obtain ⟨_, rim⟩ := ri.point
  have h₁ : Ev (b < d) := hb.eventually (gt_mem_nhds hd)
  have h₂ : Ev (b ≤ 0.01) := hb.eventually (ge_mem_nhds (by norm_num))
  evt [r.moving, r.moving_period, h, mk, rim, h₁, h₂] with hs e off mk rim h₁ h₂
  intro s x hx
  cases s
  · exact inner_quiet hs e rim mk ⟨hx.1, hx.2.1, hx.2.2.trans h₂⟩
  · exact outer_quiet hs e r.pos mk off hx.1 (hx.2.2.trans_lt h₁)

/-! ## Settings covariance -/

public section
omit [Epoch]

/-- Exact local settings covariance on the overlap.
We do not require the coordinates of any actual metric to match exactly. -/
structure Respect (S : Side → Frozen) : Prop where
  reg (s) : COn 1 (S s).a over
  aux (s) : EqOn (S s).a (pullAux (cross s) (S s.other).a) over
  lam (s) : EqOn (S s).lam ((S s.other).lam ∘ cross s) over
  f (s) : EqOn (S s).f (pullTen (cross s) (S s.other).f) over

namespace Respect

variable {S : Side → Frozen}

theorem bare {p : Side → Settings} (hc : Compatible (p .inner) (p .outer))
    {l : Side → ScalF} {Λ : ℝ} (hb : ∀ s, (S s).Bare (p s) over (l s) Λ)
    (hr : ∀ s, COn 1 (S s).a over)
    (hl : ∀ s, EqOn (l s) (l s.other ∘ cross s) over) :
    Respect S := by
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro s x hx
    have hv := cross_over (s := s) hx
    have ha : COn 1 (l s.other ∘ cross s) over :=
      fun _ hy => ((hb _).reg _ (cross_over hy)).chain (cross_cAt (over_rad hy).1)
    have hcn : (p s).conn x = pullConn (cross s) (p s.other).conn x := by
      cases s
      · exact hc.conn_inner hx
      · exact hc.conn x hx
    have ht : (p s).T x = pullVec (cross s) (p s.other).T x := by
      cases s
      · exact hc.T_inner hx
      · exact hc.T x hx
    have hbb : (p s).b x = pullCov (cross s) (p s.other).b x := by
      cases s
      · exact hc.b_inner hx
      · exact hc.b x hx
    -- as in Frozen.Bare.corresponds
    rw [(hb s).a x hx, grad4_eqOn over_thick (hb s).reg ha (hl s) hx,
      pull_cov_grad ((cross_cAt (over_rad hx).1).diff1) ((hb _).reg _ hv).diff1,
      hcn, ht, hbb]
    unfold pullAux pullCov pullConn pullVec
    simp only [Function.comp_apply, (hb s.other).a _ hv]
    rfl
  · intro s x hx
    rw [(hb s).lam x hx, Function.comp_apply,
      (hb _).lam _ (cross_over hx), hl s hx]
    rfl
  · intro s x hx
    rw [(hb s).f x hx, pullTen_eq, (hb _).f _ (cross_over hx), map_zero]

private theorem data (h : Respect S) (s : Side) :
    EqOn (S s).data (pullFrozen (cross s) (S s.other)).data over := by
  have hai : COn 1 (pullAux (cross s) (S s.other).a) over :=
    fun _ hx => cAt_pullAux (cross_cAt (over_rad hx).1) (cross_det (over_rad hx))
      (h.reg _ _ (cross_over hx))
  intro x hx
  unfold Frozen.data
  rw [grad4_eqOn over_thick (h.reg s) hai (h.aux s) hx,
    h.aux s hx, h.lam s hx, h.f s hx]
  rfl

theorem reduce (h : Respect S) (s : Side) {g : TenF} {x : X 4} (hx : x ∈ over)
    (hg : CAt 2 g (cross s x)) (ht : Temporal (tensor g (cross s x))) :
    (S s).reduce (pullTen (cross s) g) x =
      pullTen (cross s) ((S s.other).reduce g) x := by
  have he : (S s).input (pullTen (cross s) g) x =
      (pullFrozen (cross s) (S s.other)).input (pullTen (cross s) g) x := by
    unfold Frozen.input
    rw [h.data s hx]
  rw [← reduce_pull (cross_cAt (over_rad hx).1) (cross_det (over_rad hx)) hg ht.isMetric.det
    (h.reg _ _ (cross_over hx)), Frozen.reduce, he]
  rfl

end Respect

end

public theorem station_covariant [Cur] (hs : station.Good) : Respect stationX := by
  have hb (s : Side) : (stationX s).Bare (station.par s) over (ell s) 0 := by
    rw [← hs.bg.setup.ell s]
    exact ⟨fun x hx => ((hs.smooth _).ell _ hx.2).lower le_add_self,
      fun _ _ => rfl, fun _ _ => (zero_mul _).symm, fun _ _ => rfl⟩
  refine Respect.bare hs.bg.setup.compatible hb ?_ ?_
  · exact fun s _ hx => ((hs.smooth s).cOn_a _ hx.2).lower le_top
  · exact fun s _ hx => (ell_good 1 Δ).agree_side s hx

/-! ## Transfer estimates -/

public section
omit [Epoch]

variable {S : Scale} {c : ℝ} {x : ℋ (X 4)}

theorem bd_unpack {v : ℋ (Ten ℝ)} : S.Bd c (show Mat 4 from unpack v) ↔ S.Bd c v := by
  simp only [Scale.Bd, norm_unpack]

/-- The chart change is tame on overlap, uniformly even as time is unbounded. -/
theorem cross_sym (s : Side) (hx : Ev (x ∈ over)) (k : ℕ∞) :
    ordinary.Drift k (cross s) x (fun _ => 1) 1 ∧
    ordinary.Sym k (jac (cross s)) x (fun _ => 1) 1 := by
  let t : ℋ ℝ := -x 0
  have h : Ev (x + X.cons t 0 ∈ Cyl.slab (Icc 0 1) ∩ over) := by
    evt [hx]
    have hy : x + X.cons t 0 ∈ over := by
      rw [over_mem, rad_time]
      exact over_mem.mp hx
    exact ⟨⟨over_subset hy, by simp [t]⟩, hy⟩
  obtain ⟨y, hy, c⟩ := exists_cv_mem ((slab_compact isCompact_Icc).inter_right over_closed) h
  have d : ordinary.Drift ⊤ (cross s) x (fun _ => 1) 1 := by
    have v := (CvJet.fixed (cross_cAt (k := ⊤) (s := s) (over_rad hy.2).1) c).sym.translate
    simpa only [cross_tick, add_sub_cancel_right] using v.drift.sub (.const (X.cons (-t) 0))
  refine ⟨d.lower le_top, .pi fun i => .pi fun j => ?_⟩
  simpa only [one_mul] using! (d.pd (l := k) j le_top).apply i

theorem jac_cross_bd (S : Scale) (s : Side) (hx : Ev (x ∈ over)) :
    S.Bd 0 (jac (cross s) x) := by
  obtain ⟨_, cv⟩ := (cross_sym s hx 0).2.val.exists_cv
  exact Scale.Bd.of_tendsto cv

private theorem pull_cross_bd (s : Side) (hx : Ev (x ∈ over)) {g : ℋ TenF}
    (hg : S.Bd c (g (cross s x))) :
    S.Bd c (pullTen (cross s) g x) := by
  apply bd_unpack.mp
  simp only [pullTen_eq, unpack_pullSym]
  simpa using (bd_unpack.mpr hg).pull (jac_cross_bd S s hx)

/-- Compact temporal value control at a probe. -/
@[expose] def Health (g : ℋ (Ten ℝ)) : Prop := ∃ a, Cv g a ∧ Temporal (unpack a)

theorem Health.temporal {g : ℋ (Ten ℝ)} (h : Health g) : Ev (Temporal (unpack g)) :=
  let ⟨_, cv, ht⟩ := h
  cv.eventually (temporal_eventually ht)

theorem Health.advance {g g' : ℋ (Ten ℝ)} (h : Health g) (hc : Cv (g'-g) 0) :
    Health g' := by
  obtain ⟨a, cv, ht⟩ := h
  exact ⟨a, by simpa using hc.add cv, ht⟩

private theorem Health.F_bd {s : ℋ Frozen} {g : ℋ TenF} (h : Health (g x)) :
    S.Bd c (s.F g x) ↔ S.Bd c (s.reduce g x) := by
  have hn : Ev (normalizer (g x) ≠ 0) := by
    evt [h.temporal] with ht
    exact normalizer_ne_zero ht
  obtain ⟨a, cv, ht⟩ := h
  have hne := normalizer_ne_zero ht
  have hncv := cv.post (normalizer_cAt ht.isMetric.det
    (by simpa only [normalizer, ne_eq, inv_eq_zero] using hne)).continuousAt
  simp only [Frozen.F_eq_reduce]
  constructor
  · intro hb
    have hsm := (Scale.Bd.of_tendsto (hncv.inv₀ hne)).smul hb
    rw [zero_add] at hsm
    exact hsm.congr (by evt [hn]; exact inv_smul_smul₀ hn _)
  · intro hb
    simpa using (Scale.Bd.of_tendsto hncv).smul hb

section
open scoped Dominance
open ER.Inp
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Inp ℝ → F} {u v : ℋ (Inp ℝ)} {b a : ℝ} {n : ℕ}

private theorem cv_settle (ha : a < 0) (hd : S.Bd a (v-u)) :
    Cv (v.g - u.g) 0 := by
  have hc := (hd.cv_of_neg ha).post JetEst.metricCLM.continuous.continuousAt
  rw [map_zero] at hc
  exact hc

-- Value specializations as in BandTaylor, with explicit cost.

private theorem probe (hb : 0 ≤ b) (hu : S.Bd b u) (ht : Health u.g) :
    JetSym S.g 0 (fun _ : X 4 => u) 0 1 (S.val ^ b) := by
  refine ⟨by dominance only [hb], .const hu.dom, .const ?_, ht⟩
  obtain ⟨_, cv, _⟩ := ht
  exact cv.dom.of_ordinary

/-- Jet gap estimate for maps of controlled degree. -/
theorem jet_diff_bd (h : TaylorCost (X 4) f n)
    (hb : 0 ≤ b) (ha : a < 0)
    (hu : S.Bd b u) (ht : Health u.g) (hd : S.Bd a (v-u)) :
    S.Bd (a + n*b) (f v - f u) := by
  have cv := cv_settle ha hd
  have hv : S.Bd b v := by simpa using (hd.mono (ha.le.trans hb)).add hu
  have := (h.diff (probe hb hu ht) (probe hb hv (ht.advance cv)) cv (.const hd.dom)).val
  dominance only [this]

end

theorem localF_eq (s : Frozen) (g : TenF) (y : X 4) :
    Inp.localF (s.input g y) = s.F g y := rfl

theorem input_g (s : Frozen) (g : TenF) (y : X 4) :
    (s.input g y).g = g y := rfl

/-- Transfer the opposite equation at a point. Settings are covariant;
the metric jets need only match to some high accuracy. A small error
against the opposing pulled field thus costs a fixed degree in the jet size.
No cost on the residual itself as long as metric values stay compact. -/
private theorem convey {p : ℋ (Side → Frozen)} {g h : ℋ TenF} {a b : ℝ} {n : ℕ}
    (cost : Inp.TaylorCost (X 4) Inp.localF n)
    (hb : 0 ≤ b) (ha : a < 0) (price_le : a + n*b ≤ c)
    (hr : Ev (Respect p)) (hx : Ev (x ∈ over)) (s : Side)
    (hg : Health (g x))
    (hh : Health (h (cross s x))) (hreg : Ev (CAt 2 h (cross s x)))
    (hu : S.Bd b ((p s).input g x))
    (hd : S.Bd a ((p s).input (pullTen (cross s) h) x - (p s).input g x))
    (hF : S.Bd c ((p s.other).F h (cross s x))) :
    S.Bd c ((p s).F g x) := by
  have hp : Health (pullTen (cross s) h x) :=
    hg.advance (by simpa only [input_g] using cv_settle ha hd)
  have hf : S.Bd c ((p s).F (pullTen (cross s) h) x) := by
    apply hp.F_bd.mpr
    apply (pull_cross_bd s hx (hh.F_bd.mp hF)).congr
    evt [hr, hx, hreg, hh.temporal] with hr hx hreg ht
    exact (hr.reduce s hx hreg ht).symm
  have hj : S.Bd c ((p s).F (pullTen (cross s) h) x - (p s).F g x) := by
    simpa only [localF_eq] using (jet_diff_bd cost hb ha hu hg hd).mono price_le
  simpa using hf.sub hj

theorem input_gap {V : View S (X 4)} {a : ℝ} {n : ℕ}
    {p q : ℋ Frozen} {h g : ℋ TenF}
    (hg : ∀ y : ℋ (X 4), V.has y → Ev (CAt 2 g y))
    (hd : V.Low (n+2) a (h - g))
    (hp : V.Low n a (q.data - p.data)) :
    V.Low n a (q.input h - p.input g) := by
  refine (hd.withData hp).germ fun y hy => ?_
  have hr := (hd.lower (show 2 ≤ _ by omega)).uc y hy 2 le_rfl
  evt [hg y hy, hr] with hg hr
  have hh : CAt 2 h y := sub_add_cancel h g ▸ hr.add hg
  exact withData_sub hh hg q.data p.data

end

/-! ## Specialize transfer to station settings -/

private theorem aux_low (r : Reference) (s : Side) (S : Scale) (k : ℕ) :
    (View.of S (tube 1)).Low k 0 (stationX s).a := by
  obtain ⟨A, h⟩ := jetsCv_bd r.pos (k := k) (aux_cv r s _) ((aux_periodic r).mono fun h => h s)
  exact low_of_jets (S.const_bd A) h

private theorem data_low (r : Reference) (s : Side) (S : Scale) (k : ℕ) :
    (View.of S (tube 1)).Low k 0 (stationX s).data :=
  View.Low.data (aux_low r s S _) .zero .zero

public theorem station_health (r : Reference) (s : Side) {x : ℋ (X 4)}
    (hx : Ev (x ∈ tube 1)) :
    Health (station.g s x) := by
  obtain ⟨y, hy, hj⟩ := wrap_jet r.pos (station_jets r s le_rfl) (station_per r s) hx
  exact ⟨_, hj.val, ((r.side s).good y hy.1).temporal⟩

/-- Residual smallness transfers through negligible overlap mismatch. -/
public theorem transfer (r : Reference)
    (g : ℋ (Side → TenF)) (s : Side) (x : ℋ (X 4)) (c : ℝ)
    (hb : ∀ t, (View.all H _).Band 0 5 0 (g t))
    (hn : (View.of H over).Null (g s - pullTen (cross s) (g s.other)))
    (hx : Ev (x ∈ over))
    (hg : H.Bd (-0.02) (g s x - station.g s x))
    (hh : H.Bd (-0.02) (g s.other (cross s x) - station.g s.other (cross s x)))
    (hf : H.Bd c ((stationX s.other).F (g s.other) (cross s x))) :
    H.Bd c ((stationX s).F (g s) x) := by
  obtain ⟨n, cost⟩ := Inp.vreg_localF.taylor (X 4)
  let a := min (-1) (c - n*10)
  have ha : a < 0 := (min_le_left ..).trans_lt (by norm_num)
  have hx1 : Ev (x ∈ tube 1) := by evt [hx]; exact hx.2
  have hx2 : Ev (cross s x ∈ tube 1) := by evt [hx]; exact (cross_over hx).2
  have hreg (t) (y : ℋ (X 4)) : Ev (CAt 2 (g t) y) :=
    (hb t 2).uc y trivial 2 le_rfl
  refine convey (b := 10) cost (by norm_num) ha ((le_sub_iff_add_le).mp (min_le_right ..))
    (r.moving.mono fun h => station_covariant h) hx s
    ((station_health r s hx1).advance (hg.cv_of_neg (by norm_num)))
    ((station_health r s.other hx2).advance (hh.cv_of_neg (by norm_num)))
    (hreg _ _) ?_ ?_ hf
  · have hl : (View.of H (tube 1)).Low 2 10 (g s) :=
      (hb s 2).weaken (fun _ _ => ⟨trivial, .refl⟩) le_rfl (by norm_num)
    have hi := hl.input (n := 0) ((data_low r s H 0).grow (by norm_num))
    exact hi.bd.of_val x hx1
  · have hd := (hn 2 a).neg
    simp only [Pi.sub_apply, neg_sub] at hd
    exact (input_gap (n := 0) (q := stationX s) (p := stationX s)
      (fun _ _ => hreg s _) hd (by simp only [sub_self]; exact .zero)).bd.of_val x hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
