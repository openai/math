module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Seal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.CoreAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondETile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsAir -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Outer conclusion

From `Sealed` (in Seal) to `ReadyX` (in Fourth.Exterior.Pad) used for
exterior continuation.

* Tile channels from block length Δ to batch length T (`tiled`);
  the repeated law is unchanged on **all** inputs. Use the
  Second.E.Tile API, also tiling scale channels.
* Primitive log scale (`launch`): the gradient feedback is periodic,
  primitive affine-periodic. Need exact agreement with the
  single-batch feedback prescription used e.g. for Stow.
* Extension compatibility: after extending the metric from
  `work 20`, repeated feedback freezes to the **same** coefficients
  (sensors read inside); those coefficients give local reduction
  outside the actuator patch. The extension term in `PadFacts`
  lets downstream arguments sew solutions there.
* Estimate log slope and solution, both with many powers and
  derivatives to spare.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price

-- begin internal

namespace Outer
open scoped Accelerate
open Cyl Cyl.Stow ER Set Filter Topology

/-! ### Tiling including scale channels -/

variable [Epoch]

section
open StableAttractors.Extensions

variable [Cur]

def tiled := settings.tile Δ B.toNat

def launch (g : TenF) : PadX where
  g := g
  p := tiled
  sharp := primitive g
  rate := -primitive g T / T

theorem span_tiles : (B.toNat : ℝ)*Δ = T := by
  unfold T mark
  congr 1
  exact_mod_cast Int.toNat_of_nonneg B_pos.le

theorem tiles_pos : 0 < B.toNat := by
  have := B_pos
  omega

def window := interior (work 20) ∩ {x | x 0 ∈ Ioo 0 T}

theorem tiled_time : ∀ c ∈ tiled.scale, TimeOnly c.act := by
  refine on_tiles (fun i _ c m x y e => ?_)
  obtain rfl : c = scaleCh := List.mem_singleton.mp m
  simp only [scaleCh, Channel.delayBy, shift, tick_time, e]

variable [hs : Laws] {g : TenF}
include hs

theorem tiled_periodic : tiled.Periodic T := by
  rw [←span_tiles]
  exact hs.periodic.tile B.toNat

theorem tiled_reg : tiled.RegBase ⊤ (tube 1) :=
  hs.reg.tile

theorem tiled_law : tiled.repeated 0 T = law := by
  obtain ⟨_, _, a⟩ := hs.seamed
  rw [←span_tiles]
  exact a.repeated_tile tiles_pos

theorem tiled_seamed (sub : readPatch ⊆ interior (work 20)) :
    ∃ d > 0, tiled.Seamed ⊤ window d 0 T := by
  obtain ⟨d, p, a⟩ := hs.seamed
  rw [←span_tiles]
  refine ⟨d, p, a.tile tiles_pos ?_ ?_⟩
  · intro i hi x hx
    constructor
    · apply sub
      apply hs.subset
      refine ⟨i, _, hx, ?_⟩
      rw [Int.cast_natCast, add_assoc, ←X.cons_add]
      simp
    · simpa only [mem_ofPred_eq, span_tiles, zero_add] using slot_open Δ_pos hi (a.window _ hx)
  · rw [zero_add, span_tiles]
    exact fun _ m => m.2

/-! ### Scale and shift -/

theorem freeze_slope (g : TenF) (x) :
    Raw.z ((law.freeze g).a x) 0 = slopeOf g (x 0) := by
  rw [hs.freeze_z, X.cons_zero]
  rfl

theorem tiled_zero_ell (st : station.Good) (x : X 4) (e : x 0 = 0) :
    tiled.ell x = 0 := by
  obtain ⟨_, _, h⟩ := hs.seamed
  obtain ⟨δ, p, z, _⟩ := h.ends scaleCh (List.mem_singleton.mpr rfl)
  have a : scaleNegStep (x 0) = 0 := z x (by rw [e]; exact le_add_of_nonneg_right p.le)
  rw [e] at a
  change (station.par .inner).ell x + scaleBias _ (x 0) = 0
  simp [st.bg.setup.ell, ell, scaleBias, e, mark, a]

variable {d : ℝ}

theorem tiled_zero (st : station.Good) (h : tiled.Seamed ⊤ window d 0 T)
    (g' : TenF) (x : X 4) (e : x 0 = 0) :
    tiled.actual g' x = 0 := by
  rw [Settings.actual, Pi.add_apply, tiled_zero_ell st x e, zero_add, response_sum,
    Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨δ, p, z, _⟩ := h.ends _ (List.get_mem _ i)
  rw [Pi.smul_apply, z x (by rw [e]; exact le_add_of_nonneg_right p.le), smul_zero]

/-- Identify effective single-batch slope with repeated-law auxiliary
entry. Use compatibility on the closed interval, seam included. -/
theorem tiled_pd (h : tiled.Seamed ⊤ window d 0 T)
    {g' : TenF} (eq : law.freeze g' = law.freeze g)
    (x : X 4) (m : x ∈ tube 1) (t : x 0 ∈ Icc 0 T) :
    pd 0 (tiled.actual g') x = slopeOf g (x 0) := by
  have l := h.start tiled_periodic.Lambda
  rw [zero_add, tiled_law] at l
  have a := ((l.freeze (g := g') (Match.refl _)).a.at0 t).self_of_nhds
  rw [← freeze_slope, ← eq, a, h.channels.a_formula _ ((tiled_reg.ell _ m).lower le_top)]
  rfl

omit hs in
theorem launch_log (g : TenF) : (launch g).log .inner = potential g := by
  funext x
  unfold PadX.log
  rw [ell, neg_neg]
  rfl

theorem log_eq (st : station.Good) (h : tiled.Seamed ⊤ window d 0 T)
    {g' : TenF} (eq : law.freeze g' = law.freeze g) :
    EqOn ((launch g).log .inner) (tiled.actual g') (tube 1 ∩ {x | x 0 ∈ Icc 0 T}) := by
  rintro x ⟨m, a, b⟩
  have der (t) (mt : t ∈ uIcc 0 (x 0)) :
      HasDerivAt (fun u => tiled.actual g' (X.cons u x.tail)) (slopeOf g t) t := by
    have mem : X.cons t x.tail ∈ tube 1 := by
      change len _ ≤ _
      rw [X.tail_cons]
      exact m
    rw [uIcc_of_le a] at mt
    have d := tiled_pd h eq _ mem (by rw [X.cons_zero]; exact ⟨mt.1, mt.2.trans b⟩)
    rw [X.cons_zero] at d
    rw [← d]
    exact ((h.channels.actual_cAt _ (tiled_reg.ell _ mem)).differentiableAt
      (by decide)).along_time
  rw [launch_log, potential, primitive, intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((slope_cd g).continuous.intervalIntegrable ..), X.cons_tail, tiled_zero st h _ _ (X.cons_zero ..),
    sub_zero]

theorem slope_periodic (per : Periodic g T) :
    Function.Periodic (slopeOf g) T := by
  have l := batch_link 1
  rw [Int.cast_one, one_mul] at l
  have a := (l.freeze (Match.of_eq (funext per))).a.shift_eq
  intro t
  have p := congrArg (fun v => Raw.z v 0) (congrFun a (X.cons t 0))
  simpa only [shift, freeze_slope, tick_time, X.cons_zero] using p

theorem sharp_shift (per : Periodic g T) (t : ℝ) :
    primitive g (t+T) = primitive g t - (launch g).rate * T := by
  change primitive g _ = _ - (-primitive g T / T)*T
  rw [div_mul_cancel₀ _ T_pos.ne', sub_neg_eq_add]
  unfold primitive
  rw [(slope_periodic per).intervalIntegral_add_eq_add _ _
    (slope_cd g).continuous.intervalIntegrable, zero_add]

omit hs in
theorem rate_pos (neg : ∀ t, deriv (primitive g) t < 0) :
    0 < (launch g).rate := by
  refine div_pos (neg_pos.mpr ?_) T_pos
  simpa [primitive] using strictAnti_of_deriv_neg neg T_pos

/-! ### Local reduction off the actuators -/

theorem off_aux {x} (zero : gaugeMap g x = 0) :
    (law.freeze g).a x = ((launch g).par .inner).base.a x := by
  funext i
  cases i
  case z j =>
    change Raw.z ((law.freeze g).a x) j = grad4 ((launch g).log .inner) x j
    rw [launch_log, ← potential_grad]
    rfl
  all_goals
    simp only [hs.freeze_a, Pi.add_apply, zero, add_zero]
    exact add_zero _

/-- Frozen coefficients away from the patch. Here the local base
uses the primitive log `potential g`, not `tiled.ell`. -/
theorem collar (g : TenF) :
    FrozenLink readPatchᶜ 0 (law.freeze g) ((launch g).par .inner).base where
  a := Match.at0_iff.mpr fun _ m =>
    (notMem_tsupport_iff_eventuallyEq.mp (fun i => m (hs.gaugeMap_off g i))).mono fun _ z => off_aux z
  lam := Match.at0_iff.mpr fun _ _ => Eventually.of_forall (fun x => by
    rw [hs.freeze_lam]
    exact (zero_mul _).symm)
  f := Match.at0_iff.mpr fun _ m =>
    (notMem_tsupport_iff_eventuallyEq.mp (fun i => m (hs.ic_off (law.C g) i))).mono fun y z => by
      rw [hs.freeze_f, Pi.neg_apply, z, Pi.zero_apply, neg_zero]
      rfl

/-- Needed auxiliary precision. -/
def AirClose (g : TenF) :=
  ∀ x ∈ work 20, ‖(law.freeze g).a x - Region.interior.aux x‖ ≤ H.val ^ (-(keepX : ℝ))

def Outside :=
  ∀ x, 2 ≤ startX .inner x → x ∈ readPatchᶜ

theorem facts (st : station.Good) (sub : readPatch ⊆ interior (work 20)) (out : Outside)
    (neg : ∀ t, deriv (primitive g) t < 0) (air : AirClose g)
    (per : Periodic g T) (solve : Solves g) (work_ok : Working tiled g (work 20) T J) :
    PadFacts (launch g) := by
  obtain ⟨d, p, h⟩ := tiled_seamed sub
  refine {
    periodic := tiled_periodic
    cap := ?_
    f := hs.f
    reg := tiled_reg
    channels := ⟨d, p, h.channels⟩
    ends := by simpa only [zero_add] using! h.ends
    time := tiled_time
    compat := { st.bg.setup.compatible with }
    sharp_reg := fun _ _ => (primitive_cd g).contDiffAt
    sharp_shift := sharp_shift per
    rate_pos := rate_pos neg
    per := per
    working := work_ok
    collar := ?_
    extend := ?_
  }
  · change tileChannels settings.cap _ _ = _
    rw [hs.cap, tileChannels_nil]
  · intro x m le
    exact (((collar g).F (Match.refl g)).at0 (out x le)).self_of_nhds.symm.trans (solve m)
  · intro g' _ _ e
    have m : Match (interior (work 20)) 0 g' g :=
      Match.at0_iff.mpr (fun _ hx => e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))
    have eq := hs.freeze_congr (fun _ i => m.at0 (sub i))
    rw [show (launch g).law = law from tiled_law]
    simp only [Law.F, eq]
    refine ⟨log_eq st h eq, fun _ i => ?_, fun x _ le => ?_, fun _ i => air _ (interior_subset i)⟩
    · exact ((((FrozenLink.refl _).F m).at0 i).self_of_nhds).trans (solve (interior_subset i))
    · exact ⟨(((collar g).F (Match.refl g')).at0 (out x le)).self_of_nhds,
        ((collar g).a.at0 (out x le)).self_of_nhds⟩

theorem launch_works {n : ℕ} (le : 100*J ≤ n) (reg : COn (2*n : ℕ) g (work 20))
    (zero : EqOn (law.C g) 0 (work 20)) (decay : observed g n) :
    Working tiled g (work 20) T J := by
  refine ⟨n, le, reg, ?_, ?_⟩
  · rw [tiled_law]; exact fun _ i => zero i
  · unfold ObsDecay
    rw [tiled_law]
    exact fun h r ker x m _ => decay h r ker x m

end

/-! ### Launch estimates -/

theorem low_X {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℋ (Set (X 4))} {f : ℋ (Field E)}
    (h : (View.of K D).Low lowX (a * -(lowX : ℝ)) f) :
    (View.of H D).Low lowX (-(lowX : ℝ)) f := by
  intro x hx
  change H.g.Sym _ _ _ _ (1 * H.val ^ _)
  simp only [H_pow]
  exact ⟨(h x hx).uc, fun w hw m => H_dom.mpr ((h x hx).bound w hw m)⟩

variable [Desk] [Ladder] {g : ℋ TenF}

omit [Desk] in
theorem Sealed.agree (s : Sealed g) :
    (View.of H (work 20)).Low lowX (-(lowX : ℝ)) (g - gStar) :=
  low_X ((s.band.trade lowX).low.grow (by rw [tsub_zero, max_eq_left zero_le_one]; price only))

theorem Sealed.aux (s : Sealed g) :
    (View.of H (work 20)).Low lowX (-(lowX : ℝ)) ((law.freeze g).a - frozenStar.a) := by
  refine low_X ((View.Low.pi (fun i => (s.near.data.trade lowX).low.eval (.a i))).grow ?_)
  rw [tsub_zero, max_self]
  price only

def center : ℝ →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

omit [Ladder] in
theorem center_work (t : ℋ ℝ) : Ev (center t ∈ work 20) := by
  obtain ⟨_, _, p⟩ := width20.props
  evt [p]
  obtain ⟨_, gr⟩ := p.graph
  change X.cons t 0 ∈ _
  rw [gr.mem, gap, rad, X.tail_cons, len_zero, sub_nonpos]
  exact (by norm_num : (0 : ℝ) ≤ 0.23).trans (gr.range _).1.le

theorem Sealed.slow (s : Sealed g) :
    (View.all H ℝ).Low lowX (-(lowX : ℝ)) (fun t => deriv (primitive g) t + 1) := by
  have e : (View.all H ℝ).Low lowX (-(lowX : ℝ))
      ((fun x => ((law.freeze g).a - frozenStar.a) x (.z 0)) ∘ center) := by
    intro t _
    refine (s.aux.eval (.z 0) _ (center_work t)).comp (Gauge.Fits.of_linear center ?_)
    exact fun i j => Gauge.Dom.const _
  refine e.congr ?_
  evt [laws] with hs
  funext t
  change Raw.z ((law.freeze g).a (X.cons t 0)) 0 - Raw.z (frozenStar.a _) 0 = _
  rw [freeze_slope, X.cons_zero, hs.z, primitive_deriv]
  exact sub_neg_eq_add ..

def Air := Ev (EqOn Region.interior.aux frozenStar.a (tube 1))

theorem Sealed.air (s : Sealed g) (h : Air) : Ev (AirClose g) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun m => ?_
  have b := s.aux.bd.of_val x m (-(keepX : ℝ)) (by price only)
  unfold Air at h
  evt [h, width20.tube, m, b] with h tube m b
  rw [h (tube m)]
  exact b

theorem Sealed.neg (s : Sealed g) : Ev (∀ t, deriv (primitive g) t < 0) := by
  refine Ev.forall_iff.mpr fun t => ?_
  have b := s.slow.bd.all_val t (-1) (by price only)
  evt [b, H.large 2] with b n
  rw [Real.norm_eq_abs, Real.rpow_neg_one] at b
  exact (add_lt_iff_neg_right 1).mp ((abs_le.mp b).2.trans_lt (inv_lt_one_of_one_lt₀
    (one_lt_two.trans_le n)))

omit [Ladder] in
theorem outside (m : MarkersX) : Ev Outside := by
  obtain ⟨_, _, point⟩ := m.point
  obtain ⟨_, rim⟩ := Desk.rims.point
  evt [point, rim, Desk.patch] with pt r p
  intro x le i
  have mem := (r.work 1 (by constructor <;> norm_num)).inside x (p.inside x i).2.1.le
  have v := (interior_subset (mem (Metric.mem_closedBall_self
    (div_nonneg pt.delta_pos.le (zero_le_one.trans r.one_le))))).2
  rw [pt.start_annulus, le_div_iff₀ pt.delta_pos] at le
  linarith only [le, v, pt.delta_pos]

theorem Sealed.ready (s : Sealed g) (h : Air) (m : MarkersX) (st : Ev station.Good) :
    ReadyX (launch g) := by
  refine ⟨?_, s.agree, s.slow⟩
  obtain ⟨n, le, decay⟩ := s.decay
  evt [laws, st, width20.read_in, outside m, s.neg, s.air h, s.periodic, s.equation,
    s.near.reg (2*n), s.constraint, decay]
    with hs st sub out neg air per solve reg zero decay
  exact facts st sub out neg air per solve (launch_works le reg zero decay)

end Outer

-- end internal

/-- A launchpad for exterior continuation: exact interior orbit,
exact constraint, high-level linear decay. -/
public theorem outer : Usually (∃ p : ℋ PadX, ReadyX p ∧
    (workV 20).Band 0 1 (-0.5 * b) (p.g - gStar)) := /-impl-/ by
  apply Usually.mono (Outer.Desk.usually.and (ladder.and (Outer.core.and
    (aux_frozen.and (markersX.and station_good)))))
  rintro _ ⟨desk, lad, ⟨_, core⟩, air, m, st⟩
  obtain ⟨g, s⟩ := Outer.sealed core
  exact ⟨_, s.ready air m st, s.band.grow (by price only)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
