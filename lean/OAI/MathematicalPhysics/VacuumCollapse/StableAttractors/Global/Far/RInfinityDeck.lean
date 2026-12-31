module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityScri
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RSea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTSecond
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standard collar (V.R2)

Build the rectangular collar, before and after continuation.

* `Room`: `k ≤ d`, a width parameter. `k=0` for original Scri,
  `k=d` to also include continuation across the last cut.
  Retarded times `u < -1+k`.
* `Placed`: interior identified with part of a physical spacetime;
  `Placed.valid` shows we have a conformal boundary.
* `Placed.arrival`: physical formulation of the completeness and
  transversality result from `Arrival`.
* `walk` and `line`: generators in retarded time and in affine time.
  Past completeness, labelling, continuation beyond cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped Accelerate

section

open Cyl (rad)
open Opt

variable {S : ST} {F : Far} {d k : ℝ} {x : X 4}

/-- The collar rectangle including infinity, excluding sides. -/
def deck (F : Far) (k : ℝ) :=
  {x : X 4 | -F.gate < x 0 ∧ x 0 ≤ 0 ∧ 1-k < rad x}

abbrev collar (F : Far) (k : ℝ) := ST.coord (F.deck k) F.h τ

/-- Physical interior, before identification. -/
abbrev core (F : Far) (k : ℝ) := ST.coord (F.strip k) F.g

/-- Collar with its placement in spacetime. -/
abbrev window (F : Far) (k : ℝ) (place : X 4 → S) : NullBoundary S :=
  ⟨F.collar k, F.omega, place⟩

lemma ret_lt : ret x < -1+k ↔ 1-k < rad x := by
  change -rad x < _ ↔ _
  rw [neg_lt, neg_add_rev, neg_neg, neg_add_eq_sub]

lemma rad_cont : Continuous rad := continuous_len.comp X.continuous_tail

lemma deck_sub (le : k ≤ d) : F.deck k ⊆ F.deck d :=
  fun _ h => ⟨h.1, h.2.1, lt_of_le_of_lt (sub_le_sub_left le 1) h.2.2⟩

lemma strip_sub (le : k ≤ d) : F.strip k ⊆ F.strip d :=
  fun _ h => ⟨h.1, lt_of_le_of_lt (sub_le_sub_left le 1) h.2⟩

private lemma sides (hx : x ∈ F.deck k) :
    ∀ᶠ y in 𝓝 x, -F.gate < y 0 ∧ 1-k < rad y :=
  ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx.1)).and
    (rad_cont.continuousAt.eventually (lt_mem_nhds hx.2.2))

lemma strip_deck : F.strip k ⊆ F.deck k :=
  fun _ h => ⟨h.1.1, h.1.2.le, h.2⟩

lemma open_strip : IsOpen (F.strip k) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_lt continuous_const rad_cont)

lemma thick_strip : Thick (F.strip k) := thick_of_isOpen open_strip

/-- Far hypotheses with a width choice. -/
structure Room (F : Far) (d k : ℝ) : Prop extends F.OK d where
  le : k ≤ d

lemma OK.pre (h : F.OK d) : F.Room d 0 := ⟨h, h.d_pos.le⟩
lemma OK.full (h : F.OK d) : F.Room d d := ⟨h, le_rfl⟩

namespace Room
variable (h : F.Room d k)
include h

lemma dom : F.deck k ⊆ F.domain d := by
  intro x hx
  have hy := deck_sub h.le hx
  exact ⟨hy.1.le, hy.2.1, (ret_lt.mpr hy.2.2).le⟩

lemma rel : RelOpen (F.domain d) (F.deck k) := by
  refine ⟨h.dom, fun x hx => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (sides hx).filter_mono nhdsWithin_le_nhds] with y hy r
  exact ⟨r.1, hy.2.1, r.2⟩

lemma dom_strip : F.strip k ⊆ F.domain d := strip_deck.trans h.dom

lemma thick : Thick (F.deck k) := h.thick_domain.relOpen h.rel

lemma reg_conformal : (F.collar k).Regular 1 :=
  ST.regular_coord h.thick (fun _ hx => h.m_at (h.dom hx))
    (fun _ hx => (h.optics (h.dom hx)).oriented)
    (fun _ hx => (h.ctau (h.dom hx)).continuousWithinAt)

lemma core_reg : (F.core k).Regular 2 :=
  (ST.regular_coord thick_strip (fun _ hx => h.metric_g (h.dom_strip hx) hx.1.2)
    (fun _ hx => h.temporal_g (h.dom_strip hx) hx.1.2) continuousOn_const).of_le (by decide)

lemma core_one : (F.core k).Regular 1 := h.core_reg.of_le (by decide)

lemma ret_across (hx : 1-k < rad x) : ret x < 0 := by
  linarith only [h.le, h.d_lt, ret_lt.mpr hx]

lemma zero (hx : 1-k < rad x) : F.omega x = 0 ↔ x 0 = 0 := by
  simp [omega, uncY, (h.ret_across hx).ne, h.scale_pos.ne']

lemma positive (hx : 1-k < rad x) : 0 < F.omega x ↔ x 0 < 0 := by
  change 0 < F.scale⁻¹ * (x 0 / ret x) ↔ _
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr h.scale_pos),
    lt_div_iff_of_neg (h.ret_across hx), zero_mul]

lemma nonneg (hx : 1-k < rad x) : 0 ≤ F.omega x ↔ x 0 ≤ 0 := by
  rw [le_iff_lt_or_eq, h.positive hx, eq_comm, h.zero hx, ← le_iff_lt_or_eq]

variable {place : X 4 → S}

lemma to_strip (hx : x ∈ (F.window k place).inner) : x ∈ F.strip k :=
  ⟨⟨hx.1.1, (h.positive hx.1.2.2).mp hx.2⟩, hx.1.2.2⟩

lemma inner (place : X 4 → S) (hx : x ∈ F.strip k) :
    x ∈ (F.window k place).inner :=
  ⟨strip_deck hx, (h.positive hx.2).mpr hx.1.2⟩

lemma edge_time (hx : x ∈ (F.window k place).edge) : x 0 = 0 :=
  (h.zero hx.1.2.2).mp hx.2

lemma normal (place : X 4 → S) (hx : x ∈ F.deck k) :
    (F.window k place).normal x = F.normal x := by
  unfold NullBoundary.normal Far.normal gradVec
  congr 1
  ext i
  rw [Atlas.grad, Atlas.deriv_euclid hx, eDeriv_of_cAt h.thick hx (h.c_omega (h.dom hx))]
  rfl

lemma hess (hx : x ∈ (F.window k place).edge) : (F.collar k).hess F.omega x = 0 := by
  have xd := h.dom hx.1
  rw [h.reg_conformal.hess_coord hx.1 (h.m_at xd) (h.c_omega xd)]
  exact h.omega_flat xd (h.edge_time hx)

lemma half (place : X 4 → S) : (F.window k place).Holder := by
  intro c hc
  obtain rfl : c = Chart.euclid (F.deck k) := hc
  simp only [Chart.euclid_metric, Chart.euclid_box]
  intro x hx
  obtain ⟨C, U, hu, hh⟩ := h.holder x (h.dom hx)
  refine ⟨C, U ∩ F.deck k, inter_mem (nhdsWithin_mono _ h.dom hu) self_mem_nhdsWithin,
    fun y hy z hz => ?_⟩
  have e : ∀ a ∈ F.deck k, eDeriv (F.deck k) (F.window k place).collar.g a =
      fderiv ℝ F.h a := fun a ha => eDeriv_of_cAt h.thick ha (h.m_at (h.dom ha)).reg
  rw [e _ hy.2, e _ hz.2]
  exact hh _ hy.1 _ hz.1

end Room

/-- Interior sits isometrically in spacetime. -/
structure Placed (F : Far) (d k : ℝ) (place : X 4 → S) : Prop extends F.Room d k where
  regular : S.Regular 2
  iso : (F.core k).IsoEmb S place

namespace Placed
variable {place : X 4 → S} (p : F.Placed d k place)
include p

lemma reg1 : S.Regular 1 := p.regular.of_le (by decide)

lemma emb : (F.core k).Embedding S.toAtlas 3 place :=
  p.iso.reg_open p.core_reg p.regular (Atlas.open_euclid open_strip)

local notation "B" => (F.window k place)

lemma cap : F.deck k ∩ ((B).inner : Set (X 4)) = F.strip k :=
  Set.ext fun _ => ⟨fun h => p.to_strip h.2, fun h => ⟨strip_deck h, p.inner place h⟩⟩

/-- Transport embedding and differential through the subatlas encoding. -/
private lemma transfer :
    ((Atlas.euclid (F.deck k)).sub (B).inner).Embedding S.toAtlas 3 place ∧
    ((Atlas.euclid (F.deck k)).sub (B).inner).diff S.toAtlas place =
      (F.core k).diff S.toAtlas place := by
  dsimp only [Atlas.sub, Atlas.euclid]
  rw [image_singleton]
  change (Atlas.euclid (F.deck k ∩ (B).inner)).Embedding _ _ _ ∧
    (Atlas.euclid (F.deck k ∩ (B).inner)).diff _ _ = _
  rw [p.cap]
  exact ⟨p.emb, rfl⟩

theorem valid : (B).Valid where
  regular := p.reg_conformal
  atlas := Atlas.good_euclid p.thick
  function := Atlas.func_euclid.mpr fun _ _ =>
    ⟨_, EventuallyEq.refl _ _, eventually_mem_nhdsWithin.mono fun _ hy => p.c_omega (p.dom hy)⟩
  nonneg := fun _ hx => (p.nonneg hx.2.2).mpr hx.2.1
  shape := by
    intro c hc
    obtain rfl : c = Chart.euclid (F.deck k) := hc
    intro x hx
    refine ⟨_, p.c_omega (p.dom hx), EventuallyEq.refl _ _, ?_⟩
    filter_upwards [sides hx] with y ⟨yl, yr⟩
    rw [p.nonneg yr]
    exact ⟨fun h => h.2.1, fun h => ⟨yl, h, yr⟩⟩
  embedding := p.transfer.1
  future := by
    intro x hx v hv
    have xs := p.to_strip hx.2
    rw [p.transfer.2]
    exact p.iso.future x xs v ((p.future_g (p.dom_strip xs) xs.1.2 _).mpr hv)
  conformal := by
    intro x hx
    have e := p.iso.metric (p.to_strip hx)
    unfold Atlas.pull
    rw [p.transfer.2]
    unfold Atlas.pull at e
    rw [e]
    change F.h x = F.omega x ^ 2 • F.g x
    rw [F.as_physical, Conf.physical, smul_smul, ← mul_pow, mul_inv_cancel₀ hx.2.ne',
      one_pow, one_smul]
  null := by
    intro x hx
    rw [p.normal place hx.1]
    exact p.normal_light (p.dom hx.1)
  normalization := by
    intro x hx
    change (F.h x).trace ((F.collar k).hess F.omega x) = 0
    rw [p.hess hx]
    simp [Mat.trace]

end Placed

/-- Kernel of the defining differential on the edge. -/
lemma OK.domega (h : F.OK d) (hx : x ∈ F.domain d) (xt : x 0 = 0) (v : X 4) :
    fderiv ℝ F.omega x v = 0 ↔ v 0 = 0 := by
  have e : uncY x = 0 := by simp [uncY, xt]
  rw [← Conf.co_dot, co_omega, smul_dotProduct, smul_eq_mul, mul_eq_zero,
    ← dy_dot (h.ret_neg hx) v, e, zero_mul, add_zero, mul_eq_zero]
  simp [h.scale_pos.ne', (h.ret_neg hx).ne]

variable {place : X 4 → S}

lemma Placed.arrival (p : F.Placed d k place)
    {I : Set ℝ} (hi : I.OrdConnected) (hn : I.Nonempty)
    {x v : ℝ → X 4} {q : X 4}
    (geo : S.Geodesic (place ∘ x) v I) (future : ∀ t ∈ I, S.Future (place (x t)) (v t))
    (maps : MapsTo x I (F.strip k))
    (lim : Tendsto x (topOf I) (𝓝 q)) (qt : q 0 = 0) :
    ¬ BddAbove I ∧
    (∃ A u, Tendsto A (topOf I) (𝓝 u) ∧
      Lightlike (F.h q) (τ q) u ∧ fderiv ℝ F.omega q u < 0 ∧
      ∀ t ∈ I, (F.h (x t)).bil (A t) (A t) = 0 ∧
        ((F.core k).diff S.toAtlas place (x t)).mv (F.omega (x t) ^ 2 • A t) = v t) := by
  let y := fun t => ((F.core k).diff S.toAtlas place (x t)).inv.mv (v t)
  have ey : ∀ t ∈ I, ((F.core k).diff S.toAtlas place (x t)).mv (y t) = v t :=
    fun _ ht => Mat.mv_inv_mv ((p.iso.isoAt (maps ht)).det p.core_reg (maps ht)) _
  let a : F.Arrival d := {
    ok := p.toOK
    I := I
    nonempty := hn
    ord := hi
    x := x
    v := y
    geo := (ST.geodesic_coord p.core_one
      (fun _ hx => p.metric_g_one (p.dom_strip hx) hx.1.2) maps).mp
      (p.iso.lift_geodesic p.core_one p.reg1 maps geo)
    maps := fun _ ht => ⟨p.dom_strip (maps ht), (maps ht).1.2⟩
    future := by
      intro t ht
      apply ((p.iso.isoAt (maps ht)).future_iff p.core_reg p.regular (maps ht)).mp
      rw [ey t ht]
      exact future _ ht
    p := q
    end_zero := qt
    arrives := lim }
  obtain ⟨u, l, light, neg⟩ := a.transverse
  refine ⟨a.complete, a.A, u, l, light, neg, fun t ht => ⟨a.A_null ht, ?_⟩⟩
  have : F.omega (x t)^2 • a.A t = y t := by
    change _ • ((F.omega (x t))⁻¹ ^ 2 • y t) = _
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (a.pos ht).ne', one_pow, one_smul]
  rw [this]
  exact ey t ht

end

/-!
## The generators (V.R2.5)

Follow the normal on the edge, labeled by position on the last cut. First
use retarded time itself as parameter. Then integrate for affine time;
the bound on the optical coefficient gives past completeness.
-/

open Cyl (rad)

/-- Infinity. -/
def top (d : ℝ) := {x : X 4 | x 0 = 0 ∧ ret x < -1+d}

variable {F : Far} {d k r u : ℝ} {x : X 4} {n : X 3} {S : ST} {place : X 4 → S}

lemma top_mono (le : k ≤ d) : top k ⊆ top d :=
  fun _ h => ⟨h.1, h.2.trans_le (by linarith)⟩

lemma Room.top_deck (h : F.Room d k) : top k ⊆ F.deck k :=
  fun _ hx => ⟨by rw [hx.1]; exact neg_lt_zero.mpr h.gate_pos, hx.1.le, ret_lt.mp hx.2⟩

lemma Room.edge_iff (h : F.Room d k) : x ∈ (F.window k place).edge ↔ x ∈ top k :=
  ⟨fun hx => ⟨h.edge_time hx, ret_lt.mpr hx.1.2.2⟩, fun hx =>
    ⟨h.top_deck hx, OK.omega_zero F hx.1⟩⟩

/-- Spatial projection of normal (agrees on top). -/
def horiz (F : Far) (x : X 4) : X 4 := X.cons 0 (X.tail (F.normal x))
def rate (F : Far) (x : X 4) := fderiv ℝ ret x (F.horiz x)
def pace (F : Far) (x : X 4) := (F.rate x)⁻¹

/-- ODE for the generator in retarded time. -/
def drift (F : Far) (_ : ℝ) (x : X 4) := F.pace x • F.horiz x

namespace OK
variable (h : F.OK d)
include h

lemma top_dom : top d ⊆ F.domain d := h.full.top_deck.trans h.full.dom

lemma horiz_eq (hx : x ∈ top d) : F.horiz x = F.normal x := by
  have e := (h.domega (h.top_dom hx) hx.1 _).mp (h.normal_null (h.top_dom hx))
  rw [horiz, ← e, X.cons_tail]

lemma c_horiz (hx : x ∈ top d) : CAt 1 F.horiz x := by
  unfold horiz
  have := h.normal_c (h.top_dom hx)
  unfold CAt at *
  fun_prop

lemma c_rate (hx : x ∈ top d) : CAt 1 F.rate x :=
  ((h.c_ret (k := 2) (h.top_dom hx)).fderiv_c (l := 1) le_rfl).clm_apply (h.c_horiz hx)

lemma rate_pos (hx : x ∈ top d) : 0 < F.rate x := by
  rw [rate, h.horiz_eq hx]
  exact h.normal_ret_pos (h.top_dom hx)

lemma c_pace (hx : x ∈ top d) : CAt 1 F.pace x :=
  (h.c_rate hx).inv (h.rate_pos hx).ne'

lemma pace_pos (hx : x ∈ top d) : 0 < F.pace x := inv_pos.mpr (h.rate_pos hx)

lemma pace_bound : ∃ c > 0, ∀ y ∈ top d, c ≤ F.pace y := by
  obtain ⟨c, p, b⟩ := h.bounded
  refine ⟨F.scale * c, mul_pos h.scale_pos p, fun y hy => ?_⟩
  rw [pace, rate, h.horiz_eq hy, h.normal_ret (h.top_dom hy), mul_inv, inv_inv, inv_inv]
  exact mul_le_mul_of_nonneg_left (b y (h.top_dom hy) hy.1) h.scale_pos.le

lemma c_drift (hx : x ∈ top d) (r : ℝ) :
    CAt 1 (Function.uncurry F.drift) (r, x) :=
  ((h.c_pace hx).smul (h.c_horiz hx)).comp (r, x) contDiffAt_snd

lemma drift_local (hr : Ode.Flows F.drift u r x)
    (hy : Ode.flow F.drift u r x ∈ top d) (e : ret (Ode.flow F.drift u r x) = r) :
    ∀ᶠ t in 𝓝 r, Ode.flow F.drift u t x 0 = 0 ∧ ret (Ode.flow F.drift u t x) = t := by
  let y := fun t => Ode.flow F.drift u t x
  let g := fun t => (y t 0, ret (y t)-t)
  have der : ∀ᶠ t in 𝓝 r, HasDerivAt g (0, 0) t := by
    have cy := hr.hasDerivAt.continuousAt
    have n := (h.c_rate hy).continuousAt.eventually (eventually_ne_nhds (h.rate_pos hy).ne')
    filter_upwards [Ode.isOpen_flows.eventually_mem hr,
      cy.eventually ((h.c_ret (k := 1) (h.top_dom hy)).ev_nat),
      cy.eventually n] with t ht retC ne
    have dy := Ode.Flows.hasDerivAt ht
    have dr := retC.diff1.hasFDerivAt.comp_hasDerivAt t dy
    have one : fderiv ℝ ret (y t) (F.drift t (y t)) = 1 := by
      rw [drift, map_smul]
      exact inv_mul_cancel₀ ne
    rw [one] at dr
    exact HasDerivAt.prodMk (by simpa [drift, horiz] using! hasDerivAt_pi.mp dy 0)
      (by simpa using! dr.sub (hasDerivAt_id' t))
  -- Local constancy via intervals as in Geo.Ray.HJ.
  filter_upwards [(tendsto_const_nhds.uIcc tendsto_id).eventually der.smallSets] with t ht
  have const := PathInt.const g ordConnected_uIcc left_mem_uIcc right_mem_uIcc
    (fun u hu => (ht u hu).hasDerivWithinAt)
  simpa [g, y, hy.1, e, sub_eq_zero] using const

/-- Global existence along top by conservation of two quantities:
zeroth component and difference between retarded time and parameter. -/
lemma drifts (hx : x ∈ top d) (ex : ret x = r) (hu : u < -1+d) :
    Ode.Flows F.drift r u x ∧ Ode.flow F.drift r u x ∈ top d ∧
      ret (Ode.flow F.drift r u x) = u := by
  let D := {q : ℝ × X 4 | q.1 ∈ uIcc r u ∧ q.2 0 = 0 ∧ ret q.2 = q.1}
  have closed : IsClosed D :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const).inter
        (isClosed_eq (Opt.continuous_ret.comp continuous_snd) continuous_fst))
  have on : ∀ q ∈ D, q.2 ∈ top d :=
    fun q hq => ⟨hq.2.1, hq.2.2.trans_lt
      (ordConnected_Iio.uIcc_subset (ex ▸ hx.2) hu hq.1)⟩
  have comp : IsCompact D :=
    (isCompact_uIcc.prod (F.compact_trunc d (min r u))).of_isClosed_subset closed
      (fun q hq => ⟨hq.1, h.top_dom (on q hq), hq.1.1.trans_eq hq.2.2.symm⟩)
  obtain ⟨B, bound⟩ := comp.exists_bound_of_continuousOn
    (show ContinuousOn (Function.uncurry F.drift) D from
      fun q hq => (h.c_drift (on q hq) _).continuousAt.continuousWithinAt)
  obtain ⟨fl, y⟩ := Ode.flows_continue (v := F.drift) (t := u) (B := B) closed
    (fun q hq => Ode.regular_of_contDiffAt (h.c_drift (on q hq) _) (by decide))
    (show (r, x) ∈ D from ⟨left_mem_uIcc, hx.1, ex⟩)
    (by
      intro t _ fl stays
      have here := stays _ right_mem_uIcc
      have invariant := h.drift_local fl (on (t, Ode.flow F.drift r t x) here) here.2.2
      exact ⟨bound (t, Ode.flow F.drift r t x) here, eventually_mem_nhdsWithin.and
        (invariant.filter_mono nhdsWithin_le_nhds)⟩)
  have stop := y _ right_mem_uIcc
  exact ⟨fl, on (u, Ode.flow F.drift r u x) stop, stop.2.2⟩

end OK

def walk (F : Far) (n : X 3) (r : ℝ) :=
  Ode.flow F.drift (-1) r (X.cons 0 n)

/-- Cut label. -/
def label (F : Far) (x : X 4) :=
  X.tail (Ode.flow F.drift (ret x) (-1) x)

lemma cut_ret (hn : n ∈ shell 3) : ret (X.cons 0 n) = -1 := by
  simp [ret, show len n = 1 from hn]

namespace OK
variable (h : F.OK d)
include h

lemma cut_time : -1 < -1+d := by linarith [h.d_pos]

lemma cut (hn : n ∈ shell 3) : X.cons 0 n ∈ top d :=
  ⟨by simp, (cut_ret hn).trans_lt h.cut_time⟩

lemma walk_top (hn : n ∈ shell 3) (hr : r < -1+d) : F.walk n r ∈ top d :=
  (h.drifts (h.cut hn) (cut_ret hn) hr).2.1

lemma walk_ret (hn : n ∈ shell 3) (hr : r < -1+d) : ret (F.walk n r) = r :=
  (h.drifts (h.cut hn) (cut_ret hn) hr).2.2

lemma walk_deriv (hn : n ∈ shell 3) (hr : r < -1+d) :
    HasDerivAt (F.walk n) (F.pace (F.walk n r) • F.normal (F.walk n r)) r := by
  rw [← h.horiz_eq (h.walk_top hn hr)]
  exact (h.drifts (h.cut hn) (cut_ret hn) hr).1.hasDerivAt

lemma label_walk (hn : n ∈ shell 3) (hr : r < -1+d) :
    F.label (F.walk n r) = n := by
  rw [label, h.walk_ret hn hr, walk, (h.drifts (h.cut hn) (cut_ret hn) hr).1.flow_symm,
    X.tail_cons]

lemma walk_label (hx : x ∈ top d) :
    F.label x ∈ shell 3 ∧ F.walk (F.label x) (ret x) = x := by
  obtain ⟨fl, t, e⟩ := h.drifts hx rfl h.cut_time
  constructor
  · exact neg_inj.mp e
  rw [walk, label, ← t.1, X.cons_tail]
  exact fl.flow_symm

lemma label_reg (hx : x ∈ top d) : CAt 1 F.label x := by
  have c := (h.drifts hx rfl h.cut_time).1.contDiffAt
    (fun _ ht => h.c_drift (h.drifts hx rfl
      (ordConnected_Iio.uIcc_subset hx.2 h.cut_time ht)).2.1 _)
  have arg : CAt 1 (fun y => (ret y, (-1:ℝ), y)) x :=
    (h.c_ret (h.top_dom hx)).prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have cc := c.comp x (f := fun y => (ret y, (-1:ℝ), y)) arg
  exact X.contDiff_tail.contDiffAt.comp x cc

lemma label_deriv (hx : x ∈ top d) : fderiv ℝ F.label x (F.normal x) = 0 := by
  obtain ⟨hn, e⟩ := h.walk_label hx
  have der := (h.label_reg (h.walk_top hn hx.2)).diff1.hasFDerivAt.comp_hasDerivAt _
    (h.walk_deriv hn hx.2)
  have zero := der.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((gt_mem_nhds hx.2).mono fun _ hy => h.label_walk hn hy))
  rw [e, map_smul] at zero
  exact (smul_eq_zero.mp zero).resolve_left (h.pace_pos hx).ne'

end OK

/-- Convert retarded time to affine time. -/
def stamp (F : Far) (n : X 3) (r : ℝ) := ∫ u in -1..r, F.pace (F.walk n u)

def affine (F : Far) (_ : ℝ) := F.normal
def line (F : Far) (n : X 3) (t : ℝ) := Ode.flow F.affine 0 t (X.cons 0 n)

lemma line_zero (n : X 3) : F.line n 0 = X.cons 0 n := Ode.flow_self

@[simp] lemma stamp_cut (F : Far) (n : X 3) : F.stamp n (-1) = 0 := by simp [stamp]

namespace OK
variable (h : F.OK d) (hn : n ∈ shell 3) {t : ℝ}
include h hn

lemma stamp_deriv (hr : r < -1+d) :
    HasStrictDerivAt (F.stamp n) (F.pace (F.walk n r)) r := by
  have c : ContinuousOn (F.pace ∘ F.walk n) (Iio (-1+d)) :=
    fun _ hx => ((h.c_pace (h.walk_top hn hx)).continuousAt.comp
      (h.walk_deriv hn hx).continuousAt).continuousWithinAt
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (c.mono (ordConnected_Iio.uIcc_subset h.cut_time hr)).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Iio r hr)
    (c.continuousAt (isOpen_Iio.mem_nhds hr))

lemma stamp_cont : ContinuousOn (F.stamp n) (Iio (-1+d)) :=
  fun _ hx => (h.stamp_deriv hn hx).hasDerivAt.continuousAt.continuousWithinAt

lemma secants : ∃ c > 0, ∀ r, r < -1+d → ∀ u, u < -1+d → r ≤ u →
    c * (u-r) ≤ F.stamp n u - F.stamp n r := by
  obtain ⟨c, pos, b⟩ := h.pace_bound
  refine ⟨c, pos, (convex_Iio _).mul_sub_le_image_sub_of_le_deriv (h.stamp_cont hn) ?_ ?_⟩
  · rw [isOpen_Iio.interior_eq]
    exact fun _ hr => (h.stamp_deriv hn hr).hasDerivAt.differentiableAt.differentiableWithinAt
  · rw [isOpen_Iio.interior_eq]
    intro r hr
    rw [(h.stamp_deriv hn hr).hasDerivAt.deriv]
    exact b _ (h.walk_top hn hr)

lemma stamp_mono : StrictMonoOn (F.stamp n) (Iio (-1+d)) := by
  obtain ⟨c, pos, b⟩ := h.secants hn
  exact fun r hr u hu lt => sub_pos.mp
    ((mul_pos pos (sub_pos.mpr lt)).trans_le (b r hr u hu lt.le))

lemma stamp_neg (hr : r < -1+d) : F.stamp n r < 0 ↔ r < -1 := by
  simpa using (h.stamp_mono hn).lt_iff_lt hr h.cut_time

lemma stamp_ord : (F.stamp n '' Iio (-1+d)).OrdConnected :=
  (isPreconnected_Iio.image _ (h.stamp_cont hn)).ordConnected

omit hn in
lemma stamp_cut_mem : 0 ∈ F.stamp n '' Iio (-1+d) := ⟨_, h.cut_time, stamp_cut F n⟩

/-- Past completeness from pacing bound. -/
lemma stamp_lower : IsLowerSet (F.stamp n '' Iio (-1+d)) := by
  rintro _ t lt ⟨r, hr, rfl⟩
  obtain ⟨c, pos, b⟩ := h.secants hn
  let u := r - (F.stamp n r - t)/c
  have le : u ≤ r := sub_le_self _ (div_nonneg (sub_nonneg.mpr lt) pos.le)
  have hu := le.trans_lt hr
  refine (h.stamp_ord hn).out (mem_image_of_mem _ hu) (mem_image_of_mem _ hr) ⟨?_, lt⟩
  have a : c * (r-u) = F.stamp n r - t := by
    simp [u, mul_div_cancel₀ _ pos.ne']
  exact (sub_le_sub_iff_left _).mp (a.symm.trans_le (b u hu r hr le))

lemma stamp_surj (ht : t ≤ 0) : t ∈ F.stamp n '' Iio (-1+d) :=
  h.stamp_lower hn ht h.stamp_cut_mem

/-- Changing parameter gives the normal ODE. Convenient for
joint dependence of affinely parametrized generators. -/
lemma walk_affine (hr : r < -1+d) :
    Ode.Flows F.affine 0 (F.stamp n r) (X.cons 0 n) ∧
    F.line n (F.stamp n r) = F.walk n r := by
  let rev := Function.invFunOn (F.stamp n) (Iio (-1+d))
  have un : ∀ z, z < -1+d → rev (F.stamp n z) = z :=
    fun _ hz => (h.stamp_mono hn).injOn.leftInvOn_invFunOn hz
  have hs : Ode.Sol F.affine (F.walk n ∘ rev) (F.stamp n '' Iio (-1+d)) := by
    rintro _ ⟨z, hz, rfl⟩
    have wz := h.walk_top hn hz
    have e := un z hz
    rw [Function.comp_apply, e]
    constructor
    · exact Ode.regular_of_contDiffAt ((h.normal_c (h.top_dom wz)).comp
        (f := Prod.snd) (F.stamp n z, F.walk n z) contDiffAt_snd) (by decide)
    · have pos := h.pace_pos wz
      have rev' := ((h.stamp_deriv hn hz).to_local_left_inverse pos.ne'
        ((gt_mem_nhds hz).mono un)).hasDerivAt
      have chain := (show HasDerivAt (F.walk n) (F.pace (F.walk n z) • F.normal (F.walk n z))
          (rev (F.stamp n z)) by rw [e]; exact h.walk_deriv hn hz).scomp _ rev'
      rw [inv_smul_smul₀ pos.ne'] at chain
      exact chain.hasDerivWithinAt
  have sol := hs.mono ((h.stamp_ord hn).uIcc_subset h.stamp_cut_mem
    (mem_image_of_mem (F.stamp n) hr))
  have start : (F.walk n ∘ rev) 0 = X.cons 0 n := by
    have e : rev 0 = -1 := by rw [← stamp_cut F n, un _ h.cut_time]
    rw [Function.comp_apply, e, walk, Ode.flow_self]
  rw [line, ← start]
  exact ⟨sol.flows, sol.flow_eq.trans (congrArg _ (un _ hr))⟩

lemma line_stamp (hr : r < -1+d) : F.line n (F.stamp n r) = F.walk n r :=
  (h.walk_affine hn hr).2

lemma line_top (ht : t < 0) : F.line n t ∈ top 0 := by
  obtain ⟨r, hr, rfl⟩ := h.stamp_surj hn ht.le
  rw [h.line_stamp hn hr]
  refine ⟨(h.walk_top hn hr).1, ?_⟩
  rw [h.walk_ret hn hr, add_zero]
  exact (h.stamp_neg hn hr).mp ht

lemma label_line (ht : t ≤ 0) : F.label (F.line n t) = n := by
  obtain ⟨r, hr, rfl⟩ := h.stamp_surj hn ht
  rw [h.line_stamp hn hr, h.label_walk hn hr]

lemma ret_line : StrictMonoOn (ret ∘ F.line n) (Iic 0) := by
  intro t ht u hu lt
  obtain ⟨r, hr, rfl⟩ := h.stamp_surj hn ht
  obtain ⟨s, hs, rfl⟩ := h.stamp_surj hn hu
  rw [Function.comp_apply, Function.comp_apply, h.line_stamp hn hr, h.line_stamp hn hs,
    h.walk_ret hn hr, h.walk_ret hn hs]
  exact ((h.stamp_mono hn).lt_iff_lt hr hs).mp lt

lemma line_cont (ht : t ≤ 0) : ContinuousAt (Function.uncurry F.line) (n, t) := by
  have ca : Continuous (fun z : X 3 × ℝ => ((0:ℝ), z.2, X.cons 0 z.1)) := by fun_prop
  obtain ⟨r, hr, rfl⟩ := h.stamp_surj hn ht
  exact (h.walk_affine hn hr).1.continuousAt.comp (x := (n, F.stamp n r))
    (f := fun z : X 3 × ℝ => ((0:ℝ), z.2, X.cons 0 z.1))
    ca.continuousAt

lemma gen_on (le : k ≤ d) (place : X 4 → S) (I : Set ℝ)
    (surj : I ⊆ F.stamp n '' Iio (-1+d)) (maps : MapsTo (F.line n) I (top k)) :
    (F.window k place).Generator (F.line n) I := by
  let room : F.Room d k := ⟨h, le⟩
  have m : MapsTo (F.line n) I (F.window k place).edge :=
    fun _ ht => room.edge_iff.mpr (maps ht)
  refine ⟨m, Atlas.tangent_euclid.mpr ⟨fun _ ht => (m ht).1, fun t ht => ?_⟩⟩
  rw [Function.comp_apply, room.normal place (m ht).1]
  obtain ⟨r, hr, rfl⟩ := surj ht
  exact (h.walk_affine hn hr).1.hasDerivAt.hasDerivWithinAt

lemma gen (place : X 4 → S) : (F.window 0 place).Generator (F.line n) (Iio 0) :=
  h.gen_on hn h.d_pos.le _ _ (fun _ ht => h.stamp_surj hn (le_of_lt ht))
    (fun _ ht => h.line_top hn ht)

lemma gen_long (place : X 4 → S) :
    ∃ t > 0, (F.window d place).Generator (F.line n) (Iio t) := by
  obtain ⟨r, a, b⟩ := exists_between h.cut_time
  have sub : Iio (F.stamp n r) ⊆ F.stamp n '' Iio (-1+d) := fun _ ht =>
    h.stamp_lower hn (le_of_lt ht) (mem_image_of_mem _ b)
  refine ⟨_, (stamp_cut F n).symm.trans_lt (h.stamp_mono hn h.cut_time b a),
    h.gen_on hn le_rfl _ _ sub ?_⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := sub ht
  rw [h.line_stamp hn hs]
  exact h.walk_top hn hs

omit hn in
lemma line_bij (place : X 4 → S) :
    BijOn (Function.uncurry F.line) (shell 3 ×ˢ Iio 0) (F.window 0 place).edge := by
  refine ⟨fun _ hx => (h.gen hx.1 place).1 hx.2, ?_, ?_⟩
  · rintro ⟨n, t⟩ ⟨hn, ht⟩ ⟨m, u⟩ ⟨hm, hu⟩ e
    have em : n = m := (h.label_line hn (le_of_lt ht)).symm.trans
      ((congrArg F.label e).trans (h.label_line hm (le_of_lt hu)))
    subst m
    exact Prod.ext rfl ((h.ret_line hn).injOn (show t ≤ 0 from le_of_lt ht)
      (show u ≤ 0 from le_of_lt hu) (congrArg ret e))
  · intro x hx
    have x0 := h.pre.edge_iff.mp hx
    have xd := top_mono h.d_pos.le x0
    obtain ⟨hn, e⟩ := h.walk_label xd
    exact ⟨(_, _), ⟨hn, (h.stamp_neg hn xd.2).mpr (by simpa using x0.2)⟩,
      (h.line_stamp hn xd.2).trans e⟩

end OK

abbrev scri (F : Far) (place : X 4 → S) : Scri S :=
  ⟨F.gate, F.h, Opt.τ, F.omega, place, F.line⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far
