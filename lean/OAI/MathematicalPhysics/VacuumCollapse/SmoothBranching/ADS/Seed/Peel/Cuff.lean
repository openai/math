module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.Slab

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Peel cuff: preparing a freight

Here we prepare the actual slab fields up to a peel launch time,
and also on a side region up to the very end of the slab.
Cf. ADS seed edits and input histories (`aseed`, `aprobe`, `atube`).

* First work with a "freight": exterior + K, already loaded over the
  early sector. We introduce the working patch on which the polar
  metric expansion is needed, and apply the gauge construction there.
  Even before loading, the zeroth-order estimate suffices (`OnRing.mild`).
  For the editing step we deduce the zone estimate: this zone is still
  off the native ring by order nick, so that we have strong derivative
  control from the profiles.
* After editing (`Package`), we actually have solutions on
  the needed sets. Prepare split fields J on the "cuff": through peel
  launch throughout, then to top on the side.
  Show J has good residual for the split system (exactly zero through
  early times, negligible elsewhere, and exactly zero through
  positive conformal regime with polynomial cost). And show drift
  of J from its comparison field is everywhere inexpensive, with
  low slots staying uniformly close. Moreover off a smaller core of
  radius nick² around the ring, we have much more than needed for
  the "calm" part of incoming tube data.
* We have also set up the lifts, prices and tape data through the core.
  In `Peel/Torus` we'll actually build tube inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll PolyFamily Ultra.Auction

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Chamber

section
open Ultra.Extensions
variable [Request] [Design] [Scene]
variable {D : Deck} {b : Pattern} {r : Reel} {k : Hy KCore}
variable {actual station : Hy Chamber.Field} {K A : Fx Raw}

variable {x y q : Hy (V 4)}

structure Freight (D : Deck) (b : Pattern) (k : Hy KCore) (actual station : Hy Chamber.Field)
    (K A : Fx Raw) (r : Reel) : Prop extends
    Laden D b k actual station K A, OnRing r k actual where
  good : D.Good
  basic : Pattern.Basic D b

/-! ## Polar lifts of native points -/

section
omit [Request] [Design] [Scene]

theorem cylinder {p : V 4} (h : gap p ≤ 1) : 0 < Ax.cylrad p := by
  change |Ax.srad p - 3| + |p 3| ≤ 1 at h
  have : |p 3| < Ax.srad p := by linarith [neg_le_abs (Ax.srad p - 3)]
  have : p 3 ^ 2 < Ax.srad p ^ 2 :=
    sq_lt_sq' (by linarith [neg_le_abs (p 3)]) (lt_of_abs_lt this)
  nlinarith [Ax.cylrad_nonneg p, Ax.srad_sq' p]

theorem polar_estimate {p : V 4} (hp : p ∈ Ax.polarDom) (h : gap (Ax.polar p) ≤ 1) :
    normalGap p ≤ gap (Ax.polar p) ∧ gap (Ax.polar p) ≤ 4 * normalGap p := by
  have e : gap (Ax.polar p) = |p 2 - 3| + p 2 * |Real.sin (p 3)| := by
    change |Ax.srad (Ax.polar p) - 3| + _ = _
    rw [Ax.srad_polar hp, Ax.polar_eq, vec4_3, abs_mul, abs_of_pos hp.1]
  rw [e] at h ⊢
  obtain ⟨l, u⟩ := abs_le.mp (show |p 2 - 3| ≤ 1 by
    linarith [mul_nonneg hp.1.le (abs_nonneg (Real.sin (p 3)))])
  have s := Real.mul_abs_le_abs_sin hp.2.le
  have : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  unfold normalGap
  constructor
  · nlinarith [abs_nonneg (Real.sin (p 3)), abs_nonneg (p 3)]
  · nlinarith [@Real.abs_sin_le_abs (p 3), abs_nonneg (Real.sin (p 3)), abs_nonneg (p 2 - 3)]

end

theorem OnRing.lift (H : OnRing r k actual) (hy : Ev (|y 0 - Ax.srad y| < 2))
    (g : gap y ≺ 1) (e : Ev (q ∈ Ax.polarDom ∧ Ax.polar q = y)) :
    r.At q ∧ (normalGap q ≐ gap y) := by
  have z : Ev (gap y ≤ 1) := by aprice [g]
  have s : Ev (|q 0 - q 2| < 2 ∧ 0 ≤ normalGap q ∧
      normalGap q ≤ gap y ∧ gap y ≤ 4 * normalGap q) :=
    filter_all _ => by
      have E := ¡e
      have T := ¡hy
      have G := ¡z
      rw [← E.2] at *
      rw [Ax.srad_polar E.1] at T
      exact ⟨T, add_nonneg (abs_nonneg _) (abs_nonneg _), polar_estimate E.1 G⟩
  exact ⟨H.belt q s.left (by aprice [g, s]), by aprice [s]⟩

theorem OnRing.mild (H : OnRing r k actual) (l : Limited D.δ k actual) :
    Mild D k actual := by
  intro y hy b
  suffices ‖(actual - k.g) y‖ ≲[loss] h ^ 2 by
    change ‖(actual - k.g) y‖ ≺ 1
    aprice [this, hThin]
  by_cases g : gap y ≺ 1
  · have z : Ev (gap y ≤ 1) := by aprice [g]
    obtain ⟨q, e⟩ := ev_exists.mp (z.mono fun u => Ax.exists_polar (cylinder u))
    have a : ‖(actual - k.g) (Ax.polar q)‖ ≲[loss] h ^ 2 :=
      (H.metric.cost (H.lift (hy.mono fun v => v.2) g e).1).val
    have t : Ev (‖(actual - k.g) (Ax.polar q)‖ = ‖(actual - k.g) y‖) :=
      e.mono fun v => by rw [v.2]
    aprice [a, t]
  · exact (l y hy b (by aprice [g])).val

/-! ## A compact working patch near the ring -/

def run (D : Deck) (b : Pattern) : Set (V 4) :=
  {x ∈ D.fore b | x 0 ≤ 0.05}

def chart (D : Deck) : V 4 → V 4 := D.unNative ∘ Ax.polar

def box : Set (V 4) :=
  Icc (vec4 (-6) (-8) 2 (-0.9)) (vec4 6 8 4 0.9)

/-- Condition on x and q, determining x by q. -/
structure Sheet (D : Deck) (b : Pattern) (x q : V 4) : Prop where
  runs : x ∈ run D b
  box : q ∈ box
  native : D.native x = Ax.polar q

def patch (D : Deck) (b : Pattern) (r : Reel) :=
  r.narrow {q | Sheet D b (chart D q) q}

section

omit [Request] [Design] [Scene]

theorem chart_wrap : Wrap (chart D) := by
  intro q
  simp only [chart, Function.comp_apply]
  have h := Ax.polar_shiftZ_period (q := q) 1
  simp only [Int.cast_one, one_mul] at h
  rw [h]

theorem jac_wrap : Wrap (jacmat (chart D)) := by
  intro q; ext i j
  exact congrFun (chart_wrap.partial j q) i

variable [SlabAPI]

theorem compact_fore (d : D.Good) : IsCompact (D.fore b) :=
  SlabAPI.compact_slab.inter_right (isClosed_le d.geometry.continuous_phase continuous_const)

theorem compact_run (d : D.Good) : IsCompact (run D b) :=
  (compact_fore d).inter_right (isClosed_le (continuous_apply _) continuous_const)

theorem runs_phys (d : D.Good) {x} (h : x ∈ run D b) : D.Physical x :=
  (d.geometry.peel.positive h.1.1 h.2).1

theorem runs_chart (d : D.Good) {x} (h : x ∈ run D b) : ChartAt D.native D.unNative x :=
  d.geometry.native (runs_phys d h).2.ne'

theorem compact_sheet (d : D.Good) (h : Ev (Sheet D b x q)) :
    ∃ x' q', Sheet D b x' q' ∧ Near (𝓝 x') x ∧ Near (𝓝 q') q := by
  obtain ⟨x', e, n⟩ := (compact_run d).exists_near (h.mono fun v => v.runs)
  obtain ⟨q', f, m⟩ := (show IsCompact box from isCompact_Icc).exists_near
    (h.mono fun v => v.box)
  refine ⟨_, _, ⟨e, f, ?_⟩, n, m⟩
  exact (n.map_nhds (runs_chart d e).cd.continuousAt).eq_of_eq
    (m.map_nhds (Ax.contDiff_polar (k := ∞)).continuous.continuousAt)
    (h.mono fun v => v.native)

namespace Sheet

variable {x q : V 4} (s : Sheet D b x q)
include s

theorem chart_eq (d : D.Good) : chart D q = x := by
  rw [chart, Function.comp_apply, ← s.native]
  exact (runs_chart d s.runs).eq

theorem cd (d : D.Good) : ContDiffAt ℝ ∞ (chart D) q :=
  ContDiffAt.comp q (s.native ▸ (runs_chart d s.runs).cd_inv) Ax.contDiff_polar.contDiffAt

theorem back (d : D.Good) : D.native ∘ chart D =ᶠ[𝓝 q] Ax.polar :=
  by
  have e := (runs_chart d s.runs).right
  rw [s.native] at e
  exact e.comp_tendsto (Ax.contDiff_polar (k := ∞)).continuous.continuousAt

theorem det (d : D.Good) : (jacmat (chart D) q).det ≠ 0 := by
  have n := (runs_chart d s.runs).cd
  rw [← s.chart_eq d] at n
  have z := (s.back d).jacmat_eq
  rw [jacmat_comp (n.differentiableAt (by decide)) ((s.cd d).differentiableAt (by decide))] at z
  have dom : q ∈ Ax.polarDom := by
    have l : _ ≤ q 2 := s.box.1 2
    have l' : -0.9 ≤ q 3 := s.box.1 3
    have u' : q 3 ≤ 0.9 := s.box.2 3
    exact ⟨lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) l,
      abs_lt.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩⟩
  have w := Ax.det_polar_ne dom
  rw [← z, det_mul] at w
  exact right_ne_zero_of_mul w

end Sheet
end

variable [SlabAPI]

omit [SlabAPI] in theorem at_sheet (h : (patch D b r).At q) :
    Ev (Sheet D b (chart D q) q) :=
  h.mono fun v => v.2

theorem muted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : D.Good) {f : V 4 → E} (w : Wrap f)
    (cd : ∀ {x q}, Sheet D b x q → ContDiffAt ℝ ∞ f q) :
    Muted (patch D b r) f where
  wrap := .of_forall w
  cd h := (at_sheet h).mono fun v => cd v
  jet h := by
    obtain ⟨_, _, s, _, n⟩ := compact_sheet d (at_sheet h)
    exact .of_near (cd s) n

/-! ## Applying the gauge -/

namespace Freight

variable (c : Freight D b k actual station K A r)
include c

omit [SlabAPI] in theorem stock_near (h : Ev (x ∈ D.fore b)) {p}
    (f : p ∈ D.fore b) (n : Near (𝓝 p) x) : Near (𝓝 (D.sch p)) (K x) := by
  apply (n.map_nhds ((c.schwarzschild.self_of_nhdsSet _ f).1.cd.continuousAt)).trans_dist
  simp only [dist_eq_norm']
  exact near_zero_iff.mpr (show ‖(K - D.sch) x‖ ≺ 1 by aprice [(c.close x h).val, hThin])

theorem stock (h : Ev (x ∈ D.fore b)) : AllJetAt loss 1 K x :=
  (((c.close x h).mono (by aprice [hThin])).add
    (.of_compact (compact_fore c.good)
      (fun p hp => (c.schwarzschild.self_of_nhdsSet p hp).1.cd) h)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

theorem quiet : Muted (patch D b r) (fun q => (K (chart D q)).metric) := by
  have qK : Muted (patch D b r) (K ∘ chart D) :=
    { wrap := .of_forall fun q => congrArg K (chart_wrap q)
      cd := fun h => filter_all _ =>
        let s := ¡(at_sheet h)
        ((¡c.trueAt).self_of_nhdsSet _ s.runs.1).cd.comp _ (s.cd c.good)
      jet := fun h => ((muted c.good chart_wrap (fun s => s.cd c.good)).jet h).comp_left
        (c.stock ((at_sheet h).mono fun v => v.runs.1)) }
  apply qK.post (f := Raw.metric)
  intro q h
  obtain ⟨p, _, s, n, _⟩ := compact_sheet c.good (at_sheet h)
  exact ⟨_, c.stock_near ((at_sheet h).mono fun v => v.runs.1) s.runs.1 n,
    .of_forall fun _ => cd_rawmetric contDiffAt_id⟩

theorem loud :
    Taped (patch D b r) .low
      ((fun q => (A (chart D q)).metric) - (fun q => (K (chart D q)).metric)) := by
  let J := jacmat D.native ∘ chart D
  have j {x q} (s : Sheet D b x q) : ContDiffAt ℝ ∞ J q :=
    ((s.chart_eq c.good ▸ (runs_chart c.good s.runs).cd :
       ContDiffAt ℝ ∞ D.native (chart D q)).jacmat (by simp)).comp q (s.cd c.good)
  have w : Wrap J := fun q => congrArg (jacmat D.native) (chart_wrap q)
  have u : Muted (patch D b r) J := muted c.good w j
  have v : Muted (patch D b r) (fun q => (J q)ᵀ) :=
    muted c.good (fun q => congrArg transpose (w q)) (fun s => (j s).matrix_transpose)
  have z : Muted (patch D b r) (fun q => D.defining (chart D q) ^ 2) :=
    muted c.good (fun q => by rw [chart_wrap q]) (fun s =>
      (c.good.geometry.cd_defining.contDiffAt.comp _ (s.cd c.good)).pow 2)
  let mul : Matrix4 →L[ℝ] Matrix4 →L[ℝ] Matrix4 :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul _ _)).toContinuousLinearMap
  apply (Taped.muted z (Taped.muted u (Taped.muted v (c.metric.narrow _) mul) mul.flip)
     (ContinuousLinearMap.lsmul ℝ ℝ)).congr
  intro q h
  exact filter_all _ => by
    let s := ¡(at_sheet h)
    have eq := (s.cd c.good).continuousAt.eventually
      ((¡c.rigged) _ s.runs.1 s.runs.2)
    filter_upwards [eq, s.back c.good] with t e bk

    change (A (chart D t)).metric - (K (chart D t)).metric =
      D.defining (chart D t) ^ 2 • pull (actual (Ax.polar t) - k.g (Ax.polar t)) (J t)
    rw [e.1.metric, e.2.metric, ← bk]
    unfold Deck.fromNative Coord.pullback pull
    rw [mul_sub, sub_mul, smul_sub]
    rfl

theorem runs_true (h : Ev (x ∈ run D b)) :
    Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) A y) := by
  have o : Ev (0.025 < D.omg x) :=
    h.mono fun v => (c.good.geometry.peel.positive v.1.1 v.2).2
  exact (c.physical x (h.mono fun v => ⟨v.1, (runs_phys c.good v).2⟩)
    (by aprice [o])).mono fun e => e.mono fun _ => And.left

theorem calibrated [InitialAPI] :
    Calibrated (patch D b r) (chart D) A K where
  wrap := .of_forall chart_wrap
  metric := ⟨c.quiet, c.loud⟩
  jac := muted c.good jac_wrap (fun s => (s.cd c.good).jacmat (by simp))
  near h := by
    obtain ⟨p, u, s, n, w⟩ := compact_sheet c.good (at_sheet h)
    have f := c.stock_near ((at_sheet h).mono fun v => v.runs.1) s.runs.1 n
    exact ⟨_, _, f.map_nhds (cd_rawmetric (k := ∞) contDiffAt_id).continuousAt,
      w.map_nhds ((s.cd c.good).jacmat (r := ∞) (by simp)).continuousAt,
      (c.schwarzschild.self_of_nhdsSet p s.runs.1).1.thread.toTimeFrame.sliced, s.det c.good⟩
  rig h := filter_all _ => by
    have s := ¡(at_sheet h)
    have a := ¡(c.runs_true ((at_sheet h).mono fun v => v.runs))
    have k := (¡c.trueAt).filter_mono (nhds_le_nhdsSet s.runs.1)
    have r := (¡c.rigged) _ s.runs.1 s.runs.2
    refine ⟨s.cd c.good, ?_⟩
    filter_upwards [a.eventually_nhds, k.eventually_nhds, r.eventually_nhds] with y a k r
    exact ⟨regular a (r.mono fun _ => And.left), regular k (r.mono fun _ => And.right)⟩

end Freight

omit [SlabAPI] in theorem Lambda [Sparse] (n : ℕ) : m ^ 2 ≲[loss] h ^ n := by price []

namespace Freight

variable (c : Freight D b k actual station K A r)
include c
section
variable [InitialAPI] [BridgeAPI] [DivAPI] [Sparse]

theorem tapes : Tapes (patch D b r) (offset A K ∘ chart D) :=
  c.calibrated.tapes Lambda
end
end Freight

/-! ## A local inverse patch

We pull estimates back through smooth polar lifts. Lifts are chosen
with standard longitude center; when applying to a ray packet this
choice also works on the halo.
-/

section
omit [Request] [Design] [Scene] [SlabAPI]
variable {B : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centering when degrading rates. -/
theorem decenter {u : Fx E} {a a' : Hy ℝ} {r s : Hy (V 4)}
    (hu : TiltAt B a r u x)
    (rs : ∀ i, r i ≲[B] s i) (c : ∀ i, a * r i ≲[B] a' * s i) :
    TiltAt B a' s (fun y => u y - u x) x :=
  .centered_of_pd (hu.mono_rate rs).nz hu.cd fun i =>
    ((hu.pd i).mono_rate rs).mono (c i)

theorem tilt_pass {u : Fx (V 4)} {v : Fx E} {a t : Hy ℝ}
    (hu : AllJetAt B 1 u x) (t1 : 1 ≲[B] t)
    (hv : TiltAt B a (fun _ => t) v (u x)) :
    TiltAt B a (fun _ => t) (v ∘ u) x :=
  hv.comp_coord hv.nz fun i =>
    decenter (TiltAt.unit_iff.mpr (hu.apply i)) (fun _ => t1)
      (fun _ => by simp only [Pi.one_apply]; aprice [t1])

end

def flaw (D : Deck) (x : V 4) : ℝ := |D.mark x| + |x 3|

def liftQ (D : Deck) (z : ℝ) := Ax.polarInv z ∘ D.native

def Centered (D : Deck) (b : Pattern) (z : ℝ) (x : Hy (V 4)) : Prop :=
  |z| ≤ 4 ∧ ∃ p ∈ run D b, Near (𝓝 p) x ∧ D.native p ∈ Ax.polarTarget z

section
omit [Request] [Design] [Scene]

omit [SlabAPI] in
theorem flawless {x} (h : 0 < D.omg x) : gap (D.native x) = flaw D x / D.omg x := by
  have e : D.native x 3 = x 3 / D.omg x := by
    rw [div_eq_inv_mul]
    rfl
  change |R (D.native x) - 3| + |D.native x 3| = _
  rw [Deck.Slab.R_native h, e, div_sub' h.ne', mul_comm (D.omg x), abs_div, abs_div,
      abs_of_pos h, ← add_div]
  rfl

theorem gap_fair (d : D.Good) (h : Ev (x ∈ slab ∧ x 0 ≤ 0.05)) :
    gap (D.native x) ≐ flaw D x := by
  obtain ⟨p, _, n⟩ := SlabAPI.compact_slab.exists_near h.left
  have o : |D.omg x - D.omg p| ≺ 1 := by
    simpa [Real.dist_eq] using near_nhds_iff.mp (n.map_nhds d.geometry.cd_omg.continuous.continuousAt)

  have eq : Ev (gap (D.native x) = flaw D x / D.omg x ∧ 0.025 < D.omg x) :=
    h.mono fun v =>
      let g := d.geometry.peel.positive v.1 v.2
      ⟨flawless g.1.2, g.2⟩
  aprice [eq, o]

theorem center (d : D.Good) (h : Ev (x ∈ run D b)) (g : gap (D.native x) ≺ 1) :
    ∃ z : ℝ, Centered D b z x := by
  obtain ⟨p, f, n⟩ := (compact_run d).exists_near h
  have c : Continuous gap :=
    (Ax.continuous_srad.sub continuous_const).abs.add (continuous_apply _).abs
  have e := (n.map_nhds (runs_chart d f).cd.continuousAt).map_nhds c.continuousAt
  have e0 : gap (D.native p) = 0 := e.unique (near_zero_iff.mpr g)
  obtain ⟨z, b, m⟩ := Ax.exists_target (cylinder (e0.le.trans zero_le_one))
  refine ⟨z, ?_, p, f, n, m⟩
  rcases b with h|h|h|h <;> rw [h] <;>
    exact abs_le.mpr ⟨by linarith [Real.pi_pos, Real.pi_le_four],
      by linarith [Real.pi_pos, Real.pi_le_four]⟩

theorem Centered.target {z} (d : D.Good) (s : Centered D b z x) :
    Ev (D.native x ∈ Ax.polarTarget z) := by
  obtain ⟨_, p, f, n, u⟩ := s
  exact (n.map_nhds (runs_chart d f).cd.continuousAt).open Ax.isOpen_polarTarget u

theorem Centered.cheap {z} (d : D.Good) (s : Centered D b z x) (B : Budget) :
    AllJetAt B 1 (liftQ D z) x := by
  obtain ⟨_, p, f, n, u⟩ := s
  exact .of_near ((Ax.contDiffAt_polarInv u).comp _ (runs_chart d f).cd) n

omit [SlabAPI] in
theorem Centered.shift {z} (s : Centered D b z x) (g : ‖y - x‖ ≺ 1) :
    Centered D b z y := by
  obtain ⟨b, p, f, n, u⟩ := s
  refine ⟨b, p, f, n.trans_dist (near_zero_iff.mpr ?_), u⟩
  simpa only [dist_eq_norm']

theorem liftQ_ok (d : D.Good) {p z} (h : p ∈ run D b) (u : D.native p ∈ Ax.polarTarget z) :
    ContDiffAt ℝ ∞ (liftQ D z) p ∧
    ∀ᶠ y in 𝓝 p, liftQ D z y ∈ Ax.polarDom ∧ Ax.polar (liftQ D z y) = D.native y ∧
      chart D (liftQ D z y) = y := by
  have e := runs_chart d h
  refine ⟨(Ax.contDiffAt_polarInv u).comp _ e.cd, ?_⟩
  filter_upwards [e.cd.continuousAt (Ax.isOpen_polarTarget.mem_nhds u), e.left] with y a l
  have t : Ax.polar (liftQ D z y) = D.native y := Ax.polar_polarInv a
  exact ⟨(Ax.polarInv_maps a).1, t, by rw [chart, Function.comp_apply, t]; exact l⟩

omit [SlabAPI] in
theorem box_of {q : V 4} {z} (a : |z|≤4) (p : q ∈ Ax.polarPatch z)
    (g : normalGap q ≤ 0.9) (t : |q 0 - q 2| < 2) : q ∈ box := by
  have v := abs_lt.mp p.2
  have w := abs_lt.mp t
  unfold normalGap at g
  obtain ⟨l, u⟩ := abs_le.mp a
  have b : |q 2 - 3| ≤ 0.9 := by linarith [abs_nonneg (q 3)]
  have c : |q 3| ≤ 0.9 := by linarith [abs_nonneg (q 2 - 3)]
  constructor <;> intro i <;> fin_cases i <;> simp <;>
    linarith [Real.pi_le_four, abs_le.mp b, abs_le.mp c]
end

namespace Freight

variable (c : Freight D b k actual station K A r)
include c

theorem label_pos : 0 < label (1.8 * b.U) := by
  simpa [show label 0 = 0 by norm_num [label]] using
    SlabAPI.mono_label (show - 4 < (0 : ℝ) by norm_num)
      (show - 4 < 1.8 * b.U by linarith [c.basic.span.1]) (by linarith [c.basic.span.1])

theorem early : D.fore b ⊆ D.early := by
  have d := c.good.delta.1
  obtain ⟨l, u⟩ := c.basic.span
  exact fun _ h => ⟨h.1, h.2.trans
    (SlabAPI.mono_label (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith))
      (by linarith)).le⟩

theorem lifted {z} (h : Ev (x ∈ run D b)) (g : gap (D.native x) ≺ 1)
    (s : Centered D b z x) :
    (patch D b r).At (liftQ D z x) ∧ (normalGap (liftQ D z x) ≐ gap (D.native x)) := by
  have t : Ev (|D.native x 0 - Ax.srad (D.native x)| < 2) :=
    h.mono fun v =>
      show |_ - R _| < 2 by
        rw [← c.good.geometry.ret (runs_phys c.good v)]
        exact (c.good.geometry.early (c.early v.1)).ret_abs
  have u := s.target c.good
  have e : Ev (liftQ D z x ∈ Ax.polarPatch z ∧ Ax.polar (liftQ D z x) = D.native x) :=
    u.mono fun v => ⟨Ax.polarInv_maps v, Ax.polar_polarInv v⟩
  obtain ⟨a, f⟩ := c.toOnRing.lift t g (e.mono fun v => ⟨v.1.1, v.2⟩)
  have p : Ev (normalGap (liftQ D z x) ≤ 0.9) := by aprice [g, f]
  refine ⟨?_, f⟩
  exact filter_all _ => by
    refine ⟨¡a, ?_⟩
    have e := ¡e
    have t := ¡t
    rw [← e.2, Ax.polar_zero, Ax.srad_polar e.1.1] at t
    have sh : Sheet D b x (liftQ D z x) :=
      ⟨¡h, box_of s.1 e.1 ¡p t, e.2.symm⟩
    exact show Sheet D b (chart D (liftQ D z x)) _ by rwa [sh.chart_eq c.good]

theorem unlift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Fx E}
    {a t : Hy ℝ} {z} (h : Ev (x ∈ run D b)) (s : Centered D b z x) (t1 : 1 ≲[loss] t)
    (h' : TiltAt loss a (fun _ => t) (u ∘ chart D) (liftQ D z x)) :
    TiltAt loss a (fun _ => t) u x :=
  (tilt_pass (s.cheap c.good _) t1 h').congr (filter_all _ =>
    (liftQ_ok c.good ¡h ¡(s.target c.good)).2.mono fun _ e => (congrArg u e.2.2).symm)

end Freight

/-! ## Prices through the run

All the way through the cuff, the split offset is affordably bounded.
Even where the potential can be large, low fields stay infinitesimally
close. When separated from the ring by ≳σ≫h we have much better
control: h²/σ at scale σ. This includes the zone used for editing.
-/

def Paid (D : Deck) (b : Pattern) (K A : Fx Raw) (r : Reel) :=
  Tapes (patch D b r) (offset A K ∘ chart D)

structure Light (u : Fx Split) (x : Hy (V 4)) : Prop where
  tilt : TiltAt loss 1 crash u x
  low : ‖hold (u x)‖ ≺ 1

omit [Request] [Design] [Scene] [SlabAPI] in
private theorem hold_lin : IsLinearMap ℝ hold := by poly_fam

omit [SlabAPI] in
theorem light {u : Fx Split} {a t : Hy ℝ}
    (hu : TiltAt loss a (fun _ => t) u x) (ha : a ≺[loss] 1) (s : t ≲[loss] (h ^ 2)⁻¹) :
    Light u x where
  tilt := (hu.mono (by aprice [ha])).mono_rate fun _ => s
  low := by
    have v : ‖hold (u x)‖ ≲[loss] a :=
      (hu.map (hold_lin.mk' _).toContinuousLinearMap).val
    aprice [ha, v]

omit [SlabAPI] in
theorem Light.congr {u v : Fx Split} (l : Light u x) (e : Ev (v =ᶠ[𝓝 x] u)) :
    Light v x where
  tilt := l.tilt.congr e
  low :=
    have z : Ev (‖hold (v x)‖ = ‖hold (u x)‖) := e.mono fun w => by rw [w.eq_of_nhds]
    by aprice [z, l.low]

namespace Freight

variable (c : Freight D b k actual station K A r)
include c

theorem far (hx : Ev (x ∈ D.fore b)) (f : 1 ≲ flaw D x) :
    AllJetAt loss (h ^ 2) (offset A K) x := by
  have e := offset_tilt (t := 1) (by aprice []) (by aprice [hThin])
    (TiltAt.unit_iff.mpr (c.stock hx))
    (TiltAt.unit_iff.mpr (c.away x hx f))
  simpa using TiltAt.unit_iff.mp e

variable (paid : Paid D b K A r)
include paid

theorem full (hx : Ev (x ∈ run D b)) : Light (offset A K) x := by
  have fair := gap_fair c.good (hx.mono fun v => ⟨v.1.1, v.2⟩)
  by_cases g : gap (D.native x) ≺ 1
  · obtain ⟨z, s⟩ := center c.good hx g
    have qr := (c.lifted hx g s).1
    let t : Hy ℝ := (h ^ 2)⁻¹
    have t1 : 1 ≲[loss] t := crash_one 0
    have l : ‖hold (offset A K x)‖ ≲[loss] h ^ 2 :=
      (c.unlift (u := hold ∘ offset A K) hx s t1 (Tapes.soft paid |>.cost qr)).val
    exact ⟨c.unlift hx s t1 (Tapes.high paid |>.cost qr), by aprice [l, hThin]⟩
  · exact light (TiltAt.unit_iff.mpr (c.far (hx.mono fun v => v.1) (by aprice [fair, g])))
      (by aprice [hThin]) (crash_one 0)

theorem dry (hx : Ev (x ∈ run D b)) {σ : Hy ℝ}
    (f : σ ≲[loss] flaw D x) (u : σ ≲[loss] 1) (l : h ≺[loss] σ) :
    TiltAt loss (h ^ 2 / σ) (fun _ => σ⁻¹) (offset A K) x := by
  have t : 1 ≲[loss] σ⁻¹ := by aprice [u, l]
  have fair := gap_fair c.good (hx.mono fun v => ⟨v.1.1, v.2⟩)
  by_cases g : gap (D.native x) ≺ 1
  · obtain ⟨z, s⟩ := center c.good hx g
    obtain ⟨qr, v⟩ := c.lifted hx g s
    have w : σ ≲[loss] width (liftQ D z x) := by unfold width; aprice [f, fair, l, v]
    apply c.unlift hx s t
    have a := (Tapes.high paid).away qr (by aprice [w, l])
    exact (a.mono (by simp only [Level.soft]; aprice [w, l])).mono_rate fun i =>
      by aprice [qr.slope_cost i, w, l]
  · exact .of_all ((c.far (hx.mono fun v => v.1) (by aprice [fair, g])).mono
      (by aprice [l, u])) (fun _ => t)

end Freight

/-! ## Peel coordinates: zone, bead, and side -/

omit [SlabAPI] in
theorem tick_pos [UIdx] : 0 < nick := Real.rpow_pos_of_pos h_pos _

omit [SlabAPI] in
theorem nib_pos [UIdx] : 0 < nib := mul_pos (by norm_num) tick_pos

omit [SlabAPI] in
theorem small :
    Ev (0 < nick) ∧ (nick ≺[loss] 1) ∧ (h ≺[loss] nick ^ 100) ∧
    Ev (0 < nib) ∧ (nib ≐ nick) := by
  refine ⟨.of_forall tick_pos, ?_, ?_, .of_forall nib_pos, ?_⟩
  · unfold nick peelPower; aprice [hThin]
  · unfold nick peelPower; aprice [hThin]
  · unfold nib; aprice []

theorem short_time (d : D.Good) [UIdx] {x} (h : x ∈ D.short) : x 0 ≤ 0.05 := by
  have : 0 < nick := tick_pos
  linarith [d.geometry.peel.star.2, h.2]

omit [SlabAPI] in
theorem bead_short [UIdx] {x} (h : x ∈ D.bead) : x ∈ D.short :=
  ⟨h.1, by linarith [h.2.1.2, show 0 < nick from tick_pos]⟩

omit [SlabAPI] in
theorem missed [UIdx] (d : D.Good) {x} (h : x ∈ D.short) (p : -4 * nib ≤ D.phase x) :
    0.01 * nick ≤ flaw D x := by
  obtain ⟨a, ⟨l, _⟩, b, ⟨i, j⟩, e⟩ := Deck.Slab.mark_all d h.1
  unfold nib at p
  unfold flaw
  nlinarith [h.2, neg_le_abs (D.mark x), abs_nonneg (x 3), show 0 < nick from tick_pos]

omit [Request] [Design] [Scene] in
theorem side_low (d : D.Good) {x} (h : D.side x ≤ 6) : D.phase x ≤ -0.014 := by
  have v := (d.geometry.side_le (show (6 : ℝ) ∈ Icc 0 6 by constructor <;> norm_num) x).mp h
  unfold Deck.gate at v
  linarith [Deck.Slab.nn x]

theorem side_phase (d : D.Good) :
    Ev (∀ x, D.side x ≤ 6 → D.phase x ≤ -4 * nib) := by
  have t : Ev (-0.014 ≤ -4 * nib) := by aprice [small]
  exact t.mono fun z _ s => (side_low d s).trans z

theorem side_far (d : D.Good) (y : Ev (x ∈ slab ∧ D.side x ≤ 6 ∧ D.star - 3 * nick ≤ x 0)) :
    1 ≲ flaw D x := by
  have t : Ev (nick ≤ 1e-8) := by aprice [small]
  have f : Ev (1e-5 ≤ flaw D x) := filter_all _ => by
    obtain ⟨s, u, v⟩ := ¡y
    obtain ⟨a, ⟨l, h⟩, b, ⟨i, _⟩, e⟩ := Deck.Slab.mark_all d s
    have lo : -1e-7 ≤ x 0 - D.star := by linarith [¡t]
    unfold flaw
    nlinarith [side_low d u, le_abs_self (D.mark x), abs_nonneg (x 3)]
  aprice [f]

omit [SlabAPI] in
theorem bead_tiny (h : Ev (x ∈ D.bead)) : gap (D.native x) ≺ 1 := by
  have z : Ev (0 ≤ gap (D.native x) ∧ gap (D.native x) ≤ nick ^ (1.5 : ℝ)) :=
    h.mono fun v => ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), v.2.2⟩
  aprice [z, small]

theorem bead_phase (d : D.Good) (h : Ev (x ∈ D.bead)) : Ev (D.phase x ≤ -4 * nib) := by
  have fair := gap_fair d (h.mono fun v => ⟨v.1, short_time d (bead_short v)⟩)
  have z : Ev (0 ≤ gap (D.native x) ∧ gap (D.native x) ≤ nick ^ (1.5 : ℝ)) :=
    h.mono fun v => ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), v.2.2⟩
  have u : Ev (flaw D x < 0.01 * nick) := by aprice [fair, z, small]
  exact filter_all _ => le_of_not_ge fun p => (¡u).not_ge (missed d (bead_short ¡h) p)

namespace Freight

variable (c : Freight D b k actual station K A r)
include c

theorem bead_run (h : Ev (x ∈ D.bead)) : Ev (x ∈ run D b) :=
  filter_all _ =>
    ⟨⟨(¡h).1, (¡(bead_phase c.good h)).trans
      ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) nib_pos.le).trans c.label_pos.le)⟩,
     short_time c.good (bead_short ¡h)⟩

theorem zone_run (h : Ev (x ∈ D.zone)) : Ev (x ∈ run D b) := by
  have t : Ev (nib / 2 ≤ label (1.8 * b.U)) := by aprice [c.label_pos, small]
  exact filter_all _ => ⟨⟨(¡h).1.1, (¡h).2.2.trans ¡t⟩, short_time c.good (¡h).1⟩

/-- Ready for the edits. -/
theorem purlin (paid : Paid D b K A r) : Purlin D K A where
  trueAt := by
    simp only [eventually_nhdsSet_iff_forall, ev_forall, ev_imp]
    exact fun _ h => c.runs_true (c.zone_run h)
  tilt x hx := by
    have y := c.zone_run hx
    have f : Ev (0.01 * nick ≤ flaw D x) := hx.mono fun v => missed c.good v.1 v.2.1
    have u := c.dry paid y (σ := nick) (by aprice [small, f]) (by aprice [small])
      (by aprice [small])
    have t : 1 ≲[loss] nick⁻¹ := by aprice [small]
    exact (tilt_of_offset t (by aprice [small, hThin])
      (.of_all (c.stock y.left) (fun _ => t)) u).mono
      (by unfold nick peelPower; aprice [hThin])

end Freight

end

/-! ## Negligibility at a point -/

variable [Request] [Design] [Scene]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy (V 4)} {u v : Fx E}

def Ash (u : Fx E) (x : Hy (V 4)) := ∀ n : ℕ, TiltAt loss (h ^ n) crash u x

namespace Ash

theorem jet (a : Ash u x) (n : ℕ) : AllJetAt loss (h ^ n) u x := crash_rapid a n

theorem of_jet (a : ∀ n : ℕ, AllJetAt loss (h ^ n) u x) : Ash u x :=
  fun n => .of_all (a n) crash_one

theorem tilt (a : Ash u x) : TiltAt loss 1 crash u x := by simpa using a 0

theorem zero : Ash (0 : Fx E) x := fun _ => .zero crash_ne

theorem congr (a : Ash u x) (e : Ev (v =ᶠ[𝓝 x] u)) : Ash v x := fun n => (a n).congr e

theorem add (a : Ash u x) (b : Ash v x) : Ash (u + v) x := fun n => (a n).add (b n)

theorem sub (a : Ash u x) (b : Ash v x) : Ash (u - v) x := fun n => (a n).sub (b n)

theorem smul (a : Ash u x) {g : Fx ℝ} (hg : TiltAt loss 1 crash g x) :
    Ash (fun y => g y • u y) x :=
  fun n => by simpa using hg.smul (a n)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map (a : Ash u x) (L : E →L[ℝ] F) : Ash (fun y => L (u y)) x :=
  fun n => (a n).map L

theorem post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : F × E → E} (a : Ash u x) (hf : Graded f) (z : ∀ y, f (y, 0) = 0)
    {g : Fx F} (hg : TiltAt loss 1 crash g x) :
    Ash (fun y => f (g y, u y)) x := by
  intro n
  have t : TiltAt loss (h ^ n) crash (fun y => (g y, u y) - (g y, (0 : E))) x := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact (TiltAt.zero crash_ne).prodMk (a n)
  simpa [z] using hf.diff (hg.prodMk a.tilt) (hg.prodMk (.zero crash_ne)) t

end Ash
end

/-! ### The residual in either split convention -/

section

def uns (u : V 4 → Raw) : V 4 → Res := fun x => unsplitAt u x 0

def fromT (p : Split × Res) : Res := toUnsplit p.1.a (toDiv (-p.1.a) p.2)
def toT (p : Split × Res) : Res := toDiv p.1.a (toUnsplit (-p.1.a) p.2)

omit [Request] [Design] [Scene] in
theorem fromT_gr : Graded fromT := by intro X T g h; poly_fam; exact h

omit [Request] [Design] [Scene] in
theorem toT_gr : Graded toT := by intro X T g h; poly_fam; exact h

variable [DivAPI]

omit [Request] [Design] [Scene] in
theorem prep_T {u v : V 4 → Raw} {x}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (prep u v) y) :
    Tube.T (prep u v) x = toT (prep u v x, uns u x) := by
  simp only [uns, toT, ← prep_unsplit h, toUnsplit_neg]
  exact (DivAPI.toDiv_res _ _ _).symm

omit [Request] [Design] [Scene] in
theorem T_uns {u : V 4 → Split} {x} (h : ContDiffAt ℝ ∞ u x) :
    uns (raw u) x = fromT (u x, Tube.T u x) := by
  simp only [fromT, Tube.T, resDivAt, ← DivAPI.toDiv_res, toDiv_neg]
  refine DivAPI.unsplit_raw (h.of_le (by decide)) ?_ _
  change ContDiffAt ℝ 2 (fun y => (u y).2.2.2) x
  exact h.snd.snd.snd.of_le (by decide)

theorem Ash.uns {u : Fx Split} {x : Hy (V 4)}
    (a : Ash (Tube.T u) x) (t : TiltAt loss 1 crash u x)
    (cd : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)) :
    Ash (uns (raw u)) x :=
  (a.post fromT_gr (fun _ => by simp [fromT, toDiv_zero, toUnsplit_zero]) t).congr
    (cd.mono fun e => e.mono fun _ => T_uns)

end

/-! ## Packing a shipment

Here we set up the data as we'll carry them into the tube
(with parameter type). The edits came in by `Sortie`; for
convenience `Package` also takes the ray charts `Optics`.
-/

class Package where
  P : Type
  [space : TopologicalSpace P]
  [compact : CompactSpace P]
  [nonempty : Nonempty P]
  D : Deck
  b : Pattern
  k : Hy KCore
  actual : Hy Chamber.Field
  station : Hy Chamber.Field
  boost : Hy Chamber.Field
  K : Fx Raw
  A : Fx Raw
  r : Reel
  probe : Hy (P → V 4 → Raw)
  f : Hy (P → V 4 → Raw)
  w : Hy (P → V 4 → Raw)
  radius : ℝ
  F : Hy (P → Bool → V 4 → V 4)
  load : Freight D b k actual station K A r
  paid : Paid D b K A r
  scout : Scout D b probe
  sortie : Sortie D b k boost K A probe f w
  optics : Optics D b f r.spin radius F

attribute [instance_reducible] Package.space
attribute [instance] Package.space Package.compact Package.nonempty

namespace Package

variable [Package]

section
variable [UIdx]

/-- Preparation region: before peel, and including a permanent known side. -/
def cuff : Set (V 4) :=
  D.short ∪ {x ∈ slab | D.side x ≤ 6}

def H (p : P) (x : V 4) : Raw :=
  if D.phase x ≤ -2.55 * nib then A x else w p x

def J (p : P) := prep (H p) (f p)

def refS (p : P) := @Raw.toSplit ∘ f p

def drift (p : P) := offset (H p) (f p)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Around (x : V 4) (g : P → V 4 → E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ p, TendsCAt ∞ (𝓝 p) g (g p) y

namespace Around

variable {x : V 4} {g t : P → V 4 → E}

theorem of_runs {s} (h : Runs g s) (x : V 4) (m : x ∈ s) : Around x g :=
  h.filter_mono (nhds_le_nhdsSet m)

theorem cd (h : Around x g) (p : P) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (g p) y :=
  h.mono fun _ v => (v p).contDiffAt

theorem const {f : V 4 → E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    Around x (fun _ => f) :=
  h.mono fun _ v _ => v.tendsCAt

theorem congr (h : Around x g) (e : ∀ᶠ y in 𝓝 x, ∀ p, t p y = g p y) : Around x t := by
  unfold Around
  filter_upwards [h, e.eventually_nhds] with y a z p
  exact (a p).congr
    ((tendsto_snd.eventually z).mono fun _ v => (v _).symm)
    (z.mono fun _ v => (v _).symm)

theorem add (h : Around x g) (i : Around x t) : Around x (g + t) :=
  (h.and i).mono fun _ v p => (v.1 p).add (v.2 p)

theorem sub (h : Around x g) (i : Around x t) : Around x (g - t) :=
  (h.and i).mono fun _ v p => (v.1 p).sub (v.2 p)

theorem smul {u : P → V 4 → ℝ} (h : Around x u) (i : Around x t) :
    Around x (fun p y => u p y • t p y) :=
  (h.and i).mono fun _ v p => (v.1 p).smul (v.2 p)

theorem pre {z : V 4 → V 4} (h : Around (z x) g) (i : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ z y) :
    Around x (fun p => g p ∘ z) :=
  (i.and (i.self_of_nhds.continuousAt.eventually h)).mono fun _ v p =>
    v.1.tendsCAt.andThen (v.2 p)

theorem zero : Around x (0 : P → V 4 → E) :=
  .const (.of_forall fun _ => contDiffAt_const)

end Around
end

theorem cuff_slab [UIdx] : cuff ⊆ slab :=
  fun _ v => v.elim (·.1) (·.1)

variable {x : Hy (V 4)} {p : Hy P}

theorem around_f (h : Ev (x ∈ slab)) : Ev (Around x f) :=
  filter_all _ => .of_runs ¡sortie.raft.runs _ ¡h

theorem around_ref (h : Ev (x ∈ slab)) : Ev (Around x refS) := by
  let L := (promote_lin.mk' _).toContinuousLinearMap
  exact (around_f h).mono fun v => v.mono fun _ a p =>
    (a p).andThen L.contDiff.contDiffAt.tendsCAt

theorem f_true (h : Ev (x ∈ slab)) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 x, TrueAt 0 (f p) y) :=
  filter_all _ => ((¡sortie.raft.solves).filter_mono (nhds_le_nhdsSet ¡h)).mono fun _ z => z p

theorem ref_T [DivAPI] (h : Ev (x ∈ slab)) (p : Hy P) :
    Ev (∀ᶠ y in 𝓝 x, Tube.T (refS p) y = 0) := by
  exact (f_true h p).mono fun v => v.eventually_nhds.mono fun y w => by
    have : refS p = prep (f p) (f p) := funext fun z => (prep_self _ z).symm
    rw [this]
    exact (resDiv_zero _ _ _).mpr (prep_res w (w.mono fun _ z => z.cd))

def Low (x : Hy (V 4)) : Prop :=
  Ev (x ∈ slab ∧ D.phase x ≤ -2.6 * nib)

def High (x : Hy (V 4)) : Prop :=
  Ev (x ∈ D.short ∧ -2.6 * nib ≤ D.phase x)

variable [SlabAPI]

theorem low_side (s : Ev (x ∈ slab ∧ D.side x ≤ 6)) : Low x :=
  filter_all _ =>
    ⟨(¡s).1, ((¡(side_phase load.good)) _ (¡s).2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) nib_pos.le)⟩

theorem split (h : Ev (x ∈ cuff)) : Low x ∨ High x := by
  rcases ev_or.mp h with e|e
  · rcases ev_or.mp (show Ev (D.phase x ≤ -2.6 * nib ∨ -2.6 * nib ≤ D.phase x) from
      .of_forall (le_total _ _)) with i|i
    · exact .inl (filter_all _ => ⟨(¡e).1, ¡i⟩)
    · exact .inr (filter_all _ => ⟨¡e, ¡i⟩)
  · exact .inl (low_side e)

theorem Low.fore (h : Low x) : Ev (x ∈ D.fore b) :=
  h.mono fun e => ⟨e.1, e.2.trans
    ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) nib_pos.le).trans load.label_pos.le)⟩

theorem Low.run (h : Low x) (s : Ev (x ∈ D.short)) : Ev (x ∈ run D b) :=
  filter_all _ => ⟨¡h.fore, short_time load.good ¡s⟩

theorem Low.H_eq (h : Low x) : Ev (∀ᶠ y in 𝓝 x, ∀ p, H p y = A y) :=
  h.mono fun e => (load.good.geometry.continuous_phase.continuousAt.eventually
    (gt_mem_nhds (e.2.trans_lt
      (mul_lt_mul_of_pos_right (show (-2.6 : ℝ)< -2.55 by norm_num) nib_pos)))).mono
    fun _ lt _ => ite_eq_left lt.le

omit [SlabAPI] in
theorem Low.f_eq (h : Low x) : Ev (∀ᶠ y in 𝓝 x, ∀ p, f p y = K y) :=
  filter_all _ => (¡sortie.minus).filter_mono (nhds_le_nhdsSet (s := {x ∈ slab | D.phase x ≤ -2 * nib})
    ⟨(¡h).1, (¡h).2.trans (mul_le_mul_of_nonneg_right (by norm_num) nib_pos.le)⟩)

theorem High.H_eq (h : High x) : Ev (∀ᶠ y in 𝓝 x, ∀ p, H p y = w p y) :=
  filter_all _ => by
    have e := ¡h
    rcases lt_or_ge (-2.55 * nib) (D.phase x) with lt|ge
    · exact (load.good.geometry.continuous_phase.continuousAt.eventually (lt_mem_nhds lt)).mono
        fun _ u _ => ite_eq_right u.not_ge
    · have t : x ∈ D.splice :=
        ⟨e.1, (mul_le_mul_of_nonneg_right (by norm_num) nib_pos.le).trans e.2,
          ge.trans (mul_le_mul_of_nonneg_right (by norm_num) nib_pos.le)⟩
      filter_upwards [(¡sortie.agrees).filter_mono (nhds_le_nhdsSet t)] with y a p
      unfold H
      split
      · exact (a p).symm
      · rfl

theorem around_H (h : Ev (x ∈ cuff)) : Ev (Around x H) := by
  rcases split h with l|u
  · exact filter_all _ => (Around.const
      (((¡load.fine).filter_mono (nhds_le_nhdsSet ¡l.fore)).mono fun _ z => z.1.cd)).congr ¡l.H_eq
  · exact filter_all _ => (Around.of_runs ¡sortie.runs _ (¡u).1).congr ¡u.H_eq

theorem around_J (h : Ev (x ∈ cuff)) : Ev (Around x J) :=
  filter_all _ =>
    ((¡(around_H h)).and ¡(around_f (h.mono fun v => cuff_slab v))).mono fun _ z p =>
      prep_family (z.1 p) (z.2 p)

theorem around_drift (h : Ev (x ∈ cuff)) : Ev (Around x drift) :=
  filter_all _ => (¡(around_J h)).sub ¡(around_ref (h.mono fun v => cuff_slab v))

theorem Low.H (h : Low x) (p : Hy P) : Ev (Package.H p =ᶠ[𝓝 x] A) :=
  h.H_eq.mono fun e => e.mono fun _ z => z p

omit [Request] [Design] [Scene] [Package] [SlabAPI] in
theorem offset_congr {u v t z : V 4 → Raw} {x}
    (h : u =ᶠ[𝓝 x] t) (g : v =ᶠ[𝓝 x] z) : offset u v =ᶠ[𝓝 x] offset t z := by
  filter_upwards [h.eventuallyEq_nhds, g.eventuallyEq_nhds] with y h g
  unfold offset
  rw [prep_congr h g, g.eq_of_nhds]

theorem Low.offset (h : Low x) (p : Hy P) : Ev (drift p =ᶠ[𝓝 x] offset A K) :=
  filter_all _ => by
    have v : f p =ᶠ[𝓝 x] K := (¡h.f_eq).mono fun _ z => z p
    exact offset_congr ¡(h.H p) v

theorem High.He (h : High x) (p : Hy P) : Ev (H p =ᶠ[𝓝 x] w p) :=
  h.H_eq.mono fun e => e.mono fun _ z => z p

theorem H_short (s : Ev (x ∈ D.short)) (p : Hy P) : Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) (H p) y) := by
  rcases split (s.mono fun v => .inl v) with l|u
  · exact filter_all _ =>
      ((¡(load.runs_true (l.run s))).and (¡(l.H p)).eventuallyEq_nhds).mono
        fun _ z => z.1.congr z.2
  · exact filter_all _ => by
      have s' : x ∈ {x ∈ D.short | -2.7 * nib ≤ D.phase x} :=
        ⟨¡s, (mul_le_mul_of_nonneg_right (by norm_num) nib_pos.le).trans (¡u).2⟩
      filter_upwards [(¡sortie.plus).filter_mono (nhds_le_nhdsSet s'),
        (¡(u.He p)).eventuallyEq_nhds] with y g e
      exact (g p).congr e

end Package

/-! ## Price of the drift

It's light throughout. And off a smaller core (flaw ≥ nick²)
we have strictly better than the required calm estimate.
-/

def chill [UIdx] : V 4 := fun _ => (nick ^ 2)⁻¹

abbrev Cold (u : Fx Split) (x : Hy (V 4)) :=
  TiltAt loss (h ^ (1.995 : ℝ)) chill u x

theorem Cold.light {u : Fx Split} {x : Hy (V 4)} (a : Cold u x) : Light u x :=
  Peel.light (t := (nick ^ 2)⁻¹) a (by aprice [hThin]) (by aprice [small, hThin])

namespace Package
variable [Package] {x : Hy (V 4)}

theorem tilt_f (s : Ev (x ∈ slab)) (p : Hy P) :
    TiltAt loss 1 (fun _ => nick⁻¹) (f p) x :=
  ((sortie.raft.steady p x s).tilt (by aprice [small])).mono_budget (Budget.base_le _)

theorem ref_tilt (s : Ev (x ∈ slab)) (p : Hy P) :
    TiltAt loss 1 (fun _ => nick⁻¹) (refS p) x :=
  (tilt_f s p).map (promote_lin.mk' _).toContinuousLinearMap

variable [SlabAPI]

theorem High.cold (e : High x) (p : Hy P) : Cold (drift p) x := by
  have t := offset_tilt (by aprice [small]) (by unfold nick peelPower; aprice [hThin])
    (tilt_f e.left.left p) (sortie.tilt_w p x e.left)
  exact (((t.mono (by unfold nick peelPower; aprice [hThin])).mono_rate fun i =>
    by unfold chill; aprice [small])).congr
    ((e.He p).mono fun z => offset_congr z .rfl)

theorem cold_short (s : Ev (x ∈ D.short)) (g : nick ^ 2 ≲[loss] flaw D x) (p : Hy P) :
    Cold (drift p) x := by
  rcases split (x := x) (s.mono fun v => .inl v) with l|u
  · exact ((load.dry paid (l.run s) g (by aprice [small]) (by aprice [small])).mono
      (by unfold nick peelPower; aprice [hThin])).congr (l.offset p)
  · exact u.cold p

theorem cold_late (s : Ev (x ∈ slab ∧ D.side x ≤ 6 ∧ D.star - 3 * nick ≤ x 0)) (p : Hy P) :
    Cold (drift p) x :=
  let l : Low x := low_side (s.mono fun v => ⟨v.1, v.2.1⟩)
  ((TiltAt.of_all (load.far l.fore (side_far load.good s))
    (fun _ => by unfold chill; aprice [small])).mono (by aprice [hThin])).congr (l.offset p)

theorem drift_light (h : Ev (x ∈ cuff)) (p : Hy P) : Light (drift p) x := by
  by_cases s : Ev (x ∈ D.short)
  · rcases split h with l|u
    · exact (load.full paid (l.run s)).congr (l.offset p)
    · exact (u.cold p).light
  · have late : Ev (x ∈ slab ∧ D.side x ≤ 6 ∧ D.star - 3 * nick ≤ x 0) :=
      filter_all _ => by
        have n := ¡(ev_not.mpr s)
        obtain ⟨y, z⟩ := (¡h).resolve_left n
        refine ⟨y, z, le_of_not_gt fun lt => n ⟨y, ?_⟩⟩
        linarith [show 0 < nick from tick_pos]
    exact (cold_late late p).light

omit [SlabAPI] in
theorem J_ref [UIdx] (p : P) : J p = refS p + drift p :=
  funext fun _ => (add_sub_cancel _ _).symm

theorem J_tilt (s : Ev (x ∈ cuff)) (p : Hy P) : TiltAt loss 1 crash (J p) x :=
  (((ref_tilt (s.mono fun v => cuff_slab v) p).mono_rate (S := crash)
     (fun _ => by unfold crash; aprice [small, hThin])).add (drift_light s p).tilt).congr
    (.of_forall ((J_ref p).eventuallyEq))

/-! ## The residual of J -/

variable [DivAPI]

theorem T_eq (s : Ev (x ∈ cuff)) (p : Hy P) :
    Ev (Tube.T (J p) =ᶠ[𝓝 x] (fun y => toT (J p y, uns (H p) y))) :=
  (around_J s).mono fun z => (z.cd p).eventually_nhds.mono fun _ c => prep_T c

theorem T_exact (s : Ev (x ∈ cuff)) (p : Hy P)
    (t : Ev (∀ᶠ y in 𝓝 x, TrueAt (m ^ 2) (H p) y)) :
    Ev (Tube.T (J p) =ᶠ[𝓝 x] 0) :=
  filter_all _ => by
    filter_upwards [¡(T_eq s p), ¡t] with y e u
    change Tube.T _ _ = 0
    rw [e]
    simp [uns, u.exact.eqn, toT, toUnsplit_zero, toDiv_zero]

theorem T_short (s : Ev (x ∈ D.short)) (p : Hy P) :
    Ev (Tube.T (J p) =ᶠ[𝓝 x] 0) :=
  T_exact (s.mono fun v => .inl v) p (H_short s p)

theorem T_side (s : Ev (x ∈ slab ∧ D.side x ≤ 6)) (p : Hy P)
    (o : Ev (0 < D.omg x)) (i : 1 ≲[poly] D.omg x) :
    Ev (Tube.T (J p) =ᶠ[𝓝 x] 0) :=
  T_exact (s.mono fun v => .inr v) p
    (filter_all _ =>
      ((¡(load.physical _ ((low_side s).fore.and o) i)).and
        (¡((low_side s).H p)).eventuallyEq_nhds).mono fun _ z => z.1.1.congr z.2)

theorem T_ash (s : Ev (x ∈ cuff)) (p : Hy P) : Ash (Tube.T (J p)) x := by
  rcases ev_or.mp s with e|e
  · exact Ash.zero.congr (T_short e p)
  · have l := low_side e
    have a : Ash (uns (H p)) x :=
      (Ash.of_jet (fun n => (load.defect x l.fore n).1)).congr
        ((l.H p).mono fun z => z.eventuallyEq_nhds.mono fun _ w => unsplitAt_congr w 0)
    exact (a.post toT_gr (fun _ => by simp [toT, toUnsplit_zero, toDiv_zero])
      (J_tilt s p)).congr (T_eq s p)

end Package

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel
