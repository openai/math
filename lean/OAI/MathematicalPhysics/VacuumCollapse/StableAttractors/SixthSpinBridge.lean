module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpin -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FrameSpin -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spin bridge to Wave Einstein transport

All statements are given with raw fields `pack ∘ g`; when
`g = ER.tensor f`, this is `f` by `ER.pack_unpack`.
Notably `spin_eq_raw`: the raw angular rate (`Raw.spin`) in Gram
axes with radial drift still reads `spin` times time-speed. We
handle non-unit time speed and the drift simultaneously by
linearity in the tangent, after the special case (`spin_axis`)
where we also need skew symmetry to exchange the two axes.

Along-path bridges to `ER.HamAt` and raw spin are in
`Coord.NullAt` and `Ray.AlongAt`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Cyl

open scoped Accelerate FastAdditive
open Ray Set Filter Topology
open ER

theorem screenPair_screen {g : Mat 4} (hg : Temporal g) {p : X 3} (hp : p 0 ≠ 0) (r : ℝ) :
    Raw.Screen (pack g) (X.cons r p) (screenPair g p) := /-impl-/ by
  refine ⟨screenPair_dot _ hp r, fun i j => ?_⟩
  change Mat.bil (unpack (pack g)) _ _ = _
  rw [unpack_pack_eq hg.lorentz.symm]
  exact screenPair_ortho hg p i j

variable {g : GField} {I : Set ℝ} {s : ℝ}

open ER.FrameSpin -- internal

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.NullAt.er {x p : ℝ → X 4} {a : ℝ}
    (h : Coord.NullAt g x p a I s) (hg : MetricAt 1 g (x s)) (hp : p s ≠ 0) :
    ER.HamAt I s (fun t => pack (g (x t))) p (grad4 (pack ∘ g) (x s)) a := /-impl-/ by
  have hu : unpack (pack (g (x s))) = g (x s) := (unpack_ev hg).eq_of_nhds
  refine ⟨?_, hp, ?_, ?_, ?_⟩
  · rw [hu]; exact hg.det
  · rw [Raw.quad, bil_eq, invTen_unpack, hu]
    exact h.null
  · have hd := (diff_pack hg.reg.diff1).hasFDerivAt.comp_hasDerivWithinAt s h.deriv
    rw [map_smul, fderiv_eq_sum] at hd
    rw [Raw.gDrift, mv_eq, invTen_unpack, hu]
    exact hd
  · have he :
        Raw.freqDrift (invTen (pack (g (x s)))) (grad4 (pack ∘ g) (x s)) (p s) =
          (Coord.fullRhs g (x s, p s)).2 := by
      funext i
      rw [Raw.freqDrift, mv_eq, invTen_unpack, hu, bil_eq, Coord.fullRhs_snd hg, grad4,
        ← pd_unpack, pd_congr (f := fun x => unpack ((pack ∘ g) x)) i (unpack_ev hg)]
      rw [half, map_div₀, map_one, map_ofNat, one_div, inv_mul_eq_div]
    rw [zero_smul, add_zero, he]
    exact (Coord.hamAt_iff.mp h.toHamAt).snd

-- begin internal

private def evt : ℝ × Phase 3 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).prod
      ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)))

private def axes (g : GField) (w : ℝ × Phase 3) : Basis2 ℝ :=
  screenPair (g (evt w)) w.2.2

private theorem diff_axes {w : ℝ × Phase 3} (hg : TemporalAt 1 g (evt w))
    (hp : w.2.2 0 ≠ 0) : DifferentiableAt ℝ (axes g) w := by
  have h : DifferentiableAt ℝ (fun z => (g (evt z), z.2.2)) w :=
    (hg.smooth.diff1.comp w evt.differentiableAt).prodMk differentiableAt_snd.snd
  exact ((screenPair_cAt hg.temporal hp).diff le_top).comp w h

private def axisD (g : GField) (w v : ℝ × Phase 3) (i : Fin 2) : X 4 :=
  fderiv ℝ (axes g) w v i + (conn g (evt w) (evt v)).mv (axes g w i)

private theorem skew_axes {w : ℝ × Phase 3} (hg : TemporalAt 1 g (evt w))
    (hp : w.2.2 0 ≠ 0) (v : ℝ × Phase 3) :
    (g (evt w)).bil (axes g w 0) (axisD g w v 1) =
      -(g (evt w)).bil (axes g w 1) (axisD g w v 0) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ → ℝ × Phase 3, HasDerivAt q v 0 ∧ w = q 0 :=
    ⟨_, hasDerivAt_affine w v 0, by simp⟩
  let w := q 0
  have hx := evt.hasFDerivAt.comp_hasDerivAt 0 hq
  have ha := (diff_axes hg hp).hasFDerivAt.comp_hasDerivAt 0 hq
  have hd (i) : Coord.CovAt g (evt w) (evt v) (fun t => axes g (q t) i)
      (axisD g w v i) univ 0 := by
    rw [Coord.CovAt, axisD, show q 0 = w from rfl, add_sub_cancel_right]
    exact (hasDerivAt_pi.mp ha i).hasDerivWithinAt
  have hb := hasDerivWithinAt_univ.mp
    ((hd 0).bil (q := evt ∘ q) (hd 1) hg.metricAt hx.hasDerivWithinAt)
  have he := hx.continuousAt.eventually (hg.eventually (by decide))
  have ht := hb.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    (he.mono fun _ h => screen_orth h.temporal _))
  exact (eq_neg_of_add_eq_zero_right ht).trans (congrArg Neg.neg
    (hg.temporal.lorentz.symm.bil ..))

private theorem spin_axis {t : ℝ} {z : Phase 3} (hg : TemporalAt 1 g (event t z))
    (hp : z.2 0 ≠ 0) (κ : ℝ) :
    (g (evt (t, z))).bil (axes g (t, z) 0) (axisD g (t, z) (1, drive g κ t z) 1) =
      spin g t z := by
  rw [skew_axes (w := (t, z)) hg hp, spin_eq hg hp κ, axisD,
    show (conn g _ _).mv _ = _ from funext (conn_mv g _ _ _)]
  have h := DFunLike.congr_fun (fderiv_apply (diff_axes (w := (t, z)) hg hp) 0) (1, drive g κ t z)
  change _ = fderiv ℝ (axes g) _ _ 0 at h
  rw [← h]
  rfl

private theorem axisD_combo (g : GField) (w u v : ℝ × Phase 3) (d : ℝ) (i : Fin 2) :
    axisD g w (u + d • v) i = axisD g w u i + d • axisD g w v i := by
  unfold axisD
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul, conn_add, conn_smul,
    Mat.add_mv, Mat.smul_mv, add_add_add_comm, smul_add]

-- end internal

/-- Pointwise spin conversion for arbitrary time speed and radial momentum rate. -/
theorem spin_eq_raw {t : ℝ} {z : Phase 3} (hg : TemporalAt 1 g (event t z))
    (hz : z.2 0 ≠ 0) (d ν : ℝ) :
    let x := event t z
    let A := pack (g x)
    let v := d • rhs g 0 t z + (0, ν • z.2)
    let e (p : ℝ × Phase 3) := screenPair (g (event p.1 p.2)) p.2.2
    let σ := d * tick g 0 t z
    d * spin g t z =
      Raw.spin A (invTen A) (grad4 (pack ∘ g) x) (σ • Ray.momentum g 0 t z)
        (e (t, z)) (fderiv ℝ e (t, z) (d, v)) := /-impl-/ by
  intro x A v e σ
  have he :
      (d, v) = (1, drive g ν t z) + (d - 1) • (1, drive g 0 t z) := by
    refine Prod.ext ?_ ?_
    · simp
    · change v = drive g ν t z + (d - 1) • drive g 0 t z
      rw [drive, drive, zero_smul, Prod.mk_zero_zero, add_zero, add_right_comm,
        sub_smul, one_smul, add_sub_cancel]
  have hv : (g x).inv.mv (σ • Ray.momentum g 0 t z) = evt (d, v) := by
    have hz' : z.2 ≠ 0 := fun h => hz (congrFun h 0)
    rw [Mat.mv_smul]
    unfold σ
    rw [mul_smul]
    change d • (clock _ 0 _ • vel _ 0 _) = X.cons d (d • _ + 0)
    rw [← rhs_base hg hz', add_zero, event, ← X.cons_smul, mul_one]
  change _ = FrameSpin.omega g x (σ • Ray.momentum g 0 t z) (e (t, z)) _
  rw [omega_conn hg.metricAt, hv]
  change _ = (g (evt (t, z))).bil (axes g (t, z) 0) (axisD g (t, z) (d, v) 1)
  rw [he, axisD_combo, Mat.bil_add_right, Mat.bil_smul_right, spin_axis hg hz, spin_axis hg hz,
    sub_smul, one_smul, add_sub_cancel]
  rfl

variable {T : ℝ → ℝ} {y : ℝ → Phase 3} {d : ℝ}
  (h : AlongAt g 0 T y d I s)

include h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.AlongAt.er :
    let x t := event (T t) (y t)
    ER.HamAt I s (fun t => pack (g (x t))) (fun t => Ray.momentum g 0 (T t) (y t))
      (grad4 (pack ∘ g) (x s)) (d * tick g 0 (T s) (y s)) := /-impl-/ by
  intro _
  refine h.nullAt.er (h.good.metric.of_le (by decide)).metricAt ?_
  intro he
  apply h.good.snd_ne
  simpa [Ray.momentum, cov] using congrArg X.tail he

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.AlongAt.screen (hp : (y s).2 0 ≠ 0) :
    ∀ᶠ t in 𝓝[I] s, Raw.Screen (pack (g (event (T t) (y t)))) (Ray.momentum g 0 (T t) (y t))
      (screenPair (g (event (T t) (y t))) (y t).2) := /-impl-/ by
  have hg := h.base.continuousWithinAt.eventually (h.good.metric.eventually (by decide))
  have he : ContinuousWithinAt (fun t => (y t).2 0) I s :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt h.phase.continuousWithinAt.snd
  filter_upwards [hg, he.eventually (eventually_ne_nhds hp)]
  exact fun _ ht hp => screenPair_screen ht.temporal hp _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.AlongAt.spin (hp : (y s).2 0 ≠ 0) :
    let x t := event (T t) (y t)
    let A := pack (g (x s))
    let e t := screenPair (g (x t)) (y t).2
    let σ := d * tick g 0 (T s) (y s)
    ∃ de, HasDerivWithinAt e de I s ∧ d * Cyl.spin g (T s) (y s) =
      Raw.spin A (invTen A) (grad4 (pack ∘ g) (x s))
        (σ • Ray.momentum g 0 (T s) (y s)) (e s) de := /-impl-/ by
  intro x A e σ
  have hg := h.good.metric.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hd := diff_axes (w := (T s, y s)) hg hp
  have he := spin_eq_raw hg hp d 0
  dsimp only at he
  rw [zero_smul, Prod.mk_zero_zero, add_zero] at he
  exact ⟨_, hd.hasFDerivAt.comp_hasDerivWithinAt (f := fun t => (T t, y t)) s
    (h.time.prodMk h.phase), he⟩

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
