module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthSpinBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FrameSpin -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spin under changes of coordinates

We compute along a curve tangent to the ray field and its image curve.
Push the source Gram axes to a second screen at the target; the connection
transformation (`Coord.covAt_pull` via `Wave.Einstein.FrameSpin`)
identifies their angular rate with source
spin. `Wave.Einstein.TransportAPI` computes the angle derivative between
screens at the target as a difference of angular rates. This avoids ever
needing an actual flow or a lift of angle on a whole period.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open scoped Accelerate FastAdditive
open Ray Set _root_.Filter Topology

variable {g : GField} {φ : X 4 → X 4} {t : ℝ} {z : Phase 3}

local notation "g₀" => pullMetric φ g
local notation "x₀" => event t z
local notation "J₀" => jac φ x₀
local notation "Φ" => extMap g₀ φ

-- begin internal

open ER ER.FrameSpin

private theorem bil_pack {A : Mat 4} (ha : Temporal A) (u v : X 4) :
    Raw.bil (pack A) u v = A.bil u v := by
  change Mat.bil (unpack (pack A)) _ _ = _
  rw [unpack_pack_eq ha.lorentz.symm]

private theorem screen_push {A J : Mat 4} (ha : Temporal A) (ha' : Temporal (A.pull J))
    {ξ η : X 4} (he : J.tp.mv η = ξ)
    {e : Basis2 ℝ} (h : Raw.Screen (pack (A.pull J)) ξ e) :
    Raw.Screen (pack A) η (push J e) := by
  constructor
  · intro i
    rw [push, ← Mat.dot_tp_mv, he, dotProduct_comm]
    exact h.ker i
  · intro i j
    rw [bil_pack ha, push, push, ← Mat.pull_bil, ← bil_pack ha']
    exact h.ortho i j

private abbrev W := ℝ × Phase 3
private def ev (w : W) := event w.1 w.2
private def gram (g : GField) (w : W) := screenPair (g (ev w)) w.2.2
private def mom (g : GField) (w : W) := Ray.momentum g 0 w.1 w.2
private def ξd (g : GField) (w : W) (d : ℝ) := (d * tick g 0 w.1 w.2) • mom g w

private abbrev Along (g : GField) (w : ℝ → W) (d s : ℝ) :=
  AlongAt g 0 (fun t => (w t).1) (fun t => (w t).2) d univ s

private theorem base {w : ℝ → W} {d s : ℝ} (h : Along g w d s) :
    HasDerivAt (fun t => ev (w t)) ((g (ev (w s))).inv.mv (ξd g (w s) d)) s := by
  rw [ξd, Mat.mv_smul]
  exact hasDerivWithinAt_univ.mp h.base

private theorem tempEv {w : ℝ → W} {d s : ℝ} (h : Along g w d s) :
    ∀ᶠ t in 𝓝 s, Temporal (g (ev (w t))) :=
  ((base h).continuousAt.eventually (h.good.metric.eventually (by decide))).mono
    fun _ h => h.temporal

private def dotM (A : Ten ℝ) (e f : Basis2 ℝ) : Mat 2 :=
  fun i j => Raw.bil A (e i) (f j)

private theorem det_dotM (A : Ten ℝ) (e f : Basis2 ℝ) :
    (dotM A e f).det = screenDet A e f := by
  rw [Mat.det, Matrix.det_fin_two, screenDet]
  exact congrArg (_ - ·) (mul_comm _ _)

-- Record explicitly to avoid expensive defeq in angle_deriv.

private theorem angle_dotM (A : Ten ℝ) (e f : Basis2 ℝ) :
    twistAngle (dotM A e f) = screenAngle A e f := by
  unfold twistAngle dotM screenAngle
  rfl

private theorem angle_deriv {w : ℝ → W} {d s : ℝ} (h : Along g w d s)
    (hp : (w s).2.2 0 ≠ 0)
    {f : ℝ → Basis2 ℝ} {df : Basis2 ℝ} (hf : HasDerivAt f df s)
    (hs : ∀ᶠ t in 𝓝 s, Raw.Screen (pack (g (ev (w t)))) (mom g (w t)) (f t))
    {M : ℝ → Mat 2} (hok : TwistOK (M s))
    (hM : ∀ᶠ t in 𝓝 s, M t = dotM (pack (g (ev (w t)))) (gram g (w t)) (f t)) :
    HasDerivAt (fun t => twistAngle (M t)) (d * spin g (w s).1 (w s).2 -
      omega g (ev (w s)) (ξd g (w s) d) (f s) df) s := by
  rw [hM.self_of_nhds] at hok
  obtain ⟨de, he, hw⟩ := h.spin hp
  rw [hw]
  have hdet := hok.pos
  rw [det_dotM] at hdet
  have ht := h.er.angle_deriv he hf.hasDerivWithinAt (h.screen hp)
    (hs.filter_mono nhdsWithin_le_nhds) hdet hok.cos (mem_univ _)
  refine (hasDerivWithinAt_univ.mp ht).congr_of_eventuallyEq ?_
  exact hM.mono fun t he => (congrArg twistAngle he).trans (angle_dotM ..)

private def Mmap (g : GField) (φ : X 4 → X 4) (u v : W) :=
  twist (g (φ (ev u))) (jac φ (ev u)) u.2.2 v.2.2

private theorem angle_paths {u v : ℝ → W} {c d s : ℝ}
    (hu : Along g₀ u c s) (hv : Along g v d s)
    (hφ : CAt 2 φ (ev (u s))) (hj : (jac φ (ev (u s))).det ≠ 0)
    (hp : (u s).2.2 0 ≠ 0) (hq : (v s).2.2 0 ≠ 0)
    (hok : TwistOK (Mmap g φ (u s) (v s)))
    (he : ∀ᶠ t in 𝓝 s, ev (v t) = φ (ev (u t)))
    (hm : ∀ᶠ t in 𝓝 s,
      (jac φ (ev (u t))).tp.mv (mom g (v t)) = mom g₀ (u t)) :
    HasDerivAt (fun t => twistAngle (Mmap g φ (u t) (v t)))
      (d * spin g (v s).1 (v s).2 - c * spin g₀ (u s).1 (u s).2) s := by
  have hgy : MetricAt 1 g (φ (ev (u s))) := by
    rw [← he.self_of_nhds]
    exact (hv.good.metric.of_le (by decide)).metricAt
  have hy : HasDerivAt (φ ∘ (fun t => ev (u t)))
      ((g (φ (ev (u s)))).inv.mv (ξd g (v s) d)) s := by
    rw [← he.self_of_nhds]
    exact (base hv).congr_of_eventuallyEq (EventuallyEq.symm he)
  obtain ⟨de, he', hw⟩ := hu.spin hp
  obtain ⟨df, hf, hw'⟩ := omega_push (x := fun t => ev (u t))
    (η := ξd g (v s) d) (e := fun t => gram g₀ (u t))
    hgy hφ hj (base hu).hasDerivWithinAt
    (by
      rw [jac_mv]
      exact hy.unique ((hφ.diff (by decide)).hasFDerivAt.comp_hasDerivAt s (base hu)))
    he'
  have hr : c * spin g₀ (u s).1 (u s).2 =
      omega g (ev (v s)) (ξd g (v s) d) (push (jac φ (ev (u s))) (gram g₀ (u s))) df := by
    rw [he.self_of_nhds]
    exact hw.trans hw'
  rw [hr]
  apply angle_deriv hv hq (hasDerivWithinAt_univ.mp hf) _ hok
  · filter_upwards [he, tempEv hv] with t he hg
    funext i j
    rw [dotM, bil_pack hg, gram, he]
    rfl
  · have hs := hu.screen hp
    rw [nhdsWithin_univ] at hs
    filter_upwards [hs, he, hm, tempEv hu, tempEv hv] with t hs he hm hg₀ hg
    rw [he] at hg ⊢
    exact screen_push hg hg₀ hm hs

private def alphaT (g : GField) (φ : X 4 → X 4) (F : W → W) (w : W) :=
  twistAngle (Mmap g φ w (F w))

private theorem ev_cAt (w : W) : CAt 1 ev w :=
  (event_reg _ _).lower le_top

private theorem alpha_reg {w : W} {F : W → W} (hg₀ : Temporal (g₀ (ev w)))
    (hg : TemporalAt 1 g (φ (ev w))) (hφ : CAt 2 φ (ev w))
    (hp : w.2.2 0 ≠ 0) (hq : (F w).2.2 0 ≠ 0)
    (hok : TwistOK (Mmap g φ w (F w))) (hf : CAt 1 F w) :
    CAt 1 (alphaT g φ F) w := by
  have hj := jac_reg (k := 1) hφ
  have hg' := ((ev_cAt w).thenPost (hφ.lower (by decide))).thenPost hg.smooth
  have hs : CAt 1 (fun u => u.2.2) w := contDiffAt_snd.snd
  have hm := CAt.thenPost (hg'.prodMk ((hj.chain (ev_cAt w)).prodMk (hs.prodMk hf.snd.snd)))
    ((twist_cAt hg.temporal hg₀ hp hq).lower le_top)
  exact CAt.thenPost hm ((twistAngle_cAt hok.cos).lower le_top)

private theorem along_mk {w : ℝ → W} {s d : ℝ} (hg : TemporalAt 2 g (ev (w s)))
    (hp : (w s).2.2 0 ≠ 0)
    (hw : HasDerivAt w (d, d • rhs g 0 (w s).1 (w s).2) s) : Along g w d s :=
  ⟨good_null.mpr ⟨hg, fun e => hp (congrFun e _)⟩, hw.hasDerivWithinAt.fst,
    hw.hasDerivWithinAt.snd⟩

private theorem push_spin {w : W} {F : W → W} {d : ℝ}
    (hg₀ : TemporalAt 2 g₀ (ev w)) (hg : TemporalAt 2 g (φ (ev w)))
    (hφ : CAt 2 φ (ev w)) (hj : (jac φ (ev w)).det ≠ 0)
    (hp : w.2.2 0 ≠ 0) (hq : (F w).2.2 0 ≠ 0)
    (hok : TwistOK (Mmap g φ w (F w))) (hf : CAt 1 F w)
    (he : ∀ᶠ u in 𝓝 w, ev (F u) = φ (ev u))
    (hm : ∀ᶠ u in 𝓝 w, (jac φ (ev u)).tp.mv (mom g (F u)) = mom g₀ u)
    (hd : fderiv ℝ F w (1, rhs g₀ 0 w.1 w.2) =
      (d, d • rhs g 0 (F w).1 (F w).2)) :
    d * spin g (F w).1 (F w).2 =
      spin g₀ w.1 w.2 + fderiv ℝ (alphaT g φ F) w (1, rhs g₀ 0 w.1 w.2) := by
  obtain ⟨u, hu, rfl⟩ :
      ∃ u : ℝ → W, HasDerivAt u (1, rhs g₀ 0 w.1 w.2) 0 ∧ w = u 0 :=
    ⟨_, hasDerivAt_affine w _ 0, by simp⟩
  have hu' : Along g₀ u 1 0 := along_mk hg₀ hp (by rwa [one_smul])
  have hv := hf.diff1.hasFDerivAt.comp_hasDerivAt 0 hu
  rw [hd] at hv
  have hv' : Along g (F ∘ u) d 0 :=
    along_mk (by rwa [Function.comp_apply, he.self_of_nhds]) hq hv
  have ha := alpha_reg hg₀.temporal (hg.of_le (by decide)) hφ hp hq hok hf
  rw [(ha.diff1.hasFDerivAt.comp_hasDerivAt 0 hu).unique
    (angle_paths hu' hv' hφ hj hp hq hok (hu.continuousAt.eventually he)
      (hu.continuousAt.eventually hm)), one_mul, add_sub_cancel]

-- end internal

/-- Spin transformation. Here Φ is the extended `(time, phase)` map;
c is the time speed of the target ray. -/
theorem spin_pull
    (hg : TemporalAt 2 g (φ x₀)) (hg₀ : TemporalAt 2 g₀ x₀)
    (hφ : CAt 2 φ x₀) (hj : (J₀).det ≠ 0)
    (hpos : 0 < (J₀).mv (velocity g₀ 0 t z) 0)
    (hp : z.2 0 ≠ 0) (hq : (Φ (t, z)).2.2 0 ≠ 0)
    (hok : TwistOK (twist (g (φ x₀)) J₀ z.2 (Φ (t, z)).2.2)) :
    let c := (J₀).mv (event 1 (rhs g₀ 0 t z)) 0
    let α (w : ℝ × Phase 3) :=
      let x := event w.1 w.2
      twistAngle (twist (g (φ x)) (jac φ x) w.2.2 (Φ w).2.2)
    c * spin g (Φ (t, z)).1 (Φ (t, z)).2 =
      spin g₀ t z + fderiv ℝ α (t, z) (1, rhs g₀ 0 t z) := /-impl-/ by
  intro c _
  have hp' : z.2 ≠ 0 := fun h => hp (congrFun h _)
  have hs : Ray.Good g₀ 0 t z := good_null.mpr ⟨hg₀, hp'⟩
  refine push_spin (w := (t, z)) (F := Φ) hg₀ hg hφ hj hp hq hok
    (extMap_reg (hg₀.of_le (by decide)) hp' hφ hj) ?_ ?_
    (extMap_rhs hs hφ hg rfl rfl hpos)
  · exact Eventually.of_forall fun w => X.cons_tail _
  · have hv := ((ev_cAt (t, z)).thenPost (jac_reg hφ)).mv
      (hs.reg_velocity.lower (by decide))
    have hc := ((continuous_apply 0).continuousAt.comp hv.continuousAt).eventually
      (lt_mem_nhds hpos)
    have hy := ((ev_cAt (t, z)).thenPost (hφ.lower (by decide))).continuousAt
    filter_upwards [hs.eventually, hc, hy.eventually (hg.eventually (by decide))]
      with w hs hc hg
    exact (extMap_kin hs.metric.temporal hs.snd_ne hg.temporal rfl hc).2.1

/-- Version for time-preserving charts. -/
theorem spin_cot (hφ : ChartAt 2 φ x₀) (hg : TemporalAt 2 g (φ x₀))
    (hp : z.2 0 ≠ 0) (hq : (cot φ t z).2 0 ≠ 0)
    (hok : TwistOK (twist (g (φ x₀)) J₀ z.2 (cot φ t z).2)) :
    let α (w : ℝ × Phase 3) :=
      let x := event w.1 w.2
      twistAngle (twist (g (φ x)) (jac φ x) w.2.2 (cot φ w.1 w.2).2)
    spin g t (cot φ t z) =
      spin g₀ t z + fderiv ℝ α (t, z) (1, rhs g₀ 0 t z) := /-impl-/ by
  intro _
  have hp' : z.2 ≠ 0 := fun h => hp (congrFun h _)
  have hf1 := hφ.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have he := (ev_cAt (t, z)).continuousAt
  rw [← one_mul (spin ..)]
  refine push_spin (w := (t, z)) (F := fun w => (w.1, Function.uncurry (cot φ) w))
    (hφ.temporalAt hg) hg hf1.reg hφ.det hp hq hok
    (contDiffAt_fst.prodMk hf1.cot_reg) ?_ ?_ ?_
  · filter_upwards [he.eventually (hφ.eventually (by decide))]
      using fun w h => ChartAt.event_cot (t := w.1) (z := w.2) h
  · have hy := ((ev_cAt (t, z)).thenPost (hφ.reg.lower (by decide))).continuousAt
    filter_upwards [he.eventually (hφ.eventually (by decide)),
      hy.eventually (hg.eventually (by decide))] with w h hg
    exact (ChartAt.momentum_pull (t := w.1) (z := w.2) h hg.temporal 0).symm
  · rw [(hasFDerivAt_fst.prodMk hf1.cot_reg.diff1.hasFDerivAt).fderiv,
      ContinuousLinearMap.prod_apply, hf1.rhs_null (hg.of_le (by decide)) hp', one_smul]
    rfl

/-- The driven ray derivative agrees with ordinary ray derivative on
degree-zero quantities. -/
theorem fderiv_drive_zeroHom (A : ℝ × Phase 3 → ℝ)
    (h : ∀ a : ℝ, 0 < a → A (t, dil a z) = A (t, z)) (g : GField) (κ : ℝ) :
    fderiv ℝ A (t, z) (1, drive g κ t z) = fderiv ℝ A (t, z) (1, rhs g 0 t z) := /-impl-/ by
  by_cases hd : DifferentiableAt ℝ A (t, z)
  · have he : fderiv ℝ A (t, z) (0, 0, z.2) = 0 :=
      (hd.along_path ((hasDerivAt_const 1 t).prodMk (deriv_dil z 1)) (by rw [dil_one])).unique
        ((hasDerivAt_const _ _).congr_of_eventuallyEq
          ((lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)).mono h))
    have e : (1, drive g κ t z) = ((1 : ℝ), rhs g 0 t z) + κ • (0, 0, z.2) := by
      simp [drive, Prod.smul_mk, Prod.mk_add_mk]
    rw [e, map_add, map_smul, he, smul_zero, add_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Rotation along a driven path, time-preserving coordinates. -/
theorem deriv_twistAngle_cot {y : ℝ → Phase 3} {κ : ℝ}
    (hφ : ChartAt 2 φ (event t (y t))) (hg : TemporalAt 2 g (φ (event t (y t))))
    (hp : (y t).2 0 ≠ 0) (hq : (cot φ t (y t)).2 0 ≠ 0)
    (hok : TwistOK (twist (g (φ (event t (y t)))) (jac φ (event t (y t)))
      (y t).2 (cot φ t (y t)).2))
    (hd : HasDerivAt y (drive g₀ κ t (y t)) t) :
    HasDerivAt (fun t =>
      let x := event t (y t)
      twistAngle (twist (g (φ x)) (jac φ x) (y t).2 (cot φ t (y t)).2))
      (spin g t (cot φ t (y t)) - spin g₀ t (y t)) t := /-impl-/ by
  let F (w : W) := (w.1, cot φ w.1 w.2)
  have hf1 := hφ.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have ha := alpha_reg (w := (t, y t)) (F := F) (hφ.temporalAt hg).temporal
    (hg.of_le (by decide)) hf1.reg hp hq hok (contDiffAt_fst.prodMk hf1.cot_reg)
  have he := ha.diff1.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, y t)) t
    ((hasDerivAt_id' _).prodMk hd)
  rw [fderiv_drive_zeroHom] at he
  · rw [spin_cot hφ hg hp hq hok, add_sub_cancel_left]
    exact he
  · intro a ha
    unfold alphaT Mmap F
    dsimp only
    rw [cot_dil]
    exact congrArg twistAngle (twist_smul ha.ne' ha.ne' ..)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
