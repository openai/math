module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spin and twist preliminaries

See also `Screen` for the Gram axis identities.
Includes conformal invariance (`field_conf`); cf. [V] E4.4.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set Filter Topology
open scoped Accelerate FastAdditive

section Point
variable {g J : Mat 4} {p q : X 3} {a b : ℝ} {M : Mat 2}

theorem screenPair_ortho (hg : Temporal g) (p : X 3) (i j : Fin 2) :
    g.bil (screenPair g p i) (screenPair g p j) = if i = j then 1 else 0 := /-impl-/ by
  fin_cases i <;> fin_cases j
  · exact screenY_unit hg p
  · exact screen_orth hg p
  · exact (hg.lorentz.symm.bil _ _).trans (screen_orth hg p)
  · exact screenZ_unit hg p

theorem screenPair_dot (g : Mat 4) (hp : p 0 ≠ 0) (r : ℝ) (i : Fin 2) :
    X.cons r p ⬝ᵥ screenPair g p i = 0 := /-impl-/ by
  fin_cases i
  · exact screenY_dot g hp r
  · exact screenZ_dot g hp r

theorem screenPair_cAt (hg : Temporal g) (hp : p 0 ≠ 0) :
    CAt ⊤ (Function.uncurry screenPair) (g, p) := /-impl-/ by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact screenY_cAt hg hp
  · exact screenZ_cAt hg hp

theorem screenPair_smul (g : Mat 4) (ha : a ≠ 0) (p : X 3) :
    screenPair g (a • p) = screenPair g p := /-impl-/ by
  unfold screenPair
  rw [screenY_smul g ha, screenZ_smul g ha]

theorem screenPair_conf (g : Mat 4) (ha : 0 < a) (p : X 3) :
    screenPair (a • g) p = (Real.sqrt a)⁻¹ • screenPair g p := /-impl-/ by
  have ew : screenW (a • g) p = screenW g p := by
    unfold screenW
    rw [Mat.smul_bil, Mat.smul_bil, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ ha.ne']
  funext i
  fin_cases i
  · change screenY (a • g) p = (Real.sqrt a)⁻¹ • screenY g p
    rw [screenY, screenY, Mat.smul_bil, smul_eq_mul, Real.sqrt_mul ha.le, mul_inv, mul_smul]
  · change screenZ (a • g) p = (Real.sqrt a)⁻¹ • screenZ g p
    rw [screenZ, screenZ, ew, Mat.smul_bil, smul_eq_mul, Real.sqrt_mul ha.le, mul_inv, mul_smul]

theorem twist_cAt (hg : Temporal g) (hj : Temporal (g.pull J))
    (hp : p 0 ≠ 0) (hq : q 0 ≠ 0) :
    CAt ⊤ (fun s => twist s.1 s.2.1 s.2.2.1 s.2.2.2) (g, J, p, q) := /-impl-/ by
  have h1 : CAt ⊤ (fun s => s.1) (g, J, p, q) := contDiffAt_fst
  have h2 : CAt ⊤ (fun s => s.2.1) (g, J, p, q) := contDiffAt_snd.fst
  have h3 : CAt ⊤ (fun s => s.2.2) (g, J, p, q) := contDiffAt_snd.snd
  have hl := CAt.thenPost (h1.prodMk h3.snd) (screenPair_cAt hg hq)
  have hr := CAt.thenPost ((h1.pull h2).prodMk h3.fst) (screenPair_cAt hj hp)
  apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro j
  exact h1.bil (contDiffAt_pi.mp hl i) (h2.mv (contDiffAt_pi.mp hr j))

theorem twist_one (hg : Temporal g) (p : X 3) :
    twist g (Mat.one 4) p p = Mat.one 2 := /-impl-/ by
  funext i j
  unfold twist
  rw [Mat.pull_one, Mat.one_mv]
  exact screenPair_ortho hg p i j

theorem twist_smul (ha : a ≠ 0) (hb : b ≠ 0) (g J : Mat 4) (p q : X 3) :
    twist g J (a • p) (b • q) = twist g J p q := /-impl-/ by
  unfold twist
  rw [screenPair_smul _ ha, screenPair_smul _ hb]

theorem twistAngle_cAt (h : -1 < M 0 0) : CAt ⊤ twistAngle M := /-impl-/ by
  have hne : 1 + M 0 0 ≠ 0 := (neg_lt_iff_pos_add'.mp h).ne'
  have hi : CAt ⊤ (fun x => x) M := contDiffAt_id
  have hh (i) := contDiffAt_pi.mp (contDiffAt_pi.mp hi i) 0
  exact contDiffAt_const.mul ((hh 1).div (contDiffAt_const.add (hh 0)) hne).arctan

theorem twistAngle_one : twistAngle (Mat.one 2) = 0 := /-impl-/ by
  norm_num [twistAngle, Mat.one]

theorem TwistOK.one : TwistOK (Mat.one 2) := /-impl-/
  ⟨by rw [Mat.det_one]; exact zero_lt_one, by norm_num [Mat.one]⟩

theorem TwistOK.eventually (h : TwistOK M) : ∀ᶠ M' in 𝓝 M, TwistOK M' := /-impl-/ by
  have hd : CAt ⊤ Mat.det M := CAt.det contDiffAt_id
  have hc : ContinuousAt (fun M' => M' 0 0) M :=
    ((continuous_apply 0).comp (continuous_apply 0)).continuousAt
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h.pos),
    hc.eventually (lt_mem_nhds h.cos)]
  exact fun _ h1 h2 => ⟨h1, h2⟩

end Point

variable {g : GField} {t : ℝ} {z : Phase 3} {f : X 4 → ℝ}

theorem drive_conf (hf : ∀ᶠ x in 𝓝 (event t z), 0 < f x) (κ : ℝ) :
    drive (fun x => f x • g x) κ t z = drive g κ t z := /-impl-/ by
  unfold drive
  rw [rhs_conf hf, mul_zero]

theorem rhs_base (hg : TemporalAt 1 g (event t z)) (hp : z.2 ≠ 0) :
    event 1 (rhs g 0 t z) =
      clock (g (event t z)) 0 z.2 • vel (g (event t z)) 0 z.2 := /-impl-/ by
  have h := (radicand_zero_pos hg.temporal).mpr hp
  rw [rhs_eq (μ := 0) hg contDiffAt_const h]
  exact cons_speed hg.temporal h

-- begin internal

private theorem spin_conn (g : GField) (t : ℝ) (z : Phase 3) :
    let x := event t z
    let p := z.2
    let v := rhs g 0 t z
    let u := event 1 v
    let Y := screen p 0
    spin g t z =
      -(g x).bil (screenZ (g x) p) (fderiv ℝ (fun q => screen q 0) p v.2 +
        (conn g x u).mv Y) / Real.sqrt ((g x).bil Y Y) := by
  intro x p v u Y
  rw [show (conn g x u).mv Y = _ from funext (conn_mv g x u Y)]
  rfl

-- end internal

/-- Conformal invariance of spin along sliced rays.
Proof: In screen coordinates using the connection (`spin_conn`).
The velocity and both Gram axes are orthogonal, hence the correction
in the connection vanishes in the angular rate formula (`hc`). -/
theorem spin_conf (hg : TemporalAt 1 g (event t z)) (hz : z.2 0 ≠ 0)
    (hf : CAt 1 f (event t z)) (hp : 0 < f (event t z)) :
    spin (fun x => f x • g x) t z = spin g t z := /-impl-/ by
  let x := event t z
  let p := z.2
  let u := event 1 (rhs g 0 t z)
  let Y := screen p 0
  let Z := screenZ (g x) p
  have hm : (g x).IsMetric := ⟨hg.temporal.lorentz.symm, hg.metricAt.det⟩
  have ho (i) : (g x).bil u (screenPair (g x) p i) = 0 := by
    unfold u
    rw [rhs_base hg (fun e => hz (congrFun e 0)), Mat.bil_smul_left, vel,
      hm.bil_inv_mv_left, cov, screenPair_dot _ hz, smul_zero]
  have hzv : (g x).bil Z u = 0 := (hm.symm.bil ..).trans (ho 1)
  have ho' (v) (h : (g x).bil v (screenY (g x) p) = 0) : (g x).bil v Y = 0 := by
    rw [screenY, Mat.bil_smul_right] at h
    exact (smul_eq_zero.mp h).resolve_left
      (inv_ne_zero (Real.sqrt_pos.mpr (screen_pos hg.temporal p 0)).ne')
  have hvy := ho' u (ho 0)
  have hzy := ho' Z ((hm.symm.bil ..).trans (screen_orth hg.temporal p))
  have hc (w) :
      (g x).bil Z (w + (conn (fun y => f y • g y) x u).mv Y) =
      (g x).bil Z (w + (conn g x u).mv Y) := by
    rw [Coord.conn_conf (x := x) hg.metricAt hf hp.ne', hvy]
    simp [Mat.bil_add_right, Mat.bil_smul_right, hzy, hzv]
  have hz' : screenZ (f x • g x) p = (Real.sqrt (f x))⁻¹ • Z :=
    congrFun (screenPair_conf (g x) hp p) 1
  have hf' := hf.continuousAt.eventually (lt_mem_nhds hp)
  rw [spin_conn, spin_conn]
  rw [rhs_conf hf', mul_zero, hz', Mat.smul_bil, Mat.bil_smul_left, hc, Mat.smul_bil,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.sqrt_mul hp.le]
  have hs : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have e : f x * (Real.sqrt (f x))⁻¹ = Real.sqrt (f x) :=
    (mul_inv_eq_iff_eq_mul₀ hs).mpr (Real.mul_self_sqrt hp.le).symm
  rw [← mul_assoc, e, ← mul_neg, mul_div_mul_left _ _ hs]

theorem field_conf {a : Squad} (hg : TemporalAt 1 g (event t a.1)) (hz : a.1.2 0 ≠ 0)
    (hf : CAt 1 f (event t a.1)) (hp : 0 < f (event t a.1)) (v : Rates) :
    Squad.field (fun x => f x • g x) v t a = Squad.field g v t a := /-impl-/ by
  have hf' := hf.continuousAt.eventually (lt_mem_nhds hp)
  have he : drive (fun x => f x • g x) v.κ t =ᶠ[𝓝 a.1] drive g v.κ t := by
    have h : ContinuousAt (event t) a.1 :=
      (event_reg _ _).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [h.eventually hf'.eventually_nhds]
    exact fun _ hw => drive_conf hw _
  unfold Squad.field
  rw [he.eq_of_nhds, he.fderiv_eq, spin_conf hg hz hf hp]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
