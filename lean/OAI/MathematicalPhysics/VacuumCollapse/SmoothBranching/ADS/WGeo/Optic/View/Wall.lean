module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View.Reading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.SeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampJoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor

/-!
# From sensor clearance to alignment input

Before diagonalization. Exact K-reading applies for all active periods
here, including very large ones; it suffices that each index sequence we
test is moderate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View

set_option autoImplicit false

noncomputable section

section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable [Box.StepTheory]
open Sensor

open scoped Extensions.Matrix

open Ray Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [FlowTheory] [Ray.GaugeTheory]

open Ultra
variable [FilterTheory] [TransferTheory]

variable [CutTheory]
variable [Puffer] [PufferOK] [DoubleTheory]

open Yard (time)

theorem small {x : Hy ℝ} {a : K} (h : Reads a x) {p} (e : High p a) :
    Ev (|x| ≤ stepR p) :=
  (h.high_iff.mp e).strict.lt.mono fun t => by
    rw [abs_of_pos (stepR_pos _)] at t; exact t.le

theorem m_step [UIdx] : m = stepR (s 800) := (stepR_eq _).symm

theorem flat {x : Hy ℝ} (h : Reads (0 : K) x) (k : ℕ) : Ev (|x| ≤ m^k) := by
  refine (small h (p := (s 800 : ℝ) * k) High.zero).mono fun e => ?_
  rw [stepR_eq] at e
  change |x| ≤ d ^ ((s 800 : ℝ) * k) at e
  rw [Real.rpow_mul d_pos.le,Real.rpow_natCast] at e
  exact e

theorem sqrt_step [UIdx] (p : ℝ) : √M * d ^ (-p) = stepR (s 600 / 2 - p) := by
  rw [stepR_eq, Real.sqrt_eq_rpow, M, ← Real.rpow_mul d_pos.le, ← Real.rpow_add d_pos]
  change d ^ ((s 600:ℝ)*(1/2)+-p) = d ^ ((s 600:ℝ)/2-p)
  congr 1; ring

theorem tender : Soft preface := by
  refine ⟨_,_, Preface.mild, (Reads.mon _).congr (.of_forall (sqrt_step _).symm), ?_⟩
  zprice []

theorem polar (y : S3) (h : S3.z y = 0) : ∃ n, S3.polar (π/2) n = y := by
  have e := S3.sq_xyz_add_sq_z y
  rw [h, zero_pow (by decide), add_zero, rad_sq] at e
  exact ⟨⟨_,e⟩, S3.ext_xyz_z (by simp [S3.xyz_polar]) (by simp [S3.z_polar,h])⟩

def early (o : Hy ℝ) : Prop := Ev (|o| ≤ 11/m)

variable {j : Hy ℤ} {tv : Hy ℝ}

theorem m_one [UIdx] : m ≤ 1 :=
  (m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))).le

theorem early_ok (a : Ev (|tv| ≤ 1)) (b : Ev (|tv + time j| ≤ 6/m)) :
    early (time j) ∧ early (time j + π) := by
  rw [early, early, ← ev_and]
  filter_upwards [a,b] with i a b
  have w : |time j| ≤ 6/m+1 := by
    simpa only [add_sub_cancel_left] using
      (abs_sub (tv+time j) tv).trans (add_le_add b a)
  have t : 6/m+1+4 ≤ 11/m := by
    rw [le_div_iff₀ m_pos, add_mul, add_mul, div_mul_cancel₀ _ m_pos.ne']
    linarith only [m_one]
  exact ⟨w.trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans t),
    (abs_add_le ..).trans ((add_le_add w ((abs_of_pos Real.pi_pos).trans_le
      Real.pi_le_four)).trans t)⟩

theorem early.period (h : early (time j)) : Period (time j) := by
  have p : (time j) ≲[thin] stepR (-(s 800 : ℝ)) :=
    (Budget.Bound.of_abs_le (y := 11 * stepR _) (h.mono fun w => by
      rw [div_eq_mul_inv,m_step,← stepR_neg] at w
      exact w.trans (le_abs_self _))).trans ((Budget.Bound.const 11).mul_left .rfl)
  obtain ⟨a,r⟩ := (Moderate.of_thin p).exists_value
  have n : K.pi ≠ 0 := by zprice []
  refine ⟨a / K.pi, ⟨j,(r.div (Reads.real π) n).congr (.of_forall ?_)⟩, ?_⟩
  · intro; exact mul_div_cancel_right₀ _ Real.pi_pos.ne'
  · rw [div_mul_cancel₀ _ n]; exact r

theorem time_step (n : ℤ) : time (n+1) = time n + π := by simp [time, add_mul]

variable [Stamp] [StampReads]

structure RayInput (σ : Speed) (g : LabTen) : Prop where
  good : Sensor.Good σ g
  model : Stamp.g = stamp σ.ν g 0
  hit : sensor σ.ν g = 0

namespace RayInput

variable {σ : Speed} {g : LabTen} (h : RayInput σ g)
include h

theorem fits (r : ℝ) (e : early (time j)) :
    ∃ θ, Fits r preface (time j) (stamp σ.ν g θ) := by
  apply fits_period h.good 0 e.period
  intro b y s d v z t n
  rw [← h.model]
  refine ⟨Stamp.g (ktx v z), ?_, by rw [sub_self]; exact Price.zero⟩
  have mem : ktx v z ∈ Stamp.band := by
    left
    change krad (ksp (ktx v z)) ≤ 1
    rw [ksp_ktx]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [krad_sq, one_pow]; exact k_mem d n
  refine (StampReads.models mem (t.ktx n)).congr ?_
  unfold early at e
  filter_upwards [s,d,e] with i s d e
  symm
  refine (Preface.agrees_disk ?_ ?_).eq_of_nhds
  · rw [tx_zero]
    refine (abs_add_le ..).trans ((add_le_add e s).trans ?_)
    rw [le_div_iff₀ m_pos, add_mul, div_mul_cancel₀ _ m_pos.ne']
    linarith only [m_one]
  · rw [defZ,sp_tx,sph.factor,sub_nonneg,le_div_iff₀,one_mul]
    · exact (add_le_add_right d 1).trans (by norm_num)
    · exact add_pos_of_pos_of_nonneg one_pos (by rw [← rad_sq]; positivity)

theorem fits_step (r : ℝ) (e : early (time j + π)) :
    ∃ θ, Fits r preface (time j + π) (stamp σ.ν g θ) := by
  simpa only [time_step] using h.fits (j := j+1) r (by simpa only [time_step])

theorem zero_gap (x : KS2) : deltaCut σ.ν g x = 0 :=
  (div_eq_zero_iff.mp (congrFun h.hit x)).resolve_right (mon_pos _).ne'

variable (r : Reads (glass σ.ν g).vertex tv)
include r

theorem tiny : Ev (|tv| ≤ 1) := by
  simpa only [stepR_zero] using small r ((vertex_price h.good).high (show 0 < _ by price []))

theorem gap (t : Ev (|tv + time j| ≤ 6/m)) (n : Hy S2) :
    Reads (0 : K) (mismatch preface (tv + time j) n) := by
  rw [← h.zero_gap (KSph.of n)]
  obtain ⟨e,f⟩ := early_ok (h.tiny r) t
  exact Sees.exact_all fun p w =>
    sees_gap w tender (h.fits p e) (h.fits_step p f) h.good (by simpa) (KSph.reads_of n)

theorem step (t : Ev (|tv + time j| ≤ 6/m))
    {v : Hy (V 3)} (x : Ev (rad v ≤ 1)) (n : Hy S2) (D : Dir) :
    Reads (0 : K)
      (observe preface D (tv + time j) (S3.exp (m • v)) n + π -
       observe preface D (tv + time j + π) (S3.exp (m • v)) n) := by
  obtain ⟨e,f⟩ := early_ok (h.tiny r) t
  have b : ‖m • v‖ ≲[thin] stepR weight := by
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (y := stepR (s 800)) ?_).trans
      (stepR_thin_iff.mpr (by price []))
    filter_upwards [x] with i x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos m_pos,← m_step]
    exact mul_le_of_le_one_right m_pos.le ((norm_le_rad v).trans x)
  obtain ⟨y,a,z,R,b⟩ := exp_offset b
  have k := (vertex_price h.good).mono weight_le
  refine Sees.exact_all fun p w => ?_
  obtain ⟨_,ep⟩ := h.fits p e
  obtain ⟨_,fp⟩ := h.fits_step p f
  have l := (sees_moved (s := tv + time j) w tender ep h.good (by simpa) k R b
    (KSph.reads_of n) D).sub
    (sees_moved (s := tv + time j + π) w tender fp h.good (by simpa) k R b
      (KSph.reads_of n) D)
  rw [sub_self] at l
  exact l.congr (z.mono fun e => by rw [e]; ring)

theorem result : WallRay where
  cuts := by
    refine ⟨tv,?_,fun k => ?_⟩
    · simp only [sqrt_step]
      exact small r ((vertex_price h.good).high (by price []))
    have c : Ev (∀ j, |tv + time j| ≤ 6/m → ∀ n, |mismatch preface (tv + time j) n| ≤ m^k) := by
      simp only [ev_forall, ev_imp]; exact fun j t n => flat (h.gap r t n) k
    have b (D : Dir) : Ev (∀ j, |tv + time j| ≤ 6/m → ∀ n v, rad v ≤ 1 →
        |observe preface D (tv + time j) (S3.exp (m • v)) n + π -
         observe preface D (tv + time j + π) (S3.exp (m • v)) n| ≤ m^k) := by
      simp only [ev_forall, ev_imp]; exact fun j t n v x => flat (h.step r t x n D) k
    filter_upwards [c, b .plus, b .minus] with i c p n
    constructor
    · intro j t y z
      obtain ⟨x, rfl⟩ := polar y z
      rw [time_step, ← add_assoc]
      exact c j t x
    · intro j t y z v k s
      obtain ⟨x, rfl⟩ := polar y z
      rw [time_step, ← add_assoc]
      cases s
      · exact p j t x v k
      · exact n j t x v k

end RayInput

variable [Loft] [Vapor] [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]
variable [Cleared] [ClearedSuccess] [StampJoin] [LensTheory]

public theorem wallRay : WallRay := by
  have p := ClearedSuccess.profile
  have l := p.admit _ le_rfl (acres_tier Room.second.hi_mem).2
  have h : RayInput Cleared.speed Cleared.g :=
    ⟨l.toPort.chord.good, StampJoin.eq, p.sensor⟩
  obtain ⟨_,r⟩ := exists_reads (glass Cleared.speed.ν Cleared.g).vertex
  exact h.result r

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Optic.View.wallRay

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View
