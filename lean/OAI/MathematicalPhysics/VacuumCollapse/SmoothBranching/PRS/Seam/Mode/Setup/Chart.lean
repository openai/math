module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Rig
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two ray charts at a frozen station (mode test)

PRS I.D.5. See `Rig` for the test problem. We will follow the gas perturbation
along rays at fixed signed energy e. In the **bridge** y > c, we can use y
itself as parameter; rays have z increasing or decreasing or locally
stationary depending on k, but y always increases. Up to and including c,
we use the **flank** chart parametrized instead by z; this includes the turns.
Only the e > 0 packet goes through, with chart transition at (c, 2e).

Here: ray charts, propagation formulas, regularity upgrade, and compensator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval FastInstances

open Sphere

variable (s : Setup) {y y' z e : ℝ}

theorem edge (hy : y ∈ s.I) : y < s.p.Y - s.p.c (!s.i) :=
  hy.2.trans_le s.hi_le

theorem frozen (hy : y ∈ s.I) : s.r.FrozenAt y := s.valid.frozen _ _ (s.edge hy)

theorem c_lt_m : s.c < s.m :=
  (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 0.5)).trans (s.valid.m_lower _)

theorem core_lt : -4 < s.c := lt_trans (by norm_num) (s.valid.c_lower _)

theorem core_m : -4 < s.m := s.core_lt.trans s.c_lt_m

theorem base : Icc (-4) s.m ⊆ s.I := Icc_subset_Ioo s.lo_lt s.m_lt

theorem core_mem : -4 ∈ s.I := s.base (left_mem_Icc.mpr s.core_m.le)
theorem c_mem : s.c ∈ s.I := s.base ⟨s.core_lt.le, s.c_lt_m.le⟩
theorem m_mem : s.m ∈ s.I := s.base (right_mem_Icc.mpr s.core_m.le)

theorem uIcc (hy : y ∈ s.I) (hy' : y' ∈ s.I) : [[y, y']] ⊆ s.I :=
  ordConnected_Ioo.uIcc_subset hy hy'

theorem near (hy : y ∈ s.I) : ∀ᶠ y in 𝓝 y, y ∈ s.I := isOpen_Ioo.mem_nhds hy

theorem q_zero : s.r.q s.c = 0 := s.valid.q_c _
theorem q_neg (h : y < s.c) : s.r.q y < 0 := s.valid.q_neg _ _ h
theorem q_pos (hy : y ∈ s.I) (h : s.c < y) : 0 < s.r.q y :=
  s.valid.q_pos _ _ h (s.edge hy)
theorem q_ne (hy : y ∈ s.I) (h : y ≠ s.c) : s.r.q y ≠ 0 :=
  h.lt_or_gt.elim (fun l => (s.q_neg l).ne) (fun l => (s.q_pos hy l).ne')
theorem k_neg (h : y ≤ s.c) : s.r.k y < 0 := s.valid.k_neg _ _ h

theorem c1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f df : ℝ → X} {x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, HasDerivAt f (df t) t ∧ ContinuousAt df t) :
    ContDiffAt ℝ 1 f x := by
  obtain ⟨S, hS, o, m⟩ := mem_nhds_iff.mp h
  refine ContDiffOn.contDiffAt ?_ (o.mem_nhds m)
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen o, contDiffOn_zero]
  exact ⟨fun _ ht => (hS ht).1.differentiableAt.differentiableWithinAt, by simp,
    ContinuousOn.congr (f := df) (fun _ ht => (hS ht).2.continuousWithinAt)
      (fun _ ht => (hS ht).1.deriv)⟩

theorem q_smooth (hy : y ∈ s.I) : ContDiffAt ℝ 1 s.r.q y :=
  c1 (df := fun t => -s.r.k t) ((s.near hy).mono fun _ ht =>
    ⟨(s.frozen ht).dq, (s.frozen ht).dk.continuousAt.neg⟩)

theorem k_smooth (hy : y ∈ s.I) : ContDiffAt ℝ 1 s.r.k y :=
  (s.valid.k_two _ _ (s.edge hy)).of_le (by norm_num)

theorem f_smooth (hy : y ∈ s.I) (hz : 0 < z) :
    ContDiffAt ℝ 2 (Function.uncurry s.r.f) (y, z) :=
  s.valid.f_two _ _ (s.edge hy) _ hz

theorem fy_smooth (hy : y ∈ s.I) (hz : 0 < z) :
    ContDiffAt ℝ 1 (Function.uncurry (Pair.fy s.r)) (y, z) :=
  ((s.f_smooth hy hz).fderiv_right le_rfl).clm_apply contDiffAt_const

theorem fz_smooth (hy : y ∈ s.I) (hz : 0 < z) :
    ContDiffAt ℝ 1 (Function.uncurry (Pair.fz s.r)) (y, z) :=
  ((s.f_smooth hy hz).fderiv_right le_rfl).clm_apply contDiffAt_const

theorem grad_zero (hy : y ∈ s.I) (h : s.r.f y z = 0) :
    Pair.fy s.r y z = 0 ∧ Pair.fz s.r y z = 0 := by
  have min : IsLocalMin (Function.uncurry s.r.f) (y, z) :=
    (continuousAt_fst.eventually (s.near hy)).mono fun _ ht =>
      le_trans h.le ((s.frozen ht).f_nonneg _)
  simp [Pair.fy, Pair.fz, min.fderiv_eq_zero]

/-! ### Energy support -/

def E (y z : ℝ) := Radial.energy (s.r.q y) z

theorem E_smooth (hy : y ∈ s.I) (hz : 0 < z) :
    ContDiffAt ℝ 1 (Function.uncurry s.E) (y, z) :=
  (((contDiffAt_snd.pow 2).div_const 2).sub
    ((s.q_smooth hy).comp (y, z) contDiffAt_fst)).div contDiffAt_snd hz.ne'

theorem E_iff (hz : 0 < z) : s.E y z = e ↔ s.r.q y = z^2/2 - e*z := by
  rw [E, Radial.energy, div_eq_iff hz.ne']
  constructor <;> intro h <;> linarith only [h]

def Active (e : ℝ) := e ∈ s.p.Band s.i ∨ -e ∈ s.p.Band (!s.i)

theorem gas (hy : y ∈ s.I) (hz : 0 < z) : s.r.f y z ≠ 0 ↔ s.Active (s.E y z) :=
  ((s.frozen hy).f_nonneg _).lt_iff_ne'.symm.trans
   ((s.valid.gas _ _ (s.edge hy) _ hz).trans (and_iff_right s.live))

/-- Positive packet collar. -/
def packet : Set ℝ := Ioo 1.6 1.9

lemma pos {e : ℝ} (h : e ∈ packet) : 0 < e := lt_trans (by norm_num) h.1

lemma tighter (i) : s.p.Band i ⊆ Icc 1.7 1.8 := fun _ he =>
  ⟨le_trans (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) he.1.le,
    (he.2.trans (s.valid.ehi_bounds i).2).le.trans (by norm_num)⟩

lemma wider : Icc 1.7 1.8 ⊆ packet := Icc_subset_Ioo (by norm_num) (by norm_num)

lemma collar (he : s.Active e) : e ∈ packet ∨ -e ∈ packet :=
  Or.imp (fun h => wider (s.tighter _ h)) (fun h => wider (s.tighter _ h)) he

theorem abs_active (he : s.Active e) : |e| ∈ Icc 1.7 1.8 := by
  rcases he with h|h
  · have m := s.tighter _ h
    rwa [abs_of_pos (pos (wider m))]
  · have m := s.tighter _ h
    rwa [← abs_neg, abs_of_pos (pos (wider m))]

lemma E_left (h : y < s.c) (hz : 0 < z) : z/2 < s.E y z := by
  rw [E, Radial.energy, lt_div_iff₀ hz]
  linarith only [s.q_neg h]

/-- Gas momentum is bounded below by a fixed multiple of |q|. -/
lemma momentum (hy : y ∈ s.I) (h : s.r.f y z ≠ 0) : |s.r.q y| ≤ 6000*z := by
  obtain ⟨hz, zlt⟩ := (s.frozen hy).support _ h
  obtain ⟨el, eu⟩ := abs_le.mp (s.abs_active ((s.gas hy hz).mp h)).2
  rw [(s.E_iff hz).mp rfl, abs_le]
  constructor <;> nlinarith only [hz, zlt, el, eu]

/-! ### Charts -/

/-- A family of ray segments parametrized by energy.
`b` converts the ray parameter to Vlasov time. -/
structure Chart where
  y : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ

def Tangent (C : Chart) (e t : ℝ) : Prop :=
  ContinuousAt (C.b e) t ∧
    HasDerivAt (C.y e) (C.b e t * ((C.z e t)^2/2 + s.r.q (C.y e t))) t ∧
    HasDerivAt (C.z e) (C.b e t * (-s.r.k (C.y e t) * C.z e t)) t

/-- Regular ray chart at (e, t). -/
structure Ray (C : Chart) (e t : ℝ) : Prop where
  mem : C.y e t ∈ s.I
  pos : 0 < C.z e t
  speed : 0 < C.b e t
  energy : s.E (C.y e t) (C.z e t) = e
  tangent : ∀ᶠ u in 𝓝 t, s.Tangent C e u
  y : ContDiffAt ℝ 1 (Function.uncurry C.y) (e, t)
  z : ContDiffAt ℝ 1 (Function.uncurry C.z) (e, t)
  b : ContDiffAt ℝ 1 (Function.uncurry C.b) (e, t)

def bridge : Chart where
  y _ t := t
  z e t := Pair.zTr (s.r.q t) e
  b e t := ((Pair.zTr (s.r.q t) e)^2/2 + s.r.q t)⁻¹

lemma bridge_energy {t : ℝ} (hp : 0 < e^2 + 2*s.r.q t) :
    s.r.q t = (s.bridge.z e t)^2/2 - e * s.bridge.z e t := by
  dsimp [bridge, Pair.zTr]
  linear_combination -Real.sq_sqrt hp.le / 2

lemma bridge_tangent {t : ℝ} (ht : t ∈ s.I) (hp : 0 < e^2 + 2*s.r.q t)
    (ha : 0 < (s.bridge.z e t)^2/2 + s.r.q t) : s.Tangent s.bridge e t := by
  let d := Real.sqrt (e^2 + 2*s.r.q t)
  have dz : HasDerivAt (s.bridge.z e)
      ((2 * -s.r.k t) / (2*d)) t :=
    ((((s.frozen ht).dq.const_mul 2).const_add _).sqrt hp.ne').const_add e
  have b : s.bridge.b e t = ((s.bridge.z e t)^2/2 + s.r.q t)⁻¹ := rfl
  refine ⟨(((dz.continuousAt.pow 2).div_const 2).add (s.frozen ht).dq.continuousAt).inv₀
    ha.ne', ?_, ?_⟩
  · change HasDerivAt id (s.bridge.b e t * ((s.bridge.z e t)^2/2 + s.r.q t)) t
    rw [b, inv_mul_cancel₀ ha.ne']
    exact hasDerivAt_id _
  · change HasDerivAt _ (s.bridge.b e t * (-s.r.k t * _)) t
    rw [b]
    apply dz.congr_deriv
    rw [← div_eq_inv_mul, div_eq_div_iff (mul_pos (by norm_num) (Real.sqrt_pos.2 hp)).ne' ha.ne']
    have he := s.bridge_energy hp
    have z : s.bridge.z e t = e+d := rfl
    linear_combination -2*s.r.k t*he - 2*s.r.k t*(s.bridge.z e t)*z

lemma bridge_ray' {t : ℝ} (ht : t ∈ s.I) (hq : 0 ≤ s.r.q t)
    (he : 0 < s.r.q t ∨ 0 < e) : s.Ray s.bridge e t := by
  have hp : 0 < e^2 + 2*s.r.q t := by rcases he with h|h <;> positivity
  have hz : 0 < s.bridge.z e t := by
    rcases he with h|h
    · have := Real.sqrt_lt_sqrt (sq_nonneg e) (by linarith only [h] : e^2 < e^2 + 2*s.r.q t)
      rw [Real.sqrt_sq_eq_abs] at this
      exact neg_lt_iff_pos_add'.mp ((neg_le_abs e).trans_lt this)
    · exact add_pos h (Real.sqrt_pos.2 hp)
  have ha : 0 < (s.bridge.z e t)^2/2 + s.r.q t := by positivity
  have dq := (s.q_smooth ht).comp (e, t) contDiffAt_snd
  have dz : ContDiffAt ℝ 1 (Function.uncurry s.bridge.z) (e, t) :=
    contDiffAt_fst.add ((((contDiffAt_fst.pow 2).add
      (contDiffAt_const.mul dq))).sqrt hp.ne')
  refine ⟨ht, hz, inv_pos.mpr ha, (s.E_iff hz).mpr (s.bridge_energy hp), ?_,
    contDiffAt_snd, dz, (((dz.pow 2).div_const 2).add dq).inv ha.ne'⟩
  have q := (s.q_smooth ht).continuousAt
  have z : ContinuousAt (s.bridge.z e) t :=
    dz.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have ep : ∀ᶠ t in 𝓝 t, 0 < e^2 + 2*s.r.q t :=
    (continuousAt_const.add (continuousAt_const.mul q)) (lt_mem_nhds hp)
  filter_upwards [s.near ht, ep,
    (((z.pow 2).div_const 2).add q).eventually (lt_mem_nhds ha)] with u hu pu au
  exact s.bridge_tangent hu pu au

lemma bridge_ray (e : ℝ) (hy : y ∈ s.I) (h : s.c < y) :
    s.Ray s.bridge e y :=
  s.bridge_ray' hy (s.q_pos hy h).le (.inl (s.q_pos hy h))

lemma bridge_pos (he : e ∈ packet) (hy : y ∈ s.I) (h : s.c ≤ y) :
    s.Ray s.bridge e y :=
  h.lt_or_eq.elim (s.bridge_ray e hy)
    fun h => s.bridge_ray' hy (h ▸ s.q_zero.ge) (.inr (pos he))

lemma bridge_c (he : e ∈ packet) : s.bridge.z e s.c = 2*e := by
  simp [bridge, Pair.zTr, s.q_zero, Real.sqrt_sq (pos he).le, two_mul]

lemma bridge_cover (hq : 0 ≤ s.r.q y) (hz : 0 < z) (he : s.E y z = e) :
    s.bridge.z e y = z := by
  have q := (s.E_iff hz).mp he
  have p : 0 < z-e := by nlinarith only [q, hz, hq]
  unfold bridge
  dsimp [Pair.zTr]
  rw [show e^2 + 2*s.r.q y = (z-e)^2 by rw [q]; ring, Real.sqrt_sq p.le]
  ring

/-! ### Potential coordinate -/

def slope : Set ℝ := {y | y ∈ s.I ∧ ∀ t ≤ y, s.r.k t < 0}

lemma slope_left (hy : y ∈ s.I) (h : y ≤ s.c) : y ∈ s.slope :=
  ⟨hy, fun _ ht => s.k_neg (ht.trans h)⟩

lemma slope_near (hy : y ∈ s.slope) : ∀ᶠ y in 𝓝 y, y ∈ s.slope := by
  obtain ⟨b, l, h⟩ := exists_Ico_subset_of_mem_nhds
    ((s.k_smooth hy.1).continuousAt (gt_mem_nhds (hy.2 y le_rfl))) (exists_gt _)
  filter_upwards [s.near hy.1, eventually_lt_nhds l] with y' hy' l'
  refine ⟨hy', fun t ht => (le_total t y).elim (hy.2 t) ?_⟩
  exact fun h' => h ⟨h', ht.trans_lt l'⟩

lemma slope_mono : StrictMonoOn s.r.q s.slope := by
  have con : OrdConnected s.slope :=
    ⟨fun _ ha _ hb _ ht => ⟨ordConnected_Ioo.out ha.1 hb.1 ht,
      fun _ h => hb.2 _ (h.trans ht.2)⟩⟩
  apply strictMonoOn_of_deriv_pos con.convex
    (fun _ hy => (s.frozen hy.1).dq.continuousAt.continuousWithinAt)
  intro y hy
  obtain ⟨m, k⟩ := interior_subset hy
  rw [(s.frozen m).dq.deriv]
  exact neg_pos.mpr (k y le_rfl)

def loc : ℝ → ℝ := Function.invFunOn s.r.q s.slope

lemma loc_q (hy : y ∈ s.slope) : s.loc (s.r.q y) = y :=
  s.slope_mono.injOn.leftInvOn_invFunOn hy

lemma q_open (hy : y ∈ s.slope) : map s.r.q (𝓝 y) = 𝓝 (s.r.q y) :=
  ((s.q_smooth hy.1).hasStrictDerivAt' (s.frozen hy.1).dq one_ne_zero).map_nhds_eq
    (neg_pos.mpr (hy.2 y le_rfl)).ne'

lemma loc_deriv (hy : y ∈ s.slope) : HasDerivAt s.loc (-s.r.k y)⁻¹ (s.r.q y) := by
  apply HasDerivAt.of_local_left_inverse (f := s.r.q)
  · rw [ContinuousAt, s.loc_q hy, ← s.q_open hy, tendsto_map'_iff]
    exact tendsto_id.congr' ((s.slope_near hy).mono fun _ ht => (s.loc_q ht).symm)
  · rw [s.loc_q hy]
    exact (s.frozen hy.1).dq
  · exact (neg_pos.mpr (hy.2 y le_rfl)).ne'
  · rw [← s.q_open hy, eventually_map]
    exact (s.slope_near hy).mono fun _ ht => congrArg _ (s.loc_q ht)

lemma loc_smooth (hy : y ∈ s.slope) : ContDiffAt ℝ 1 s.loc (s.r.q y) := by
  apply c1 (df := fun q => (-s.r.k (s.loc q))⁻¹)
  rw [← s.q_open hy, eventually_map]
  filter_upwards [s.slope_near hy] with t ht
  have q := s.loc_deriv ht
  have hm : s.loc (s.r.q t) ∈ s.slope := (s.loc_q ht).symm ▸ ht
  exact ⟨by rwa [s.loc_q ht], ((s.k_smooth hm.1).continuousAt.comp
    q.continuousAt).neg.inv₀ (neg_pos.mpr (hm.2 _ le_rfl)).ne'⟩

/-! ### Flank chart -/

def pot (e z : ℝ) := z^2/2 - e*z

def flank : Chart where
  y e z := s.loc (pot e z)
  z _ z := z
  b e z := (-s.r.k (s.loc (pot e z)) * z)⁻¹

lemma pot_deriv (e z : ℝ) : HasDerivAt (pot e) (z-e) z :=
  ((((hasDerivAt_id' z).pow 2).div_const 2).sub ((hasDerivAt_id' z).const_mul e)).congr_deriv
    (by ring)

lemma flank_y (hy : y ∈ s.slope) (hq : s.r.q y = pot e z) : s.flank.y e z = y := by
  rw [flank]
  dsimp
  rw [← hq, s.loc_q hy]

lemma flank_tangent (hy : y ∈ s.slope) (hq : s.r.q y = pot e z) (hz : 0 < z) :
    s.Tangent s.flank e z := by
  have d := (show HasDerivAt s.loc (-s.r.k y)⁻¹ (pot e z) by rw [← hq]; exact s.loc_deriv hy)
  have yp : HasDerivAt (s.flank.y e) ((-s.r.k y)⁻¹ * (z-e)) z :=
    d.comp z (pot_deriv e z)
  have yy := s.flank_y hy hq
  have b : s.flank.b e = fun t => (-s.r.k (s.flank.y e t) * t)⁻¹ := rfl
  have k := hy.2 _ le_rfl
  have n := (mul_pos (neg_pos.mpr k) hz).ne'
  rw [Tangent, b, yy]
  refine ⟨?_, yp.congr_deriv ?_, ?_⟩
  · have ck : ContinuousAt s.r.k (s.flank.y e z) := by rw [yy]; exact (s.k_smooth hy.1).continuousAt
    refine ((ck.comp yp.continuousAt).neg.mul continuousAt_id).inv₀ ?_
    simpa [yy] using n
  · dsimp only
    rw [yy, hq, show s.flank.z e z = z from rfl]
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff (neg_pos.mpr k).ne' n]
    unfold pot
    ring
  · dsimp only
    rw [yy, show s.flank.z e z = z from rfl, inv_mul_cancel₀ n]
    exact hasDerivAt_id z

lemma flank_at (hy : y ∈ s.slope) (hq : s.r.q y = pot e z) (hz : 0 < z) :
    s.Ray s.flank e z := by
  have yy := s.flank_y hy hq
  have hm : s.flank.y e z ∈ s.slope := yy.symm ▸ hy
  have yp : ContDiffAt ℝ 1 (Function.uncurry s.flank.y) (e, z) := by
    have h := s.loc_smooth hy
    rw [hq] at h
    exact h.comp (e, z) (((contDiffAt_snd.pow 2).div_const 2).sub
      (contDiffAt_fst.mul contDiffAt_snd))
  have n := mul_pos (neg_pos.mpr (hm.2 _ le_rfl)) hz
  refine ⟨hm.1, hz, inv_pos.mpr n, by rw [yy]; exact (s.E_iff hz).mpr hq, ?_, yp, contDiffAt_snd,
    ((((s.k_smooth hm.1).comp (e, z) (f := Function.uncurry s.flank.y) yp).neg).mul contDiffAt_snd).inv n.ne'⟩
  have mem : ∀ᶠ q in 𝓝 (pot e z), q ∈ s.r.q '' s.slope := by
    rw [← hq, ← s.q_open hy]
    exact image_mem_map (s.slope_near hy)
  filter_upwards [(pot_deriv e z).continuousAt.eventually mem, eventually_gt_nhds hz] with t ht tp
  obtain ⟨_, m, q⟩ := ht
  exact s.flank_tangent m q tp

lemma flank_packet (he : e ∈ packet) (hz : z ∈ Ioc 0 (2*e)) :
    s.Ray s.flank e z ∧ s.flank.y e z ∈ Icc (-4) s.c := by
  have seg : Icc (-4) s.c ⊆ s.I := fun _ hy =>
    s.base ⟨hy.1, hy.2.trans s.c_lt_m.le⟩
  have q : s.r.q (-4) = -4 := by
    have h := (s.valid.core s.i (-4) (by norm_num)).q
    norm_num at h
    exact h
  have i : pot e z ∈ Icc (s.r.q (-4)) (s.r.q s.c) := by
    rw [q, s.q_zero]
    unfold pot
    exact ⟨by nlinarith only [he.1, he.2, sq_nonneg (z-e)], by nlinarith only [hz.1, hz.2]⟩
  obtain ⟨y, hy, hq⟩ := intermediate_value_Icc s.core_lt.le
    (fun _ h => (s.q_smooth (seg h)).continuousAt.continuousWithinAt) i
  have sl := s.slope_left (seg hy) hy.2
  exact ⟨s.flank_at sl hq hz.1, by rw [s.flank_y sl hq]; exact hy⟩

lemma flank_ray (he : e ∈ packet) (hz : z ∈ Ioc 0 (2*e)) :
    s.Ray s.flank e z :=
  (s.flank_packet he hz).1

lemma flank_c (e : ℝ) : s.flank.y e (2*e) = s.c :=
  s.flank_y (s.slope_left s.c_mem le_rfl) (by rw [s.q_zero]; unfold pot; ring)

lemma turn (he : e ∈ packet) : e ∈ Ioc 0 (2*e) :=
  ⟨pos he, by linarith only [pos he]⟩

lemma tip (he : e ∈ packet) : 2*e ∈ Ioc 0 (2*e) :=
  ⟨by linarith only [pos he], le_rfl⟩

lemma flank_cover (hy : y ∈ s.I) (h : y < s.c) (hz : 0 < z) (he : s.E y z = e) :
    z ∈ Ioc 0 (2*e) ∧ s.flank.y e z = y :=
  ⟨⟨hz, by linarith only [he, s.E_left h hz]⟩,
    s.flank_y (s.slope_left hy h.le) ((s.E_iff hz).mp he)⟩

/-- From the turn to any point in the primary, the whole arc stays
at or below the final y level. -/
lemma flank_below (he : e ∈ packet) (hz : z ∈ Ioc 0 (2*e))
    {t} (ht : t ∈ [[e, z]]) : s.flank.y e t ≤ s.flank.y e z := by
  have t' := ordConnected_Ioc.uIcc_subset (turn he) hz ht
  obtain ⟨rt, mt⟩ := s.flank_packet he t'
  obtain ⟨rz, mz⟩ := s.flank_packet he hz
  rw [← s.slope_mono.le_iff_le (s.slope_left rt.mem mt.2) (s.slope_left rz.mem mz.2),
    (s.E_iff t'.1).mp rt.energy, (s.E_iff hz.1).mp rz.energy]
  rcases mem_uIcc.mp ht with h|h <;> nlinarith only [h.1, h.2]

/-! ## Variation of constants on a ray -/

abbrev Driver := ℝ → ℂ × ℂ
def drive (h : Column) : Driver := fun y => (h.v y, h.w y)

def source (d : Driver) (y z : ℝ) : ℂ :=
  -(d y).1 * Pair.fy s.r y z + (d y).2 * z * Pair.fz s.r y z

def Path (C : Chart) (e a b : ℝ) : Prop :=
  ∀ t ∈ [[a, b]], s.Ray C e t

def traceGas (h : Column) (C : Chart) (e t : ℝ) := h.g (C.y e t) (C.z e t)

def factor (C : Chart) (e a t : ℝ) : ℂ :=
  Complex.exp (∫ u in a..t, (-(1+s.lam) * (C.b e u : ℂ)))

def feed (d : Driver) (C : Chart) (e a t : ℝ) :=
  s.factor C e a t * C.b e t * s.source d (C.y e t) (C.z e t)

/-- Forward or backward propagation from a to b. -/
def carry (d : Driver) (C : Chart) (e a b : ℝ) (u : ℂ) :=
  (u + ∫ t in a..b, s.feed d C e a t) / s.factor C e a b

variable {s} {C : Chart} {a b t : ℝ}

lemma carry_inj (d : Driver) (s : Setup) (C : Chart) (e a b : ℝ) :
    Function.Injective (s.carry d C e a b) :=
  fun _ _ h => add_right_cancel ((div_left_inj' (Complex.exp_ne_zero _)).mp h)

lemma Path.sub (P : s.Path C e a b) (ht : t ∈ [[a, b]]) : s.Path C e a t :=
  fun _ hu => P _ (uIcc_subset_uIcc left_mem_uIcc ht hu)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ∞ω} {A B E' : X → ℝ} {x : X}

lemma smooth_integral (hn : n ≤ 1) {f : X → ℝ → ℂ} (ha : ContDiffAt ℝ n A x)
    (hb : ContDiffAt ℝ n B x)
    (hf : ∀ t ∈ [[A x, B x]], ContDiffAt ℝ n (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (fun u => ∫ t in A u..B u, f u t) x := by
  have eq : (fun u => ∫ t in A u..B u, f u t) = fun u =>
      (B u - A u) • ∫ t in Icc (0:ℝ) 1, f u ((B u - A u)*t + A u) := by
    funext u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.smul_integral_comp_mul_add, mul_one, mul_zero, zero_add, sub_add_cancel]
  rw [eq]
  refine (hb.sub ha).smul (contDiffAt_setIntegral_compact isCompact_Icc ?_
    (hn.trans_lt (by simp)).ne)
  rintro t ⟨ht, lt⟩
  have m : (B x - A x)*t + A x ∈ [[A x, B x]] := by
    rcases le_total (A x) (B x) with h|h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith only [h, ht, lt]
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith only [h, ht, lt]
  exact (hf _ m).comp (x, t) (contDiffAt_fst.prodMk
    ((((hb.sub ha).comp _ contDiffAt_fst).mul contDiffAt_snd).add (ha.comp _ contDiffAt_fst)))

lemma liftC {f : X → ℝ} (h : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun x => (f x : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

lemma Path.factor (P : s.Path C (E' x) (A x) (B x)) (hn : n ≤ 1)
    (he : ContDiffAt ℝ n E' x) (ha : ContDiffAt ℝ n A x) (hb : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun x => s.factor C (E' x) (A x) (B x)) x := by
  refine (smooth_integral hn ha hb (f := fun x t => -(1+s.lam) * (C.b (E' x) t : ℂ)) ?_).cexp
  intro t ht
  exact contDiffAt_const.mul (liftC (((P t ht).b.of_le hn).comp (x, t)
    ((he.comp _ contDiffAt_fst).prodMk contDiffAt_snd)))

lemma Path.carry {d : X → Driver} {f : X → ℂ} (P : s.Path C (E' x) (A x) (B x))
    (hn : n ≤ 1) (hd : ∀ y ∈ s.I, ContDiffAt ℝ n (Function.uncurry d) (x, y))
    (he : ContDiffAt ℝ n E' x) (ha : ContDiffAt ℝ n A x) (hb : ContDiffAt ℝ n B x)
    (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun x => s.carry (d x) C (E' x) (A x) (B x) (f x)) x := by
  simp only [Setup.carry, div_eq_mul_inv]
  refine (hf.add (smooth_integral hn ha hb
    (f := fun x => s.feed (d x) C (E' x) (A x)) ?_)).mul
    ((P.factor hn he ha hb).inv (by exact Complex.exp_ne_zero _))
  intro t ht
  have R := P _ ht
  have eh := he.comp (x, t) contDiffAt_fst
  have yy := (R.y.of_le hn).comp (x, t) (eh.prodMk contDiffAt_snd)
  have zz := (R.z.of_le hn).comp (x, t) (eh.prodMk contDiffAt_snd)
  have v := (hd _ R.mem).comp (x, t) (contDiffAt_fst.prodMk yy)
  have fy := ((s.fy_smooth R.mem R.pos).of_le hn).comp (x, t) (yy.prodMk zz)
  have fz := ((s.fz_smooth R.mem R.pos).of_le hn).comp (x, t) (yy.prodMk zz)
  exact (((P.sub ht).factor hn eh (ha.comp (x, t) contDiffAt_fst) contDiffAt_snd).mul
    (liftC ((R.b.of_le hn).comp (x, t) (eh.prodMk contDiffAt_snd)))).mul
    ((v.fst.neg.mul (liftC fy)).add ((v.snd.mul (liftC zz)).mul (liftC fz)))

end

lemma Path.d_weight (P : s.Path C e a b) (ht : t ∈ [[a, b]]) :
    HasDerivAt (fun t => ∫ u in a..t, (-(1+s.lam) * (C.b e u : ℂ)))
      (-(1+s.lam) * (C.b e t : ℂ)) t := by
  let f := fun t => -(1+s.lam) * (C.b e t : ℂ)
  have cf x (hx : ContinuousAt (C.b e) x) : ContinuousAt f x :=
    continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hx)
  have around : ∀ᶠ u in 𝓝 t, ContinuousAt f u :=
    (P t ht).tangent.mono fun u h => cf u h.1
  obtain ⟨_, sub, o, m⟩ := mem_nhds_iff.mp around
  have on : ContinuousOn f [[a, t]] :=
    fun u hu => (cf _ ((P.sub ht) u hu).tangent.self_of_nhds.1).continuousWithinAt
  exact (intervalIntegral.integral_hasDerivAt_right on.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter o (fun _ h => sub h) t m) (sub m))

lemma Path.d_factor (P : s.Path C e a b) (ht : t ∈ [[a, b]]) :
    HasDerivAt (s.factor C e a)
      (s.factor C e a t * (-(1+s.lam) * (C.b e t : ℂ))) t := by
  exact (P.d_weight ht).cexp

/-! ### Linearity of propagation -/
lemma Path.feed_integrable (P : s.Path C e a b) {d : Driver}
    (hd : ∀ y ∈ s.I, ContinuousAt d y) : IntervalIntegrable (s.feed d C e a) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have R := P t ht
  obtain ⟨cb, dy, dz⟩ := R.tangent.self_of_nhds
  have yz := dy.continuousAt.prodMk dz.continuousAt
  have fy := (liftC (s.fy_smooth R.mem R.pos)).continuousAt
  have fz := (liftC (s.fz_smooth R.mem R.pos)).continuousAt
  have v := (hd _ R.mem).comp dy.continuousAt
  have input := (v.fst.neg.mul (fy.comp (x := t) yz)).add ((v.snd.mul
    (Complex.continuous_ofReal.continuousAt.comp dz.continuousAt)).mul (fz.comp (x := t) yz))
  exact (((P.d_factor ht).continuousAt.mul
    (Complex.continuous_ofReal.continuousAt.comp cb)).mul input).continuousWithinAt

lemma Path.blend (P : s.Path C e a b) {d d' : Driver} (hd : Continuous d) (hd' : Continuous d')
    (u u' c : ℂ) :
    s.carry (d + c • d') C e a b (u + c*u') =
      s.carry d C e a b u + c * s.carry d' C e a b u' := by
  have eq : s.feed (d + c • d') C e a =
      fun t => s.feed d C e a t + c * s.feed d' C e a t := by
    funext t
    simp [feed, source]
    ring
  unfold Setup.carry
  rw [eq, intervalIntegral.integral_add (P.feed_integrable (fun _ _ => hd.continuousAt))
    ((P.feed_integrable (fun _ _ => hd'.continuousAt)).const_mul _), intervalIntegral.integral_const_mul]
  ring

lemma Path.inactive (P : s.Path C e a b) (h : ¬ s.Active e) (d : Driver) :
    s.carry d C e a b 0 = 0 := by
  have off (t) (ht : t ∈ [[a, b]]) : s.feed d C e a t = 0 := by
    have R := P t ht
    obtain ⟨g, g'⟩ := s.grad_zero R.mem (not_ne_iff.mp
      (((s.gas R.mem R.pos).not).mpr (by rwa [R.energy])))
    simp [feed, source, g, g']
  rw [Setup.carry, intervalIntegral.integral_congr (g := fun _ => 0) off]
  simp

/-- A response solving the radial and transport equations. -/
structure Solution (s : Setup) (h : Column) : Prop extends
    Column.Weak h s.r s.lam s.I s.c s.m

namespace Solution

variable {h : Column} (H : s.Solution h)
include H

lemma drv (hy : y ∈ s.I) : ContDiffAt ℝ 1 (drive h) y :=
  (H.low _ hy).v.prodMk (H.low _ hy).w

lemma trace_deriv (R : s.Ray C e t) :
    HasDerivAt (traceGas h C e)
      ((C.b e t : ℂ) * ((1+s.lam) * traceGas h C e t +
        s.source (drive h) (C.y e t) (C.z e t))) t := by
  apply (H.transport _ _ _ _ R.mem R.pos R.tangent).congr_deriv
  unfold source traceGas drive
  dsimp
  ring

lemma ride' (P : s.Path C e a b) {d : Driver}
    (hd : ∀ t ∈ [[a, b]], d (C.y e t) = drive h (C.y e t)) :
    s.carry d C e a b (traceGas h C e a) = traceGas h C e b := by
  have eq t (ht : t ∈ [[a, b]]) : s.feed d C e a t = s.feed (drive h) C e a t := by
    rw [feed, feed, source, source, hd t ht]
  have D t (ht : t ∈ [[a, b]]) :
      HasDerivAt (s.factor C e a * traceGas h C e) (s.feed (drive h) C e a t) t :=
    ((P.d_factor ht).mul (H.trace_deriv (P t ht))).congr_deriv (by unfold feed; ring)
  have fac : s.factor C e a a = 1 := by simp [factor]
  rw [carry, intervalIntegral.integral_congr eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt D
      (P.feed_integrable fun _ m => (H.drv m).continuousAt),
    div_eq_iff (show s.factor C e a b ≠ 0 from Complex.exp_ne_zero _)]
  rw [Pi.mul_apply, Pi.mul_apply, fac]
  ring

lemma ride (P : s.Path C e a b) :
    s.carry (drive h) C e a b (traceGas h C e a) = traceGas h C e b :=
  H.ride' P (fun _ _ => rfl)

/-- Trace regularity propagates along a differentiable family of arcs. -/
lemma smooth_trace {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E' A B : X → ℝ} {x : X} (he : ContDiffAt ℝ 1 E' x)
    (ha : ContDiffAt ℝ 1 A x) (hb : ContDiffAt ℝ 1 B x)
    (P : ∀ᶠ t in 𝓝 x, s.Path C (E' t) (A t) (B t))
    (hf : ContDiffAt ℝ 1 (fun t => traceGas h C (E' t) (A t)) x) :
    ContDiffAt ℝ 1 (fun t => traceGas h C (E' t) (B t)) x :=
  (P.self_of_nhds.carry (d := fun _ => drive h) le_rfl
    (fun y m => (H.drv m).comp (x, y) contDiffAt_snd)
    he ha hb hf).congr_of_eventuallyEq (P.mono fun _ p => (H.ride p).symm)

end Solution

/-! ### Upgrade off-horizon gas regularity from section traces -/

variable (s)

lemma bridge_path (e) (ma : a ∈ s.I) (mb : b ∈ s.I) (ha : s.c < a) (hb : s.c < b) :
    s.Path s.bridge e a b :=
  fun _ ht => s.bridge_ray e (s.uIcc ma mb ht) (ordConnected_Ioi.uIcc_subset ha hb ht)

lemma bridge_pos_path (he : e ∈ packet) (ma : a ∈ s.I) (mb : b ∈ s.I)
    (ha : s.c ≤ a) (hb : s.c ≤ b) : s.Path s.bridge e a b :=
  fun _ ht => s.bridge_pos he (s.uIcc ma mb ht) (ordConnected_Ici.uIcc_subset ha hb ht)

lemma flank_path (he : e ∈ packet) (ha : a ∈ Ioc 0 (2*e)) (hb : b ∈ Ioc 0 (2*e)) :
    s.Path s.flank e a b :=
  fun _ ht => s.flank_ray he (ordConnected_Ioc.uIcc_subset ha hb ht)

lemma cross (he : e ∈ packet) (h : Column) :
    traceGas h s.bridge e s.c = traceGas h s.flank e (2*e) := by
  rw [traceGas, traceGas, s.flank_c, s.bridge_c he]
  rfl

lemma away (he : |e| ∉ packet) : ∀ᶠ t in 𝓝 e, ¬ s.Active t := by
  have h : |e| ∈ (Icc 1.7 1.8)ᶜ := fun m => he (wider m)
  exact (continuous_abs.continuousAt.eventually
    (isClosed_Icc.isOpen_compl.eventually_mem h)).mono fun _ ht a => ht (s.abs_active a)

/-- Positive packet datum: zero at the turns. -/
def Turn (h : Column) := ∀ e ∈ packet, traceGas h s.flank e e = 0

/-- Negative packet datum: zero at a section in the bridge. -/
def Cut (h : Column) (a : ℝ) := ∀ e, -e ∈ packet → traceGas h s.bridge e a = 0

def TipSmooth (h : Column) := ∀ e ∈ packet,
  ContDiffAt ℝ 1 (fun e => traceGas h s.flank e (2*e)) e

structure Phase (h : Column) (y z : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 (Function.uncurry h.g) (y, z)
  transport : fderiv ℝ (Function.uncurry h.g) (y, z) (z^2/2 + s.r.q y, -s.r.k y * z) =
    (1+s.lam)*h.g y z - h.v y * Pair.fy s.r y z + h.w y * z * Pair.fz s.r y z

structure Strong (h : Column) : Prop extends s.Solution h where
  phase : ∀ y ∈ s.I, y ≠ s.c → ∀ z, 0 < z → s.Phase h y z

lemma packet_near (he : e ∈ packet) : ∀ᶠ t in 𝓝 e, t ∈ packet :=
  isOpen_Ioo.mem_nhds he

namespace Solution

variable {s} {h : Column} (H : s.Solution h)
include H

lemma tipSmooth (g : s.Turn h) : s.TipSmooth h :=
  fun _ he => H.smooth_trace (A := id) contDiffAt_id contDiffAt_id
    (contDiffAt_const.mul contDiffAt_id)
    ((packet_near he).mono fun _ m => s.flank_path m (turn m) (tip m))
    (contDiffAt_const.congr_of_eventuallyEq ((packet_near he).mono g))

lemma phase_ray (d : ContDiffAt ℝ 1 (Function.uncurry h.g) (y, z))
    (R : s.Ray C e t) (hy : C.y e t = y) (hz : C.z e t = z) : s.Phase h y z := by
  subst y z
  refine ⟨d, ?_⟩
  obtain ⟨_, dy, dz⟩ := R.tangent.self_of_nhds
  let v : ℝ × ℝ := ((C.z e t)^2/2 + s.r.q (C.y e t), -s.r.k (C.y e t) * C.z e t)
  have dz' : HasDerivAt (fun t => (C.y e t, C.z e t)) (C.b e t • v) t := dy.prodMk dz
  have dtrace := (d.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dz'
  have ht := dtrace.unique (H.trace_deriv R)
  rw [map_smul, Complex.real_smul] at ht
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr R.speed.ne') ht).trans
    (by unfold traceGas source drive; dsimp; ring)

lemma phase_away (hy : y ∈ s.I) (hz : 0 < z) (off : |s.E y z| ∉ packet) : s.Phase h y z := by
  have near := (s.E_smooth hy hz).continuousAt.eventually (s.away off)
  have eq : Function.uncurry h.g =ᶠ[𝓝 (y, z)] fun _ => 0 := by
    filter_upwards [near, continuousAt_fst.eventually (s.near hy),
      continuousAt_snd.eventually (eventually_gt_nhds hz)] with p n m pz
    exact of_not_not (fun g => n ((s.gas m pz).mp (H.band _ m _ pz g)))
  refine ⟨contDiffAt_const.congr_of_eventuallyEq eq, ?_⟩
  have g : h.g y z = 0 := eq.self_of_nhds
  obtain ⟨fy, fz⟩ := s.grad_zero hy (of_not_not ((s.gas hy hz).not.mpr near.self_of_nhds))
  simp [eq.fderiv_eq, g, fy, fz]

lemma upgrade (g : s.TipSmooth h) (ma : a ∈ s.I) (ha : s.c < a) (cut : s.Cut h a) :
    s.Strong h := by
  refine ⟨H, ?_⟩
  intro y hy hne z hz
  by_cases m : |s.E y z| ∈ packet
  swap; · exact H.phase_away hy hz m
  have d := s.E_smooth hy hz
  have ny : ∀ᶠ p in 𝓝 (y, z), p.1 ∈ s.I := continuousAt_fst.eventually (s.near hy)
  have nz : ∀ᶠ p in 𝓝 (y, z), 0 < p.2 := continuousAt_snd.eventually (eventually_gt_nhds hz)
  rcases hne.lt_or_gt with hl|hr
  · rw [abs_of_pos ((half_pos hz).trans (s.E_left hl hz))] at m
    have nm := d.continuousAt.eventually (packet_near m)
    obtain ⟨zp, yy⟩ := s.flank_cover hy hl hz rfl
    refine H.phase_ray ?_ (s.flank_ray m zp) yy rfl
    have l : ∀ᶠ p in 𝓝 (y, z), p.1 < s.c :=
      continuousAt_fst.eventually (eventually_lt_nhds hl)
    have pre := (g _ m).comp (y, z) (f := Function.uncurry s.E) d
    refine (H.smooth_trace (C := s.flank) d
      (contDiffAt_const.mul d) contDiffAt_snd ?_ pre).congr_of_eventuallyEq ?_
    · filter_upwards [ny, nz, l, nm] with p py pz pl pe
      exact s.flank_path pe (tip pe) (s.flank_cover py pl pz rfl).1
    · filter_upwards [ny, nz, l] with p py pz pl
      dsimp only [traceGas, Function.uncurry]
      rw [(s.flank_cover py pl pz rfl).2]
      rfl
  · refine H.phase_ray ?_ (s.bridge_ray _ hy hr) rfl (s.bridge_cover (s.q_pos hy hr).le hz rfl)
    have r : ∀ᶠ p in 𝓝 (y, z), s.c < p.1 :=
      continuousAt_fst.eventually (eventually_gt_nhds hr)
    have eq : Function.uncurry h.g =ᶠ[𝓝 (y, z)]
        fun t => traceGas h s.bridge (Function.uncurry s.E t) t.1 := by
      filter_upwards [ny, nz, r] with p py pz pr
      dsimp only [traceGas, Function.uncurry]
      rw [s.bridge_cover (s.q_pos py pr).le pz rfl]
      rfl
    rcases le_total 0 (s.E y z) with pos|neg
    · rw [abs_of_nonneg pos] at m
      have nm := d.continuousAt.eventually (packet_near m)
      refine (H.smooth_trace (C := s.bridge) d (contDiffAt_const (c := s.c))
        contDiffAt_fst ?_ ?_).congr_of_eventuallyEq eq
      · filter_upwards [ny, r, nm] with p py pr pe
        exact s.bridge_pos_path pe s.c_mem py le_rfl pr.le
      · exact ((g _ m).comp (y, z) (f := Function.uncurry s.E) d).congr_of_eventuallyEq
          (nm.mono fun _ pm => s.cross pm h)
    · rw [abs_of_nonpos neg] at m
      refine (H.smooth_trace (C := s.bridge) d (contDiffAt_const (c := a))
        contDiffAt_fst ?_ ?_).congr_of_eventuallyEq eq
      · filter_upwards [ny, r] with p py pr
        exact s.bridge_path _ ma py ha pr
      · exact contDiffAt_const.congr_of_eventuallyEq
          ((d.continuousAt.neg.eventually (packet_near m)).mono fun _ pm => cut _ pm)

end Solution

/-! ## The compact compensator

Given a choice of cut and a set of metric readings, we can predict the
seam gas trace arising from zero turn and cut data. We put this prediction
in the profile slot (with compensation at the seam for the change of
argument). This is continuous linear on readings, so will be compact after
composition with `Rig.readout`.

All the arcs involved stay within the interval of the readings.
-/

open scoped BoundedContinuousFunction
open Classical

def readDrive (r : s.Readings) : Driver :=
  fun y => r.1 (projIcc _ _ s.core_m.le y)

def toTip (r : s.Readings) (e : ℝ) :=
  s.carry (s.readDrive r) s.flank e e (2*e) 0

def posGuess (r : s.Readings) (e : ℝ) :=
  s.carry (s.readDrive r) s.bridge e s.c s.m (s.toTip r e)

def negGuess (a) (r : s.Readings) (e : ℝ) :=
  s.carry (s.readDrive r) s.bridge e a s.m 0

def guess (a) (r : s.Readings) (e : ℝ) :=
  if e ∈ packet then s.posGuess r e
  else if -e ∈ packet then s.negGuess a r e
  else 0

def pay (a : ℝ) (r : s.Readings) (z : ℝ) : ℂ :=
  if 0 < z then
    s.guess a r (s.E s.m z) +
      (s.readDrive r s.m).1 * z * Pair.fz s.r s.m z / (2 * (s.r.q s.m : ℂ))
  else 0

lemma guess_neg (he : -e ∈ packet) (a) (r : s.Readings) :
    s.guess a r e = s.negGuess a r e := by
  rw [guess, ite_eq_right, ite_eq_left he]
  exact fun m => (neg_pos.mp (pos he)).not_ge (pos m).le

lemma turnPath (he : e ∈ packet) : s.Path s.flank e e (2*e) :=
  s.flank_path he (turn he) (tip he)

lemma tipPath (he : e ∈ packet) : s.Path s.bridge e s.c s.m :=
  s.bridge_pos_path he s.c_mem s.m_mem le_rfl s.c_lt_m.le

lemma cutPath (ha : a ∈ Ioc s.c s.m) (e) : s.Path s.bridge e a s.m :=
  s.bridge_path e (s.base ⟨(s.core_lt.trans ha.1).le, ha.2⟩) s.m_mem ha.1 s.c_lt_m

lemma read_cont (r : s.Readings) : Continuous (s.readDrive r) :=
  r.1.continuous.comp continuous_projIcc

section
variable {s} (ha : a ∈ Ioc s.c s.m)
include ha

lemma guess_off (he : ¬ s.Active e) (r) : s.guess a r e = 0 := by
  unfold guess
  split
  · rename_i m
    rw [posGuess, toTip, (s.turnPath m).inactive he, (s.tipPath m).inactive he]
  · split
    · exact (s.cutPath ha _).inactive he _
    · rfl

lemma pay_off (h : s.r.f s.m z = 0) (r) : s.pay a r z = 0 := by
  unfold pay
  split
  · rename_i hz
    rw [guess_off ha (fun m => ((s.gas s.m_mem hz).mpr m) h), (s.grad_zero s.m_mem h).2]
    simp
  · rfl

lemma guess_blend (r r' : s.Readings) (c : ℂ) (e) :
    s.guess a (r + c • r') e = s.guess a r e + c * s.guess a r' e := by
  have hr := s.read_cont r
  have hr' := s.read_cont r'
  have B (C : Chart) (x y) (P : s.Path C e x y) :
      s.carry (s.readDrive (r + c • r')) C e x y 0 =
        s.carry (s.readDrive r) C e x y 0 + c * s.carry (s.readDrive r') C e x y 0 := by
    simpa only [mul_zero, add_zero] using! P.blend hr hr' 0 0 c
  unfold guess
  split
  · rename_i m
    unfold posGuess toTip
    rw [B _ _ _ (s.turnPath m)]
    exact (s.tipPath m).blend hr hr' _ _ _
  · split
    · exact B _ _ _ (s.cutPath ha _)
    · simp

lemma pay_blend (r r' : s.Readings) (c : ℂ) (z) :
    s.pay a (r + c • r') z = s.pay a r z + c * s.pay a r' z := by
  have eq : (s.readDrive (r + c • r') s.m).1 =
      (s.readDrive r s.m).1 + c * (s.readDrive r' s.m).1 := rfl
  unfold pay
  split
  · rw [guess_blend ha, eq]; ring
  · simp

lemma guess_cont : Continuous (Function.uncurry (s.guess a)) := by
  let d := fun x : s.Readings × ℝ => s.readDrive x.1
  have dc : ContDiff ℝ 0 (Function.uncurry d) :=
    contDiff_zero.mpr (continuous_fst.fst.fst.eval (continuous_projIcc.comp continuous_snd))
  have n : (0 : ℕ∞ω) ≤ 1 := by simp
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases m : |x.2| ∈ packet
  swap
  · exact continuousAt_const.congr
      ((continuousAt_snd.eventually (s.away m)).mono fun t h => (guess_off ha h t.1).symm)
  have hd := fun y (_ : y ∈ s.I) => dc.contDiffAt (x := (x, y))
  rcases le_total 0 x.2 with p|p
  · rw [abs_of_nonneg p] at m
    have f : ContDiffAt ℝ 0 (Function.uncurry s.toTip) x :=
      (s.turnPath m).carry n hd contDiffAt_snd contDiffAt_snd
        (contDiffAt_const.mul contDiffAt_snd) contDiffAt_const
    have g : ContDiffAt ℝ 0 (Function.uncurry s.posGuess) x :=
      (s.tipPath m).carry n hd contDiffAt_snd contDiffAt_const contDiffAt_const f
    refine g.continuousAt.congr ((continuousAt_snd.eventually (packet_near m)).mono ?_)
    intro t mt
    dsimp only [Function.uncurry]
    rw [guess, ite_eq_left mt]
  · rw [abs_of_nonpos p] at m
    have g : ContDiffAt ℝ 0 (Function.uncurry (s.negGuess a)) x :=
      (s.cutPath ha _).carry n hd contDiffAt_snd contDiffAt_const contDiffAt_const contDiffAt_const
    exact g.continuousAt.congr ((continuousAt_snd.neg.eventually (packet_near m)).mono
      fun _ mt => (s.guess_neg mt _ _).symm)

lemma pay_cont : Continuous (Function.uncurry (s.pay a)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases le_or_gt x.2 0 with p|p
  · have m := abs_pos.mpr (s.q_pos s.m_mem s.c_lt_m).ne'
    have h : ∀ᶠ t in 𝓝 x, 6000*t.2 < |s.r.q s.m| :=
      (continuousAt_const.mul continuousAt_snd) (gt_mem_nhds (by dsimp; linarith only [p, m]))
    exact continuousAt_const.congr (h.mono fun _ ht =>
      (pay_off ha (not_ne_iff.mp fun g => ht.not_ge (s.momentum s.m_mem g)) _).symm)
  · have yp : ContinuousAt (fun t => (s.m, t.2)) x := continuousAt_const.prodMk continuousAt_snd
    have g := (guess_cont ha).continuousAt.comp (x := x)
      (continuousAt_fst.prodMk ((s.E_smooth s.m_mem p).continuousAt.comp (x := x) yp))
    have f := (liftC (s.fz_smooth s.m_mem p)).continuousAt.comp (x := x) yp
    have r : ContinuousAt (fun t => (s.readDrive t.1 s.m).1) x :=
      (continuous_fst.fst.eval continuous_const).fst.continuousAt
    refine (g.add (((r.mul (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)).mul f).div_const
      (2 * (s.r.q s.m : ℂ)))).congr ?_
    filter_upwards [continuousAt_snd.eventually (eventually_gt_nhds p)] with t pt
    exact (ite_eq_left pt).symm

lemma pay_clm : ∃ L : s.Readings →L[ℂ] ↥(slots s.r s.m),
    ∀ r z, (L r).val z = s.pay a r z := by
  have off r z (h : z ∉ Icc (0:ℝ) 10000) : s.pay a r z = 0 :=
    pay_off ha (not_ne_iff.mp (fun g => h
      (Ioo_subset_Icc_self ((s.frozen s.m_mem).support z g)))) r
  have mem (r) : ∃ f : ↥(slots s.r s.m), ∀ z, f.val z = s.pay a r z := by
    have c := (pay_cont ha).comp (continuous_const (y := r) |>.prodMk continuous_id')
    obtain ⟨B, b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 10000)).exists_bound_of_continuousOn c.continuousOn
    have bound z : ‖s.pay a r z‖ ≤ max B 0 := by
      by_cases h : z ∈ Icc (0:ℝ) 10000
      · exact (b z h).trans (le_max_left _ _)
      · rw [off _ _ h, norm_zero]
        exact le_max_right _ _
    exact ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup _ c _ bound,
      fun _ hz => pay_off ha hz _⟩, fun _ => rfl⟩
  choose f hf using mem
  have blend (r r') (c : ℂ) : f (r + c • r') = f r + c • f r' := by
    apply Subtype.ext
    ext z : 1
    change (f _).val z = (f r).val z + c * (f r').val z
    rw [hf, hf, hf, pay_blend ha]
  have add (r r') : f (r+r') = f r + f r' := by simpa using blend r r' 1
  have z : f 0 = 0 := by simpa using (add 0 0).symm
  have smul (c : ℂ) r : f (c • r) = c • f r := by simpa [z] using blend 0 r c
  refine ⟨⟨⟨⟨f, add⟩, smul⟩, ?_⟩, hf⟩
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ev : ∀ᶠ v in 𝓝 r, ∀ z ∈ Icc (0:ℝ) 10000,
      ‖s.pay a v z - s.pay a r z‖ ≤ ε/2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z _ => ?_
    have c : ContinuousAt (fun x => ‖s.pay a x.1 x.2 - s.pay a r x.2‖) (r, z) :=
      ((pay_cont ha).sub ((pay_cont ha).comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
    exact c (ge_mem_nhds (by simpa using half_pos hε))
  filter_upwards [ev] with v hv
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change ‖(f v).val - (f r).val‖ ≤ ε/2
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun z => ?_
  rw [BoundedContinuousFunction.sub_apply, hf, hf]
  by_cases h : z ∈ Icc (0:ℝ) 10000
  · exact hv z h
  · rw [off _ _ h, off _ _ h, sub_self, norm_zero]
    exact (half_pos hε).le

lemma Response.driven {X : Type} [Zero X] {x : X} {u : s.Controls} {r : s.Readings}
    {h : Column} (R : s.Response x u r h)
    (hp : ∀ z, u.2.val z = s.pay a r z) :
    s.Turn h ∧ s.Cut h a := by
  let d := s.readDrive r
  have D y (hy : y ∈ Icc (-4) s.m) : d y = drive h y := by
    rw [show d y = r.1 (projIcc _ _ s.core_m.le y) from rfl, projIcc_of_mem _ hy]
    exact R.interval _
  have M (e) : traceGas h s.bridge e s.m = s.guess a r e := by
    have ray := s.bridge_ray e s.m_mem s.c_lt_m
    have v : (s.readDrive r s.m).1 = h.v s.m :=
      congrArg Prod.fst (D _ ⟨s.core_m.le, le_rfl⟩)
    have energy : s.E s.m (s.bridge.z e s.m) = e := ray.energy
    change h.g s.m (s.bridge.z e s.m) = _
    rw [R.injected _ ray.pos, hp, pay, ite_eq_left ray.pos, v, energy, add_sub_cancel_right]
  have H : s.Solution h := ⟨R.weak⟩
  have start {e y} (hy : y ∈ Icc s.c s.m) (P : s.Path s.bridge e y s.m)
      {v} (hv : s.guess a r e = s.carry d s.bridge e y s.m v) :
      traceGas h s.bridge e y = v := by
    apply carry_inj d s s.bridge e y s.m
    rw [H.ride' P, M, hv]
    intro t ht
    rw [uIcc_of_le hy.2] at ht
    exact D t ⟨s.core_lt.le.trans (hy.1.trans ht.1), ht.2⟩
  constructor
  · intro e he
    have path := s.turnPath he
    apply carry_inj d s s.flank e e (2*e)
    rw [H.ride' path, ← s.cross he]
    · apply start ⟨le_rfl, s.c_lt_m.le⟩ (s.tipPath he)
      rw [guess, ite_eq_left he]
      rfl
    · intro t ht
      have m := (s.flank_packet he (ordConnected_Ioc.uIcc_subset (turn he) (tip he) ht)).2
      exact D _ ⟨m.1, m.2.trans s.c_lt_m.le⟩
  · intro e he
    exact start ⟨ha.1.le, ha.2⟩ (s.cutPath ha e) (s.guess_neg he _ _)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup
