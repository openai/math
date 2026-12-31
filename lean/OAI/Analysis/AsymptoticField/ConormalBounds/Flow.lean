module

public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Flow.Regularity
import OAI.Analysis.AsymptoticField.Transport
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace ConormalBounds

open Set Metric
open scoped FastCol

variable [Scale] {d : ℕ}

def coFlow (v : AsymptoticVector d → AsymptoticVector d)
    (z : 𝓡) (x : AsymptoticVector d) : AsymptoticVector d :=
  cflow (fun _ => v) 0 z x

/-- Regular letters on a domain with room to flow for times of norm < 1. -/
structure CoChart (P : Set (AsymptoticVector d → AsymptoticVector d))
    (S : Set (AsymptoticVector d)) (R : ℝ) : Prop where
  pos : 0 < R
  thick : ∀ x ∈ S, ball x R ⊆ S
  reg : ∀ v ∈ P, RegularOn v S
  norm : ∀ v ∈ P, ∀ x ∈ S, ‖v x‖ ≤ R
  diff : ∀ v ∈ P, ∀ x ∈ S, ‖fderiv 𝓡 v x‖ ≤ 1

theorem coFlow_zero (v : AsymptoticVector d → AsymptoticVector d)
    (x : AsymptoticVector d) : coFlow v 0 x = x :=
  cflow_self

namespace CoChart

open Filter Function
open scoped Topology

variable {P : Set (AsymptoticVector d → AsymptoticVector d)} {S : Set (AsymptoticVector d)} {R : ℝ}
variable {v : AsymptoticVector d → AsymptoticVector d} {x y : AsymptoticVector d} {z : 𝓡}

section Short

theorem isOpen (h : CoChart P S R) : IsOpen S :=
  Metric.isOpen_iff.mpr fun x hx => ⟨R, h.pos, h.thick x hx⟩

variable {p q : 𝓡 → AsymptoticVector d}

private theorem linStable {w : AsymptoticVector d → AsymptoticVector d} (hw : Regular w)
    (hp : CTraj (fun _ => w) p (uIcc 0 z))
    (hz : ‖z‖ < 1) (hd : ∀ t ∈ uIcc 0 z, ‖fderiv 𝓡 w (p t)‖ ≤ 1) :
    LinStable (clin (fun _ => w) p) 0 z 1 where
  nonneg := zero_le_one
  ni := by
    have ht := (hw.tangent uniqueDiffOn_univ).ni
    refine (ht.comp
      ((hp.ni.comp NearlyInternalOn.id.fst (fun _ h => h.1)).prod NearlyInternalOn.id.snd)
      (fun _ _ => ⟨trivial, trivial⟩)).congr ?_
    intro q _
    simp [uncurry, clin]
  linear _ _ := ⟨_, rfl⟩
  bound s hs t ht q hq := by
    have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
    rw [one_mul]
    refine (hq.ni.small_gronwall hq.deriv ?_ zero_le_one
      (by rw [one_mul]; exact (col_span sub).trans_lt (by simpa))).1
    exact fun _ hi => (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right (hd _ (sub hi)) (norm_nonneg _))

variable (h : CoChart P S R) (hv : v ∈ P)
include h hv

/-! ## Confinement and uniqueness -/

variable {D : ℝ}

private theorem lip (hx : x ∈ S) (hy : y ∈ S)
    (hn : ∀ x ∈ S, ‖v x‖ ≤ D * R) (hd : ∀ x ∈ S, ‖fderiv 𝓡 v x‖ ≤ D) :
    ‖v x - v y‖ ≤ D * ‖x - y‖ := by
  rcases lt_or_ge ‖x - y‖ R with l | g
  · have seg t ht := h.thick y hy (step_ball l (col_unit_le (t := t) ht))
    refine (h.reg _ hv).step_to h.isOpen seg fun t ht => ?_
    rw [dirDerivWithin_univ]
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right (hd _ (seg _ ht)) (norm_nonneg _))
  · exact (um_sub (hn _ hx) (hn _ hy)).trans
      (mul_le_mul_of_nonneg_left g ((norm_nonneg _).trans (hd _ hx)))

theorem stays (hx : x ∈ S) (hz : ‖z‖ < 1)
    (hp : CTraj (fun _ => v) p (uIcc 0 z)) (hpx : p 0 = x) :
    ∀ t ∈ uIcc 0 z, p t ∈ S := by
  obtain ⟨r, hr, hr'⟩ := exists_between (mul_lt_of_lt_one_left h.pos hz)
  have r0 := (mul_nonneg (norm_nonneg _) h.pos.le).trans_lt hr
  subst x
  refine fun t ht => h.thick _ hx (mem_ball_iff_norm.mpr ((hp.ni.stay (A := R) hp.deriv
    (uIcc_subset_uIcc_left ht) r0.le ?_ ?_).trans hr'))
  · rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right (dc_norm_step ht) h.pos.le).trans_lt hr
  · exact fun _ _ d => h.norm _ hv _ (h.thick _ hx (mem_ball_iff_norm.mpr (d.trans_lt hr')))

theorem compare (hx : x ∈ S) (hy : y ∈ S) (hz : ‖z‖ < 1)
    (hp : CTraj (fun _ => v) p (uIcc 0 z)) (hpx : p 0 = x)
    (hq : CTraj (fun _ => v) q (uIcc 0 z)) (hqy : q 0 = y)
    (hD : D ≤ 1) (hn : ∀ x ∈ S, ‖v x‖ ≤ D * R) (hd : ∀ x ∈ S, ‖fderiv 𝓡 v x‖ ≤ D) :
    ‖(p z - x) - (q z - y)‖ ≤ D * ‖z‖ * ‖x - y‖ := by
  have dd (t) (ht : t ∈ uIcc 0 z) := (hp.deriv t ht).sub (hq.deriv t ht)
  have bound (t) (ht : t ∈ uIcc 0 z) :=
    h.lip hv (h.stays hv hx hz hp hpx t ht) (h.stays hv hy hz hq hqy t ht) hn hd
  rw [← hpx, ← hqy, sub_sub_sub_comm]
  simpa only [sub_zero] using ((hp.ni.sub hq.ni).small_gronwall dd bound
    ((norm_nonneg _).trans (hd _ hx)) (by
      rw [sub_zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) hD).trans_lt hz)).2

theorem eq (hx : x ∈ S) (hz : ‖z‖ < 1)
    (hp : CTraj (fun _ => v) p (uIcc 0 z)) (hpx : p 0 = x) : p z = coFlow v z x := by
  obtain ⟨q, hq, hqx, e⟩ := cflow_spec ⟨p, hp, hpx⟩
  rw [coFlow, ← e]
  apply sub_eq_zero.mp
  simpa using h.compare hv hx hx hz hp hpx hq hqx le_rfl (by simpa using h.norm _ hv) (h.diff _ hv)

/-! ## Existence and localization -/

theorem extend (hx : x ∈ S)
    {r : ℝ} (hr : 0 < r) (hr' : r < R) :
    ∃ w, Regular w ∧ (∀ y, ‖w y‖ ≤ R) ∧ EqOn w v (ball x r) := by
  obtain ⟨g, r, m, e⟩ := exists_ballClip x hr
  have mem y := h.thick _ hx (closedBall_subset_ball hr' (m y))
  exact ⟨_, (h.reg _ hv).comp r (fun _ _ => mem _),
    fun _ => h.norm _ hv _ (mem _), fun _ hy => congrArg v (e _ hy)⟩

/-- A bounded extension gives existence, and computes the flow, stably. -/
theorem via_extension (hx : x ∈ S)
    {w : AsymptoticVector d → AsymptoticVector d} {r} (hw : Regular w) (b : ∀ y, ‖w y‖ ≤ R)
    (ew : EqOn w v (ball x r))
    (hz : ‖z‖ < 1) (hr : ‖z‖ * R < r) (hr' : r < R) (hy : y ∈ ball x r) :
    (∃ p, CTraj (fun _ => v) p (uIcc 0 z) ∧ p 0 = y) ∧
    StableFlow (fun _ => w) 0 z y ∧ coFlow w z y = coFlow v z y := by
  have ex : ∃ p, CTraj (fun _ => w) p (uIcc 0 z) ∧ p 0 = y :=
    NearlyInternalOn.exists_traj (hw.ni.after NearlyInternalOn.id.snd) (fun _ _ => b) y
  obtain ⟨p, hp, hpy, e⟩ := cflow_spec ex
  have mem (t) (ht : t ∈ uIcc 0 z) : p t ∈ ball x r := by
    have tr := hp.mono (uIcc_subset_uIcc_left ht)
    have d := tr.ni.norm_sub_le' tr.deriv (fun _ _ => b _)
    rw [hpy, sub_zero, ← dist_eq_norm] at d
    exact (IsUltrametricDist.dist_triangle_max (p t) y x).trans_lt (max_lt
      ((d.trans (mul_le_mul_of_nonneg_right (dc_norm_step ht) h.pos.le)).trans_lt hr) hy)
  have sub := (ball_subset_ball hr'.le).trans (h.thick _ hx)
  have tr := hp.congr_field (w := fun _ => v) (fun t ht => (ew (mem t ht)).symm)
  refine ⟨⟨p, tr, hpy⟩, ⟨p, hp, hpy, 1, linStable hw hp hz ?_⟩,
    e.symm.trans (h.eq hv (sub hy) hz tr hpy)⟩
  intro t ht
  rw [(ew.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem t ht))).fderiv_eq]
  exact h.diff _ hv _ (sub (mem t ht))

theorem good (hx : x ∈ S) (hz : ‖z‖ < 1) :
    GoodFlow (fun _ => v) 0 z x := by
  obtain ⟨r, hr, hr'⟩ := exists_between (mul_lt_of_lt_one_left h.pos hz)
  have r0 := (mul_nonneg (norm_nonneg _) h.pos.le).trans_lt hr
  obtain ⟨w, hw, b, e⟩ := h.extend hv hx r0 hr'
  exact ⟨(h.via_extension hv hx hw b e hz hr hr' (mem_ball_self r0)).1,
    fun t ht _ => h.eq hv hx ((dc_norm_step ht).trans_lt hz)⟩

theorem traj (hx : x ∈ S) (hz : ‖z‖ < 1) :
    CTraj (fun _ => v) (fun t => coFlow v t x) (uIcc 0 z) :=
  (h.good hv hx hz).traj

theorem flow_mem (hx : x ∈ S) (hz : ‖z‖ < 1) :
    coFlow v z x ∈ S :=
  h.stays hv hx hz (h.traj hv hx hz) (coFlow_zero ..) z right_mem_uIcc

theorem inverse (hx : x ∈ S) (hz : ‖z‖ < 1) :
    coFlow v (-z) (coFlow v z x) = x := by
  have tr := h.traj hv hx hz
  rw [uIcc_comm] at tr
  have r := CTraj.time_change (v := fun _ => v) (y := fun t => coFlow v t x)
    (c := z) (d := 1) (a := 0) (b := -z) (by simpa)
  unfold timeChange at r
  simp only [one_smul, mul_one] at r
  simpa [coFlow_zero] using (h.eq hv (h.flow_mem hv hx hz) (by simpa) r (by simp)).symm

theorem bijOn (hz : ‖z‖ < 1) : BijOn (coFlow v z) S S := by
  have left : LeftInvOn (coFlow v (-z)) (coFlow v z) S := fun _ hx => h.inverse hv hx hz
  refine ⟨fun _ hx => h.flow_mem hv hx hz, left.injOn, fun y hy => ?_⟩
  have hz' : ‖-z‖ < 1 := by simpa
  exact ⟨_, h.flow_mem hv hy hz', by simpa using h.inverse hv hy hz'⟩

theorem lip_move' (hx : x ∈ S) (hy : y ∈ S) (hz : ‖z‖ < 1)
    (hD : D ≤ 1) (hn : ∀ x ∈ S, ‖v x‖ ≤ D * R) (hd : ∀ x ∈ S, ‖fderiv 𝓡 v x‖ ≤ D) :
    ‖(coFlow v z x - x) - (coFlow v z y - y)‖ ≤ D * ‖z‖ * ‖x - y‖ :=
  h.compare (p := fun t => coFlow v t x) (q := fun t => coFlow v t y) hv hx hy hz
    (h.traj hv hx hz) (coFlow_zero ..) (h.traj hv hy hz) (coFlow_zero ..) hD hn hd

theorem lip_move (hx : x ∈ S) (hy : y ∈ S) (hz : ‖z‖ < 1) :
    ‖(coFlow v z x - x) - (coFlow v z y - y)‖ ≤ ‖z‖ * ‖x - y‖ := by
  simpa using h.lip_move' hv hx hy hz le_rfl (by simpa using h.norm _ hv) (h.diff _ hv)

/-! ## Regularity -/

omit h hv in
private theorem regStable {U : Set (𝓡 × AsymptoticVector d)} (hv : Regular v)
    (hs : ∀ q ∈ U, StableFlow (fun _ => v) 0 q.1 q.2) :
    RegularOn (fun q => coFlow v q.1 q.2) U :=
  (RegOn.cflow (v := fun _ => v) (hv.after RegularOn.id.snd) ordConnected_univ).comp
    ((RegularOn.const 0).prod RegularOn.id) (fun _ h => ⟨trivial, trivial, hs _ h⟩)

theorem regularOn_joint (hx : x ∈ S)
    {B r} (hB : B < 1) (hr : r < R) :
    RegularOn (fun p => coFlow v p.1 p.2) ({z | ‖z‖ ≤ B} ×ˢ closedBall x r) := by
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt h.pos (max_lt hr (mul_lt_of_lt_one_left h.pos hB)))
  obtain ⟨s0, rs, bs⟩ := (max_lt_iff.mp hs).imp_right max_lt_iff.mp
  obtain ⟨w, hw, b, e⟩ := h.extend hv hx s0 hs'
  have aux (p : 𝓡 × AsymptoticVector d) (hp : p ∈ {z | ‖z‖ ≤ B} ×ˢ closedBall x r) := by
    have h1 : ‖p.1‖ ≤ B := hp.1
    exact (h.via_extension hv hx hw b e (h1.trans_lt hB)
      ((mul_le_mul_of_nonneg_right h1 h.pos.le).trans_lt bs)
      hs' (closedBall_subset_ball rs hp.2)).2
  exact (regStable hw fun p hp => (aux p hp).1).congr fun p hp => (aux p hp).2.symm

theorem regularOn_ball (hx : x ∈ S) (hz : ‖z‖ < 1)
    {r} (hr : r < R) :
    RegularOn (coFlow v z) (closedBall x r) :=
  (h.regularOn_joint hv hx hz hr).holdLeft (le_refl ‖z‖)

theorem regAt (hx : x ∈ S) (hz : ‖z‖ < 1) :
    RegularAt (coFlow v z) x := by
  obtain ⟨r, hr, hr'⟩ := exists_between h.pos
  exact (h.regularOn_ball hv hx hz hr').regAt (closedBall_mem_nhds _ hr)

theorem reg_time (hx : x ∈ S) {B} (hB : B < 1) :
    RegularOn (fun t => coFlow v t x) {t | ‖t‖ ≤ B} :=
  (h.regularOn_joint hv hx hB h.pos).holdRight (mem_closedBall_self le_rfl)

omit h hv in
private theorem unit : IsOpen {z : 𝓡 | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const

theorem traj_unit (hx : x ∈ S) :
    CTraj (fun _ => v) (fun t => coFlow v t x) {t | ‖t‖ < 1} := by
  constructor
  · refine niOn_of_cover (fun r : {r : ℚ // (r : ℝ) < 1} => OpenRep.ball 0 (r.val : ℝ)) ?_ ?_
    · intro z hz
      obtain ⟨r, l, u⟩ := exists_rat_btwn (show ‖z‖ < 1 from hz)
      exact mem_iUnion.mpr ⟨⟨r, u⟩, mem_ball_zero_iff.mpr l⟩
    · exact fun r => (h.reg_time hv hx r.property).ni.mono fun _ ht =>
        (mem_ball_zero_iff.mp ht.2).le
  intro z hz
  obtain ⟨a, b, m, n, s⟩ := exists_Icc_mem_subset_of_mem_nhds (unit.mem_nhds hz)
  have l := m.1.trans m.2
  have p := h.traj hv hx (s (left_mem_Icc.mpr l))
  rw [uIcc_comm] at p
  have t := p.trans (h.traj hv hx (s (right_mem_Icc.mpr l)))
  rw [uIcc_of_le l] at t
  exact ((t.deriv z m).hasDerivAt n).hasDerivWithinAt

theorem deriv (hx : x ∈ S) (hz : ‖z‖ < 1) :
    HasDerivAt (fun t => coFlow v t x) (v (coFlow v z x)) z :=
  ((h.traj_unit hv hx).deriv z hz).hasDerivAt (unit.mem_nhds hz)

open scoped Matrix Matrix.Norms.Elementwise

theorem jacobian_lip (hx : x ∈ S) (hz : ‖z‖ < 1) :
    ‖fderiv 𝓡 (coFlow v z) x - ContinuousLinearMap.id 𝓡 _‖ ≤ ‖z‖ :=
  ((h.regAt hv hx hz).diff.hasFDerivAt.sub (hasFDerivAt_id x)).le_of_lip' (norm_nonneg z)
    (eventually_mem_set.mpr (h.isOpen.mem_nhds hx) |>.mono fun _ hy => h.lip_move hv hy hx hz)

theorem jacobian_move (hx : x ∈ S) (hz : ‖z‖ < 1) :
    ‖jacobianWithin univ (coFlow v z) x - 1‖ ≤ ‖z‖ := by
  have d := (h.regAt hv hx hz).diff
  rw [← jacobianWithin_id x, ← jacobianWithin_sub d differentiableAt_id]
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  rw [jacobianWithin_apply, dirDerivWithin, fderivWithin_univ]
  refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_opNorm ..).trans ?_)
  rw [norm_asymptoticUnitVec, mul_one, fderiv_sub d differentiableAt_id, fderiv_id]
  exact h.jacobian_lip hv hx hz

omit h hv in
theorem det_move_aux (A : Matrix (Fin d) (Fin d) 𝓡) (h : ‖A - 1‖ ≤ 1) :
    ‖A.det - 1‖ ≤ ‖A - 1‖ := by
  have one : ‖(1 : Matrix (Fin d) (Fin d) 𝓡)‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    intro i j; rw [Matrix.one_apply]; split <;> simp
  rw [← Matrix.det_one (R := 𝓡) (n := Fin d)]
  exact RegularOn.id.det.lip_on_unit_ball (fun _ he =>
    (JetBound.id he (fun _ => _root_.id)).det.mono (one_pow _).le) one (um_pass h one)

theorem det_move (hx : x ∈ S) (hz : ‖z‖ < 1) :
    ‖(jacobianWithin univ (coFlow v z) x).det - 1‖ < 1 := by
  have b := (h.jacobian_move hv hx hz).trans_lt hz
  exact (det_move_aux _ b.le).trans_lt b

theorem det_pos (hx : x ∈ S) (hz : ‖z‖ < 1) :
    0 < (jacobianWithin univ (coFlow v z) x).det := by
  simpa using col_lt zero_le_one (by rw [norm_one, norm_sub_rev]; exact h.det_move hv hx hz :
    ‖1 - (jacobianWithin univ (coFlow v z) x).det‖ < ‖(1 : 𝓡)‖)

theorem regularOn_joint_global (hg : Regular v) :
    RegularOn (fun p => coFlow v p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S) := by
  apply regStable hg
  rintro ⟨z, x⟩ ⟨hz, hx⟩
  have tr := (h.good hv hx hz).traj
  exact ⟨_, tr, cflow_self, 1, linStable hg tr hz (fun t ht =>
    h.diff _ hv _ (h.flow_mem hv hx ((dc_norm_step ht).trans_lt hz)))⟩

theorem regOn (hg : Regular v) (hz : ‖z‖ < 1) :
    RegularOn (coFlow v z) S :=
  (h.regularOn_joint_global hv hg).holdLeft hz

theorem norm_sub_flow_time (hx : x ∈ S) {w} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hn : ∀ x ∈ S, ‖v x‖ ≤ D) :
    ‖coFlow v z x - coFlow v w x‖ ≤ ‖z - w‖ * D := by
  have m := max_lt hw hz
  have hb t (ht : t ∈ uIcc w z) := (col_between_max ht).trans_lt m
  have p := (h.traj_unit hv hx).mono (fun _ ht => hb _ ht)
  exact p.ni.norm_sub_le' p.deriv
    (fun _ ht => hn _ (h.flow_mem hv hx (hb _ ht)))

theorem norm_move' (hx : x ∈ S) (hz : ‖z‖ < 1) (hn : ∀ x ∈ S, ‖v x‖ ≤ D) :
    ‖coFlow v z x - x‖ ≤ ‖z‖ * D := by
  simpa [coFlow_zero] using h.norm_sub_flow_time hv hx hz (w := 0) (by simp) hn

theorem norm_move (hx : x ∈ S) (hz : ‖z‖ < 1) :
    ‖coFlow v z x - x‖ ≤ ‖z‖ * R :=
  h.norm_move' hv hx hz (h.norm _ hv)

theorem norm_sub_flow (hx : x ∈ S) (hy : y ∈ S)
    {w} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (ht : ‖z - w‖ * R ≤ ‖x - y‖) :
    ‖coFlow v z x - coFlow v w y‖ ≤ ‖x - y‖ := by
  refine um_trans ((h.norm_sub_flow_time hv hx hz hw (h.norm _ hv)).trans ht) ?_
  have d := h.lip_move hv hx hy hw
  rw [sub_sub_sub_comm] at d
  exact um_pass (d.trans (mul_le_of_le_one_left (norm_nonneg _) hw.le)) le_rfl

end Short

section

/-- Naturality for transformations taking the letter to itself
up to a constant time scaling. -/
theorem affine (h : CoChart P univ R) (hv : v ∈ P)
    (L : AsymptoticVector d →L[𝓡] AsymptoticVector d)
      (c : AsymptoticVector d) (σ : 𝓡) (he : ∀ x, v (L x + c) = σ • L (v x))
    (x) (hz : ‖z‖ < 1) (hs : ‖σ * z‖ < 1) :
    coFlow v z (L x + c) = L (coFlow v (σ * z) x) + c := by
  have tr := CTraj.time_change (v := fun _ => v) (y := fun t => coFlow v t x)
    (c := 0) (d := σ) (a := 0) (b := z) (by simpa [mul_comm] using h.traj hv (x := x) trivial hs)
  simp only [zero_add, mul_comm _ σ] at tr
  refine (h.eq hv trivial hz (p := fun t => L (coFlow v (σ * t) x) + c) ?_
    (by simp [coFlow_zero])).symm
  refine ⟨(tr.ni.clm L).add (.const c), fun t ht => ?_⟩
  rw [he, ← map_smul]
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t (tr.deriv t ht)).add_const _

theorem regular_coFlow_at (h : CoChart P univ R) (hv : v ∈ P)
    {τ : AsymptoticVector d → 𝓡} (ht : Regular τ) (bt : ∀ x, ‖τ x‖ < 1) :
    Regular (fun x => coFlow v (τ x) x) :=
  (h.regularOn_joint_global hv (h.reg _ hv)).comp (ht.prod RegularOn.id) (fun x _ => ⟨bt x, trivial⟩)

end

variable {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : AsymptoticVector d → Y} {A : ℝ}
variable (h : CoChart P S R)
include h

theorem iter_reg (hf : RegularOn f S)
    (vs) (hvs : ∀ v ∈ vs, v ∈ P) : RegularOn (cvs vs f) S := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    have tang := (ih (fun _ hv => hvs _ (List.mem_cons_of_mem _ hv))).tangent h.isOpen.uniqueDiffOn
    refine (tang.comp (RegularOn.id.prod (h.reg _ (hvs v (by simp))))
      (fun _ hy => ⟨hy, trivial⟩)).congr ?_
    intro y hy
    simp only [cvs_cons, cv, fderivWithin_of_isOpen h.isOpen hy]

variable [ModelVectorSpace Y Y₀]

/-! ## Forward disc test

Just pure derivatives in one letter suffice, and only bounds along
the trajectory itself.
-/

omit [ModelVectorSpace Y Y₀] in
theorem chain (hf : RegularOn f S) (hv : v ∈ P) (hx : x ∈ S) (hz : ‖z‖ < 1) :
    HasDerivAt (fun t => f (coFlow v t x)) (cv v f (coFlow v z x)) z :=
  (hf.regAt (h.isOpen.mem_nhds (h.flow_mem hv hx hz))).diff.hasFDerivAt.comp_hasDerivAt _
    (h.deriv hv hx hz)

theorem single (hf : RegularOn f S) (hv : v ∈ P) (hx : x ∈ S)
    (hb : ∀ k z, ‖z‖ < 1 → ‖cvs (List.replicate k v) f (coFlow v z x)‖ ≤ A) :
    Disc (fun z => f (coFlow v z x)) := by
  let F k := cvs (List.replicate k v) f
  have regF (k) : RegularOn (F k) S :=
    h.iter_reg hf _ (fun _ hw => (List.mem_replicate.mp hw).2 ▸ hv)
  exact (BDisc.of_deriv (fun k z => F k (coFlow v z x))
    (fun k => (regF k).ni.comp (h.traj_unit hv hx).ni (fun _ hz => h.flow_mem hv hx hz))
    (fun k _ hz => h.chain (regF k) hv hx hz) hb).disc

theorem disc (hf : RegularOn f S)
    (hc : ∀ y ∈ S, CoAt P f y A) (hv : v ∈ P) (hx : x ∈ S) :
    Disc (fun z => f (coFlow v z x)) :=
  h.single hf hv hx (fun _ _ hz => ((hc _ (h.flow_mem hv hx hz)).jets _
    (fun _ hw => (List.mem_replicate.mp hw).2 ▸ hv)).2)

theorem disc_flow (hv : v ∈ P)
    (hc : ∀ y ∈ S, CoAt P v y A) (hx : x ∈ S) :
    Disc (fun z => coFlow v z x) := by
  refine h.single (f := fun y => y) RegularOn.id hv hx (A := max A (max R ‖x‖)) ?_
  intro k z hz
  cases k with
  | zero =>
    change ‖coFlow v z x‖ ≤ _
    have d := (h.norm_move hv hx hz).trans (mul_le_of_le_one_left h.pos.le hz.le)
    exact le_max_of_le_right (um_pass (le_max_of_le_left d) (le_max_right ..))
  | succ k =>
    have e : cvs [v] (fun x => x) = v := by
      ext; simp [cvs_cons, cv]
    rw [List.replicate_succ', cvs_append, e]
    exact ((hc _ (h.flow_mem hv hx hz)).jets _
      (fun _ hw => (List.mem_replicate.mp hw).2 ▸ hv)).2.trans (le_max_left ..)

theorem bdisc (hf : RegularOn f S)
    (hc : ∀ y ∈ S, CoAt P f y A) (hv : v ∈ P) (hx : x ∈ S) :
    BDisc (fun z => f (coFlow v z x)) A :=
  ⟨h.disc hf hc hv hx _, fun hz => (hc _ (h.flow_mem hv hx hz)).le⟩

/-! ## Bootstrapping the bound -/

theorem next (hf : RegularOn f S) (hv : v ∈ P) (hx : x ∈ S)
    (hb : ∀ y ∈ S, ‖f y‖ ≤ A) (hd : Disc (fun z => f (coFlow v z x))) :
    ‖cv v f x‖ ≤ A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  have bd : BDisc (fun z => f (coFlow v z x)) A :=
    ⟨hd _, fun hz => hb _ (h.flow_mem hv hx hz)⟩
  have hz : ‖(0 : 𝓡)‖ < 1 := by simp
  simpa only [(h.chain hf hv hx hz).deriv, coFlow_zero] using bd.norm_deriv_le hz

theorem bootstrap (hf : RegularOn f S) (hb : ∀ y ∈ S, ‖f y‖ ≤ A)
    (hd : ∀ vs, (∀ v ∈ vs, v ∈ P) → ∀ v ∈ P, ∀ y ∈ S,
      Disc (fun z => cvs vs f (coFlow v z y))) (hx : x ∈ S) :
    CoAt P f x A := by
  constructor
  intro vs hs
  refine ⟨(h.iter_reg hf vs hs).regAt (h.isOpen.mem_nhds hx), ?_⟩
  induction vs generalizing x with
  | nil => exact hb x hx
  | cons v vs ih =>
    have hs' w (hw : w ∈ vs) := hs w (List.mem_cons_of_mem _ hw)
    have hv := hs v (by simp)
    exact h.next (h.iter_reg hf vs hs') hv hx (fun _ hy => ih hy hs') (hd vs hs' v hv x hx)

/-- Interpolate a conormal bound down to the trivial (zero-letter) size. -/
theorem interp (hf : RegularOn f S) (hc : ∀ y ∈ S, CoAt P f y A)
    {B} (hb : ∀ y ∈ S, ‖f y‖ ≤ B) (hx : x ∈ S) :
    CoAt P f x B :=
  h.bootstrap hf hb (fun vs hs _ hv _ hy =>
    h.disc (h.iter_reg hf vs hs) (fun _ hp => (hc _ hp).word hs) hv hy) hx

/-! ## Converse disc test

Transfer the differentiating field back along the test flow. To invert
the Jacobian use the geometric series (disc analyticity passes to limits).
-/

theorem differentiate
    (hl : ∀ w ∈ P, ∃ A, ∀ y ∈ S, CoAt P w y A)
    (hf : RegularOn f S) (hv : v ∈ P) {w} (hw : w ∈ P)
    (hd : ∀ y ∈ S, Disc (fun z => f (coFlow v z y))) (hx : x ∈ S) :
    Disc (fun z => cv w f (coFlow v z x)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  obtain ⟨_, lv⟩ := hl v hv
  obtain ⟨_, lw⟩ := hl w hw
  have mem := eventually_mem_set.mpr (h.isOpen.mem_nhds hx)
  have df (z) (hz : ‖z‖ < 1) :=
    (hf.regAt (h.isOpen.mem_nhds (h.flow_mem hv hx hz))).diff.hasFDerivAt
  have dv (z) (hz : ‖z‖ < 1) := (h.regAt hv hx hz).diff.hasFDerivAt
  have dvD := Disc.fderiv (mem.mono fun _ hy => h.disc_flow hv lv hy) (f := coFlow v)
    (fun z hz => (dv z hz).differentiableAt)
  have lip z hz : ‖fderiv 𝓡 (coFlow v z) x - 1‖ < 1 := (h.jacobian_lip hv hx hz).trans_lt hz
  have dq := (dvD.inverse lip).clm_apply (h.disc (h.reg _ hw) lw hv hx)
  have : CompleteSpace Y := ModelVectorSpace.complete
  have dfD := Disc.fderiv (f := fun z => f ∘ coFlow v z)
    (mem.mono fun y hy => hd y hy)
    (fun z hz => ((df z hz).comp x (dv z hz)).differentiableAt)
  refine (dfD.clm_apply dq).congr ?_
  intro z hz
  rw [((df z hz).comp x (dv z hz)).fderiv, ContinuousLinearMap.comp_apply,
    ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (near_unit (lip z hz))]
  rfl

/-- Converse criterion: the letters themselves need conormal estimates,
not necessarily normalized. -/
theorem of_disc (hl : ∀ v ∈ P, ∃ A, ∀ y ∈ S, CoAt P v y A)
    (hf : RegularOn f S) (hb : ∀ y ∈ S, ‖f y‖ ≤ A)
    (hd : ∀ v ∈ P, ∀ y ∈ S, Disc (fun z => f (coFlow v z y))) (hx : x ∈ S) :
    CoAt P f x A := by
  refine h.bootstrap hf hb ?_ hx
  intro vs hs v hv
  induction vs with
  | nil => exact hd v hv
  | cons w vs ih =>
    have hs' a (ha : a ∈ vs) := hs a (List.mem_cons_of_mem _ ha)
    exact fun _ hy => h.differentiate hl (h.iter_reg hf vs hs') hv (hs w (by simp)) (ih hs') hy

end CoChart
end ConormalBounds

end

end OAI.Analysis.AsymptoticField
