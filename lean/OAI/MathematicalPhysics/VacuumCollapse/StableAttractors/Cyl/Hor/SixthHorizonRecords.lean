module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Long-time horizontal comparison

Implementation for `Horizontal`. Weigh the transported tangent in
corrected coordinates by the square root of the frequency
gain. Starting non-fast in the limit, we show after long propagation
that the tangent limits (projectively) into the frozen attractor's tangent
bundle. The weight separates tangent from nontangent on a frozen attractor:
a nontangent vector becomes arbitrarily large going backward; a tangent
nonzero vector becomes arbitrarily large going forward (as does any non-fast
initial vector). Taking a record on the actual segment, it cannot be near
the start or in the middle (by comparison with frozen dynamics on a window).
So the record occurs near the end and the tangent limit there is tangent
to the attractor. Also the actual weighted size cannot decay to zero on
typical actual forward orbits (there's always a record in the recent past).
This gives a limit property of fast kernels for a family of periodic attractors
(with periodic corrections).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Filter Topology Set
open Real (exp)

variable {s : Side} {k : ℕ}

/-! ## Frozen dichotomy -/

section
variable {g : GField} {h : Horizon} {a : ℝ} {z v : Phase 3}

/-- Weighted size along frozen dynamics. -/
def fee (g : GField) (a : ℝ) (z v : Phase 3) (b : ℝ) :=
  Real.sqrt (factor g a b z) * ‖fderiv ℝ (dflow g a b) z v‖

variable (ha : IsAttractor k s g h)
include ha

lemma gain_weight {μ : ℝ} (hr : HorGain s g h (100*μ)) :
    ∃ C > (0 : ℝ), ∀ a b z, 0 ≤ dur s a b → Segment g a b z (tube 1) →
      exp (50*μ * dur s a b) ≤ C * Real.sqrt (factor g a b z) := by
  obtain ⟨G, hG, h⟩ := gain_bound ha hr
  refine ⟨Real.sqrt G, by positivity, fun a b z hab hs => ?_⟩
  rw [← Real.sqrt_mul hG.le, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact Real.sqrt_le_sqrt (by convert h a b z hab hs using 2; push_cast; ring)

/-- Bounded weighted size in the future implies fast. -/
lemma fee_forward (hz : Admits z) (L : ℝ)
    (hL : ∀ t, 0 ≤ t → fee g a z v (fwd s a t) ≤ L) : v ∈ fast s g h a z := by
  by_contra hv
  obtain ⟨μ, hm, hw, hr⟩ := bunch_pair ha
  obtain ⟨c, hc, lo⟩ := ha.not_fast_bound hw hm hz.loc hz.ne hv
  obtain ⟨G, hG, gain⟩ := gain_weight ha hr
  refine hc.not_ge (vanishes (μ := 50*μ-μ) (by linarith only [hm]) (C := G*L) ?_)
  intro t ht
  let b := fwd s a t
  have hab : 0 ≤ dur s a b := by rw [dur_fwd]; exact zero_le_one.trans ht
  have lo := lo b hab
  rw [abs_dur hab, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at lo
  rw [← dur_fwd s a t, ← neg_mul]
  apply unweight' hc.le hG.le (gain _ _ _ hab (hz.seg ha.hbase hab))
  apply (mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hL t (zero_le_one.trans ht)) (Real.exp_pos _).le

/-- Bounded weighted size in the past implies horizontal. -/
lemma fee_backward (p : Point s g h a z) (ht : fderiv ℝ dir z v = v) (L : ℝ)
    (hL : ∀ t, 0 ≤ t → fee g a z v (bwd s a t) ≤ L) :
    v = project s h a z v := by
  rw [← sub_eq_zero]
  suffices hh : ‖nu s h a z v‖ ≤ 0 by
    have eq := norm_le_zero_iff.mp hh
    change fderiv ℝ dir z v - _ = 0 at eq
    rwa [ht] at eq
  obtain ⟨μ, hm, hw, hr⟩ := bunch_pair ha
  obtain ⟨G, hG, gain⟩ := gain_weight ha hr
  obtain ⟨N, hN, normal⟩ := p.normal_dflow hw hm
  refine vanishes (μ := 50*μ-μ) (by linarith only [hm]) (C := G*(N*L)) ?_
  intro t ht'
  let b := bwd s a t
  have hba : 0 ≤ dur s b a := by rw [dur_bwd]; exact zero_le_one.trans ht'
  rw [← dur_bwd s a t, ← neg_mul]
  apply unweight' (norm_nonneg _) hG.le (gain _ _ _ hba (p.seg b).dsymm)
  have n := normal _ a _ (p.move b) (fderiv ℝ (dflow g a b) z v)
  have F := (p.seg b).flows
  rw [F.ddflow_symm, ht, F.dflow_symm, dir_of_freq p.unit, abs_dur hba] at n
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos (p.seg b).dsymm.flows.factor_pos)
  rw [← mul_assoc, Real.mul_self_sqrt (p.seg b).dsymm.flows.factor_pos.le]
  refine n.trans ?_
  rw [F.factor_symm, Real.sqrt_inv, le_inv_mul_iff₀ (Real.sqrt_pos_of_pos F.factor_pos),
    mul_left_comm, mul_right_comm N L]
  exact mul_le_mul_of_nonneg_left (hL t (zero_le_one.trans ht')) (by positivity)

lemma tangent_nonfast (p : Point s g h a z) (ht : v = project s h a z v) (hn : v ≠ 0) :
    v ∉ fast s g h a z := by
  intro hf
  apply hn
  have u := ha.fast_lift a p.az_ne (turn z v)
  have d := p.hor.diff_ang_lift le_rfl (mem_univ a) p.az_ne (turn z v)
  change v = fderiv ℝ _ _ (turn z v) at ht
  rw [p.lift, ← ht] at u d
  have : turn z v = 0 := d.trans (u.mp hf)
  exact ht.trans (by rw [this, map_zero])

end

lemma not_vertical {h : Horizon} {a : ℝ} {z v : Phase 3}
    (ht : v = project s h a z v) (hn : v ≠ 0) : v.1 ≠ 0 := by
  intro e
  apply hn
  exact ht.trans (by simp [project, turn, e])

/-! ## Records along actual tracks -/

/-- Setup to measure horizontal growth via records on tracks.
A leg is given by starting data (time `a`, phase `z`, variation `v`).
`y`, `w`: propagated direction and variation. `adj`: corrected variation.
`rate`: square root of frequency gain.
`toll`: weighted size, to be compared with frozen `fee`. -/
structure Leg where
  g : GField
  c : Corr
  a : ℝ
  z : Phase 3
  v : Phase 3

namespace Leg

variable (l : Leg)

def y (t : ℝ) := dflow l.g l.a t l.z
def w (t : ℝ) := fderiv ℝ (dflow l.g l.a t) l.z l.v
def adj (t : ℝ) := fderiv ℝ (Corr.act l.c) (t, l.y t) (0, l.w t)
def rate (t : ℝ) := Real.sqrt (factor l.g l.a t l.z)
def toll (t : ℝ) := l.rate t * ‖l.adj t‖

end Leg

structure Travel (s : Side) (l : Leg) : Prop where
  good : GoodSide 10 s l.g
  reg : Corr.Regular 2 l.c
  adm : Admits l.z

/-- Record through time `e`: a maximizer among the whole segment. -/
structure Record (s : Side) (l : Leg) (u e : ℝ) : Prop where
  after : 0 ≤ dur s l.a u
  before : 0 ≤ dur s u e
  max : ∀ b, 0 ≤ dur s l.a b → 0 ≤ dur s b e → l.toll b ≤ l.toll u

namespace Travel

variable {l : Leg} {t u : ℝ} (h : Travel s l)
include h

lemma seg (ht : 0 ≤ dur s l.a t) : Segment l.g l.a t l.z (tube 1) :=
  h.good.segment (by decide) h.adm.ne h.adm.loc ht

lemma disk (ht : 0 ≤ dur s l.a t) : l.y t ∈ disk := disk_end (h.seg ht)

lemma paid (ht : 0 ≤ dur s l.a t) : 0 < l.rate t :=
  Real.sqrt_pos.mpr (h.seg ht).flows.factor_pos

lemma bridge (ht : 0 ≤ dur s l.a t) (hu : 0 ≤ dur s l.a u) :
    Segment l.g t u (l.y t) (tube 1) :=
  (h.seg ht).dsymm.dtrans (by rw [(h.seg ht).flows.dflow_symm]; exact (h.seg hu).to_dir)

lemma move (ht : 0 ≤ dur s l.a t) (hu : 0 ≤ dur s l.a u) :
    dflow l.g t u (l.y t) = l.y u :=
  (h.seg ht).flows.dflow_trans (h.bridge ht hu).flows

lemma linear (ht : 0 ≤ dur s l.a t) (hu : 0 ≤ dur s l.a u) :
    fderiv ℝ (dflow l.g t u) (l.y t) (l.w t) = l.w u :=
  (h.seg ht).flows.ddflow_trans (h.bridge ht hu).flows _

lemma ratio (ht : 0 ≤ dur s l.a t) (hu : 0 ≤ dur s l.a u) :
    l.rate u / l.rate t = Real.sqrt (factor l.g t u (l.y t)) := by
  rw [div_eq_iff (h.paid ht).ne']
  unfold Leg.rate Leg.y
  rw [← Real.sqrt_mul' _ (h.seg ht).flows.factor_pos.le,
    (h.seg ht).flows.factor_trans (h.bridge ht hu).flows]

lemma reg1 : Corr.Regular 1 l.c := h.reg.of_le (by decide)

lemma adj_start :
    l.adj l.a = fderiv ℝ (Corr.act l.c) (l.a, l.z) (0, l.v) := by
  unfold Leg.adj Leg.w Leg.y
  rw [show dflow l.g l.a l.a = dir from funext fun _ => dflow_self]
  exact h.reg1.diff_dir _ h.adm.loc h.adm.ne _ _

lemma cont (ht : 0 ≤ dur s l.a t) : ContinuousAt l.toll t := by
  have F := (h.seg ht).flows
  have cr : ContinuousAt l.rate t := F.factor_reg.right.left.continuousAt.sqrt
  have cy : ContinuousAt l.y t := F.dreg.right.left.continuousAt
  have cw : ContinuousAt l.w t := by
    have cd := ContDiffAt.fderiv (f := dflow l.g l.a) (g := fun _ => l.z) (m := 0)
      F.dreg.right contDiffAt_const (by simp)
    exact cd.continuousAt.clm_apply continuousAt_const
  have ad := admits_disk (h.disk ht)
  have cc := (h.reg.reg t ad.loc ad.ne).continuousAt_fderiv (by simp)
  have ca : ContinuousAt l.adj t :=
    (cc.comp (f := fun u => (u, l.y u)) (continuousAt_id.prodMk cy)).clm_apply
      (continuousAt_const.prodMk cw)
  exact cr.mul ca.norm

lemma record (ht : 0 ≤ dur s l.a t) : ∃ u, Record s l u t := by
  have cont : ContinuousOn l.toll (uIcc l.a t) :=
    fun b hb => (h.cont ((dur_uIcc ht).mp hb).1).continuousWithinAt
  obtain ⟨r, hr, max⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc cont
  rw [dur_uIcc ht] at hr
  exact ⟨r, hr.1, hr.2, fun b hb hbt => max ((dur_uIcc ht).mpr ⟨hb, hbt⟩)⟩

end Travel

/-! ## Local transfer to a frozen window -/

/-- A window around a cut `t` on a family of tracks. The corrected
variation is compared up to a scalar `r`. -/
structure Window (s : Side) (l : ℋ Leg) (t B : ℋ ℝ) (g : GField) (h : Horizon)
    (D : Set (ℝ × Phase 3)) (a : ℝ) (z v : Phase 3) (r : ℋ ℝ) : Prop where
  travel : Ev (Travel s l)
  after : Ev (0 ≤ dur s l.a t)
  att : IsAttractor 0 s g h
  cmp : WeakCmp l.g l.c B g D
  center : Cv (t-B) a
  pos : Cv (l.y t) z
  cv : Cv (r • l.adj t) v

namespace Window

variable {l : ℋ Leg} {t B : ℋ ℝ} {g : GField} {h : Horizon} {D : Set (ℝ × Phase 3)}
    {a : ℝ} {z v : Phase 3} {r : ℋ ℝ} (W : Window s l t B g h D a z v r)
    {u : ℋ ℝ} {b : ℝ}
include W

lemma disk : Ev (l.y t ∈ disk) := by
  evt [W.travel, W.after] with hh ht
  exact hh.disk ht

lemma adm : Admits z := admits_disk (W.pos.mem_closed disk_compact.isClosed W.disk)

lemma point (ht : Long (dur s l.a t)) : Point s g h a z := by
  refine ⟨W.att.hbase, enter W.cmp.toRayCmp W.att.hbase.hor W.att.attracts
    (z := l.z) ?_ ht W.center W.pos⟩
  evt [W.travel, W.after] with hh ht
  exact hh.seg ht

lemma bridge (hu : Ev (0 ≤ dur s l.a u)) : Ev (Segment l.g t u (l.y t) (tube 1)) := by
  evt [W.travel, W.after, hu] with hh ht hu
  exact hh.bridge ht hu

lemma compare (hu : Ev (0 ≤ dur s l.a u)) (cu : Cv (u-B) b)
    (hd : ∀ x ∈ uIcc a b, (x, dflow g a x z) ∈ D) :
    Cv (r • l.adj u) (fderiv ℝ (dflow g a b) z v) := by
  refine (W.cmp.linear_fixed (W.travel.mono Travel.reg1) W.center cu
    ?_ (W.bridge hu) hd (v := r • l.w t) ?_).congr_ev ?_
  · exact W.pos.congr_ev (W.disk.mono fun hd => (dir_of_freq hd.2).symm)
  · refine W.cv.congr_ev ?_
    evt []
    rw [Leg.adj, ← map_smul, Prod.smul_mk, smul_zero]
  · evt [W.travel, W.after, hu] with hh ht hu
    rw [map_smul, hh.linear ht hu, hh.move ht hu, Leg.adj, ← map_smul,
      Prod.smul_mk _ (0 : ℝ), smul_zero]

/-- After common rescaling the actual toll in this window limits to frozen fee. -/
lemma cv_fee (hu : Ev (0 ≤ dur s l.a u)) (cu : Cv (u-B) b)
    (hd : ∀ x ∈ uIcc a b, (x, dflow g a x z) ∈ D) :
    Cv (l.toll u * ‖r‖ / l.rate t) (fee g a z v b) := by
  have cf := (W.cmp.ray W.center cu W.pos (W.disk.mono fun H => H.2) (W.bridge hu)).2.2
  apply Cv.congr_ev (cf.sqrt.mul (W.compare hu cu hd).norm)
  evt [W.travel, W.after, hu] with hh ht hu
  rw [← hh.ratio ht hu, norm_smul, Leg.toll]
  ring

variable {e q : ℋ ℝ} {T : ℝ}

/-- Maximality passes to the limit. -/
lemma order (hu : Ev (Record s l u e)) (cu : Cv (u-B) b)
    (hd : ∀ x ∈ uIcc a b, (x, dflow g a x z) ∈ D)
    {b' : ℝ} (cq : Cv (q-B) b') (hd' : ∀ x ∈ uIcc a b', (x, dflow g a x z) ∈ D)
    (hq : Ev (0 ≤ dur s l.a q ∧ 0 ≤ dur s q e)) :
    fee g a z v b' ≤ fee g a z v b := by
  apply le_of_tendsto_of_tendsto (W.cv_fee (hq.mono And.left) cq hd')
    (W.cv_fee (hu.mono Record.after) cu hd)
  evt [W.travel, W.after, hu, hq] with hh ht hu hq
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu.max _ hq.1 hq.2) (norm_nonneg _)) (hh.paid ht).le

lemma tangent (hd : ∀ x ∈ uIcc a a, (x, dflow g a x z) ∈ D) :
    fderiv ℝ dir z v = v := by
  have cv := W.compare W.after W.center hd
  rw [show dflow g a a = dir from funext fun _ => dflow_self] at cv
  exact tendsto_nhds_unique cv W.cv

/-- Late observation, just after record: all bounded past is
controlled, so the observed limit vector must be tangent. -/
lemma back (ht : Long (dur s l.a t))
    (hd : ∀ x, 0 ≤ dur s x a → (x, dflow g a x z) ∈ D)
    (peak : Ev (Record s l u e)) (htu : Ev (0 ≤ dur s u t))
    (cv : Cv (dur s u t) T) (he : Ev (0 ≤ dur s t e)) :
    v = project s h a z v := by
  have seg {x} (hx : 0 ≤ dur s x a) : ∀ y ∈ uIcc a x, (y, dflow g a y z) ∈ D := by
    rw [uIcc_comm]
    exact fun y hy => hd y ((dur_uIcc hx).mp hy).2
  have hT := ge_of_tendsto cv htu
  refine fee_backward W.att (W.point ht) (W.tangent (seg (by simp [dur])))
    (fee g a z v (bwd s a T)) fun t' ht' => ?_
  apply W.order peak (cv_earlier W.center cv) (seg (by rwa [dur_bwd]))
    (cv_bwd s W.center cv_const) (seg (by rwa [dur_bwd]))
  evt [ht t', he] with h he
  rw [← dur_add s l.a (bwd s t t'), dur_bwd] at h
  rw [← dur_add s _ t e, dur_bwd]
  exact ⟨nonneg_of_le_add_left h, add_nonneg ht' he⟩

/-- Observation just before a record far from the end: all bounded
future is controlled, so the observed limit vector must be fast. -/
lemma front (hd : ∀ x, 0 ≤ dur s a x → (x, dflow g a x z) ∈ D)
    (peak : Ev (Record s l u e)) (htu : Ev (0 ≤ dur s t u))
    (cv : Cv (dur s t u) T) (he : Long (dur s u e)) :
    v ∈ fast s g h a z := by
  have seg {x} (hx : 0 ≤ dur s a x) : ∀ y ∈ uIcc a x, (y, dflow g a y z) ∈ D :=
    fun y hy => hd y ((dur_uIcc hx).mp hy).1
  have hT := ge_of_tendsto cv htu
  refine fee_forward W.att W.adm (fee g a z v (fwd s a T)) fun t' ht' => ?_
  apply W.order peak (cv_later W.center cv) (seg (by rwa [dur_fwd]))
    (cv_fwd s W.center cv_const) (seg (by rwa [dur_fwd]))
  evt [W.after, htu, he t'] with ht htu he
  have h := add_le_add htu he
  rw [zero_add, dur_add, ← dur_add s t (fwd s t t'), dur_fwd] at h
  rw [← dur_add s l.a t, dur_fwd]
  exact ⟨add_nonneg ht ht', nonneg_of_le_add_right h⟩

end Window

/-! ## Horizontal rigidity by maximum principle -/

lemma cv_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : ℋ E} (hne : Ev (x ≠ 0)) :
    ∃ y, y ≠ 0 ∧ Cv (‖x‖⁻¹ • x) y := by
  have he : Ev (‖x‖⁻¹ • x ∈ Metric.sphere 0 1) := by
    evt [hne]
    simp [norm_smul, hne]
  obtain ⟨y, hy, cv⟩ := exists_cv_mem (isCompact_sphere ..) he
  exact ⟨y, by rintro rfl; simp at hy, cv⟩

/-- Family of tracks starting non-fast in limit. -/
structure ReadyRun (s : Side) (l : ℋ Leg) : Prop where
  freezes : Freezes 0 s l.g l.c
  start : ∃ (B : ℋ ℝ) (g : GField) (h : Horizon) (D : Set (ℝ × Phase 3))
      (a : ℝ) (z v : Phase 3),
    Window s l l.a B g h D a z v 1 ∧
    (∀ x, 0 ≤ dur s a x → (x, dflow g a x z) ∈ D) ∧
    v ∉ fast s g h a z

namespace ReadyRun

variable {l : ℋ Leg} {t : ℋ ℝ}

lemma of_start (hf : Freezes 0 s l.g l.c) (had : Ev (Admits l.z))
    {B : ℋ ℝ} {g : GField} {h : Horizon} {D : Set (ℝ × Phase 3)} {a : ℝ} {z v : Phase 3}
    (m : WeakCmp l.g l.c B g D) (ha : IsAttractor 0 s g h)
    (ct : Cv (l.a-B) a) (cz : Cv (dir l.z) z)
    (hd : ∀ x, 0 ≤ dur s a x → (x, dflow g a x z) ∈ D)
    (cv : Cv (fderiv ℝ (Corr.act l.c) (l.a, l.z) (0, l.v)) v)
    (hv : v ∉ fast s g h a z) :
    ReadyRun s l := by
  have tr : Ev (Travel s l) := by
    evt [hf.good, hf.regular, had] with g c a
    exact ⟨g, c, a⟩
  refine ⟨hf, B, g, h, D, a, z, v, ⟨tr, ?_, ha, m, ct, ?_, ?_⟩, hd, hv⟩
  · evt []; simp [dur]
  · exact cz.congr_ev (Ev.all dflow_self.symm)
  · refine cv.congr_ev ?_
    evt [tr]
    rw [one_smul, tr.adj_start]

variable (H : ReadyRun s l)
include H

lemma travel : Ev (Travel s l) := by
  obtain ⟨_, _, _, _, _, _, _, W, -⟩ := H.start
  exact W.travel

lemma ne_start : Ev (l.adj l.a ≠ 0) := by
  obtain ⟨_, _, _, _, _, _, v, W, _, hv⟩ := H.start
  have hn : v ≠ 0 := by rintro rfl; exact hv (Submodule.zero_mem _)
  simpa only [one_smul] using W.cv.ev (eventually_ne_nhds hn)

lemma ne (ht : Ev (0 ≤ dur s l.a t)) : Ev (l.adj t ≠ 0) := by
  evt [H.travel, H.ne_start, H.freezes.differential_kernel, ht] with tr hn ker ht
  intro he
  apply hn
  have F := (tr.seg ht).flows
  have ad := admits_disk (tr.disk ht)
  have hw := (ker t (l.y t) ad.loc ad.ne (l.w t)).mp he
  have heq : fderiv ℝ dir (l.y t) (l.w t) = l.w t :=
    fderiv_dir_of_tangent F.freq_dflow (F.ddflow_tangent l.v)
  rw [heq] at hw
  rw [tr.adj_start, ker l.a l.z tr.adm.loc tr.adm.ne l.v, ← F.ddflow_symm]
  change fderiv ℝ _ _ (l.w t) = 0
  rw [hw, map_zero]

lemma observe (ht : Ev (0 ≤ dur s l.a t)) :
    ∃ B : ℋ ℝ, ∃ g h a z v, v ≠ 0 ∧
      Window s l t B g h (horSet s h) a z v (‖l.adj t‖⁻¹) := by
  obtain ⟨B, ⟨a, ct⟩, g, h, att, cmp⟩ := H.freezes.freeze t
  have hd : Ev (l.y t ∈ disk) := by
    evt [H.travel, ht] with tr ht
    exact tr.disk ht
  obtain ⟨z, _, cz⟩ := exists_cv_mem disk_compact hd
  obtain ⟨v, hn, cv⟩ := cv_unit (H.ne ht)
  exact ⟨B, g, h, a, z, v, hn, H.travel, ht, att, cmp, ct, cz, cv⟩

/-- No record can be far from the end. -/
lemma recent {e : ℋ ℝ} (peak : Ev (Record s l t e)) : ∃ T, Cv (dur s t e) T := by
  rcases long_or_cv (peak.mono Record.before) with he | he
  swap; · exact he
  exfalso
  have ha := peak.mono Record.after
  rcases long_or_cv ha with ht | ⟨_, cv⟩
  · -- Record well inside: its own frozen horizon window works both ways
    obtain ⟨_, _, _, _, _, _, hn, W⟩ := H.observe ha
    have p := W.point ht
    have h : Ev (0 ≤ dur s t t) := by evt []; simp [dur]
    have cv : Cv (dur s t t) 0 := by simp [dur]
    have tan := W.back ht (fun x _ => (p.move x).mem) peak h cv (he 0)
    exact tangent_nonfast W.att p tan hn (W.front (fun x _ => (p.move x).mem) peak h cv he)
  · -- Record near start: ruled out by initial non-fast vector
    obtain ⟨_, _, _, _, _, _, _, W, hd, hv⟩ := H.start
    exact hv (W.front hd peak ha cv he)

/-- All late observations are horizontal, given comparison going into the past. -/
lemma horizontal (ht : Long (dur s l.a t))
    {B : ℋ ℝ} {g : GField} {h : Horizon} {D : Set (ℝ × Phase 3)}
    {a : ℝ} {z v : Phase 3} {r : ℋ ℝ}
    (W : Window s l t B g h D a z v r)
    (hd : ∀ x, 0 ≤ dur s x a → (x, dflow g a x z) ∈ D) :
    v = project s h a z v := by
  obtain ⟨_, peak⟩ := Ev.exists_iff.mp ((H.travel.and W.after).mono fun h => h.1.record h.2)
  obtain ⟨_, cv⟩ := H.recent peak
  exact W.back ht hd peak (peak.mono Record.before) cv (by evt []; simp [dur])

/-- The position component controls the corrected vector at late times. -/
lemma fst_control (ht : Long (dur s l.a t)) :
    ∃ c > (0 : ℝ), Ev (c * ‖l.adj t‖ ≤ ‖(l.w t).1‖ ∧ (l.w t).1 ≠ 0) := by
  obtain ⟨_, _, _, _, _, v, hn, W⟩ := H.observe (ht 0)
  have htang := H.horizontal ht W (fun x _ => ((W.point ht).move x).mem)
  obtain ⟨c, hc, hc'⟩ := exists_between (norm_pos_iff.mpr (not_vertical htang hn))
  refine ⟨c, hc, ?_⟩
  have lo := ((W.cv.post continuousAt_fst).norm.eventually (lt_mem_nhds hc'))
  evt [lo, H.travel, ht 0, H.ne (ht 0)] with lo tr ht hne
  change c < ‖(‖l.adj t‖⁻¹ • l.adj t).1‖ at lo
  have ad := admits_disk (tr.disk ht)
  have e : (l.adj t).1 = (l.w t).1 := tr.reg1.diff_fst _ ad.loc ad.ne _ _
  rw [Prod.smul_fst, e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
    lt_div_iff₀ (norm_pos_iff.mpr hne)] at lo
  exact ⟨lo.le, norm_pos_iff.mp ((by positivity : 0 ≤ c * _) |>.trans_lt lo)⟩

end ReadyRun

/-! ## If actual tracks are fast -/

lemma periodic_diff {c : Corr} {L : ℝ} (hp : Corr.Periodic c L) (t : ℝ) (z : Phase 3) :
    fderiv ℝ c.act (t+L, z) = fderiv ℝ c.act (t, z) := by
  have e : (fun x => c.act (x + (L, 0))) = c.act := by
    funext ⟨t, z⟩
    rw [Prod.mk_add_mk, add_zero, hp.act]
  rw [show (t+L, z) = (t, z) + (L, 0) by simp, ← fderiv_comp_add_right, e]

lemma corr_diff_bound {c : Corr} {L : ℝ} (hc : Corr.Regular 1 c)
    (hp : Corr.Periodic c L) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ t, ∀ z ∈ disk, ‖fderiv ℝ c.act (t, z)‖ ≤ C := by
  apply big_test
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro t z hz
  obtain ⟨n, a, ct⟩ := cv_anchor t L ⟨L, Ev.all ⟨hL, le_rfl⟩⟩
  obtain ⟨z₀, h₀, cz⟩ := exists_cv_mem disk_compact hz
  have ad := admits_disk h₀
  have cv := Cv.post (ct.prodMk_nhds cz)
    ((hc.reg a ad.loc ad.ne).continuousAt_fderiv (by simp))
  evt [big_bound cv.norm] with h
  rwa [← periodic_diff (hp.int_mul n), sub_add_cancel] at h

/-- In an actual attractor, frequent records of nonzero toll rule out fast
membership: the toll would decay to zero. -/
lemma Travel.not_fast {l : Leg} {h : Horizon} (tr : Travel s l)
    (ha : IsAttractor 0 s l.g h) (pc : ∃ L > (0 : ℝ), Corr.Periodic l.c L)
    (hn : l.adj l.a ≠ 0)
    {D : ℝ} (hd : 0 ≤ D) (often : ∀ u e, Record s l u e → dur s u e ≤ D) :
    l.v ∉ fast s l.g h l.a l.z := by
  intro hv
  obtain ⟨μ, hm, hw, hr⟩ := bunch_pair ha
  obtain ⟨G, hG, gain⟩ := gain_weight ha hr
  obtain ⟨C, hC, decay⟩ := ha.fast_decay_weighted hw hm
  obtain ⟨L, hL, pc⟩ := pc
  obtain ⟨B, hB, bd⟩ := corr_diff_bound tr.reg1 pc hL
  let n := ‖fderiv ℝ dir l.z l.v‖
  have bound (t) (ht : 0 ≤ dur s l.a t) :
      l.toll t ≤ B * (G*C * exp (-(50*μ-μ)*dur s l.a t) * n) := by
    have ds := decay _ _ _ tr.adm.loc tr.adm.ne ht _ hv
    rw [abs_dur ht] at ds
    have hs := tr.seg ht
    have pos := tr.paid ht
    calc
      _ ≤ l.rate t * (B * ‖l.w t‖) := by
        apply mul_le_mul_of_nonneg_left _ pos.le
        exact clm_bound (bd _ _ (tr.disk ht)) (by simp)
      _ ≤ _ := by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hB.le
        apply unweight (by positivity) hG.le (gain _ _ _ ht hs)
        rwa [Leg.rate, ← mul_assoc, Real.mul_self_sqrt hs.flows.factor_pos.le]
  have h0 : 0 ≤ dur s l.a l.a := by simp [dur]
  have pos : 0 < l.toll l.a := mul_pos (tr.paid h0) (norm_pos_iff.mpr hn)
  have lim := (((exp_decay (p := -(50*μ-μ)) (by linarith only [hm])).const_mul
    (G*C)).mul_const n).const_mul B
  rw [mul_zero, zero_mul, mul_zero] at lim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds pos))
  have ht : 0 ≤ dur s l.a (fwd s l.a (max T 0 + D)) := by
    rw [dur_fwd]
    exact add_nonneg (le_max_right ..) hd
  obtain ⟨u, peak⟩ := tr.record ht
  have hu := dur_add s l.a u (fwd s l.a (max T 0 + D))
  rw [dur_fwd] at hu
  have he := (add_le_add (le_max_left T 0) (often _ _ peak)).trans_eq hu.symm
  exact (hT _ (le_of_add_le_add_right he)).not_ge
    ((peak.max _ h0 ht).trans (bound _ peak.after))

lemma ReadyRun.not_fast {l : ℋ Leg} (H : ReadyRun s l) {h : ℋ Horizon}
    (ha : Ev (IsAttractor 0 s l.g h)) (pc : Ev (∃ L > (0 : ℝ), Corr.Periodic l.c L))
    (hv : Ev (l.v ∈ fast s l.g h l.a l.z)) : False := by
  have often : Ev (∀ u e, Record s l u e → dur s u e ≤ big) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro u e peak
    obtain ⟨T, cv⟩ := H.recent peak
    exact big_bound cv
  apply Ev.const_iff.mp
  evt [H.travel, ha, pc, H.ne_start, often, hv] with tr ha pc hn often hv
  exact tr.not_fast ha pc hn big_pos.le often hv

/-! ## Application to a single attractor: lower growth for position variations -/

variable {g : GField} {h : Horizon} {μ : ℝ}

lemma constant_freezes (ha : IsAttractor k s g h) : Freezes k s g Corr.id := by
  refine ⟨Ev.all ha.good, Ev.all (Corr.regular_id _), fun t => ?_⟩
  obtain ⟨B, a, H, ct⟩ := ha.hbase.anchor t
  exact ⟨B, ⟨a, ct⟩, g, h, ha, H.weak.mono (subset_univ _)⟩

lemma lower_cv (ha : IsAttractor k s g h) (hw : HorGrowth s g h μ)
    {a b : ℋ ℝ} {z v : ℋ (Phase 3)} {a₀ : ℝ} {z₀ v₀ : Phase 3}
    (ca : Cv a a₀) (cz : Cv z z₀) (cv : Cv v v₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g a b z (tube 1))) (hl : Long (dur s a b))
    (hv : v₀ ∉ fast s g h a₀ z₀) :
    ∃ c > (0 : ℝ), Ev (c * exp (-μ * |b-a|) ≤ ‖(fderiv ℝ (dflow g a b) z v).1‖) := by
  have hz := hs.mono admits_start
  have ad : Admits z₀ := ⟨(cz.post continuousAt_fst).mem_closed
    (ball_compact _).isClosed (hz.mono Admits.loc), hn⟩
  have sync : Sync s g h 0 := ⟨ha.hbase, by simp [Periodic], by simp [Periodic]⟩
  have hat := ha.of_le (Nat.zero_le k)
  have run : ReadyRun s ⟨g, Corr.id, a, z, v⟩ := by
    refine .of_start (constant_freezes hat) hz sync.weak hat (by simpa using ca)
      (cz.post (dir_reg hn).continuousAt) (fun _ _ => mem_univ _) ?_
      ((ha.fast_dir a₀ ad.loc ad.ne v₀).not.mpr hv)
    refine ((cz.post ((dir_reg hn).continuousAt_fderiv (by simp))).clm_apply cv).congr_ev ?_
    evt [hz]
    exact (Corr.diff_id _ hz.ne _ _).symm
  obtain ⟨c, hc, ctrl⟩ := run.fst_control (t := b) hl
  obtain ⟨C, hC, lo⟩ := lower_growth ha hw
  have j := labJet ha sync (a := a) (a₀ := a₀) (by simpa using ca) cz ad
  have cx := (j.fderiv_cv le_rfl).clm_apply cv
  obtain ⟨d, hd, lt⟩ := exists_between
    (norm_pos_iff.mpr (mt (lab_kernel ha a₀ ad v₀).mpr hv))
  refine ⟨c * (d / C), mul_pos hc (div_pos hd hC), ?_⟩
  evt [ctrl, hs, cx.norm.eventually (lt_mem_nhds lt)] with ctrl hs lt
  have F := hs.flows
  have ctrl : c * ‖fderiv ℝ Corr.id.act (b, dflow g a b z)
      (0, fderiv ℝ (dflow g a b) z v)‖ ≤ ‖(fderiv ℝ (dflow g a b) z v).1‖ := ctrl.1
  rw [Corr.diff_id _ F.ne_dflow, fderiv_dir_of_tangent F.freq_dflow (F.ddflow_tangent v)] at ctrl
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (lo _ _ _ hs v d (le_of_lt lt)) hc.le).trans ctrl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor
