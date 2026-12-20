module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Local

/-!
# A nonnegative square price

Work with the local slot price ξ and its transform A. Lattice submodularity,
scaling and lower semicontinuity on bounded strips apply also to A.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

/-- A price system with the required laws. -/
structure Model (B : EvalBase) (G : QGroup) where
  R : Rotation B G
  h : Price G
  c : Charge G
  collision : CollisionLaw R h c
  scaling : ScalingLaw h

namespace Model

variable (m : Model B G) {I : Band} {P Q : Profile G}

def F (P : Profile G) (w : ℝ) : EReal :=
  m.h w P - ↑(w * P.comass : ℝ)

/-- Width limit at a short profile. -/
def ξ (P : Profile G) : EReal := atTop.limUnder (m.F P)

lemma ξ_box {a : Box} (hp : P.Lsc) (ha : P ≤ a.profile) :
    m.ξ P = m.c a P :=
  (m.collision.limit hp ha).limUnder_eq

lemma tendsto_F (hp : Local I P) : Tendsto (m.F P) atTop (𝓝 (m.ξ P)) := by
  obtain ⟨a,h⟩ := hp.box
  rw [m.ξ_box hp.lsc h]
  exact m.collision.limit hp.lsc h

@[simp] lemma ξ_zero : m.ξ 0 = 0 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw
  simp [F, m.collision.zero hw]

lemma ξ_lower (hp : Local I P) :
    ↑(-(P.mass * P.comass) : ℝ) ≤ m.ξ P := by
  apply ge_of_tendsto (m.tendsto_F hp)
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [F, show -(P.mass * P.comass) = (w - P.mass)*P.comass - w*P.comass by ring,
    EReal.coe_sub, sub_eq_add_neg _ (↑(w * P.comass : ℝ) : EReal), sub_eq_add_neg _ (↑(w * P.comass : ℝ) : EReal)]
  exact add_le_add_left (m.scaling.lower hp.lsc hw) _

lemma ξ_rt (hp : Local I P) (y : Z G) :
    m.ξ (P.rt y) = ↑y.R * m.ξ P := by
  apply Tendsto.limUnder_eq
  apply (EReal.Tendsto.const_mul (m.tendsto_F hp) (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).congr'
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [F, F, m.scaling.rt hp.lsc hw,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr y.R_pos.le) (EReal.coe_ne_top _),
    Profile.comass_rt, ← EReal.coe_mul, mul_left_comm y.R w]

lemma ξ_scale (hp : Local I P) {r : ℝ} (hr : 0 < r) :
    m.ξ (P.scale r) = ↑(r^2 : ℝ) * m.ξ P := by
  have ht : Tendsto (fun w => r*w) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id
  apply tendsto_nhds_unique ((m.tendsto_F (hp.scale r)).comp ht)
  apply (EReal.Tendsto.const_mul (m.tendsto_F hp) (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).congr'
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [Function.comp_apply, F, F, m.scaling.scale hp.lsc hw hr,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (sq_nonneg r)) (EReal.coe_ne_top _),
    P.comass_scale_of_nonneg hr.le, ← EReal.coe_mul,
    show r^2 * (w * P.comass) = r*w * (r * P.comass) by ring]

lemma ξ_lattice (hp : Local I P) (hq : Local I Q) :
    m.ξ (P ⊔ Q) + m.ξ (P ⊓ Q) ≤ m.ξ P + m.ξ Q := by
  obtain ⟨a,h⟩ := (hp.sup hq).box
  have hp' := le_sup_left.trans h
  have hq' := le_sup_right.trans h
  rw [m.ξ_box (hp.sup hq).lsc h, m.ξ_box (hp.inf hq).lsc (inf_le_left.trans hp'),
    m.ξ_box hp.lsc hp', m.ξ_box hq.lsc hq']
  exact m.collision.lattice ..

/-- Submodular square price with a linear moment correction for positivity. -/
def A (P : Profile G) : EReal := m.ξ (root P) + ↑(Real.exp 1 * P.comass : ℝ)

@[simp] lemma A_zero : m.A 0 = 0 := by simp [A]

lemma A_nonneg (hp : Local I P) : 0 ≤ m.A P := by
  unfold A
  refine le_trans ?_ (add_le_add_left (m.ξ_lower hp.root) _)
  rw [← EReal.coe_add, EReal.coe_nonneg]
  linarith [hp.mass_mul_comass_root]

lemma A_rt (hp : Local I P) (y : Z G) :
    m.A (P.rt y) = ↑y.R * m.A P := by
  rw [A, root_rt, m.ξ_rt hp.root, Profile.comass_rt, A,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr y.R_pos.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul, mul_left_comm y.R (Real.exp 1)]

lemma A_scale (hp : Local I P) {r : ℝ} (hr : 0 ≤ r) :
    m.A (P.scale r) = ↑r * m.A P := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rw [A, root_scale P hr, m.ξ_scale hp.root (Real.sqrt_pos.mpr h),
    Real.sq_sqrt hr, P.comass_scale_of_nonneg hr, A,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr)
      (EReal.coe_ne_top _), ← EReal.coe_mul, mul_left_comm r (Real.exp 1)]

lemma A_lattice (hp : Local I P) (hq : Local I Q) :
    m.A (P ⊔ Q) + m.A (P ⊓ Q) ≤ m.A P + m.A Q := by
  have he : (P ⊔ Q) + (P ⊓ Q) = P + Q := by
    ext
    simp [max_add_min]
  unfold A
  rw [root_sup, root_inf, add_add_add_comm, add_add_add_comm (m.ξ (root P))]
  apply add_le_add (m.ξ_lattice hp.root hq.root)
  rw [← EReal.coe_add, ← mul_add, ← Profile.comass_add, he, Profile.comass_add, mul_add,
    EReal.coe_add]

lemma ξ_le_A_square (P : Profile G) : m.ξ P ≤ m.A (square P) := by
  rw [A, root_square]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg (Real.exp_pos _).le (square P).comass_nonneg))

lemma shift_le (x : EReal) (r s : ℝ) : x + ↑r ≤ ↑s ↔ x ≤ ↑(s-r : ℝ) := by
  simpa only [← EReal.coe_add, sub_add_cancel] using
    ((EReal.addLECancellable_coe r).add_le_add_iff_right (b := x) (c := ↑(s-r : ℝ)))

lemma A_lsc (hp : Local I P) {s : ℕ → Profile G} (hs : ∀ n, Local I (s n))
    (ht : Tendsto s atTop (𝓝 P)) {D : ℝ} (hb : ∀ n z, s n z ≤ D)
    {b : ℝ} (h : ↑b < m.A P) :
    ∀ᶠ n in atTop, ↑b < m.A (s n) := by
  have hr : Tendsto (fun n => root (s n)) atTop (𝓝 (root P)) := by
    rw [tendsto_iff_dist_tendsto_zero] at *
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hs n).dist_root hp) ?_
    simpa using ht.sqrt
  have hc := (Profile.continuousOn_comass I.isBounded_strip P hp.supp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun n => (hs n).supp⟩)
  let a := I.box (max (Real.sqrt D) (root P).height)
  have hP : root P ≤ a.profile :=
    a.le_profile_iff.mpr ⟨hp.root.supp, fun z =>
      ((root P).le_height z).trans ((le_max_right ..).trans (le_max_left ..))⟩
  have hn (n) : root (s n) ≤ a.profile :=
    a.le_profile_iff.mpr ⟨(hs n).root.supp, fun z =>
      (Real.sqrt_le_sqrt (hb n z)).trans ((le_max_left ..).trans (le_max_left ..))⟩
  rw [A, m.ξ_box hp.root.lsc hP, ← not_le, shift_le, not_le] at h
  obtain ⟨d,h1,h2⟩ := EReal.exists_between_coe_real h
  have hd := (tendsto_const_nhds.sub (hc.const_mul _)).eventually
    (gt_mem_nhds (EReal.coe_lt_coe_iff.mp h1))
  filter_upwards [hd, hr.eventually (m.collision.lsc a (root P) _ h2)] with n hn1 hn2
  rw [A, m.ξ_box (hs n).root.lsc (hn n), ← not_le, shift_le, not_le]
  exact (EReal.coe_lt_coe_iff.mpr hn1).trans hn2

/-- Affording a real upper bound on square price. -/
structure Can (I : Band) (P : Profile G) (r : ℝ) : Prop extends Local I P where
  bound : m.A P ≤ ↑r

namespace Can

variable {m} {b d : ℝ}

lemma mono (hp : m.Can I P b) (h : b ≤ d) : m.Can I P d :=
  ⟨hp.toLocal, hp.bound.trans (EReal.coe_le_coe h)⟩

lemma band (hp : m.Can I P b) {J : Band} (h : P.support ⊆ J.strip) :
    m.Can J P b :=
  ⟨⟨hp.lsc,h⟩, hp.bound⟩

lemma zero : m.Can I 0 0 := ⟨Local.zero, by simp⟩

lemma scale (hp : m.Can I P b) {r : ℝ} (hr : 0 ≤ r) :
    m.Can I (P.scale r) (r*b) := by
  refine ⟨hp.toLocal.scale _, ?_⟩
  rw [m.A_scale hp.toLocal hr, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hp.bound (EReal.coe_nonneg.mpr hr)

lemma rt (hp : m.Can I P b) (y : Z G) :
    m.Can (I.translate y.t) (P.rt y) (y.R*b) := by
  refine ⟨hp.toLocal.rt _, ?_⟩
  rw [m.A_rt hp.toLocal, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hp.bound (EReal.coe_nonneg.mpr y.R_pos.le)

lemma inf (hp : m.Can I P b) (hq : m.Can I Q d) : m.Can I (P ⊓ Q) (b+d) := by
  refine ⟨hp.toLocal.inf hq.toLocal, ?_⟩
  rw [EReal.coe_add]
  exact (le_add_of_nonneg_left (m.A_nonneg (hp.toLocal.sup hq.toLocal))).trans
    ((m.A_lattice hp.toLocal hq.toLocal).trans (add_le_add hp.bound hq.bound))

lemma nonneg (hp : m.Can I P b) : 0 ≤ b :=
  EReal.coe_nonneg.mp ((m.A_nonneg hp.toLocal).trans hp.bound)

lemma limit (hp : Local I P) {s : ℕ → Profile G} (hs : ∀ n, m.Can I (s n) b)
    (ht : Tendsto s atTop (𝓝 P)) {D : ℝ} (hb : ∀ n z, s n z ≤ D) :
    m.Can I P b := by
  refine ⟨hp, ?_⟩
  by_contra! h
  obtain ⟨n,hn⟩ := (m.A_lsc hp (fun n => (hs n).toLocal) ht hb h).exists
  exact hn.not_ge (hs n).bound

end Can

lemma can_square (hp : Local I P) (h : m.ξ P ≠ ⊤) :
    ∃ b, m.Can I (square P) b := by
  obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  refine ⟨b + Real.exp 1 * (square P).comass, hp.square, ?_⟩
  rw [A, root_square, EReal.coe_add]
  exact add_le_add_left hb.le _

end Model
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
