module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Contain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# The sensor contribution and transposed equation

In the testing identities we isolate a correction coming from the
feedback-on part of the residual. It's smooth, despite the response
being singular. It's important that it vanishes off the instruments.

Uses the compact-current calculation and TX Fubini tools from
`EAlg.Weak` and `Stab.Laser.Core.Wave` (not the laser construction).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Distr MeasureTheory Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha
open scoped Matrix.Norms.Elementwise _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

abbrev stripe (k : ℤ) := window b.delay.span k

def ear (k : ℤ) (i : ℕ) : V 4 → Jet1 G :=
  (b.stripe k).indicator (b.delay.sensor i).uncurry

def impulse (k : ℤ) (i : ℕ) : Ground G :=
  poke b.delay.span (b.delay.sender i) (fun m => if k = m then 1 else 0)

def Strips (K : Set (V 4)) (N : Finset ℤ) : Prop :=
  ∀ x ∈ K, slabNo b.delay.span (x 0) ∈ N

variable (L : Ground G →ₗ[ℝ] ℝ)

def interceptAt (k : ℤ) (x : V 4) : G :=
  ∑ i ∈ Finset.range b.delay.count, -L (b.impulse k i) • (divJ (b.ear k i) x)

def intercept (x) := b.interceptAt L (slabNo b.delay.span (x 0)) x

variable {b}

section IBP
open SmoothBranching.EAlg.Weak

variable {u : V 4 → Jet1 G} {h : V 4 → G} {U : Set (V 4)} {x : V 4}

lemma dotJ_cd (hu : ContDiff ℝ ∞ u) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => dotJ (u x) (j1 h x) := by
  have j : ContDiff ℝ ∞ (j1 h) :=
    contDiff_iff_contDiffAt.mpr fun _ => j1_cd hh.contDiffAt le_rfl
  exact (hu.fst.dotProduct j.fst).add (ContDiff.sum fun i _ =>
    (contDiff_pi.mp hu.snd i).dotProduct (contDiff_pi.mp j.snd i))

lemma div_test (hu : Test u U) : Test (divJ u) U := by
  have inside : Inside U u := ⟨hu.compact, hu.support⟩
  have d : Inside U (divJ u) := by
    refine inside.transfer fun x hx => ?_
    rw [divJ, hx.self_of_nhds, Finset.sum_eq_zero, sub_zero]
    · rfl
    · intro i _
      have eq : (fun y => (u y).2 i) =ᶠ[𝓝 x] 0 :=
        hx.mono fun y hy => by dsimp only; rw [hy]; rfl
      rw [eq.pd_eq]
      simp [pd]
  exact ⟨hu.cd.fst.sub (ContDiff.sum fun i _ =>
    (contDiff_pi.mp hu.cd.snd i).pd i le_rfl), d.1, d.2⟩

lemma div_test_pair (hu : Test u U) (hh : ContDiff ℝ ∞ h) :
    ∫ x, dotJ (u x) (j1 h x) = ∫ x, h x ⬝ᵥ divJ u x := by
  have inside : Inside U u := ⟨hu.compact, hu.support⟩
  have d : Inside U (divJ u) := ⟨(div_test hu).compact, (div_test hu).support⟩
  refine integral_current (U := U) (w := fluxM u h) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine inside.post fun x hx => ?_
    rw [hx, dotJ]
    simp
  · refine d.post fun x hx => ?_
    rw [hx, dotProduct_zero]
  · exact fun i => inside.post fun x hx => by rw [fluxM, hx]; exact zero_dotProduct _
  · exact fun x _ => (dotJ_cd hu.cd hh).contDiffAt.of_le (by simp)
  · exact fun x _ => (hh.dotProduct (div_test hu).cd).contDiffAt.of_le (by simp)
  · exact fun i x _ =>
      ((contDiff_pi.mp hu.cd.snd i).dotProduct hh).contDiffAt.of_le (by simp)
  · exact fun x _ => sub_eq_iff_eq_add'.mpr
      (Weak.product (hh.contDiffAt.of_le (by decide)) (hu.cd.contDiffAt.of_le (by simp))).symm

end IBP

variable [Cal.SiteCore] [Cusp.Engine] [Tracks]

namespace Pod

variable (p : b.Pod)
include p

lemma span_pos : 0 < b.delay.span := (p.shape 0).span_pos

lemma timed : ∃ pad > 0, b.delay.Timed pad :=
  let ⟨_, hp, ht⟩ := (p.shape 0).timed
  ⟨_, hp, Duty.delay_timed _ ht p.span_pos hp⟩

lemma footprint_ear {x} (i) (hx : x ∈ footprint (b.delay.sensor i)) :
    x ∈ b.warm ∩ b.τ.setup.locus := by
  have h : x ∈ b.τ.scene.sensors := Duty.delay_sensor_subset b.duty _ i hx
  refine ⟨p.sensors h, .inl ?_⟩
  rwa [p.basic.shrink, Setup.shrink_sensors] at h

lemma ear_test (k i) : Test (b.ear k i) (b.stripe k ∩ (b.warm ∩ b.τ.setup.locus)) := by
  classical
  have c : IsCompact (b.stripe k) := isCompact_window
  have sub : tsupport (b.ear k i) ⊆
      b.stripe k ∩ tsupport (b.delay.sensor i).uncurry := by
    apply closure_minimal _ (c.isClosed.inter (isClosed_tsupport _))
    rw [ear, support_indicator]
    exact inter_subset_inter_right _ (subset_tsupport _)
  have s' := sub.trans inter_subset_left
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => by
      by_cases hx : x ∈ tsupport (b.ear k i)
      · obtain ⟨⟨ht, cu⟩, all⟩ := sub hx
        have warm := (p.footprint_ear i ⟨all, cu⟩).1
        obtain ⟨pad, hp, timed⟩ := p.timed
        have h := (timed.sensor i).tsupport p.span_pos hp all
        rw [slabNo_first p.span_pos ht] at h
        refine (p.sensor_profile i).cd.contDiffAt.congr_of_eventuallyEq ?_
        let a := k * b.delay.span
        let d := a + b.delay.span / 2
        have h' : x 0 ∈ Ioo a d := by
          unfold d a
          constructor <;> linarith only [hp, h.1, h.2]
        filter_upwards [(continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem h'),
          p.geom.warm_open.eventually_mem warm] with y hy warm
        exact indicator_of_mem (s := b.stripe k)
          ⟨Ioo_subset_Icc_self hy, ki_cube (warm_ki warm)⟩ _
      · exact contDiffAt_const.congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp hx)),
    c.of_isClosed_subset (isClosed_tsupport _) s',
    fun _ hx => ⟨s' hx, p.footprint_ear i ⟨(sub hx).2, (s' hx).2⟩⟩⟩

lemma reading (w : Bib) {h} (ht : Test h univ) (k i) :
    b.delay.readings (w.repeatTest h) k i = ∫ x, h x ⬝ᵥ divJ (b.ear k i) x := by
  let v := w.repeatTest h
  have cd := (w.profile ht).cd
  have c : IsCompact (b.stripe k) := isCompact_window
  have sensor := p.ear_test k i
  let f x := dotJ ((b.delay.sensor i).uncurry x) (j1 v.uncurry x)
  calc
    _ = ∫ x in b.stripe k, f x := by
      have cont : Continuous f := (dotJ_cd (p.sensor_profile i).cd cd).continuous
      have eq := Laser.integral_txProd (I := first b.delay.span k) (B := cube)
        (cont.continuousOn.integrableOn_compact c)
      simp only [f, ← Ground.uncurry_j1, Ground.uncurry_tx] at eq ⊢
      exact eq.symm
    _ = ∫ x, dotJ (b.ear k i x) (j1 v.uncurry x) := by
      rw [← integral_indicator c.measurableSet]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only [ear]
      by_cases hx : x ∈ b.stripe k
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, dotJ]
        simp
    _ = ∫ x, v.uncurry x ⬝ᵥ divJ (b.ear k i) x := div_test_pair sensor cd
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases z : divJ (b.ear k i) x = 0
      · simp only [z, dotProduct_zero]
      · have hx := (div_test sensor).support (subset_tsupport _ z)
        exact congrArg (· ⬝ᵥ _) (w.here h (warm_ki hx.2.1)).self_of_nhds

lemma impulse_brief (k i) : Brief (b.impulse k i) := by
  obtain ⟨_, hp, timed⟩ := p.timed
  let a := k * b.delay.span
  have off {t} (h : t ∉ Ico a (a + b.delay.span)) : b.impulse k i t = 0 := by
    have ne : k ≠ slabNo b.delay.span t :=
      Ne.symm (mt (slabNo_eq_iff p.span_pos).mp h)
    simp [impulse, poke, ne]
  exact ⟨(p.sender_profile i).poke (timed.sender i) p.span_pos hp _,
    ⟨a-1, fun _ h => off (fun hm => not_lt_of_ge hm.1 (h.trans_lt (sub_one_lt _)))⟩,
    _, fun _ h => off (fun hm => hm.2.not_ge h)⟩

lemma strips {K} (hc : IsCompact K) : ∃ N, b.Strips K N := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
  refine ⟨Finset.Icc (slabNo b.delay.span (-C)) (slabNo b.delay.span C), fun x hx => ?_⟩
  obtain ⟨lo, hi⟩ := abs_le.mp (hC x hx)
  exact Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right lo p.span_pos.le),
     Int.floor_mono (div_le_div_of_nonneg_right hi p.span_pos.le)⟩

variable {K : Set (V 4)} {N : Finset ℤ} {x : V 4} {k : ℤ}

lemma ear_active {i} (h : divJ (b.ear k i) x ≠ 0) :
    x ∈ b.τ.setup.locus ∧ slabNo b.delay.span (x 0) = k :=
  let hx := (div_test (p.ear_test k i)).support (subset_tsupport _ h)
  ⟨hx.2.2, slabNo_first p.span_pos hx.1.1⟩

lemma intercept_on (s : b.Strips K N) (hx : x ∈ K) :
    b.intercept L x = ∑ k ∈ N, b.interceptAt L k x := by
  symm
  apply Finset.sum_eq_single_of_mem _ (s x hx)
  intro k _ ne
  unfold interceptAt
  exact Finset.sum_eq_zero fun _ _ =>
    smul_eq_zero_of_right _ (by_contra fun h => ne (p.ear_active h).2.symm)

lemma intercept_off (hx : x ∉ b.τ.setup.locus) :
    b.intercept L x = 0 := by
  unfold intercept interceptAt
  exact Finset.sum_eq_zero fun _ _ =>
    smul_eq_zero_of_right _ (by_contra fun h => hx (p.ear_active h).1)

lemma intercept_cd {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : Z → (Ground G →ₗ[ℝ] ℝ)} {z}
    (hm : ∀ f, Brief f → ContDiffAt ℝ ∞ (fun y => M y f) z) :
    ContDiffAt ℝ ∞ (fun y : Z × V 4 => b.intercept (M y.1) y.2) (z, x) := by
  obtain ⟨N, s⟩ := p.strips (isCompact_closedBall x 1)
  have each k : ContDiffAt ℝ ∞
      (fun y : Z × V 4 => b.interceptAt (M y.1) k y.2) (z,x) :=
    ContDiffAt.sum fun i _ =>
      ((hm _ (p.impulse_brief k i)).comp (z,x) contDiffAt_fst).neg.smul
        ((div_test (p.ear_test k i)).cd.contDiffAt.comp (z,x) contDiffAt_snd)
  have all := ContDiffAt.sum (fun k (_ : k ∈ N) => each k)
  apply all.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)]
    with y hy
  exact p.intercept_on _ s hy

variable {h : V 4 → G}

lemma reading_off (w : Bib) (ht : Test h K) (s : b.Strips K N) (off : k ∉ N) (i) :
    b.delay.readings (w.repeatTest h) k i = 0 := by
  rw [p.reading w (ht.mono (subset_univ _))]
  have eq x : h x ⬝ᵥ divJ (b.ear k i) x = 0 := by
    by_cases hx : h x = 0
    · rw [hx, zero_dotProduct]
    have hk := s _ (ht.support (subset_tsupport _ hx))
    have : divJ (b.ear k i) x = 0 := by
      by_contra hz
      exact off ((p.ear_active hz).2 ▸ hk)
    rw [this, dotProduct_zero]
  simp only [eq, integral_zero]

lemma impulse_decomp (w : Bib) (ht : Test h K) (s : b.Strips K N) :
    b.delay.act (w.repeatTest h) = ∑ k ∈ N, ∑ i ∈ Finset.range b.delay.count,
      b.delay.readings (w.repeatTest h) k i • b.impulse k i := by
  funext t x
  simp only [Delay.act, push, Finset.sum_apply, Pi.smul_apply, impulse, poke]
  symm
  rw [Finset.sum_eq_single (slabNo b.delay.span t)]
  · simp only [↓reduceIte, one_smul]
  · intro k _ ne
    simp only [ite_eq_right ne, zero_smul, smul_zero, Finset.sum_const_zero]
  · intro off
    simp only [p.reading_off w ht s off, zero_smul, Finset.sum_const_zero]

lemma delayed_brief (w : Bib) (ht : Test h K) :
    Brief (b.delay.act (w.repeatTest h)) := by
  obtain ⟨N, s⟩ := p.strips ht.compact
  rw [p.impulse_decomp w ⟨ht.cd, ht.compact, subset_rfl⟩ s]
  have sum {ι : Type} {f : ι → Ground G} (hf : ∀ i, Brief (f i)) (F : Finset ι) :
      Brief (∑ i ∈ F, f i) := by
    classical
    induction F using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Brief.zero
    | @insert i F hi rec => rw [Finset.sum_insert hi]; exact (hf i).add rec
  exact sum (fun k => sum (fun i => (p.impulse_brief k i).smul _) _) _

lemma ear_integrable (ht : Test h K) (k i) :
    Integrable (fun x => h x ⬝ᵥ divJ (b.ear k i) x) := by
  apply (ht.cd.dotProduct (div_test (p.ear_test k i)).cd).continuous.integrable_of_hasCompactSupport
  have inside : Weak.Inside K h := ⟨ht.compact, ht.support⟩
  exact (inside.post (g := fun x => h x ⬝ᵥ divJ (b.ear k i) x)
    (fun _ hx => by rw [hx,zero_dotProduct])).1

lemma correction (w : Bib) (ht : Test h K) :
    ∫ x, h x ⬝ᵥ b.intercept L x = -L (b.delay.act (w.repeatTest h)) := by
  obtain ⟨N, s⟩ := p.strips ht.compact
  rw [p.impulse_decomp w ⟨ht.cd, ht.compact, subset_rfl⟩ s]
  have eq x : h x ⬝ᵥ b.intercept L x = h x ⬝ᵥ ∑ k ∈ N, b.interceptAt L k x := by
    by_cases z : h x = 0
    · rw [z, zero_dotProduct, zero_dotProduct]
    rw [p.intercept_on L s (subset_tsupport _ z)]
  simp only [eq, dotProduct_sum, interceptAt, dotProduct_smul, map_sum,
    ← Finset.sum_neg_distrib, map_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, p.reading w (ht.mono (subset_univ _)), neg_mul, mul_comm]
    · exact fun i _ => (p.ear_integrable ht k i).const_mul _
  · exact fun k _ => integrable_finsetSum _ (fun i _ => (p.ear_integrable ht k i).const_mul _)

/-- Extracting the local equation from any tester representation.
The remaining response is on the full residual of a pulse. -/
lemma equation {T} (rep : b.Represents T L)
    (w : Bib) (ht : Test h b.warm) :
    dotPair T (lapp b.lc h) =
      L (b.pushF (w.repeatTest h)) + ∫ x, h x ⬝ᵥ b.intercept L x := by
  rw [p.correction L w ht, ← sub_eq_add_neg, ← map_sub]
  have f := (p.flash (w.brief ht) (w.footprint_sub ht)).1
  refine rep.pair ((ht.lapp (fun _ => p.lc_sm)).mono (subset_univ _))
    (f.force.sub (p.delayed_brief w ht)) ?_
  intro y hy
  rw [← lapp_congr (w.here h (p.hut.ki hy)), lapp, ← Ground.uncurry_j2]
  apply sub_eq_of_eq_add
  exact orthodox.deval_split _ (p.safe (p.hut.ki hy))

end Pod

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks]

lemma expand_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma coef_apply (z : Sky) (t : ℝ) (v : G) :
    v ⬝ᵥ b.receiveCoef z t =
      -((z.atTime b.g t).src b.g ⬝ᵥ ten (fderiv ℝ Reduced.decode
        (b.τ.u.uncurry (z.atTime b.g t).1) v)) := by
  unfold receiveCoef
  conv_rhs => rw [expand_pi v]
  simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mul_neg, Finset.sum_neg_distrib, smul_eq_mul]

lemma rhs_read (z : Sky) (t : ℝ) (a : Song e.θ) :
    Sky.rhs b.g (b.s.portVary a).1 (z.atTime b.g t)
      = a.u.uncurry (z.atTime b.g t).1 ⬝ᵥ b.receiveCoef z t := by
  rw [coef_apply]; rfl

end

section
omit [Cal.SiteCore] [Cusp.Engine]

variable {z : Sky} {f : Ground G}

lemma Macros.read_integrable (m : b.Macros) (hf : RetForce f) (hz : z ∈ b.recv)
    {s} (hs : s ≤ z.t) :
    IntervalIntegrable (fun u =>
      (b.ret f).u.uncurry (z.atTime b.g u).1 ⬝ᵥ b.receiveCoef z u) MeasureTheory.volume s z.t := by
  simp_rw [← rhs_read]
  exact ((m.ret hf).reads hz).integrable _ hs

lemma Macros.read_truncate (m : b.Macros) (hf : RetForce f)
    {s} (past : Past s f) (hs : s ≤ z.t) :
    b.incoming z (b.ret f).u.uncurry = ∫ u in s..z.t,
      (b.ret f).u.uncurry (z.atTime b.g u).1 ⬝ᵥ b.receiveCoef z u := by
  rw [intervalIntegral.integral_of_le hs]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Ioc_subset_Iic_self (fun u hu => ?_)
  have le : u ≤ s := le_of_not_gt fun h => hu.2 ⟨h, hu.1⟩
  have zero : (b.ret f).u.uncurry (z.atTime b.g u).1 = 0 :=
    congrFun (m.ret_zero hf past _ le).1 _
  rw [zero, zero_dotProduct]

lemma Macros.read_ret (m : b.Macros) (hf : RetForce f) (hz : z ∈ b.recv) :
    b.read (b.ret f) z = b.incoming z (b.ret f).u.uncurry := by
  obtain ⟨t, ht⟩ := hf.2
  have r := (m.ret hf).reads hz
  refine tendsto_nhds_unique r.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_le_atBot z.t, eventually_le_atBot t] with s hs st
  have sl : (b.s.portVary (b.ret f)).2 (z.atTime b.g s).t = 0 := by
    change ((b.ret f).slots s).frame = _
    rw [(m.ret_zero hf ht s st).2]
    rfl
  simp_rw [rhs_read]
  rw [m.read_truncate hf (ht.mono st) hs, Sky.corner, sl,
    (Frame.Slot.lin_X _).map_zero, dotProduct_zero, neg_zero, zero_add]

end

/-- The three functionals. -/
def LB (b : Scope e n) (v : V n) : Ground G →ₗ[ℝ] ℝ where
  toFun f := b.B f ⬝ᵥ v
  map_add' := by intros; rw [map_add, add_dotProduct]
  map_smul' := by intros; rw [map_smul, smul_dotProduct]; rfl

def LR (b : Scope e n) (z : Sky) : Ground G →ₗ[ℝ] ℝ where
  toFun f := b.read (b.ret f) z
  map_add' := by intros; rw [map_add, map_add]; rfl
  map_smul' := by intros; rw [map_smul, map_smul]; rfl

def LG (b : Scope e n) (z : Sky) : Ground G →ₗ[ℝ] ℝ where
  toFun f := b.read (b.green f) z
  map_add' := by intros; rw [map_add, map_add]; rfl
  map_smul' := by intros; rw [map_smul, map_smul]; rfl

namespace Pod

variable (p : b.Pod) (m : b.Macros)
variable {v : V n} {z : Sky} {h : V 4 → G}
include p m

lemma intercept_sm (hz : z ∈ b.recv) (x) :
    Sm (fun y => b.intercept (b.LR y.1) y.2) (z, x) := by
  filter_upwards [continuous_fst.continuousAt.eventually (p.geom.recv.isOpen.eventually_mem hz)]
    with y hy
  exact p.intercept_cd (fun f hf => (m.ret hf.ret).sky hy |>.cd)

variable [Life.LifeAPI] [LawAPI]

lemma pulse_read (w : Bib) (hz : z ∈ b.recv) (ht : Test h b.warm) :
    b.LR z (b.pushF (w.repeatTest h)) = b.incoming z h := by
  have f := (p.flash (w.brief ht) (w.footprint_sub ht)).1
  refine (m.read_ret f.force.ret hz).trans ?_
  refine setIntegral_congr_fun measurableSet_Iic (fun t ht => ?_)
  have inside := (p.past_heart hz ht).1
  rw [(p.flash_response m f).1 inside, (w.here _ (p.hut.ki inside)).self_of_nhds]

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]

lemma pulse_B (w : Bib) (ht : Test h b.warm) :
    b.B (b.pushF (w.repeatTest h)) = 0 :=
  p.flash_zero m (p.flash (w.brief ht) (w.footprint_sub ht)).1

end Pod

/-- Working hypotheses through testing. -/
structure Stand (b : Scope e n) : Prop extends b.Pod where
  macros : b.Macros
  support : b.Support
  read_zero {f z} : RetForce f → z ∈ b.recv →
    (∀ x ∈ b.closedInside, x 0 ≤ z.t → f.uncurry x = 0) → b.read (b.ret f) z = 0
  pulse_in (w) {z h} : z ∈ b.recv → Test h b.warm →
    b.LR z (b.pushF (Bib.repeatTest w h)) = b.incoming z h
  pulse_out (w) {h} : Test h b.warm →
    b.B (b.pushF (Bib.repeatTest w h)) = 0

lemma Pod.stand [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI] [Green.Cold]
    [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]
    (p : b.Pod) (m : b.Macros) : b.Stand :=
  ⟨p, m, p.support m, p.read_off m, fun w => p.pulse_read m w, fun w => p.pulse_B m w⟩

lemma OK.stand [Stage] [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] [MacroAPI]
    [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI] [Green.Cold]
    [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]
    (h : b.OK) : b.Stand :=
  h.pod.stand h.macros

namespace Stand

variable (p : b.Stand) {v : V n} {z : Sky} {h : V 4 → G}
include p

lemma eq_R (hz : z ∈ b.recv) (rep : b.Represents (b.testerR z) (b.LR z))
    (ht : Test h b.warm) :
    dotPair (b.testerR z) (lapp b.lc h) =
      b.incoming z h + ∫ x, h x ⬝ᵥ b.intercept (b.LR z) x := by
  obtain ⟨w⟩ := Bib.exists_bib
  rw [p.toPod.equation _ rep w ht, p.pulse_in w hz ht]

lemma eq_B (rep : b.Represents (b.testerB v) (b.LB v)) (ht : Test h b.warm) :
    dotPair (b.testerB v) (lapp b.lc h) =
      ∫ x, h x ⬝ᵥ b.intercept (b.LB v) x := by
  obtain ⟨w⟩ := Bib.exists_bib
  have out : b.LB v (b.pushF (w.repeatTest h)) = 0 := by
    change b.B _ ⬝ᵥ v = _
    rw [p.pulse_out w ht, zero_dotProduct]
  rw [p.toPod.equation _ rep w ht, out, zero_add]

lemma no_correction (ht : Test h (b.warm \ b.τ.setup.locus)) :
    ∫ x, h x ⬝ᵥ b.intercept L x = 0 := by
  have z x : h x ⬝ᵥ b.intercept L x = 0 := by
    by_cases hx : h x = 0
    · rw [hx, zero_dotProduct]
    · rw [p.toPod.intercept_off L (ht.support (subset_tsupport _ hx)).2, dotProduct_zero]
  simp only [z, integral_zero]

end Stand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
