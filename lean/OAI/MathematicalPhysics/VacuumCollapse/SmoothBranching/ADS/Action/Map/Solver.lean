module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Track
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Solving the gauge

Proof of `Picard`, including smooth persistence of gauge-fixing.
Compare ADS `xlocal`, especially the construction of smooth changes of
representative by the retarded homotopy with past fixed.

* Cost growth over short time slabs.
* Applying this and `Track` to the gauge step: uniqueness,
  simultaneous bounds for all higher norms.
* Continuation: invariant region on a short slab, compact in smooth
  topology via `Atlas`. Use step contraction at one low norm to get a
  fixed point (the low-norm defect attains its minimum).
* Thus can continue as long as margins and low bounds persist. Joint
  continuity for smooth solutions by compactness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped RealArith
open Set MeasureTheory Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ## Cost growth on short intervals -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_cauchy {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x, 0 ≤ f x) (hab : a ≤ b) :
    (∫ x in Icc a b, f x)^2 ≤ (b-a) * ∫ x in Icc a b, f x ^ 2 := by
  have h : MemLp f (ENNReal.ofReal 2) (volume.restrict (Icc a b)) := by
    obtain ⟨C, hC⟩ :=
      isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn hf.continuousOn
    exact .of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Icc).mono (fun _ hx => hC _ hx))
  have j := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => (zero_le_one : (0:ℝ) ≤ 1)) (.of_forall hp)
    (memLp_const 1) h
  simp [Real.volume_real_Icc, hab, -one_div, ← Real.sqrt_eq_rpow] at j
  have k := pow_le_pow_left₀ (integral_nonneg hp) j 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at k
  exact k

private lemma interval_gain [CompleteSpace E] {a s t : ℝ} (hs : a ≤ s) (ht : s ≤ t)
    {f f' : ℝ → E} (hf : Continuous f) (hc : Continuous f')
    (hd : ∀ x, HasDerivAt f (f' x) x) (hz : f a = 0) :
    (∫ x in Icc s t, ‖f x‖ ^ 2) ≤
      ((t-s) * (t-a)) * ∫ x in Icc a t, ‖f' x‖ ^ 2 := by
  let C := ∫ x in Icc a t, ‖f' x‖
  apply le_trans (b := ∫ _ in Icc s t, C^2)
  · apply integral_mono_ae ((hf.norm.pow _).integrableOn_Icc) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    apply pow_le_pow_left₀ (norm_nonneg _)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
      (fun y _ => hd y) (hc.intervalIntegrable _ _)
    rw [hz, sub_zero, intervalIntegral.integral_of_le (hs.trans hx.1),
      ← integral_Icc_eq_integral_Ioc] at e
    rw [← e]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
      hc.norm.integrableOn_Icc (.of_forall fun _ => norm_nonneg _)
      (.of_forall (Icc_subset_Icc le_rfl hx.2)))
  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, mul_assoc,
      max_eq_left (sub_nonneg.mpr ht)]
    exact mul_le_mul_of_nonneg_left
      (integral_cauchy hc.norm (fun _ => norm_nonneg _) (hs.trans ht))
      (sub_nonneg.mpr ht)

private def μ := area3.restrict {q | 0 ≤ S3.z q}

omit [NormedSpace ℝ E] in
private lemma lp_split {f : ESU → E} (hf : Continuous f) (a b : ℝ) :
    let g := fun q : S3 => ∫ t in Icc a b, ‖f (t,q)‖ ^ 2
    Integrable g μ ∧ lpNorm f 2 (iSlabVol (Icc a b)) = √(∫ q, g q ∂μ) := by
  dsimp only
  have e : iSlabVol (Icc a b) = (volume.restrict (Icc a b)).prod μ :=
    by rw [μ, Measure.prod_restrict]; rfl
  have hi : Integrable (fun p => ‖f p‖ ^ 2) (iSlabVol (Icc a b)) :=
    (hf.norm.pow _).continuousOn.integrableOn_compact (SlabLaw.compact_half isCompact_Icc)
  rw [e] at hi ⊢
  have : SFinite μ := by unfold μ; infer_instance
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi]
  simpa [Real.sqrt_eq_rpow] using lpNorm_nnreal_eq_integral_norm_rpow
    (p := 2) (μ := (volume.restrict (Icc a b)).prod μ) (by norm_num) hf.aestronglyMeasurable

variable [CompleteSpace E]

private lemma lp_gain {a s t : ℝ} (hs : a ≤ s) (ht : s ≤ t)
    {f f' : ESU → E} (hf : Continuous f) (hc : Continuous f')
    (hd : ∀ x q, HasDerivAt (fun y => f (y,q)) (f' (x,q)) x)
    (hz : ∀ q, 0 ≤ S3.z q → f (a,q) = 0) :
    lpNorm f 2 (iSlabVol (Icc s t)) ≤
      √((t-s) * (t-a)) * lpNorm f' 2 (iSlabVol (Icc a t)) := by
  obtain ⟨h₁, e₁⟩ := lp_split hf s t
  obtain ⟨h₂, e₂⟩ := lp_split hc a t
  rw [e₁, e₂, ← Real.sqrt_mul
    (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hs.trans ht))), ← integral_const_mul]
  have hm : ∀ᵐ q ∂μ, 0 ≤ S3.z q :=
    ae_restrict_mem (measurableSet_le measurable_const (S3.cm_z (k := 0)).continuous.measurable)
  exact Real.sqrt_le_sqrt (integral_mono_ae h₁ (h₂.const_mul _)
    (hm.mono fun q hq => interval_gain hs ht
      (hf.comp (continuous_id.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))
      (fun x => hd x q) (hz q hq)))

def gain (R d : ℝ) := √(d * (R + 1))

lemma gain_nonneg {R d} : 0 ≤ gain R d := Real.sqrt_nonneg _

lemma gain_small (R K : ℝ) {a} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ gain R δ * K ≤ a := by
  have hc : Continuous (fun d => gain R d * K) := by unfold gain; fun_prop
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), gain R d * K ≤ a :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt (Iic_mem_nhds (by simpa [gain])))
  exact (eventually_mem_nhdsWithin.and h).exists

variable [Adapter.SplitAPI]

lemma cost_gain {s t R d : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hR : t ≤ R) (hd : t-s ≤ d)
    {f : ESU → E} (hf : Cm ESU ∞ f) (hz : EqOn f 0 (through 0)) (k) :
    cost k (-1) t f ≤ cost k (-1) s f + gain R d * cost k (-1) t (Ederiv 0 f) := by
  have hs' : -1 ≤ s := by rarith [hs]
  apply (cost_split hf s).trans
  apply add_le_add le_rfl
  apply le_trans (b := √((t-s) * (t - -1)) * cost k (-1) t (Ederiv 0 f))
  · unfold cost dNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun w _ => lp_gain hs' ht (hf.Ederivs w).continuous
      ((hf.Ederiv 0).Ederivs w).continuous ?_ ?_)

    · intro x q
      rw [← Ederiv_time_comm_word w ((hf _).of_le (WithTop.coe_le_coe.mpr le_top))]
      exact hasDerivAt_Ederiv (((hf.Ederivs w) _).of_le (by decide))
    · intro q hq
      have e := through_word hf cm_const hz w
      exact (e (show ((-1 : ℝ), q) ∈ through 0 from ⟨show (-1:ℝ) ≤ 0 by norm_num, hq⟩)).trans
        (congrFun (frDs_zero ..) _)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul hd (by rarith [hR])
      (sub_nonneg.mpr (hs'.trans ht)) ((sub_nonneg.mpr ht).trans hd))) cost_nonneg

end

open Adapter RM

variable {y z : Path} {R s t d : ℝ}

lemma bill_gain [SplitAPI] (hs : 0 ≤ s) (ht : s ≤ t) (hR : t ≤ R) (hd : t-s ≤ d)
    (hy : Cm ESU ∞ y) (hz : EqOn y 0 (through 0)) (k) :
    bill k t y ≤ bill k s y + gain R d * bill k t (pathDt y) := by
  apply (add_le_add
    (cost_gain hs ht hR hd (s_cm hy) (fun _ hp => congrArg Prod.fst (hz hp)) (k+1))
    (cost_gain hs ht hR hd (c_cm hy) (fun _ hp => congrArg Prod.snd (hz hp)) k)).trans
  rw [add_add_add_comm, ← mul_add]
  exact le_rfl

lemma bill_of_zero {k} (hz : EqOn y 0 (through t)) : bill k t y = 0 :=
  (bill_congr hz).trans bill_zero

lemma bill_of_eq {k} (e : EqOn y z (through t)) : bill k t (y-z) = 0 :=
  bill_of_zero (fun _ hp => sub_eq_zero.mpr (e hp))

lemma Change.eq_of_low [LocalPWAPI] (ht : 0 ≤ t) (hy : Change t y.s y.c)
    (hz : Change t z.s z.c) (h : bill 3 t (y-z) ≤ 0) : EqOn y z (through t) :=
  fun _ hp => sub_eq_zero.mp (bill_vanish ht (hy.joint_cm.sub hz.joint_cm) h
    (fun _ hm => sub_eq_zero.mpr ((hy.joint_zero hm).trans (hz.joint_zero hm).symm)) hp)

private lemma min_gap {j : ℕ} (hd : 0 ≤ d) (hj : t ≤ (j.succ : ℕ)*d) :
    t - min t (j*d) ≤ d := by
  rw [Nat.cast_succ] at hj
  rw [sub_le_comm]
  exact le_min (sub_le_self _ hd) (by rarith [hj])

private lemma many_steps (hd : 0 < d) (t : ℝ) : ∃ j : ℕ, t ≤ j*d := by
  obtain ⟨j, h⟩ := exists_nat_gt (t/d)
  exact ⟨j, (div_le_iff₀ hd).mp h.le⟩

/-- Induction through fixed time increments. -/
private lemma through_top (ht : 0 ≤ t) (hd : 0 < d) {P : ℝ → Prop}
    (h : P 0) (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → b-a ≤ d → P a → P b) :
    P t := by
  suffices Q : ∀ j : ℕ, ∀ b ∈ Icc 0 t, b ≤ j*d → P b by
    obtain ⟨j, hj⟩ := many_steps hd t
    exact Q j t ⟨ht, le_rfl⟩ hj
  intro j
  induction j with
  | zero =>
    intro b hb hj
    have e : b = 0 := le_antisymm (by simpa using hj) hb.1
    exact e ▸ h
  | succ j ih =>
    intro b hb hj
    have nn : 0 ≤ min b (j*d) := le_min hb.1 (by positivity)

    exact step _ b nn (min_le_left ..) hb.2 (min_gap hd.le hj)
      (ih _ ⟨nn, (min_le_left ..).trans hb.2⟩ (min_le_right ..))

/-! ## Uniqueness -/

section
variable [Primitive] [StagePt] [Kinematics]
variable {f : ESU → Phase} {B : ℝ}

structure TrialStep (R : ℝ) (f : ESU → Phase) (B t : ℝ) (y z : Path) : Prop
    extends Step R f t y z where
  time : t ∈ Ico 0 R
  low : bill 3 t y ≤ B

lemma TrialStep.mono (h : TrialStep R f B t y z) (hs : 0 ≤ s) (ht : s ≤ t) :
    TrialStep R f B s y z :=
  ⟨h.toStep.mono ht, ⟨hs, ht.trans_lt h.time.2⟩,
    (bill_mono h.input.toChange.joint_cm ht).trans h.low⟩

structure Shortcut (R : ℝ) (f : ESU → Phase) (B δ : ℝ) : Prop where
  pos : 0 < δ
  agrees {t y z y' z'} : TrialStep R f B t y z → TrialStep R f B t y' z' →
    EqOn y y' (through t) → EqOn z z' (through t)

  short {s t y z y' z'} : TrialStep R f B t y z → TrialStep R f B t y' z' →
    0 ≤ s → s ≤ t → t-s ≤ δ → EqOn z z' (through s) →
    bill 3 t (z-z') ≤ (1/2) * bill 3 t (y-y')

lemma Shortcut.unique [LocalPWAPI] (hs : Shortcut R f B d)
    (hy : TrialStep R f B t y y) (hz : TrialStep R f B t z z) :
    EqOn y z (through t) := by
  apply through_top hy.time.1 hs.pos (P := fun t => EqOn y z (through t))
    (hy.output.joint_zero.trans hz.output.joint_zero.symm)
  intro a b ha hab hb hd ih
  have hb' := ha.trans hab
  have h₁ := hy.mono hb' hb
  have h₂ := hz.mono hb' hb
  have h := hs.short h₁ h₂ ha hab hd ih
  exact Change.eq_of_low hb' h₁.output h₂.output (by rarith [h])

section
variable [ChangeAPI] [RawAPI] [SplitAPI] [Recovery] [LocalPWAPI]

lemma shortcut (bg : Ambient) (src : Source R f) (B : ℝ) : ∃ δ, Shortcut R f B δ := by
  obtain ⟨C, _, c⟩ := difference bg src B
  obtain ⟨δ, hδ, small⟩ := gain_small R C (by norm_num : (0:ℝ) < 1/2)
  have h {s t y z y' z' d} (hy : TrialStep R f B t y z) (hy' : TrialStep R f B t y' z')
      (hs : 0 ≤ s) (ht : s ≤ t) (hd : t-s ≤ d) (e : EqOn z z' (through s)) :
      bill 3 t (z-z') ≤ (gain R d * C) * bill 3 t (y-y') := by
    have w := bill_gain hs ht hy.time.2.le hd
      (show Cm ESU ∞ (z-z') from hy.output.joint_cm.sub hy'.output.joint_cm)
      (fun _ hp => sub_eq_zero.mpr (e (through_mono hs hp))) 3
    rw [bill_of_eq e, zero_add] at w
    rw [mul_assoc]
    exact w.trans (mul_le_mul_of_nonneg_left
      (c hy.time hy.toStep hy'.toStep hy.low hy'.low) gain_nonneg)
  refine ⟨δ, hδ, ?_, fun hy hy' hs ht hd e => (h hy hy' hs ht hd e).trans
    (mul_le_mul_of_nonneg_right small bill_nonneg)⟩
  intro t y z y' z' hy hy' e
  have p := h hy hy' le_rfl hy.time.1 le_rfl
    (hy.output.joint_zero.trans hy'.output.joint_zero.symm)
  rw [bill_of_eq e, mul_zero] at p
  exact Change.eq_of_low hy.time.1 hy.output hy'.output p

lemma solution_unique (bg : Ambient) (src : Source R f) (ht : t ∈ Ico 0 R)
    (hy : Solution R f t y.s y.c) (hz : Solution R f t z.s z.c) :
    EqOn y z (through t) := by
  obtain ⟨_, h⟩ := shortcut bg src (max (bill 3 t y) (bill 3 t z))
  exact h.unique ⟨(fixed_iff bg src ht).mpr hy, ht, le_max_left ..⟩
    ⟨(fixed_iff bg src ht).mpr hz, ht, le_max_right ..⟩

end

end

/-! ## High norm bounds

Once the low norm is bounded, we have an invariant region for each higher
norm: a staircase with doubling bounds. This also bounds any fixed point.
-/

def Bound (k : ℕ) (A d t : ℝ) (y : Path) :=
  ∀ j : ℕ, ∀ a ∈ Icc (0:ℝ) t, a ≤ j*d → 1 + bill k a y ≤ A * 2^j

def Tape (A d : ℕ → ℝ) (t : ℝ) (y : Path) :=
  ∀ k : ℕ, Bound k (A k) (d k) t y

namespace Tape
variable {A D : ℕ → ℝ}

lemma of_base (hy : Cm ESU ∞ y) (h : ∀ k, 1 + bill k t y ≤ A k) : Tape A D t y := by
  intro k j a ha _
  have p : 0 ≤ A k := (add_nonneg zero_le_one bill_nonneg).trans (h k)
  exact (add_le_add le_rfl (bill_mono hy ha.2)).trans
    ((h k).trans (le_mul_of_one_le_right p (one_le_pow₀ (by norm_num))))

lemma congr (hy : Tape A D t y) (e : EqOn y z (through t)) : Tape A D t z := by
  intro k j a ha had
  rw [← bill_congr (e.mono (through_mono ha.2))]
  exact hy k j a ha had

lemma dense {X : Type} [TopologicalSpace X] {s : Set X} (hs : Dense s)
    {v : X → Path} (hv : Joint univ v)
    (h : ∀ x ∈ s, Tape A D t (v x)) (x) : Tape A D t (v x) :=
  fun k j a ha had => every hs (isClosed_le
    (continuous_const.add (bill_continuous hv k a)) continuous_const)
    (fun _ hx => h _ hx k j a ha had) x

lemma sup [LocalPWAPI] (hD : ∀ k, 0 < D k) (R : ℝ) (A : ℕ → ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ {t y}, t ∈ Ico 0 R → Cm ESU ∞ y → Tape A D t y →
      DSup k y (panel t) B := by
  obtain ⟨C, hC, c⟩ := bill_sup k
  obtain ⟨j, hj⟩ := many_steps (hD (k+3)) R
  refine ⟨C * (A (k+3) * 2^j), fun ht hy h w hw _ hp => ?_⟩
  refine (c ht.1 hy w hw _ hp).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans ?_) hC)
  exact h (k+3) j _ ⟨ht.1, le_rfl⟩ (ht.2.le.trans hj)

end Tape

section
variable [Primitive] [StagePt] [Kinematics]

private lemma bound_step {A : ℝ} {k : ℕ} {f} {B} (hd : 0 < d) (hA : 1 ≤ A)
    (h : TrialStep R f B t y z)
    (g : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → b-a ≤ d →
      bill k b z ≤ bill k a z + (1/2) * (1 + bill k b y))
    (e : Bound k A d t y ∨ y = z) : Bound k A d t z := by
  intro j
  induction j with
  | zero =>
    intro b hb hj
    have eb : b = 0 := le_antisymm (by simpa using hj) hb.1
    simpa [eb, bill_of_zero h.output.joint_zero] using hA

  | succ j ih =>
    intro b hb hj
    let a := min b (j*d)
    have hab : a ≤ b := min_le_left ..
    have ha : 0 ≤ a := le_min hb.1 (by positivity)
    have u := ih a ⟨ha, hab.trans hb.2⟩ (min_le_right ..)
    have w := g a b ha hab hb.2 (min_gap hd.le hj)
    rw [pow_succ, ← mul_assoc]
    rcases e with e | rfl
    · have v := e _ b hb hj
      rw [pow_succ, ← mul_assoc] at v
      rarith [u,w,v]
    · rarith [u,w]

variable [LocalPWAPI] [ChangeAPI] [RawAPI] [SplitAPI] [Recovery]

lemma tape_rate {X : Type} [TopologicalSpace X] [CompactSpace X]
    (bg : Ambient) {f : X → ESU → Phase}
    (src : ∀ x, Source R (f x)) (hf : Joint (rangeTop (fun _ => R)) f)
    (B : ℝ) {A : ℕ → ℝ} (hA : ∀ k, 1 ≤ A k) :
    ∃ D : ℕ → ℝ, (∀ k, 0 < D k) ∧ ∀ {x t y z},
      TrialStep R (f x) B t y z → (Tape A D t y ∨ y = z) → Tape A D t z := by
  choose C _ c using growth bg src hf B

  choose D hD u using fun k => gain_small R (C k) (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨D, hD, fun h e k => bound_step (hD k) (hA k) h ?_ (e.imp_left (fun v => v k))⟩
  intro a b ha hab hb hd
  have j := h.mono (ha.trans hab) hb
  apply (bill_gain ha hab j.time.2.le hd j.output.joint_cm j.output.joint_zero k).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (c k j.time j.toStep j.low) gain_nonneg).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (u k) (add_nonneg zero_le_one bill_nonneg)

end

/-! ## Short continuation -/

variable {a B : ℝ} {v : Path}

lemma safe_right [Kinematics] [ChangeAPI] [LocalPWAPI]
    (ha : 0 ≤ a) (hv : Cm ESU ∞ v) (hm : Admissible R a v.s) (hB : 0 ≤ B) :
    ∀ᶠ t in 𝓝[>] a, ∀ y : Path, Cm ESU ∞ y → EqOn y v (through a) → bill 3 t y ≤ B →
      Admissible R t y.s := by
  let U := {z : ℝ × CEFE.TAlg | ‖z.2‖ < radius ∧ (step z.2).1 + z.1 < R}
  have ho : IsOpen U :=
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((smooth_step_time.continuous.comp continuous_snd).add continuous_fst)
        continuous_const)
  let K := (fun p => (p.1, v.s p)) '' iSlab (Icc a a)
  have hk : IsCompact K := (SlabLaw.compact_half isCompact_Icc).image
    (continuous_fst.prodMk (s_cm hv).continuous)
  have val (p : ESU) (hp : p ∈ through a) : (p.1, v.s p) ∈ U :=
    ⟨hm.small _ hp, hm.early _ hp⟩
  have hku : K ⊆ U := image_subset_iff.mpr (fun _ hp => val _ ⟨hp.1.2, hp.2⟩)
  obtain ⟨ε, hε, e⟩ := hk.exists_thickening_subset_open ho hku
  obtain ⟨C, hC, c⟩ := cost_sup (E := CEFE.TAlg) 1

  have sm (D : ℝ) : ∀ᶠ t in 𝓝[>] a, D * (t-a) < ε :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  filter_upwards [sm 1, sm (C*B)] with t h₁ h₂ y hy he hlow
  have ey : EqOn y.s v.s (through a) := fun _ hp => congrArg Prod.fst (he hp)
  suffices w : ∀ p ∈ through t, (p.1, y.s p) ∈ U from
    ⟨fun _ hp => (w _ hp).1, fun _ hp => (w _ hp).2⟩
  rintro ⟨r,q⟩ hp
  have ht : r ≤ t := hp.1
  rcases le_total r a with hr | hr
  · rw [ey ⟨hr, hp.2⟩]
    exact val _ ⟨hr, hp.2⟩
  refine e (Metric.mem_thickening_iff.mpr
    ⟨_, ⟨(a,q), ⟨⟨le_rfl, le_rfl⟩, hp.2⟩, rfl⟩, ?_⟩)
  dsimp only
  rw [← ey (show (a,q) ∈ through a from ⟨le_refl a, hp.2⟩)]
  refine max_lt (show dist r a < ε from ?_) (show dist (y.s (r,q)) (y.s (a,q)) < ε from ?_)
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr)]
    rarith [h₁, ht]

  · rw [dist_eq_norm]
    apply lt_of_le_of_lt (b := C * B * ‖r-a‖)
    · refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => y.s (s,q)) (f' := fun s => Ederiv 0 y.s (s,q))
        (fun s _ => (hasDerivAt_Ederiv ((s_cm hy _).of_le (by decide))).hasDerivWithinAt)
        ?_ (convex_Icc a t) ⟨le_rfl, hr.trans ht⟩ ⟨hr, ht⟩
      exact fun s hs => (c (show -1 + 1/4 ≤ t by rarith [ha,hr,ht])
        (s_cm hy) [0] le_rfl (s,q) ⟨⟨le_trans (by rarith [ha]) hs.1, hs.2⟩, hp.2⟩).trans
        (mul_le_mul_of_nonneg_left (s_le_bill.trans hlow) hC)
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr hr)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by rarith [ht])
        (mul_nonneg hC hB)) h₂

section
variable [HalfTheory] [LocalPWAPI]

/-- Compactness via the high norm staircase bounds. -/
lemma atlas_path {X : Type} [TopologicalSpace X] [CompactSpace X]
    (τ : X → ℝ) (P : X → Path → Prop)
    {D} (hD : ∀ k, 0 < D k) (A : ℕ → ℝ) (R : ℝ)
    (h : ∀ {x y}, P x y → τ x ∈ Ico 0 R ∧ Change (τ x) y.s y.c ∧ Tape A D (τ x) y)
    (hc : ∀ {x y z}, P x y → Cm ESU ∞ z → EqOn y z (through (τ x)) → P x z)
    (hp : Persists P) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (x : Y → X) (w : Y → Path), Atlas τ P x w := by
  apply getAtlas τ P (b := 0) cm_const _ hc hp
  · intro k
    obtain ⟨C, c⟩ := Tape.sup hD R A k
    refine ⟨C, fun x y p => ?_⟩
    rw [sub_zero]
    obtain ⟨ht, hy, ta⟩ := h p
    exact c ht hy.joint_cm ta
  · intro x y p
    obtain ⟨ht, hy, _⟩ := h p
    exact ⟨ht.1, hy.joint_cm, hy.joint_zero⟩
end

/-- Invariant set on a short continuation. `a` is previous time, `v` a
fixed smooth extension of a solution there. -/
structure Pool (a : ℝ) (v : Path) (B : ℝ) (A D : ℕ → ℝ) (t : ℝ) (y : Path) : Prop
    extends Change t y.s y.c where
  agrees : EqOn y v (through a)
  low : bill 3 t y ≤ B
  tape : Tape A D t y

variable {A D : ℕ → ℝ}

lemma pool_atlas [HalfTheory] [LocalPWAPI] [EdgeAPI] [StabilizerAPI]
    (hv : Cm ESU ∞ v) (hat : a ≤ t) (ht : t ∈ Ico 0 R)
    (B : ℝ) (A : ℕ → ℝ) (hD : ∀ k, 0 < D k) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (w : Y → Path),
      Joint univ w ∧ (∀ q, Pool a v B A D t (w q)) ∧
        ∀ y, Pool a v B A D t y → ∃ q, EqOn y (w q) (through t) := by
  have m : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (x : Y → Unit) (w : Y → Path),
      Atlas (fun _ => t) (fun _ => Pool a v B A D t) x w := by
    apply atlas_path _ _ hD A R (fun p => ⟨ht, p.toChange, p.tape⟩)
    · exact fun p cz e => ⟨Change.congr ht.1 p.toChange cz e,
        (e.mono (through_mono hat)).symm.trans p.agrees, (bill_congr e).ge.trans p.low,
        p.tape.congr e⟩
    · intro Z _ _ _ w _ hw s hs h z
      refine ⟨Change.dense continuous_const (fun _ => ht.1) hs (hw.mono (subset_univ _))
        (fun _ hz => (h _ hz).toChange) z, ?_, ?_, ?_⟩
      · exact every_before hs (hw.value.mono (subset_univ _))
          (hv.continuous.comp continuous_snd).continuousOn (fun _ hz => (h _ hz).agrees) z
      · exact every hs (isClosed_le (bill_continuous hw 3 t) continuous_const)
          (fun _ hz => (h _ hz).low) z
      · exact Tape.dense hs hw (fun _ hz => (h _ hz).tape) z
  obtain ⟨Y, _, _, _, w, h⟩ := m
  exact ⟨Y, inferInstance, inferInstance, w, h.joint, h.valid,
    fun _ hy => (h.represents (a := ()) hy).imp fun _ => And.right⟩

private lemma compact_fixed {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (d : X → X → ℝ) (F : X → X)
    (hc : ∀ x, Continuous (d x)) (hz : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hf : ∀ x y, d (F x) (F y) ≤ (1/2) * d x y) :
    ∃ x, d x (F x) ≤ 0 := by
  have le (x y) : d y (F y) - d x (F x) ≤ 3 / 2 * d x y := by
    rarith [ht y x (F y), ht x (F x) (F y), hs x y, hf x y]
  have c : Continuous (fun x => d x (F x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun y => 3 / 2 * d x y)
    · intro y
      exact abs_sub_le_iff.mpr ⟨le x y, hs y x ▸ le y x⟩
    · simpa [hz] using ((hc x).const_mul (3/2)).tendsto x
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuousOn
  have h : d x (F x) ≤ d (F x) (F (F x)) := hx (mem_univ _)
  exact ⟨x, by rarith [h, hf x (F x)]⟩

section
variable [Primitive] [StagePt] [Kinematics] [ChangeAPI] [RawAPI] [SplitAPI] [Recovery]
  [LocalPWAPI] [HalfTheory] [EdgeAPI] [StabilizerAPI]
variable {f : ESU → Phase}

lemma pool_solution (bg : Ambient) (src : Source R f)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ∈ Ico 0 R)
    (hs : Shortcut R f B d) (hd : t-a ≤ d)
    (hD : ∀ k, 0 < D k) (hv : Pool a v B A D t v)
    (step : ∀ y, Pool a v B A D t y →
      ∃ z, Step R f t y z ∧ Pool a v B A D t z) :
    ∃ y : Path, Solution R f t y.s y.c := by
  obtain ⟨X, _, _, w, jw, hw, rep⟩ := pool_atlas hv.toChange.joint_cm hat ht B A hD
  have : Nonempty X := (rep v hv).nonempty
  choose z s h using fun x => step (w x) (hw x)
  choose F e using fun x => rep (z x) (h x)
  let p (x y) := bill 3 t (w x - w y)
  have tr (x) : TrialStep R f B t (w x) (z x) := ⟨s x, ht, (hw x).low⟩
  have c (x y) : p (F x) (F y) ≤ (1/2) * p x y :=
    (bill_congr (fun _ hm => congrArg₂ (· - ·) (e x hm) (e y hm))).ge.trans
      (hs.short (tr x) (tr y) ha hat hd ((h x).agrees.trans (h y).agrees.symm))

  obtain ⟨x, hx⟩ := compact_fixed p F
    (fun x => bill_continuous ((Along.fixed (jw.cm x)).sub jw) 3 t)
    (fun _ => bill_of_eq (eqOn_refl _ _)) (fun _ _ => bill_symm)
    (fun _ _ _ => bill_triangle (jw.cm _) (jw.cm _) (jw.cm _)) c
  exact ⟨w x, (s x).at_limit bg src ht
    ((Change.eq_of_low ht.1 (hw x).toChange (hw (F x)).toChange hx).trans (e x).symm)⟩

private lemma right_aux (bg : Ambient) (src : Source R f)
    (ha : a ∈ Ico 0 R) (hv : Solution R f a v.s v.c) (ext : Change R v.s v.c) :
    ∀ᶠ t in 𝓝[>] a, ∃ y : Path, Solution R f t y.s y.c := by
  let A k := 1 + bill k R v
  let B := A 3
  have b : bill 3 R v ≤ B := le_add_of_nonneg_left zero_le_one
  obtain ⟨d, hs⟩ := shortcut bg src B
  have j : Joint (rangeTop (fun _ : Unit => R)) (fun _ => f) := Along.fixed src.smooth
  obtain ⟨D, hD, tape⟩ := tape_rate bg (fun _ => src) j B (A := A)
    (fun _ => le_add_of_nonneg_right bill_nonneg)
  obtain ⟨C, hC, growth⟩ := growth bg (fun _ => src) j B 3
  obtain ⟨δ, hδ, small⟩ := gain_small R (C * (1+B)) zero_lt_one
  have m := safe_right ha.1 ext.joint_cm hv.toAdmissible (bill_nonneg.trans b)
  have short {u : ℝ} (hu : 0 < u) : ∀ᶠ t in 𝓝[>] a, t-a ≤ u :=
    mem_nhdsWithin_of_mem_nhds
      ((continuous_id.sub continuous_const).continuousAt (Iic_mem_nhds (by simpa)))
  filter_upwards [m, Ioo_mem_nhdsGT ha.2, short hs.pos, short hδ] with t safe h hd hd'

  have ht : t ∈ Ico 0 R := ⟨ha.1.trans h.1.le, h.2⟩
  have pv : Pool a v B A D t v :=
    ⟨ext.mono h.2.le, eqOn_refl _ _, (bill_mono ext.joint_cm h.2.le).trans b,
      Tape.of_base ext.joint_cm (fun _ => add_le_add le_rfl (bill_mono ext.joint_cm h.2.le))⟩
  apply pool_solution bg src ha.1 h.1.le ht hs hd hD pv
  intro y p
  obtain ⟨z, hz⟩ := Case.exists_step (y := y)
    ⟨bg, src, ht, p.toChange, safe _ p.toChange.joint_cm p.agrees p.low⟩
  have trial : TrialStep R f B t y z := ⟨hz, ht, p.low⟩
  have e : EqOn z v (through a) :=
    hs.agrees (trial.mono ha.1 h.1.le)
      ⟨(fixed_iff bg src ha).mpr hv, ha, (bill_mono ext.joint_cm ha.2.le).trans b⟩ p.agrees
  refine ⟨z, hz, hz.output, e, ?_, tape (x := ()) trial (.inl p.tape)⟩
  apply (bill_gain ha.1 h.1.le h.2.le hd' hz.output.joint_cm hz.output.joint_zero 3).trans
  rw [bill_congr e, add_comm]
  apply add_le_add _ (bill_mono ext.joint_cm ha.2.le)
  apply le_trans _ small
  exact mul_le_mul_of_nonneg_left
    ((growth (x := ()) ht hz p.low).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl p.low) hC)) gain_nonneg

lemma right_solution (bg : Ambient) (src : Source R f)
    (ha : a ∈ Ico 0 R) (hy : Solution R f a y.s y.c) :
    ∀ᶠ t in 𝓝[>] a, ∃ z : Path, Solution R f t z.s z.c := by
  let v := pair (timeExt a y.s) (timeExt a y.c)
  have cv : Change R v.s v.c := hy.toChange.timeExt ha.1 R
  have e : EqOn v y (through a) :=
    fun _ hp => Prod.ext (timeExt_le hp.1) (timeExt_le hp.1)
  exact right_aux bg src ha (Solution.congr bg src.smooth ha.1 hy cv.joint_cm e.symm) cv

/-! ## Compactness, completion and continuous dependence -/

def Controlled (R ε B : ℝ) (f : ESU → Phase) (t : ℝ) (y : Path) :=
  Solution R f t y.s y.c ∧ Regular R t y.s y.c ε B

variable {ε : ℝ} {X : Type} [TopologicalSpace X]

lemma solution_atlas [CompactSpace X] (bg : Ambient) {f : X → ESU → Phase}
    (src : ∀ x, Source R (f x)) (hf : Joint (rangeTop (fun _ => R)) f)
    {τ : X → ℝ} (ht : Continuous τ) (hR : ∀ x, τ x ∈ Ico 0 R) (he : 0 < ε) (B : ℝ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (x : Y → X) (w : Y → Path),
      Atlas τ (fun u => Controlled R ε B (f u) (τ u)) x w := by
  obtain ⟨L, l⟩ : ∃ L, ∀ x y, Controlled R ε B (f x) (τ x) y → bill 3 (τ x) y ≤ L := by
    refine ⟨_, fun x y h => add_le_add
      (cost_of_sup (le_max_right B 0) (hR x).2.le ?_)
      (cost_of_sup (le_max_right B 0) (hR x).2.le ?_)⟩
    · exact fun u hu _ hp => (h.2.low u (by omega) _ ⟨hp.1.2, hp.2⟩).1.trans (le_max_left ..)
    · exact fun u hu _ hp => (h.2.low u (by omega) _ ⟨hp.1.2, hp.2⟩).2.trans (le_max_left ..)

  obtain ⟨D, hD, tape⟩ := tape_rate bg src hf L (A := fun _ => 1) (fun _ => le_rfl)
  apply atlas_path _ _ hD (fun _ => 1) R
  · intro x y h
    exact ⟨hR _, h.1.toChange, tape
      ⟨(fixed_iff bg (src x) (hR x)).mpr h.1, hR x, l _ _ h⟩ (.inr rfl)⟩
  · intro x y z h cz e
    exact ⟨Solution.congr bg (src x).smooth (hR x).1 h.1 cz e,
      h.2.congr h.1.toChange.joint_cm cz e⟩
  · intro Z _ _ x w hx hw s hs h
    have hj := ht.comp hx
    have hv : Joint (rangeTop (τ ∘ x)) w := hw.mono (subset_univ _)
    have c := Change.dense hj (fun _ => (hR _).1) hs hv (fun _ hz => (h _ hz).1.toChange)
    have r := Regular.dense hj hs hv (fun _ hz => (h _ hz).2)
    have g := Along.gauging_joint hv (hf.pull hx (fun _ hp => hp))
      (fun z => ⟨c z, (r z).admissible he⟩)
    exact fun z => ⟨⟨c z, (r z).admissible he,
      gauged_dense bg.smooth hj hs g (fun _ hz => (h _ hz).1.gauged) z⟩, r z⟩

lemma complete_solution (bg : Ambient) (src : Source R f)
    (ht : t < R) (ha : a ∈ Icc 0 t) (hi : ∃ y : Path, Solution R f a y.s y.c)
    (he : 0 < ε)
    (hb : ∀ s ∈ Icc a t, ∀ y : Path, Solution R f s y.s y.c → Regular R s y.s y.c ε B) :
    ∃ y : Path, Solution R f t y.s y.c := by
  have ht' (s : Icc a t) : (s : ℝ) ∈ Ico 0 R :=
    ⟨ha.1.trans s.2.1, s.2.2.trans_lt ht⟩
  obtain ⟨Y, _, _, x, w, m⟩ := solution_atlas bg (fun _ => src)
    (Along.fixed src.smooth) continuous_subtype_val ht' he B
  have rep (s : Icc a t) {y : Path} (h : Solution R f s y.s y.c) : s ∈ range x :=
    (m.represents (a := s) ⟨h, hb s s.2 y h⟩).imp (fun _ => And.left)
  have : Nonempty Y := by
    obtain ⟨_, h⟩ := hi
    obtain ⟨p, _⟩ := rep ⟨a, le_rfl, ha.2⟩ h
    exact ⟨p⟩
  obtain ⟨p, _, pmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_subtype_val.comp m.base).continuousOn
  have hp := (m.valid p).1
  rcases (x p).2.2.eq_or_lt with e | e
  · exact ⟨w p, (show (x p : ℝ) = t from e) ▸ hp⟩

  obtain ⟨s, hs, y, hy⟩ :=
    ((right_solution bg src (ht' (x p)) hp).and (Ioo_mem_nhdsGT e)).mp
      (Eventually.of_forall fun _ => And.symm) |>.exists
  obtain ⟨z, hz⟩ := rep ⟨s, (x p).2.1.trans hs.1.le, hs.2.le⟩ hy
  have : s ≤ x p := (congrArg Subtype.val hz).ge.trans (pmax (mem_univ z))
  exact (hs.1.not_ge this).elim

lemma solution_family [CompactSpace X] [T2Space X] (bg : Ambient)
    {f : X → ESU → Phase} (src : ∀ x, Source R (f x)) (hf : Joint (rangeTop (fun _ => R)) f)
    (ht : t ∈ Ico 0 R) (he : 0 < ε)
    {v : X → Path} (hv : ∀ x, Controlled R ε B (f x) t (v x)) :
    Joint (rangeTop (fun _ => t)) v := by
  have cv (x) := (hv x).1.toChange.joint_cm
  refine ⟨cv, fun u _ => ?_⟩
  obtain ⟨Y, _, _, x, w, m⟩ := solution_atlas bg src hf continuous_const (fun _ => ht) he B
  refine descend m.base (fun _ _ => (m.represents (hv _)).imp (fun _ => And.left)) ?_
  have hw : Joint (rangeTop (fun _ => t)) w := m.joint.mono (subset_univ _)
  exact (hw.congr (fun _ => cv _) (fun p =>
    solution_unique bg (src (x p)) ht (m.valid p).1 (hv _).1)).word u

end

lemma joins_of_joint {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → ESU → E} {K : Set X} [CompactSpace K]
    (h : Joint (rangeTop (fun _ => t)) (fun x : K => f x)) : Joins K t f :=
  fun w => descend (Y := K) continuous_subtype_val (fun _ hp => ⟨⟨_, hp.1⟩, rfl⟩)
    ((h.word w).mono (fun _ hp => hp.2))

theorem picard [Primitive] [Kinematics] [ChangeAPI] [RawAPI] [SplitAPI] [Recovery]
    [LocalPWAPI] [HalfTheory] [EdgeAPI] [StabilizerAPI] : Picard where
  initial := by
    intro _ bg _ _ h _ ht
    exact initial bg h ht
  mono := by
    intro _ _ _ _ _ _ hz _ hs
    exact hz.mono hs
  book := by
    intro _ bg _ _ src _ σ c ht hz _ ha
    simpa only [pair_s, pair_c] using
      Case.book (y := pair σ c) ⟨bg, src, ht, hz.toChange, hz.toAdmissible⟩ ha
  uniq := by
    intro _ bg _ _ src _ σ c σ' c' ht hz hz'
    have e := solution_unique bg src ht (y := pair σ c) (z := pair σ' c') hz hz'
    exact ⟨fun _ hp => congrArg Prod.fst (e hp), fun _ hp => congrArg Prod.snd (e hp)⟩
  extend := by
    intro _ bg _ _ src _ σ c ht hz
    obtain ⟨s, ⟨_, h⟩, hs⟩ :=
      ((right_solution bg src ht (y := pair σ c) hz).and (Ioo_mem_nhdsGT ht.2)).exists
    exact ⟨_, hs, _, _, h⟩
  complete := by
    intro _ bg _ _ src _ _ ht ha hi _ _ he hb
    obtain ⟨σ, c, h⟩ := hi
    obtain ⟨_, hs⟩ := complete_solution bg src ht ha ⟨pair σ c, h⟩ he
      (fun _ ht _ => hb _ ht _ _)
    exact ⟨_, _, hs⟩
  family := by
    intro _ bg X _ _ K hK R f src j t ht σ c s ε B he b
    have := isCompact_iff_compactSpace.mp hK
    have h (x : K) := src _ x.2
    have jf : Joint (rangeTop (fun _ => R)) (fun x : K => f x) :=
      ⟨fun x => (h x).smooth, fun u _ => (j u).comp'
        (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
        (fun p hp => ⟨p.1.2, hp⟩)⟩
    have jy := solution_family bg h jf ht he (v := fun x => pair (σ x) (c x))
      (fun x => ⟨s _ x.2, b _ x.2⟩)
    have g := Along.gauging_joint jy jf
      (fun x => ⟨(s _ x.2).toChange, (s _ x.2).toAdmissible⟩)
    simp only [pair_s, pair_c] at g
    exact ⟨joins_of_joint jy.fst, joins_of_joint jy.snd, joins_of_joint g⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Map.picard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
