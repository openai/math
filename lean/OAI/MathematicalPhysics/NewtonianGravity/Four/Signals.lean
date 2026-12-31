module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Both
import OAI.MathematicalPhysics.NewtonianGravity.Four.Windows
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler.Commands
import OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler.Quota
import OAI.MathematicalPhysics.NewtonianGravity.Input
import OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribed
import OAI.MathematicalPhysics.NewtonianGravity.Four.Machines
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import Mathlib.Analysis.PSeries
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits

/-!
# Signals

Main theorems:

* `signedSignals`: for the varying-Z case including the lab; past *and* future readings.
* `signals`: for every level; readings on one side.

Assume the Paper I result `One.Miss.Bilateral`. See also `Scheduler` for the
implementation of our computations as stop commands.

# Part I: shared signals for past and future

Paper IV, the construction for varying conserved input. Partition an auxiliary unit
interval according to a computable stream of requests for words. Each request can be
tested for by open interval membership; flags from the scheduler allow stopping for the
desired words. The future stop is requested with full quota. Thus even for a very short interval,
the absolute loss bound (on each joint, *before* integration) suffices.

`signedSignals` deduces `SignedSignals` assuming the Paper I `Bilateral` interface. It handles both
ends, normality, and multiple readings, on all varying-Z levels. We assign the auxiliary
interval without knowing signs or times of readings.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Set Filter Decoder OAI.MathematicalPhysics.NewtonianGravity.One One.Miss Scheduler
open scoped ENNReal

variable {N d : ℕ} {m : Mass (Fin N)}

namespace Triggers

/-! ## A robust stop instruction

Interpret the scheduler's flags. On the future side jump the quota to
one at the first flag; on the past side request stopping directly.
-/

variable (τ : Tempo) (trigger : ℝ → ℕ → Prop)

open Classical in
def quota (z : ℝ) (n k : ℕ) : ℝ :=
  if ∃ j < k, trigger z (n + j) then 1 else 0

open Classical in
def back (z : ℝ) (n k : ℕ) : Bool :=
  decide (trigger z (n + k))

lemma back_nc {G : Set ℝ} (h : Robust m G trigger) :
    RobustPast m G (back trigger) := by
  classical
  intro α C z n k hs hn hk
  exact (h hs (j := fun a => n a + k a)
    ⟨hn.runs.add hk.runs, hn.poly.add hk.poly⟩).decide

open NC in
lemma trigger_nc {G : Set ℝ} (h : Robust m G trigger) :
    RobustCut m G (quota trigger) := by
  classical
  intro α C z n k hs hn hk
  refine ⟨_, ?_, Eventually.of_forall (fun a => by
    rw [sub_self, abs_zero]; positivity)⟩
  unfold quota
  refine RunsQ.ite (hk.runs.exists_lt hk.poly ?_) RunsQ.one RunsQ.zero
  intro β D p e j hj hm
  have s : Slot D (fun a => n (p a) + j a) :=
    ⟨(hn.runs.lift e).add hj, (e.poly hn.poly).add
      ((e.poly hk.poly).mono (hm.mono fun _ => Nat.le_of_lt))⟩
  exact h (hs.lift e) s

lemma is_quota (z : ℝ) (n : ℕ) : Quota (quota trigger z n) where
  mono := by
    intro a b hab
    unfold quota
    split
    · next h =>
        obtain ⟨j, hj, t⟩ := h
        rw [ite_eq_left ⟨j, hj.trans_le hab, t⟩]
    · split
      · exact zero_le_one
      · exact le_rfl
  le_one _ := by unfold quota; split <;> norm_num
  zero := by simp [quota]

lemma first_stop {z : ℝ} (hp : ∃ᶠ j in atTop, trigger z j) (n : ℕ) :
    ∃ k, trigger z (n+k) ∧ request (quota trigger z n) {k} = 1 ∧
      back trigger z n k = true ∧ ∀ i < k, back trigger z n i = false := by
  classical
  have hex : ∃ k, trigger z (n+k) := by
    obtain ⟨slot, hn, h⟩ := frequently_atTop.mp hp n
    exact ⟨slot - n, by rwa [Nat.add_sub_of_le hn]⟩
  have hk := Nat.find_spec hex
  refine ⟨Nat.find hex, hk, ?_, decide_eq_true hk,
    fun _ h => decide_eq_false (Nat.find_min hex h)⟩
  rw [request, Finset.sum_singleton, quota, ite_eq_left ⟨_, Nat.lt_succ_self _, hk⟩,
    quota, ite_eq_right (fun ⟨_, hj, h⟩ => Nat.find_min hex hj h), sub_zero]

/-! ## Assign intervals and the quota schedule -/

structure Plan (m : Mass (Fin N)) (τ : Tempo) (word : ℕ → ℕ × ℕ) (p : ℕ → ℝ) where
  good : Set ℝ
  subset : good ⊆ Icc 0 1
  piece : ℕ → Set ℝ
  sub (s) : piece s ⊆ good
  disjoint : Pairwise (Function.onFun Disjoint piece)
  meas (s) : MeasurableSet (piece s)
  vol (s) : p s / 2 ≤ volume.real (piece s)
  q : ℝ → ℕ → ℕ → ℝ
  quota (z n) : Quota (q z n)
  robust : RobustCut m good q
  stop (s) (z) (hz : z ∈ piece s) (n) :
    ∃ k, request (q z n) {k} = 1 ∧ s < τ.band (n + k) ∧ τ.label (n + k) = (word s).2
  back : ℝ → ℕ → ℕ → Bool
  robustPast : RobustPast m good back
  past (s) (z) (hz : z ∈ piece s) (n) :
    ∃ k, back z n k = true ∧ (∀ i < k, back z n i = false) ∧
      s < τ.band (n + k) ∧ τ.label (n + k) = (word s).1

lemma plan (hm : Setup m d)
    {word : ℕ → ℕ × ℕ} {p : ℕ → ℝ} (hw : Comp (massOracle m) word)
    (hp : Comp (massOracle m) p) (hn : ∀ s, 0 ≤ p s)
    (hs : ∃ r ≤ 1, HasSum p r) : Nonempty (Plan m τ word p) := by
  classical
  -- Lay out one interval for each request, in order.
  let a s := ∑ r ∈ Finset.range s, p r
  have : Comp (massOracle m) a := by unfold a; effective
  have gap s : a (s + 1) - a s = p s := by
    unfold a; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have mono : Monotone a := monotone_nat_of_le_succ fun s =>
    sub_nonneg.mp (by rw [gap]; exact hn s)
  let interval s := Ioo (a s) (a (s + 1))
  have unique {x s r} (hs : x ∈ interval s) (hr : x ∈ interval r) : s = r := by
    rcases lt_trichotomy s r with h | h | h
    · exact ((hs.2.trans_le (mono h)).not_gt hr.1).elim
    · exact h
    · exact ((hr.2.trans_le (mono h)).not_gt hs.1).elim
  have sub s : interval s ⊆ Ioo 0 1 := by
    obtain ⟨_, hu, hs⟩ := hs
    exact Ioo_subset_Ioo (Finset.sum_nonneg (fun i _ => hn i))
      ((sum_le_hasSum _ (fun i _ => hn i) hs).trans hu)
  obtain ⟨G, hg, aux, hr, schedule⟩ := Scheduler.schedule hm
  let piece s := G ∩ aux ⁻¹' interval s
  -- Request the tag for a word stream whenever in its assigned interval.
  have play (w : ℕ → ℕ) (cw : Comp (massOracle m) w) :
      ∃ flag : ℝ → ℕ → Prop, Robust m G flag ∧ ∀ s z, z ∈ piece s →
        (∃ᶠ j in atTop, flag z j) ∧
          (∀ j, flag z j → s < τ.band j ∧ τ.label j = w s) := by
    obtain ⟨flag, run, ok⟩ := schedule τ
      (fun x t => ∃ s, x ∈ interval s ∧ t = Nat.pair (w s) s)
      (by change Comp _ (fun x t => ∃ s, (_ < _ ∧ _ < _) ∧ _); effective)
    refine ⟨flag, run, fun s z hz => ⟨(ok z hz.1).2 ⟨_, s, hz.2, rfl⟩, fun j h => ?_⟩⟩
    obtain ⟨hb, i, hi, ht⟩ := (ok z hz.1).1 j h
    rw [unique hz.2 hi]
    exact (Decoder.of_tag hb ht).symm

  obtain ⟨past, rp, hp⟩ := play (fun s => (word s).1) (by effective)
  obtain ⟨future, rf, hf⟩ := play (fun s => (word s).2) (by effective)
  refine ⟨{
    good := G
    subset := hg
    piece := piece
    sub := fun _ => inter_subset_left
    disjoint := fun _ _ h => disjoint_left.mpr fun _ h₁ h₂ => h (unique h₁.2 h₂.2)
    meas := fun s => (hr _ _ (sub s)).1
    vol := fun s => (gap s) ▸ (hr _ _ (sub s)).2
    q := quota future
    quota := is_quota future
    robust := trigger_nc _ rf
    stop := ?_
    back := back past
    robustPast := back_nc _ rp
    past := ?_
  }⟩
  · intro s z hz n
    obtain ⟨k, hk, hr, -⟩ := first_stop _ (hf s z hz).1 n
    exact ⟨k, hr, (hf s z hz).2 _ hk⟩
  · intro s z hz n
    obtain ⟨k, hk, -, hb, hpast⟩ := first_stop _ (hp s z hz).1 n
    exact ⟨k, hb, hpast, (hp s z hz).2 _ hk⟩

end Triggers

/-! ## Simultaneous signals in both directions -/

open Triggers
open scoped RealInnerProductSpace

variable {r : ℕ}

open Topology in
lemma exists_watch_bounds {time : Fin r → ℝ} {dir : Fin r → V d}
    (ht : ∀ k, time k ≠ 0) (hd : ∀ k, dir k ≠ 0) :
    ∃ a A : ℚ, (0 : ℝ) < a ∧ (a : ℝ) ≤ A ∧
      ∀ i, |time i| ∈ Ioo (a : ℝ) A ∧ ‖dir i‖ ∈ Ioo (a : ℝ) A := by
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, a < |time i| ∧ a < ‖dir i‖ :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (abs_pos.mpr (ht i))).and (gt_mem_nhds (norm_pos_iff.mpr (hd i))))
  obtain ⟨x, low, hx⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show 0 < x from hx)
  obtain ⟨b, hb⟩ := Finite.exists_le fun i => max |time i| ‖dir i‖
  obtain ⟨A, hA⟩ := exists_rat_gt (max b x)
  refine ⟨a, A, ha, hax.le.trans ((le_max_right ..).trans hA.le), fun i => ?_⟩
  obtain ⟨ht, hd⟩ := max_lt_iff.mp ((hb i).trans_lt ((le_max_left ..).trans_lt hA))
  exact ⟨⟨hax.trans (low i).1, ht⟩, hax.trans (low i).2, hd⟩

variable (time : Fin r → ℝ) (dir : Fin r → V d)

lemma measurable_bothSignalEvent (s w) :
    MeasurableSet (bothSignalEvent m time dir s w) := by
  simp only [bothSignalEvent, ofPred_and, ofPred_exists, ofPred_forall]
  refine measurableSet_normalEnds.inter
    (.iInter fun k => .iUnion fun j => .inter (.const _) (.inter (.const _) (.iInter fun i => ?_)))
  have h : Measurable (fun q : Config (Fin N) d => ⟪dir k, q i⟫) :=
    (continuous_const.inner (continuous_apply i)).measurable
  have hb := (isOpen_openBand j).measurableSet
  have hf := (m.vf d).measurable_flow_const (time k)
  exact .inter (hb.preimage (h.comp hf.fst)) (hb.preimage (h.comp hf.snd))

/-- Band membership from upper block norm and lower projection; robust to bounded
Galilean shifts. -/
lemma Tempo.Fits.eventually_reads {τ : Tempo} {b : ℚ} (hf : τ.Fits b)
    (e : V d) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ k, τ.band (n + k) ≠ 0 → ∀ q w : V d,
      ‖q‖ ≤ C * speed b n k → speed b n k / C ≤ |⟪e, q⟫| → ‖w‖ ≤ D →
      ⟪e, q + w⟫ ∈ openBand (τ.band (n + k)) := by
  have hC' : C ≤ (1 + ‖e‖) * C := le_mul_of_one_le_left hC.le
    (le_add_of_nonneg_right (norm_nonneg _))
  have hev := hf.eventually (hC.trans_le hC') (mul_nonneg (norm_nonneg e) hD)
  filter_upwards [eventually_forall_ge_atTop.mpr hev] with n hn
  intro k hk q w hu hl hw
  specialize hn (n + k) (Nat.le_add_right ..) hk ⟪e, q⟫
  rw [Nat.cast_add] at hn
  apply hn
  · have hv : 0 ≤ speed b n k := Real.rpow_nonneg zero_le_two _
    refine ⟨(div_le_div_of_nonneg_left hv hC hC').trans hl, ?_⟩
    rw [mul_assoc]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul
      (le_add_of_nonneg_left zero_le_one) hu (norm_nonneg _) (by positivity))
  · rw [inner_add_right, add_sub_cancel_left]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

/-- Both sets of words can be produced, one on each side, on sets of launch probability
at least proportional to requested masses. The stream of triples (past word, future word, mass)
is to be computable in the mass oracle; the launch law and times need not be.
-/
public theorem signedSignals (miss : Bilateral) : SignedSignals := by
  intro N d r m l μ _ hm hn hl hμ time dir ht hd word p hw hp hp' hs
  classical
  rw [hl.volumeOracle_eq] at hw hp
  obtain ⟨a, A, ha, hA, bounds⟩ := exists_watch_bounds ht hd
  obtain ⟨hk, b, hb, emit⟩ := miss m hn hm.dim hm.pos hm.total
  obtain ⟨τ, hf⟩ := Tempo.exists_fits (Rat.cast_pos.mpr hb)
  obtain ⟨P⟩ := plan τ hm hw hp hp' hs
  let S s := bothSignalEvent m time dir s (word s) ∩ input m ⁻¹' P.piece s

  -- Choose the parameters, in particular a single n suffices.
  obtain ⟨D, hD, lift⟩ := hm.input_laws hl hμ
  have hr : RobustCut m (mirror ⁻¹' P.good) (fun z => P.q (mirror z)) :=
    fun {_ _ z _ _} hs => P.robust (z := mirror ∘ z)
      ⟨hs.tendsto, hs.good, hs.mass, hs.invariant.mirror⟩
  have hr' : RobustPast m (mirror ⁻¹' P.good) (fun z => P.back (mirror z)) :=
    fun {_ _ z _ _} hs => P.robustPast (z := mirror ∘ z)
      ⟨hs.tendsto, hs.good, hs.mass, hs.invariant.mirror⟩
  obtain ⟨C, hC, emit⟩ := emit _ _ _ @hr @hr' .future r a A ha hA D
  have hD' k : D ≤ D + ‖time k‖ * D := le_add_of_nonneg_right (by positivity)
  obtain ⟨n, emit, decode, hn⟩ := (emit.and
    ((eventually_all.mpr (fun k => hf.eventually_reads (dir k) hC (hD.le.trans (hD' k)))).and
      (eventually_gt_atTop 1))).exists
  obtain ⟨c, hc, K, hK, hsub, lift⟩ := lift _ (hk n).1 (hk n).2
  let v := (1 - loss n) / budget n
  have hv : 0 < v :=
    div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀
      (Nat.one_lt_cast.mpr hn) (by decide)))) (budget_pos n)

  refine ⟨c * v / 2, (fun s => S s ∩ K), by positivity, ?_, ?_,
    fun _ => inter_subset_left.trans inter_subset_left,
    fun s => ?_, K, hK, hsub, fun _ => inter_subset_right⟩
  · exact fun s => ((measurable_bothSignalEvent ..).inter
      ((P.meas s).preimage (measurable_input ..))).inter hK.measurableSet
  · exact fun _ _ h => disjoint_left.mpr fun _ h₁ h₂ =>
      disjoint_left.mp (P.disjoint h) h₁.1.2 h₂.1.2
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (P.vol s) (mul_nonneg hc.le hv.le)).trans
  suffices h : ENNReal.ofReal c * ENNReal.ofReal v * volume (P.piece s) ≤ μ (S s ∩ K) by
    have := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal hv.le] at this

  -- Apply the comparison with input length. On each joint needed there,
  -- get the required volume from the full quota jump on an active slot.
  apply lift _ (P.meas s) ((P.sub s).trans P.subset)
  intro E J hE hJ hz w hw
  obtain ⟨k, hr, hband, hlabel⟩ := P.stop s _ hz n
  obtain ⟨j, hj, hprev, hband', hlabel'⟩ := P.past s _ hz n
  have h := emit E J (max_le hE hJ) (P.sub _ hz) (P.quota _ _) j hj hprev {k}
    (fun _ i => |time i|) (fun _ => dir)
    (fun _ i => ⟨Ioo_subset_Icc_self (bounds i).1, Ioo_subset_Icc_self (bounds i).2⟩)
  rw [hr] at h
  refine h.trans (measure_mono_ae ((m.ae_mem_locus _).mono ?_))
  rintro x hx ⟨hxK, hxfast⟩
  obtain ⟨_, hks, hfast⟩ := mem_iUnion₂.mp hxfast
  rw [Finset.mem_singleton.mp hks] at hfast
  refine ⟨hxK, ?_, by rwa [mem_preimage, hm.input_galilean hx]⟩
  obtain ⟨hw₁, hw₂⟩ : ‖w.1‖ ≤ D ∧ ‖w.2‖ ≤ D := max_le_iff.mp hw
  refine ⟨fun side => (m.normal_galilean side w x).mpr (hfast.2.1 side), fun a => ?_⟩
  -- Pick the corresponding band according to sign of time.
  let index (side : Side) := if side = .future then k else j
  obtain ⟨side, he, hb, hl⟩ : ∃ side : Side,
      side.time |time a| = time a ∧ s < τ.band (n + index side) ∧
      τ.label (n + index side) = if time a < 0 then (word s).1 else (word s).2 := by
    by_cases ha : time a < 0
    · rw [ite_eq_left ha, abs_of_neg ha]
      exact ⟨.past, neg_neg _, hband', hlabel'⟩
    · rw [ite_eq_right ha, abs_of_nonneg (not_lt.mp ha)]
      exact ⟨.future, rfl, hband, hlabel⟩
  have hy := hfast.2.2.2 side a
  rw [he] at hy
  refine ⟨_, hb, hl, fun i => ?_⟩
  obtain ⟨hq, hv⟩ := hy.2 i
  rw [m.flow_galilean w (show time a ∈ (m.vf d).times x by rw [hfast.1]; trivial)]
  specialize decode a (index side) (Nat.ne_zero_of_lt hb)
  refine ⟨decode _ (w.1 + time a • w.2)
    ((norm_le_pi_norm ..).trans ((le_max_left ..).trans hy.1)) hq ?_,
    decode _ w.2 ((norm_le_pi_norm ..).trans ((le_max_right ..).trans hy.1))
      hv (hw₂.trans (hD' a))⟩
  exact (norm_add_le ..).trans (add_le_add hw₁
    ((norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hw₂ (norm_nonneg _))))

end OAI.MathematicalPhysics.NewtonianGravity.Four

end

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Four

section

open Set Filter Topology Finset

variable {o : Oracle} {u : ℕ → ℝ}

/-- Universal domination for streams of computable outputs with effectively
approximable weights, stated on finite subsets of a fiber. -/
lemma IsUniversalLaw.dominates_fiber {ι : Type} [Rep ι] [Disc ι]
    (hu : IsUniversalLaw o u) {p : ι → ℝ}
    (hp : Comp o (fun i => lower (p i))) (hn : ∀ i, 0 ≤ p i) (hs : Summable p)
    {f : ι → ℕ} (hf : Comp o f) :
    ∃ c : ℝ, 0 < c ∧ ∀ w (F : Finset ι), (∀ i ∈ F, f i = w) → c * ∑ i ∈ F, p i ≤ u w := by
  let g w i := if w = f i then p i else 0
  have gn w i : 0 ≤ g w i := ite_nonneg (hn i) le_rfl
  have s : Summable (fun a : ι × ℕ => g a.2 a.1) := by
    have h i : HasSum (fun w => g w i) (p i) := hasSum_ite_eq _ _
    exact (summable_prod_of_nonneg (fun _ => gn _ _)).mpr
      ⟨fun i => (h i).summable, hs.congr fun i => (h i).tsum_eq.symm⟩
  have c : Comp o (fun w i => lower (g w i)) := by
    simp only [g, apply_ite lower]
    effective
  obtain ⟨a, ha, l, -⟩ := hu.allowance
    (Comp.lower_of_hasSum (fun w => (s.prod_symm.prod_factor w).hasSum) c gn)
    (fun w => tsum_nonneg (gn w)) s.prod_symm.prod
  refine ⟨a, Rat.cast_pos.mpr ha, fun w F h => le_trans ?_ (l w)⟩
  apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr ha.le)
  rw [sum_congr rfl (fun i hi => show p i = g w i from (ite_eq_left (h i hi).symm).symm)]
  exact (s.prod_symm.prod_factor w).sum_le_tsum F (fun i _ => gn w i)

namespace Deficit

/-- Pay even four times the deficits for a single output from its universal
weight, by universal domination applied to all indices and slots at once. -/
lemma absorb (hu : IsUniversalLaw o u) {d : ℕ → ℕ → ℝ}
    (hd : Comp o (fun n k => lower (d n k))) (hn : ∀ n k, 0 ≤ d n k)
    (hs : ∀ᶠ n in atTop, ∀ S : Finset ℕ, ∑ k ∈ S, d n k ≤ ((n : ℝ) ^ 10)⁻¹)
    {tag : ℕ → ℕ → ℕ} (ht : Comp o tag) :
    ∀ᶠ n in atTop, ∀ w (S : Finset ℕ), (∀ k ∈ S, tag n k = w) →
      4 * ∑ k ∈ S, d n k ≤ u w := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hs
  let a (n : ℕ) : ℝ := if m < n then n else 0
  have an n : 0 ≤ a n := ite_nonneg (Nat.cast_nonneg _) le_rfl
  have ac : Comp o a := by unfold a; effective
  let p (i : ℕ × ℕ) := a i.1 * d i.1 i.2
  have pc : Comp o (fun i => lower (p i)) := by
    unfold p
    effective
    · exact fun _ => an _
    · exact fun _ => hn _ _
  have pn i : 0 ≤ p i := mul_nonneg (an _) (hn _ _)
  have ps : Summable p := by
    have bound n (S : Finset ℕ) : ∑ k ∈ S, p (n, k) ≤ ((n : ℝ) ^ 9)⁻¹ := by
      change ∑ k ∈ S, a n * d n k ≤ _
      rw [← mul_sum S (d n)]
      unfold a
      split
      · rename_i h
        have hp : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le m).trans_lt h)
        refine (mul_le_mul_of_nonneg_left (hm n h.le S) hp.le).trans ?_
        rw [pow_succ _ 9, mul_inv_rev, mul_inv_cancel_left₀ hp.ne']
      · rw [zero_mul]
        positivity
    have row n := summable_of_sum_le (fun k => pn (n, k)) (bound n)
    exact (summable_prod_of_nonneg pn).mpr ⟨row,
      .of_nonneg_of_le (fun n => tsum_nonneg (fun k => pn (n, k)))
        (fun n => (row n).tsum_le_of_sum_le (bound n))
        (Real.summable_nat_pow_inv.mpr (show 1 < 9 by decide))⟩
  obtain ⟨c, hc, h⟩ := hu.dominates_fiber pc pn ps ht.uncurry
  have lim := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [eventually_gt_atTop m, lim.eventually (eventually_ge_atTop 4)]
    with n hn' large
  intro w S hS
  apply (mul_le_mul_of_nonneg_right large (sum_nonneg (fun k _ => hn n k))).trans
  apply le_trans _ (h w (S.image (Prod.mk n)) (by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact hS k hk))
  rw [sum_image (fun _ _ _ _ e => congrArg Prod.snd e), mul_assoc, mul_sum]
  simp only [p, a, ite_eq_left hn']
  exact le_rfl

lemma bound_deficits {X : Type} {D : Set X} (hne : D.Nonempty) {δ : ℕ → ℝ} {p : ℕ → X → ℝ}
    (hp : ∀ k x, 0 ≤ p k x) {L : ℝ}
    (cover : ∀ x : ℕ → X, (∀ k, x k ∈ D) →
      ∀ S : Finset ℕ, ∑ k ∈ S, δ k - L ≤ ∑ k ∈ S, p k (x k))
    (S : Finset ℕ) :
    ∑ k ∈ S, (⨆ x : D, max (δ k - p k x) 0) ≤ L := by
  have := hne.coe_sort
  let f k (x : D) := max (δ k - p k x) 0
  have hb k : BddAbove (Set.range (f k)) :=
    ⟨max (δ k) 0, Set.forall_mem_range.mpr (fun _ => max_le_max (sub_le_self _ (hp _ _)) le_rfl)⟩
  -- Approximate each supremum by a sequence, and for each sequence
  -- index use the covering property on just the slots running a deficit.
  choose y _ hy hmem using fun k => exists_seq_tendsto_sSup (Set.range_nonempty _) (hb k)
  choose x he using hmem
  refine le_of_tendsto' (tendsto_finsetSum S (fun k _ => hy k)) fun j => ?_
  specialize cover (fun k => (x k j).val) (fun k => (x k j).property)
    (S.filter (fun k => p k (x k j) < δ k))
  rw [sub_le_comm, ← sum_sub_distrib, sum_filter] at cover
  apply le_trans _ cover
  apply sum_le_sum
  intro k _
  rw [← he k j]
  unfold f
  split
  · rename_i h
    exact max_le le_rfl (sub_nonneg.mpr h.le)
  · rename_i h
    exact max_le (sub_nonpos.mpr (le_of_not_gt h)) le_rfl

lemma partial_mass {tag : ℕ → ℕ} {δ : ℕ → ℝ} {w : ℕ} {r : ℝ}
    (h : HasSum (fun k => if tag k = w then δ k else 0) r) :
    ∃ S : Finset ℕ, (∀ k ∈ S, tag k = w ∧ 0 < δ k) ∧ 3 * r / 4 ≤ ∑ k ∈ S, δ k := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨∅, by simp, by rw [sum_empty]; linarith only [hr]⟩
  obtain ⟨S, hS⟩ := (h.eventually (lt_mem_nhds (show 3 * r / 4 < r by linarith only [hr]))).exists
  refine ⟨S.filter (fun k => tag k = w ∧ 0 < δ k), fun k hk => (mem_filter.mp hk).2,
    hS.le.trans ?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  by_cases e : tag k = w
  · simp only [e, ite_true, true_and]
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  · simp [e]

/-- Each tag paid at least half its mass by finitely many of its slots. -/
lemma pay (hu : IsUniversalLaw o u)
    {δ : ℕ → ℕ → ℝ} {tag : ℕ → ℕ → ℕ}
    (hδ : Comp o δ) (ht : Comp o tag)
    (mass : ∀ n w, HasSum (fun k => if tag n k = w then δ n k else 0) (u w))
    {X : Type} [Rep X] [EffOvert X] {D : Set X}
    (hD : Comp o D) (hne : D.Nonempty)
    {price : ℕ → ℕ → X → ℝ}
    (hp : Comp o (fun n k x => upper (price n k x)))
    (hn : ∀ n k x, 0 ≤ price n k x)
    (cover : ∀ᶠ n in atTop, ∀ x : ℕ → X, (∀ k, x k ∈ D) →
      ∀ S : Finset ℕ, ∑ k ∈ S, δ n k - ((n : ℝ) ^ 10)⁻¹ ≤ ∑ k ∈ S, price n k (x k)) :
    ∀ᶠ n in atTop, ∀ w, ∃ S : Finset ℕ,
      (∀ k ∈ S, tag n k = w ∧ 0 < δ n k) ∧
      ∀ x ∈ D, u w / 2 ≤ ∑ k ∈ S, price n k x := by
  have := hne.coe_sort
  let f n k (x : D) := max (δ n k - price n k x) 0
  have hb n k : BddAbove (Set.range (f n k)) :=
    ⟨max (δ n k) 0, Set.forall_mem_range.mpr fun _ => max_le_max (sub_le_self _ (hn _ _ _)) le_rfl⟩
  -- This worst deficit is lower semicomputable via effective overtness:
  -- enumerate its strict lower cut by searching for an offending parameter.
  let d n k := ⨆ x, f n k x
  have dc : Comp o (fun n k => lower (d n k)) := by
    have e n k q : lower (d n k) q ↔
        ∃ x ∈ D, (q : ℝ) < max (δ n k - price n k x) 0 := by
      rw [real_lower, lt_ciSup_iff (hb _ _)]
      simp only [Subtype.exists, f, exists_prop]
    rw [funext fun n => funext fun k => funext fun q => propext (e n k q)]
    effective
  have dn n k : 0 ≤ d n k := le_ciSup_of_le (hb n k) (Classical.arbitrary D) (le_max_right ..)
  filter_upwards [absorb hu dc dn (cover.mono fun n h => bound_deficits hne (hn n) h) ht]
    with n h
  intro w
  obtain ⟨S, hS, lo⟩ := partial_mass (mass n w)
  specialize h w S (fun k hk => (hS k hk).1)
  refine ⟨S, hS, fun x hx => ?_⟩
  have hle : ∑ k ∈ S, (δ n k - price n k x) ≤ ∑ k ∈ S, d n k :=
    sum_le_sum fun k _ => le_ciSup_of_le (hb n k) ⟨x, hx⟩ (le_max_left ..)
  rw [sum_sub_distrib] at hle
  linarith only [lo, h, hle]

end Deficit
end

open Set Filter MeasureTheory One.Miss
open scoped ENNReal RealInnerProductSpace

variable {N d r : ℕ} {m : Mass (Fin N)} {l : Level d} {μ ν : Measure (Phase (Fin N) d)}

local notation "X" => Phase (Fin N) d
local notation "B" => volumeOracle m l

/-! ## Effective upper prices of trials -/

section Trials

variable {o : Oracle}

-- We certify normality via velocity upper bounds, without having
-- to recognize detailed scattering behavior.
lemma normal_of_bounded_tail [Nontrivial (Fin N)] (hm : m.Pos) (s : Side) {x : X}
    (hx : (m.vf d).times x = univ) {a M : ℝ}
    (h : ∀ t, a < t → ‖((m.vf d).flow (s.time t) x).2‖ ≤ M) : m.Normal s x := by
  have ord := (m.vf d).zero_mem_times.mp (completeEnds_subset_source 0 hx)
  have top := mem_completeEnds.mp hx s
  refine (hm.normal_or_super ord top).resolve_right fun hs => ?_
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : Config (Fin N) d) M).image
    (m.contDiff_K (n := 1)).continuous).bddAbove
  have han : m.Anomalous s x := Or.inl hs
  have tend := han.tendsto_K hm
  rw [VF.endFilter, top, endFilter_top] at tend
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop a).and
    (tend.eventually (eventually_gt_atTop b))).exists
  exact ht'.not_ge (hb ⟨_, mem_closedBall_zero_iff.mpr (h t ht), rfl⟩)

section
variable (m) (a : ℝ) (T : Fin r → ℝ) (U : Fin r → V d) (C : ℝ)

-- Requirements on the velocity tail and on observation, while alive.
def bounds (s : Side) (v : ℝ) (x : X) : Prop :=
  (∀ t, a < t → x ∈ (m.vf d).source (s.time t) →
    ‖((m.vf d).flow (s.time t) x).2‖ ≤ C * v) ∧
  ∀ j, x ∈ (m.vf d).source (s.time (T j)) →
    let y := (m.vf d).flow (s.time (T j)) x
    ‖y‖ ≤ C * v ∧ ∀ i, v / C ≤ |⟪U j, y.1 i⟫| ∧ v / C ≤ |⟪U j, y.2 i⟫|

lemma quick_iff [Nontrivial (Fin N)] (hm : m.Pos) (v : Side → ℝ) (x : X) :
    x ∈ quick m a T U C v ↔
      (m.vf d).times x = univ ∧ ∀ s, bounds m a T U C s (v s) x := by
  constructor
  · rintro ⟨hx, -, hv, ht⟩
    exact ⟨hx, fun s => ⟨fun _ h _ => hv s _ h, fun _ _ => ht s _⟩⟩
  · rintro ⟨hx, hb⟩
    have live t := (Set.eq_univ_iff_forall.mp hx) t
    have vel s t h := (hb s).1 t h (live _)
    exact ⟨hx, fun s => normal_of_bounded_tail hm s hx (vel s), vel,
      fun s j => (hb s).2 j (live _)⟩

end

lemma bounds_comp (hm : Comp o m) {a C : ℝ} (ha : Comp o a)
    (hC : Comp o C) (hne : C ≠ 0) (s : Side) :
    Comp o (fun (T : Fin r → ℝ) (U : Fin r → V d) v x => ¬ bounds m a T U C s v x) := by
  simp only [bounds, not_and_or, not_forall, not_le]
  effective
  · exact fun x => x.property
  · exact fun x => x.property
  · exact fun x => x.1.property
  · exact fun _ => hne

/-- For effective families of launch cutoffs and watches, trial probabilities
are upper semicomputable. Velocity-tail tests + escape enable this despite the
requirement of complete and normal trajectories. -/
lemma trial_price (h : LevelExperiment m l ν) (hl : m.Admissible l)
    {α : Type} [Rep α] [Based α] {K : α → Set X} (hc : Comp B (fun i x => x ∉ K i))
    {a C : ℝ} (ha : Comp B a) (hC : Comp B C) (hne : C ≠ 0)
    {T : α → Fin r → ℝ} {U : α → Fin r → V d}
    (hT : Comp B T) (hU : Comp B U)
    (v : α → Side → ℝ) (hv : ∀ s, Comp B (fun i => v i s)) :
    let trial i := K i ∩ quick m a (T i) (U i) C (v i)
    (∀ i, MeasurableSet (trial i)) ∧ Comp B (fun i => upper (ν.real (trial i))) := by
  intro trial
  have := h.nontrivial
  have := h.prob
  have hm := Comp.volumeOracle_masses m l
  let pass i := {x | x ∈ K i ∧ ∀ s, bounds m a (T i) (U i) C s (v i s) x}
  have sides (p : Side → Prop) : (∃ s, p s) ↔ p .future ∨ p .past := by
    constructor
    · rintro ⟨(_|_), h⟩
      · exact .inl h
      · exact .inr h
    · rintro (h|h) <;> exact ⟨_, h⟩
  have v₁ := hv .future
  have v₂ := hv .past
  have cp : Comp B (fun i x => x ∉ pass i) := by
    simp only [pass, mem_ofPred, not_and_or, not_forall, sides]
    have hf := bounds_comp (d := d) (r := r) hm ha hC hne
    have b₁ := hf .future
    have b₂ := hf .past
    effective
  have ht (i) (x) : x ∈ trial i ↔ (m.vf d).times x = univ ∧ x ∈ pass i := by
    rw [mem_inter_iff, quick_iff _ _ _ _ _ h.pos]
    exact and_left_comm
  -- Thus trials are intersections of the complete set with closed
  -- sets (all requirements imposed while alive).
  have meas (i) : MeasurableSet (trial i) := by
    have eq : trial i = {x | (m.vf d).times x = univ} ∩ pass i := Set.ext (ht i)
    rw [eq]
    obtain ⟨_, hi⟩ := Comp.exists_oracle i
    have : IsOpen (pass i)ᶜ :=
      ((cp.mono Comp.ojoin_left).app (hi.mono Comp.ojoin_right)).isOpen
    exact measurableSet_completeEnds.inter (isOpen_compl_iff.mp this).measurableSet

  -- Also rejecting when we can certify velocity escape on the tail,
  -- we have an effectively open rejection event agreeing almost surely
  -- with the trial's complement.
  have ce := (Detection.comp_escape (d := d)).app hm
  let reject i :=
    {x | x ∉ pass i ∨ ∃ (s : Side) (t : ℝ), a < t ∧ Detection.escape m x (s.time t) (C * v i s)}
  have cr : Comp B reject := by
    simp only [reject, sides]
    effective
  have ae (i) : reject i =ᵐ[ν] ((trial i)ᶜ : Set X) := by
    filter_upwards [h.density.ac.ae_le (Detection.ae_safe h.toSetup hl)] with x hx
    have hx := Detection.safe_escape hx
    refine propext (show x ∈ reject i ↔ x ∉ trial i from ?_)
    rw [← not_iff_not, not_not, ht]
    constructor
    · intro ok
      have safe (s : Side) (t) (h : a < t) : s.time t ∈ (m.vf d).times x := by
        by_contra dead
        exact ok (.inr ⟨s, t, h, (hx _ _).1 dead⟩)
      refine ⟨eq_univ_of_forall fun t => ?_, by_contra fun h => ok (.inl h)⟩
      obtain ⟨b, hb⟩ := exists_gt (max a |t|)
      obtain ⟨ab, tb⟩ := max_lt_iff.mp hb
      exact ((m.vf d).ordConnected_times x).out (safe .past b ab) (safe .future b ab)
        (abs_le.mp tb.le)
    · rintro ⟨live, ok⟩ (no|⟨s, t, h, esc⟩)
      · exact no ok
      · have alive := Set.eq_univ_iff_forall.mp live (s.time t)
        exact ((hx _ _).2 esc alive).2.not_ge ((ok.2 s).1 _ h alive)
  refine ⟨meas, ?_⟩
  have e i : ν.real (trial i) = 1 - ν.real (reject i) := by
    rw [measureReal_congr (ae i), measureReal_compl (meas i), probReal_univ, sub_sub_cancel]
  simp only [e]
  have := h.comp
  effective

end Trials

section
variable {o : Oracle}

/-! ## Effective compactness of launch regions -/

lemma comp_budget : Comp o budget := by unfold budget; effective

/-- Semidecision of failure of the launch cutoff. -/
lemma comp_not_launch (hm : Comp o m) (ht : m.total ≠ 0) :
    Comp o (fun n x => x ∉ launch m d n) := by
  have hb := comp_budget (o := o)
  let r n := (budget n)⁻¹
  have hr : Comp o r := by
    unfold r; effective; exact fun n => (budget_pos n).ne'
  refine Comp.of_iff₂ (q := fun n (x : X) =>
      0 < ‖m.com x‖ ∨
      budget n < ‖x‖ ∨
      (∃ i j, i ≠ j ∧ ‖x.1 i - x.1 j‖ < r n) ∨
      (∃ _ : x ∈ ordinary, m.U x.1 + 2 * m.H x < r n) ∨
      (∀ i j, ‖wedge (x.1 i - x.1 j) (x.2 i - x.2 j)‖ < r n)) ?_ ?_
  · intro n x
    rw [not_iff_comm]
    simp only [launch, mem_ofPred, not_or, norm_pos_iff, ne_eq, not_not, not_lt, not_exists, not_and,
      not_forall]
    refine ⟨fun ⟨a, b, c, e, f⟩ => ⟨a, b, c, e ?_, f⟩,
      fun ⟨a, b, c, e, f⟩ => ⟨a, b, c, fun _ => e, f⟩⟩
    have hp : 0 < r n := inv_pos.mpr (budget_pos n)
    exact mem_regularConfig.mpr (fun i j h =>
      sub_ne_zero.mp (norm_pos_iff.mp (hp.trans_le (c i j h))))
  · effective
    · exact fun _ => ht
    · exact fun x => x.property
    · exact fun x => x.property

/-- The regular level part of each launch region. -/
def piece (m : Mass (Fin N)) (l : Level d) (n : ℕ) : Set X :=
  launch m d n ∩ m.locus l

lemma piece_properties (h : LevelExperiment m l μ)
    (hg : ∀ n, launch m d n ⊆ m.goodCenter d) :
    Comp B (fun n x => x ∉ piece m l n) ∧
    Comp B (fun n U => piece m l n ⊆ U) ∧
    ∀ n, IsCompact (piece m l n) := by
  have hm := Comp.volumeOracle_masses m l
  have ht : m.total ≠ 0 := h.total.symm ▸ one_ne_zero
  let f (x : (ordinary : Set X)) := m.integrals l x
  have hf : Comp B f := Constraint.comp_integrals hm ht
  have := h.value
  have cp : Comp B (fun n x => x ∉ piece m l n) := by
    have cl := comp_not_launch (d := d) hm ht
    refine Comp.of_iff₂ (q := fun n x => x ∉ launch m d n ∨
      ∃ hx : x ∈ ordinary, 0 < dist (f ⟨x, hx⟩) l.value) ?_ (by effective)
    intro n x
    simp only [dist_pos, ne_eq]
    rw [← not_iff_not, not_not, not_or, not_not, not_exists]
    refine ⟨fun hx => ⟨hx.1, fun _ => not_not.mpr hx.2.1.2⟩, ?_⟩
    rintro ⟨hx, hb⟩
    obtain ⟨ho, -, -, hr⟩ := hg n hx
    refine ⟨hx, (m.mem_locus l).mpr ⟨ho, not_not.mp (hb ho), fun y => ?_⟩⟩
    obtain ⟨w, rfl⟩ := (l.surjective_proj.comp hr) y
    exact ⟨w, m.fderiv_integrals_apply l ho w⟩
  have ball n : piece m l n ⊆ Metric.closedBall 0 (budget n) :=
    fun x hx => mem_closedBall_zero_iff.mpr hx.1.2.1
  refine ⟨cp, ?_, fun n => (isCompact_closedBall ..).of_isClosed_subset ?_ (ball n)⟩
  · have := comp_budget (o := B)
    refine Comp.of_iff₂ (q := fun n U => ∀ x ∈ Metric.closedBall 0 (budget n),
      x ∉ piece m l n ∨ x ∈ U) ?_ (by effective)
    intro n U
    simp only [← imp_iff_not_or]
    exact ⟨fun s _ _ hx => s hx, fun s _ hx => s _ (ball n hx) hx⟩
  · exact isOpen_compl_iff.mp (cp.app (Disc.comp n)).isOpen
end

/-! ## Volume lower bounds by integrating over joint levels -/

lemma compatible (hl : l.isLab = false) {x : Trunk d} (hx : l.proj x = l.value) :
    x.1 = 0 ∧ centeredInput x.2.1 x.2.2 ∈ Scheduler.good l := by
  cases l with
  | lab | labEnergy | labJoint => cases hl
  | centered => exact ⟨hx, trivial⟩
  | energy => exact ⟨congrArg Prod.fst hx, trivial⟩
  | joint E J =>
    change x = (0, E, J) at hx
    subst x
    exact ⟨rfl, rfl⟩

lemma volume_bound (h : Setup m d) (hl : l.isLab = false) :
    ∃ H : ℝ, ∃ L : ℕ, 0 < L ∧
      ∀ s : Set (Phase (Fin N) d), ∀ r,
      (∀ E J, ‖(E, J)‖ ≤ H → centeredInput E J ∈ Scheduler.good l →
        r ≤ m.vol (.joint E J) s) → r ≤ L * m.vol l s := by
  obtain ⟨b, hb⟩ : ∃ n : ℕ, l.base (Metric.closedBall 0 n) ≠ 0 := by
    by_contra! hn
    apply l.base_pos.ne'
    rw [← Metric.iUnion_closedBall_nat 0]
    exact measure_iUnion_null hn
  obtain ⟨L, hL, hL'⟩ := ENNReal.exists_nat_pos_mul_gt hb ENNReal.one_ne_top
  refine ⟨b, L, hL, fun s r hr => ?_⟩
  have hv : r * l.base (Metric.closedBall 0 b) ≤ m.vol l s := by
    apply h.mixture_lower l measurableSet_closedBall
    intro x hxb hx
    obtain ⟨hx, hx'⟩ := compatible hl hx
    have he : x.energy = x.2.1 := by simp [Trunk.energy, hx]
    have hj : x.angular = x.2.2 := by
      simp only [Trunk.angular, hx, Prod.fst_zero, Prod.snd_zero, wedge_self, sub_zero]
    rw [hx, he, hj, show galilean 0 = id from funext galilean_zero, preimage_id]
    exact hr _ _ ((le_max_right ..).trans (mem_closedBall_zero_iff.mp hxb)) hx'
  refine le_trans ?_ (mul_le_mul' le_rfl hv)
  rw [mul_left_comm]
  exact (mul_one r).symm.le.trans (mul_le_mul' le_rfl hL'.le)

/-- If the auxiliary level probability measure dominates an index's
piece of reference volume after scaling, convert the `Both`-type lower
bound to one on total price. -/
lemma covered [IsProbabilityMeasure ν] {n L c : ℕ} {S : Finset ℕ} {A : ℕ → Set X}
    (hK : IsCompact (piece m l n))
    (hmaj : (m.vol l).restrict (piece m l n) ≤ c • ν) {x : ℝ}
    (h : ENNReal.ofReal (x / budget n) ≤
      L * m.vol l (launch m d n ∩ ⋃ k ∈ S, A k)) :
    x ≤ ∑ k ∈ S, (budget n * (L * (c.succ : ℝ))) * ν.real (piece m l n ∩ A k) := by
  let W := ⋃ k ∈ S, piece m l n ∩ A k
  have hm : m.vol l (launch m d n ∩ ⋃ k ∈ S, A k) ≤ c.succ * ν W := by
    apply le_trans _ ((hmaj W).trans ?_)
    · rw [Measure.restrict_apply' hK.measurableSet]
      refine measure_mono_ae ((m.ae_mem_locus l).mono fun _ hx hx' => ?_)
      obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.mp hx'.2
      exact ⟨mem_iUnion₂.mpr ⟨k, hk, ⟨hx'.1, hx⟩, hk'⟩, hx'.1, hx⟩
    · rw [Measure.smul_apply, nsmul_eq_mul]
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl
  rw [← Finset.mul_sum, mul_assoc (budget n), ← div_le_iff₀' (budget_pos n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le ..) (by positivity))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_mul (by positivity), ofReal_measureReal (measure_ne_top _ _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    mul_assoc]
  exact h.trans (mul_le_mul' le_rfl hm)

/-! ## Paying tagged trials -/

open Decoder

variable {b : ℚ} {u : ℕ → ℝ}

/-- Trial at index `n`, slot `k`: a quick emission on the launch piece,
with the scale for slot k on side s and for slot 0 on the opposite side. -/
def trial (m : Mass (Fin N)) (l : Level d) (b a : ℚ) (s : Side)
    (C : ℝ) (n k : ℕ) (T : Fin r → ℝ) (U : Fin r → V d) : Set X :=
  piece m l n ∩ quick m a T U C (fun s' => speed b n (if s' = s then k else 0))

/-- On each sufficiently large index, each tag gets paid by its active
slots in total trial probability (under an auxiliary experiment), up to
a common factor. -/
lemma pay_trials
    (h : LevelExperiment m l μ) (hl : l.isLab = false) (hadm : m.Admissible l)
    (hg : ∀ n, launch m d n ⊆ m.goodCenter d)
    (emit : Both m d b) (τ : Tempo) (hu : IsUniversalLaw B u)
    (s : Side) {a A : ℚ} (ha : (0 : ℝ) < a) (haA : (a : ℝ) ≤ A)
    {T : Fin r → ℝ} {U : Fin r → V d}
    (hw : ∀ j, T j ∈ Ioo (a : ℝ) A ∧ ‖U j‖ ∈ Ioo (a : ℝ) A) :
    ∃ ν C, LevelExperiment m l ν ∧ 0 < C ∧ ∀ᶠ n in atTop,
      let E k := trial m l b a s C n k T U
      IsCompact (piece m l n) ∧ (∀ k, MeasurableSet (E k)) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ w, ∃ S : Finset ℕ,
        (∀ k ∈ S, τ.tag (n + k) = w ∧ τ.band (n + k) ≠ 0) ∧
        u w / 2 ≤ M * ∑ k ∈ S, ν.real (E k) := by
  obtain ⟨closed, compact, cpt⟩ := piece_properties h hg
  have := h.prob
  have ne : m.vol l ≠ 0 := fun e =>
    (measure_univ (μ := μ)).trans_ne one_ne_zero (h.density.ac (by rw [e]; rfl))
  obtain ⟨ν, hv, hv'⟩ := LevelExperiment.exists_majorant h.toSetup h.value ne
  have := hv.prob
  obtain ⟨c, cc, hmaj⟩ := hv' (piece m l) compact cpt (fun _ => inter_subset_right)

  obtain ⟨q, hq⟩ := Scheduler.cuts (m := m) l τ u hu.nonneg hu.hasSum hu.comp_lower
  obtain ⟨H, L, hL, bound⟩ := volume_bound h.toSetup hl
  obtain ⟨C, hC, burst⟩ := emit (Scheduler.good l) (fun _ => q) (fun _ _ _ => true)
    hq.robust (fun _ _ _ => NC.Runs.const true) s r a A ha haA H
  refine ⟨ν, C, hv, hC, ?_⟩

  -- The price: trial probability scaled so the volume bound implies
  -- the total price bound, even with different watches per trial.
  let M n := budget n * (L * ((c n).succ : ℝ))
  have pos n : 0 < M n :=
    mul_pos (budget_pos n) (mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr (Nat.succ_pos _)))
  let D : Set ((Fin r → ℝ) × (Fin r → V d)) :=
    {z | ∀ j, z.1 j ∈ Ioo (a : ℝ) A ∧ ‖z.2 j‖ ∈ Ioo (a : ℝ) A}
  have hD : (T, U) ∈ D := hw
  let price n k (z : (Fin r → ℝ) × (Fin r → V d)) :=
    M n * ν.real (trial m l b a s C n k z.1 z.2)
  have cover : ∀ᶠ n in atTop, ∀ z : ℕ → _, (∀ k, z k ∈ D) →
      ∀ S : Finset ℕ, request (q n) S - loss n ≤ ∑ k ∈ S, price n k (z k) := by
    filter_upwards [burst] with n hn
    intro z hz S
    apply covered (cpt n) (hmaj n)
    apply bound
    intro E J hB hg
    exact hn E J hB hg (hq.quota n) 0 rfl (by simp) S _ _
      (fun k j => ⟨Ioo_subset_Icc_self (hz k j).1, Ioo_subset_Icc_self (hz k j).2⟩)

  -- Prices are upper semicomputable.
  let v (i : (ℕ × ℕ) × ((Fin r → ℝ) × (Fin r → V d))) (s' : Side) :=
    speed b i.1.1 (if s' = s then i.1.2 else 0)
  have cv s' : Comp B (fun i => v i s') := by
    by_cases h : s' = s <;> simp only [v, h, ite_true, ite_false, speed] <;> effective
    all_goals exact fun _ => zero_lt_two
  obtain ⟨meas, upperPrice⟩ := trial_price hv hadm
    (K := fun i => piece m l i.1.1) (by effective)
    (a := a) (by effective) (by effective) hC.ne'
    (T := fun i => i.2.1) (U := fun i => i.2.2) (by effective) (by effective) v cv
  have trialUpper : Comp B (fun n k (z : (Fin r → ℝ) × (Fin r → V d)) =>
      upper (ν.real (trial m l b a s C n k z.1 z.2))) :=
    by apply Comp.curry; apply Comp.curry; exact upperPrice
  have cM : Comp B M := by
    have := comp_budget (o := B)
    unfold M
    effective
  have cp : Comp B (fun n k z => upper (price n k z)) := by
    unfold price
    effective
    · exact fun _ => (pos _).le
    · exact fun _ => measureReal_nonneg

  -- Deficit compensation.
  have cD : Comp B D := by
    simp only [D, mem_Ioo]
    effective
  have cq := hq.comp
  have paid := Deficit.pay hu (δ := fun n k => q n (k + 1) - q n k)
    (tag := fun n k => τ.tag (n + k)) (by effective) (by effective)
    hq.tag cD ⟨_, hD⟩ cp (fun _ _ _ => mul_nonneg (pos _).le measureReal_nonneg) cover
  filter_upwards [paid] with n hn
  refine ⟨cpt n, fun k => meas ((n, k), T, U), _, pos n, fun w => ?_⟩
  obtain ⟨S, hS, hp⟩ := hn w
  refine ⟨S, fun k hk => ⟨(hS k hk).1,
    fun hz => (sub_pos.mp (hS k hk).2).ne' (hq.mute n k hz)⟩, ?_⟩
  rw [Finset.mul_sum]
  apply le_trans (hp (T, U) hD)
  apply Finset.sum_le_sum
  intro k _
  exact le_rfl

/-! ## Producing signals from paid trials -/

lemma pull_probability (h : LevelExperiment m l μ) (h' : LevelExperiment m l ν)
    {K : Set X} (hc : IsCompact K) (hs : K ⊆ m.locus l) :
    ∃ e : ℝ, 0 < e ∧ ∀ S ⊆ K, e * ν.real S ≤ μ.real S := by
  have := h.prob
  have := h'.prob
  obtain ⟨e, pe, he⟩ := (h.density.ratio h'.density (m.ae_mem_locus l)).lower_bound hc hs
  refine ⟨e, pe, fun S hS => ?_⟩
  have t := ENNReal.toReal_mono (measure_ne_top _ _) (he S hS)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal pe.le] at t

lemma choose_side {time : Fin r → ℝ}
    (ht : (∀ j, 0 < time j) ∨ (∀ j, time j < 0))
    {word : ℕ → ℕ × ℕ} (hw : Comp B word) :
    (∀ j, time j ≠ 0) ∧ ∃ (s : Side) (w : ℕ → ℕ),
      (∀ j, s.time |time j| = time j) ∧
      Comp B w ∧ ∀ i j, w i = if time j < 0 then (word i).1 else (word i).2 := by
  rcases ht with ht | ht
  · exact ⟨fun j => (ht j).ne', .future, _, fun j => abs_of_pos (ht j), hw.snd,
      fun _ j => (ite_eq_right (ht j).not_gt).symm⟩
  · exact ⟨fun j => (ht j).ne, .past, _, fun j => by simp [abs_of_neg (ht j)],
      hw.fst, fun _ j => (ite_eq_left (ht j)).symm⟩

/-- The centered-level version of `Signals`. -/
theorem centered (miss : One.Miss.Bilateral)
    (h : LevelExperiment m l μ) (hl : l.isLab = false) (hn : 6 ≤ N)
    {time : Fin r → ℝ} {dir : Fin r → V d} (hr : 0 < r)
    (ht : (∀ j, 0 < time j) ∨ (∀ j, time j < 0))
    (hd : ∀ j, dir j ≠ 0) :
    SignalsAt m l μ time dir := by
  rintro word p cw cp hp ⟨_, -, hs⟩
  obtain ⟨hne, s, w, ht', cw', hw⟩ := choose_side ht cw
  obtain ⟨a, A, ha, haA, box⟩ := exists_watch_bounds hne hd
  obtain ⟨K, b, hb, emit⟩ := miss m hn h.dim h.pos h.total
  obtain ⟨τ, fit⟩ := Tempo.exists_fits (Rat.cast_pos.mpr hb)
  obtain ⟨u, hu⟩ := exists_isUniversalLaw B
  have adm := m.admissible_of_three_le l (by rw [Fintype.card_fin]; omega)
  obtain ⟨ν, C, hv, hC, paid⟩ := pay_trials h hl adm
    (fun n => (K n).2) emit τ hu s ha haA (T := fun j => |time j|) box
  obtain ⟨n, ⟨cpt, meas, M, hM, pay⟩, decode⟩ := (paid.and
    (eventually_all.mpr (fun j => fit.eventually_reads (dir j) hC (D := 0) le_rfl))).exists
  let event k := trial m l b a s C n k (fun j => |time j|) dir

  -- All readings land in the assigned band; events for different active
  -- slots are disjoint (we need a nonempty list of requested readings).
  have band {k} (hk : τ.band (n + k) ≠ 0) {x} (hx : x ∈ event k) (j) (i) :
      let y := (m.vf d).flow (time j) x
      ⟪dir j, y.1 i⟫ ∈ openBand (τ.band (n + k)) ∧ ⟪dir j, y.2 i⟫ ∈ openBand (τ.band (n + k)) := by
    have test := hx.2.2.2.2 s j
    dsimp only at test ⊢
    rw [ht', ite_eq_left rfl] at test
    have read q h₁ h₂ := decode j k hk q 0 h₁ h₂ (norm_zero.le)
    simp only [add_zero] at read
    exact ⟨read _ ((norm_le_pi_norm ..).trans ((le_max_left ..).trans test.1)) (test.2 i).1,
      read _ ((norm_le_pi_norm ..).trans ((le_max_right ..).trans test.1)) (test.2 i).2⟩
  have unique {k k'} (hk : τ.band (n + k) ≠ 0) (hk' : τ.band (n + k') ≠ 0)
      {x} (hx : x ∈ event k) (hy : x ∈ event k') : k = k' := by
    let j : Fin r := ⟨0, hr⟩
    let i : Fin N := ⟨0, h.count_pos⟩
    exact add_left_cancel (τ.band_inj hk
      ((index_eq_of_open (band hk hx j i).1).symm.trans (index_eq_of_open (band hk' hy j i).1)))

  -- Use distinct tags even for repeated words.
  let f i := Nat.pair (w i) i
  obtain ⟨c, hc, dom⟩ := hu.dominates_fiber (by effective) hp hs.summable
    (show Comp B f by unfold f; effective)
  choose S slots weight using fun i => pay (f i)
  let record i := ⋃ k ∈ S i, event k
  have sub i : record i ⊆ piece m l n :=
    iUnion₂_subset fun k _ => inter_subset_left
  obtain ⟨e, he, pull⟩ := pull_probability h hv cpt inter_subset_right
  refine ⟨e * (c / 2 / M), record, mul_pos he (div_pos (half_pos hc) hM),
    fun i => (S i).measurableSet_biUnion (fun k _ => meas k),
    fun i i' hne => disjoint_left.mpr ?_, ?_, ?_,
    piece m l n, cpt, inter_subset_right, sub⟩
  · intro x hx hy
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨k', hk', hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨t, active⟩ := slots i k hk
    obtain ⟨t', active'⟩ := slots i' k' hk'
    obtain rfl := unique active active' hx hy
    exact hne (Nat.pair_eq_pair.mp (t.symm.trans t')).2
  · intro i x hx
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, active⟩ := slots i k hk
    obtain ⟨label, g⟩ := of_tag (Nat.pos_of_ne_zero active) t
    exact ⟨hx.2.2.1, fun j => ⟨_, g, label.trans (hw i j), band active hx j⟩⟩
  · intro i
    have := hv.prob
    have disjoint : (↑(S i) : Set ℕ).PairwiseDisjoint event :=
      fun k hk k' hk' hne => disjoint_left.mpr fun _ hx hy =>
        hne (unique (slots i k hk).2 (slots i k' hk').2 hx hy)
    have eq : ν.real (record i) = ∑ k ∈ S i, ν.real (event k) :=
      measureReal_biUnion_finset disjoint (fun k _ => meas k) (fun _ _ => measure_ne_top _ _)
    have hdom := dom (f i) {i} (fun k hk => congrArg _ (Finset.mem_singleton.mp hk))
    rw [Finset.sum_singleton] at hdom
    apply le_trans _ (pull _ (sub i))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' hM, eq]
    exact (div_le_div_of_nonneg_right hdom zero_le_two).trans (weight i)

/-- Signals in the effective experiment on all levels. Use the signed
construction on lab levels; for centered levels use one-sided priced trials. -/
public theorem signals (miss : One.Miss.Bilateral) : Signals := by
  intro N d r m l μ h hn time dir hr ht hd
  cases hl : l.isLab with
  | false => exact centered miss h hl hn hr ht hd
  | true =>
    have := h.prob
    intro _ _
    exact signedSignals miss h.toSetup hn (varying_of_isLab hl) h.density
      (ht.elim (fun hp i => (hp i).ne') (fun hn i => (hn i).ne)) hd

end OAI.MathematicalPhysics.NewtonianGravity.Four
