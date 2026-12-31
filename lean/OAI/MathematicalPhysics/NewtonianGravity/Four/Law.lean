module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Machines
import OAI.MathematicalPhysics.NewtonianGravity.Four.Windows
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow

set_option backward.isDefEq.respectTransparency false

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

namespace Readings

/-! ## The tuple law -/

open MeasureTheory Filter Topology Decoder
open scoped RealInnerProductSpace

variable {N d n : ℕ} {o : Oracle} {l : Level d}

variable (r : Readings N d n) (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))

lemma isOpen_source : IsOpen (r.source m) :=
  ((m.vf d).isOpen_source r.lo).inter ((m.vf d).isOpen_source r.hi)

lemma through {t : ℝ} (ht : t ∈ Set.Icc r.lo r.hi) : r.source m ⊆ (m.vf d).source t :=
  fun z hz => ((m.vf d).ordConnected_times z).out hz.1 hz.2 ht

lemma source_time (k) : r.source m ⊆ (m.vf d).source (r.time k) :=
  r.through m (r.enclosed k)

lemma continuous_read (k) : Continuous (r.read k) := by
  have : Continuous (fun z : Phase (Fin N) d => if r.velocity k then z.2 else z.1) := by
    cases r.velocity k
    · exact continuous_fst
    · exact continuous_snd
  exact continuous_const.inner ((continuous_apply _).comp this)

lemma measurable_value (k) : Measurable (r.value m k) :=
  (r.continuous_read k).measurable.comp ((m.vf d).measurable_flow_const _)

lemma measurableSet_event (u) : MeasurableSet (r.event m u) := by
  rw [event, Set.ofPred_forall]
  exact (r.isOpen_source m).measurableSet.inter (.iInter fun k =>
    measurableSet_eq_fun (measurable_decode.comp (r.measurable_value m k)) measurable_const)

lemma disjoint_event : Pairwise (Function.onFun Disjoint (r.event m)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hz hz' =>
    h (funext fun k => (hz.2 k).symm.trans (hz'.2 k))

lemma iUnion_event : ⋃ u, r.event m u = r.source m := by
  ext z
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz => ⟨_, hz, fun _ => rfl⟩⟩

lemma hasSum_iUnion [IsFiniteMeasure μ] {ι : Type} [Countable ι] {u : ι → Fin n → ℕ}
    (hi : Function.Injective u) :
    HasSum (fun w => r.law m μ (u w)) (μ.real (⋃ w, r.event m (u w))) :=
  hasSum_measureReal
    (fun _ _ h => r.disjoint_event m (hi.ne h))
    (fun _ => r.measurableSet_event m _) (measure_ne_top _ _)

lemma hasSum_law [IsFiniteMeasure μ] : HasSum (r.law m μ) (μ.real (r.source m)) := by
  rw [← r.iUnion_event]
  exact r.hasSum_iUnion m μ Function.injective_id

lemma injective_const (hn : 0 < n) :
    Function.Injective (fun w : ℕ => fun _ : Fin n => w) :=
  fun _ _ e => congrFun e ⟨0, hn⟩

lemma hasSum_consensus [IsFiniteMeasure μ] (hn : 0 < n) :
    HasSum (r.consensus m μ) (μ.real (⋃ w, r.agree m w)) :=
  r.hasSum_iUnion m μ (injective_const hn)

/-- If a subseries gives a universal law, accepting any nonempty c.e. set of
its outputs gives a random probability (in fact Ω). -/
theorem accept_isOmega {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)} [IsProbabilityMeasure μ]
    {u : ℕ → Fin n → ℕ} (hi : Function.Injective u)
    (hl : IsUniversalLaw o (fun w => r.law m μ (u w)))
    {P : Set ℕ} (hp : Comp o P) (hne : P.Nonempty) :
    IsOmega o (μ.real (⋃ w ∈ P, r.event m (u w))) := by
  classical
  obtain ⟨w, hw⟩ := hne
  refine (hl.mass_isOmega w).of_residual 1 one_pos (by effective) ?_
    ⟨measureReal_nonneg, measureReal_le_one⟩
  -- Enumerate the remaining terms.
  let f v := r.law m μ (u v)
  have hs := r.hasSum_iUnion m μ (hi.comp (Subtype.val_injective (p := P)))
  rw [Set.iUnion_subtype] at hs
  have hs' := (hasSum_subtype_iff_indicator (f := f)).mp hs
  have rest := hasSum_ite_sub_hasSum hs' w
  have c : Comp o (fun i => lower (P.indicator f i)) :=
    CutRep.comp_lower_ite hp hl.comp_lower (by effective) (fun i _ => hl.nonneg i)
  rw [Set.indicator_of_mem hw] at rest
  rw [one_mul]
  apply Comp.lower_of_hasSum' rest
  · simp only [apply_ite lower]
    effective
  · exact fun _ => ite_nonneg le_rfl (Set.indicator_nonneg (fun i _ => hl.nonneg i) _)

/-! ### Cutoff at a given reading magnitude -/

@[expose] def restricted (u : Fin n → ℕ) (b : ℝ) :=
  r.event m u ∩ {z | ∀ k, |r.value m k z| < b}

@[expose] def cut (u : Fin n → ℕ) (b : ℝ) := μ.real (r.restricted m u b)

lemma measurableSet_restricted (u b) : MeasurableSet (r.restricted m u b) := by
  rw [restricted, Set.ofPred_forall]
  exact (r.measurableSet_event m u).inter (.iInter fun k =>
    measurableSet_lt (r.measurable_value m k).norm measurable_const)

lemma tendsto_cut [IsFiniteMeasure μ] (u) : Tendsto (r.cut m μ u) atTop (𝓝 (r.law m μ u)) := by
  have h : Monotone (r.restricted m u) :=
    fun _ _ h _ hz => ⟨hz.1, fun k => (hz.2 k).trans_le h⟩
  have heq : ⋃ b, r.restricted m u b = r.event m u := by
    ext z
    rw [Set.mem_iUnion]
    obtain ⟨M, hM⟩ := Finite.exists_le fun k => |r.value m k z|
    obtain ⟨b, hb⟩ := exists_gt M
    exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz => ⟨_, hz, fun k => (hM k).trans_lt hb⟩⟩
  rw [law, ← heq]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)

/-! ### Lower approximations -/

variable {m μ}

/-- Boundary avoidance. -/
lemma ae_value_one (h : Setup m d) (l : Level d) (k : Fin n) :
    ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source (r.time k) →
      r.value m k z ∈ openBand (index (r.value m k z)) := by
  have avoid {c : ℝ} (hc : c ≠ 0) :
      ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source (r.time k) → r.value m k z ≠ c := by
    let L : Config (Fin N) d →L[ℝ] ℝ :=
      (innerSL ℝ (r.dir k)).comp (ContinuousLinearMap.proj (r.body k))
    filter_upwards [Faces.ae_linear h l (r.time k) hc L] with z hz hs
    specialize hz hs
    unfold value read
    split
    · exact hz.2
    · exact hz.1
  filter_upwards [ae_all_iff.mpr (fun j => avoid (edge_pos j).ne'),
    ae_all_iff.mpr (fun j => avoid (neg_ne_zero.mpr (edge_pos j).ne'))] with z ha hb hs
  exact in_openBand fun j _ e =>
    ((abs_eq (edge_pos j).le).mp e).elim (ha j hs) (hb j hs)

lemma ae_value_open (h : Setup m d) (l : Level d) :
    ∀ᵐ z ∂m.vol l, z ∈ r.source m → ∀ k,
      r.value m k z ∈ openBand (index (r.value m k z)) := by
  simp only [forall_comm (α := _ ∈ r.source m) (β := Fin n), ae_all_iff]
  intro k
  filter_upwards [r.ae_value_one h l k] with z hz hs using hz (r.source_time m k hs)

variable {r}

/-- With computable directions the projections are computable. -/
lemma Effective.read (hr : r.Effective o) : Comp o r.read := by
  have := hr.dir
  have := Comp.of_finite (o := o) r.body
  have := Comp.of_finite (o := o) r.velocity
  unfold Readings.read
  effective

lemma Effective.source (hr : r.Effective o) (hm : Comp o m) : Comp o (r.source m) := by
  have := hr.lo
  have := hr.hi
  change Comp o (fun z => z ∈ (m.vf d).source r.lo ∧ z ∈ (m.vf d).source r.hi)
  effective

lemma Effective.value (hr : r.Effective o) (hm : Comp o m) :
    Comp o (fun k (z : r.source m) => r.value m k z.val) := by
  have := hr.read
  have := hr.time
  unfold Readings.value
  effective
  exact fun x => r.source_time m _ x.2.property

/-- Decoding events are effectively open modulo null. -/
lemma Effective.ae (hr : r.Effective (volumeOracle m l))
    (h : LevelExperiment m l μ) :
    ∃ E : (Fin n → ℕ) → Set (Phase (Fin N) d), Comp (volumeOracle m l) E ∧
      ∀ᵐ z ∂μ, ∀ u, z ∈ r.event m u ↔ z ∈ E u := by
  have hm := Comp.volumeOracle_masses m l
  have := hr.source hm
  let v k (z : r.source m) := r.value m k z.val
  have : Comp (volumeOracle m l) v := hr.value hm
  refine ⟨fun u => {z | ∃ h : z ∈ r.source m,
    ∀ k, ∃ j, label j = u k ∧ v k ⟨z, h⟩ ∈ openBand j}, ?_, ?_⟩
  · effective
  filter_upwards [h.density.ac.ae_le (r.ae_value_open h.toSetup l)] with z hz u
  refine ⟨fun ⟨hs, he⟩ => ⟨hs, fun k => ⟨_, he k, hz hs k⟩⟩,
    fun ⟨hs, ha⟩ => ⟨hs, fun k => ?_⟩⟩
  obtain ⟨_, he, hb⟩ := ha k
  exact (decode_eq_of_open hb).trans he

lemma Effective.lower_law (hr : r.Effective (volumeOracle m l))
    (h : LevelExperiment m l μ) :
    Comp (volumeOracle m l) (fun u => lower (r.law m μ u)) := by
  have := h.prob
  obtain ⟨_, hc, hae⟩ := hr.ae h
  exact (h.comp.lower_measureReal hc).congr fun u => congrArg lower
    (measureReal_congr (hae.mono fun _ h => propext (h u).symm))

lemma Effective.lower_cut (hr : r.Effective (volumeOracle m l))
    (h : LevelExperiment m l μ) :
    Comp (volumeOracle m l) (fun u b => lower (r.cut m μ u b)) := by
  have := h.prob
  have hm := Comp.volumeOracle_masses m l
  have := hr.source hm
  let v k (z : r.source m) := r.value m k z.val
  have : Comp (volumeOracle m l) v := hr.value hm
  obtain ⟨E, hc, hae⟩ := hr.ae h
  have : Comp (volumeOracle m l) (fun t : (Fin n → ℕ) × ℝ =>
      {z | z ∈ E t.1 ∧ ∃ h : z ∈ r.source m, ∀ k, |v k ⟨z, h⟩| < t.2}) := by
    effective
  apply Comp.curry
  refine (h.comp.lower_measureReal this).congr fun t => congrArg lower (measureReal_congr ?_)
  filter_upwards [hae] with z hz
  apply propext
  exact ⟨fun ⟨he, _, hb⟩ => ⟨(hz _).mpr he, hb⟩, fun ⟨he, hb⟩ => ⟨(hz _).mp he, he.1, hb⟩⟩

end Readings

open MeasureTheory Filter Topology Decoder Codes

variable {N d n : ℕ} {o : Oracle} {l : Level d} {m : Mass (Fin N)}
  {μ : Measure (Phase (Fin N) d)}

/-! ## Universality -/

namespace Readings

variable (r : Readings N d n)

-- Tuple as a function of the program output word
private def BySide (o : Oracle) (u : ℕ → Fin n → ℕ) : Prop :=
  ∃ g : ℕ → ℕ × ℕ, Comp o g ∧ ∀ w, u w = r.split (g w)

private lemma bySide_const : r.BySide o (fun w _ => w) :=
  ⟨fun w => (w, w), by effective, fun _ => funext fun _ => (ite_self _).symm⟩

private lemma bySide_split {g : ℕ → ℕ × ℕ} (cg : Comp o g) :
    r.BySide o (r.split ∘ g) :=
  ⟨g, cg, fun _ => rfl⟩

lemma comp_split : Comp o r.split := by
  let past k := decide (r.time k < 0)
  have := Comp.of_finite (o := o) past
  have : Comp o (fun (p : ℕ × ℕ) k => if past k then p.1 else p.2) := by effective
  exact this.congr fun _ => funext fun _ => by simp only [past, decide_eq_true_eq, split]

variable {r} {u : ℕ → Fin n → ℕ}

private lemma BySide.comp (hu : r.BySide o u) : Comp o u := by
  obtain ⟨_, hg, he⟩ := hu
  exact (r.comp_split.comp hg).congr fun _ => (he _).symm

lemma Straddles.leftInverse (h : r.Straddles) :
    ∃ g, Comp o g ∧ Function.LeftInverse g r.split := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  refine ⟨fun u => (u i, u j), by effective, fun _ => ?_⟩
  simp only [split, ite_eq_left hi, ite_eq_right hj.not_gt]

lemma Straddles.injective (h : r.Straddles) : Function.Injective r.split := by
  obtain ⟨_, -, hg⟩ := h.leftInverse (o := 0)
  exact hg.injective

variable (r)

private def high (m : Mass (Fin N)) (v : Fin n → ℕ) (t : ℕ) :=
  normalEnds m ∩ r.event m v ∩ {z | ∀ k, 2 ^ t < |r.value m k z|}

private lemma high_of_signal {t s : ℕ} (ht : t ≤ s) {v : Fin n → ℕ} {p : ℕ × ℕ}
    (he : v = r.split p) :
    bothSignalEvent m r.time r.dir s p ⊆ r.high m v t := by
  rintro z ⟨hn, h⟩
  have hz t := completeEnds_subset_source t (normalEnds_subset_completeEnds hn)
  suffices hb : ∀ k, decode (r.value m k z) = v k ∧ 2 ^ t < |r.value m k z| from
    ⟨⟨hn, ⟨hz _, hz _⟩, fun k => (hb k).1⟩, fun k => (hb k).2⟩
  intro k
  obtain ⟨j, hj, hl, hj'⟩ := h k
  have hy : r.value m k z ∈ openBand j := by
    unfold value read
    split
    · exact (hj' _).2
    · exact (hj' _).1
  rw [decode_eq_of_open hy, hl, he]
  have htj : t ≤ 2 ^ j := ht.trans (hj.trans Nat.lt_two_pow_self).le
  exact ⟨rfl, (pow_le_pow_right₀ one_le_two htj).trans_lt
    (hy.1.resolve_left (Nat.ne_zero_of_lt hj))⟩

variable {r}

/-- Use the rational request stream of a prefix machine for the signals. At
each cutoff, the tail can pay for all remaining requests for this word. -/
private lemma tail_bound [IsProbabilityMeasure μ]
    (sg : SignalsAt m l μ r.time r.dir) (hu : r.BySide (volumeOracle m l) u)
    (U : PrefixMachine (volumeOracle m l)) :
    ∃ a : ℕ → ℕ → ℝ, Comp (volumeOracle m l) a ∧
      (∀ w, Tendsto (a w) atTop (𝓝 (U.mass w))) ∧ (∀ w t, a w t ≤ U.mass w) ∧
      (∀ w, a w 0 = 0) ∧
      ∃ c > 0, ∀ w t, c * (U.mass w - a w t) ≤ μ.real (r.high m (u w) t) := by
  obtain ⟨g, hg, he⟩ := hu
  obtain ⟨Q, hQ⟩ := requests (lower_mass U) U.mass_nonneg
  have := Requests.comp_pay hQ
  obtain ⟨c, A, hc, hA, hd, hs, hpay, -⟩ := sg
    (word := fun s => g (Nat.unpair s).1) (p := fun s => Q.pay s)
    (by effective) (by effective) (fun s => Rat.cast_nonneg.mpr (Q.pay_nonneg s))
    ⟨_, U.prob_le_one, Q.hasSum_pay U.hasSum⟩
  refine ⟨fun w t => ∑ k ∈ Finset.range t, (Q.q w k : ℝ), by effective,
    fun w => (Q.hasSum w).tendsto_sum_nat, fun w _ => sum_le_hasSum _
      (fun k _ => Rat.cast_nonneg.mpr (Q.nonneg w k)) (Q.hasSum w),
    by simp, c, hc, fun w t => ?_⟩

  -- Remaining requests, summed for the one output word.
  let f k := Nat.pair w (k + t)
  have hf : Function.Injective f :=
    fun _ _ e => Nat.add_right_cancel (Nat.pair_eq_pair.mp e).2
  have hsum := hasSum_measureReal
    (s := fun k => A (f k)) (fun _ _ h => hd (hf.ne h)) (fun _ => hA _) (measure_ne_top μ _)
  refine (hasSum_le ?_ (((hasSum_nat_add_iff' t).mpr (Q.hasSum w)).mul_left c)
    hsum).trans (measureReal_mono ?_)
  · intro k; rw [← Q.pay_pair]; exact hpay _
  · refine Set.iUnion_subset fun k => (hs _).trans (r.high_of_signal
      ((Nat.le_add_left ..).trans (Nat.right_le_pair ..)) ?_)
    rw [Nat.unpair_pair]
    exact he w

private lemma lower_bound [IsProbabilityMeasure μ]
    (sg : SignalsAt m l μ r.time r.dir) (hu : r.BySide (volumeOracle m l) u)
    (U : PrefixMachine (volumeOracle m l)) :
    ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.event m (u w)) := by
  obtain ⟨_, -, -, -, h0, c, hc, tail⟩ := tail_bound sg hu U
  refine ⟨c, hc, fun w => ?_⟩
  specialize tail w 0
  rw [h0, sub_zero] at tail
  exact tail.trans (measureReal_mono Set.inter_subset_left)

/-- Universal law via the reserved prefix. -/
private lemma universal (h : LevelExperiment m l μ)
    (sg : SignalsAt m l μ r.time r.dir) (hn : 0 < n) (hr : r.Effective (volumeOracle m l))
    (hu : r.BySide (volumeOracle m l) u) (hi : Function.Injective u) :
    IsUniversalLaw (volumeOracle m l) (fun w => r.law m μ (u w)) := by
  have := h.prob
  have := hu.comp
  have := hr.lower_cut h
  obtain ⟨_, U, hU, -⟩ := exists_isOmega (volumeOracle m l)
  obtain ⟨a, ha, ht, hle, h0, c, hc, tail⟩ := tail_bound sg hu U
  refine reserved_prefix U hU (r.hasSum_iUnion m μ hi) measureReal_le_one
    a (fun w t => r.cut m μ (u w) (2 ^ t)) ha (by effective)
    ht (fun w => (r.tendsto_cut m μ (u w)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) hle hc ?_ ?_
  · intro w
    specialize tail w 0
    rw [h0, sub_zero] at tail
    exact tail.trans (measureReal_mono (fun _ hz => hz.1.2))
  · intro w t
    have sub : r.restricted m (u w) (2 ^ t) ⊆ r.event m (u w) := Set.inter_subset_left
    rw [law, cut, ← measureReal_sdiff sub (r.measurableSet_restricted ..)]
    let k : Fin n := ⟨0, hn⟩
    exact (tail w t).trans (measureReal_mono
      (fun _ hz => ⟨hz.1.2, fun hb => (hz.2 k).not_gt (hb.2 k)⟩))

end Readings

variable {r : Readings N d n}

theorem SignalsAt.consensus [IsProbabilityMeasure μ] (sg : SignalsAt m l μ r.time r.dir)
    (U : PrefixMachine (volumeOracle m l)) :
    ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.agree m w) :=
  Readings.lower_bound sg r.bySide_const U

theorem SignalsAt.split [IsProbabilityMeasure μ] (sg : SignalsAt m l μ r.time r.dir)
    (U : PrefixMachine (volumeOracle m l))
    {g : ℕ → ℕ × ℕ} (cg : Comp (volumeOracle m l) g) :
    ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.event m (r.split (g w))) :=
  Readings.lower_bound sg (r.bySide_split cg) U

/-! ## Law conclusions -/

lemma Readings.hasSum_consensus_one [IsProbabilityMeasure μ] (a : Readings N d 1) :
    HasSum (a.consensus m μ) (μ.real (a.source m)) := by
  have e : ⋃ w, a.agree m w = a.source m := by
    ext z
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz =>
      ⟨_, hz, fun k => congrArg (fun i => decode (a.value m i z)) (Subsingleton.elim k 0)⟩⟩
  rw [← e]
  exact a.hasSum_consensus m μ Nat.zero_lt_one

theorem universalLaws
    (signed : SignedSignals) (signals : Signals) : UniversalLaws := by
  intro N d n m l μ h hn r hne ht hr
  have := h.prob
  have sg (hv : Varying l) : SignalsAt m l μ r.time r.dir :=
    signed h.toSetup hn hv h.density ht r.nonzero
  constructor
  · intro ha
    exact Readings.universal h
      (ha.elim (fun hs => signals h hn hne hs r.nonzero) (fun hv => sg hv))
      hne hr r.bySide_const (Readings.injective_const hne)
  refine ⟨fun hv hs _ cg hi => Readings.universal h (sg hv) hne hr
    (r.bySide_split cg) (hs.injective.comp hi), ?_⟩
  -- Survival: use just one reading.
  let k : Fin n := ⟨0, hne⟩
  let a : Readings N d 1 :=
    ⟨r.lo, r.hi, r.span, fun _ => r.time k, fun _ => r.enclosed k,
      fun _ => r.body k, fun _ => r.velocity k, fun _ => r.dir k, fun _ => r.nonzero k⟩
  have ha : a.SameSide := (ht k).lt_or_gt.symm.imp (fun h _ => h) (fun h _ => h)
  have he : a.Effective (volumeOracle m l) :=
    ⟨hr.lo, hr.hi, (hr.time.app (Disc.comp k)).const, (hr.dir.app (Disc.comp k)).const⟩
  have hu : IsUniversalLaw (volumeOracle m l) (a.consensus m μ) :=
    Readings.universal h (signals h hn Nat.zero_lt_one ha a.nonzero)
      Nat.zero_lt_one he a.bySide_const (Readings.injective_const Nat.zero_lt_one)
  change IsOmega _ (μ.real (a.source m))
  rw [← a.hasSum_consensus_one.tsum_eq]
  exact hu.isOmega

/-- Survival doesn't need all readings to be at nonzero times;
a nontrivial slab suffices. -/
lemma UniversalLaws.survival (laws : UniversalLaws) (h : LevelExperiment m l μ)
    (hn : 6 ≤ N) (hne : 0 < n) (hr : r.Effective (volumeOracle m l)) (hlt : r.lo < r.hi) :
    IsOmega (volumeOracle m l) (μ.real (r.source m)) := by
  -- Change all times to a nonzero endpoint.
  obtain ⟨t, ht, ht0, hc⟩ : ∃ t ∈ Set.Icc r.lo r.hi, t ≠ 0 ∧ Comp (volumeOracle m l) t := by
    by_cases hlo : r.lo = 0
    · exact ⟨_, ⟨hlt.le, le_rfl⟩, (hlt.ne.symm.trans_eq hlo), hr.hi⟩
    · exact ⟨_, ⟨le_rfl, hlt.le⟩, hlo, hr.lo⟩
  let a := { r with time := fun _ => t, enclosed := fun _ => ht }
  exact (laws h hn (r := a) hne (fun _ => ht0) ⟨hr.lo, hr.hi, hc.const, hr.dir⟩).2.2

/-! ## The one-reading experiment -/

namespace Readings

variable (m) (t : ℝ) (e : Fin n → Coordinate N d)

/-- A list of Cartesian readings at a single time. -/
@[expose] def tuple : Readings N d n :=
  ⟨min 0 t, max 0 t, Set.left_mem_uIcc, fun _ => t, fun _ => Set.right_mem_uIcc,
    fun k => (e k).2.1, fun k => (e k).1, fun k => EuclideanSpace.single (e k).2.2 1, by simp⟩

lemma tuple_value (k) (z : Phase (Fin N) d) :
    (tuple t e).value m k z = reading m t (e k) z := by
  simp only [tuple, value, read, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

lemma tuple_source : (tuple t e).source m = (m.vf d).source t := by
  refine Set.Subset.antisymm ((tuple t e).through m Set.right_mem_uIcc) fun _ hz => ?_
  have h : min 0 t ≤ max 0 t := (min_le_left ..).trans (le_max_left ..)
  exact ⟨(m.vf d).uIcc_subset_times hz ⟨le_rfl, h⟩, (m.vf d).uIcc_subset_times hz ⟨h, le_rfl⟩⟩

lemma effective_tuple {t : ℝ} (ht : Comp o t) : (tuple t e).Effective o := by
  unfold tuple
  refine ⟨?_, ?_, ht.const, Comp.pi_iff.mpr fun k => ?_⟩
  · change Comp o (min 0 t)
    effective
  · change Comp o (max 0 t)
    effective
  · change Comp o (EuclideanSpace.single (e k).2.2 1 : V d)
    rw [show EuclideanSpace.single (e k).2.2 1 =
      WithLp.toLp 2 (fun j => if j = (e k).2.2 then 1 else (0 : ℝ)) by ext; simp]
    effective

lemma tuple_agree (a : Coordinate N d) :
    (tuple t (fun _ : Fin 1 => a)).agree m = outputEvent m t a := by
  funext
  simp only [agree, event, tuple_source, tuple_value, forall_const, outputEvent]

end Readings

open Readings

lemma measurableSet_outputEvent (m : Mass (Fin N)) (t : ℝ) (a : Coordinate N d) (w : ℕ) :
    MeasurableSet (outputEvent m t a w) := by
  rw [← tuple_agree]
  exact measurableSet_event ..

lemma hasSum_outputLaw [IsProbabilityMeasure μ] (m : Mass (Fin N))
    (t : ℝ) (a : Coordinate N d) :
    HasSum (outputLaw m μ t a) (μ.real ((m.vf d).source t)) := by
  have hs := hasSum_consensus_one (m := m) (μ := μ) (tuple t fun _ => a)
  unfold consensus at hs
  rw [tuple_source, tuple_agree] at hs
  exact hs

variable {t : ℝ}

theorem UniversalLaws.one_reading (laws : UniversalLaws) (h : LevelExperiment m l μ)
    (hn : 6 ≤ N) (ht : Comp (volumeOracle m l) t) (htn : t ≠ 0) (a : Coordinate N d) :
    IsUniversalLaw (volumeOracle m l) (outputLaw m μ t a) := by
  unfold outputLaw
  rw [← tuple_agree]
  exact (laws h hn Nat.zero_lt_one (fun _ => htn) (effective_tuple (fun _ => a) ht)).1
    (.inl (htn.lt_or_gt.symm.imp (fun h _ => h) (fun h _ => h)))

theorem UniversalLaws.allSurvivalOmega (laws : UniversalLaws) : AllSurvivalOmega := by
  intro N d m l μ h hn t ht hc
  have := h.prob
  let a : Coordinate N d := (false, ⟨0, h.toSetup.count_pos⟩, ⟨0, h.toSetup.dim_pos⟩)
  rw [← (hasSum_outputLaw m t a).tsum_eq]
  exact (laws.one_reading h hn hc ht a).isOmega

end OAI.MathematicalPhysics.NewtonianGravity.Four
