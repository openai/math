module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Information.Diagonal
public import Mathlib.Probability.ConditionalProbability
import OAI.MathematicalPhysics.NewtonianGravity.Four.Law
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Machines
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.MeasureTheory.Function.Floor

/-!
# Common large readings; shared information

The tails of extreme readings from the simulation and signals estimates.

* Very slow tail of the reference output law (compile programs with large outputs on blocks).
* Its domination of the upper tails of arbitrary readings (computable envelope,
  overlapping intervals). Also a computable rate if the survival probability is computable.
* Matching lower bounds using disjoint signals as in the paper, with machine weights
  enumerated as requests.

See `CommonReadings`, `SharedInfo`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-! ## Common large readings -/

section

variable {N d n : ℕ}

@[expose] public section

/-- The tail `S(h)` of a machine's output weights: the total halting weight producing
word numbers strictly greater than `h`. -/
def PrefixMachine.tail {o : Oracle} (U : PrefixMachine o) (h : ℝ) : ℝ :=
  ∑' i : ℕ, if h < (i : ℝ) then U.mass i else 0

namespace Readings

variable (r : Readings N d n) (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))

/-- Minimum absolute reading (use with nonempty list). -/
def minimum (z : Phase (Fin N) d) : ℝ := ⨅ k, |r.value m k z|

/-- Maximum absolute reading (use with nonempty list). -/
def maximum (z : Phase (Fin N) d) : ℝ := ⨆ k, |r.value m k z|

/-- `C` is one of the three conditioning events: complete ends, normal ends, or survival
through the slab (in the latter case the endpoints should be computable in `o`).
Any prescribed survival interval containing zero and all reading times is treated
by setting the slab to that interval. -/
def Condition (o : Oracle) (m : Mass (Fin N)) (C : Set (Phase (Fin N) d)) : Prop :=
  C = completeEnds m ∨ C = normalEnds m ∨
    (C = r.source m ∧ Comp o r.lo ∧ Comp o r.hi)

variable (o : Oracle) (C : Set (Phase (Fin N) d))

/-- From six bodies on. Constants for each fixed machine and list; we give bounds
for all thresholds (implying the asymptotics of the theorem). -/
structure LargeTails : Prop where
  positive : 0 < μ.real C
  lower (U : PrefixMachine o) : ∃ c > 0, ∀ h,
    c * U.tail h ≤ μ.real (C ∩ {z | h < r.minimum m z})
  upper {U : PrefixMachine o} : U.Universal → ∃ c > 0, ∀ h,
    μ.real (C ∩ {z | h < r.maximum m z}) ≤ c * U.tail h
  diagonal (U : PrefixMachine o) : ∃ c > 0, ∀ w,
    c * U.mass w ≤ μ.real (C ∩ r.agree m w)
  slow (f : ℕ → ℕ) (cf : Comp o f) :
    ∀ᶠ j : ℕ in atTop, 1 / (j : ℝ) < μ.real (C ∩ {z | f j < r.minimum m z})
  moment (a : ℝ) (ha : 0 < a) : ∫⁻ z in C, ENNReal.ofReal (r.minimum m z ^ a) ∂μ = ⊤

/-- Common large readings: conclusions in a given experiment with fixed list and event. -/
structure Tails : Prop where
  event : MeasurableSet C
  meas_minimum : Measurable (r.minimum m)
  meas_maximum : Measurable (r.maximum m)
  large : 6 ≤ N → r.LargeTails m μ o C
  small : N ≤ 5 → ∃ f : ℕ → ℕ, Comp o f ∧ (∀ j, 0 < f j) ∧
    ∀ j : ℕ, 0 < j → μ.real (C ∩ {z | f j < r.maximum m z}) < 1 / (j : ℝ)

end Readings

/-- “Common large readings” (including some estimates used for shared information).
Times and nonzero directions need *not* be computable, and we take all
levels as in the finite readings theorems. -/
def CommonReadings : Prop :=
  ∀ {N d n : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    {r : Readings N d n} {C : Set (Phase (Fin N) d)},
    LevelExperiment m l μ → 0 < n → r.SameSide → r.Condition (volumeOracle m l) m C →
    r.Tails m μ (volumeOracle m l) C

end

/-! ### Slow decay of the reference tail -/

variable {o : Oracle}

namespace PrefixMachine

open Codes

variable {U : PrefixMachine o}

public lemma hasSum_tail (U : PrefixMachine o) (h : ℝ) :
    HasSum (fun i : ℕ => if h < (i : ℝ) then U.mass i else 0) (U.tail h) :=
  (Summable.of_nonneg_of_le (fun i => ite_nonneg (U.mass_nonneg i) le_rfl)
    (fun i => by split; exact le_rfl; exact U.mass_nonneg i) U.hasSum.summable).hasSum

lemma mass_le_tail (U : PrefixMachine o) {h : ℝ} {i : ℕ} (hi : h < i) :
    U.mass i ≤ U.tail h :=
  (ite_eq_left hi).symm.le.trans (le_hasSum (U.hasSum_tail h) i
    (fun j _ => ite_nonneg (U.mass_nonneg j) le_rfl))

public lemma tail_pos (hu : U.Universal) (h : ℝ) : 0 < U.tail h :=
  let ⟨i, hi⟩ := exists_nat_gt h
  (mass_pos U hu i).trans_le (U.mass_le_tail hi)

lemma linear_exp {r : ℝ} (hr : 1 < r) : Tendsto (fun n : ℕ => n / r ^ n) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr

/-- Program an output for each k. We use unary k with blocks growing
as powers of four; while the resulting estimate isn't intended to be sharp,
it suffices even to dominate (log j) / j for the information bound. -/
public lemma slow (hu : U.Universal) {f : ℕ → ℕ} (cf : Comp o f) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, A + Real.log (j + 1) < j * U.tail (f j) := by
  -- Output above all thresholds in block k
  let g k := (∑ j ∈ Finset.range (4 ^ (k + 1)), f j) + 1
  obtain ⟨c, hc, pays⟩ := unary U hu (g := g) (by unfold g; effective)
  have tends : Tendsto (fun k : ℕ =>
      (A + Real.log 4) / 2 ^ k + (k / 2 ^ k) * Real.log 4) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      ((tendsto_const_nhds (x := A + Real.log 4)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).add
        ((linear_exp one_lt_two).mul_const (Real.log 4))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tends.eventually (gt_mem_nhds hc))
  filter_upwards [eventually_ge_atTop (4 ^ K)] with j hj
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by decide)).trans hj) (show 1 < (4 : ℕ) by decide)
  have above : f j < g k := Nat.lt_succ_of_le (Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
  have tail := (pays k).trans (U.mass_le_tail (Nat.cast_lt.mpr above))
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have log := Real.log_le_log (by positivity : 0 < (j : ℝ) + 1)
    (show (j : ℝ) + 1 ≤ 4 ^ (k + 1) by exact_mod_cast hi)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at log
  have le : K ≤ k :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun h =>
      hi.not_ge ((pow_le_pow_right₀ (by decide) h).trans hj)))
  calc
    _ < c * 2 ^ k := by est [log, hK k le, p]
    _ ≤ _ := by
      have big : ((2 : ℝ) ^ k) ^ 2 ≤ j := by rw [pow_right_comm]; norm_num; exact_mod_cast lo
      est [big, tail, hc, p]

end PrefixMachine

/-! ### Upper probabilities

Suppose W is computable on an effectively open domain. We bound its
tail by allocating overlapping intervals to the universal machine.
We also give an effective modulus if the domain mass is computable.
-/

section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma hasSum_restricted {E : ℕ → Set X} (di : Pairwise (Function.onFun Disjoint E))
    (me : ∀ i, MeasurableSet (E i)) (h : ℝ) :
    HasSum (fun i : ℕ => if h < (i : ℝ) then μ.real (E i) else 0)
      (μ.real (⋃ i : ℕ, ⋃ (_ : h < (i : ℝ)), E i)) := by
  refine (hasSum_measureReal ?_ ?_ (measure_ne_top _ _)).congr_fun ?_
  · exact fun i j ne => (di ne).mono (iUnion_subset fun _ => Subset.rfl)
      (iUnion_subset fun _ => Subset.rfl)
  · exact fun i => .iUnion fun _ => me i
  · intro i
    by_cases hi : h < (i : ℝ) <;> simp [hi]

variable [Rep X] [TopologicalSpace X] [TopRep X] [OpensMeasurableSpace X]
  {s : Set X} {W : X → ℝ}

lemma tail_upper [Based X] {U : PrefixMachine o} (hu : U.Universal)
    (hc : Comp o μ) (cs : Comp o s) (cw : CompOn o W s) (nn : ∀ x ∈ s, 0 ≤ W x) :
    ∃ c > 0, ∀ h, μ.real (s ∩ {x | h < W x}) ≤ c * U.tail h := by
  let bin (i : ℕ) := s ∩ {x | (i : ℝ) - 2 < W x ∧ W x < i}
  let w : s → ℝ := fun x => W x
  have cw' : Comp o w := cw
  have cb : Comp o bin := by
    have : Comp o (fun i : ℕ => {x | ∃ hx : x ∈ s,
        (i : ℝ) - 2 < w ⟨x, hx⟩ ∧ w ⟨x, hx⟩ < i}) := by effective
    simp only [w, exists_prop] at this
    exact this
  -- Summability by comparison to two disjoint-cell families
  let cell (a : ℝ) (i : ℕ) := s ∩ W ⁻¹' Ico ((i : ℝ) - a - 1) ((i : ℝ) - a)
  have mc (a i) : MeasurableSet (cell a i) := by
    have mw := cw'.continuous.measurable
    unfold cell
    rw [← Subtype.image_preimage_coe]
    exact cs.isOpen.measurableSet.subtype_image (mw measurableSet_Ico)
  have di (a) : Pairwise (Function.onFun Disjoint (cell a)) := by
    refine Pairwise.of_lt ?_
    intro i j lt
    have le : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    apply disjoint_left.mpr
    rintro x ⟨_, _, hi⟩ ⟨_, lo, _⟩
    est [le, hi, lo]
  have sc a := (hasSum_measureReal (di a) (mc a) (measure_ne_top μ _)).summable
  have sb : Summable (fun i => μ.real (bin i)) := by
    refine .of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => ?_)
      ((sc 0).add (sc 1))
    refine (measureReal_mono ?_).trans (measureReal_union_le (cell 0 i) (cell 1 i))
    rintro x ⟨xs, lo, hi⟩
    rcases le_or_gt ((i : ℝ) - 1) (W x) with le | lt
    · exact .inl ⟨xs, by est [le], by est [hi]⟩
    · exact .inr ⟨xs, by est [lo], lt⟩
  -- Domination by universal weights
  have univ : IsUniversalLaw o U.mass := ⟨U, hu, rfl⟩
  obtain ⟨d, pd, pays, -⟩ := univ.allowance (hc.lower_measureReal cb)
    (fun _ => measureReal_nonneg) sb
  have p : (0 : ℝ) < d := by exact_mod_cast pd
  refine ⟨(d : ℝ)⁻¹, inv_pos.mpr p, fun h => ?_⟩
  -- Cover using cell 0, always with index strictly larger than h
  have sub : s ∩ {x | h < W x} ⊆ ⋃ i : ℕ, ⋃ (_ : h < (i : ℝ)), cell 0 i := by
    rintro x ⟨xs, hx⟩
    let i := ⌊W x⌋₊ + 1
    have lt : W x < (i : ℝ) := by simpa [i] using Nat.lt_floor_add_one (W x)
    refine mem_iUnion₂.mpr ⟨i, lt_trans hx lt, xs, ?_, by simpa using lt⟩
    simpa [i] using Nat.floor_le (nn x xs)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    (hasSum_le ?_ (hasSum_restricted (di 0) (mc 0) h) ((U.hasSum_tail h).mul_left _))
  intro i
  split
  · have sub : cell 0 i ⊆ bin i := by
      rintro x ⟨xs, lo, hi⟩
      exact ⟨xs, by est [lo], by est [hi]⟩
    exact (measureReal_mono sub).trans ((le_inv_mul_iff₀ p).mpr (pays i))
  · exact (mul_zero _).ge

lemma tail_modulus (hc : Comp o μ) (cs : Comp o s) (cw : CompOn o W s)
    (total : Comp o (μ.real s)) :
    ∃ f : ℕ → ℕ, Comp o f ∧ (∀ j, 0 < f j) ∧
      ∀ j : ℕ, 0 < j → μ.real (s ∩ {x | f j < W x}) < 1 / (j : ℝ) := by
  let w (x : s) := W x
  have cw' : Comp o w := cw
  let E (n : ℕ) := {x | ∃ hx : x ∈ s, w ⟨x, hx⟩ < ((n + 1 : ℕ) : ℝ)}
  have ce : Comp o E := by unfold E; effective
  have sub (n) : E n ⊆ s := fun _ hx => hx.choose
  have tends : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real s)) := by
    have mono : Monotone E := fun _ _ le _ ⟨hx, hi⟩ =>
      ⟨hx, hi.trans_le (Nat.cast_le.mpr (Nat.add_le_add_right le 1))⟩
    have iU : ⋃ n, E n = s := Subset.antisymm (iUnion_subset sub) (fun x hx =>
      let ⟨n, hn⟩ := exists_nat_gt (W x)
      mem_iUnion.mpr ⟨n, hx, hn.trans_le (Nat.cast_le.mpr (Nat.le_add_right ..))⟩)
    rw [← iU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)
  have lower := hc.lower_measureReal ce
  have search : Comp o (fun j n : ℕ => μ.real s - 1 / (j + 1) < μ.real (E n)) := by
    effective
    intro x; positivity
  obtain ⟨g, cg, ok⟩ := search.search fun j =>
    (tends.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))).exists
  refine ⟨fun j => g j + 1, by effective, fun _ => Nat.succ_pos _, fun j hj => ?_⟩
  have small := sub_lt_comm.mp (ok j)
  have me := (ce.app (Disc.comp (g j))).isOpen.measurableSet
  rw [← measureReal_sdiff (sub _) me] at small
  have pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  refine lt_of_le_of_lt (measureReal_mono ?_) (small.trans_le (by est [pos]))
  rintro x ⟨hx, hi⟩
  exact ⟨hx, fun ⟨_, lo⟩ => lo.not_gt hi⟩

end

/-! ### Effective envelope

For finite readings in arbitrary directions at arbitrary times it suffices
to compute the maximum of a multiple of phase norm over a fixed computable
slab (on the open survival domain). We will also use this computation of a
running maximum for “Common extreme events”.
-/

variable {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)}

namespace Extremes

@[expose] public section

variable (m : Mass (Fin N)) (t : ℝ)

/-- Terminal value (used only on survival). -/
def terminal (f : Phase (Fin N) d → ℝ) (z : Phase (Fin N) d) : ℝ :=
  f ((m.vf d).flow t z)

/-- Running maximum from s to t (used only on survival). -/
def record (s t : ℝ) (f : Phase (Fin N) d → ℝ) (z : Phase (Fin N) d) : ℝ :=
  ⨆ u : Icc s t, terminal m u f z

end

variable {A : Set (Phase (Fin N) d)} {f : Phase (Fin N) d → ℝ} {s t : ℝ}

public theorem record_spec {z} (cf : Continuous f) (le : s ≤ t)
    (hz : Icc s t ⊆ (m.vf d).times z) :
    (∃ u ∈ Icc s t, record m s t f z = terminal m u f z) ∧
    ∀ u ∈ Icc s t, terminal m u f z ≤ record m s t f z := by
  have cont : ContinuousOn (fun u => terminal m u f z) (Icc s t) :=
    cf.comp_continuousOn (((m.vf d).solvesOn_flow z).continuousOn.mono hz)
  obtain ⟨u, hu, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr le) cont
  have eq : record m s t f z = terminal m u f z :=
    IsGreatest.csSup_eq ⟨⟨⟨u, hu⟩, rfl⟩, forall_mem_range.mpr (fun v => top v.property)⟩
  exact ⟨⟨u, hu, eq⟩, fun _ hv => (top hv).trans_eq eq.symm⟩

public theorem comp_record (cm : Comp o m) (cf : Comp o f)
    (cs : Comp o s) (ct : Comp o t) (le : s ≤ t)
    (ha : ∀ z ∈ A, Icc s t ⊆ (m.vf d).times z) :
    CompOn o (record m s t f) A := by
  have spec (z : A) := record_spec cf.continuous le (ha z z.property)
  apply Comp.of_cuts
  · refine Comp.of_iff₂ (q := fun z q => ∃ u ∈ uIcc s t,
      ∃ _ : u ∈ (m.vf d).times z, (q : ℝ) < terminal m u f z) ?_ ?_
    · intro z q
      obtain ⟨⟨u, hu, e⟩, top⟩ := spec z
      rw [real_lower, uIcc_of_le le]
      exact ⟨fun lt => ⟨u, hu, ha z z.property hu, lt.trans_eq e⟩,
        fun ⟨_, hv, _, lt⟩ => lt.trans_le (top _ hv)⟩
    unfold terminal
    effective
    exact fun z => z.property
  · refine Comp.of_iff₂ (q := fun z q => ∀ u ∈ Icc s t,
      ∃ _ : u ∈ (m.vf d).times z, terminal m u f z < (q : ℝ)) ?_ ?_
    · intro z q
      obtain ⟨⟨u, hu, e⟩, top⟩ := spec z
      rw [real_upper]
      exact ⟨fun lt v hv => ⟨ha z z.property hv, (top v hv).trans_lt lt⟩,
        fun h => e.trans_lt (h u hu).choose_spec⟩
    unfold terminal
    effective
    exact fun z => z.property

end Extremes

/-! ### Conditioning and slabs -/

variable {C : Set (Phase (Fin N) d)} {r : Readings N d n}

namespace Readings.Condition

lemma measurable (h : r.Condition o m C) : MeasurableSet C := by
  rcases h with rfl | rfl | ⟨rfl, -⟩
  · exact measurableSet_completeEnds
  · exact measurableSet_normalEnds
  · exact (r.isOpen_source m).measurableSet

lemma slab (h : r.Condition o m C) (setup : Setup m d) :
    ∃ q : Readings N d 1, q.Effective o ∧ C ⊆ q.source m ∧
      Icc r.lo r.hi ⊆ Icc q.lo q.hi := by
  obtain ⟨s, t, cs, ct, through, sub⟩ : ∃ s t, Comp o s ∧ Comp o t ∧
      C ⊆ (m.vf d).source s ∩ (m.vf d).source t ∧ Icc r.lo r.hi ⊆ Icc s t := by
    rcases or_assoc.symm.mp h with ends | ⟨rfl, cs, ct⟩
    · have inc : C ⊆ completeEnds m := ends.elim
        (fun e => e.subset) (fun e => e.subset.trans normalEnds_subset_completeEnds)
      obtain ⟨s, hs⟩ := exists_rat_lt r.lo
      obtain ⟨t, ht⟩ := exists_rat_gt r.hi
      exact ⟨s, t, by effective, by effective,
        inc.trans (subset_inter (completeEnds_subset_source _) (completeEnds_subset_source _)),
        Icc_subset_Icc hs.le ht.le⟩
    · exact ⟨_, _, cs, ct, Subset.rfl, Subset.rfl⟩
  have h0 := sub r.span
  let e : Fin 1 → Coordinate N d :=
    fun _ => (false, ⟨0, setup.count_pos⟩, ⟨0, setup.dim_pos⟩)
  have eff := effective_tuple e (o := o) (t := 0) (by effective)
  exact ⟨{ tuple 0 e with lo := s, hi := t, span := h0, enclosed := fun _ => h0 },
    ⟨cs, ct, eff.time, eff.dir⟩, through, sub⟩

open Extremes

/-- A nonnegative envelope on the larger slab, using only an integer
bound `K` on direction norms. -/
lemma envelope (h : r.Condition o m C) (hn : 0 < n)
    (setup : Setup m d) (cm : Comp o m) :
    ∃ q : Readings N d 1, q.Effective o ∧ ∃ W : Phase (Fin N) d → ℝ,
      CompOn o W (q.source m) ∧ (∀ z ∈ q.source m, 0 ≤ W z) ∧
      ∀ h, C ∩ {z | h < r.maximum m z} ⊆ q.source m ∩ {z | h < W z} := by
  obtain ⟨q, cq, inc, sub⟩ := slab h setup
  have le : q.lo ≤ q.hi := q.span.1.trans q.span.2
  have live (z) (hz : z ∈ q.source m) : Icc q.lo q.hi ⊆ (m.vf d).times z :=
    fun _ ht => q.through m ht hz
  obtain ⟨b, hb⟩ := (finite_range fun k => ‖r.dir k‖).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt b
  let f (x : Phase (Fin N) d) := K * ‖x‖
  have cf : Comp o f := by unfold f; effective
  refine ⟨q, cq, _, comp_record cm cf cq.lo cq.hi le live, ?_, ?_⟩
  · intro z hz
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      ((record_spec cf.continuous le (live z hz)).2 _ q.span)
  have bound (k) (x) : |r.read k x| ≤ f x := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((hb ⟨k, rfl⟩).trans hK.le) ((norm_le_pi_norm _ _).trans ?_)
      (norm_nonneg _) (Nat.cast_nonneg _))
    split
    · exact le_max_right ..
    · exact le_max_left ..
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rintro h z ⟨hz, hi⟩
  exact ⟨inc hz, hi.trans_le (ciSup_le fun k =>
    (bound k _).trans ((record_spec cf.continuous le (live z (inc hz))).2 _ (sub (r.enclosed k))))⟩

end Readings.Condition

/-! ### Lower probabilities -/

open Decoder

lemma decode_le (x : ℝ) : (decode x : ℝ) ≤ |x| := by
  refine le_trans (Nat.cast_le.mpr ((label_le_log _).trans ?_)) (Nat.floor_le (abs_nonneg _))
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_self ..).trans ((Nat.log_le_self ..).trans (Nat.log_le_self ..))

lemma lower_tail [IsFiniteMeasure μ] (hn : 0 < n) (me : MeasurableSet C)
    {U : PrefixMachine o} {c : ℝ}
    (pay : ∀ w, c * U.mass w ≤ μ.real (C ∩ r.agree m w)) (h : ℝ) :
    c * U.tail h ≤ μ.real (C ∩ {z | h < r.minimum m z}) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let E w := C ∩ r.agree m w
  have di : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ ne => (r.disjoint_event m (fun e => ne (congrFun e ⟨0, hn⟩))).mono
      inter_subset_right inter_subset_right
  refine (hasSum_le ?_ ((U.hasSum_tail h).mul_left c)
    (hasSum_restricted di (fun _ => me.inter (r.measurableSet_event m _)) h)).trans
      (measureReal_mono ?_)
  · intro w
    split
    · exact pay w
    · exact (mul_zero _).le
  · refine iUnion₂_subset fun w lt => ?_
    rintro z ⟨hc, _, hz⟩
    exact ⟨hc, lt.trans_le (le_ciInf fun k => (show _ = w from hz k) ▸ decode_le _)⟩

lemma moment {X : Type} [MeasurableSpace X] {μ : Measure X} {L : X → ℝ} {s : Set X}
    (me : MeasurableSet s) (ml : Measurable L)
    (slow : ∀ᶠ j : ℕ in atTop, 1 / (j : ℝ) < μ.real (s ∩ {x | 2 ^ j < L x}))
    (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in s, ENNReal.ofReal (L x ^ a) ∂μ = ⊤ := by
  let b := (2 : ℝ) ^ a
  have hb : 1 < b := Real.one_lt_rpow one_lt_two ha
  have bp : 0 < b := zero_lt_one.trans hb
  have tends : Tendsto (fun j : ℕ => j / b ^ j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨PrefixMachine.linear_exp hb, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with j hj using
      div_pos ((Nat.cast_pos (α := ℝ)).mpr hj) (pow_pos bp _)
  refine top_unique (le_of_tendsto
    (ENNReal.tendsto_ofReal_atTop.comp tends.inv_tendsto_nhdsGT_zero) ?_)
  filter_upwards [slow] with j big
  let E := s ∩ {x | 2 ^ j < L x}
  calc
    ENNReal.ofReal ((j / b ^ j)⁻¹) ≤ ∫⁻ _x in E, ENNReal.ofReal (b ^ j) ∂μ := by
      rw [setLIntegral_const, inv_div, div_eq_mul_one_div, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal big.le).trans ENNReal.ofReal_toReal_le) _
    _ ≤ ∫⁻ x in E, ENNReal.ofReal (L x ^ a) ∂μ :=
      setLIntegral_mono' (me.inter (ml measurableSet_Ioi)) fun _ hx =>
        ENNReal.ofReal_le_ofReal ((Real.rpow_pow_comm zero_le_two a j).le.trans
          (Real.rpow_le_rpow (by positivity) (le_of_lt hx.2) ha.le))
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-! ### Common large readings -/

public theorem commonReadings (short : ShortLaws) (signals : Signals) :
    CommonReadings := by
  intro N d n m l μ r C exp hn side cond
  have := exp.prob
  have me := cond.measurable
  have ml : Measurable (r.minimum m) := .iInf fun k => (r.measurable_value m k).norm
  have mf : Measurable (r.maximum m) := .iSup fun k => (r.measurable_value m k).norm
  have cm := Comp.volumeOracle_masses m l
  obtain ⟨q, cq, W, cw, nn, sub⟩ := cond.envelope hn exp.toSetup cm
  have cs := cq.source cm
  let B := volumeOracle m l
  refine ⟨me, ml, mf, fun big => ?_, fun small => ?_⟩
  · have sg : SignalsAt m l μ r.time r.dir := signals exp big hn side r.nonzero
    have diag (U : PrefixMachine B) :
        ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (C ∩ r.agree m w) := by
      have paid : ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.agree m w) :=
        sg.consensus (r := r) U
      obtain ⟨c, hc, pay⟩ := paid
      refine ⟨c, hc, fun w => (pay w).trans (measureReal_mono ?_)⟩
      rintro z ⟨hz, hw⟩
      refine ⟨?_, hw⟩
      rcases cond with rfl | rfl | ⟨rfl, -⟩
      · exact normalEnds_subset_completeEnds hz
      · exact hz
      · exact hw.1
    let prob h := μ.real (C ∩ {z | h < r.minimum m z})
    have lower (U : PrefixMachine B) : ∃ c > 0, ∀ h, c * U.tail h ≤ prob h :=
      let ⟨c, hc, pay⟩ := diag U; ⟨c, hc, lower_tail hn me pay⟩
    obtain ⟨U, univ, -⟩ := Codes.universal
    obtain ⟨c, hc, pays⟩ := lower (U B)
    have slow (f : ℕ → ℕ) (cf : Comp B f) :
        ∀ᶠ j : ℕ in atTop, 1 / (j : ℝ) < prob (f j) := by
      filter_upwards [PrefixMachine.slow (univ B) cf c⁻¹, eventually_gt_atTop 0] with j gt hj
      est [gt, hc, pays (f j), Real.log_nonneg (show 1 ≤ (j : ℝ) + 1 by est),
        (Nat.cast_pos (α := ℝ)).mpr hj]
    refine ⟨?_, lower, ?_, diag, slow, moment me ml ?_⟩
    · exact (mul_pos hc (PrefixMachine.tail_pos (univ B) 0)).trans_le
        ((pays 0).trans (measureReal_mono inter_subset_left))
    · intro V hv
      obtain ⟨d', hd', upper⟩ := tail_upper hv exp.comp cs cw nn
      exact ⟨d', hd', fun h => (measureReal_mono (sub h)).trans (upper h)⟩
    · simpa only [prob, Nat.cast_pow, Nat.cast_ofNat] using slow (fun j => 2 ^ j) (by effective)
  · have total := (short exp small zero_lt_one cq).2.2.2.1
    obtain ⟨f, cf, pos, rate⟩ := tail_modulus exp.comp cs cw total
    exact ⟨f, cf, pos, fun j hj => (measureReal_mono (sub _)).trans_lt (rate j hj)⟩

end

@[expose] public section

namespace Information

/-! ### Extracting shared bits from decoded words

As in the manuscript, using a particular lower-c.e. coded sublaw (and universality).
For convenience use pairing: word number `Nat.pair j k` codes a block number `j` and
the `j`-bit number `k`. The sublaw selects `j` according to output number of a universal
machine and then a uniform `k`. Thus each shared string of `n` low bits has probability
at least a constant times `2^(-n)` times the machine output tail at `n`.
-/

private def bits (n a : ℕ) : Bits n :=
  ⟨a.unpair.2 % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

private lemma mass_spread {o : Oracle} {M : ℕ → ℝ} (hu : IsUniversalLaw o M) :
    ∃ d > 0, ∀ j k, k < 2 ^ j → d * (M j / 2 ^ j) ≤ M (Nat.pair j k) := by
  obtain ⟨t, _, hs⟩ := hu.hasSum
  have h : Comp o (fun n ↦ lower (spread M (fun j ↦ 2 ^ j) n)) := by
    have := hu.comp_lower
    unfold spread
    simp_rw [apply_ite lower]
    effective
    · intro; positivity
    · exact fun _ ↦ hu.nonneg _
    · intro; positivity
  obtain ⟨d, hd, hdom, _⟩ := hu.allowance h (spread_nonneg hu.nonneg)
    (spread_sum hu.nonneg (fun _ ↦ by positivity) hs).summable
  refine ⟨d, by exact_mod_cast hd, fun j k hk ↦ ?_⟩
  have hh := hdom (Nat.pair j k)
  rw [spread_pair hk] at hh
  push_cast at hh
  exact hh

private lemma pack {Z ι : Type} [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ]
    (S : ι → Set Z) (hd : Pairwise (Function.onFun Disjoint S))
    {B : Set Z} (hb : ∀ j, S j ⊆ B) {p : ι → ℝ} {t : ℝ} (hs : HasSum p t)
    (hle : ∀ j, p j ≤ μ.real (S j)) : t ≤ μ.real B := by
  apply le_of_tendsto hs
  refine Eventually.of_forall (fun s ↦ ?_)
  refine (Finset.sum_le_sum (fun j _ ↦ hle j)).trans ?_
  rw [← measureReal_biUnion_finset (hd.set_pairwise _) (fun _ _ ↦ .of_discrete)]
  exact measureReal_mono (iUnion₂_subset fun j _ ↦ hb j)

private lemma extract {ν : Measure (ℕ × ℕ)} [IsFiniteMeasure ν]
    {M : ℕ → ℝ} {o : Oracle} (hu : IsUniversalLaw o M)
    {c : ℝ} (hc : 0 < c) (h : ∀ a, c * M a ≤ ν.real {(a, a)}) :
    ∃ c' > 0, ∀ n (i : Bits n), c' * (∑' j : Ioi n, M j) / 2 ^ n ≤
      ν.real {x | bits n x.1 = i ∧ bits n x.2 = i} := by
  obtain ⟨d, hd, hm⟩ := mass_spread hu
  obtain ⟨_, _, hs⟩ := hu.hasSum
  refine ⟨c * d, mul_pos hc hd, fun n i ↦ ?_⟩
  have hs' : Summable (fun j : Ioi n ↦ M j) := hs.summable.subtype _
  refine pack (fun j : Ioi n ↦ {x | (bits n x.1 = i ∧ bits n x.2 = i) ∧ x.1.unpair.1 = j.1})
    ?_ (fun _ _ h ↦ h.1) ((hs'.hasSum.mul_left _).div_const _) ?_
  · exact fun _ _ ne ↦ disjoint_left.mpr fun _ hx hy ↦
      ne (Subtype.ext (hx.2.symm.trans hy.2))
  rintro ⟨j, hj⟩
  change n < j at hj
  let a (k : Bits (j - n)) := Nat.pair j (i + 2 ^ n * k)
  have he : (2 : ℕ) ^ j = 2 ^ n * 2 ^ (j - n) := by
    rw [← pow_add, Nat.add_sub_of_le hj.le]
  have hs'' : HasSum (fun _ : Bits (j - n) ↦ c * (d * (M j / 2 ^ j))) (c * d * M j / 2 ^ n) := by
    have he' : (2 : ℝ) ^ j = 2 ^ n * 2 ^ (j - n) := by exact_mod_cast he
    convert hasSum_fintype (f := fun _ : Bits (j - n) ↦ c * (d * (M j / 2 ^ j))) using 1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, he']
    field_simp
  refine pack (fun k ↦ {(a k, a k)}) ?_ ?_ hs'' ?_
  · intro k l ne
    rw [Function.onFun, disjoint_singleton]
    simpa [a, Fin.ext_iff] using ne
  · intro k
    have ha : bits n (a k) = i := by
      ext
      simp [a, bits, Nat.mod_eq_of_lt i.isLt]
    exact singleton_subset_iff.mpr ⟨⟨ha, ha⟩, by simp [a]⟩
  · intro k
    refine (mul_le_mul_of_nonneg_left (hm j _ ?_) hc.le).trans (h (a k))
    rw [he]
    have := Nat.mul_le_mul_left (2 ^ n) k.isLt
    rw [Nat.mul_succ] at this
    omega

/-! ### Application -/

/-- Observer keeps either the integer part of the absolute reading, or the decoded
word (represented by its number). -/
def observation : Bool → ℝ → ℕ
  | false => fun x ↦ ⌊|x|⌋₊
  | true => Decoder.decode

private lemma measurable_observation (b : Bool) : Measurable (observation b) := by
  cases b
  · exact continuous_id.abs.measurable.nat_floor
  · exact Decoder.measurable_decode

private lemma floor_observation (b : Bool) (x : ℝ) :
    observation b ⌊|x|⌋₊ = observation b x := by
  cases b
  · simp [observation]
  · exact Decoder.decode_floor x

private lemma decoder_factor (b : Bool) :
    ∃ g : ℕ → ℕ, ∀ x, g (observation b x) = Decoder.decode x := by
  cases b
  · exact ⟨fun n ↦ Decoder.decode n, Decoder.decode_floor⟩
  · exact ⟨id, fun _ ↦ rfl⟩

end Information

open ProbabilityTheory Information

def SharedInfo : Prop :=
  ∀ {N d n : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    {r : Readings N d n} {C : Set (Phase (Fin N) d)}
    {U : PrefixMachine (volumeOracle m l)},
    LevelExperiment m l μ → 6 ≤ N → r.SameSide → r.Condition (volumeOracle m l) m C →
    U.Universal → ∀ (i j : Fin n) (b b' : Bool),
      Conclusion μ[|C] (observation b ∘ r.value m i)
        (observation b' ∘ r.value m j) (fun k ↦ U.tail k)

theorem sharedInfo (tails : CommonReadings) : SharedInfo := by
  intro N d n m l μ r C U hμ hN hr hC hu i j b b'
  have ht := tails hμ i.pos hr hC
  have hp := (ht.large hN).positive
  have := hμ.prob
  have : IsProbabilityMeasure μ[|C] :=
    cond_isProbabilityMeasure (by exact (ENNReal.toReal_pos_iff.mp hp).1.ne')
  have prob (A) : μ[|C].real A = (μ.real C)⁻¹ * μ.real (C ∩ A) := by
    rw [measureReal_def, cond_apply ht.event, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  have meas (b i) := (measurable_observation b).comp (r.measurable_value m i)
  have inv := inv_pos.mpr hp
  refine conclusion (meas b i).aemeasurable (meas b' j).aemeasurable
    (fun _ ↦ (PrefixMachine.tail_pos hu _).le)
    ((PrefixMachine.slow hu Comp.id 2).mono fun _ lt => lt.le) ?_ ?_
  · obtain ⟨c, hc, h⟩ := (ht.large hN).upper hu
    refine ⟨(μ.real C)⁻¹ * c, mul_pos inv hc, Eventually.of_forall (fun k ↦
      ⟨(Finset.range (k + 1)).image (fun n : ℕ ↦ observation b n),
        Finset.card_image_le.trans (by simp), ?_⟩)⟩
    rw [prob, mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((measureReal_mono (inter_subset_inter_right _ ?_)).trans (h k))
      inv.le
    intro z hz
    change (k : ℝ) < r.maximum m z
    refine lt_of_not_ge fun hmax ↦ hz ?_
    have hx : |r.value m i z| ≤ (k : ℝ) :=
      (le_ciSup (finite_range _).bddAbove i).trans hmax
    have hf : ⌊|r.value m i z|⌋₊ ≤ k :=
      Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (abs_nonneg _)).trans hx)
    exact Finset.mem_image.mpr
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hf), floor_observation b _⟩
  · obtain ⟨c, hc, hdiag⟩ := (ht.large hN).diagonal U
    let F z := (Decoder.decode (r.value m i z), Decoder.decode (r.value m j z))
    have hF : Measurable F := (meas true i).prodMk (meas true j)
    have hl a : ((μ.real C)⁻¹ * c) * U.mass a ≤ (μ[|C].map F).real {(a, a)} := by
      rw [mul_assoc, map_measureReal_apply hF .of_discrete, prob]
      refine mul_le_mul_of_nonneg_left ((hdiag a).trans (measureReal_mono ?_)) inv.le
      exact inter_subset_inter_right _ fun z hz ↦ Prod.ext (hz.2 i) (hz.2 j)
    obtain ⟨d, hd, h⟩ := extract ⟨U, hu, rfl⟩ (mul_pos inv hc) hl
    obtain ⟨g, hg⟩ := decoder_factor b
    obtain ⟨g', hg'⟩ := decoder_factor b'
    refine ⟨d, hd, fun k ↦ ⟨bits k ∘ g, bits k ∘ g', fun a ↦ ?_⟩⟩
    have he : U.tail k = ∑' j : Ioi k, U.mass j := by
      rw [PrefixMachine.tail, tsum_subtype]
      exact tsum_congr fun _ ↦ by simp [indicator]
    rw [he]
    refine (h k a).trans ?_
    rw [map_measureReal_apply hF .of_discrete]
    simp only [Function.comp_apply, hg, hg']
    exact le_rfl

end

end OAI.MathematicalPhysics.NewtonianGravity.Four
