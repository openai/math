module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
import Mathlib.MeasureTheory.Function.Floor
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Real

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

namespace Decoder

open Filter

section

/-- Band edge `2^(2^j)`. Only `j ≥ 1` are actual decoding thresholds. -/
def edge (j : ℕ) : ℝ := 2 ^ (2 ^ j : ℕ)

/-- The (scalar) readings strictly inside band `j`. Band 0 refers to `|x| < 4`. -/
def openBand (j : ℕ) : Set ℝ :=
  {x | (j = 0 ∨ edge j < |x|) ∧ |x| < edge (j + 1)}

/-- Index of the band (`index_eq_iff`). -/
def index (x : ℝ) : ℕ :=
  Nat.log 2 (Nat.log 2 ⌊|x|⌋₊)

/-- Word number assigned to band `j`: the number of factors of 2 in `j` when
`j ≥ 1`, and 0 when `j = 0`. -/
def label (j : ℕ) : ℕ := padicValNat 2 j

/-- Apply the decoder to a reading. -/
def decode (x : ℝ) : ℕ := label (index x)

variable {j : ℕ} {x : ℝ}

lemma edge_one : edge 1 = 4 := by norm_num [edge]
lemma edge_pos (j : ℕ) : 0 < edge j := pow_pos zero_lt_two _

lemma isOpen_openBand (j : ℕ) : IsOpen (openBand j) :=
  (isOpen_const.union (isOpen_lt continuous_const continuous_abs)).inter
    (isOpen_lt continuous_abs continuous_const)

lemma label_zero : label 0 = 0 := padicValNat_zero_right 2

lemma index_lt_iff (hj : j ≠ 0) : index x < j ↔ |x| < edge j := by
  have log_lt {n k : ℕ} (h : k ≠ 0) : Nat.log 2 n < k ↔ n < 2 ^ k :=
    ⟨Nat.lt_pow_of_log_lt one_lt_two, Nat.log_lt_of_lt_pow' h⟩
  rw [index, log_lt hj, log_lt (NeZero.ne _), Nat.floor_lt (abs_nonneg _),
    Nat.cast_pow, Nat.cast_ofNat, edge]

lemma index_eq_iff :
    index x = j ↔ (j = 0 ∨ edge j ≤ |x|) ∧ |x| < edge (j + 1) := by
  rw [← index_lt_iff (Nat.succ_ne_zero j), Nat.lt_succ_iff, ge_antisymm_iff]
  apply and_congr_left
  intro _
  by_cases hj : j = 0
  · simp [hj]
  rw [← not_lt, index_lt_iff hj, not_lt, or_iff_right hj]

lemma index_eq_of_open (h : x ∈ openBand j) : index x = j :=
  index_eq_iff.mpr ⟨h.1.imp_right le_of_lt, h.2⟩

lemma in_openBand (h : ∀ n, n ≠ 0 → |x| ≠ edge n) : x ∈ openBand (index x) := by
  obtain ⟨hx, hx'⟩ := (index_eq_iff (x := x)).mp rfl
  refine ⟨?_, hx'⟩
  by_cases hx0 : index x = 0
  · exact .inl hx0
  exact .inr ((hx.resolve_left hx0).lt_of_ne (h _ hx0).symm)

lemma decode_eq_of_open (h : x ∈ openBand j) : decode x = label j :=
  congrArg label (index_eq_of_open h)

/-- Decoder rule, first case. -/
lemma decode_eq_zero (h : |x| < 4) : decode x = 0 := by
  rw [← label_zero]
  exact decode_eq_of_open ⟨.inl rfl, edge_one.symm ▸ h⟩

/-- Decoder rule, second case. -/
lemma decode_eq (lo : edge j ≤ |x|) (hi : |x| < edge (j + 1)) :
    decode x = label j :=
  congrArg label (index_eq_iff.mpr ⟨.inr lo, hi⟩)

/-- Only the integer part of the magnitude is needed. -/
lemma decode_floor (x : ℝ) : decode ⌊|x|⌋₊ = decode x := by
  simp [decode, index]

lemma measurable_index : Measurable index :=
  (measurable_of_countable (fun n => Nat.log 2 (Nat.log 2 n))).comp
    continuous_abs.measurable.nat_floor

lemma measurable_decode : Measurable decode :=
  (measurable_of_countable label).comp measurable_index

end

/-! ### Recurrence and effectiveness -/

lemma label_le_log (j : ℕ) : label j ≤ j.log2 := by
  by_cases h : j = 0
  · rw [h, label_zero]; exact Nat.zero_le _
  exact (Nat.le_log2 h).mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero h) pow_padicValNat_dvd)

lemma label_at (w s : ℕ) : label (2 ^ w * (2 * s + 1)) = w := by
  have ho : ¬2 ∣ 2 * s + 1 := by omega
  rw [label, padicValNat.mul (NeZero.ne _) (Nat.succ_ne_zero _),
    padicValNat.pow, padicValNat_self, mul_one,
    padicValNat.eq_zero_of_not_dvd ho, add_zero]

lemma le_encode (w s : ℕ) : s ≤ 2 ^ w * (2 * s + 1) :=
  le_trans (show s ≤ 2 * s + 1 by omega) (Nat.le_mul_of_pos_left _ (NeZero.pos _))

/-- Each word recurs in arbitrarily distant bands. -/
lemma frequently_label (w : ℕ) : ∃ᶠ j in atTop, label j = w :=
  frequently_atTop.mpr fun s => ⟨_, le_encode w s, label_at ..⟩

/-- A bounded algorithm for the label. -/
lemma label_eq_sum (j : ℕ) :
    label j = ∑ i ∈ Finset.range j.log2, (if 2 ^ (i + 1) ∣ j then 1 else 0) := by
  by_cases h : j = 0
  · rw [h, label_zero, Nat.log2_zero, Finset.range_zero, Finset.sum_empty]
  rw [label]
  have hle : padicValNat 2 j ≤ j.log2 := label_le_log _
  have heq : {i ∈ Finset.range j.log2 | 2 ^ (i + 1) ∣ j} = Finset.range (padicValNat 2 j) := by
    ext
    rw [Finset.mem_filter, Finset.mem_range, padicValNat_dvd_iff_le h, Finset.mem_range]
    exact ⟨fun h' => h'.2, fun h' => ⟨h'.trans_le hle, h'⟩⟩
  rw [Finset.sum_boole, heq, Finset.card_range, Nat.cast_id]

@[effective] lemma comp_label {o : Oracle} : Comp o label := by
  rw [funext label_eq_sum]
  effective

@[effective] lemma comp_edge {o : Oracle} : Comp o edge := by unfold edge; effective

@[effective] lemma comp_openBand {o : Oracle} : Comp o openBand := by
  unfold openBand
  effective

end Decoder

open MeasureTheory

/-! ## The one-reading experiment -/

section

/-- Choice of reading: any Cartesian component of position or velocity of any particle.
`false` for position, `true` for velocity. -/
abbrev Coordinate (N d : ℕ) := Bool × Fin N × Fin d

variable {N d : ℕ}

def Coordinate.read (a : Coordinate N d) (x : Phase (Fin N) d) : ℝ :=
  (if a.1 then x.2 else x.1) a.2.1 a.2.2

/-- Reading (raw observation) at time `t`. Used on ordinary survivors. -/
def reading (m : Mass (Fin N)) (t : ℝ) (a : Coordinate N d)
    (z : Phase (Fin N) d) : ℝ :=
  a.read ((m.vf d).flow t z)

/-- The event that word number `w` is output. -/
def outputEvent (m : Mass (Fin N)) (t : ℝ) (a : Coordinate N d)
    (w : ℕ) : Set (Phase (Fin N) d) :=
  (m.vf d).source t ∩ {z | Decoder.decode (reading m t a z) = w}

/-- Weights of the outputs, indexed by word number. No conditioning on survival. -/
def outputLaw (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))
    (t : ℝ) (a : Coordinate N d) (w : ℕ) : ℝ :=
  μ.real (outputEvent m t a w)

end

/-! ## Finite lists -/

open scoped RealInnerProductSpace

/-- Computability in total variation: finite tables of rational weights, with
certified total absolute error (the keys should be treated as a set,
i.e., discard duplicate keys). For use with discrete represented objects `α`. -/
def TVEffective (o : Oracle) {α : Type} [Rep α] (p : α → ℝ) : Prop :=
  ∃ (keys : ℕ → List α) (weight : ℕ → α → ℚ), Comp o keys ∧ Comp o weight ∧
    (∀ j w, 0 ≤ weight j w) ∧ (∀ j w, w ∉ keys j → weight j w = 0) ∧
    ∀ j, ∃ ε < 2⁻¹ ^ j, HasSum (fun w => |p w - (weight j w : ℝ)|) ε

/-- List of readings with horizons `lo ≤ 0 ≤ hi`. -/
structure Readings (N d n : ℕ) where
  lo : ℝ
  hi : ℝ
  span : 0 ∈ Set.Icc lo hi
  time : Fin n → ℝ
  enclosed : ∀ k, time k ∈ Set.Icc lo hi
  body : Fin n → Fin N
  velocity : Fin n → Bool
  dir : Fin n → V d
  nonzero : ∀ k, dir k ≠ 0

namespace Readings

variable {N d n : ℕ} (r : Readings N d n)

structure Effective (o : Oracle) : Prop where
  lo : Comp o r.lo
  hi : Comp o r.hi
  time : Comp o r.time
  dir : Comp o r.dir

def SameSide : Prop := (∀ k, 0 < r.time k) ∨ (∀ k, r.time k < 0)

def read (k : Fin n) (x : Phase (Fin N) d) : ℝ :=
  ⟪r.dir k, (if r.velocity k then x.2 else x.1) (r.body k)⟫

variable (m : Mass (Fin N))

/-- Survival through the slab. -/
def source : Set (Phase (Fin N) d) :=
  (m.vf d).source r.lo ∩ (m.vf d).source r.hi

def value (k : Fin n) (z : Phase (Fin N) d) : ℝ :=
  r.read k ((m.vf d).flow (r.time k) z)

/-- Output event for a tuple of word numbers. -/
def event (u : Fin n → ℕ) : Set (Phase (Fin N) d) :=
  r.source m ∩ {z | ∀ k, Decoder.decode (r.value m k z) = u k}

/-- Output event in the consensus experiment, which requires agreement. -/
def agree (w : ℕ) : Set (Phase (Fin N) d) :=
  r.event m (fun _ => w)

variable (μ : Measure (Phase (Fin N) d))

/-- Weights, not conditioned on survival or agreement. -/
def law (u : Fin n → ℕ) : ℝ := μ.real (r.event m u)

def consensus (w : ℕ) : ℝ := μ.real (r.agree m w)

def Nonzero : Prop := ∀ k, r.time k ≠ 0

def Straddles : Prop := (∃ k, r.time k < 0) ∧ (∃ k, 0 < r.time k)

/-- Tuple with one word in the past and one word in the future. -/
def split (p : ℕ × ℕ) (k : Fin n) : ℕ :=
  if r.time k < 0 then p.1 else p.2

/-- Weights in "Past and future". -/
def pairLaw (p : ℕ × ℕ) : ℝ := r.law m μ (r.split p)

end Readings

/-! ## Results -/

/-- Finite readings through five bodies. -/
def ShortLaws : Prop :=
  ∀ {N d n : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
  LevelExperiment m l μ → N ≤ 5 → ∀ {r : Readings N d n}, 0 < n →
  r.Effective (volumeOracle m l) →
    let B := volumeOracle m l
    TVEffective B (r.law m μ) ∧
    TVEffective B (r.consensus m μ) ∧
    Comp B (μ.real (⋃ w, r.agree m w)) ∧ Comp B (μ.real (r.source m)) ∧
    (μ.real (r.source m) = 1 ∨ N = 2 ∧ d = 2 ∧ ∃ E, l = .joint E 0)

/-- Universality, including with prescribed integrals and with agreement.
In the two-list assertion, `g` unpairs past and future words (e.g. `Nat.unpair`);
even computable injections work here. -/
def UniversalLaws : Prop :=
  ∀ {N d n : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
  LevelExperiment m l μ → 6 ≤ N → ∀ {r : Readings N d n}, 0 < n → r.Nonzero →
  r.Effective (volumeOracle m l) →
    let B := volumeOracle m l
    ((r.SameSide ∨ Varying l) → IsUniversalLaw B (r.consensus m μ)) ∧
    (Varying l → r.Straddles → ∀ {g : ℕ → ℕ × ℕ},
      Comp B g → Function.Injective g → IsUniversalLaw B (r.pairLaw m μ ∘ g)) ∧
    IsOmega B (μ.real (r.source m))

/-- Survival probability is Ω, for all levels in the effective experiment. -/
def AllSurvivalOmega : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
  LevelExperiment m l μ → 6 ≤ N →
    ∀ {t : ℝ}, t ≠ 0 → Comp (volumeOracle m l) t →
      IsOmega (volumeOracle m l) (μ.real ((m.vf d).source t))

/-! ## Complete ends and normal ends -/

open Set

variable {N d n : ℕ}

section

/-- Two complete ends. -/
def completeEnds (m : Mass (Fin N)) : Set (Phase (Fin N) d) :=
  {z | (m.vf d).times z = univ}

/-- Two normal ends. -/
def normalEnds (m : Mass (Fin N)) : Set (Phase (Fin N) d) :=
  {z | ∀ s, m.Normal s z}

variable {m : Mass (Fin N)}

lemma mem_completeEnds {z : Phase (Fin N) d} :
    z ∈ completeEnds m ↔ ∀ s, (m.vf d).life s z = ⊤ := by
  constructor
  · intro h s
    exact (m.vf d).life_top_iff.mpr fun _ _ => (show (m.vf d).times z = _ from h).symm ▸ mem_univ _
  · intro h
    refine eq_univ_of_forall fun t => ?_
    rw [VF.mem_times_iff, VF.Tplus, VF.Tminus, h, h]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

lemma measurableSet_completeEnds : MeasurableSet (completeEnds (d := d) m) := by
  rw [show completeEnds (d := d) m = {z | ∀ s, (m.vf d).life s z = ⊤} from
    ext fun _ => mem_completeEnds, ofPred_forall]
  exact .iInter fun s => (m.vf d).measurable_life s (measurableSet_singleton _)

lemma measurableSet_normalEnds : MeasurableSet (normalEnds (d := d) m) := by
  rw [normalEnds, ofPred_forall]
  exact .iInter m.measurableSet_normal

lemma completeEnds_subset_source (t) : completeEnds m ⊆ (m.vf d).source t :=
  fun z (h : (m.vf d).times z = univ) => show t ∈ (m.vf d).times z from h.symm ▸ mem_univ _

lemma normalEnds_subset_completeEnds : normalEnds (d := d) m ⊆ completeEnds m :=
  fun _ h => mem_completeEnds.mpr fun s => (h s).2.1

end

/-! ## Signals -/

open Decoder

/-- Ordinary and normal at both ends, and producing specified large readings at each
requested time. The first word is for the past, the second for the future. -/
def bothSignalEvent (m : Mass (Fin N))
    (time : Fin n → ℝ) (dir : Fin n → V d)
    (s : ℕ) (w : ℕ × ℕ) : Set (Phase (Fin N) d) :=
  {z | z ∈ normalEnds m ∧
    ∀ k, ∃ j, s < j ∧ label j = (if time k < 0 then w.1 else w.2) ∧
      ∀ i, ⟪dir k, ((m.vf d).flow (time k) z).1 i⟫ ∈ openBand j ∧
        ⟪dir k, ((m.vf d).flow (time k) z).2 i⟫ ∈ openBand j}

/-- A signal guarantee for these times and directions: for any request stream
computable in the level oracle, the desired events are attained at probabilities
dominating the requested weights. We even get pairwise disjoint sets witnessing
this, all in a common regular compact. -/
def SignalsAt (m : Mass (Fin N)) (l : Level d) (μ : Measure (Phase (Fin N) d))
    (time : Fin n → ℝ) (dir : Fin n → V d) : Prop :=
  ∀ {word : ℕ → ℕ × ℕ} {p : ℕ → ℝ},
  Comp (volumeOracle m l) word → Comp (volumeOracle m l) p →
  (∀ s, 0 ≤ p s) → (∃ r ≤ 1, HasSum p r) →
    ∃ (c : ℝ) (S : ℕ → Set (Phase (Fin N) d)),
      0 < c ∧ (∀ s, MeasurableSet (S s)) ∧ Pairwise (Function.onFun Disjoint S) ∧
      (∀ s, S s ⊆ bothSignalEvent m time dir s (word s)) ∧
      (∀ s, c * p s ≤ μ.real (S s)) ∧
      ∃ K, IsCompact K ∧ K ⊆ m.locus l ∧ ∀ s, S s ⊆ K

/-- Signed signals using a varying conserved input; launch measure need not be computable. -/
def SignedSignals : Prop :=
  ∀ {N d n} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    [IsProbabilityMeasure μ],
  Setup m d → 6 ≤ N → Varying l → PosDensity μ (m.vol l) (m.locus l) →
  ∀ {time : Fin n → ℝ} {dir : Fin n → V d},
    (∀ k, time k ≠ 0) → (∀ k, dir k ≠ 0) → SignalsAt m l μ time dir

/-- One-sided signals in the effective experiment; times and directions need
not be computable. -/
def Signals : Prop :=
  ∀ {N d n} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
  LevelExperiment m l μ → 6 ≤ N →
  ∀ {time : Fin n → ℝ} {dir : Fin n → V d}, 0 < n →
    ((∀ k, 0 < time k) ∨ (∀ k, time k < 0)) → (∀ k, dir k ≠ 0) →
      SignalsAt m l μ time dir

end OAI.MathematicalPhysics.NewtonianGravity.Four
