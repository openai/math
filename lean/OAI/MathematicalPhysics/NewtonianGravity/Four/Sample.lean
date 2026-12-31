module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Dilation
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.Four.Tape

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribing

open Set Filter MeasureTheory
open scoped ENNReal

/-- `none` = normal. -/
abbrev Kinds := Side → Option Kind

/-- Future? Upper? -/
abbrev Index := Bool × Bool
abbrev Powers := Index → EReal
abbrev Projector (d : ℕ) := Fin d → Fin d → ℝ
abbrev Times := ℝ × ℝ
abbrev Data (d : ℕ) := (Powers × Times) × Projector d

def whichSide : Bool ≃ Side where
  toFun b := if b then .future else .past
  invFun := fun | .past => false | .future => true
  left_inv b := by cases b <;> rfl
  right_inv s := by cases s <;> rfl

def lo (y : Powers) (s : Side) := y (whichSide.symm s, false)
def hi (y : Powers) (s : Side) := y (whichSide.symm s, true)

def ballProb (d : ℕ) : Measure (V d) :=
  let b := Metric.ball (0 : V d) 1
  (volume b)⁻¹ • volume.restrict b

def lineProb (d : ℕ) : Measure (Projector d) :=
  (ballProb d).map fun v => One.projector (‖v‖⁻¹ • v)

def timeLaw (k : Kinds) (s : Side) : Measure ℝ :=
  if k s = some .expl then volume.restrict (Ioi 0) else Measure.dirac 0

def timesLaw (k : Kinds) : Measure Times :=
  (timeLaw k .past).prod (timeLaw k .future)

def productLaw (k : Kinds) (d : ℕ) (ν : Measure Powers) : Measure (Data d) :=
  (ν.prod (timesLaw k)).prod (lineProb d)

/-- Fixed powers on some ends; on the others read just the lower
power from the sample and use upper power ∞. -/
def append (vary : Side → Bool) (fixed : Powers) (y : Powers) : Powers := fun i =>
  if vary (whichSide i.1) then if i.2 then ⊤ else y i else fixed i

def EffectiveLaw (R : Oracle) (k : Kinds) (ν : Measure Powers) : Prop :=
  Comp (jump R) ν ∨
    ∃ η : Measure Powers, IsProbabilityMeasure η ∧ Comp (jump (jump R)) η ∧
      ∃ vary : Side → Bool, (∀ s, vary s → k s = some .expl) ∧
        ∃ fixed : Powers,
          (∀ s, vary s = false → ∀ t, k s = some t →
            t.PowerCuts R (lo fixed s) (hi fixed s)) ∧
          ν = η.map (append vary fixed)

def Allowed (n d : ℕ) (k : Kinds) (y : Powers) : Prop :=
  ∀ s, match k s with
    | none => lo y s = 0 ∧ hi y s = 0
    | some t => t.Range n d (lo y s) (hi y s)

def Double (k : Kinds) : Prop := ∀ s, k s = some .expl

variable {n d : ℕ}

/-- Lab, every lab shell/regular joint, centered; also nonzero
centered energies if at most one explosive end. -/
def Standard (k : Kinds) (l : Level d) : Prop :=
  l.isLab ∨ l = .centered ∨ (¬Double k ∧ ∃ E, E ≠ 0 ∧ l = .energy E)

def Windows (A : Set (Data d)) : Prop :=
  ∃ S : Set (Powers × Projector d), MeasurableSet S ∧
    ∃ P Q : Set ℝ, MeasurableSet P ∧ MeasurableSet Q ∧
      A = {p | (p.1.1, p.2) ∈ S ∧ p.1.2 ∈ P ×ˢ Q}

variable (m : Mass (Fin n)) (k : Kinds)

def powers (x : Phase (Fin n) d) : Powers := fun i =>
  let s := whichSide i.1
  if k s = none then 0
  else if i.2 then m.upperPower s x else m.lowerPower s x

def record (s : Side) (x : Phase (Fin n) d) : Data d :=
  ((powers m k x, One.Dilation.lifetimes m x), m.direction s x)

def Realizes (x : Phase (Fin n) d) : Prop :=
  ∀ s, match k s with
    | none => m.Normal s x
    | some t => t.Has m s x ∧ m.HasLine s x

def ConditionalLaw {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (v : Measure X) (F : Set X) (f : X → Y) (Λ : Measure Y) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → μ ≪ v → v ≪ μ →
    let p := ((μ F)⁻¹ • μ.restrict F).map f
    IsProbabilityMeasure p ∧ p ≪ Λ ∧ Λ ≪ p

/-- Conclusions per designated end: its line is included in the record. -/
structure RecordLaw (ν : Measure Powers) (F : Set (Phase (Fin n) d)) (s : Side) : Prop where
  measurable : Measurable (record (d := d) m k s)
  law (l : Level d) (hl : Standard k l) :
    ((m.vol l).restrict F).map (record m k s) = (∞ : ℝ≥0∞) • productLaw k d ν
  conditional (l : Level d) (hl : Standard k l) :
    ConditionalLaw (m.vol l) F (record m k s) (productLaw k d ν)
  almost (A : Set (Data d)) (hA : MeasurableSet A) :
    ∀ᵐ E, m.vol (.energy E) (F ∩ record m k s ⁻¹' A) = productLaw k d ν A * ∞
  windows (A : Set (Data d)) (hw : Windows A) (E : ℝ) (he : E ≠ 0) :
    m.vol (.energy E) (F ∩ record m k s ⁻¹' A) = productLaw k d ν A * ∞

/-- Theorem 13.1. `B` is any full set of power vectors in the allowed region
(e.g. enforces duplication for limiting-power choices). -/
def _root_.OAI.MathematicalPhysics.NewtonianGravity.Four.PrescribedLaws : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)}, Setup m d → 5 ≤ n →
    ∀ k : Kinds, (∃ s, k s ≠ none) →
    ∀ ν : Measure Powers, IsProbabilityMeasure ν → EffectiveLaw (massOracle m) k ν →
    ∀ B : Set Powers, (∀ᵐ y ∂ν, y ∈ B ∧ Allowed n d k y) →
    ∃ F : Set (Phase (Fin n) d), MeasurableSet F ∧
      m.centralPhase ⁻¹' F = F ∧
      (∀ x ∈ F, Realizes m k x ∧ powers m k x ∈ B ∧ Allowed n d k (powers m k x)) ∧
      ∀ s, k s ≠ none → RecordLaw m k ν F s

end OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribing
end
end

/-!
# Feeding an effective probability from Lebesgue measure

Cf. Lemma 13.2. As there, use a sequence of binary cuts,
assigning nested intervals of inputs of lengths equal to cell
masses. Here is a small variant to make placing cuts simpler.

Thicken the law ν by an auxiliary uniform variable `t` on (0,1).
At each level cut according to whether a coordinate exceeds
a threshold in (q,r): let the threshold move linearly in `t`
so each tie has measure zero. Enumerate all such rational brackets.

Hence the induced probability μ on paths through this tree
(tapes) is computable: it's the image of the thickened law
under a map computable almost everywhere (test strict
inequalities). In particular all cell masses can be computed.

Now decode a path from a real in (0,1) according to μ (first part,
`Interval.draw`): precisely the nested interval sampling in
the paper. This gives the right path distribution since it
gives the right mass to each cylinder. And from a sampled path
through the tree one obtains the original coordinates (both
strict cuts) effectively: a "yes" from (q,r) certifies > q, a "no" certifies < r.

Finally show that the sampler produces powers meeting the cut
conditions of §10 (`generator`).
-/

noncomputable section

open Set Filter MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribing

/-- Uniform input. -/
@[expose] public def unit : Measure ℝ := volume.restrict (Ioo 0 1)
public instance : IsProbabilityMeasure unit := ⟨by simp [unit]⟩

lemma ae_unit : ∀ᵐ x ∂unit, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

/-! Arithmetic decoding on the unit interval. -/
namespace Interval

abbrev Bits := ℕ → Bool

def idx (t : Bits) : ℕ → ℕ :=
  Nat.rec 0 fun n k => 2*k + (t n).toNat

variable {o : Oracle}

@[local effective] theorem comp_idx : Comp o idx := by unfold idx; effective

lemma idx_eq (s t : Bits) (n : ℕ) :
    idx s n = idx t n ↔ s ∈ PiNat.cylinder t n := by
  change _ ↔ ∀ j < n, s j = t j
  induction n with
  | zero => exact iff_of_true rfl (by simp)
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    change 2*idx s n + (s n).toNat = 2*idx t n + (t n).toNat ↔ _
    cases s n <;> cases t n <;> simp <;> omega

variable (μ : Measure Bits)

/-- Left edge of interval for the k-th depth-n cell. -/
def edge (n k : ℕ) := μ.real {t | idx t n < k}
def cell (n k : ℕ) := Ioo (edge μ n k) (edge μ n (k+1))

lemma edge_split (n k : ℕ) : edge μ (n+1) (2*k) = edge μ n k := by
  unfold edge
  congr 1
  ext t
  change 2*idx t n + (t n).toNat < 2*k ↔ idx t n < k
  cases t n <;> simp
  omega

/-- Generate bit b at position n. -/
def Hit (x : ℝ) (n : ℕ) (b : Bool) :=
  ∃ k, x ∈ cell μ (n+1) (2*k + b.toNat)

def draw (x : ℝ) : Bits := fun n => ans (Hit μ x n true)

def domain : Set ℝ := Ioo 0 1 ∩ {x | ∀ n k, x ≠ edge μ n k}

variable [IsProbabilityMeasure μ]

lemma comp_edge (hμ : Comp o μ) : Comp o (edge μ) := by
  apply Comp.curry
  unfold edge
  apply Comp.of_cuts
  · exact hμ.lower_measureReal (by effective)
  · apply hμ.upper_measureReal
    change Comp o (fun (p : ℕ × ℕ) t => ¬idx t p.1 < p.2)
    effective

lemma edge_mono (n) : Monotone (edge μ n) :=
  fun _ _ h => measureReal_mono (fun _ ht => lt_of_lt_of_le ht h)

variable {μ} {x : ℝ}

lemma unique {n i j} (hi : x ∈ cell μ n i) (hj : x ∈ cell μ n j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.2.not_ge ((edge_mono μ n h).trans hj.1.le)).elim
  · exact h
  · exact (hj.2.not_ge ((edge_mono μ n h).trans hi.1.le)).elim

lemma hit_bit {n b} (h : Hit μ x n b) : draw μ x n = b := by
  cases b with
  | true => exact (ans_eq_true _).mpr h
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := (ans_eq_true _).mp ht
    have : 2*i + 0 = 2*j + 1 := unique hi hj
    omega

lemma correct (hx : x ∈ domain μ) (n) :
    x ∈ cell μ n (idx (draw μ x) n) := by
  induction n with
  | zero => simpa [cell, edge, idx] using hx.1
  | succ n ih =>
    let k := idx (draw μ x) n
    have step (b : Bool) (h : x ∈ cell μ (n+1) (2*k + b.toNat)) :
        x ∈ cell μ (n+1) (2*k + (draw μ x n).toNat) := by
      have : draw μ x n = b := hit_bit ⟨k, h⟩
      rw [this]
      exact h
    rcases (hx.2 (n+1) (2*k+1)).lt_or_gt with h | h
    · exact step false ⟨by rw [Bool.toNat_false, add_zero, edge_split]; exact ih.1, h⟩
    · refine step true ⟨h, ?_⟩
      rw [Bool.toNat_true, show 2*k + 1 + 1 = 2*(k+1) by omega, edge_split]
      exact ih.2

lemma comp_draw (hμ : Comp o μ) : CompOn o (draw μ) (domain μ) := by
  apply Comp.curry
  apply Comp.of_graph
  refine Comp.implement (fun p b => Hit μ p.1 p.2 b) ?_ ?_
  · have := comp_edge μ hμ
    simp only [Hit, cell, mem_Ioo]
    effective
  funext p b
  refine propext ⟨hit_bit, ?_⟩
  rintro rfl
  exact ⟨idx (draw μ p.1) p.2, correct p.1.2 (p.2+1)⟩

variable (μ)

omit [IsProbabilityMeasure μ] in
lemma measurable_draw : Measurable (draw μ) := by
  apply Measurable.of_eval
  intro n
  refine (measurable_of_countable (f := ans)).comp (measurableSet_setOfPred.mp ?_)
  simp only [Hit, ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_Ioo

omit [IsProbabilityMeasure μ] in
lemma ae_domain : ∀ᵐ x ∂unit, x ∈ domain μ := by
  refine ae_unit.and (ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ?_)
  rw [ae_iff]
  simp [unit]

lemma draw_law : MeasurePreserving (draw μ) unit μ := by
  refine ⟨measurable_draw μ, (tape_measure_ext fun t n => ?_).symm⟩
  let k := idx t n
  have e : draw μ ⁻¹' PiNat.cylinder t n =ᵐ[unit] cell μ n k := by
    filter_upwards [ae_domain μ] with x hx
    change (draw μ x ∈ PiNat.cylinder t n) = (x ∈ cell μ n (idx t n))
    rw [← idx_eq]
    exact propext ⟨fun h => h ▸ correct hx n, unique (correct hx n)⟩
  have sub : cell μ n k ⊆ Ioo 0 1 :=
    Ioo_subset_Ioo measureReal_nonneg measureReal_le_one
  symm
  rw [Measure.map_apply (measurable_draw μ) (PiNat.isOpen_cylinder _ _ _).measurableSet,
    measure_congr e, unit, Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr sub, cell, Real.volume_Ioo]
  have hc : PiNat.cylinder t n = {s | idx s n < k+1} \ {s | idx s n < k} := by
    ext
    rw [Set.mem_sdiff, mem_ofPred, mem_ofPred, ← idx_eq]; dsimp [k]; omega
  rw [hc, edge, edge, ← measureReal_sdiff, ofReal_measureReal]
  · exact fun _ h => Nat.lt_succ_of_lt h
  · have : Comp 0 (fun s => idx s n < k) := by effective
    exact this.isOpen.measurableSet

end Interval

/-! Test a sample with the desired law by a sequence of bits. -/

open OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribing.Interval

abbrev Pair := Powers × ℝ
abbrev Test := Index × ℚ × ℚ

def test (n : ℕ) : Test := (Disc.decode n).getD default

def threshold (q r : ℚ) (t : ℝ) : EReal :=
  if q < r then ↑((q : ℝ) + t * ((r : ℝ) - (q : ℝ))) else ↑t

variable {o : Oracle}

@[local effective] lemma comp_test : Comp o test := by unfold test; effective
@[local effective] lemma comp_threshold : Comp o threshold := by unfold threshold; effective

def lhs (p : Pair) (n : ℕ) := threshold (test n).2.1 (test n).2.2 p.2
def rhs (p : Pair) (n : ℕ) := p.1 (test n).1

@[local effective] lemma comp_lhs : Comp o lhs := by unfold lhs; effective
@[local effective] lemma comp_rhs : Comp o rhs := by unfold rhs; effective

def tiesFree : Set Pair := {p | ∀ n, lhs p n ≠ rhs p n}

/-- 1 if the tested value lies above the threshold. -/
def bits (p : Pair) : Bits := fun n => ans (lhs p n < rhs p n)

lemma bits_measurable : Measurable bits := by
  apply Measurable.of_eval
  intro n
  have : Comp 0 (fun p => lhs p n < rhs p n) := by effective
  exact (measurable_of_countable (f := ans)).comp (measurableSet_setOfPred.mp this.isOpen.measurableSet)

lemma bits_effective : CompOn o bits tiesFree := by
  apply Comp.curry
  apply Comp.ans_of_both
  · effective
  · refine Comp.implement (fun p => rhs p.1 p.2 < lhs p.1 p.2) (by effective) ?_
    funext p
    rw [not_lt, lt_iff_le_and_ne, and_iff_left (p.1.2 p.2).symm]

lemma threshold_mono (q r) : StrictMono (threshold q r) := by
  unfold threshold
  intro x y h
  split
  · exact EReal.coe_lt_coe_iff.mpr <| by
      gcongr
      exact sub_pos.mpr (Rat.cast_lt.mpr ‹_›)
  · exact EReal.coe_lt_coe_iff.mpr h

lemma ae_free (ν : Measure Powers) : ∀ᵐ p ∂ν.prod unit, p ∈ tiesFree := by
  refine ae_all_iff.mpr fun n => ?_
  have : Comp 0 (fun p => lhs p n ≠ rhs p n) := by effective
  rw [Measure.ae_prod_iff_ae_ae this.isOpen.measurableSet]
  refine Eventually.of_forall fun y => ?_
  change ∀ᵐ t ∂unit, lhs (y, t) n ≠ rhs (y, t) n
  simp only [ae_iff, ne_eq, not_not, lhs, rhs, unit]
  exact Set.Subsingleton.measure_zero
    (fun _ h _ k => (threshold_mono _ _).injective (h.trans k.symm)) _

lemma comp_unit : Comp o unit := by
  change Comp o (volume.restrict {x : ℝ | 0 < x ∧ x < 1})
  effective

/-! Recover actual EReal values by strict cuts. -/

abbrev Clues := Index → (ℚ → Prop) × (ℚ → Prop)

def clues (y : Powers) : Clues := fun i => (lower (y i), upper (y i))

lemma clues_embed : MeasurableEmbedding clues := by
  apply Measurable.measurableEmbedding
  · refine Measurable.of_eval (fun i => Measurable.prodMk
      (Measurable.of_eval (fun q => measurableSet_setOfPred.mp ?_))
      (Measurable.of_eval (fun q => measurableSet_setOfPred.mp ?_)))
    · exact measurableSet_lt measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt (measurable_pi_apply i) measurable_const
  · have le (y z) (h : clues y = clues z) (i) : y i ≤ z i := by
      by_contra! g
      obtain ⟨q, a, b⟩ := EReal.lt_iff_exists_rat_btwn.mp g
      change (clues y i).1 q at b
      rw [h] at b
      exact a.asymm b
    intro y z h
    funext i
    exact (le y z h i).antisymm (le z y h.symm i)

lemma presents : Presents clues := CutRep.presents_cuts.post

def readBits (t : Bits) : Clues := fun i =>
  (fun q => ∃ r, q < r ∧ t (Disc.encode (i, q, r)) = true,
   fun r => ∃ q, q < r ∧ t (Disc.encode (i, q, r)) = false)

lemma comp_read : Comp o readBits := by unfold readBits; effective

lemma measurable_read : Measurable readBits := by
  unfold readBits
  fun_prop

lemma read_bits (y) {t} (ht : t ∈ Ioo 0 1) : readBits (bits (y, t)) = clues y := by
  have cast {q r : ℚ} : ((q : ℝ) : EReal) < ↑(r : ℝ) ↔ q < r :=
    EReal.coe_lt_coe_iff.trans Rat.cast_lt
  have bound {q r} (h : q < r) : threshold q r t ∈ Ioo (↑(q : ℝ)) (↑(r : ℝ)) := by
    have a := threshold_mono q r ht.1
    have b := threshold_mono q r ht.2
    rw [show threshold q r 0 = ↑(q : ℝ) by simp [threshold, h]] at a
    rw [show threshold q r 1 = ↑(r : ℝ) by simp [threshold, h]] at b
    exact ⟨a, b⟩
  funext i
  simp only [clues, readBits, bits, lhs, rhs, test, Disc.decode_encode,
    Option.getD_some, ans_eq_true, ans_eq_false, not_lt, Prod.mk.injEq]
  constructor
  · funext q
    apply propext
    constructor
    · rintro ⟨r, h, b⟩
      exact (bound h).1.trans b
    · intro h
      obtain ⟨r, a, b⟩ := EReal.lt_iff_exists_rat_btwn.mp h
      exact ⟨r, cast.mp a, (bound (cast.mp a)).2.trans b⟩
  · funext r
    apply propext
    constructor
    · rintro ⟨q, h, b⟩
      exact b.trans_lt (bound h).2
    · intro h
      obtain ⟨q, a, b⟩ := EReal.lt_iff_exists_rat_btwn.mp h
      exact ⟨q, cast.mp b, (a.trans (bound (cast.mp b)).1).le⟩

/-- Sampling from an effective power law. The algorithm takes any input real
in a conull domain. -/
public theorem sample {ν : Measure Powers} [IsProbabilityMeasure ν] (hν : Comp o ν) :
    ∃ f : ℝ → Powers, MeasurePreserving f unit ν ∧
      ∃ S, (∀ᵐ x ∂unit, x ∈ S) ∧ CompOn o f S := by
  let μ := (ν.prod unit).map bits
  have hμ : Comp o μ := (hν.measure_prod comp_unit).measure_map_of_ae bits_effective (ae_free ν)
  -- The tape decoder recovers the cut law
  let g := readBits ∘ draw μ
  have hg : MeasurePreserving g unit (ν.map clues) := by
    suffices MeasurePreserving readBits μ (ν.map clues) from this.comp (draw_law μ)
    refine ⟨measurable_read, ?_⟩
    calc
      _ = (ν.prod unit).map (readBits ∘ bits) := Measure.map_map measurable_read bits_measurable
      _ = (ν.prod unit).map (clues ∘ Prod.fst) := Measure.map_congr
        ((measurePreserving_snd.quasiMeasurePreserving.ae ae_unit).mono fun p hp => read_bits p.1 hp)
      _ = _ := by rw [← Measure.map_map clues_embed.measurable measurable_fst,
        measurePreserving_fst.map_eq]
  -- Compose with the inverse cut embedding
  have h : MeasurePreserving clues_embed.invFun (ν.map clues) ν := by
    refine ⟨clues_embed.measurable_invFun, ?_⟩
    rw [Measure.map_map clues_embed.measurable_invFun clues_embed.measurable,
      clues_embed.leftInverse_invFun.id, Measure.map_id]
  let S := domain μ ∩ g ⁻¹' range clues
  refine ⟨_, h.comp hg, S, (ae_domain μ).and (hg.quasiMeasurePreserving.ae
    (ae_map_mem_range clues_embed.measurableSet_range clues_embed.measurable.aemeasurable)), ?_⟩
  have cg : CompOn o g S := comp_read.comp ((comp_draw hμ).mono inter_subset_left)
  apply presents.pull
  refine Comp.congr cg (fun x => ?_)
  change g x = clues (clues_embed.invFun (g x))
  obtain ⟨_, eq⟩ := x.2.2
  rw [← eq, clues_embed.leftInverse_invFun]

/-! Consequences for end prescriptions. -/

@[expose] public def Ready (O : Oracle) (k : Kinds) (y : Powers) : Prop :=
  ∀ s t, k s = some t → t.PowerCuts O (lo y s) (hi y s)

variable {R : Oracle} {k : Kinds} {ν : Measure Powers}

lemma cuts_mono {t : Kind} {a b : EReal} (h : t.PowerCuts R a b) (ho : Comp o R) :
    t.PowerCuts o a b := by
  refine ⟨fun ha => (h.1 ha).mono ?_, fun hb => (h.2 hb).mono ho.jump_mono⟩
  split
  · exact ho.jump_mono.jump_mono
  · exact ho.jump_mono

lemma sample_ready [IsProbabilityMeasure ν] (hν : EffectiveLaw R k ν) :
    ∃ f : ℝ → Powers, MeasurePreserving f unit ν ∧
      ∀ᵐ x ∂unit, ∀ O, Comp O R → Comp O x → Ready O k (f x) := by
  rcases hν with h | ⟨η, _, h, v, hv, a, ha, rfl⟩
  · obtain ⟨f, law, S, hS, cf⟩ := sample h
    refine ⟨_, law, hS.mono fun x hx O hO cx s t _ => ?_⟩
    have cf : CompOn (jump O) f S := Comp.mono cf hO.jump_mono
    have := cf.app cx.toJump hx
    have hl : Comp (jump O) (lower (lo (f x) s)) := by unfold lo; effective
    refine ⟨fun _ => ?_, fun _ => by unfold hi; effective⟩
    split
    · exact hl.toJump
    · exact hl
  · obtain ⟨f, law, S, hS, cf⟩ := sample h
    have mp : MeasurePreserving (append v a) η (η.map (append v a)) := by
      refine ⟨Measurable.of_eval (fun i => ?_), rfl⟩
      unfold append
      split
      · split
        · exact measurable_const
        · exact measurable_pi_apply i
      · exact measurable_const
    refine ⟨_, mp.comp law, hS.mono fun x hx O hO cx s t ht => ?_⟩
    cases e : v s
    · simpa [lo, hi, append, e] using cuts_mono (ha s e t ht) hO
    · have : t = .expl := Option.some.inj (ht.symm.trans (hv s e))
      subst t
      have cf : CompOn (jump (jump O)) f S := Comp.mono cf hO.jump_mono.jump_mono
      have := cf.app cx.toJump.toJump hx
      simp [lo, hi, append, e, Kind.PowerCuts]
      intro _
      effective

variable {n d : ℕ} {m : Mass (Fin n)} {B : Set Powers}

/-- We feed |Z| to the sampler. -/
@[expose] public def radius (E : ℝ) (J : Biv d) := |E| * ‖J‖ ^ 2

/-- Output of sampling, in the form we'll need to invoke feasibility (§10). -/
public structure Generator (m : Mass (Fin n)) (d : ℕ) (k : Kinds)
    (ν : Measure Powers) (B : Set Powers) where
  D : Set ℝ
  f : ℝ → Powers
  meas : MeasurableSet D
  positive : D ⊆ Ioi 0
  law : MeasurePreserving f (volume.restrict D) ν
  allowed {x} : x ∈ D → f x ∈ B ∧ Allowed n d k (f x)
  ready (E : ℝ) (J : Biv d) : radius E J ∈ D →
    Ready (volumeOracle m (.joint E J)) k (f (radius E J))

public theorem generator [IsProbabilityMeasure ν]
    (hν : EffectiveLaw (massOracle m) k ν) (hB : ∀ᵐ y ∂ν, y ∈ B ∧ Allowed n d k y) :
    Nonempty (Generator m d k ν B) := by
  obtain ⟨f, law, hf⟩ := sample_ready hν
  obtain ⟨D, full, meas, h⟩ :=
    (ae_unit.and ((law.quasiMeasurePreserving.ae hB).and hf)).exists_measurable_mem
  have sub : D ⊆ Ioo 0 1 := fun x hx => (h x hx).1
  refine ⟨⟨D, f, meas, sub.trans Ioo_subset_Ioi_self, ?_, fun hx => (h _ hx).2.1, ?_⟩⟩
  · have e : unit.restrict D = unit := Measure.restrict_eq_self_of_ae_mem full
    rw [unit, Measure.restrict_restrict meas, inter_eq_left.mpr sub] at e
    exact e.symm ▸ law
  · intro E J hx
    refine (h _ hx).2.2 _ (Comp.volumeOracle_massOracle ..) ?_
    rw [radius, ← abs_of_nonneg (sq_nonneg ‖J‖), ← abs_mul]
    have := Comp.volumeOracle_Z m E J
    effective

end OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribing
