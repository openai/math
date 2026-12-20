module

public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Stone model for scores

A maximal flat in flag geometry uses a distributive patch D of the
rank lattice L. Its length valuation gives a finite measure on a
compactum of truth assignments (filters), compatible (mod null) with
lattice expressions in D.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Stone

/-- Filters in L; allowing improper. -/
def World (L : Type*) [RankLat L] :=
  {f : L → Bool // f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}

variable {L : Type*} [RankLat L]

instance : TopologicalSpace (World L) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (World L) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  change IsClosed {f : L → Bool | ∀ x y, f (x ⊓ y) = (f x && f y)}
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
    (((continuous_apply x) : Continuous (fun f : L → Bool => f x)).prodMk (continuous_apply y))

instance : T2Space (World L) := inferInstanceAs (T2Space (Subtype _))

instance : MeasurableSpace (World L) := borel _
instance : BorelSpace (World L) := ⟨rfl⟩

def holds (x : L) : Set (World L) := {f | f.1 x = true}

lemma clopen (x : L) : IsClopen (holds x) :=
  (isClopen_discrete (s := {true})).preimage
    ((continuous_apply x).comp continuous_subtype_val)

lemma meas (x : L) : MeasurableSet (holds x) := (clopen x).1.measurableSet

lemma holds_top : holds (⊤ : L) = univ :=
  eq_univ_of_forall fun f => f.2.1

lemma holds_inf (x y : L) : holds (x ⊓ y) = holds x ∩ holds y := by
  ext f
  simp [holds, f.2.2]

lemma mono_holds : Monotone (holds (L := L)) := fun x y h =>
  calc
    holds x = holds x ∩ holds y := by rw [← holds_inf, inf_eq_left.mpr h]
    _ ⊆ holds y := inter_subset_right

variable {D : Set L}

lemma split (d : Patch D) {a b x : L} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    gap (a ⊓ x) b + gap a (b ⊔ x) = gap a b := by
  rw [gap_eq, gap_eq, gap_eq, d.distrib ha hb hx]
  have e := len_val (a ⊓ b) (a ⊓ x)
  rw [inf_comm (a ⊓ b), ← inf_assoc, inf_eq_left.mpr inf_le_left] at e
  linarith

/-- On any list of coordinates we can realize their masses. Recursively
branch in each cell (a required true, b required false). -/
lemma finite_law (d : Patch D) (s : Finset D) {a b : L} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ μ : FiniteMeasure (World L), ∀ u : D, (u ∈ s ∨ a ≤ u.val ∨ u.val ≤ b) →
      μ.toMeasure.real (holds u.val) = gap (u.val ⊓ a) b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    let f : World L := ⟨fun x => decide (a ≤ x), by simp, by simp⟩
    refine ⟨⟨ENNReal.ofReal (gap a b) • Measure.dirac f, ⟨by simp⟩⟩, fun u hu => ?_⟩
    change (ENNReal.ofReal (gap a b) • Measure.dirac f).real _ = _
    by_cases h : a ≤ u.val
    · have k : f ∈ holds u.val := decide_eq_true h
      simp [Measure.real, k, gap_nonneg, inf_eq_right.mpr h]
    · have k : f ∉ holds u.val := fun q => h (of_decide_eq_true q)
      have g : u.val ≤ b := by simpa [h] using hu
      simp [Measure.real, k, gap_of_le (inf_le_left.trans g)]
  | @insert x s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (d.inf_mem ha x.property) hb
    obtain ⟨ν, hν⟩ := ih ha (d.sup_mem hb x.property)
    refine ⟨μ + ν, fun u hu => ?_⟩
    rw [Finset.mem_insert] at hu
    change (μ.toMeasure + ν.toMeasure).real _ = _
    rw [measureReal_add_apply, hμ, hν, ← inf_assoc,
      split d (d.inf_mem u.property ha) hb x.property]
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inr le_sup_right)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.trans le_sup_left))
    · rcases hu with ((rfl | h) | h | h)
      · exact .inr (.inl inf_le_right)
      · exact .inl h
      · exact .inr (.inl (inf_le_left.trans h))
      · exact .inr (.inr h)

lemma continuous_mass (x : L) :
    Continuous (fun μ : FiniteMeasure (World L) => μ.toMeasure.real (holds x)) := by
  let f : C(World L, ℝ) := ⟨(holds x).indicator (fun _ => 1),
    (clopen x).continuous_indicator continuous_const⟩
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).congr
  intro μ
  change (∫ w, (holds x).indicator (fun _ => (1 : ℝ)) w ∂μ.toMeasure) = _
  simp [integral_indicator (meas x)]

/-- Stone model for any patch, via compactness. -/
lemma law (d : Patch D) :
    ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  have kc := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace (World L)
    ⟨total L, total_nonneg L⟩
  refine (kc.inter_iInter_nonempty
    (fun x : D => {μ | μ.toMeasure.real (holds x.1) = len x.1})
    (fun x => isClosed_eq (continuous_mass x.val) continuous_const) ?_).elim
    fun μ hm => ⟨μ, fun x hx => mem_iInter.mp hm.2 ⟨x, hx⟩⟩
  intro s
  obtain ⟨μ, h⟩ := finite_law d s d.top_mem d.bot_mem
  simp only [inf_top_eq, gap_eq, inf_bot_eq, len_bot, sub_zero] at h
  refine ⟨μ, ?_, mem_iInter₂.mpr fun x hx => h x (.inl hx)⟩
  apply Subtype.ext
  change μ.toMeasure.real univ = total L
  rw [← holds_top]
  exact h ⟨_, d.top_mem⟩ (.inr (.inl le_rfl))

/-- A representing measure on the compactum (at scale c). -/
structure Model (D : Set L) (μ : Measure (World L)) (c : ℝ) : Prop extends Patch D where
  nonneg : 0 ≤ c
  finite : IsFiniteMeasure μ
  seen {x} : x ∈ D → μ.real (holds x) = c * len x

lemma model (d : Patch D) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, Model D μ c := by
  obtain ⟨μ, h⟩ := law d
  exact ⟨c.toNNReal • μ.toMeasure, d, hc, by infer_instance,
    fun hx => by simp [measureReal_nnreal_smul_apply, h _ hx, hc]⟩

variable {μ : Measure (World L)} {c : ℝ} (h : Model D μ c)
include h

lemma Model.ae_bot : ∀ᵐ w ∂μ, w ∉ holds ⊥ := by
  have := h.finite
  have g := h.seen h.bot_mem
  simp [ae_iff] at g ⊢
  simpa using congrArg ENNReal.ofReal g

lemma Model.ae_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    holds (x ⊔ y) =ᵐ[μ] (holds x ∪ holds y : Set _) := by
  have := h.finite
  exact (ae_eq_of_subset_of_measure_ge
    (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    (by
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ) (s := _ ∪ _)]
      apply ENNReal.ofReal_le_ofReal
      have k := measureReal_union_add_inter (μ := μ) (s := holds x) (meas y)
      rw [← holds_inf, h.seen (h.inf_mem hx hy), h.seen hx, h.seen hy] at k
      rw [← mul_add, ← len_val] at k
      rw [h.seen (h.sup_mem hx hy)]
      linarith)
    ((meas x).union (meas y)).nullMeasurableSet (measure_ne_top μ _)).symm

end OAI.NumberTheory.HeckeWeil.AR.Stone
