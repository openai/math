module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Center
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Product geometry and steering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)


variable {N : Type}

namespace Line
variable {g : Show} {x : Story} {s : ℕ} {B : Samples N}

private lemma collect_mix (f : ∀ i : x.Slot s, Nat.Primes → B.Pack (x.lab i)) :
    B.mix (fun p => collect x s B (fun i => f i p)) =
      collect x s B (fun i => B.mix (f i)) := by
  funext p j
  rw [Samples.mix, collect_apply, collect_apply]
  rfl

variable [VerticalSystem] [Nontrivial N] {M : PF.Market B} [M.Law]
  (a : Apt N) {S : Story.Schedule} {l : Filter ℕ}

lemma steer_bottom (h : x.Valid S g.E l g.e) :
    Steer M g.R (bottom g x s B a) (bottom g x s B a) id (score g x s) (fee g x s) := by
  let := Fintype.ofFinite (x.Slot s)
  have slot := steer_slot (M := M) (s := s) a h
  have d : M.Dil (bottom g x s B a) := by
    unfold bottom collect
    simp only [finprod_eq_prod_of_fintype]
    exact .prod _ (fun i _ => (slot i).left.pull _)
  refine ⟨d,d,?_,?_⟩
  · intro t
    rw [← collect_record, bottom, ← collect_mul]
    exact congrArg _ (funext fun i => (slot i).base t)
  · intro E γ he hg hs
    have aux (δ : ℝ) := collect_score x s B 0 (fun i y => -δ * (g.R * slotScore g x s i y))
    simp only [bottom, score, mul_finsum, ← aux, ← collect_mul]
    rw [collect_mix (fun i p => stripped g x s B a i (γ p))]
    simp only [collect, fee, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
    exact .prod _ (fun i _ => ((slot i).compare E γ he hg hs).pull _)

lemma steer (h : x.Valid S g.E l g.e) {w : Wire B (x.Word s)} {C}
    (hw : w.Valid M g s C) :
    Steer M g.R (line g x s a w.support) (line g x s a w.long)
      Prod.fst (score g x s) (fee g x s) :=
  (steer_bottom a h).attach Prod.fst (compatible_lintel a hw)

end Line

namespace Box

variable (g : Show) (x : Story) (s : ℕ)

def toll :=
  ∑ᶠ i : x.BoxSlot s, (boxJob (x.box i.1) i.2.1).spanFee g (x.box i.1).c.letters

lemma growth {S : Story.Schedule} {l : Filter ℕ} (h : x.Valid S g.E l g.e) :
    Growth l (toll g x) := by
  apply (slot_growth h 0 (fun i j => (boxJob (x.box i) j).spanFee g (x.box i).c.letters)
    (fun _ _ => 0) (fun _ => ⟨0, by simp⟩)).congr
  intro t
  let := Fintype.ofFinite (x.BoxSlot t)
  let := Fintype.ofFinite (x.PhysSlot t)
  let := Fintype.ofFinite x.H
  simp [toll, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, bySlot]

variable [Nontrivial N] {X : Type} [Finite X]
    (B : Samples N) (a : Apt N)
    (π : ∀ i : x.BoxSlot s, X → (x.box i.1).c.letters)

lemma margin : Margin g x s B a π (toll g x s) := by
  let := Fintype.ofFinite (x.BoxSlot s)
  intro t ht p k
  simp only [guards, walls, finprod_eq_prod_of_fintype, Samples.shift,
    Finset.prod_apply, toll, mul_finsum]
  conv_rhs => rw [← finprod_eq_prod_of_fintype, ← finprod_shift, finprod_eq_prod_of_fintype]
  refine Finset.prod_le_prod fun i _ => ?_
  unfold Samples.pull
  rw [← Probe.pull_shift]
  exact Probe.pull_mono _ (Job.guard_cost _ _ _ _ _ ht p k)

variable [VerticalSystem]

lemma lower [ProfileAPI] {t} (ht : 0 < t) :
    requests g x s B a π t ≤ guards g x s B a π t := by
  let := Fintype.ofFinite (x.BoxSlot s)
  intro p k
  simp only [requests, guards, finprod_eq_prod_of_fintype, Finset.prod_apply]
  refine Finset.prod_le_prod fun i _ => Probe.pull_mono _ ?_
  apply Job.play_le_guard _ _ _ _ _ _ ((x.box i.1).c.radio_valid _) ht
  intro q
  rw [Job.sharp]
  split
  · exact le_posPart _
  · exact posPart_nonneg _

lemma upper :
    guards g x s B a π 1 ≤ B.shift (requests g x s B a π 1) (toll g x s) := by
  apply (margin g x s B a π 1 zero_lt_one).trans
  rw [one_mul]
  let := Fintype.ofFinite (x.BoxSlot s)
  refine B.shift_mono (fun p k => ?_) le_rfl
  simp only [walls, requests, finprod_eq_prod_of_fintype, Finset.prod_apply]
  exact Finset.prod_le_prod fun i _ => Probe.pull_mono _ (State.val_mono le_sup_left)

lemma compatible (M : PF.Market B) [M.Law] :
    M.Compatible g.R (guards g x s B a π) (guards g x s B a π) := by
  let := Fintype.ofFinite (x.BoxSlot s)
  unfold guards
  simp only [finprod_eq_prod_of_fintype]
  exact .prod _ (fun i _ => (Job.compatible_guard ..).pull _)

end Box

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
