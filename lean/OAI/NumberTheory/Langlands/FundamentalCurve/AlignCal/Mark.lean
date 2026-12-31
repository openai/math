module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Tally
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
import OAI.NumberTheory.Langlands.FlagSlice
import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Internal toolkit for calibration records:
* `printCut`, `printChain`: cut/chain in a grade from a fixed chain input
  (for `MatchRecord`, hence position repetitions).
* `mark_mean`, `grade_mean`: mean as tally (`FlagChain.readout`) with rank.
* `referenceSum` before normalization of guide.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Gap Recording MatchRecord

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ} {s : Fin n → ℝ}

lemma mark_mean {X : C} (D : FlagChain (Sb X) n) (hs : Antitone s) :
    (D.score s).mean = tally s fun i => (len C).sb (D.cut i) := by
  refine (D.mean_point hs).trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma mark_nmean {X : C} (D : FlagChain (Sb X) n) (hs : Antitone s) :
    (D.score s).nmean = tally s (fun i => (len C).sb (D.cut i)) / len C X := by
  rw [Score.nmean, mark_mean _ hs]
  exact congrArg (_ / ·) ((len C).sb_top _)

-- pack pass cuts
variable [Tensor C] [TensorMeasured C]
variable {I S K : Type} [Finite I] [Finite S] [Finite K]
variable (m : Match I S) {A : Room (I × K) C} {X : S → C} {P : A.PairLayers Bool}

def printCut (P : A.PairLayers Bool) (z : Both (I × K)) (U : Sb (bipro X)) :
    Sb (bipro (out m P X z)) :=
  (Record.layers X (rep m K) P (labels m K)).cut z (U.tensor ⊤)

omit [LengthComplete C] in
lemma printCut_ok (hp : ∀ i j, (P i j).Valid) (z) :
    let f : Sb (bipro X) → _ := printCut m P z
    Monotone f ∧ f ⊥ = ⊥ ∧ f ⊤ = ⊤ := by
  have h := Record.valid_layers X (rep m K) P (labels m K) (Both.ordered _) hp
  dsimp
  exact ⟨fun _ _ e => Layers.cut_mono _ z (Sb.tensor_mono e le_rfl),
    by simp [printCut, h.cut_bot]; rfl, by simp [printCut, h.cut_top]; rfl⟩

def printChain (D : FlagChain (Sb (bipro X)) n) (hp : ∀ i j, (P i j).Valid)
    (z : Both (I × K)) : FlagChain (Sb (bipro (out m P X z))) n :=
  D.map (printCut m P z) (printCut_ok m hp z).1 (printCut_ok m hp z).2.1
    (printCut_ok m hp z).2.2

lemma score_print (D : FlagChain (Sb (bipro X)) n) (hp : ∀ i j, (P i j).Valid)
    (z : Both (I × K)) :
    (printChain m D hp z).score s = grade m P (D.score s) z := by
  ext1
  funext t
  symm
  refine (Record.ge_grade (rep m K) P (labels m K) (Both.ordered _) hp (D.score s) z t).trans ?_
  rw [← Sb.tensor_top]
  rfl

def referenceSum (P : A.PairLayers Bool) (F : Score (Sb (bipro X))) (z : Both (I × K)) :=
  ∑ᶠ a, len C (out m P X z a) * guide F a.1.1

omit [TensorMeasured C] in
lemma conditioned_eq (P : A.PairLayers Bool) (F : Score (Sb (bipro X))) (z : Both (I × K)) :
    conditioned m P F z = referenceSum m P F z / len C (bipro (out m P X z)) := by
  let := Fintype.ofFinite (Fiber m z)
  simp only [conditioned, referenceSum, finsum_eq_sum_of_fintype, bipro.share,
    div_mul_eq_mul_div, Finset.sum_div]

lemma grade_mean (D : FlagChain (Sb (bipro X)) n) (hs : Antitone s)
    (hp : ∀ i j, (P i j).Valid) (z : Both (I × K)) :
    (grade m P (D.score s) z).nmean =
    tally s (fun i => (len C).sb ((printChain m D hp z).cut i)) / len C (bipro (out m P X z)) := by
  rw [← score_print m D hp z]
  exact mark_nmean _ hs

lemma indicator_sum {R : Type} [Fintype R] (g : Set R) (w : R → ℝ)
    [Fintype g] : ∑ z, g.indicator w z = ∑ z ∈ g.toFinset, w z := by
  classical
  simp only [Set.indicator, ← Finset.sum_filter]
  congr 1
  ext
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
