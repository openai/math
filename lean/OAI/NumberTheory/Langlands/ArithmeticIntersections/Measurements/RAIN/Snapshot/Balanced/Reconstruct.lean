module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Balanced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Postage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process

/-!
# Build a recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

open Salon Mosaic

variable {x y : Snapshot c B τ L} {P : Spool p c.s} {b : P.J → B} {m n : ℕ}
variable {wall : P.J → ℝ} {a : B} {goal C R s t r : ℝ}

lemma Balanced.recovery [Process] (h : x.Balanced a goal P b wall n)
    (hp : P.Works c.frame r m) (bw : n + Fintype.card J * (n+1) ≤ m)
    {maxTerms : ℕ} (nodes : Fintype.card P.J ≤ maxTerms) (hx : x.WF)
    {W : Finset (Book N)} (hw : x.On a W) (pay : Allowance c W R x.cash)
    (toll : Toll c B τ s t r C)
    {x₀ : Snapshot c B τ L'} (see : Fin n → x.Token → x₀.Token)
    (locality : ∀ j v t u, (x.tag a).fmt.eqAt v t u →
      (x₀.tag a).fmt.eqAt v (see j t) (see j u))
    (hs : ∀ v u, (x.tag v).score u = ∑ i, (x₀.tag v).score (see i u)) :
    Recovery c W (x₀.tag a) seats s t R n (x.target a).price maxTerms (goal + C) := by
  refine ⟨L, _, x.src, x.dst, x.tag a, see, x.cash, x.originals a,
    hw.src, hw.dst, hw.tag, locality, pay,
    Process.valid _ noPenalty _ (hx.good a).toValid (hx.drawing a), rfl, ?_⟩
  intro u
  obtain ⟨pulse, hpu, cheap⟩ := h.pulse u
  let F (j : J) := (h.predicts j).some
  refine ⟨P.J, inferInstance, summand F pulse s t a,
    (by simpa only [Nat.card_eq_fintype_card]), ?_, ?_⟩
  · intro d
    obtain ⟨ok, bound⟩ := toll hx hp F pulse d _ (cheap d)
    refine ⟨⟨ok.grade, ok.runs⟩, _, (x.tag (b d)).ok,
      fun v => (x₀.tag (b d)).score v - (x₀.tag a).score v, ?_, ?_, bound.trans ?_⟩
    · simp only [sub_eq_add_neg]
      exact (x₀.tag (b d)).ok.add (x₀.tag a).ok.neg
    · intro v; rw [hs, hs, Finset.sum_sub_distrib]
    · refine (add_le_add (h.cheap d) le_rfl).trans ?_
      rw [← EReal.coe_add]
      exact le_of_eq (congrArg _ (by ring))
  · intro l v
    filter_upwards [sum_summand (s := s) (t := t) F pulse hp hpu bw a l v] with i hi y h z k
    rw [finsum_eq_sum_of_fintype, hi]
    congr! 1

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
