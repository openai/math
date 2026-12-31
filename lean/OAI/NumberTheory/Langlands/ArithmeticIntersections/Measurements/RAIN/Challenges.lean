module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Channel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Balanced
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Challenge Salon with query scripts and score tones
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Salon
open scoped NNRat
variable {c : LocalScene p N} {H T : Type} [Finite L]
variable {sh : Show c L H T}

lemma Scoring.tone {g : (T → ℝ) → ℝ} (h : Scoring g) :
    Tone (fun a : Reading p H T => g a.score) := by
  induction h with
  | read i => exact .score i
  | const c => exact .const c
  | add _ _ hx hy => exact hx.add hy
  | smul c _ hx => exact hx.mul c

namespace Focus

variable {f : Focus sh} {a : Reading p H T}

lemma Good.tone (hf : f.Good Reading.input Reading.score a) (u : (f.tile a).Token) :
    Tone (fun b => ((f.tile a).tag b).score u) := by
  change Tone (fun b : Reading p H T => f.theme.score b.score u.1 +
    ∑ᶠ j, ((f.query j).leg a.input Reading.score).score b (u.2 j))
  refine (hf.affine _).tone.add ?_
  conv => arg 1; ext b; rw [finsum_eq_sum_of_fintype]
  refine tone_sum fun j _ => ?_
  conv => arg 1; ext b; rw [Query.score]
  exact (f.query j).line.scores.tone.mul _

lemma Good.challenges [GateStartAPI] [Nontrivial N]
    (hf : f.Good Reading.input Reading.score a) {crowd : Set (Reading p H T)}
    {B ε : ℝ} (bounded : ∀ b ∈ crowd, b.Bound B)
    (inc : Incubates c.frame a crowd)
    (cheap : ∀ b ∈ crowd, sh.pay b.input b.score ≤ b.wall)
    (he : 0 < ε) :
    (f.tile a).Challenges a (a.wall + ε) := by
  obtain ⟨r,D,h⟩ := inc
    (fun i : f.J × Bool => (f.query i.1).script B i.2)
    (fun i => (f.query i.1).linear B i.2)
    _ (fun u => (hf.tone u).sub .wall) ε he
  refine ⟨r,D,fun m hm => ?_⟩
  obtain ⟨P,b,hp,nodes,hb,scripts,pulses⟩ := h m hm
  refine ⟨P,b,fun d => (b d).wall,hp,nodes,⟨?_,?_,?_⟩⟩
  · exact f.predicts B a P b (fun d => bounded _ (hb d)) (fun j k => scripts (j,k))
  · exact fun d => (hf.budget _).trans (cheap _ (hb d))
  · intro u
    obtain ⟨y,hy,hc⟩ := pulses u
    exact ⟨y,hy,fun d => (hc d).mono (by apply le_of_eq; ring)⟩

end Focus

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
