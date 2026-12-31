module

public import OAI.NumberTheory.Langlands.Capture
public import OAI.NumberTheory.Langlands.RankLimit.SlopeTrial
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Transfer of pulses
-/

@[expose] public section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver

open Search ScorePair

variable {X Y : Type} [CompleteLattice X] [Ranked X] [CutOK X]
    [CompleteLattice Y] [Ranked Y] [CutOK Y]

/-- Transporting slopes. -/
def Beats (h : Score X → Score Y) (d : Degree X) (e : Degree Y) : Prop :=
  ∀ f : Score X, f.Bounded → h (d + f.degree).hn = (e + (h f).degree).hn


variable {I : Type} {U : UFrame I} {S : I → Type} {c : I → ℝ} {L M : Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice M] [Ranked M] [CutOK M]
    {k : ∀ i, S i}
    (T : RankLimit U (fun i => RankIcc (bot_le : ⊥ ≤ k i)) c M)
    (R : Receiver L M) (H : ∀ i, Score L → Score (S i))
    (D : Degree L) (E : ∀ i, Degree (S i)) (F : Degree M)

structure Audition : Prop where
  left : D.Neutral
  right : F.Neutral
  beats : ∀ᶠ i in U.f, Beats (H i) D (E i)
  l2 (f) : Score.Bounded f → ∀ᶠ i in U.f, (H i f).L2
  reaches (f) : Score.Bounded f →
    T.Reaches (fun i => (H i f).slice bot_le) (R.sig f)
  degree : T.Relaxes (fun i x => E i x.val) F

variable {T R H D E F} (A : Audition T R H D E F)

include A

theorem Audition.pulses : R.Pulses D F := by
  intro f hf
  have hp := A.reaches _ (A.left.bounded_hn.hn_add hf.hn_degree)
  refine A.degree.slopeTrial (q := fun i => fee (H i f)) hp (A.reaches _ hf).revenue_low ?_
  filter_upwards [A.beats, A.l2 f hf] with i hi hi'
  exact ⟨_, (hi f hf).symm, fun x => by rw [Degree.add_apply, Score.degree_apply hi'.l1]; rfl⟩

theorem Audition.compared : R.pair.Compared D F :=
  A.pulses.compared A.left.bounded_hn A.right.bounded_hn.tame (by
    rw [A.left.2, A.right.2, mul_zero])

theorem Audition.shifted
    {q : ∀ i, S i → ℝ} {Q : M → ℝ} (hq : T.Revenue (fun i x => q i x.val) Q)
    {D' : Degree L} (hd : D'.hn.Bounded)
    (he : ∀ᶠ i in U.f, ∃ E', Beats (H i) D' E' ∧ ∀ x, E' x = E i x + q i x) :
    R.Pulses D' (fun x => F x + Q x) := by
  intro f hf
  have hp := A.reaches _ (hd.hn_add hf.hn_degree)
  have h : Trial F (fun x => Q x + fee (R.sig f) x) (R.sig (D' + f.degree).hn) := by
    refine A.degree.slopeTrial (q := fun i x => q i x + fee (H i f) x)
      hp (hq.add (A.reaches _ hf).revenue_low) ?_
    filter_upwards [he, A.l2 f hf] with i hi hi'
    obtain ⟨E', hE, hE'⟩ := hi
    refine ⟨_, (hE _ hf).symm, fun x => ?_⟩
    rw [Degree.add_apply, Score.degree_apply hi'.l1, hE', EReal.coe_add, add_assoc]
    rfl
  simpa only [Trial, EReal.coe_add, ← add_assoc] using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
