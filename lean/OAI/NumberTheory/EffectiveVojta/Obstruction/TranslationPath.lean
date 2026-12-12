module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.PaddedPath
import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportPath
import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCorrection
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

@[expose] public def translationBound (P : ProbeParameters) := exp (-(P.σ.S ^ 220))

variable {P : ProbeParameters}

/-- A mask list distributing uniformly over the given box (for the
pad scale), allowing simultaneous transport to the central translate
prescribed at each label. -/
public structure CentralTransport (C : Setup P) (L : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  mask : I → Box P.s L
  even : EvenFibers mask
  trip (y) (hy : Admissible P y) :
    CongruentTransport C (fun _ i => (mask i).val)
      (fun a i => central P.s (y a) * (mask i).val) (translationBound P)

attribute [instance] CentralTransport.fin CentralTransport.nonempty

private lemma reach (P : ProbeParameters) :
    ∃ j : ℕ, Range P (level P.s (span P 387) j) ∧
      10 * P.H / P.K ≤ level P.s (span P 387) j := by
  have low : span P 387 ≤ 10 * P.H / P.K := by
    scl unfold [span] only [scale_bounds P, digit_lower_bound P, K_le P]
  obtain ⟨_, ⟨j, rfl⟩, hj, hj'⟩ := cross P (span_pos P 387) low
  exact ⟨j, ⟨low.trans hj, hj'.trans (le_of_eq (by ring))⟩, hj⟩

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

private lemma budget (hv : Range P v) :
    connFee P + (costBound P v + strip P.s v + costBound P v) + connFee P ≤ translationBound P := by
  have hstrip : 0 < strip P.s v := exp_pos _
  scl unfold [connFee, delta, translationBound]
    only [scale_bounds P, costBound_pos P v, hv.admissible.2, hv.strip_le, hstrip]

private lemma via_path (hv : Range P v) (big : 10 * P.H / P.K ≤ v)
    (A : Arc b (span P 387) v (costBound P v) e) :
    Nonempty (CentralTransport C L (e + 3)) := by
  refine ⟨{
    I := A.I × b.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card b.card
    mask := b.box ∘ Prod.snd
    even := b.even.comp EvenFibers.snd
    trip := ?_ }⟩
  intro y hy
  have small := hy.star.trans (exp_le_exp.mpr (show _ ≤ v / 2 by
    scl only [scale_bounds P, digit_lower_bound P, big]))
  let u := central P.s (y P.star)
  have top : FoldableTransport C b.enc Box.val (fun w : Box P.s v => u * w.val) (strip P.s v) :=
    .of_match (boxTheorems.match_central (s_min P) hv.large _ small)
  have around :=
    (A.ride.trans (top.replicate A.even_right)).trans (A.ride.symm.leftTranslate u)
  exact (b.wrap y hy (x := fun i => (A.left i).val) (fun i => tiny_box P _) around).mono
    (budget hv)

/-- The path length depends only on the fixed parameters, so the index count
is bounded by a fixed power of `q`. -/
public theorem middle (P : ProbeParameters) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    ∃ e : ℕ, ∀ C : Setup P, Nonempty (CentralTransport C L e) := by
  obtain ⟨j, hv, big⟩ := reach P
  refine ⟨1 + 4*j + 3, fun C => ?_⟩
  obtain ⟨b⟩ := exists_pad C hL hL'
  obtain ⟨A⟩ := path b j hv
  exact via_path hv big A

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
