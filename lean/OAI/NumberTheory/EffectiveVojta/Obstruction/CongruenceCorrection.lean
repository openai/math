module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportPadding
import OAI.NumberTheory.ABC.Transport.Matrix
import OAI.NumberTheory.ABC.Effective.Fold.IntegralWord
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.EffectiveVojta.Obstruction.HermiteCost
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

section

variable {M I J : Type} [Fintype I] [Fintype J] {e d : ℝ}

private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

private lemma match_batch {x y : I × J → M}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) :
    Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j _ => hπ j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

/-- Composing elementary repairs with additive costs. -/
private lemma word {j : Label P}
    {S : Set (Mask P)} {g : I → Mask P} {z : Mask P} {n : ℕ}
    (move : ∀ a ∈ S, Match g (fun i => g i * a) d ∧ IdentityTransport C j g (fun i => g i * a) e)
    (hz : z ∈ S ^ n) :
    IdentityTransport C j g (fun i => g i * z) (n * (e + 2 * d)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdentityTransport.refl C j g
  | succ n ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    -- Adjust the remaining corrections to start after the first shift.
    simp only [← mul_assoc]
    refine (trip.trans (IdentityTransport.rematch (· * b) m.symm (ih hb))).mono ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

end

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

local notation "W" => span P 360  -- letter truncation, larger than masks being compared
local notation "ε" => exp (-P.X / 5) ^ 4  -- per-operation leakage or mismatch allowance
local notation "Idx" => Box P.s L × A.J

private lemma large : (P.s : ℝ)^4 ≤ L := by
  scl unfold [span] only [scale_bounds P, hL]

private lemma scales : Scales P.s L (L / (8 * P.s)) :=
  Scales.of_ge (s_min P) (large hL)

private lemma stable {z : Mask P} (hz : Tiny W z) :
    Match Box.val (fun i : Box P.s L => i.val * z) ε := by
  refine match_mono (Box.match_right (scales hL) ?_).symm ?_
  · refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr ?_)
    scl unfold [span] only [scale_bounds P, hL, show 1 ≤ r.step from r.step_pos]
  · scl unfold [span] only [scale_bounds P, hL]

private lemma initial_match {x : Mask P} (hx : Tiny (span P 380) x) :
    Match (fun b : Idx => b.1.val) (fun b => b.1.val * x) ε :=
  match_batch fun _ => stable hL (hx.mono (by scl unfold [span] only [scale_bounds P]))

private lemma card (hL' : L ≤ P.H) :
    Fintype.card Idx ≤ C.q ^ 3 := by
  rw [Fintype.card_prod, pow_succ']
  exact Nat.mul_le_mul (card_box C (large hL) hL') A.card

/-- Repair by one letter. -/
private lemma letter {j : Label P} (hj : j ≠ P.star) :
    ∀ a ∈ alphabet P.s (P.prime j) W,
      Match (fun b : Idx => b.1.val) (fun b => b.1.val * a) ε ∧
      IdentityTransport C j (fun b : Idx => b.1.val) (fun b => b.1.val * a)
        (ε + 2 * ε) := by
  rintro _ ⟨i, t, ht, hd, rfl⟩
  have hW : 0 ≤ W := (span_pos P _).le
  refine ⟨match_batch (fun _ => stable hL (Tiny.simple i hW ht)), ?_⟩
  -- Insert the Hermite node offsets and match again
  -- after the move, undoing this permutation.
  have offsets : Match (fun b : Idx => b.1.val)
      (fun b => b.1.val * simple i (A.node b.2)) ε := by
    refine match_batch fun k => ?_
    change Match Box.val (fun g : Box P.s L => g.val * simple i (A.node k)) ε
    refine stable hL (Tiny.simple i hW ?_)
    scl unfold [span] only [scale_bounds P, A.small k]
  refine IdentityTransport.rematch (· * simple i t) offsets (IdentityTransport.batch fun g => ?_)
  simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
  have hd' : (P.prime j : ℤ) ∣ 0 - t := by rwa [zero_sub, dvd_neg]
  obtain ⟨R, good, congr⟩ := A.helper j hj i g.val 0 t ht hd' (.inr ⟨rfl, rfl⟩)
  exact IdentityTransport.mk good (congr.trans (red_one _))

private lemma repair {j : Label P} (hj : j ≠ P.star) {x y : Mask P} (hx : Tiny (span P 380) x)
    (hy : Tiny (span P 380) y) (hxy : reduceHom P.s (P.prime j) x = reduceHom P.s (P.prime j) y) :
    IdentityTransport C j (fun b : Idx => b.1.val * x) (fun b => b.1.val * y)
      (delta P) := by
  have hlen := length_bound P
  have small : Tiny W (x⁻¹ * y) := by
    refine ((hx.inv (span_pos P _).le).mul hy).mono ?_
    scl unfold [span] only [scale_bounds P, hlen]
  -- Compose the letter repairs and start at the list g*x.
  have t := word (letter hL A hj)
    (small.word (by rw [map_mul, map_inv, hxy, inv_mul_cancel]))
  have r := IdentityTransport.rematch (· * (x⁻¹ * y)) (initial_match hL A hx).symm t
  simp only [Function.comp_def, mul_assoc, mul_inv_cancel_left] at r
  refine r.mono ?_
  scl unfold [delta] only [scale_bounds P, hlen]

end

/-- A repeated box at any admissible scale `L` supports corrections reducing
to the identity modulo the simulation prime power. -/
public theorem exists_pad (C : Setup P) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    Nonempty (Pad C L) := by
  have f : InterpolationScale P (exp (-P.X / 5)) := ⟨le_rfl, by scl only [scale_bounds P]⟩
  obtain ⟨A⟩ := exists_samplingPattern C f
  exact ⟨{
    I := Box P.s L × A.J
    box := Prod.fst
    even := EvenFibers.fst
    card := card hL A hL'
    match_small hx := match_mono (initial_match hL A hx) (by scl unfold [delta] only [scale_bounds P])
    repair _ hj := repair hL A hj
  }⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
