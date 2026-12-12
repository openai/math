module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.Padding
public import OAI.NumberTheory.EffectiveVojta.Obstruction.HermiteCost
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

/-- Use the original shift and its least residues. -/
private def shift (t : ℤ) (i : Label P) : ℤ :=
  if i = P.star then t else t % (P.prime i ^ P.s : ℕ)

private lemma shift_zero (i : Label P) : shift 0 i = 0 := by simp [shift]

private lemma shift_star (t : ℤ) : shift t P.star = t := ite_eq_left rfl

private lemma small_shift (t : ℤ) {i : Label P} (hi : i ≠ P.star) :
    |(shift t i : ℝ)| ≤ exp (span P 385) := by
  rw [shift, ite_eq_right hi]
  exact small_mod P hi t

/-- Representatives of masks at one node. -/
private def point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) (i : Label P) :
    Mask P :=
  rep g i * simple k (shift t i + A.node j)

private lemma fits_point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) :
    FitsLabel (point A g k t j) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · have bound : |((shift t i + A.node j : ℤ) : ℝ)| ≤ exp (span P 383) := by
      rw [Int.cast_add]
      refine (abs_add_le ..).trans ?_
      scl unfold [span] only [scale_bounds P, A.small j, small_shift t hi]
    rw [point, rep, ite_eq_right hi]
    refine ((tiny_reduce P hi g).mul (Tiny.simple k (span_pos P _).le bound)).mono ?_
    scl unfold [span] only [scale_bounds P]
  · simp only [point, shift, rep, ite_eq_right hi, ite_eq_left, map_mul,
      reduceHom_reduce, reduceHom_simple, Int.cast_add, ZMod.intCast_mod]

/-- Corrected Hermite matrices at the helpers, the original at target. -/
private lemma raw (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i j => point A g k 0 j i)
      (fun i j => point A g k t j i)
      (f ^ 4) := by
  simp only [point, shift_zero, zero_add]
  refine CongruentTransport.mk (R₀ := A.mat t) ?_ ?_
  · simpa only [rep_star, shift_star] using A.star k g t ht
  · intro i hi
    refine A.helper i hi k (rep g i) t (shift t i) ?_ ?_ (.inl rfl)
    · scl unfold [span] only [scale_bounds P, small_shift t hi]
    · rw [shift, ite_eq_right hi]
      exact dvd_trans (b := ((P.prime i ^ P.s : ℕ) : ℤ))
        (by exact_mod_cast dvd_pow_self (P.prime i) (NeZero.ne P.s))
        (by exact Int.dvd_self_sub_emod ..)

/-- Insert pad, repair to the canonical representatives at both ends. -/
private lemma padded (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i (jb : A.J × b.I) => b.enc i (point A g k 0 jb.1 P.star) jb.2)
      (fun i jb => b.enc i (point A g k t jb.1 P.star) jb.2)
      (delta P + f ^ 4 + delta P) := by
  let dst (t : ℤ) (i : Label P) (jb : A.J × b.I) :=
    b.mask jb.2 * point A g k t jb.1 i
  have along : CongruentTransport C (dst 0) (dst t) (f ^ 4) :=
    .batch_right fun v => (raw A g k t ht).leftTranslate (fun _ => b.mask v)
  refine (CongruentTransport.trans ?_ along).trans ?_
  · exact .batch fun j => b.of_enc (x := point A g k 0 j) (fits_point A g k 0 j)
  · exact .batch fun j => b.to_enc (x := point A g k t j) (fits_point A g k t j)

/-- Use the shift `-t` at the other end to construct the reverse transport,
as in `ABC.Transport.Hermite.established`. -/
public theorem move (k : Fin P.s) (g : Mask P) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    FoldableTransport C b.enc
      (fun j => g * simple k (A.node j))
      (fun j => g * simple k t * simple k (A.node j))
      (delta P + f ^ 4 + delta P) := by
  constructor
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, simple_add]
      using padded b A (u * g) k t ht
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, ← simple_add,
      add_neg_cancel_left]
      using padded b A (u * g * simple k t) k (-t) (by simpa using ht)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
