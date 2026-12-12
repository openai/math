-- The modular divisibility calculation also follows Mathlib.NumberTheory.Padics.RingHoms.
/-
Copyright (c) 2020 Johan Commelin, Robert Y. Lewis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Robert Y. Lewis
-/
module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.Padding
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

/-- The label conditions in one channel. -/
structure Admissible (P : ProbeParameters) (y : Label P → ℤ) : Prop where
  star : |(y P.star : ℝ)| ≤ exp (3 * P.H / P.K)
  small : ∀ i, i ≠ P.star → |(y i : ℝ)| ≤ exp (span P 388)
  cong : ∀ i, i ≠ P.star → (P.prime i : ℤ)^P.s ∣ y P.star - y i

/-- The leakage bound is the sum of the matching and correction bounds. -/
def connFee (P : ProbeParameters) : ℝ :=
  delta P + delta P

private theorem Pad.start {x : Mask P} (hx : Tiny (span P 380) x) :
    CongruentTransport C (fun _ => b.mask) (fun i => b.enc i x)
      (connFee P) := by
  have hx' : FitsLabel (P := P) (fun _ => x) := fun _ _ => ⟨hx, rfl⟩
  exact (CongruentTransport.of_match C (b.match_small hx) (fun _ => id)).trans
    (b.to_enc (x := fun _ => x) hx')

variable (y : Label P → ℤ)

private theorem Pad.stop {x : Mask P} (hx : Tiny (span P 380) x)
    (h : FitsLabel (fun i => central P.s (y i) * x)) :
    CongruentTransport C (fun i => b.enc i (central P.s (y P.star) * x))
      (fun i j => central P.s (y i) * b.mask j) (connFee P) := by
  refine (b.of_enc (x := fun i => central P.s (y i) * x) h).trans (l' := delta P) ?_
  -- Uses centrality to match.
  have comm (i) (u : Mask P) :
      u * (central P.s (y i) * x) = central P.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact CongruentTransport.of_match C (b.match_small hx).symm (fun i u => central P.s (y i) * u)

variable (hy : Admissible P y)
include hy

private lemma fits_central {x : Mask P} (hx : Tiny (span P 385) x) :
    FitsLabel (fun i => central P.s (y i) * x) := by
  intro i hi
  refine ⟨((Tiny.central (span_pos P _).le (hy.small i hi)).mul hx).mono
    (by scl unfold [span] only [scale_bounds P]), ?_⟩
  have he : (y P.star : ZMod (P.prime i ^ P.s)) = y i := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact hy.cong i hi
  simp only [map_mul, reduceHom_central, he]

/-- Wrap a ride realizing a central translation to transport pads. -/
theorem Pad.wrap {J : Type} [Fintype J] {x : J → Mask P} (hx : ∀ j, Tiny (span P 385) (x j))
    {l : ℝ}
    (t : FoldableTransport C b.enc x (fun j => central P.s (y P.star) * x j) l) :
    CongruentTransport C (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central P.s (y i) * b.mask j.2)
      (connFee P + l + connFee P) := by
  have hx' j : Tiny (span P 380) (x j) := (hx j).mono (by scl unfold [span] only [scale_bounds P])
  have path := FoldableTransport.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (CongruentTransport.trans ?_ path).trans ?_
  · exact CongruentTransport.batch fun j => b.start (x := x j) (hx' j)
  · exact CongruentTransport.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y hy (x := x j) (hx j))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
