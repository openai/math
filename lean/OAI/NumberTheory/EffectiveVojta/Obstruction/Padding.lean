module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportPadding
public import OAI.NumberTheory.EffectiveVojta.Obstruction.FoldableTransport
import OAI.NumberTheory.ABC.Transport.Matrix
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

/-- A tiny representative at each replacement scenario. -/
def FitsLabel (x : Label P → Mask P) : Prop :=
  ∀ i, i ≠ P.star → Tiny (span P 380) (x i) ∧
    reduceHom P.s (P.prime i) (x i) = reduceHom P.s (P.prime i) (x P.star)

/-- Use canonical representatives in the replacements. -/
def rep (x : Mask P) (i : Label P) : Mask P :=
  if i = P.star then x else reduce (P.prime i) x

lemma rep_star (x : Mask P) : rep x P.star = x := ite_eq_left rfl

lemma fits_rep (x : Mask P) : FitsLabel (rep x) := by
  intro i hi
  rw [rep_star, rep, ite_eq_right hi]
  exact ⟨(tiny_reduce P hi x).mono (by scl unfold [span] only [scale_bounds P]),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad C L)

/-- The encoding for folding. -/
def enc (i : Label P) (x : Mask P) (j : b.I) : Mask P :=
  b.mask j * rep x i

variable {x y : Label P → Mask P}

/-- Correct the helper representatives and use the identity at the target. -/
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x P.star = y P.star) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (delta P) := by
  classical
  refine CongruentTransport.mk (transport_one ?_) ?_
  · simp [h]
    unfold delta
    positivity
  · intro i hi
    obtain ⟨R, good, eq⟩ := b.repair i hi (hx i hi).1 (hy i hi).1
      (by rw [(hx i hi).2, (hy i hi).2, h])
    exact ⟨R, good, eq.trans (red_one _).symm⟩

/-- Pass to canonical representatives, with padding. -/
theorem to_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.enc i (x P.star) j)
      (delta P) :=
  b.amendment hx (fits_rep (x P.star)) (rep_star _).symm

/-- Pass to any tiny representatives, with padding. -/
theorem of_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.enc i (x P.star) j) (fun i j => b.mask j * x i)
      (delta P) :=
  b.amendment (fits_rep (x P.star)) hx (rep_star _)

end Pad
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
