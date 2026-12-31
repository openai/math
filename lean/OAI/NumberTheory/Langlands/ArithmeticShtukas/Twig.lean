module

public import OAI.NumberTheory.Langlands.WireSys.Flag
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
A shear witness in a particular fibre: `g` is close on the spectator,
read exactly as an inverse image of a positive background flag `z`.
Rational-level testing convenient when using Baire many fibres.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
variable {N : Ac} [Tensor N] (S : WireSys N) [S.Complete]
variable {X Q Y : N}

structure Twig (f : Mor (X ⊗ₒ Q) Y) (lo hi v ε : ℝ)
    (z : S.Flag Y) (g : S.Flag (X ⊗ₒ Q)) (x : S.Flag X) : Prop where
  low : z.ge lo = ⊤
  mean : z.mean = v
  pre (u : ℚ) : g.ge u =
    (Score.constant hi).ge u ⊓ S.pre f (z.ge u)
  near : dist ((S.rankCyl Q).mapScore2 x) g ≤ ε * √(S.mass X * S.mass Q)

private lemma le_levels {L : Type*} [CompleteLattice L]
    (a : L) (b : Score L) (u : ℝ) :
    a ≤ b.ge u ↔ ∀ q : ℚ, q < u → a ≤ b.ge q := by
  refine ⟨fun h q hq => h.trans (b.ge_antitone hq.le), fun h => ?_⟩
  rw [b.ge_eq]
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨q, hq, hqu⟩ := exists_rat_btwn ht
  exact (h q hqu).trans (b.ge_antitone hq.le)

lemma Twig.pre_all {S : WireSys N} [S.Complete]
    {f : Mor (X ⊗ₒ Q) Y} {lo hi v ε z g x}
    (h : Twig S f lo hi v ε z g x) (u : ℝ) :
    g.ge u = (Score.constant hi).ge u ⊓ S.pre f (z.ge u) := by
  apply eq_of_forall_le_iff
  intro a
  rw [le_inf_iff, ← S.map_le_iff, le_levels a _ u, le_levels a _ u, le_levels (S.map f a) _ u]
  simp only [h.pre, le_inf_iff, ← S.map_le_iff, forall_and]

lemma Twig.le {S : WireSys N} [S.Complete]
    {f : Mor (X ⊗ₒ Q) Y} {lo hi v ε z g x}
    (h : Twig S f lo hi v ε z g x) :
    Score2.constant lo ≤ z := by
  intro t
  change (Score.constant lo).ge t ≤ _
  rw [Score.ge_constant]
  split
  · rename_i ht
    exact h.low.ge.trans (z.ge_antitone ht)
  · exact bot_le

end OAI.NumberTheory.Langlands.ArithmeticShtukas
