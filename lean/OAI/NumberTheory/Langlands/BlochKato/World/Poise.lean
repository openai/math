module

public import OAI.NumberTheory.Langlands.BlochKato.World.Spec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.RefineryBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize

/-!
# Arithmetic price corrections at worlds

The rational places have weight one, so no weights in `poise`. `poise` accepts
tuples over any finite subtype, typically that of the bad primes. `Visit`
is an abbreviation for the arithmetic-reference space; even if a point
isn't centered, we take the pairing minus the response of its scalar part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable [LMS.CompletionTheory.{0}]

abbrev Visit (p : Nat.Primes) := W.mega.Ref (W.spec p)

def tip (p : Nat.Primes) (z : W.Visit p) (X : Cut W.mega.space) : ℝ :=
  W.mega.margin (W.spec p) z.pt X

variable {I : Nat.Primes → Prop} [Fintype (Subtype I)]

def poise (z : ∀ p : Subtype I, W.Visit p.1) (X : Cut W.mega.space) : ℝ :=
  ∑ p : Subtype I, W.tip p.1 (z p) X

end OAI.NumberTheory.Langlands.BlochKato.World
