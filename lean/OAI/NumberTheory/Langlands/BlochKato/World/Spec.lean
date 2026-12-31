module

public import OAI.NumberTheory.Langlands.BlochKato.World.Basic
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

/-! ## The specialization at each rational prime -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

noncomputable abbrev locality (p : Nat.Primes) : W.mega.S.Place :=
  W.mega.m.place (E.prime p)

instance instGood (p : Nat.Primes) : (W.spec p).Good := W.good p

theorem weight [E.Regular] (p : Nat.Primes) : (W.locality p).weight = 1 := by
  rw [Arith.Map.weight_place, Base.weight_prime]

theorem coprime [E.Regular] : Pairwise (fun p q => (W.locality p).Coprime (W.locality q)) :=
  fun _ _ h => (W.mega.m.coprime_iff rfl rfl).mpr (E.coprime_prime h)

end OAI.NumberTheory.Langlands.BlochKato.World
