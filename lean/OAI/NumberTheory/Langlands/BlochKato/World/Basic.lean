module

public import OAI.NumberTheory.Langlands.BlochKato.Projector
public import OAI.NumberTheory.Langlands.BlochKato.Stock
public import OAI.NumberTheory.Langlands.Mooring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaStage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- The world for grade `k` of a reel. -/
structure World (C : Reel K) (k : ℕ) (B E : Base) (r : Arith.Reversal B.R E.R)
    (s : Stock E.R) where
  P : Projector C k B
  bank : Wires E.R
  rf (n : ℕ) : BPort (P.rfBundle r (levelWidth n)) (bank.bundle (.inl n))
  ff (n : ℕ) : BPort (s.spindle.X (levelWidth n)) (bank.bundle (.inl n))
  mooring : Mooring s.regs bank
  mega : Mega bank
  stage : Stage (C.G k) ℝ mega.space
  full : mega.Full stage
  spec (p : Nat.Primes) : Arith.Specialization (mega.m.place (E.prime p))
  good (p) : (spec p).Good

namespace World

variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

instance : W.mega.Quality := W.full.toQuality

/-- RF slot realized in the bank. -/
def rfSlot (n : ℕ) (f : Profile (C.G k)) : (W.bank.bundle (.inl n)).Cut :=
  (W.rf n).cut (W.P.rfSlot r (levelWidth n) f)

/-- FF slot realized in the bank. -/
def ffSlot (n : ℕ) (f : Profile (C.A k)) : (W.bank.bundle (.inl n)).Cut :=
  (W.ff n).cut (s.spindle.slot (levelWidth n) (C.F k) f)

end World

end OAI.NumberTheory.Langlands.BlochKato
