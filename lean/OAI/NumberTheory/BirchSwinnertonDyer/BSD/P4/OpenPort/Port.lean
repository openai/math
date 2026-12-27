module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Core


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open P5.Long

structure Port extends Horizon where
  big : T₀ ^ 2 ≤ T
  S : Finset Nat.Primes
  spaced : Spaced (20*T) S
  cost (p : Nat.Primes) : p ∈ S → Real.log p.val ≤ 160*T
  giant : Nat.Primes
  giant_mem : giant ∈ S
  giant_large : 20*T < Real.log giant.val

lemma Port.guarded (d : Port) : Guarded d.S :=
  d.spaced.mono (d.big.trans (by linarith [d.one_le]))

lemma Port.spaced' (d : Port) : Spaced (5*d.T) d.S :=
  d.spaced.mono (by linarith [d.one_le])

abbrev Ports (Y : Primary) := {d : Port // Entry d.S Y}

abbrev Ports.entry {Y : Primary} (d : Ports Y) : Entries d.val.S := ⟨Y,d.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
