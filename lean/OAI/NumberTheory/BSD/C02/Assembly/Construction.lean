module
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C02.Graphs.Defs
public import OAI.NumberTheory.BSD.C02.Assembly.Raw
public import OAI.NumberTheory.BSD.C02.Entropy.Request

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

/-- Supplies an arithmetic stage satisfying the required conditions
through arbitrarily large primes. -/
class Construction : Prop where
  exists_raw : ∃ C : ℝ, 0 < C ∧ ∃ D : Sep.Schedule,
    ∀ (s : Scale) (F : NF), ∃ t : ∀ v : F.Pl, Tower v,
      ∀ n : ℕ, ∃ p : Nat.Primes, n < p.val ∧ ∃ S : HeckeWeil.G.Stage F.wt,
        Windowed S.toBare ∧ MSeparates D S ∧ HasGraphs F (F.seg p) S ∧
        Raw (goals C s t) (F.seg p) S

end OAI.NumberTheory.BSD.C02
