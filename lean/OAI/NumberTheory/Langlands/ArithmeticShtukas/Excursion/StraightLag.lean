module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Pure lag missions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Excursion

variable {b : U.Branch V} {k : J → s.Packet → ℤ} {d : Donor K}
variable {x : Ramp g.clock I}

lemma straight_drive (d : Donor K) (b : U.Branch V) (k : J → s.Packet → ℤ) :
    (straight g s I d).drives b k = fun j => d.frobs (k j) :=
  funext fun _ => one_mul _

lemma Eligible.straight_lag (h : (straight g s I d).Eligible S U x) (hk : Lags.Fresh b k) :
    (straight g s I d).Exposure S b k x (x.reindex b.base) := by
  have e : (straight g s I d).hues x = x := Config.relagRamp_one
  simpa only [e] using h.exposure (Eventually.of_forall hk)

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
