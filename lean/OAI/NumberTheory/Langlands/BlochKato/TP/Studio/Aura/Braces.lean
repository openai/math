module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shade

/-!
# Aura's dust dock
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale CX DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K)

structure Braces : Prop extends A.Alloy where
  shade_ok (p : ℕ) [Fact p.Prime] : (A.shade p).OK
  shadow (p : ℕ) [Fact p.Prime] (I : Batch) :
    (A.salt I).Shadow p _ (A.spill p I)

namespace Braces
variable {A} (b : A.Braces) (p : ℕ) [Fact p.Prime] (I : Batch)

abbrev dock : Dock (b.raft I) (A.reef p I) (b.sky I) :=
  (b.shadow p I).dock (b.stir I) ((b.shade_ok p).migrate_goes I)

end Braces
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
