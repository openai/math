module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Inks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Ounce
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Spigot

/-!
# The reduced shade of Aura

At a rational prime, use a pair of copies of the corresponding
coefficient group at its level. The source is also paired.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale CX DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K)

variable (p : ℕ) [Fact p.Prime]

theorem ounce_light : Ounce (light p) :=
  qp_light p

abbrev shade := A.raw (light p)

abbrev reduct : A.ink.Nib (A.shade p) :=
  fun n => A.fixed.map (flit p n)

theorem pierces (h : A.fixed.Vertical) :
    A.ink.Pierces (A.shade p) (A.reduct p) (level p) :=
  (flit_spec p).mono fun _ hn d hd => h.mod _ _ hn.1 hn.2 d hd

abbrev spill (I : Batch) :
    (A.ink.F I).A ⟶d ((A.shade p).F I).A :=
  A.ink.spigot (A.shade p) I (A.reduct p)

/-- Migrated shade hull. -/
abbrev reef (I : Batch) : Hull A.Z I K :=
  ⟨_, (A.shade p).poolSpin I⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
