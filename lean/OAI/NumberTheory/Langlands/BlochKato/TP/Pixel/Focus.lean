module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Lace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb

/-!
# Pixel: cell-pair focus

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Light _root_.Topology

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Each cell pair sees at most one tooth. -/
def Focused (c : Comb K) (a b : Lace K) : Prop :=
  ∀ j k, Set.Subsingleton {i | Spots (a.cell j) (b.cell k) (c.F i)}

/-- Each incidence approximates the value at tooth tag. -/
def Legible (c : Comb K) (β : TimeGroup K → ℝ) (δ : ℝ) (a b : Lace K) : Prop :=
  ∀ i j k, Spots (a.cell j) (b.cell k) (c.F i) →
    |β (a.tag j / b.tag k) - β (c.tag i)| ≤ δ


end
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure FocusAPI : Prop where
  lace {x : Anchor K} {U} : 0 ≤ x → U ∈ 𝓝 (1 : TimeGroup K) →
    ∃ l : Lace K, l.total = Pole.anchor x ∧ l.Fine U
  focus {R : Rates K} {c : Comb K} : c.OK R →
    ∃ U ∈ 𝓝 (1 : TimeGroup K),
      ∀ a b : Lace K, a.Fine U → b.Fine U → Focused c a b
  legible {R : Rates K} {c : Comb K} {β δ ε} :
    c.OK R → Continuous β → c.Sampled β δ → δ < ε →
    ∃ U ∈ 𝓝 (1 : TimeGroup K),
      ∀ a b : Lace K, a.Fine U → b.Fine U → Legible c β ε a b

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
