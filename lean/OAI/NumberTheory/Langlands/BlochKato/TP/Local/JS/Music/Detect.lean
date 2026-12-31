module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Travel

/-!
# Sampled detection goal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)
open _root_.NumberField

abbrev SamplePays (T : Tile) (J : ℕ) (c : ℝ) : Prop :=
  ∀ i : Samples T J, m.Pays (sample T i) c

/-- Detection of arbitrary contact queries by global samples. -/
def Detect (J : ℕ) (w : ℝ) : Prop :=
  ∀ ⦃e⦄ (he : s.zone e) ⦃L : GField⦄ ⦃σ : L.G⦄, e.MonoHue L σ →
    ∀ (T : Tile), w ≤ T.w →
    ∀ ⦃c⦄ (pay : m.SamplePays T J c),
    ∀ (d) (z : Sec F (s.edge e) d),
      (∀ i, m.paid _ _ (pay i) z = 0) →
      ∀ ⦃t⦄ (ht : 0 ≤ t) (a : 𝓞 L),
        m.now he d ht (ask T σ a) ((F.cut _ (s.tx t) _).cycles 0 z) = 0

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
