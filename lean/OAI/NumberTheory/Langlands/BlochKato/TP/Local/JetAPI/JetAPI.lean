module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Early
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent

/-! # The marker supply theorem (interface) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Studio Cap ED

/-- From polynomial actions in an excellent geometry: globe actions with
the marker laws and expense bounds. -/
class JetAPI : Prop where
  early {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {R : Type} [CommRing R] [IsReduced R] [Algebra K0 R]
      [Quartic] [Package]
      {A : Chart (Pole K)} {w : Widths} {B : Budget R (Cost (Pole K))} [B.Scalar]
      {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
      [SMulCommClass K0 E.R R]
      (he : Excellent A w B E) (ha : A.width = Pole.width) (hl : w.l = aperture)
      (hi : Billed B E (Pole.pin K))
      (P : (B.cadre E w).Pigment)
      (hp : ∀ (m : ℕ) [NeZero m] d r,
        P.low m d r = {x | B.Gauge (d, 0) r (B.includeCadre E w (Coef.pair m) x)}) :
      ∃ G : ℕ → Globe, ∃ g : (B.cadre E w).Gnomon G, (∀ i, (G i).Works) ∧ g.Early P

theorem JetAPI.obtain_all [JetAPI] {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {R : Type} [CommRing R] [IsReduced R] [Algebra K0 R]
    [Quartic] [Package]
    {A : Chart (Pole K)} {w : Widths} {B : Budget R (Cost (Pole K))} [B.Scalar]
    {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
    [SMulCommClass K0 E.R R]
    (he : Excellent A w B E) (ha : A.width = Pole.width) (hl : w.l = aperture)
    (hi : Billed B E (Pole.pin K))
    (P : (B.cadre E w).Pigment)
    (hp : ∀ (m : ℕ) [NeZero m] d r,
      P.low m d r = {x | B.Gauge (d, 0) r (B.includeCadre E w (Coef.pair m) x)}) :
    ∃ G : ℕ → Globe, ∃ g : (B.cadre E w).Gnomon G, (∀ i, (G i).Works) ∧ g.Balanced P := by
  obtain ⟨G,g,w,b⟩ := JetAPI.early he ha hl hi P hp
  exact ⟨G,g,w,b.balanced⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
