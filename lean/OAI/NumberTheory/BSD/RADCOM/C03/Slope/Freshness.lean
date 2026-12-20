module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Has infinitely many pairwise coprime places. No extended specialization required. -/
def InfPlaces (W : Coh) : Prop :=
  ∃ v : ℕ → W.Place, Pairwise fun i j => (v i).Coprime (v j)

theorem InfPlaces.of_infinite {W : Coh} {ι : Type*} [Infinite ι] (v : ι → W.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : W.InfPlaces :=
  ⟨v ∘ Infinite.natEmbedding ι, fun _ _ hne =>
    h ((Infinite.natEmbedding ι).injective.ne hne)⟩

class Freshness : Prop where
  tilt {W : Coh} [W.Strict] [W.Metric] [W.Dense] [W.TensorCompat]
    (h : W.InfPlaces) : W.TiltCompat
  push {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
    (h : W.InfPlaces) : V.InfPlaces
  P_fin {W V : Coh} [W.Strict] [W.Metric] [W.Dense] [V.Strict] [V.Metric] (F : W.Map V)
    (h : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A)
    {A} (ha : W.Bundle A) {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

/-- Over dense categories with infinitely many places, slope preservation
suffices for a strong map. -/
abbrev Map.asStrong [Freshness] {W V : Coh}
    [W.Strict] [W.Metric] [W.Dense] [V.Strict] [V.Metric] (F : W.Map V)
    (h : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A) : W.Strong V where
  toMap := F
  P_fin := Freshness.P_fin F h hs

end OAI.NumberTheory.BSD.RADCOM.Coh
