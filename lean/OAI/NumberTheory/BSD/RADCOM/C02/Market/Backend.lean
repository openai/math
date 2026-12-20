module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Pan
public import OAI.NumberTheory.RankCircuits.DeskTheory.API

/-!
# The budget backend

One bridge for the angular estimate: the price realization of a
pressure desk system. Every desk directly gives a usable packet.
The Worlds certify Dusk availability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Momentum
open Filter Topology NumberField

variable {K : Type} [Field K] [NumberField K] {D : Deck}

/-- Backend on a given desk system. -/
structure Office (A : Setup K D.S) {μ : Means D.S K} (P : Prizes D K μ) where
  toPkg {α : Type} (x : Desk A α) : Package D K α
  ok {α : Type} [Finite α] [Nonempty α] (x : Desk A α) :
    P.ok (toPkg x)
  e {α : Type} (x : Desk A α) :
    (toPkg x).e = x.e
  h {α : Type} (x : Desk A α) :
    (toPkg x).h = x.ht
  /-- Availability transfer. Needs the following almost everywhere in
  the positive half-space:
  * Off cone, W projection zero locally.
  * In cone within band, tag locally.
  -/
  paid {α : Type} (x : Desk A α)
    (v : FinPlace K)
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (σ : F →+* Cp v.1) (m : ℕ)
    (cone band : Set Fan.Base) (f : α → 𝓞 F)
    (off : ∀ᵐ q ∂Λ Fan.Base, 0 < q.fst → q ∉ cone →
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → PosBand U →
        (x.world v).M.oe D.frm U ((x.world v).signal f) = 0)
    (onCone : ∀ᵐ q ∂Λ Fan.Base, 0 < q.fst → q ∈ cone → q ∈ band →
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → PosBand U →
        (x.world v).Tag D.frm U σ m f) :
    Paid D σ m cone band ((toPkg x).state v) (f ∘ (toPkg x).read)

def Backend : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
    (T : TPM.Table B u) (l : Lift B u), l.Good →
    ∃ (P : Prizes D K (means T l)) (A : Setup K D.S),
      Laws A ∧ Nonempty (Office A P)

/-- Angular estimate on any compatible backend. -/
def Panorama : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {D : Deck}
    {μ : Means D.S K} (A : Setup K D.S) (P : Prizes D K μ),
    Laws A → Office A P → Pan P C

theorem marketTheorem (h : Backend) (a : Panorama) : MarketTheorem := by
  obtain ⟨C,hC,ha⟩ := a
  refine ⟨C,hC,?_⟩
  intro K _ _ _ D B u T l hl
  obtain ⟨P,A,hA,⟨o⟩⟩ := h T l hl
  exact ⟨P, ha A P hA o⟩

end OAI.NumberTheory.BSD.RADCOM.Rostrum
