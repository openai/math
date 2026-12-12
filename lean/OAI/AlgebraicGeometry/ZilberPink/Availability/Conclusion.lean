module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measure
public import OAI.AlgebraicGeometry.ZilberPink.Availability.SynchronizedClass

/-!
# Availability conclusion

Answering a question at a family of markings. A common β per laurentComplex;
one measurement per spot (laurentComplex × packet). A transmission synchronizes
at spots and compares sizes across packets at filter-many desks.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open Matrix Period PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [AutWorld M]

/-- Target case for a given card, jump and gauge. -/
def display (X : InternalSystem) {I : Ix} {L : PacketBook I}
    (e : ★TensorExpr) [Finite (X.track e).E] {K : Subfield (★ℂ)}
    (d : (X.track e).E → ℤ) (F : ModuleFlag K (X.track e).E)
    {i : I.E} (p : CardAt L i) (u : Jump X) (D : GL (X.track e).E (★ℝ)) :
    Case (X.track e).E :=
  ⟨awake X e (rotate K (cardAut p)) F (landing X u), asleep X e d (landing X u), D⟩

structure Answer (X : InternalSystem) (m v : ℕ) (N : ℕ → ℕ)
    (I : Ix) (L : PacketBook I) (k b₀ b₁ : ★ℝ)
    (K : Subfield (★ℂ)) (j : ∀ i, CardAt L i → Jump X)
    (e : ★TensorExpr) [Finite (X.track e).E]
    (d w : (X.track e).E → ℤ) (F : ModuleFlag K (X.track e).E) where
  U : SynchronizedLattices.{1} (sLog k) I.E
  β : U.Desk → ★ℝ
  interval (t) : β t ∈ Set.Icc b₀ b₁
  meter (s : U.Spot) : Measure k (β s.1) v N (U.board s)
  pick (s : U.Spot) : CardAt L s.2
  D : U.Spot → GL (X.track e).E (★ℝ)
  cost (s) : Both (Cost k m) (D s)
  exact_low (s) : LowJump X k (j _ (pick s)) → D s = weightGauge k w
  chroma_bound (s) : Both (Poly k) (chroma X e (landing X (j _ (pick s))))
  marker (i : Type) [DecidableEq i] [Fintype i] [FrameIx i]
    {J} : Valid k J → U.Sync (fun s => (meter s).run J (Case.marker i))
  read {J} : Valid k J → U.Sync (fun s =>
    ValuedLattice.pull (J.pMap (jumpMove X e (j _ (pick s))).val)
      ((meter s).run J (display X e d F (pick s) (j _ (pick s)) (D s))))

def Available (X : InternalSystem) : Prop :=
  ∃ (c v : ℕ) (N : ℕ → ℕ),
  ∀ {I L k α b₀ b₁ K x j} {e : ★TensorExpr} [Finite (X.track e).E] {n d w F},
    Question X I L k α b₀ b₁ K x j e n d w F →
    Nonempty (Answer X (c*n) v N I L k b₀ b₁ K j e d w F)

end OAI.AlgebraicGeometry.ZilberPink.Availability
