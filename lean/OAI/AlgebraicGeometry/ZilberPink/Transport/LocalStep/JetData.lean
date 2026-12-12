module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.BaseChange
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Change

/-!
# Transport to a genuine Kit. cf Jet.Diagonal.Laws.ready
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

namespace Split

open Jet

variable {A R : Type} [CommRing A] [CommRing R] [Fintype G]
variable (d : Split P A) (o : PlaneStep F)

def stub (x : F) : List (qbar × (d.up F)) := [(1,d.inc F x)]

def kit : Kit d.cage (d.up F) := o.f.map d.stub

omit [Fintype G] in
lemma price_stub (σ : qbar →+* R) (x : d.up F →+* R) :
    price σ x ∘ d.stub = x.comp (d.inc F) := by ext; simp [price,stub]

lemma good (σ : qbar →+* R) (x : d.up F →+* R) :
    (d.kit o).Sound (price σ x) ∧
    ∀ g, (d.kit o).Deck g (price σ x) (price σ ((d.up F).push g x)) := by
  simp only [kit,Parts.map_sound_iff,Parts.map_deck_iff,price_stub,push_inc]
  exact ⟨o.sound.map _,fun g => (o.deck g).map (x.comp (d.inc F))⟩

lemma ready [Algebra ℚ A] (b : A →+* qbar) :
    Jet.Ready d.cage (d.up F) (d.kit o) b true :=
  fun σ x _ => d.good o σ x

lemma live (σ : qbar →+* R) (x : d.up F →+* R) :
    Live d.cage (d.up F) (d.kit o) σ x where
  sound := (d.good o _ _).1
  deck := (d.good o _ _).2
  cut_ok _ := (d.good o _ _).1
  cut_deck _ _ := by rw [cut,cut,slide_push]; exact (d.good o _ _).2 _

lemma step (σ : qbar →+* R) {U : Type} [Fintype U] [DecidableEq U]
    (ρ : G →* Perm U) (x y : d.up F →+* R) (n m) :
    Jet.step d.cage (d.up F) (d.kit o) σ ρ x y true n m =
    o.toe ρ n m (x.comp (d.inc F)) (y.comp (d.inc F)) := by
  let δ := y (coord d.cage (d.up F)) - x (coord d.cage (d.up F))
  change Lift.gate _ _ 1 (o.f.col ρ (cut d.cage (d.up F) σ x δ ∘ d.stub))
    (o.f.row ρ (cut d.cage (d.up F) σ y δ ∘ d.stub)) = _
  simp only [cut,price_stub,slide_inc,PlaneStep.toe,RingHom.comp_apply,inc_w]
  rfl

end Split

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
