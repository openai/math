module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-! # Spreading out -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Filter

variable (k) in
/-- A property of morphisms of spaces. -/
abbrev ArrowProp :=
  ∀ {X Y : Space k}, (X ⟶ Y) → Prop

variable (k) in
/-- For morphisms of finite presentation, a property spreads out
if it holds eventually once it holds in the limit.

Concretely: let `f` be of finite presentation over the `i`-th stage.
If the property holds for its pullback over the limit, it holds for
its pullback over every sufficiently high stage. -/
def Spreads (P : ArrowProp k) : Prop :=
  ∀ ⦃ι : Type⦄ [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    ⦃s : InvSystem k ι⦄ ⦃L : Space k⦄ ⦃π : (i : ι) → L ⟶ s.obj i⦄,
    s.IsAffineLimit π →
    ∀ ⦃i : ι⦄ ⦃X : Space k⦄ ⦃f : X ⟶ s.obj i⦄, FinitePresentation f →
      ∀ ⦃Y : Space k⦄ ⦃a : Y ⟶ X⦄ ⦃g : Y ⟶ L⦄, IsPullback a g f (π i) → P g →
      ∀ᶠ j in atTop, ∀ (e : i ≤ j) ⦃Z : Space k⦄ ⦃b : Z ⟶ X⦄ ⦃r : Z ⟶ s.obj j⦄,
        IsPullback b r f (s.map e) → P r

lemma Spreads.and {P Q : ArrowProp k} (hp : Spreads k P) (hq : Spreads k Q) :
    Spreads k (fun f => P f ∧ Q f) := by
  intro _ _ _ _ _ _ _ h _ _ _ hf _ _ _ sq hg
  exact ((hp h hf sq hg.1).and (hq h hf sq hg.2)).mono
    (fun _ hh e _ _ _ hs => ⟨hh.1 e hs, hh.2 e hs⟩)

lemma Spreads.top : Spreads k (fun _ => True) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Eventually.of_forall fun _ _ _ _ _ _ => trivial

end OAI.NumberTheory.Langlands.AG.InvSystem

end
end

/-! ## Descent of schemes of finite presentation (interface) -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open InvSystem

/-- Spreading-out interface. -/
class AffineSpreadLaw : Prop extends AffineLimitLaw where
  isIso {k : Type} [CommRing k] : Spreads k (fun f => IsIso f)
  affine {k : Type} [CommRing k] : Spreads k Affine
  openImm {k : Type} [CommRing k] : Spreads k OpenImm
  closedImm {k : Type} [CommRing k] : Spreads k ClosedImm
  separated {k : Type} [CommRing k] : Spreads k Separated
  smooth {k : Type} [CommRing k] : Spreads k Smooth
  etale {k : Type} [CommRing k] : Spreads k Etale
  /-- Descent of schemes of finite presentation, optionally with any
  property that spreads out. -/
  descend {k : Type} [CommRing k] {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {L : Space k} {π : (i : ι) → L ⟶ s.obj i}
    (h : s.IsAffineLimit π) {Y : Space k} {g : Y ⟶ L} (hg : FinitePresentation g)
    {P : ArrowProp k} (hp : Spreads k P) (hpg : P g) :
    ∃ (i : ι) (X : Space k) (a : Y ⟶ X) (f : X ⟶ s.obj i),
      IsPullback a g f (π i) ∧ FinitePresentation f ∧ P f

end OAI.NumberTheory.Langlands.AG
