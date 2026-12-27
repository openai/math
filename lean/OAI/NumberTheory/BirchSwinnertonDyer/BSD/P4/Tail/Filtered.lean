module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Gr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed

/-!
# Filtered tail hypotheses

On each root, the germ system has a strict, complete model by
systems. On changing roots one can still lift restrictions to the
models, provided a delay is allowed (bounded by corresponding
geometric delays).

Tests:
* Shrinking and Separated Mayer–Vietoris with arbitrarily small
  positive guard in the systems.
* Insertion cubes on the unit annuli.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Stars

universe v u

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasCofilteredLimitsOfSize.{v,v} C]

def trSquare {d} (hd : 0 ≤ d) (s : Square (Sys C)) :
    s.map (Sys.shift d) ⟶ s :=
  (Sys.trNat hd).mapSquare.app s

/-- Rootwise models for a germ system. -/
structure Filtered (X : Subtype p ⥤ Pro C) where
  root (r) : Subtype (Fixed p r) ⥤ Sys C
  good (r A) : ((root r).obj A).Good
  iso (r) : root r ⋙ Sys.run ≅ atRoot X r

variable {X : Subtype p ⥤ Pro C}

namespace Filtered

variable (D : Filtered X)

def model (A : Subtype p) : Model (X.obj A) where
  sys := (D.root A.val.root).obj ⟨_, A.property, rfl⟩
  good := D.good _ _
  iso := (D.iso A.val.root).app ⟨_, A.property, rfl⟩

/-- Delay estimate (only need check when the target has nonempty mask). -/
def Speed : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B) (d e : ℝ), B.val.mask.Nonempty →
    Aster.Delay d A.val B.val → e < d →
    Model.Delay (D.model A) (D.model B) (X.map f) e

variable [LinearOrder ι]

/-- Epic shrinking and guarded subdivision on models. -/
structure Cuts : Prop where
  epic (r) : EpicShrink (D.root r)
  empty (r A) : A.val.mask = ∅ → IsZero ((D.root r).obj A)
  guard (r c h d) (hd : 0 < d) :
    Guard (trSquare hd.le (cutSquare c h (D.root r)))

/-- `Cuts` and also shrink-cube acyclicity on models. -/
structure Basic : Prop extends D.Cuts where
  shrink (r) : AcyclicShrink (D.root r)

/-- Insertion test on unit annuli. -/
def Insert (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ r, AcyclicInsert (D.root r ⋙ Sys.gr) ℓ bw

end Filtered
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
