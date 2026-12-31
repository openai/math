module

public import OAI.NumberTheory.Langlands.AG.OrbitSpace
public import OAI.NumberTheory.Langlands.AG.ChowSupport
public import OAI.NumberTheory.Langlands.AG.ChowDimension
public import OAI.NumberTheory.Langlands.AG.BivCore
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.NoetherianSpace
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Geometry on k-points over alg. closed k: interface reducing to points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open Topology TopologicalSpace

variable {k : Type} [Field k] {X Y : Space k}

/-- Integral weight of a topological set, as a sup of point degrees.
(Use for spaces of finite dimension.) -/
def mass (S : Set X.Pt) : WithBot ℤ := (dimSet S).map (fun d => d.toNat)

namespace RatTopology

/-- CAUTION: scope locally for convenience only. Always annotate sets
of k-points to use the BasePts type, not reducible-to-it products;
this is NOT axiomatically or definitionally a product topology. E.g.
use cross instead of Set.prod. -/
scoped instance instRatTopology : TopologicalSpace X.BasePts :=
  .induced ratPt inferInstance

end RatTopology

open scoped RatTopology

def cross (s : Set X.BasePts) (t : Set Y.BasePts) : Set (X ×ₛ Y).BasePts := s ×ˢ t

def tr (S : Set X.Pt) : Set X.BasePts := ratPt ⁻¹' S
def veil (s : Set X.BasePts) : Set X.Pt := closure (ratPt '' s)

open Classical in
/-- Unique representative on all points, for constructible sets. -/
def coat (s : Set X.BasePts) : Set X.Pt :=
  if h : ∃ S, IsConstructible S ∧ tr S = s then h.choose else veil s

abbrev loc (s : Set X.BasePts) : Space k := locus (coat s)

/-- Outer dimension = dim of closure. -/
def wt (s : Set X.BasePts) : WithBot ℤ := mass (veil s)

abbrev Thin (s : Set X.BasePts) (n : ℤ) : Prop := wt s ≤ (n : WithBot ℤ)

variable (k)

class PlotAPI [BM (Space k)] : Prop where
  t0 (X : Space k) [Good X] : T0Space X.Pt
  noeth (X : Space k) [Good X] : NoetherianSpace X.Pt
  finite (X : Space k) [Good X] : dim X ≠ ⊤
  generic {X : Space k} [Good X] {S} :
    IsClosed S → IsIrreducible S → ∃ x : X.Pt, closure {x} = S

  prod (X Y : Space k) [Good X] [Good Y] : Good (X ×ₛ Y)
  pb {X Y Z : Space k} [Good X] [Good Y] [Good Z] (f : X ⟶ Z) (g : Y ⟶ Z) : Good (pb f g)

  locus_good {X : Space k} [Good X] {S : Set X.Pt} : IsLocallyClosed S → Good (locus S)
  locus_emb {X : Space k} [Good X] {S : Set X.Pt} :
    IsLocallyClosed S → IsEmbedding (ptMap (locus.incl S))
  locus_uc {X : Space k} [Good X] {S : Set X.Pt} :
    IsClosed S → UniversallyClosed (locus.incl S)
  diagonal (X : Space k) [Good X] :
    UniversallyClosed (Space.prod.lift (𝟙 X) (𝟙 X))

  inj (X : Space k) [Good X] : Function.Injective (ratPt (X:=X))
  rat_closed {X : Space k} [Good X] (x : X.BasePts) : IsClosed {ratPt x}
  enough {X : Space k} [Good X] {S : Set X.Pt} :
    IsConstructible S → S.Nonempty → (tr S).Nonempty

  image {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) {S} :
    IsConstructible S → IsConstructible (ptMap f '' S)

  upper {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) {S} (h : IsConstructible S)
      (d : WithBot ℕ∞) (le : ∀ y ∈ ptMap f '' S, IsClosed {y} →
        dimSet (S ∩ ptMap f ⁻¹' {y}) ≤ d) :
    dimSet S ≤ dimSet (ptMap f '' S) + d
  lower {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) {S} (h : IsConstructible S)
      (d : WithBot ℕ∞) (ge : ∀ y ∈ ptMap f '' S, IsClosed {y} →
        d ≤ dimSet (S ∩ ptMap f ⁻¹' {y})) :
    dimSet (ptMap f '' S) + d ≤ dimSet S
  levels {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) {S} (h : IsConstructible S)
      (P : WithBot ℕ∞ → Prop) :
    ∃ T, IsConstructible T ∧ ∀ y : Y.Pt, IsClosed {y} →
      (y ∈ T ↔ P (dimSet (S ∩ ptMap f ⁻¹' {y})))

namespace RatTopology
attribute [scoped instance low] PlotAPI.t0 PlotAPI.noeth PlotAPI.prod PlotAPI.pb
end RatTopology
