module

public import OAI.NumberTheory.Langlands.AG.CubeBar
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-! # Basic geometry API of P¹ and A¹ -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

namespace Lyn

structure FactsAt (X : Space k) : Prop where
  proper : Proper (π X)
  smooth : Smooth (π X)
  chart_open (i : Fin 2) : OpenImm (chart X i)
  cover (x : (Lyn X).Pt) : ∃ i, x ∈ Set.range (ptMap (chart X i))
  chart_range :
    Set.range (ptMap (chart X 0)) = (Set.range (ptMap (top X)))ᶜ
  top_closed : ClosedImm (top X)
  affine : Affine (Bar.π X)
  smoothBar : Smooth (Bar.π X)
  irreducible : IsScheme X → IrreducibleSpace X.Pt → IrreducibleSpace (Lyn X).Pt

end Lyn

class LynFacts : Prop where
  facts {k : Type} [CommRing k] (X : Space k) : Lyn.FactsAt X
  finite {k : Type} [CommRing k] {K : CommAlgCat.{0} k} (h : IsField K)
    {S : Set (Lyn (Spec K)).Pt} (hS : IsClosed S) (hn : S ≠ Set.univ) :
    S.Finite

lemma Lyn.facts [LynFacts] (X : Space k) : FactsAt X := LynFacts.facts _
