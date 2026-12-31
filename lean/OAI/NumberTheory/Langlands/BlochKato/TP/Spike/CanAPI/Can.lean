module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.RawSharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment

/-!
# Canning PP profiles

API for transferring raw sharp and mixed estimates along a coding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open ArithmeticGeometry.Langlands

open TP.Script ED
open scoped Ac

/-- If a board over the limit category is coded by raw wires and pigments,
sharp and mixed estimates in stages give physicality.

Lane formula uses coded columns before clipping to the current wire
(the clipping is intrinsic in `cols`).
-/
class CanAPI : Prop where
  physical {D P V B : Type} [AddCommGroup P] [Preorder P] [AddCommGroup B] [Lattice B]
    [Division] [TorsionData]
    {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    [Serre.Available.{0}] {U : UFrame I}
    [Script.Scalar (U.ranked C).cat]
    (c : Catalog D P) (μ : Catalog.MixedRate D V) (j : P → B) (hj : Monotone j)
    (b : Board (U.ranked C).cat Bool B V)
    (a : (i : I) → Raw (C i) (Bool → B))
    (code : Raw.Coding a b.grid)
    (γ : (i : I) → Bool → Pigment V (a i).Y)
    (lane : ∀ k l, l.Valid → ∀ p, b.lane k l p = code.cols p (fun i => γ i k l))
    (J : (i : I) → D → Sb (a i).Y)
    (sharp : c.RawSharp U.f (fun i p => (a i).w (j ∘ p)) J)
    (mixed : c.RawMixed μ U.f (fun _ => sbSize)
      (fun i d p => {x | x ∈ J i d ⊓ (a i).w (j ∘ p)})
      (fun i k l p => {x | bipro.tuple x ∈ (γ i k).clip l ((a i).w (j ∘ p))})) :
    b.Physical c μ j

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
