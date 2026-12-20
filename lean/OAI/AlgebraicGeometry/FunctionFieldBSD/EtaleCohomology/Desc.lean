module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescSection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# fpqc descent

Interface for effective descent of lines via frames, and of vector bundles
via Zariski-local trivializations.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

class FPQC : Prop where
  line {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] [Surjective f] [QuasiCompact f]
    (L : Y.Line) (δ : (pullback f f).Rawˣ)
    (reg : ((pullback.fst f f).lineMap L / (pullback.snd f f).lineMap L).Reg δ.val)
    (cocycle : ∀ {Z : Scheme.{0}} (a b c : Z ⟶ Y)
      (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f),
      (pullback.lift a b h).rawMap δ * (pullback.lift b c k).rawMap δ =
        (pullback.lift a c (h.trans k)).rawMap δ) :
    ∃ M : X.Line, ∃ e : Y.Rawˣ, (L / f.lineMap M).Reg e.val ∧
      (pullback.fst f f).rawMap e = ↑δ * (pullback.snd f f).rawMap e
  matrix {X Y : Scheme.{0}} (f : Y ⟶ X) [IsAffine X] [IsAffine Y]
    [Flat f] [Surjective f]
    {i : Type} [Fintype i] [DecidableEq i]
    (G : Matrix i i Γ(pullback f f, ⊤)) (unit : IsUnit G)
    (cocycle : ∀ {Z : Scheme.{0}} (a b c : Z ⟶ Y)
      (h : a ≫ f = b ≫ f) (k : b ≫ f = c ≫ f),
      G.map (pullback.lift a b h).appTop * G.map (pullback.lift b c k).appTop =
        G.map (pullback.lift a c (h.trans k)).appTop)
    (x : X) :
    ∃ M : Matrix i i Γ(Y, ⊤), ∃ U : X.Opens, x ∈ U ∧ f ⁻¹ᵁ U = Y.basicOpen M.det ∧
      M.map (pullback.fst f f).appTop = G * M.map (pullback.snd f f).appTop

end OAI.AlgebraicGeometry.FunctionFieldBSD
