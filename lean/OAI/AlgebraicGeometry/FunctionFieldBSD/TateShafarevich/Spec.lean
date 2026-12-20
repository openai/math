module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.GroupTheory.Torsion

/-!
# Tate–Shafarevich group interfaces

* `MinSha`: one-primary finiteness (arithmetic consequence of surface theorem).
* `ShaOpen`: elementary comparisons (independent of surface theorem).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Existence of a finite primary component away from characteristic. -/
class MinSha : Prop where
  finite (B : Base) (A : AGp (Sp B.K)) (h : A.AbVar) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ B.p ∧ Finite (AddCommGroup.primaryComponent (B.Sha A) ℓ)

/-- Classes on `w.U` locally trivial at the missing places. -/
def Window.endKer {B : Base} (w : Window B) [IsLocallyNoetherian w.U] (G : AGp w.U) :
    AddSubgroup ((G.et (𝟙 _)).H 1) :=
  ⨅ v ∈ w.ends, ((G.etPull _ (Category.comp_id (Sp.map v.loc ≫ w.η))).H 1).ker

/-- Comparisons with open cohomology and Weil restriction. -/
class ShaOpen : Prop where
  torsion (B : Base) (A : AGp (Sp B.K)) : IsAddTorsion (B.Sha A)
  ends {B : Base} (w : Window B) [IsLocallyNoetherian w.U] (G : AGp w.U)
    (h : G.Good) (proper : IsProper G.alg.π)
    (A : AGp (Sp B.K)) (c : AGp.Cart w.η A G) :
    Nonempty (B.Sha A ≃+ w.endKer G)

  transfer {B C : Base} (f : BaseCover B C)
    (A : AGp (Sp B.K)) (R : AGp (Sp C.K)) (h : WeilRes (Sp.map f.map) R A) :
    Nonempty (C.Sha R ≃+ B.Sha A)

end OAI.AlgebraicGeometry.FunctionFieldBSD
