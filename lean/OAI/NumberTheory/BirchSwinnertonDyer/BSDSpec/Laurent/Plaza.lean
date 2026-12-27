module
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Category conventions for Laurent expansion

Plaza includes the underlying abelian category Δ of actual sections
(to be realized in yet another, more concrete, category).

Here and throughout the Laurent specification, even canonical constructions may
be supplied as data, to allow definitional equality to our own constructions.

Two further categories:
* IP = Ind(Pro Δ), home of sections after allowing poles and completing;
* PIP = Pro(IP), allowing formal variation over stars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent

abbrev Ab := ModuleCat.{0} ℤ

/-- Finite coefficients. -/
abbrev FiniteAb := {M : Ab // Finite M}
abbrev FiniteAb.obj (M : FiniteAb) : Ab := M.val

abbrev Pro (C : Type 1) [LargeCategory C] := (Ind Cᵒᵖ)ᵒᵖ
abbrev Indoors (C : Type 1) [LargeCategory C] := Ind (Pro C)
abbrev Outdoors (C : Type 1) [LargeCategory C] := Pro (Indoors C)

structure Plaza where
  Δ : Type 1
  [cat : LargeCategory Δ]
  [ab : Abelian Δ]
  [hasLimits : HasLimits Δ]
  [hasColimits : HasColimits Δ]
  [ab5 : AB5 Δ]
  [wellPowered : WellPowered.{0} Δ]
  [indoor : Abelian (Indoors Δ)]
  [outdoor : Abelian (Outdoors Δ)]
  inside : Δ ⥤ Indoors Δ
  inside_eq : inside = Ind.yoneda.rightOp ⋙ Ind.yoneda
  out : Indoors Δ ⥤ Outdoors Δ
  out_eq : out = Ind.yoneda.rightOp

attribute [instance] Plaza.cat Plaza.ab Plaza.indoor Plaza.outdoor
attribute [instance] Plaza.hasLimits Plaza.hasColimits Plaza.ab5 Plaza.wellPowered

abbrev Plaza.IP (P : Plaza) := Indoors P.Δ
abbrev Plaza.PIP (P : Plaza) := Outdoors P.Δ

end BSDSpec.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
