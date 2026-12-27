module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Hdr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ActivateImpl

/-!
# Compatibility of periods with pool activation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Common Module

variable {C : Context} (P : Pool C) (B : Bead C) {Y : GS ℚ} [Y.IsSplitSemiAV]
  {a : Shape} (M : OneMotive Y a)

lemma activate_period (hd : Disjoint B.support P.supp) (l : Dual ℚ Y.Lie)
    {τ} (ht : τ = 1 ∨ τ = 2) :
    let j : Native C M.primary (B.S τ).rational (B.D M.primary τ).rational :=
      fun p u => (B.jetD M.primary p τ).row u
    ((P.hdr j).push C.R.W.archAQ).map (Knot.waist _ _) (𝟙 _) (P.period M l) =
      B.period M l τ := by
  exact ActivateImpl.activate_period P B M hd l ht


open scoped _root_.Matrix ComplexConjugate

lemma activate_cCol (hd : Disjoint B.support P.supp)
    (V : Primary) (x : V.obj.ι → ℂ)
    (hx : V.obj.conj.castInt ℂ *ᵥ x = fun i => conj (x i))
    {τ} (ht : τ = 1 ∨ τ = 2) :
    let j : Native C V (B.S τ).rational (B.D V τ).rational :=
      fun p u => (B.jetD V p τ).row u
    (Knot.waist _ _).map ((P.hdr j).push C.R.W.archAQ) (𝟙 _) (P.cCol V x) =
      B.cCol V x τ := by
  exact ActivateImpl.activate_cCol P B hd V x hx ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
