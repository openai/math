module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Norm.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.MeasureProof

/-!
# Magnitude via credited columns
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Function

variable {p : Primes} {S : Finset Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (f : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    {L : Type} [Fintype L]

local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "π" => GalS.proj ℚ S

theorem mag_collect (hp : p ∈ S) (hf : Injective f)
    {O : Type} [CommRing O] [TopologicalSpace O] [Tight O]
      [IsDomain O] [IsDiscreteValuationRing O]
      [Algebra Z O] [Module.Finite Z O] [Module.Free Z O]
    {J A I : Type} [Fintype J] [Finite A]
    (hL : Fintype.card L = Fintype.card ι)
    (ρ : J → RepMat Γ ι O)
    (P : J → Screen O (Γ × ι))
    (model : ∀ j, Model S (ρ j) (P j))
    (z : J → L → Γ → ι → O)
    (rel : ∀ j l, Relative S (ρ j) (z j l))
    (h : J → O)
    (hc : ∀ j, (P j).Credit (fun l => uncurry (z j l)) (h j))
    (e : M ≃ₗ[Z] (J → ι → O))
    (eqv : ∀ g x j, e (M.ρ (π g) x) j = act (ρ j g) (e x j))
    (B : Module.Basis A Z (J → O))
    (r : L × A ≃ I)
    (w : I → Γ → V)
    (hw : ∀ l a g, w (r (l,a)) g = f (e.symm (fun j => B a j • z j l g))) :
    (LinearIndependent K w ↔ M.PrOK ∧ ∀ j, h j ≠ 0) ∧
    (LinearIndependent K w →
      ZWeight.Based p (M.prLift f) w ∧
      M.mag f w = ∑ j, ((Algebra.norm Z (h j)).valuation : ℤ)) := by
  exact Length.mag_collect M f hp hf hL ρ P model z rel h hc e eqv B r w hw

theorem mag_single (hp : p ∈ S) (hf : Injective f)
    (hL : Fintype.card L = Fintype.card ι)
    (ρ : RepMat Γ ι Z)
    (P : Screen Z (Γ × ι))
    (model : Model S ρ P)
    (z : L → Γ → ι → Z)
    (rel : ∀ l, Relative S ρ (z l))
    (h : Z)
    (hc : P.Credit (fun l => uncurry (z l)) h)
    (e : M ≃ₗ[Z] (ι → Z))
    (eqv : ∀ g x, e (M.ρ (π g) x) = act (ρ g) (e x))
    (w : L → Γ → V)
    (hw : ∀ l g, w l g = f (e.symm (z l g))) :
    (LinearIndependent K w ↔ M.PrOK ∧ h ≠ 0) ∧
    (LinearIndependent K w →
      ZWeight.Based p (M.prLift f) w ∧
      M.mag f w = (h.valuation : ℤ)) := by
  exact Length.mag_single M f hp hf hL ρ P model z rel h hc e eqv w hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
