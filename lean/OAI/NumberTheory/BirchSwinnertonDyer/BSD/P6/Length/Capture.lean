module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Swivel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool

/-!
# Recovering the determinant from a matrix model
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Common Patch _root_.CategoryTheory CategoryTheory Function
open Nat (Primes)

variable {R : Type} [CommRing R]
    {S : Finset Primes} {M : CRep R (GalS ℚ S)}
    {U : Type} {D : Screen R U} {cols : Fin 2 → U → R}

/-- Realization of two relative columns on a screen. -/
structure Receipt {U : Type} (D : Screen R U) (cols : Fin 2 → U → R)
    (Y W : M.Pr) : Prop where
  size : D.Size (Fintype.card (Fin 2))
  space : ∃ e : M.Pr ≃ₗ[R] D.space R, (fun i => (e (![Y,W] i)).val) = cols
  defect : Nonempty (M.plusH 2 ≃ₗ[R] D.Defect R)
  amplitude (i : ℤ) : i ≠ 1 → i ≠ 2 → Subsingleton (M.plusH i)

namespace Receipt

variable {Y W : M.Pr} (r : Receipt D cols Y W)
include r

theorem account (T : Submonoid R) :
    ∃ z : Fin 2 → D.space R, (∀ i, (z i).val = cols i) ∧
      pairIndex T Y W = gauge T ((D.space R) ⧸ Submodule.span R (Set.range z)) ∧
      gauge T (M.plusH 2) = gauge T (D.Defect R) := by
  obtain ⟨e,he⟩ := r.space
  obtain ⟨g⟩ := r.defect
  refine ⟨e ∘ ![Y,W], congrFun he, ?_, gauge_equiv T g⟩
  refine gauge_equiv T (Submodule.Quotient.equiv _ _ e ?_)
  rw [Submodule.map_span,← Set.range_comp]
  rfl

theorem independent [IsDomain R] (hne : ∃ u, wedge cols u ≠ 0) :
    LinearIndependent R ![Y,W] := by
  obtain ⟨e,rfl⟩ := r.space
  rw [← linearIndependent_iff_wedge] at hne
  exact LinearIndependent.of_comp ((D.space R).subtype.comp e.toLinearMap) hne

variable [IsNoetherianRing R]

theorem coherent (i : ℤ) : Module.Finite R (M.plusH i) := by
  rcases eq_or_ne i 1 with rfl|h₁
  · obtain ⟨e,_⟩ := r.space
    exact Module.Finite.equiv (e.symm.trans M.prEquiv)
  rcases eq_or_ne i 2 with rfl|h₂
  · obtain ⟨g⟩ := r.defect
    exact Module.Finite.equiv g.symm
  have := r.amplitude i h₁ h₂
  infer_instance

open IsDiscreteValuationRing

/-- Generation at all height-one primes follows from independence
and credit in the screen. -/
theorem capture [IsDomain R]
    (hh : ∀ (v : Ideal R) [v.IsPrime], v.height = 1 →
      IsDiscreteValuationRing (Localization v.primeCompl))
    (b : R)
    (spec : (∃ u, wedge cols u ≠ 0) ∧ ∃ c : Rˣ, D.Credit cols (b * c)) :
    Captures M Y W b := by
  obtain ⟨li,c,hc⟩ := spec
  refine ⟨r.amplitude, r.coherent, ⟨M.prEquiv⟩, r.independent li, ?_⟩
  intro v _ hh'
  have := hh v hh'
  obtain ⟨z,hz,bincome,bdebt⟩ := r.account v.primeCompl
  rw [← linearIndependent_iff_wedge] at li
  obtain ⟨hv,-⟩ := (hc.linearIndependent_iff r.size).mp li
  rw [← funext hz] at hc
  obtain ⟨k,w⟩ := D.cost_local v.primeCompl
    (IsLocalization.injective _ v.primeCompl_le_nonZeroDivisors) r.size hv hc
  unfold pairIndex at bincome
  rw [bincome, bdebt, Ideal.span_singleton_eq_span_singleton.mpr
    (show Associated b (b*c) from ⟨c,rfl⟩)]
  rw [← toll_eq] at w
  exact ⟨w,k⟩

end Receipt
end BSD.P6.Length

namespace BSD.P6.Length

open Common Patch _root_.CategoryTheory CategoryTheory Function
open Nat (Primes)

variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {S : Finset Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : RepMat Γ ι R} (h : Ready S ρ)
    (A : Type) [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [IsModuleTopology R A] [Module.Finite R A]


local notation "π" => GalS.proj ℚ S
variable {P : Screen R (Γ × ι)} (m : Model S ρ P)
include m

theorem rosterEquiv :
    ∃ e : (roster h A).Pr ≃ₗ[R] P.space A,
      ∀ y g i, (e y).val (g,i) = y.val (π g) i := by
  obtain ⟨E,H⟩ := swivel (roster h A)
    (LinearEquiv.funUnique Unit R (ι → A)).symm (fun _ => m) (fun _ _ _ => rfl)
  exact ⟨E.trans (LinearEquiv.funUnique Unit _ _),fun y => H y ()⟩

variable {p : Primes} [Algebra ℤ_[p] R] (hp : p ∈ S)
include hp

theorem roster_receipt
    (hd : Fintype.card ι = 2)
    (Y W : (roster h R).Pr)
    (cols : Fin 2 → Γ × ι → R)
    (eq : ∀ i g j, cols i (g,j) = (![Y,W] i).val (π g) j) :
    Receipt P cols Y W := by
  obtain ⟨e,he⟩ := rosterEquiv h R m
  refine ⟨?_, ⟨e, ?_⟩, rosterDefect h R m hp, plusAmp _ hp⟩
  · rw [Fintype.card_fin,← hd]
    exact m.size
  · exact funext fun i => funext fun ⟨g,j⟩ =>
      (he _ g j).trans (eq i g j).symm

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
