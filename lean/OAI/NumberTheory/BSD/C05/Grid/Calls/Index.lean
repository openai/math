module

public import OAI.NumberTheory.BSD.C05.Var.Border.Plot
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-! # Index for realizing calls -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Calls
open Filter

/-- A finite list (set) of required scopes, and an auxiliary growth parameter. -/
abbrev Index := Finset Term.Scope × ℕ

def u : Ultrafilter Index := Ultrafilter.of atTop

theorem u_le : (u : Filter Index) ≤ atTop := Ultrafilter.of_le _

theorem u_mem (s : Term.Scope) :
    ∀ᶠ i in (u : Filter Index), s ∈ i.1 :=
  ((eventually_ge_atTop (({s},0) : Index)).filter_mono u_le).mono
    fun _ h => h.1 (Finset.mem_singleton_self s)

theorem u_snd : Tendsto (fun i : Index => i.2) u atTop :=
  tendsto_atTop.2 fun n =>
    ((eventually_ge_atTop ((∅,n) : Index)).filter_mono u_le).mono fun _ h => h.2

variable {κ : Bool → Type} [∀ b, Finite (κ b)] {P : Plot κ}

private theorem exists_stage (s : P.Lot) (i : Index) :
    ∃ t : P.Lot, s ≤ t ∧ t.μ = 1 ∧ ∀ r ∈ i.1, r ≤ t.scope := by
  obtain ⟨z,hz⟩ := P.lot_exists (i.1.sup id)
  obtain ⟨t,ht,hm⟩ := (s ⊔ z).normalize
  refine ⟨t, le_sup_left.trans ht, hm, fun r hr => ?_⟩
  exact (Finset.le_sup (f := id) hr).trans
    (hz.trans (Plot.Lot.mono (le_sup_right.trans ht)))

/-- Common extension of the starting lot and required scopes, normalized. -/
def stage (s : P.Lot) (i : Index) : P.Lot := (exists_stage s i).choose

theorem le_stage (s : P.Lot) (i : Index) : s ≤ stage s i :=
  (exists_stage s i).choose_spec.1

theorem stage_mult (s : P.Lot) (i : Index) : (stage s i).μ = 1 :=
  (exists_stage s i).choose_spec.2.1

/-- Eventually extends any given lot (not necessarily above s). -/
theorem stage_eventually (s t : P.Lot) : ∀ᶠ i in (u : Filter Index), t ≤ stage s i :=
  (u_mem t.scope).mono fun i hi =>
    Plot.Lot.le_iff.mpr ((exists_stage s i).choose_spec.2.2 _ hi)

end OAI.NumberTheory.BSD.C05.Calls
