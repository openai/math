module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Free

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat

namespace Bose

variable {P Q K L R S Λ Γ : Type}

/-! ### System identities -/
section
variable [Field K] (t : ℝ) (ρ : R → Pair P)
variable {s s' : Bose P R K Λ}

@[simp] theorem fac_nil :
    fac t ρ ([] : Bose P R K Λ) = 1 := by
  apply fac_nil_impl

theorem fac_perm (h : s.Perm s') : fac t ρ s = fac t ρ s' := by
  apply fac_perm_impl; assumption

theorem fac_pull (g : Γ → Λ) (s : Bose P R K Λ) :
    fac t ρ (pull g s) = Factor.pull g (fac t ρ s) := by
  apply fac_pull_impl

theorem fac_mapCoeff [Field L] (g : K →+* L) (s : Bose P R K Λ) :
    fac t ρ (mapCoeff g s) = Factor.mapCoeff g (fac t ρ s) := by
  apply fac_mapCoeff_impl

theorem fac_rename {ρ' : S → Pair P} {f : R → S}
    (hi : Set.InjOn f (vars s)) (hr : ∀ r ∈ vars s, ρ' (f r) = ρ r) :
    fac t ρ' (rename f s) = fac t ρ s := by
  apply fac_rename_impl <;> assumption

theorem fac_append (h : Disjoint (vars s) (vars s')) :
    fac t ρ (s ++ s') = fac t ρ s * fac t ρ s' := by
  apply fac_append_impl; assumption

theorem fac_congr {ρ' : R → Pair P} (hr : ∀ r ∈ vars s, ρ r = ρ' r) :
    fac t ρ s = fac t ρ' s := by
  apply fac_congr_impl; assumption

theorem fac_move (f : P → Q) (s : Bose P R K Λ) :
    fac t (fun r => (ρ r).mapX f) (move (Pair.mapX f) s) =
      Factor.map f (fac t ρ s) := by
  apply fac_move_impl

theorem fac_on {U : Set P} (hr : ∀ r ∈ vars s, (ρ r).1 ∈ U)
    (hs : ∀ a ∈ s, a.2.1 ∈ U) : (fac t ρ s).On U := by
  apply fac_on_impl <;> assumption

theorem fac_interp [PseudoMetricSpace P] {u : ℝ}
    {ρ₁ ρ₂ ρ₃ : R → Pair P} {a b c : Bose P R K Λ}
    (hs : Zip3 (Tap.Interp u) a b c)
    (hr : ∀ r ∈ vars a, Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)) :
    Factor.Interp u (fac t ρ₁ a) (fac t ρ₂ b) (fac t ρ₃ c) := by
  apply fac_interp_impl <;> assumption

end

/-! ### Prices and free tap rules -/

variable [Field K] [Finite Λ] (p : TF P K)
    (t : ℝ) (ρ : R → Pair P) (A : Factor P K Λ)
    {s s' : Bose P R K Λ} {z w : Signal R K Λ}


theorem price_mono (h : s ⊆ s') : (A * fac t ρ s).price p ≤ (A * fac t ρ s').price p := by
  apply price_mono_impl; assumption

theorem price_eq (h : ∀ a, a ∈ s ↔ a ∈ s') : (A * fac t ρ s).price p = (A * fac t ρ s').price p :=
  le_antisymm (price_mono p t ρ A fun _ => (h _).mp)
    (price_mono p t ρ A fun _ => (h _).mpr)

theorem price_row (r) : (A * fac t ρ ((Signal.X r,ρ r) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_row_impl

theorem price_held {a : Pair P} {v : Λ → K}
    (h : A.Holds a.1 v) (hz : ∀ l, p.logVal (v l) ≤ ↑(-a.2 / t)) :
    (A * fac t ρ ((Signal.C v,a) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_held_impl <;> assumption

theorem price_add {a} (h : (z,a) ∈ s) (g : (w,a) ∈ s) :
    (A * fac t ρ ((z+w,a) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_add_impl <;> assumption

theorem price_mul {x : P} {a b : ℝ} (h : (z,x,a) ∈ s) (g : (w,x,b) ∈ s) :
    (A * fac t ρ ((z*w,x,a+b) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_mul_impl <;> assumption

theorem price_neg {a} (h : (z,a) ∈ s) :
    (A * fac t ρ ((-z,a) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_neg_impl; assumption

theorem price_lower {x : P} {a b : ℝ} (ht : 0 < t) (h : (z,x,a) ∈ s) (hb : b ≤ a) :
    (A * fac t ρ ((z,x,b) :: s)).price p = (A * fac t ρ s).price p := by
  apply price_lower_impl <;> assumption

theorem price_root {x : P} {a b : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (h : (z,x,a) ∈ s) (g : (z^m,x,m*b) ∈ s) (hab : a ≤ b) :
    (A * fac t ρ ((z,x,b) :: s)).price p ≤
      (A * fac t ρ s).price p + ↑(((m:ℝ)-1)*(b-a)/t) := by
  apply price_root_impl <;> assumption

theorem le_of_const {a : Pair P} {v : K}
    (hb : (A * fac t ρ s).Bdd p) (h : (Signal.C (fun _ => v),a) ∈ s) :
    p.logVal v ≤ ↑(-a.2 / t) := by
  exact le_of_const_impl p t ρ A hb h

end Bose
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
