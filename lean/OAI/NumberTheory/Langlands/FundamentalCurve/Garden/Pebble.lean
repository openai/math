module

public import OAI.NumberTheory.Langlands.ED.K0
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Algebraic elements in a constant ultraproduct -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ED
open Filter
open Polynomial

variable {A B I : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  [IsDomain A]

lemma pebble (u : Ultrafilter I) (g : (I → A) →+* B)
    (good : ∀ f, g f = 0 → ∀ᶠ i in u, f i = 0)
    (s : K0 →+* B) (a : I → A) (b : K0)
    (eq : g a = s b) :
    ∃ x, ∀ᶠ i in u, a i = x := by
  classical
  obtain ⟨p,ne,hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b
  have eq' : g.toRatAlgHom a = s.toRatAlgHom b := eq
  have h : g (aeval a p) = 0 := by
    change g.toRatAlgHom _ = 0
    rw [← aeval_algHom_apply, eq', aeval_algHom_apply, hp, map_zero]
  have h' : ∀ᶠ i in u, ∃ x ∈ (↑(p.aroots A).toFinset : Set A), a i = x := by
    filter_upwards [good _ h] with i hi
    refine ⟨_, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
    exact ⟨ne, (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ => A) i) a p).trans hi⟩
  obtain ⟨x,_,hx⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Finset.finite_toSet _)).mp h'
  exact ⟨x,hx⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
