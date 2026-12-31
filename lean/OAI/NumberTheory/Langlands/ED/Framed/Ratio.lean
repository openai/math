module

public import OAI.NumberTheory.Langlands.ED.Squares
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Pivot
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Bilateral
import OAI.NumberTheory.Langlands.ED.RowLaws
import Mathlib.Tactic.LinearCombination

/-!
# Step systems at different widths differ by a unit
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Framed

open FundamentalCurve

open Division Division.Laws

variable [Division] [Laws]
variable {d : Type} [Fintype d]
variable {k R : Type} [Field k] [Algebra K0 k] [CommRing R] [Algebra k R]
variable (p : Framed k d R)

lemma step_det (W V : Width d) (x : d → GaussRat) (a : Arrow W V) :
    (p.eval (sqS W x) * p.eval (sqT V x) - p.eval (sqT W x) * p.eval (sqS V x)) *
      p.eval a = 0 := by
  let b := tensor a (Division.id (twice x))
  have h : symbol b = symbol a := by unfold b; rw [symbol_tensor,symbol_id,mul_one]
  have hs : comp a (sqS V x) = comp (sqS W x) b :=
    symbol_injective (by rw [symbol_comp,symbol_comp,h,symbol_sqS,symbol_sqS,mul_comm])
  have ht : comp a (sqT V x) = comp (sqT W x) b :=
    symbol_injective (by rw [symbol_comp,symbol_comp,h,symbol_sqT,symbol_sqT,mul_comm])
  have s := congrArg p.eval hs
  have t := congrArg p.eval ht
  rw [p.eval_comp,p.eval_comp] at s t
  linear_combination p.eval (sqS W x) * t - p.eval (sqT W x) * s


public theorem ratio (W V : Width d) (x : d → GaussRat) :
    ∃ u : Rˣ, p.eval (sqS W x) = u * p.eval (sqS V x) ∧
      p.eval (sqT W x) = u * p.eval (sqT V x) := by
  suffices ∀ D V : Width d,
      ∃ u : Rˣ, p.eval (sqS (V + D) x) = u * p.eval (sqS V x) ∧
        p.eval (sqT (V + D) x) = u * p.eval (sqT V x) by
    have h := this (W - V) V
    rw [show V + (W - V) = W by abel] at h
    exact h
  intro D
  induction D using twice_induction with
  | base y =>
    intro V
    apply Trop.scale_unit (p.coprime V x) (p.coprime _ x)
    obtain ⟨a,b,e⟩ := p.coprime V y
    rw [← sub_eq_zero, ← mul_one (_ - _), ← e]
    linear_combination a * p.step_det _ _ x (sqS V y) + b * p.step_det _ _ x (sqT V y)
  | add D D' h k =>
    intro V
    obtain ⟨u,us,ut⟩ := h V
    obtain ⟨v,vs,vt⟩ := k (V+D)
    refine ⟨v*u, ?_⟩
    rw [← add_assoc,vs,vt,us,ut]
    simp only [Units.val_mul,mul_assoc,and_self]
  | neg D h =>
    intro V
    obtain ⟨u,us,ut⟩ := h (V+-D)
    rw [neg_add_cancel_right] at us ut
    refine ⟨u⁻¹, ?_⟩
    rw [us,ut]
    simp

open Trop System

public theorem system_ratio (W V : Width d) (x : d → GaussRat) :
    ∃ u : Rˣ, p.system W x = single k u * p.system V x := by
  obtain ⟨u,s,t⟩ := p.ratio W V x
  refine ⟨u, System.sub_injective ?_⟩
  rw [System.sub_mul, sub_single,p.sub_system,p.sub_system,s,t,
    Submodule.span_mul_span]
  simp [Set.image_insert_eq]

public theorem pathSystem_ratio (W V : Width d) (l : List (d → GaussRat)) :
    ∃ u : Rˣ, p.pathSystem W l = single k u * p.pathSystem V l := by
  induction l generalizing W V with
  | nil => exact ⟨1, by simp⟩
  | cons x l h =>
    obtain ⟨u,s⟩ := p.system_ratio W V x
    obtain ⟨v,t⟩ := h (W + twice x) (V + twice x)
    refine ⟨u*v, ?_⟩
    rw [p.pathSystem_cons,p.pathSystem_cons,s,t,single_mul,mul_mul_mul_comm]

end OAI.NumberTheory.Langlands.ED.Framed
