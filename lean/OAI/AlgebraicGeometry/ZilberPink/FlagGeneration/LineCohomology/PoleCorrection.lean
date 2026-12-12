module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LieDerivative
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Evaluation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Correcting the pole

If g A - MD μ is bounded at infinity, approximate μ/g to
get a cycle for A.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
open Matrix

lemma dz_mul (f g : LP ℂ) :
    dz (f*g) = dz f * g + f * dz g := by
  rw [← sub_eq_zero]
  refine laurentEval_zero (s := {0}ᶜ) (Set.finite_singleton _).infinite_compl (fun _ m => m)
    (fun z m => ?_)
  have d := laurentEval_der m (f*g)
  simp_rw [map_mul] at d
  rw [map_sub,map_add,map_mul (laurentEval _),map_mul (laurentEval _),sub_eq_zero]
  exact d.unique ((laurentEval_der m f).mul (laurentEval_der m g))

lemma approx {g : LP ℂ} {d : ℤ} (up : Up g d) (mon : cf d g = 1) (k : ℤ) :
    ∃ s, Up (1-g*s) k := by
  -- geometric by induction
  have e : Up (1-g*T (-d)) (-1) := by
    have q := (Bound.one (R := ℂ) (d := .hi)).sub
      ((up.mul (Bound.T (-d))).mono (by omega))
    exact q.down (by rw [map_sub,cf_one,ite_eq_left rfl,cf_mul_T,zero_sub,neg_neg,mon,sub_self])
  have a (n : ℕ) : ∃ s, Up (1-g*s) (-(n:ℤ)) := by
    induction n with
    | zero =>
      exact ⟨0,by rw [mul_zero,sub_zero,Nat.cast_zero,neg_zero]; exact Bound.one⟩
    | succ n ih =>
      obtain ⟨s,h⟩ := ih
      refine ⟨s + (1-g*s)*T (-d), ?_⟩
      rw [show 1-g*(s+(1-g*s)*T (-d))=(1-g*s)*(1-g*T (-d)) by ring]
      exact (h.mul e).mono (by omega)
  obtain ⟨s,h⟩ := a k.natAbs
  exact ⟨s,h.mono (by omega)⟩

namespace LaurentComplex

variable {n : Type} [Fintype n] [DecidableEq n] {d : ℕ}
variable (U : LaurentComplex ℂ d n)

lemma MD_g (x) : U.MD (U.g • x) = U.g • U.D x := by
  rw [MD_eq,D_eq,D_eq,mulVec_smul]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dzCol_apply,dz_mul]
  ring

namespace Reg
variable {U} (r : U.Reg)
include r

lemma MD_wt {x k} (h : Wt U.δ x k) : Wt U.δ (U.MD x) (k+d) :=
  (r.D_wt h).sub ((h.wt_scale r.g_up.dz).wt_mono (by omega))

lemma wt_of_g {x : Col n ℂ} {k} (h : Wt U.δ (U.g • x) (k+(d+1))) : Wt U.δ x k := by
  refine wt_reflect fun l e w => w.wt_down fun i => ?_
  have a := h i ((d+1)+(l+U.δ i)) (by dsimp only; omega)
  rwa [Pi.smul_apply,smul_eq_mul,r.g_up.top_mul (w i),r.g_top,one_mul] at a

lemma vortex {A μ} (p : Plus A) (w : Wt U.δ (U.g • A - U.MD μ) ((d:ℤ)+(d+1))) :
    ∃ s : LP ℂ, U.Cycle A (s • μ) := by
  obtain ⟨s,h⟩ := approx r.g_up r.g_top (-(ceiling U.δ μ:ℤ))
  refine ⟨s, p, r.wt_of_g ?_⟩
  have v := w.add ((r.MD_wt ((wt_ceiling U.δ μ).wt_scale h)).wt_mono (by omega))
  rw [sub_smul,one_smul, ← smul_smul,map_sub,U.MD_g, ← add_sub_assoc,
    sub_add_cancel, ← smul_sub] at v
  exact v
