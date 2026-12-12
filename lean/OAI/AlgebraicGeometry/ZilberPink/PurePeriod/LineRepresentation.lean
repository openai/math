module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates

/-!
# FlagLine representation

Coordinate polynomials, regularity, growth.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG Spec

-- As for `Morph.mvPolynomial_eval`.
lemma Soft.mvEval {α ι : Type*} {l : Filter α} {B : α → ℝ} {f : α → ι → ℂ}
    (p : MvPolynomial ι ℂ) (h : ∀ i, Soft l B (fun x => f x i)) :
    Soft l B (fun x => MvPolynomial.eval (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact .const _
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (h i)

variable {s : PureDomain} (L : FlagLine s)

lemma FlagLine.polynomial (i j) :
    ∃ p : MvPolynomial (s.n × s.n) ℂ, ∀ A : Mat s.n,
      MvPolynomial.eval (fun k => A k.1 k.2) p = L.R A i j := by
  let M (x : s.n × s.n → ℂ) := Matrix.of (fun i j => x (i,j))
  have hM : Groups.Regular M := Groups.regular_matrix fun i j => Groups.regular_apply (i,j)
  obtain ⟨p,hp⟩ := Groups.regular_pi_complex_iff.mp
    ((L.regular.comp hM).matrix_apply i j)
  exact ⟨p, fun A => hp (fun k => A k.1 k.2)⟩

lemma FlagLine.morph : Morph L.R := by
  refine morph_matrix_iff.mpr fun i j => ?_
  obtain ⟨p,hp⟩ := L.polynomial i j
  simp_rw [← hp]
  exact Morph.mvPolynomial_eval (fun _ => morph_matrix_apply _ _) p

lemma FlagLine.hol (A) : HolAt L.R A := L.morph.holAt _

lemma Soft.lamp {α : Type*} {l : Filter α} {B : α → ℝ} {f : α → Mat s.n}
    (h : Soft l B f) : Soft l B (fun x => L.R (f x)) := by
  refine matrix fun i j => ?_
  obtain ⟨p,hp⟩ := L.polynomial i j
  simp_rw [← hp]
  exact Soft.mvEval _ (fun _ => h.entry _ _)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
