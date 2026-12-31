module

public import OAI.NumberTheory.Langlands.BL.BLBT
public import OAI.NumberTheory.Langlands.BLTensor
public import OAI.NumberTheory.Langlands.SingularAPI
public import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BLWindow
public import OAI.Probability.Langlands.Call

/-!
# Bounded displacement as singular law

The law for a lattice pair agrees with the singular law of the
identity arrow between their charts (from second to first).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

open scoped Ac
open _root_.MeasureTheory Set

namespace BF
open BL

section
variable {C : Ac} [Abel C] [Tau C] {A B : FB C} {ℓ : Length C ℝ}
variable {f : Mor (bd C A) (bd C B)} {μ : Measure ℝ}

theorem IsSingLaw.bGap_push (h : IsSingLaw ℓ f μ) (t : ℝ) :
    ℓ.bGap (push f (base A) ((base B).move t)) ((base B).move t)
      = callPayoff μ t := by
  obtain ⟨s, hs, hb⟩ := exists_bound_ge f t
  rw [h.call hb, ← ℓ.bGap_range (sub_nonneg.mpr hs), hb.bd_lift,
    ← bGap_act (tauIso s _) ℓ (push f ..), act_push, act_tauIso, move_move,
    show t + -s = -(s-t) by ring]

theorem IsSingLaw.callSecants (h : IsSingLaw ℓ f μ) : CallSecants μ (callPayoff μ) := by
  have := h.finite
  obtain ⟨s, hs⟩ := exists_bound f
  have ha : ∀ᵐ x ∂μ, x ≤ s := ae_iff.mpr (by simpa [Ioi] using h.ceiling hs)
  have hi (t : ℝ) : Integrable (fun x ↦ max (x-t) 0) μ := by
    refine (integrable_const (max (s-t) 0)).mono' (by fun_prop) ?_
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    exact max_le_max (sub_le_sub hx le_rfl) (le_refl _)
  exact CallSecants.of_sub_eq (fun a b => (integral_sub (hi a) (hi b)).symm)

end

variable {C : Ac} [Abel C] [TauDepth C] [BFSingAPI C] {A B X Y : FB C}
  (ℓ : Length C ℝ)

theorem singCall_bGap (f : Mor (bd C A) (bd C B)) (t : ℝ) :
    singCall ℓ f t = ℓ.bGap (push f (base A) ((base B).move t)) ((base B).move t) :=
  ((isSingLaw ℓ f).bGap_push t).symm

theorem singCall_chart (f : Mor (bd C A) (bd C B)) (t : ℝ)
    (a : IsoA (bd C X) (bd C A)) (b : IsoA (bd C Y) (bd C B)) :
    singCall ℓ (a.hom ≫ₐ f ≫ₐ b.inv) t = ℓ.bGap
      (push f (act a (base X)) ((act b (base Y)).move t)) ((act b (base Y)).move t) := by
  rw [singCall_bGap, ← act_move, push_act_cod, push_act_dom, bGap_act]

end BF

namespace BL

open CategoryTheory.Langlands Geometry.Langlands
open BF
variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [BFSingAPI C] {A B X Y : FB C}

/-- Bounded displacement as a singular law. -/
theorem displacement_chart (a : IsoA (bd C X) (bd C A)) (b : IsoA (bd C Y) (bd C A)) :
    displacement (act a (base X)) (act b (base Y)) = singLaw (len C) (b.hom ≫ₐ a.inv) := by
  apply (callSecants_callPayoff (integrable_displacement ..)).measure_unique
  have h : callPayoff (displacement (act a (base X)) (act b (base Y))) =
      singCall (len C) (b.hom ≫ₐ a.inv) := by
    ext t
    have e := singCall_chart (len C) (aid _) t b a
    rw [Mor.aid_seq, push_aid, Length.bGap_sup] at e
    rw [callPayoff_displacement, gap_eq_bGap, shift_eq_move, e]
  rw [h]
  exact (isSingLaw _ _).callSecants

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- Convolution on bounded lattices (scalar model). -/
theorem displacement_tensor (L L' : BL A) (M M' : BL B) :
    displacement (L.tensor M) (L'.tensor M') = displacement L L' ∗ displacement M M' := by
  obtain ⟨_, a, rfl⟩ := L.exists_chart
  obtain ⟨_, b, rfl⟩ := L'.exists_chart
  obtain ⟨_, c, rfl⟩ := M.exists_chart
  obtain ⟨_, d, rfl⟩ := M'.exists_chart
  rw [tensor_chart, tensor_chart, displacement_chart, displacement_chart, displacement_chart,
    btensorIso_hom, btensorIso_inv, btensor_seq]
  obtain ⟨e⟩ := (evalLaw C).nonempty_of_neZero
  have he : len C = evlen e := by
    ext x
    rw [← integral_evlen]
    have he' : (fun e' : Eval C => evlen e' x) = fun _ => evlen e x := by
      ext e'
      rw [Subsingleton.elim e' e]
    rw [he']
    simp
  rw [he]
  exact singLaw_tensor e _ _

end BL
end OAI.NumberTheory.Langlands
