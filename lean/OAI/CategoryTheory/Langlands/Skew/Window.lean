module

public import OAI.CategoryTheory.Langlands.Skew.Action
public import OAI.NumberTheory.Langlands.Transverse.Rank
import OAI.NumberTheory.Langlands.Transverse.Window
import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.RawPP.Length.LengthBipro
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Transverse splitting: window theorem

The abstract plan and estimate apply using
the passive action on windows. For the latter we adapt proofs of
`WinPP`, `OAI.NumberTheory.Langlands.FB.FormalLoom`, `OAI.NumberTheory.Langlands.Transverse.Formal`
(central case).
-/

open OAI.NumberTheory.Langlands

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

open Transverse

variable {M : Model} {X : Bundle M} {m : ℕ} {r : ℝ}

/-- The splinter works for profiles of every cut of every window. -/
structure Clear (p : Splinter X m) (r : ℝ) : Prop where
  aux (e : M.w.Ω) : size e p.C = 1
  slice (e : M.w.Ω) : size e p.S = r / m
  window (e : M.w.Ω) (I : Finset (Fin m)) (d : ℝ≥0) (U : Sb (win d X)) (t : ℝ) :
    Sharp I r (see e U t) (see e (screen (p.row I) U) t)

theorem Clear.shift {p : Splinter X m} (h : Clear p r) (s : Shift M)
    (e : M.w.Ω) (I : Finset (Fin m)) (d : ℝ≥0) (U : Sb (s.F (win d X))) (t : ℝ) :
    Sharp I r (see e U t) (see e (s.screen (p.row I) U) t) :=
  s.transport e (p.row I) t _ (fun V => h.window e I d V t) U

end OAI.CategoryTheory.Langlands.Skew
end

noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open Depths Transverse
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model}

section
variable {X Y : M.C} (A : Bundle M) {d : ℝ≥0}

theorem sub_ker (f : Mor X Y) (hy : Killed d Y) :
    (tRight (win d A)).sub f.ker = ((tRight (win d A)).map f).ker := by
  have hf := monic_passive A hy (f.quotKerIsoRange.hom_monic.seq f.range.incl_monic)
  rw [(tRight_rightExact _).sub_eq_ker_proj]
  change ((tRight _).map _).Monic at hf
  rw [← hf.ker_seq, ← AF.map_seq, ← Mor.seq_assoc]
  simp

theorem sub_pull (f : Mor X Y) (hy : Killed d Y) (S : Sb Y) :
    (tRight (win d A)).sub (f.pull S) =
      ((tRight (win d A)).map f).pull ((tRight (win d A)).sub S) := by
  rw [← S.ker_proj, ← Mor.ker_seq, sub_ker A _ (hy.epic S.proj_epic),
    sub_ker A _ (hy.epic S.proj_epic), AF.map_seq, Mor.ker_seq]

theorem sub_inf (hy : Killed d Y) (S T : Sb Y) :
    (tRight (win d A)).sub (S ⊓ T) =
      (tRight (win d A)).sub S ⊓ (tRight (win d A)).sub T := by
  rw [← T.range_incl, ← Mor.push_pull, (tRight_rightExact _).sub_push,
    sub_pull A _ hy, Mor.push_pull, (tRight_rightExact _).sub_range]

theorem push_χ (d : ℝ≥0) (S : Sb X) :
    (M.w.χ d X).push S = S.tensor ⊤ := by
  rw [Sb.tensor_top]
  conv_lhs =>
    rw [← S.range_incl, ← Mor.range_seq, M.w.χ_nat, (M.w.χ_epic _ _).range_seq]
  rfl

end

variable (M)

/-- The predicate system of a window carries tensor cylinders. -/
@[instance_reducible] def pp (d : ℝ≥0) :
    TensorPP (win (M := M) d).pp.toRawPP where
  cyl Y X S := Sb.tensor (X := win d X) (Y := win d Y) S ⊤
  cyl_top Y := Sb.top_tensor_top _ (win d Y)
  cyl_bot Y := Sb.bot_tensor _ _
  cyl_sup Y _ S T := Sb.sup_tensor S T (⊤ : Sb (win d Y))
  cyl_inf Y X S T := by
    rw [Sb.tensor_top, Sb.tensor_top, Sb.tensor_top]
    exact sub_inf Y (killed X d) S T
  cyl_map Y _ _ f S := by
    rw [Sb.tensor_top, Sb.tensor_top]
    exact (tRight_rightExact (win d Y)).sub_push ((win d).map f) S
  cyl_pre Y _ _ f S := by
    rw [Sb.tensor_top, Sb.tensor_top]
    exact sub_pull Y ((win d).map f) (killed _ d) S
  cyl_nat {X Y Y'} g S := by
    change (win d X ◁ₐ (win d).map g).push ((S : Sb _).tensor ⊤) ≤
      Sb.tensor S (⊤ : Sb (win d Y'))
    rw [Sb.push_tensor, Mor.aid_push]
    exact Sb.tensor_mono le_rfl le_top
  cyl_assoc {X} S Y Z := by
    have h := Sb.assoc_push_tensor (S : Sb (win d X))
      (⊤ : Sb (win d Y)) (⊤ : Sb (win d Z))
    rw [Sb.top_tensor_top] at h
    exact h
  cyl_unit {X} S := by
    change ((win d).map (tRUnit X).hom).push (Sb.tensor (X := win d X) (Y := M.w.I d) S ⊤) = _
    rw [← push_χ (X := win d X) d, ← win_tRUnit_inv, ← Mor.seq_push, ← AF.map_seq]
    simp

variable {M}

@[instance_reducible]
def loom (M : Model) (d : ℝ≥0) : Loom (Bundle M) M.C where
  F := win d
  pp := pp M d

theorem window {d : ℝ≥0} (hd : (0 : ℝ) < d) :
    (loom M d).Window d M.w.ev where
  pos := hd
  sep := M.separating
  flat X e := eval_flat X d e
  tensor X Y := by
    refine ⟨.refl (win d X ⊗ₒ win d Y), fun U => ?_, fun V => ?_⟩
    · exact (Mor.aid_push (U.tensor (⊤ : Sb (win d Y)))).symm
    · exact (Sb.braid_push_tensor V (⊤ : Sb (win d X))).trans (Mor.aid_push _).symm

theorem weighting (e : M.w.Ω) : Weighting (size e) where
  nonneg X := (M.w.ev e).nonneg _
  unit := size_unit e
  mul X Y := size_tensor X Y e
  bip := size_bip e
  copies ι _ X := by
    have eq (Z) : ((win 1).ppLength (M.w.ev e)) (⊤ : (win 1).pp.pred Z) = size e Z :=
      (M.w.ev e).sb_top _
    simp only [← eq, ((win 1).ppLength (M.w.ev e)).top_bipro, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]

variable [QLinear M.C] {m : ℕ} {r : ℝ} {X N : Bundle M}

/-- Evaluated sizes and all window estimates for the standard plan. -/
public theorem clear_plan
    (hr : 0 < r) (hx : ∀ e, size e X = r) (hm : 0 < m)
    (hn : ∀ e, size e N = charge m r) :
    Clear (plan X N m) r := by
  have hpos (e) : 0 < size e X := (hx e).symm ▸ hr
  have hc (e) : size e N = charge m (size e X) := by rw [hx, hn]
  have hs (e) := plan_sizes (weighting e) hm (hpos e) (hc e)
  refine ⟨fun e => (hs e).1, fun e => ?_, fun e I d U t => ?_⟩
  · rw [← hx e]
    exact (hs e).2
  · rcases d.coe_nonneg.eq_or_lt with hz | hd
    · have z (A : Bundle M) (S : Sb (win d A)) : see e S t = 0 := by
        unfold see
        apply le_antisymm _ ((M.w.ev e).profile_nonneg _ _)
        refine ((M.w.ev e).profile_sub _ _).trans ?_
        rw [profile_win, ite_eq_right (not_lt.mpr (hz.ge.trans (le_max_right _ _)))]
      have nn : (0 : ℝ) ≤ I.card / m := by positivity
      simp [z, Sharp, nn]
    rw [← hx e]
    exact plan_profile (window hd) (weighting e) (fun X => inside X e le_rfl hd)
      hm (hpos e) (hc e) I t U

/-- The window conclusion needs no completeness assumption. -/
public theorem transverse_window (sizes : Sizes M)
    (hr : 0 < r) (hx : ∀ e, size e X = r) (hm : 0 < m) :
    ∃ p : Splinter X m, Clear p r := by
  obtain ⟨N, hn⟩ := sizes _ (charge_pos hr hm)
  exact ⟨plan X N m, clear_plan hr hx hm hn⟩

end OAI.CategoryTheory.Langlands.Skew
