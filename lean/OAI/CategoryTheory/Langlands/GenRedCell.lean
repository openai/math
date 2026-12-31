module

public import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.WindowRank

/-!
# Reduction of generic PP cells

Finite PP normal form with integral arrows: project a linear system onto
visible variables. You may impose any saturated cuts (postcompose with
the strict quotient and stack rows); tensor rectangles of saturated cuts
also qualify (`ReductionTensor`).
Here variables and equations directly come as one block each.

We give a quantitative discrepancy bound (cf. calculus:generic); in
particular useful for calculus:zoom. No auxiliary required here.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open Filter
open scoped Ac Topology
universe u

section
variable {D Z : Ac} [Abel D] [Measured D]
private theorem rk_push_ker {a b c : Z} (H : AF Z D) (f : Mor a b) (g : Mor a c) :
    rk ((H.map g).push (H.map f).ker) =
      rk (H.map f).ker - rk (H.map (bip.lift f g)).ker := by
  rw [← (H.bipIso _ _).hom_monic.ker_seq, AF.bipIso_lift, bip.ker_lift]
  have h := (H.map g).gap_gc (H.map f).ker ⊥
  rwa [Mor.pull_bot, gap,gap,inf_bot_eq,Sb.rk_bot,sub_zero] at h

private theorem rd_aux {K : Type*} [Lattice K] [Ranked K] {x y : K} {a b : ℝ}
    (h : gap x y ≤ a) (e : rk x - rk y = a - b) : rdist x y ≤ a + b := by
  rw [rdist, gap, gap, inf_comm y x]; rw [gap] at h; linarith
end

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {Z : Ac} {x y z : Z}

variable {A B E : FB C}
noncomputable def winDeficit (d : ℝ) (f : Mor A B) : ℝ :=
  max d 0 * (len (FG C)).rk ((gen C).map f) - (len C).rk ((win d).map f)

private theorem ker_sub (d : ℝ) (f : Mor A B) :
    rk ((win d).map f).ker - max d 0 * rk ((gen C).map f).ker = winDeficit d f := by
  have e := (len C).ker_add_rk ((win d).map f)
  rw [Length.win_eq, ← len_gen, ← (len (FG C)).ker_add_rk ((gen C).map f)] at e
  rw [Sb.rk_eq, Sb.rk_eq, winDeficit]
  linarith

theorem genRed_pp (d : ℝ) (F : AF Z (FB C)) (f : Mor x y) (g : Mor x z) :
    rdist (((win d).map (F.map g)).push ((win d).map (F.map f)).ker)
      (genRed d (((gen C).map (F.map g)).push ((gen C).map (F.map f)).ker)) ≤
    winDeficit d (F.map f) + winDeficit d (F.map (bip.lift f g)) := by
  apply rd_aux
  · refine (gap_anti_right (push_genRed_le ..) _).trans ((Mor.gap_push ..).trans ?_)
    have h := genRed_le_pull d ⊥ (F.map f)
    rw [Mor.pull_bot,genRed_bot,Mor.pull_bot] at h
    rw [gap,inf_eq_right.mpr h,rk_genRed,ker_sub]
  · rw [rk_genRed]
    have k1 := rk_push_ker (F.seq (win d)) f g
    have k2 := rk_push_ker (F.seq (gen C)) f g
    simp only [AF.seq_map] at k1 k2
    rw [k1,k2,← ker_sub,← ker_sub]
    ring

theorem tendsto_winDeficit (f : Mor A B) :
    Tendsto (fun d => winDeficit d f / d) atTop (𝓝 0) := by
  have t := (tendsto_gen_rank f).const_sub ((len (FG C)).rk ((gen C).map f))
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [winDeficit,sub_div,max_eq_left hd.le,mul_div_cancel_left₀ _ hd.ne']

theorem tendsto_genRed_pp (f : Mor A B) (g : Mor A E) :
    Tendsto (fun d => rdist (((win d).map g).push ((win d).map f).ker)
      (genRed d (((gen C).map g).push ((gen C).map f).ker)) / d)
      atTop (𝓝 0) := by
  have t := (tendsto_winDeficit f).add (tendsto_winDeficit (bip.lift f g))
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact (eventually_ge_atTop 0).mono fun d hd => div_nonneg (rdist_nonneg ..) hd
  filter_upwards [eventually_ge_atTop 0] with d hd
  rw [← add_div]
  exact div_le_div_of_nonneg_right (genRed_pp d (AF.id _) f g) hd

end OAI.CategoryTheory.Langlands
