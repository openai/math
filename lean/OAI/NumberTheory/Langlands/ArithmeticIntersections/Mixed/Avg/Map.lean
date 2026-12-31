module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Cut
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import Mathlib.Tactic.Abel

/-!
# Routing maps of finite averages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

namespace Avg

open CategoryTheory.Langlands

variable {ι : Type} {R : Arith}
variable (a : Avg R ι) (X Y : ι → R.Bundle) (σ : Equiv.Perm ι)
  (f : (i j : ι) → Mor (X i).obj (Y j).obj)

abbrev route := a.map X Y σ (fun i => f i (σ i))
abbrev routeG := (a.bundle X).map (a.bundle Y) (a.route X Y σ f)

abbrev fiber (i j : ι) := (X i).map (Y j) (f i j)

local notation "ρ" => a.routeG X Y σ f
local notation "F" => fiber X Y f

theorem gen_route (i) :
    a.gen X i ≫ₐ ρ =
      (tLeft a.ribbon.gen).map (F i (σ i)) ≫ₐ a.gen Y (σ i) := by
  unfold gen routeG route
  rw [← Arith.Bundle.map_seq, incl_map, Arith.Bundle.map_seq _ (a.ribbon.tensor (Y (σ i)))]
  congr 1
  rw [Arith.Bundle.map_tensor, Arith.Bundle.map_aid]
  rfl

theorem push_eq (c d) (h : ∀ i, (F i (σ i)).push (c i) = d (σ i)) :
    (ρ).push (a.cut X c) = a.cut Y d := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [Mor.push_le_iff, a.cut_le_iff, a.cut_le_iff]
  refine Iff.trans (forall_congr' fun i => ?_) σ.surjective.forall.symm
  rw [← Mor.seq_pull, gen_route, Mor.seq_pull,
    ← Mor.push_le_iff, ← (tLeft_exact _).sub_push, h]

theorem push (c) :
    (ρ).push (a.cut X c) =
      a.cut Y (fun j => (F (σ.symm j) j).push (c (σ.symm j))) :=
  push_eq _ _ _ _ _ _ _ <| by intro i; rw [σ.symm_apply_apply]

private theorem rk_pull {X Y : R.G} (g : Mor X Y) (d : Sb Y) :
    rk (g.pull d) = rk (d ⊓ g.push ⊤) + (rk (⊤ : Sb X) - rk (g.push ⊤)) := by
  have h₁ := (len R.G).sb_pull g d
  have h₂ := (len R.G).sb_pull g ⊤
  rw [Mor.pull_top, top_inf_eq] at h₂
  rw [Mor.push_top, Sb.rk_eq, h₁, Sb.rk_eq, Sb.rk_eq, h₂, Sb.rk_eq]
  abel

/-- Evaluate averaged rank in a different row order. -/
private theorem rk_perm (ha : a.Valid) (c) :
    rk (a.cut X c) = avgReal (fun i => rk (c (σ i))) := by
  have := a.finite
  rw [ha.rk_cut]
  exact (avgReal.perm _ _).symm

theorem pull (ha : a.Valid) (d) :
    (ρ).pull (a.cut Y d) = a.cut X (fun i => (F i (σ i)).pull (d (σ i))) := by
  have := a.finite
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [← Mor.push_le_iff, push]
    refine a.cut_mono Y fun j => ?_
    rw [σ.apply_symm_apply]
    exact Mor.push_le_iff.mpr le_rfl
  · apply le_of_eq
    rw [rk_pull, ← a.cut_top X, push, ← a.cut_inf,
      rk_perm a Y σ ha, ha.rk_cut X, rk_perm a Y σ ha,
      ← avgReal.sub, ← avgReal.add, ha.rk_cut]
    apply congrArg
    funext i
    rw [σ.symm_apply_apply, rk_pull]

theorem cut_le_ker (Z : R.Bundle) (g : Mor (a.bundle X).obj Z.obj) (c)
    (h : ∀ i, c i = ⊥ ∨ a.incl X i ≫ₐ g = 0) :
    a.cut X c ≤ ((a.bundle X).map Z g).ker := by
  rw [a.cut_le_iff]
  intro i
  rcases h i with e|e
  · rw [e, AF.sub_bot]; exact bot_le
  · rw [← Mor.ker_seq, gen, ← Arith.Bundle.map_seq, e,
      Arith.Bundle.map_zero, Mor.ker_zero]
    exact le_top

/-- Column of identity. -/
theorem incl_id (g : (i j : ι) → Mor (X i).obj (X j).obj) (i)
    (h : σ i = i ∧ g i i = aid _) :
    a.incl X i ≫ₐ a.route X X σ g = a.incl X i := by
  rw [route, incl_map, h.1, h.2]
  change (tLeft _).map (aid _) ≫ₐ _ = _
  rw [AF.map_aid, Mor.aid_seq]

theorem incl_seq (Z) (τ υ : Equiv.Perm ι) (g h) (i)
    (hi : τ (σ i) = υ i ∧ f i (σ i) ≫ₐ g (σ i) (υ i) = h i (υ i)) :
    a.incl X i ≫ₐ a.route X Y σ f ≫ₐ a.route Y Z τ g =
      a.incl X i ≫ₐ a.route X Z υ h := by
  rw [route, route, route, ← Mor.seq_assoc, incl_map, Mor.seq_assoc, incl_map,
    incl_map, hi.1, ← hi.2]
  rw [← Mor.seq_assoc]
  congr 1
  exact ((tLeft _).map_seq _ _).symm

end Avg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
