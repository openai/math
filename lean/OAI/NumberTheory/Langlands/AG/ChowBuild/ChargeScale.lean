module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.GCharge
public import OAI.NumberTheory.Langlands.AG.WPerfAbsolute

/-!
# Frobenius pull scales the charge components
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open WK

variable [ChowField k]
local notation "p" => ringChar k

variable (k) in
class GChargeScale : Prop where
  fr {X Y : Space k} [QP X] [QP Y] {s : Set X.Pt} {i : Y ⟶ X} (hi : Holds i s)
      (x : WK s) (z : G.all X) :
      G.fr _ (capDev i s (frobPull p x) z) = capDev i s x (G.fr _ z)

variable [GChargeScale k]

section
variable [GSplitAPI k]

omit [ChowField k] [GChargeScale k] in
lemma proj_fr [QP X] (z : G.all X) (i : ℤ) :
    gradeProj (G.grading X) i (G.fr _ z) =
      G.weight k i • gradeProj (G.grading X) i z := by
  induction z using (G.split X).inductionOn with
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,smul_add]
  | homog j z hz =>
    rw [G.mem_eig.mp hz,map_smul,(G.split X).proj_eq _ hz]
    split
    · subst j; rfl
    · simp

lemma Holds.part_frobPull [QP X] [QP Y] {i : Y ⟶ X} {s : Set X.Pt}
    (hi : Holds i s) (x : WK s) (z : G.all X) (d : ℤ) :
    gradePart (G.grading X) (G.grading Y) d (capDev i s (frobPull p x)) z =
      G.weight k d • gradePart (G.grading X) (G.grading Y) d (capDev i s x) z := by
  induction z using (G.split X).inductionOn with
  | add z w hz hw => rw [map_add,hz,hw,map_add,smul_add]
  | homog j z hz =>
    rw [(G.split X).part _ _ _ hz,(G.split X).part _ _ _ hz]
    have w : G.weight k (j-d) * G.weight k d = G.weight k j := by
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
      unfold G.weight
      rw [← zpow_add₀ hne,sub_add_cancel]
    apply smul_right_injective _ (GSplitAPI.weight_ne (k := k) (j-d))
    dsimp only
    rw [← proj_fr,GChargeScale.fr hi,G.mem_eig.mp hz,map_smul,map_smul, ← mul_smul,w]

end

variable [ChowBM k] [BMLibrary k] [Refinement k] [QP X] [QP Y]

lemma part_scale {i : Y ⟶ X} {s : Set X.Pt} (hi : Holds i s) {x : WK s}
    {α β : Raw i} (ha : Extends α (chargeG i x))
    (hb : Extends β (chargeG i (frobPull p x))) (d : ℤ) :
    β.part d = G.weight k d • α.part d := by
  refine (hb.part d).eq_smul (ha.part d) _ ?_
  intro _ _ _ _ _ _ _ sq z
  unfold GOp.part chargeG
  rw [WK.pull_frobPull,(hi.base sq).part_frobPull]

end ChowBuild
end OAI.NumberTheory.Langlands.AG
