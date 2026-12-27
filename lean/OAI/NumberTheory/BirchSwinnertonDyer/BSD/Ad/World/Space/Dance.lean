module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Actions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-! # Tensor coherence in the stabilized space -/

namespace Space

open Layout Stabilize

theorem ten_assoc_aux (x : S.Space A) (y : S.Space B) (z : S.Space C) :
    (.assoc A B C) ◂ₛ (x ⊗ₛ y ⊗ₛ z) = x ⊗ₛ (y ⊗ₛ z) := by
  obtain ⟨u,a,ha⟩ := x.represented
  obtain ⟨v,b,hb⟩ := y.represented
  obtain ⟨w,c,hc⟩ := z.represented
  have h := (((ha.ten hb).ten hc).perm (.assoc A B C)).reindex
    (u.pair (v.pair w)) (fun _ => .assoc _ _ _) (fun _ => Core.ten_assoc ..)
  apply h.uniq
  refine (ha.ten (hb.ten hc)).congr (Eventually.of_forall fun n => ?_)
  dsimp only [pairs]
  dance
  intros; rfl

theorem ten_swap_aux (x : S.Space A) (y : S.Space B) :
    (.swap A B) ◂ₛ (x ⊗ₛ y) = y ⊗ₛ x := by
  obtain ⟨u,a,ha⟩ := x.represented
  obtain ⟨v,b,hb⟩ := y.represented
  have h := ((ha.ten hb).perm (.swap A B)).reindex
    (v.pair u) (fun _ => .swap _ _) (fun _ => Core.ten_swap ..)
  apply h.uniq
  refine (hb.ten ha).congr (Eventually.of_forall fun n => ?_)
  dsimp only [pairs]
  dance
  intros; rfl

theorem act_kron_aux (g : ℕ → Gate S.e A B) (h : ℕ → Gate S.e C D)
    (x : S.Space A) (y : S.Space C) :
    (x ⊗ₛ y).act (fun n => (g n).kron (h n)) = x.act g ⊗ₛ y.act h := by
  obtain ⟨u,a,ha⟩ := x.represented
  obtain ⟨v,b,hb⟩ := y.represented
  apply ((ha.ten hb).act _).uniq
  refine ((ha.act g).ten (hb.act h)).congr (Eventually.of_forall fun n => ?_)
  dsimp only [pairs, pair]
  symm
  rw [← Core.act_kron, ← kron_id (u.slot n) (v.slot n)]
  apply act_natural
  intros
  simp only [Gate.mat_kron, Mat.kron_apply]
  exact mul_mul_mul_comm ..

theorem Rep.bare_ten_aux {y : S.Space B} {w b} (hb : y.Rep w b)
    (a : ℕ → Core S.e A) :
    (S.bare a ⊗ₛ y).Rep w
      (fun n => (Reindex.assoc A B _).symm ◂ₛ (a n ⊗ₛ b n)) := by
  have h := ((S.bare_rep a (blank S)).ten hb).reindex w
    (fun _ => .unitL _) (fun _ => Core.ten_unitL ..)
  refine h.congr (Eventually.of_forall fun n => ?_)
  dsimp only [pairs, blank]
  dance
  intros; rfl

end Space

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
