module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Cut
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Height of the local factor
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

def Tall (x : ℤ) (n : ℕ) : Prop := x.natAbs ≤ 2 ^ n

namespace Tall

variable {x y : ℤ} {m n : ℕ}

lemma mono (h : Tall x m) (le : m ≤ n) : Tall x n :=
  (show x.natAbs ≤ 2 ^ m from h).trans (Nat.pow_le_pow_right (by decide) le)

lemma mul (a : Tall x m) (b : Tall y n) : Tall (x*y) (m+n) := by
  rw [Tall, Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul a b

lemma test (p : Prop) (n : ℕ) : Tall (iv p) n :=
  (iv_small p).trans (Nat.one_le_pow _ _ (by decide))

lemma prod {ι : Type} [Finite ι] {f : ι → ℤ} {a : ι → ℕ} (h : ∀ i, Tall (f i) (a i)) :
    Tall (∏ᶠ i, f i) (∑ᶠ i, a i) := by
  let g : ℤ →* ℕ := ⟨⟨Int.natAbs,rfl⟩, Int.natAbs_mul⟩
  change g (∏ᶠ i, f i) ≤ 2 ^ _
  rw [FS.map_prod, FS.pow_sum]
  exact FS.prod_le (fun _ => Nat.zero_le _) h

lemma sum {ι : Type} [Bits ι] {f : ι → ℤ} (h : ∀ i, Tall (f i) n) :
    Tall (∑ᶠ i, f i) (width ι+n) := by
  let := Fintype.ofFinite ι
  rw [Tall, pow_add, ← Bits.card, finsum_eq_sum_of_fintype]
  refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => show (f i).natAbs ≤ 2^n from h i)).trans ?_)
  simp [Nat.card_eq_fintype_card]

end Tall


lemma tall_hub (f p) : Tall (c.hub f p) (c.p.M*c.v) := by
  rcases p with ⟨_|_, t,j,m⟩
  · exact Tall.test _ _
  · exact (c.path f).hub_height ..

lemma tall_node (f i p) : Tall (c.node f i p) (c.p.M*c.v) := by
  rcases p with ⟨_|_, t,j,x,m⟩
  · exact Tall.test _ _
  · exact (c.path f).node_height ..

lemma tall_blocks (x τ J M w) : Tall (c.blocks x τ J M w) (c.total 20) := by
  unfold blocks
  refine (Tall.mul (Tall.prod (fun z => c.tall_hub _ _))
    (Tall.prod (fun z => Tall.prod (fun i => c.tall_node _ i _)))).mono ?_
  tile_grade

lemma tall_entry (a d) : Tall (c.entry (a,d)) (c.total 20) := by
  rcases a with ⟨i,x,y⟩
  rcases d with ⟨τ,J,M,w⟩
  exact ((Tall.test _ 0).mul ((Tall.test _ 0).mul
    ((Tall.test _ 0).mul (c.tall_blocks x τ J M w)))).mono (by simp)

set_option synthInstance.maxSize 1024

theorem tall_cut (a) : Tall (c.cut a) (c.total 200) := by
  refine (Tall.sum (c.tall_entry a)).mono ?_
  tile_grade

end OAI.Geometry.Langlands.EF.Tile.Setup
