module

public import OAI.Geometry.Langlands.EF.Split.Radix.Distribute
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Handling the exceptional tail and invoking sub-tags for one radix split

Part of the Euclidean flats proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Radix

open Finset

abbrev Blocks (b m d : ℕ) (A : Type) := Fin b → Block m d A
abbrev Parts (b M d : ℕ) (A : Type) := Fin b → Pieces M d A
abbrev Tail (b m d : ℕ) (A : Type) := Row (Fin b) (Block m d A)

variable {b d m M u w : ℕ} {A : Type} (C : Compactor) (a : A)

/-- Bad blocks rearranged to the front. -/
def tails (M : ℕ) (x : Blocks b m d A) : Tail b m d A :=
  compact C (fun i => (bad M (x i), x i))

theorem fits_tails {x : Blocks b m d A} {H : ℕ}
    (h : #{i | bad M (x i) = true} ≤ H) :
    Fits H (tails C M x) :=
  (packed_compact _ _).fits (by
    rw [bag_compact, card_bag, Fintype.card_subtype]
    exact h)

/-- Active tail packets of one digit. -/
def select (t : BitVec d) (z : Tail b m d A) : Row (Fin b × Fin m) A :=
  fun p => ((z p.1).1 && present t ((z p.1).2 p.2), ((z p.1).2 p.2).2.2)

theorem bag_select (t : BitVec d) (z : Tail b m d A) :
    bag (select t z) =
      ∑ i, if (z i).1 then bucket t (bag (z i).2) else 0 := by
  rw [bag_prod]
  refine sum_congr rfl fun i _ => ?_
  unfold select
  cases h : (z i).1 <;> simp [h, bag_eq_zero, bucket_bag]

set_option backward.isDefEq.respectTransparency.types false in
theorem bag_select' (t : BitVec d) (z : Tail b m d A) :
    bag (select t z) =
      ((bag z).map (fun x => bucket t (bag x))).sum := by
  let f : Multiset (Block m d A) →+ Multiset A :=
    ⟨⟨fun s => (s.map (fun x => bucket t (bag x))).sum, by simp⟩, by simp⟩
  change _ = f (bag z)
  rw [bag_select, bag_sum z, map_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp [f]
  · exact (map_zero _).symm

/-- Merge two arrays. -/
def glueRows {ι κ : Type} (x : Row ι A) (y : Row κ A) : Row (ι ⊕ κ) A :=
  Sum.elim x y

variable (H L : ℕ)

/-- Each digit receives the corresponding pieces from every block and a copy
of its share of the tail. -/
def channel (t : BitVec d) (y : Parts b M d A) (z : Tail b m d A) : Row (Fin L) A :=
  layout a L (glueRows (fun p : Fin b × Fin M => y p.1 (t, p.2))
    (select t (resize (fun _ => (false, 0, a)) H z)))

/-- Total bag of one digit. -/
def share (x : Blocks b m d A) (t : BitVec d) : Multiset A :=
  ∑ i, bucket t (bag (x i))

theorem bag_channel [NeZero M] (e : Fin M ↪ BitVec u)
    (hL : b*M + H*m ≤ L) (x : Blocks b m d A) (y : Parts b M d A)
    (hf : Fits H (tails C M x))
    (hy : ∀ i, Route e a (x i) (y i)) (t : BitVec d) :
    bag (channel a H L t y (tails C M x)) = share x t := by
  rw [channel, bag_layout _ (by simpa), glueRows, bag_merge, bag_prod, bag_select',
    hf.bag_resize, tails, bag_compact, ← bag_select', bag_select,
    ← sum_add_distrib, share]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [piece_bag e a (hy i)]
  cases bad M (x i) <;> simp

variable [Bits A]

@[tv_rule]
theorem tc_glueRows {ι κ : Type} [Finite ι] [Finite κ] :
    TC 0 (fun z : Row ι A × Row κ A => glueRows z.1 z.2) := by
  refine .rewire (.pi ?_)
  rintro (i|j)
  · exact (Rewire.eval i).comp .fst
  · exact (Rewire.eval j).comp .snd

theorem tc_channel (t : BitVec d) (hw : 1 + d ≤ w) :
    TC (4 * H * m * w)
      (fun z : Parts b M d A × Tail b m d A => channel a H L t z.1 z.2) := by
  unfold channel select
  tvolume
  simp [FS.sum_const]
  linear_combination 4 * H * m * hw

theorem tc_tails (hm : 1 ≤ m) (hw : 1 + d + width A ≤ w)
    (hb : Nat.clog 2 b ≤ w) :
    TC ((4 * C.c + 10) * b * m * w) (tails C M : Blocks b m d A → Tail b m d A) := by
  have hd : 1 + d ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  unfold tails
  tvolume [tc_bad (A := A) hm hd M]
  simp [Block, Row, FS.sum_const]
  linear_combination C.c*b*(m*hw + hb + 2*hw1 + 3*w*hm)

variable {L : ℕ} {h v : ℕ} {T : Type} [Bits T] (target : T → Multiset A)

/-- Put tests on the pieces. -/
theorem tests
    (hm : 1 ≤ m) (hw : 1 + d + width A ≤ w) (hb : Nat.clog 2 b ≤ w)
    (hH : 2 * 2^d * H ≤ b)
    (ih : Can u w h v (fun z : Row (Fin L) A × T => bag z.1 = target z.2)) :
    Can u w (2^d * h) (2^d * v + (4*C.c + 13) * b*m*w)
      (fun z : (Blocks b m d A × (BitVec d → T)) × Parts b M d A =>
        Fits H (tails C M z.1.1) ∧
        ∀ t, bag (channel a H L t z.2 (tails C M z.1.1)) = target (z.1.2 t)) := by
  let X := Tail b m d A × (BitVec d → T) × Parts b M d A
  have h₀ : Can u w 0 b (fun z : X => Fits H z.1) :=
    .basic ((tv_fits _).rewire .fst)
  have ht : Can u w (Nat.card (BitVec d) * h) (Nat.card (BitVec d) * (v + 4*H*m*w))
      (fun z : X => ∀ t, bag (channel a H L t z.2.2 z.1) = target (z.2.1 t)) :=
    .pi fun t => ih.comp (((tc_channel a H L t (by omega : 1+d ≤ w)).comp
      ((TC.snd.comp .snd).pair .fst)).pair
      (.rewire ((Rewire.eval t).comp (Rewire.fst.comp .snd))))
  refine ((h₀.both ht).comp
    (((tc_tails C hm hw hb).comp (TC.fst.comp .fst)).pair
      ((TC.snd.comp .fst).pair .snd))).mono (by rw [card_word', zero_add]) ?_
  rw [card_word']
  have hw1 : 1 ≤ w := by omega
  linear_combination 2*m*w*hH + b*(hm + m*hw1)

/-- Check target bags on final blocks, handling the tail. Sound unconditionally;
complete under interval ordering and the bound on bad blocks. -/
theorem check [NeZero M] (hw : 1 + d + width A + 2*u ≤ w) (hb : Nat.clog 2 b ≤ w)
    (hM : 2^d * M ≤ 2^u) (hH : 2 * 2^d * H ≤ b) (hL : b*M + H*2^u ≤ L)
    (ih : Can u w h v (fun z : Row (Fin L) A × T => bag z.1 = target z.2)) :
    ∃ P : Blocks b (2^u) d A × (BitVec d → T) → Prop,
      Can u w (2^d*h + b) (2^d*v + (8*C.c + 39) * b*2^u*w) P ∧
      (∀ x y, P (x,y) → ∀ t, share x t = target (y t)) ∧
      (∀ x y, (∀ t, share x t = target (y t)) → (∀ i, Grouped (x i)) →
        #{i | bad M (x i) = true} ≤ H → P (x,y)) := by
  have hm : 1 ≤ 2^u := Nat.one_le_pow _ _ (by decide)
  have hM' : M ≤ 2^u := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans hM
  let e : Fin M ↪ BitVec u := (Fin.castLEEmb hM').trans (wrd u).toEmbedding
  let a : A := bits.symm (fun _ => false)
  let X := Blocks b (2^u) d A × (BitVec d → T)
  have ht := tests (M := M) C a H target hm (by omega) hb hH ih
  have hr : Can u w (Nat.card (Fin b) * 1) (Nat.card (Fin b) * ((4*C.c + 25) * 2^u*w))
      (fun z : X × Parts b M d A => ∀ i, Route e a (z.1.1 i) (z.2 i)) :=
    .pi fun i => (can_route e a C hw hM).comp (.rewire (.pair
      ((Rewire.eval i).comp (Rewire.fst.comp .fst)) ((Rewire.eval i).comp .snd)))
  refine ⟨_, ((ht.both hr).guess ?_).mono (by simp) ?_, ?_, ?_⟩
  · intro _ _ _ h₁ h₂
    exact funext fun i => route_unique _ _ (h₁.2 i) (h₂.2 i)
  · simp [Parts, Pieces, Row, card_word]
    have hw' : 1 + width A ≤ w := by omega
    linear_combination b*((1 + width A)*hM + 2^u*hw')
  · rintro x y ⟨p, ⟨hf,he⟩, hp⟩ t
    exact (bag_channel C a H L e hL x p hf hp t).symm.trans (he t)
  · intro x y he hg hn
    have hf := fits_tails C hn
    choose p hp using fun i => route_exists e a (hg i)
    exact ⟨p, ⟨hf, fun t => (bag_channel C a H L e hL x p hf hp t).trans (he t)⟩, hp⟩

end Radix

end OAI.Geometry.Langlands.EF.Split
