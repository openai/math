module

import Mathlib.Tactic.Ring
public import OAI.Geometry.Langlands.EF.Split.Radix.Shuffle
public import OAI.Geometry.Langlands.EF.SplitAPI.SplitAPI
import OAI.Geometry.Langlands.EF.Rewire.Repack
import Mathlib.Tactic.LinearCombination

/-!
# Iterating radix splits

Part of the Euclidean flats proof. Closes the splitting interface, given
compaction and comparison volumes.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Radix

abbrev ItemData (a v : ℕ) := BitVec a × BitVec v
abbrev SlotsData (a v : ℕ) := BitVec a → BitVec v

variable {a d p v u w n V : ℕ} (C : Compactor)

/-- Target bag contains one item for each digit string. -/
def goal (y : SlotsData a v) : Multiset (ItemData a v) :=
  allBag (fun t => (t, y t))

abbrev CheckArgs (a v : ℕ) :=
  Row (Fin (64 * 2^a)) (ItemData a v) × SlotsData a v

def agrees (a v : ℕ) (z : CheckArgs a v) := bag z.1 = goal z.2

theorem card_goal (y : SlotsData a v) : (goal y).card = 2^a := by
  rw [goal, card_allBag, card_word]

theorem nodup_goal (y : SlotsData a v) : (goal y).Nodup :=
  (nodup_allBag _).mpr fun _ _ h => congrArg Prod.fst h

theorem leaf (hu : a + 6 = u) (hw : 1 + a + v + 2*u ≤ w) :
    Can u w 1 ((4*C.c + 7)*2^u*w) (agrees a v) := by
  have he : 2^u = 64 * 2^a := by rw [← hu, pow_add]; ring
  have h1 : Fintype.card (BitVec a) ≤ 2^u := by rw [card_word, he]; omega
  have h2 : Fintype.card (Fin (64 * 2^a)) ≤ 2^u := by rw [he, Fintype.card_fin]
  have tf : TC 0 (fun z : CheckArgs a v =>
      (layout (0,0) (2^u) (fun t => (true, t, z.2 t)), layout (0,0) (2^u) z.1)) := by
    tvolume
    simp
  refine ((Hole.active C ?_).comp tf).congrD ?_ ?_
  · simp; omega
  · intro z _
    rw [bag_layout _ h1, bag_full]
    exact nodup_goal _
  · intro z _
    rw [bag_layout _ h1, bag_layout _ h2, bag_full]
    exact eq_comm

section Split

variable (e : BitVec a ≃ (BitVec d × BitVec p))

def splitItem (x : ItemData a v) : BitVec d × ItemData p v :=
  ((e x.1).1, (e x.1).2, x.2)

def splitSlots (y : SlotsData a v) (t : BitVec d) : SlotsData p v :=
  fun s => y (e.symm (t,s))

theorem splitItem_inj : Function.Injective (splitItem (v := v) e) := by
  intro x y h
  simp only [splitItem, Prod.mk.injEq] at h
  exact Prod.ext (e.injective (Prod.ext h.1 h.2.1)) h.2.2

theorem bucket_goal (y : SlotsData a v) (t : BitVec d) :
    bucket t ((goal y).map (splitItem e)) = goal (splitSlots e y t) := by
  let z (j : BitVec d × BitVec p) := (j.2, splitSlots e y j.1 j.2)
  have h : (goal y).map (splitItem e) =
      bag (fun j : BitVec d × BitVec p => (true, j.1, z j)) := by
    rw [goal, ← allBag_map, bag_full]
    exact (allBag_eq_iff ..).mpr ⟨e, fun i => by simp [z, splitItem, splitSlots]⟩
  rw [h]
  exact (bucket_labelled t (fun j => (true, z j))).trans (bag_full _)

end Split

/-- Re-express the test as a block assertion. -/
theorem of_blocks {b : ℕ} (ha : a = d + p) (hb : b * 2^u = 64 * 2^a)
    (h : Can u w n V (fun z : Blocks b (2^u) d (ItemData p v) ×
        (BitVec d → SlotsData p v) => ∀ t, share z.1 t = goal (z.2 t))) :
    Can u w n V (agrees a v) := by
  let f : Fin b × Fin (2^u) ≃ Fin (64 * 2^a) :=
    Fintype.equivOfCardEq (by simp [hb])
  obtain ⟨e,re,_⟩ := Rewire.exists_equiv
    (show width (BitVec a) = width (BitVec d × BitVec p) by simpa)
  let F (z : CheckArgs a v) :=
    (fun i j => ((z.1 (f (i,j))).1, splitItem e (z.1 (f (i,j))).2), splitSlots e z.2)
  have tf : TC 0 F := by
    unfold F splitItem splitSlots
    tvolume [TC.rewire re]
    simp
  refine (h.comp tf).congr fun z => ?_
  have hs t : share (F z).1 t = bucket t ((bag z.1).map (splitItem e)) := by
    rw [share_flat, ← bag_map, ← bag_equiv (fun i => ((z.1 i).1, _)) f]
  change (∀ t, share (F z).1 t = goal (splitSlots e z.2 t)) ↔ bag z.1 = goal z.2
  simp_rw [hs, ← bucket_goal]
  exact ⟨fun hh => Multiset.map_injective (splitItem_inj e) (bucket_ext hh),
    fun hh _ => by rw [hh]⟩

theorem samplers (hu : 64 ≤ u) (hd : 8 * d ≤ u) {b : ℕ} (hb : 0 < b) :
    ∃ M, 0 < M ∧ 2^u = 2 * 2^d * M ∧
      ∃ σ : Equiv.Perm (Fin b × Fin (2^u)), Scatter (2^d) M σ := by
  have h : u + u + 3 ≤ 2^(u/2) := by
    have h1 (n : ℕ) (hn : 8 ≤ n) : 6*n ≤ 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ => rw [pow_succ]; omega
    exact le_trans (by omega) (h1 _ (by omega))
  let H := 2 ^ (u - (d+2))
  have hm : 2^u = 4 * 2^d * H := by
    calc 2^u = 2^((d+2) + (u - (d+2))) := by congr 1; omega
         _ = _ := by unfold H; rw [pow_add, pow_add]; ring
  refine ⟨2*H, by unfold H; positivity, by rw [hm]; ring,
    exists_scatter u _ H hb rfl hm ?_⟩
  refine le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [← pow_mul, ← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def blocks (a u : ℕ) := 2 ^ (a + 6 - u)

variable (cmp : Comparisons)

include cmp in
theorem split (hu : 64 ≤ u) (ha : a = d + p) (hp : u ≤ p + 6)
    (hd : 8 * d ≤ u) (hw : 1 + a + v + 2*u ≤ w)
    (ih : Can u w n V (agrees p v)) :
    Can u w (2^d*n + 3*blocks a u)
      (2^d*V + (8*C.c + 93) * blocks a u * 2^u * w)
      (agrees a v) := by
  have hb : 0 < blocks a u := by unfold blocks; positivity
  have hc : Nat.clog 2 (blocks a u) ≤ w := by
    rw [blocks, Nat.clog_pow _ _ (by decide)]
    omega
  have he : blocks a u * 2^u = 64 * 2^a := by
    rw [blocks, ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
    ring
  obtain ⟨M,hM,hm,σ,hσ⟩ := samplers hu hd hb
  let : NeZero M := ⟨hM.ne'⟩
  refine of_blocks ha he (blocksStep cmp σ C goal hσ ?_ hc hm ?_ ?_ ih)
  · simp [ItemData]
    omega
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^d)
    rw [hm, ha, pow_add] at he
    rw [ha]
    exact le_of_eq (by linear_combination he)
  · intro y
    rw [card_goal, he, ha, pow_add, mul_assoc]

include cmp in
/-- Iterate `k` splits down to leaves (address length u−6). -/
theorem iterate (k : ℕ) (hu : 64 ≤ u) (ha : u ≤ a + 6)
    (hw : 1 + a + v + 2*u ≤ w) (hk : a + 6 ≤ u + k * (u/8)) :
    Can u w ((3*k + 1)*blocks a u)
      ((k+1) * (8*C.c + 93) * blocks a u * 2^u * w)
      (agrees a v) := by
  induction k generalizing a with
  | zero =>
    rw [zero_mul] at hk
    have he : a+6 = u := by omega
    rw [blocks, he, Nat.sub_self, pow_zero]
    refine (leaf C he hw).monoV ?_
    gcongr
    omega
  | succ k ih =>
    let d := min (u/8) (a+6-u)
    let p := a - d
    rw [Nat.succ_mul] at hk
    have he : a = d+p := by omega
    have hb : blocks a u = 2^d * blocks p u := by
      rw [blocks, blocks, ← pow_add]
      congr 1
      omega
    refine (split C cmp hu he (by omega) (by omega) hw (ih (by omega) (by omega)
      (by omega))).mono ?_ ?_ <;> rw [hb] <;> exact le_of_eq (by ring)

def Valid (x : TagPins a v) : Prop :=
  Function.Bijective (fun i => (x i).1) ∧ ∀ i, (x i).2.1 = (x (x i).1).2.2

theorem can_valid (h : Can u w n V (agrees a v)) :
    Can u w n V (Valid (a := a) (v := v)) := by
  have tf : TC 0 (fun x : TagPins a v =>
      (layout (0,0) (64 * 2^a) (fun i => (true, (x i).1, (x i).2.1)), fun i => (x i).2.2)) := by
    tvolume
    simp
  refine (h.comp tf).congr fun x => ?_
  dsimp only [agrees]
  rw [bag_layout _ (by rw [card_word]; omega), bag_full, goal, allBag_eq_iff]
  constructor
  · rintro ⟨e,he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨(funext fun i => (he i).1).symm ▸ e.bijective, fun i => by rw [(he i).1, (he i).2]⟩
  · rintro ⟨hb,he⟩
    exact ⟨Equiv.ofBijective _ hb, fun i => Prod.ext rfl (he i)⟩

end Radix

open Radix Filter

/-- Radix splitting interface from compaction and comparisons. -/
public theorem radix (C : Compactor) (cmp : Comparisons)
    (S W : ℕ) (hS : 1 ≤ S) (hW : 4 ≤ W) :
    ∃ D : ℕ, ∀ᶠ u : ℕ in atTop,
      let g := S * u
      let I := Fin (2 ^ 16 * S * 2 ^ (g - u))
      ∃ X : TagPins g (W * g) × (I → TagPins u (2 * W * g)) → ℤ,
        TV (D * u * 2 ^ g) X ∧
        ∀ x : TagPins g (W * g), tag x = ∑ᶠ y, X (x, y) * ∏ᶠ i, tag (y i) := by
  let k := 16*S
  let F := (k+1)*(8*C.c+93)
  let N := 2^16*S
  refine ⟨F*64*(2*W*S) + N*(1+4*W*S), ?_⟩
  filter_upwards [eventually_ge_atTop 64] with u hu
  intro g I
  have hg : u ≤ g := Nat.le_mul_of_pos_left _ hS
  have hw : 1 + g + W*g + 2*u ≤ 2*W*g := by
    rw [mul_assoc]
    have := Nat.mul_le_mul_right g hW
    omega
  have hk : g + 6 ≤ u + k * (u/8) := by
    have hl : g ≤ k * (u/8) := by
      rw [show k = S*16 by exact mul_comm .., mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hb : blocks g u = 64 * 2^(g-u) := by
    rw [blocks, show g+6-u = 6 + (g-u) by omega, pow_add]
    rfl
  have hn : (3*k+1) * blocks g u ≤ N * 2^(g-u) := by
    rw [hb, ← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold N k
    norm_num
    omega
  obtain ⟨X,hv,hx⟩ :=
    (can_valid (iterate C cmp k hu (by omega) hw hk)).mono hn le_rfl
  refine ⟨X, hv.mono ?_, fun x => hx x trivial⟩
  have he : 2^(g-u) * 2^u = 2^g := by rw [← pow_add, Nat.sub_add_cancel hg]
  change F * _ * _ * _ + _ ≤ _
  rw [hb, ← he]
  simp [TagPins, card_word]
  unfold g
  exact le_of_eq (by ring)

end OAI.Geometry.Langlands.EF.Split
