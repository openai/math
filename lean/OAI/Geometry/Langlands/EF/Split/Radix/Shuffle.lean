module

public import OAI.Geometry.Langlands.EF.Split.Radix.Tail
public import OAI.Geometry.Langlands.EF.Split.ScatterCount
import Mathlib.Data.Fin.Tuple.Sort
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.LinearCombination

/-!
# A radix split via scatter between two stable sorts

Part of the Euclidean flats proof.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Radix

variable {d u : ℕ} {A : Type}

abbrev Item (d u : ℕ) (A : Type) := (Bool × BitVec d × A) × BitVec u

/-- Volume bound for comparison (supplied separately). -/
@[expose] public def Comparisons : Prop :=
  ∀ n : ℕ, TC (12 * n) (fun x : BitVec n × BitVec n => x.1.ule x.2)

abbrev Key := (Bool ×ₗ ℕ) ×ₗ ℕ

def key (z : Item d u A) : Key :=
  toLex (toLex (z.1.1, z.1.2.1.toNat), z.2.toNat)

def compareKey (x y : Item d u A) : Bool :=
  ((!x.1.1 || y.1.1) && (!(same x.1.1 y.1.1) || x.1.2.1.ule y.1.2.1)) &&
    (!(same (x.1.1, x.1.2.1) (y.1.1, y.1.2.1)) || x.2.ule y.2)

theorem bv_nat {s t : BitVec d} : s.toNat = t.toNat ↔ s = t :=
  ⟨BitVec.eq_of_toNat_eq, congrArg _⟩

theorem compareKey_true (x y : Item d u A) :
    compareKey x y = true ↔ key x ≤ key y := by
  have b (s t : Bool) : ((!s || t) = true) ↔ s ≤ t := by cases s <;> cases t <;> decide
  have i (s t : Bool) : ((!s || t) = true) ↔ (s = true → t = true) := by
    cases s <;> cases t <;> decide
  simp only [key, Prod.Lex.le_iff',
    compareKey, Bool.and_eq_true]
  rw [b, i, i]
  simp [BitVec.ule_iff_le, BitVec.le_def, bv_nat]

variable {w n b : ℕ} (cmp : Comparisons)

include cmp in
theorem tv_cmp [Bits A] (hw : 1 + d + u ≤ w) :
    TV (25 * w) (fun z : Item d u A × Item d u A => iv (key z.1 ≤ key z.2)) := by
  simp_rw [← compareKey_true]
  unfold compareKey
  tvolume [cmp d, cmp u]
  simp
  omega

include cmp in
theorem tv_sorted [Bits A] (hw : 1 + d + u ≤ w) :
    TV (n * (25 * w)) (fun z : Fin n → Item d u A => iv (Monotone (key ∘ z))) := by
  cases n with
  | zero =>
    simpa [Monotone] using TV.one (α := Fin 0 → Item d u A)
  | succ n =>
    simp_rw [Fin.monotone_iff_le_succ, iv_forall]
    refine (TV.finprod (n := fun _ => 25 * w) ?_).mono ?_
    · exact fun i => (tv_cmp cmp hw).rewire (.pair (.eval _) (.eval _))
    · simp [FS.sum_const, add_mul]

section Stable
variable (x : Block (2 ^ u) d A)

def numbered (i : Fin (2 ^ u)) : Item d u A := (x i, wrd u i)

theorem key_numbered_inj : Function.Injective (key ∘ numbered x) := by
  intro i j h
  simp [key, numbered, bv_nat] at h
  exact h.2

def sorted : Fin (2 ^ u) → Item d u A :=
  numbered x ∘ Tuple.sort (key ∘ numbered x)

theorem sorted_mono : Monotone (key ∘ sorted x) :=
  Tuple.monotone_sort (key ∘ numbered x)

theorem sorted_iff (y : Fin (2 ^ u) → Item d u A) :
    allBag (numbered x) = allBag y ∧ Monotone (key ∘ y) ↔ y = sorted x := by
  rw [eq_comm (a := allBag _), allBag_eq_iff]
  constructor
  · rintro ⟨⟨e,he⟩, h⟩
    rw [funext he] at h ⊢
    have hs := (Tuple.comp_sort_eq_comp_iff_monotone (f := key ∘ numbered x) (σ := e)).mpr h
    exact funext fun i => congrArg (numbered x) (key_numbered_inj x (congrFun hs i))
  · rintro rfl
    exact ⟨⟨Tuple.sort _, fun _ => rfl⟩, sorted_mono x⟩

def arrange : Block (2 ^ u) d A := fun i => (sorted x i).1

@[simp] theorem bag_arrange : bag (arrange x) = bag x :=
  bag_equiv x _

theorem arrange_grouped : Grouped (arrange x) := by
  intro t i j k hij hjk hi hk
  let f (i : Fin (2 ^ u)) := (ofLex (key (sorted x i))).1
  have hf : Monotone f := fun _ _ h => Prod.Lex.monotone_fst _ _ (sorted_mono x h)
  have e l : present t (arrange x l) = true ↔ f l = toLex (true, t.toNat) := by
    simp [f, key, arrange, bv_nat]
  exact (e _).mpr (le_antisymm ((hf hjk).trans_eq ((e _).mp hk))
    (((e _).mp hi).symm.trans_le (hf hij)))

end Stable

include cmp in
theorem can_sorted [Bits A] (hw : 1 + d + width A + 2*u ≤ w) :
    Can u w 1 (26*2^u*w)
      (fun z : Block (2^u) d A × (Fin (2^u) → Item d u A) => z.2 = sorted z.1) := by
  let X := Block (2^u) d A × (Fin (2^u) → Item d u A)
  have wi : width (Item d u A) ≤ w := by simp [Item]; omega
  have h0 := (Hole.full wi).comp (d := 0) (f := fun z : X => (numbered z.1, z.2))
    (by unfold numbered; tvolume; simp)
  have h1 : Can u w 0 (2^u*(25*w)) (fun z : X => Monotone (key ∘ z.2)) :=
    .basic ((tv_sorted cmp (by omega : 1+d+u ≤ w)).rewire .snd)
  refine Can.monoV ((h0.both h1.restrict).congrD ?_ (fun _ _ => sorted_iff _ _)) ?_
  · intro z _
    rw [nodup_allBag]
    exact fun _ _ h => key_numbered_inj _ (congrArg key h)
  · have hu : u ≤ w := by omega
    linear_combination 2^u * hu

/-- Arrange each block separately. -/
def stage (x : Blocks b (2^u) d A) : Blocks b (2^u) d A :=
  fun i => arrange (x i)

@[simp] theorem share_stage (x : Blocks b (2^u) d A) :
    share (stage x) = share x := by
  funext t
  simp [share, stage]

variable {Y : Type} [Bits Y] {v : ℕ}

include cmp in
/-- Prepend a stage by guessing sorted rows. -/
theorem can_stage [Bits A] (hw : 1 + d + width A + 2*u ≤ w)
    {P : Blocks b (2^u) d A × Y → Prop} (hp : Can u w n v P) :
    Can u w (n + b) (v + 27*b*2^u*w)
      (fun z : Blocks b (2^u) d A × Y => P (stage z.1, z.2)) := by
  let X := Blocks b (2^u) d A × Y
  let Z := Fin b → Fin (2^u) → Item d u A
  have hs : Can u w (Nat.card (Fin b) * 1) (Nat.card (Fin b) * (26*2^u*w))
      (fun z : X × Z => ∀ i, z.2 i = sorted (z.1.1 i)) :=
    .pi fun i => (can_sorted cmp hw).comp (.rewire
      (.pair ((Rewire.eval i).comp (Rewire.fst.comp .fst)) ((Rewire.eval i).comp .snd)))
  have hp' := hp.comp (f := fun z : X × Z => (fun i j => (z.2 i j).1, z.1.2))
    (d := 0) (by tvolume; simp)
  refine Can.mono (((hp'.both hs).guess ?_).congr ?_) (by simp) ?_
  · intro _ _ _ h₁ h₂
    exact funext fun i => (h₁.2 i).trans (h₂.2 i).symm
  · intro z
    constructor
    · rintro ⟨y, hy, hs⟩
      dsimp only at hy hs
      rw [funext hs] at hy
      exact hy
    · exact fun h => ⟨fun i => sorted (z.1 i), h, fun _ => rfl⟩
  · simp [Z, Item]
    have hi : 1 + d + width A + u ≤ w := by omega
    linear_combination b*2^u*hi

open Finset

section Scatter
variable {m : ℕ} (σ : Equiv.Perm (Fin b × Fin m)) (x : Blocks b m d A)

def shuffle : Blocks b m d A :=
  fun i j => x (σ (i,j)).1 (σ (i,j)).2

public theorem share_flat (t : BitVec d) :
    share x t = bucket t (bag (fun p : Fin b × Fin m => x p.1 p.2)) := by
  rw [bag_prod, map_sum]
  rfl

@[simp] theorem share_shuffle : share (shuffle σ x) = share x := by
  funext t
  rw [share_flat, share_flat,
    ← bag_equiv (fun p : Fin b × Fin m => x p.1 p.2) σ]
  rfl

theorem can_shuffle [Bits A]
    {P : Blocks b m d A × Y → Prop} (hp : Can u w n v P) :
    Can u w n v (fun z : Blocks b m d A × Y => P (shuffle σ z.1, z.2)) :=
  hp.comp (d := 0) (f := fun z : Blocks b m d A × Y => (shuffle σ z.1, z.2))
    (by unfold shuffle; tvolume; simp)

end Scatter

variable {M : ℕ} (σ : Equiv.Perm (Fin b × Fin (2^u)))

def last (x : Blocks b (2^u) d A) :=
  stage (shuffle σ (stage x))

theorem last_bad (hσ : Scatter (2^d) M σ) (x : Blocks b (2^u) d A)
    (hx : ∀ t, 64 * 2^d * (share x t).card ≤ b * 2^u) :
    #{i | bad M (last σ x i) = true} ≤ b / (2 * 2^d) := by
  let y := stage x
  let z := shuffle σ y
  let X (t : BitVec d) : Finset _ := {p : Fin b × Fin (2^u) | present t (y p.1 p.2) = true}
  have hI t : IntervalRows (X t) := by
    intro i j k l hj hk
    simp only [X, mem_filter, mem_univ, true_and]
    exact arrange_grouped (x i) t j k l hj hk
  have hX t : 64 * 2^d * #(X t) ≤ b * 2^u := by
    have h := hx t
    rw [← share_stage, share_flat, card_bucket_bag] at h
    exact h
  have h := hσ.many (by positivity) card_word X hI hX
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h
  intro i hi
  obtain ⟨t,ht⟩ := (arrange_grouped (z i)).overload (mem_filter.mp hi).2
  rw [bag_arrange, card_bucket_bag] at ht
  refine mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp only [X, mem_filter, mem_univ, true_and]
  exact ht

include cmp in
/-- Radix split: the two sorts, scatter between them, then testing pieces. -/
public theorem blocksStep [Bits A] [NeZero M]
    (C : Compactor) (target : Y → Multiset A)
    (hσ : Scatter (2^d) M σ)
    (hw : 1 + d + width A + 2*u ≤ w)
    (hb : Nat.clog 2 b ≤ w)
    (hm : 2^u = 2 * 2^d * M)
    {L : ℕ} (hL : 2*b*M ≤ L)
    (ht : ∀ y, 64 * 2^d * (target y).card ≤ b * 2^u)
    (ih : Can u w n v (fun z : Row (Fin L) A × Y => bag z.1 = target z.2)) :
    Can u w (2^d*n + 3*b) (2^d*v + (8*C.c + 93)*b*2^u*w)
      (fun z : Blocks b (2^u) d A × (BitVec d → Y) =>
        ∀ t, share z.1 t = target (z.2 t)) := by
  let H := b / (2 * 2^d)
  have hH : 2 * 2^d * H ≤ b := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  have hM : 2^d*M ≤ 2^u := by rw [hm, mul_assoc]; omega
  have hL' : b*M + H*2^u ≤ L := by
    rw [hm]
    linear_combination hL + M*hH
  obtain ⟨P, hP, s, c⟩ := check C H target hw hb hM hH hL' ih
  have hf := can_stage cmp hw (can_shuffle σ (can_stage cmp hw hP))
  refine (hf.congr ?_).mono (by omega) (le_of_eq (by ring))
  rintro ⟨x,y⟩
  have hs : share (last σ x) = share x := by simp [last]
  change P (last σ x, y) ↔ ∀ t, share x t = target (y t)
  constructor
  · intro h
    rw [← hs]
    exact s _ _ h
  · intro h
    apply c
    · rwa [hs]
    · exact fun _ => arrange_grouped _
    · exact last_bad σ hσ x (fun t => by rw [h t]; exact ht _)

end Radix

end OAI.Geometry.Langlands.EF.Split
