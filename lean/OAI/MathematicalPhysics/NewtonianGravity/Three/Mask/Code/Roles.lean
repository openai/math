module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.Spell
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Lagrange

/-!
# Packet roles

## Packet alphabet and cipher

A packet is the data of one channel: three lanes spread over the
designated dispersal sites. One lane of coins, two of key seeds.
We give the exact packing as a power-of-2 or power-of-3 digit.

Also implements:

* integer MDS-style masking, via a small (constant-size) matrix;
* the permutations of a lane that ensure secrecy of plaintext
  or allow adjusting temporary noise.

Then (second part below): Roles.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open Finset

/-! ### Integer interpolation matrix -/

@[expose] public section

variable {K : ℕ}

/-- Parameters and interpolation matrix of a dispersal scheme. -/
structure Deck (K : ℕ) where
  /-- Privacy threshold. -/
  T : ℕ
  /-- Sites storing key seeds and coins. -/
  sites : Finset (Fin K)
  card : sites.card = 2 * (T + 1)
  coeff : Fin K → Fin K → ℤ
  scale : ℕ
  scale_pos : 0 < scale
  solve : ∀ s : Finset (Fin K), s.card ≤ T + 1 → ∀ v : Fin K → ℤ,
    ∃ w : Fin K → ℤ, (∀ i ∈ s, w i = 0) ∧
      ∀ j ∈ s, (∑ i ∈ sites, w i * coeff i j) = v j * scale

end

variable {K : ℕ}

open Polynomial Lagrange

theorem clear_den {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ y : ℤ, (y : ℚ) = x i * d := by
  refine ⟨∏ i, (x i).den, prod_pos fun i _ => (x i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (x i).den) (mem_univ i)
  refine ⟨(x i).num * k, ?_⟩
  rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]

/-- Scaled Lagrange kernel on a fixed finite set. Through any
intermediate site set `t` large enough we can reproduce arbitrary
data (times a fixed factor). The integer samples used at `t`
can be arranged to vanish at input nodes with zero data. -/
theorem relay {I : Type} [Fintype I] [DecidableEq I] :
    ∃ D : ℕ, 0 < D ∧ ∃ L : Finset I → I → I → ℤ,
      ∀ s t : Finset I, #s ≤ #t → ∀ v : I → ℤ,
      ∃ w : I → ℤ, (∀ i ∈ s, v i = 0 → w i = 0) ∧
        ∀ j ∈ s, (∑ i ∈ t, w i * L t i j) = v j * D := by
  let x : I ↪ ℚ := (Finite.equivFin I).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  obtain ⟨d, hd, h⟩ := clear_den fun p : Finset I × I × I =>
    eval (x p.2.2) (Lagrange.basis p.1 x p.2.1)
  choose y hy using h
  let L s i j := y (s, i, j)
  have law (s v j) :
      (∑ i ∈ s, v i * (L s i j : ℚ)) = eval (x j) (interpolate s x v) * d := by
    simp only [L, hy, interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      sum_mul, mul_assoc]
  refine ⟨d * d, Nat.mul_pos hd hd, L, fun s t hst v => ?_⟩
  let p := interpolate s x (fun i => (v i : ℚ))
  have hp : p.degree < #t := (degree_interpolate_lt _ x.injective.injOn).trans_le
    (Nat.cast_le.mpr hst)
  have node (i) (hi : i ∈ s) : eval (x i) p = v i :=
    eval_interpolate_at_node _ x.injective.injOn hi
  let w j := ∑ i ∈ s, v i * L s i j
  have hw (j) : (w j : ℚ) = eval (x j) p * d := by
    simp only [w, Int.cast_sum, Int.cast_mul]
    exact law s _ j
  refine ⟨w, fun i hi hi0 => ?_, fun j hj => ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [hw, node i hi, hi0, Int.cast_zero, zero_mul]
  · apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hw,
      mul_right_comm _ (d : ℚ) (Int.cast _), ← sum_mul]
    rw [law t (fun i => eval (x i) p), ← eq_interpolate x.injective.injOn hp,
      node j hj, mul_assoc]

@[expose] public section

theorem Deck.exists_of_le (T : ℕ) (h : 2 * (T + 1) ≤ K) :
    ∃ d : Deck K, d.T = T := by
  obtain ⟨sites, -, card⟩ := exists_subset_card_eq (s := univ (α := Fin K))
    ((card_univ.trans (Fintype.card_fin K)).symm ▸ h)
  let t : Finset (Fin K ⊕ Fin K) := sites.map .inl
  obtain ⟨D, hd, L, hL⟩ := relay (I := Fin K ⊕ Fin K)
  refine ⟨⟨T, sites, card, fun i j => L t (.inl i) (.inr j), D, hd, fun s hs v => ?_⟩, rfl⟩
  have hst : #(s.disjSum s) ≤ #t := by
    rw [card_disjSum, card_map, card, two_mul]
    exact Nat.add_le_add hs hs
  obtain ⟨w, h0, hw⟩ := hL _ _ hst (Sum.elim (fun _ => 0) v)
  refine ⟨fun i => w (.inl i), fun i hi => h0 _ (inl_mem_disjSum.mpr hi) rfl, fun j hj => ?_⟩
  have hh := hw _ (inr_mem_disjSum.mpr hj)
  rw [sum_map] at hh
  exact hh

/-! ### Alphabet packing -/

/-- Box of letters in a type, with exact packing. -/
structure Box (α : Type) where
  has : α → Prop
  cap : ℕ
  pack : α → ℕ
  unpack : ℕ → α
  lt : ∀ ⦃x⦄, has x → pack x < cap
  mem : ∀ ⦃a⦄, a < cap → has (unpack a)
  unpack_pack : ∀ ⦃x⦄, has x → unpack (pack x) = x
  pack_unpack : ∀ ⦃a⦄, a < cap → pack (unpack a) = a

namespace Box
variable {α : Type} {N : ℕ}

/-- Injective on valid letters, preserving validity. -/
structure Perm (b : Box α) (f : α → α) : Prop where
  mem : ∀ ⦃x⦄, b.has x → b.has (f x)
  inj : ∀ ⦃x y⦄, b.has x → b.has y → f x = f y → x = y

def range (n : ℕ) : Box ℕ :=
  ⟨(· < n), n, id, id, fun _ => id, fun _ => id, fun _ _ => rfl, fun _ _ => rfl⟩

section
variable (b : Fin N → Box α)

def weight (i : Fin N) : ℕ :=
  ∏ j, (b (Fin.castLE i.isLt.le j)).cap

def join (x : Fin N → α) : ℕ :=
  ∑ i, (b i).pack (x i) * weight b i

def digit (a : ℕ) (i : Fin N) := a / weight b i % (b i).cap

theorem lt_digit {a} (ha : a < ∏ i, (b i).cap) (i) :
    digit b a i < (b i).cap :=
  (finPiFinEquiv.symm ⟨a, ha⟩ i).isLt

def pi : Box (Fin N → α) where
  has x := ∀ i, (b i).has (x i)
  cap := ∏ i, (b i).cap
  pack := join b
  unpack a i := (b i).unpack (digit b a i)
  lt _ hx := (finPiFinEquiv (fun i => ⟨_, (b i).lt (hx i)⟩)).isLt
  mem _ ha i := (b i).mem (lt_digit b ha i)
  unpack_pack x hx := by
    funext i
    have h : digit b (join b x) i = (b i).pack (x i) :=
      congrArg Fin.val (congrFun (finPiFinEquiv.symm_apply_apply
        (fun i => ⟨_, (b i).lt (hx i)⟩)) i)
    rw [h, (b i).unpack_pack (hx i)]
  pack_unpack a ha := by
    simp only [join, pack_unpack _ (lt_digit b ha _)]
    exact congrArg Fin.val (finPiFinEquiv.apply_symm_apply ⟨a, ha⟩)

end
end Box

/-- Read a coin-digit. -/
def Acc.decoder (c : Channel) (a : ℕ) : Acc c :=
  (Finite.equivFin _).symm ⟨_, Nat.mod_lt a Nat.card_pos⟩

theorem Acc.label_decoder {c : Channel} {a} (ha : a < Nat.card (Acc c)) :
    label (decoder c a) = a :=
  (congrArg Fin.val ((Finite.equivFin _).apply_symm_apply _)).trans (Nat.mod_eq_of_lt ha)

def coinBox (c : Channel) : Box ℕ where
  has x := Acc.heat (Acc.read c x) = x
  cap := Nat.card (Acc c)
  pack x := label (Acc.read c x)
  unpack a := Acc.heat (Acc.decoder c a)
  lt _ _ := (Finite.equivFin _ _).isLt
  mem _ _ := by rw [Acc.read_heat]
  unpack_pack _ hx := Eq.trans (congrArg Acc.heat (label_inj
    (Acc.label_decoder (Finite.equivFin _ _).isLt))) hx
  pack_unpack _ ha := by rw [Acc.read_heat, Acc.label_decoder ha]

/-- Lanes: 0 for coins, 1 and 2 for seeds. -/
abbrev Lane := Fin 3

def lane (b : Bool) : Lane := if b then 2 else 1

theorem lane_ne (b : Bool) : lane b ≠ 0 := by cases b <;> decide

theorem lane_inj : Function.Injective lane := by
  intro x y
  cases x <;> cases y <;> decide

abbrev Row (K : ℕ) := Fin K → ℕ

/-- Data of a channel, three rows. -/
abbrev Packet (K : ℕ) := Lane → Row K

/-- Modulus for seeds and ciphertexts at child width `n`. -/
def Channel.base (c : Channel) (n : ℕ) := c.p ^ (3 * n)

theorem Channel.base_pos (c : Channel) (n) : 0 < c.base n :=
  Nat.pow_pos (NeZero.pos _)

theorem Channel.base_le (c : Channel) (n) : c.base n ≤ 2 ^ (6 * n) := by
  rw [show 6 * n = 2 * (3 * n) from Nat.mul_assoc 2 3 n, pow_mul]
  exact Nat.pow_le_pow_left (c.le_three.trans (by decide)) _

namespace Deck
variable (d : Deck K) (n : ℕ) (c : Channel)

def letter (l : Lane) : Box ℕ :=
  if l = 0 then coinBox c else .range (c.base n)

def cell (l : Lane) (i : Fin K) : Box ℕ :=
  if i ∈ d.sites then letter n c l else .range 1

def row (l : Lane) : Box (Row K) := .pi (d.cell n c l)

def packet : Box (Packet K) := .pi (d.row n c)

theorem row_cap (l) :
    (d.row n c l).cap = (letter n c l).cap ^ d.sites.card := by
  change (∏ i, (d.cell n c l i).cap) = _
  simp only [cell, apply_ite Box.cap, Box.range, ← prod_filter,
    filter_mem_eq_inter, univ_inter, prod_const]

/-- Log of a channel-digit radix (same for the two prime bases). -/
def slots : ℕ := (3 + 3 * n + 3 * n) * d.sites.card

theorem packet_cap : (d.packet n c).cap = c.p ^ (d.slots n) := by
  change (∏ l, (d.row n c l).cap) = _
  simp only [row_cap, Fin.prod_univ_three, slots, pow_mul c.p (_ + _), pow_add, mul_pow]
  rw [← Acc.card]
  rfl

theorem coin_site {i} (hi : i ∈ d.sites) : d.cell n c 0 i = coinBox c :=
  (ite_eq_left hi).trans (ite_eq_left rfl)

theorem seed_site {i l} (hi : i ∈ d.sites) (hl : l ≠ 0) :
    d.cell n c l i = .range (c.base n) :=
  (ite_eq_left hi).trans (ite_eq_right hl)

theorem coin_zero (i) : (d.cell n c 0 i).has 0 := by
  rw [cell]
  split
  · exact show Acc.heat (Acc.read c 0) = 0 by rw [Acc.read_zero, Acc.heat_zero]
  · exact Nat.zero_lt_one

theorem size_cell (hn : 27 ≤ 6 * n) {i l x} (hx : (d.cell n c l i).has x) :
    x.size ≤ 6 * n := by
  rw [cell] at hx
  split at hx
  · rw [letter] at hx
    split at hx
    · rw [← (show Acc.heat (Acc.read c x) = x from hx)]
      exact (Acc.size_heat _).trans hn
    · exact Nat.size_le.mpr (lt_of_lt_of_le hx (c.base_le n))
  · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)]
    exact Nat.zero_le _

/-! ### Cipher -/

def residue (x : ℤ) : ℕ := (x % c.base n).toNat

theorem residue_lt (x) : residue n c x < c.base n := by
  have h : (0 : ℤ) < c.base n := Int.ofNat_lt.mpr (c.base_pos n)
  exact (Int.toNat_lt (Int.emod_nonneg x h.ne')).mpr (Int.emod_lt_of_pos _ h)

theorem residue_mod (x) : residue n c x ≡ x [ZMOD c.base n] := by
  have h : (0 : ℤ) < c.base n := Int.ofNat_lt.mpr (c.base_pos n)
  rw [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.mod_modEq ..

theorem residue_cast {x : ℕ} (hx : x < c.base n) : residue n c x = x := by
  rw [residue, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hx),
      Int.toNat_natCast]

theorem residue_eq {x y} (h : x ≡ y [ZMOD c.base n]) :
    residue n c x = residue n c y := congrArg Int.toNat h

/-- Pad at site `j` using seed-row `r`. -/
def pad (r : Row K) (j : Fin K) : ℤ :=
  ∑ i ∈ d.sites, (r i : ℤ) * d.coeff i j

def encrypt (r : Row K) (j : Fin K) (x : ℕ) : ℕ :=
  residue n c ((x : ℤ) * d.scale + d.pad r j)

def decrypt (r : Row K) (j : Fin K) (y : ℕ) : ℕ :=
  residue n c ((y : ℤ) - d.pad r j) / d.scale

theorem size_encrypt (r j x) : (d.encrypt n c r j x).size ≤ 6 * n :=
  Nat.size_le.mpr ((residue_lt n c _).trans_le (c.base_le n))

theorem decrypt_encrypt (hn : d.scale ≤ 2 ^ n) (r j) {x} (hx : x < 2 ^ n * 2 ^ n) :
    d.decrypt n c r j (d.encrypt n c r j x) = x := by
  have bound : x * d.scale < c.base n :=
    calc
      _ < (2 ^ n * 2 ^ n) * d.scale := Nat.mul_lt_mul_of_pos_right hx d.scale_pos
      _ ≤ (2 ^ n * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_left _ hn
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, show n + n + n = 3 * n by omega]
        exact Nat.pow_le_pow_left c.two_le _
  rw [decrypt, encrypt, residue_eq _ _ ((residue_mod ..).sub_right _),
      add_sub_cancel_right, ← Int.natCast_mul, residue_cast _ _ bound,
      Nat.mul_div_cancel _ d.scale_pos]

/-! ### Lane permutations -/

theorem perm_row (l) {f : Fin K → ℕ → ℕ}
    (hf : ∀ i, (d.cell n c l i).Perm (f i)) :
    (d.row n c l).Perm (fun r i => f i (r i)) :=
  ⟨fun _ h i => (hf i).mem (h i),
   fun _ _ h h' e => funext fun i => (hf i).inj (h i) (h' i) (congrFun e i)⟩

theorem perm_residue (v : ℤ) :
    (Box.range (c.base n)).Perm (fun x => residue n c (x + v)) := by
  refine ⟨fun _ _ => residue_lt .., fun x y hx hy e => ?_⟩
  rw [← residue_cast n c hx, ← residue_cast n c hy]
  apply residue_eq
  apply Int.ModEq.add_right_cancel' v
  apply (residue_mod ..).symm.trans
  rw [e]
  exact residue_mod ..

private theorem sum_mod {s : Finset (Fin K)} {f g : Fin K → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Hide a plaintext change by permuting the key seeds. -/
theorem align {l} (hl : l ≠ 0) {s : Finset (Fin K)} (hs : s.card ≤ d.T + 1)
    (x y : Row K) :
    ∃ f, (d.row n c l).Perm f ∧ ∀ r, (d.row n c l).has r →
      (∀ i ∈ s, r i = f r i) ∧ ∀ j ∈ s,
        d.encrypt n c r j (x j) = d.encrypt n c (f r) j (y j) := by
  obtain ⟨w, h0, hw⟩ := d.solve s hs (fun j => x j - (y j : ℤ))
  let f i : ℕ → ℕ :=
    if i ∈ d.sites then fun u => residue n c (u + w i) else id
  have hf (i) : (d.cell n c l i).Perm (f i) := by
    unfold f
    split
    · rw [d.seed_site n c ‹_› hl]
      exact perm_residue ..
    · exact ⟨fun _ => id, fun _ _ _ _ => id⟩
  refine ⟨_, d.perm_row n c l hf, fun r hr => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · by_cases h : i ∈ d.sites
    · have hh := hr i
      rw [d.seed_site n c h hl] at hh
      simp only [f, ite_eq_left h, h0 i hi, add_zero, residue_cast n c hh]
    · simp only [f, ite_eq_right h, id_eq]
  · have hpad : d.pad (fun i => f i (r i)) j ≡
        d.pad r j + ((x j : ℤ) - y j) * d.scale [ZMOD c.base n] := by
      rw [← hw j hj, pad, pad, ← sum_add_distrib]
      apply sum_mod
      intro i hi
      simp only [f, ite_eq_left hi, ← add_mul]
      exact (residue_mod ..).mul_right _
    rw [encrypt, encrypt, residue_eq n c (hpad.add_left _), sub_mul,
      add_left_comm ((y j : ℤ) * _), add_sub_cancel, add_comm]

theorem perm_coin (δ : Acc c) :
    (coinBox c).Perm (fun x => Acc.heat (Acc.read c x + δ)) := by
  refine ⟨fun _ _ => congrArg Acc.heat (Acc.read_heat _), fun x y hx hy e => ?_⟩
  apply Eq.trans (Eq.symm hx)
  apply Eq.trans _ hy
  apply congrArg Acc.heat
  have h := congrArg (Acc.read c) e
  rw [Acc.read_heat, Acc.read_heat] at h
  exact add_right_cancel h

/-- Adjust total noise by permuting the coins. -/
theorem blind {s : Finset (Fin K)} (hs : s.card ≤ d.T + 1) (δ : Acc c) :
    ∃ f, (d.row n c 0).Perm f ∧ ∀ r, (∀ i ∈ s, r i = f r i) ∧
      noise c (f r) = noise c r + δ := by
  have h : s.card < d.sites.card := by rw [d.card]; omega
  obtain ⟨j, hj, hjs⟩ := exists_mem_notMem_of_card_lt_card h
  let f (i) : ℕ → ℕ :=
    if i = j then fun x => Acc.heat (Acc.read c x + δ) else id
  have hf (i) : (d.cell n c 0 i).Perm (f i) := by
    unfold f
    split
    · subst i
      rw [d.coin_site n c hj]
      exact perm_coin ..
    · exact ⟨fun _ => id, fun _ _ _ _ => id⟩
  refine ⟨_, d.perm_row n c 0 hf, fun r => ⟨fun i hi => ?_, ?_⟩⟩
  · simp only [f, ite_eq_right (show i ≠ j from fun e => hjs (e ▸ hi)), id_eq]
  · have e (i) :
        Acc.read c (f i (r i)) = Acc.read c (r i) + (if i = j then δ else 0) := by
      unfold f
      split
      · exact Acc.read_heat _
      · rw [id_eq, add_zero]
    simp only [noise, e, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

end Deck
end

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

variable {K : ℕ}

/-- Data of the three channel digits. -/
abbrev Goods (K : ℕ) := Channel → Packet K

structure Chart where
  dir : Bool
  shift : Bool

def lowChan (dir : Bool) : Channel := if dir then .v else .u
def midChan (dir : Bool) : Channel := if dir then .u else .v

/-- Leg shifting in this direction. -/
def shiftLeg (dir : Bool) : Leg := if dir then .minus else .plus

/-- Leg switching *from* this direction. -/
def switchLeg (dir : Bool) : Leg := if dir then .toPlus else .toMinus

namespace Deck
variable (d : Deck K) (n : ℕ)

/-! ### Rotor -/

def radix (c : Channel) := c.p ^ (d.slots n)

def block := d.radix n .u * d.radix n .v
def q := d.block n * d.radix n .w

/-- Forward jump, divisible by `u` and ≡1 mod `v` (using channel radices). -/
def jump := (d.radix n .v + 1) ^ d.slots n % d.block n

def rotor : Rotor := ⟨d.q n, d.jump n - 1⟩

theorem radix_eq (c) : d.radix n c = c.p ^ (d.slots n) := rfl

theorem cap_eq (c) : (d.packet n c).cap = d.radix n c := d.packet_cap ..

theorem slots_pos : 0 < d.slots n := by
  rw [slots, d.card]
  exact Nat.mul_pos (by omega) (by omega)

theorem radix_gt (c) : 1 < d.radix n c :=
  (d.radix_eq n c).symm ▸ Nat.one_lt_pow (d.slots_pos n).ne' c.two_le

theorem radix_pos (c) : 0 < d.radix n c := Nat.zero_lt_of_lt (d.radix_gt ..)

theorem block_pos : 0 < d.block n := Nat.mul_pos (d.radix_pos ..) (d.radix_pos ..)

theorem q_pos : 0 < d.q n := Nat.mul_pos (d.block_pos ..) (d.radix_pos ..)

theorem size_q (hn : 1 ≤ n) : (d.q n).size ≤ stretch * (d.T + 1) * n := by
  have h : (d.q n).size ≤ 4 * d.slots n := by
    rw [Nat.size_le, q, block, radix_eq, radix_eq, radix_eq,
        ← mul_pow, ← mul_pow, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (d.slots_pos n).ne'
  apply h.trans
  rw [slots, d.card, mul_right_comm stretch, ← mul_assoc _ 2, ← mul_assoc 4]
  exact Nat.mul_le_mul_right _ (by unfold stretch; omega)

theorem block_dir (b) : d.block n = d.radix n (lowChan b) * d.radix n (midChan b) :=
  match b with
  | false => rfl
  | true => Nat.mul_comm ..

theorem dvd_q (b) : d.radix n (lowChan b) ∣ d.q n := by
  rw [q, d.block_dir n b, mul_assoc]
  exact dvd_mul_right ..

theorem dvd_jump : d.radix n .u ∣ d.jump n := by
  have h : Odd (d.radix n .v) := by rw [radix_eq]; exact Odd.pow ⟨1, rfl⟩
  rw [jump, block, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..), d.radix_eq n .u]
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd (h.add_odd odd_one).two_dvd _)

theorem jump_mod : d.jump n % d.radix n .v = 1 := by
  rw [jump, block, Nat.mod_mod_of_dvd _ (dvd_mul_left ..), Nat.pow_mod,
      Nat.add_mod_left, Nat.mod_eq_of_lt (d.radix_gt ..), one_pow,
      Nat.mod_eq_of_lt (d.radix_gt ..)]

theorem jump_gt : 1 < d.jump n := by
  have h : 0 < d.jump n := lt_of_lt_of_le (show 0 < d.jump n % d.radix n .v by
    rw [jump_mod]; exact Nat.zero_lt_one) (Nat.mod_le ..)
  exact (d.radix_gt n .u).trans_le (Nat.le_of_dvd h (d.dvd_jump n))

theorem jump_eq : (d.rotor n).jump = d.jump n :=
  Nat.sub_add_cancel (d.jump_gt n).le

theorem dvd_hop : d.radix n .v ∣ (d.rotor n).hop := by
  have e := Nat.mod_add_div (d.jump n) (d.radix n .v)
  rw [jump_mod, ← jump_eq, Rotor.jump] at e
  exact ⟨_, show _ from (Nat.add_left_cancel
    (Eq.trans e (Nat.add_comm ..))).symm⟩

theorem rotor_ok : (d.rotor n).OK := by
  refine ⟨Nat.sub_pos_of_lt (d.jump_gt n), ?_⟩
  rw [jump_eq]
  exact (Nat.mod_lt _ (d.block_pos n)).trans_le
    (Nat.le_mul_of_pos_right _ (d.radix_pos n .w))

/-- Positive offset to effect a shift. -/
def offset (b : Bool) :=
  if b then d.q n - (d.rotor n).hop else (d.rotor n).jump

theorem offset_le (b) : d.offset n b ≤ d.q n := by
  rw [offset]; split
  · exact Nat.sub_le ..
  · exact (d.rotor_ok n).lt.le

theorem dvd_offset (b) : d.radix n (lowChan b) ∣ d.offset n b := by
  cases b
  · change d.radix n .u ∣ (d.rotor n).jump
    rw [jump_eq]
    exact d.dvd_jump ..
  · exact Nat.dvd_sub (d.dvd_q ..) (d.dvd_hop ..)

def cross (k : Leg) := k.cross (d.rotor n)

theorem switch_cross (b) : d.cross n (switchLeg b) = (fun _ => false) := by cases b <;> rfl

/-! ### Reading and writing roles -/

def rotate (χ : Chart) (a : ℕ) :=
  if χ.shift then (a + d.offset n χ.dir) % d.q n else a

def unrotate (χ : Chart) (a : ℕ) :=
  if χ.shift then (a + (d.q n - d.offset n χ.dir)) % d.q n else a

theorem rotate_lt (χ) {a} (ha : a < d.q n) : d.rotate n χ a < d.q n := by
  rw [rotate]; split
  · exact Nat.mod_lt _ (d.q_pos n)
  · exact ha

theorem unrotate_rotate (χ) {a} (ha : a < d.q n) :
    d.unrotate n χ (d.rotate n χ a) = a := by
  rw [unrotate, rotate]
  split
  · rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (d.offset_le ..),
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rfl

def digit (b : Bool) (a : ℕ) (c : Channel) :=
  if c = .w then a / d.block n
  else if c = lowChan b then a % d.radix n c
  else a / d.radix n (lowChan b) % d.radix n c

def join (b : Bool) (f : Channel → ℕ) : ℕ :=
  d.radix n (lowChan b) * (d.radix n (midChan b) * f .w + f (midChan b)) + f (lowChan b)

theorem digit_w (b a) : d.digit n b a .w = a / d.block n := rfl

theorem digit_low (b a) :
    d.digit n b a (lowChan b) = a % d.radix n (lowChan b) := by cases b <;> rfl

theorem digit_mid (b a) :
    d.digit n b a (midChan b) = a / d.radix n (lowChan b) % d.radix n (midChan b) := by
  cases b <;> rfl

theorem join_digit (b a) : d.join n b (d.digit n b a) = a := by
  rw [join, digit_w, digit_low, digit_mid, d.block_dir n b,
      ← Nat.div_div_eq_div_mul, Nat.div_add_mod, Nat.div_add_mod]

theorem digit_lt (b) {a} (ha : a < d.q n) (c) : d.digit n b a c < d.radix n c := by
  rw [digit]
  split
  · subst c
    exact Nat.div_lt_of_lt_mul ha
  · split <;> exact Nat.mod_lt _ (d.radix_pos ..)

theorem join_lt (b) {f} (hf : ∀ c, f c < d.radix n c) : d.join n b f < d.q n := by
  have h := pair_lt (hf .w) (hf (midChan b))
  rw [q, mul_comm, d.block_dir n b, mul_comm (d.radix n (lowChan b)), ← mul_assoc]
  exact pair_lt h (hf _)

theorem channels (b c) : c = lowChan b ∨ c = midChan b ∨ c = .w := by
  cases b <;> cases c <;> decide

theorem digit_join (b) {f} (hf : ∀ c, f c < d.radix n c) (c) :
    d.digit n b (d.join n b f) c = f c := by
  rcases channels b c with rfl | rfl | rfl
  · rw [digit_low, join, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf _)]
  · rw [digit_mid, join, pair_div _ (hf _), Nat.mul_add_mod, Nat.mod_eq_of_lt (hf _)]
  · rw [digit_w, d.block_dir n b, ← Nat.div_div_eq_div_mul, join,
        pair_div _ (hf _), pair_div _ (hf _)]

theorem digit_cap (b) {a} (ha : a < d.q n) (c) :
    d.digit n b a c < (d.packet n c).cap :=
  (d.digit_lt n b ha c).trans_le (d.cap_eq n c).symm.le

/-- Data according to a chart. -/
def goods (χ : Chart) (a : ℕ) : Goods K := fun c =>
  (d.packet n c).unpack (d.digit n χ.dir (d.rotate n χ a) c)

/-- Given chart data, recover the role. -/
def role (χ : Chart) (g : Goods K) : ℕ :=
  d.unrotate n χ (d.join n χ.dir fun c => (d.packet n c).pack (g c))

theorem goods_mem (χ) {a} (ha : a < d.q n) (c) :
    (d.packet n c).has (d.goods n χ a c) :=
  (d.packet n c).mem (d.digit_cap n _ (d.rotate_lt n χ ha) _)

theorem role_goods (χ) {a} (ha : a < d.q n) :
    d.role n χ (d.goods n χ a) = a := by
  have he : (fun c => (d.packet n c).pack (d.goods n χ a c)) =
      d.digit n χ.dir (d.rotate n χ a) :=
    funext fun c => (d.packet n c).pack_unpack (d.digit_cap n _ (d.rotate_lt n χ ha) _)
  rw [role, he, join_digit, d.unrotate_rotate n χ ha]

/-! ### Freedom to replace digits -/

/-- Digit of role. -/
def atChart (χ : Chart) (a : ℕ) := d.digit n χ.dir (d.rotate n χ a)

/-- Same digit across two charts; can replace that digit freely. -/
structure Free (k : Leg) (χ ψ : Chart) (c : Channel) : Prop where
  agree : ∀ a, d.atChart n χ a c = d.atChart n ψ a c
  move : ∀ ⦃a r⦄, a < d.q n → r < d.radix n c →
    ∃ a', a' < d.q n ∧ d.cross n k a' = d.cross n k a ∧
      d.atChart n χ a' = (fun t => if t = c then r else d.atChart n χ a t) ∧
      d.atChart n ψ a' = (fun t => if t = c then r else d.atChart n ψ a t)

variable {d n} in
theorem Free.symm {k χ ψ c} (h : d.Free n k χ ψ c) : d.Free n k ψ χ c where
  agree a := (h.agree a).symm
  move _ _ ha hr := by
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := h.move ha hr
    exact ⟨a, h₁, h₂, h₄, h₃⟩

theorem at_unshifted (b) : d.atChart n ⟨b, false⟩ = d.digit n b := rfl

theorem free_outer (b b' c) :
    d.Free n (switchLeg b) ⟨b', false⟩ ⟨b', false⟩ c where
  agree _ := rfl
  move a r ha hr := by
    have hf (t) : (if t = c then r else d.digit n b' a t) < d.radix n t := by
      split
      · subst t; exact hr
      · exact d.digit_lt n b' ha t
    rw [at_unshifted]
    exact ⟨_, d.join_lt n b' hf, by rw [switch_cross],
      funext (d.digit_join n b' hf), funext (d.digit_join n b' hf)⟩

theorem digit_same_mod (b) {x y} (h : x % d.block n = y % d.block n)
    {c} (hc : c ≠ .w) : d.digit n b x c = d.digit n b y c := by
  rw [d.block_dir n b] at h
  rcases (channels b c).imp_right (·.resolve_right hc) with rfl | rfl
  · rw [digit_low, digit_low,
        ← Nat.mod_mod_of_dvd x (dvd_mul_right _ (d.radix n (midChan b))),
        h, Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]
  · rw [digit_mid, digit_mid, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]

theorem free_bridge (b b₁ b₂) :
    d.Free n (switchLeg b) ⟨b₁, false⟩ ⟨b₂, false⟩ .w where
  agree _ := by rw [at_unshifted, at_unshifted, digit_w, digit_w]
  move a r _ hr := by
    let a' := d.block n * r + a % d.block n
    have h : a % d.block n < d.block n := Nat.mod_lt _ (d.block_pos ..)
    have hm : a' % d.block n = a % d.block n := by
      unfold a'; rw [Nat.mul_add_mod, Nat.mod_mod]
    have act (b' c) : d.digit n b' a' c =
        if c = .w then r else d.digit n b' a c := by
      split
      · subst c; exact pair_div _ h
      · exact d.digit_same_mod n b' hm ‹_›
    rw [at_unshifted, at_unshifted]
    exact ⟨a', by rw [q, mul_comm]; exact pair_lt hr h,
      by rw [switch_cross], funext (act b₁), funext (act b₂)⟩

private theorem lt_iff {m z x y : ℕ} (hm : 0 < m) (hz : m ∣ z) (h : x / m = y / m) :
    x < z ↔ y < z := by
  obtain ⟨k, rfl⟩ := hz
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul hm, h, Nat.div_lt_iff_lt_mul hm]

theorem cross_same_div (b) {x y}
    (h : x / d.radix n (lowChan b) = y / d.radix n (lowChan b)) :
    d.cross n (shiftLeg b) x = d.cross n (shiftLeg b) y := by
  cases b
  · have dvd : d.radix n (lowChan false) ∣ (d.rotor n).jump := d.dvd_offset n false
    have hh : x + (d.rotor n).jump < d.q n ↔ y + (d.rotor n).jump < d.q n :=
      lt_iff (d.radix_pos ..) (d.dvd_q n false) (by
        rw [Nat.add_div_of_dvd_left dvd, h, Nat.add_div_of_dvd_left dvd])
    change (d.rotor n).crossesUp x = (d.rotor n).crossesUp y
    rw [Rotor.crossesUp, Rotor.crossesUp, decide_eq_decide]
    exact not_lt.symm.trans ((not_congr hh).trans not_lt)
  · change (d.rotor n).crossesDown x = (d.rotor n).crossesDown y
    rw [Rotor.crossesDown, Rotor.crossesDown, decide_eq_decide]
    exact lt_iff (d.radix_pos ..) (d.dvd_hop n) h

theorem at_low (χ a) :
    d.atChart n χ a (lowChan χ.dir) = a % d.radix n (lowChan χ.dir) := by
  rw [atChart, digit_low, rotate]
  split
  · obtain ⟨k, e⟩ := d.dvd_offset n χ.dir
    rw [Nat.mod_mod_of_dvd _ (d.dvd_q ..), e, Nat.add_mul_mod_self_left]
  · rfl

theorem at_same_div (χ) {x y}
    (h : x / d.radix n (lowChan χ.dir) = y / d.radix n (lowChan χ.dir))
    {c} (hc : c ≠ lowChan χ.dir) : d.atChart n χ x c = d.atChart n χ y c := by
  have h' : d.rotate n χ x / d.radix n (lowChan χ.dir) =
      d.rotate n χ y / d.radix n (lowChan χ.dir) := by
    obtain ⟨k, e⟩ := d.dvd_q n χ.dir
    rw [rotate, rotate]
    split
    · rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
          Nat.add_div_of_dvd_left (d.dvd_offset ..), h,
          Nat.add_div_of_dvd_left (d.dvd_offset ..)]
    · exact h
  rw [atChart, atChart]
  rcases (channels χ.dir c).resolve_left hc with rfl | rfl
  · rw [digit_mid, digit_mid, h']
  · rw [digit_w, digit_w, d.block_dir n χ.dir, ← Nat.div_div_eq_div_mul, h',
        Nat.div_div_eq_div_mul]

theorem free_shift (b s t) :
    d.Free n (shiftLeg b) ⟨b, s⟩ ⟨b, t⟩ (lowChan b) where
  agree a := (d.at_low n ⟨b, s⟩ a).trans (d.at_low n ⟨b, t⟩ a).symm
  move a r ha hr := by
    let m := d.radix n (lowChan b)
    let a' := m * (a / m) + r
    have hi : a' / m = a / m := pair_div _ hr
    have lo : a' % m = r := (Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt hr)
    have act (s c) : d.atChart n ⟨b, s⟩ a' c =
        if c = lowChan b then r else d.atChart n ⟨b, s⟩ a c := by
      split
      · subst c
        exact (d.at_low n ⟨b, s⟩ a').trans lo
      · exact d.at_same_div n _ hi ‹_›
    exact ⟨a', (lt_iff (d.radix_pos ..) (d.dvd_q ..) hi).mpr ha,
      d.cross_same_div n b hi, funext (act s), funext (act t)⟩

/-! ### Lifting an edit of a lane -/

/-- Edit of one lane in one channel. -/
structure Edit (c : Channel) (l : Lane) (f : Row K → Row K) (g h : Goods K) : Prop where
  self : h c l = f (g c l)
  other : ∀ ⦃t m⦄, ¬ (t = c ∧ m = l) → g t m = h t m

/-- Role population. -/
abbrev Pop (k : Leg) (b : Bool) := {a // a < d.q n ∧ d.cross n k a = b}

namespace Free
variable {d n} {k : Leg} {χ ψ : Chart} {c : Channel} {l : Lane} {f : Row K → Row K}

private theorem edit_aux {a a' : ℕ} {v : Packet K}
    (hv : (d.packet n c).has v)
    (he : ∀ m, v m = if m = l then f (d.goods n χ a c m) else d.goods n χ a c m)
    (ha : d.atChart n χ a' = fun t =>
      if t = c then (d.packet n c).pack v else d.atChart n χ a t) :
    Edit c l f (d.goods n χ a) (d.goods n χ a') := by
  have eq : d.goods n χ a' c = v := by
    change (d.packet n c).unpack (d.atChart n χ a' c) = _
    rw [congrFun ha c, ite_eq_left rfl, (d.packet n c).unpack_pack hv]
  constructor
  · rw [eq, he, ite_eq_left rfl]
  · intro t m h
    by_cases ht : t = c
    · subst t
      rw [eq, he, ite_eq_right (fun e => h ⟨rfl, e⟩)]
    · have hh := (congrFun ha t).trans (ite_eq_right ht)
      exact congrFun (congrArg (d.packet n t).unpack hh.symm) m

/-- Realize an edit on both charts by changing role within the population. -/
theorem edit (h : d.Free n k χ ψ c)
    (hf : ∀ ⦃x⦄, (d.row n c l).has x → (d.row n c l).has (f x))
    {a} (ha : a < d.q n) :
    ∃ a', a' < d.q n ∧ d.cross n k a' = d.cross n k a ∧
      Edit c l f (d.goods n χ a) (d.goods n χ a') ∧
      Edit c l f (d.goods n ψ a) (d.goods n ψ a') := by
  let v m := if m = l then f (d.goods n χ a c m) else d.goods n χ a c m
  have hv : (d.packet n c).has v := by
    intro m
    have hm := d.goods_mem n χ ha c m
    unfold v
    split
    · subst m; exact hf hm
    · exact hm
  obtain ⟨a', lt, eq, hχ, hψ⟩ := h.move ha
    (((d.packet n c).lt hv).trans_le (d.cap_eq ..).le)
  refine ⟨a', lt, eq, edit_aux hv (fun _ => rfl) hχ, edit_aux hv (fun m => ?_) hψ⟩
  have e : d.goods n χ a c = d.goods n ψ a c :=
    congrArg (d.packet n c).unpack (h.agree a)
  rw [← e]

/-- Lift an edit permutation to one permutation of the population
working on both charts simultaneously. -/
theorem perm (h : d.Free n k χ ψ c) (hf : (d.row n c l).Perm f) (b) :
    ∃ σ : Equiv.Perm (d.Pop n k b), ∀ a,
      Edit c l f (d.goods n χ a.val) (d.goods n χ (σ a).val) ∧
      Edit c l f (d.goods n ψ a.val) (d.goods n ψ (σ a).val) := by
  choose p hp using show ∀ a : d.Pop n k b, ∃ a' : d.Pop n k b,
      Edit c l f (d.goods n χ a.val) (d.goods n χ a'.val) ∧
      Edit c l f (d.goods n ψ a.val) (d.goods n ψ a'.val) from by
    intro a
    obtain ⟨a', lt, eq, he⟩ := h.edit hf.mem a.property.1
    exact ⟨⟨a', lt, eq.trans a.property.2⟩, he⟩
  have : Finite (d.Pop n k b) :=
    Finite.of_injective (fun i => (⟨_, i.property.1⟩ : Fin (d.q n)))
      (fun _ _ e => Subtype.ext (congrArg Fin.val e))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp ?_), hp⟩
  intro i j e
  apply Subtype.ext
  rw [← d.role_goods n χ i.property.1, ← d.role_goods n χ j.property.1]
  apply congrArg
  funext t m
  by_cases ht : t = c ∧ m = l
  · obtain ⟨rfl, rfl⟩ := ht
    apply hf.inj (d.goods_mem n χ i.property.1 _ _) (d.goods_mem n χ j.property.1 _ _)
    rw [← (hp i).1.self, ← (hp j).1.self, e]
  · rw [(hp i).1.other ht, (hp j).1.other ht, e]

end Free
end Deck
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
