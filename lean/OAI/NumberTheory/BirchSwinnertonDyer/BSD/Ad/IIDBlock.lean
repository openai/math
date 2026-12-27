module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Currency
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-!
# Internal replica blocks

For `p : Place`, `p.Copy i` indexes the many copies in one classical register
at thermal index i; the slot `p.reg X` consists of words indexed by those
copies with letters in X.

We index by binary strings plus a residual index. The number of binary
columns tends to infinity, allowing twin-column swaps in the IID argument.
Clients needn't use this structure. It depends only on `p.lam i`, not
anything else such as an embedding packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Filter Topology

namespace Block

def columns (lam : ℝ) : ℕ := Nat.log 2 ⌊lam⁻¹⌋₊
def rows (lam : ℝ) : ℕ := max 1 ⌈1 / (lam^2 * (2:ℝ)^columns lam)⌉₊

def Copy (lam : ℝ) : Type := (Fin (columns lam) → Bool) × Fin (rows lam)

variable {lam : ℝ}

instance : NeZero (rows lam) := ⟨(show 0 < rows lam from Nat.lt_of_succ_le (le_max_left ..)).ne'⟩
instance : Nonempty (Copy lam) := by unfold Copy; infer_instance
instance : Fintype (Copy lam) := by unfold Copy; infer_instance
instance : DecidableEq (Copy lam) := by unfold Copy; infer_instance

theorem card_copy (lam : ℝ) :
    Fintype.card (Copy lam) = 2 ^ columns lam * rows lam := by
  change Fintype.card ((Fin (columns lam) → Bool) × Fin (rows lam)) = _
  simp

theorem rows_eq (hl : 0 < lam) :
    rows lam = ⌈1 / (lam^2 * (2:ℝ)^columns lam)⌉₊ :=
  max_eq_right (show 0 < _ by positivity)

theorem card_copy_low (hl : 0 < lam) :
    1 ≤ lam^2 * Fintype.card (Copy lam) := by
  rw [card_copy, rows_eq hl]
  push_cast
  rw [← mul_assoc]
  exact (div_le_iff₀' (by positivity)).mp (Nat.le_ceil _)

theorem card_copy_high (hl : 0 < lam) (hs : lam ≤ 1) :
    lam^2 * Fintype.card (Copy lam) ≤ 1 + lam := by
  have hf : 1 ≤ ⌊lam⁻¹⌋₊ := Nat.le_floor (by simpa using (one_le_inv₀ hl).mpr hs)
  have hc : (2:ℝ)^columns lam ≤ lam⁻¹ :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hf))
      (Nat.floor_le (inv_nonneg.mpr hl.le))
  rw [card_copy, rows_eq hl]
  push_cast
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le
    (by positivity))
  rw [mul_add, mul_one, mul_one_div_cancel (by positivity)]
  gcongr
  calc
    _ ≤ lam^2 * lam⁻¹ := by gcongr
    _ = lam := by field_simp

theorem card_copy_exact (n : ℕ) :
    Fintype.card (Copy ((2:ℝ)^n)⁻¹) = (2 ^ n)^2 := by
  let a := (2:ℝ)^n
  have ha : 0 < a := by positivity
  have he : a = ↑((2:ℕ)^n) := by simp [a]
  have hc : columns a⁻¹ = n := by
    rw [columns, inv_inv, he, Nat.floor_natCast, Nat.log_pow (by decide)]
  have hd : 1 / ((a⁻¹)^2 * a) = a := by field_simp
  rw [card_copy, rows_eq (inv_pos.mpr ha), hc, hd, he, Nat.ceil_natCast, sq]

end Block

namespace Place

variable (p : Place)

abbrev Copy (i : ℕ) : Type := Block.Copy (p.lam i)

theorem tendsto_scale_card_copy :
    Tendsto (fun i => p.lam i ^ 2 * Fintype.card (p.Copy i)) p.u (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (1:ℝ)) (h := fun i => 1 + p.lam i) tendsto_const_nhds
    (by simpa using p.tendsto.const_add 1)
    (Eventually.of_forall fun i => Block.card_copy_low (p.pos i))
    ((p.tendsto.eventually_le_const zero_lt_one).mono fun i hi =>
      Block.card_copy_high (p.pos i) hi)

theorem tendsto_columns :
    Tendsto (fun i => Block.columns (p.lam i)) p.u atTop := by
  have t : Tendsto (fun i => (p.lam i)⁻¹) p.u atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨p.tendsto,Eventually.of_forall p.pos⟩)
  exact tendsto_atTop.2 fun n => (t.eventually_ge_atTop ↑((2:ℕ)^n)).mono
    fun i hi => Nat.le_log_of_pow_le (by decide) (Nat.le_floor hi)

theorem tendsto_card_copy : Tendsto (fun i => Fintype.card (p.Copy i)) p.u atTop :=
  tendsto_atTop_mono (g := fun i => Fintype.card (p.Copy i))
    (f := fun i => Block.columns (p.lam i)) (fun i => by
      change Block.columns _ ≤ _
      rw [Block.card_copy]
      exact le_trans (Nat.lt_two_pow_self.le) (Nat.le_mul_of_pos_right _ (NeZero.pos _)))
    p.tendsto_columns

end Place

namespace Block

variable (lam : ℕ → ℝ)

/-- Register of copied letters. At each thermal index, the register's
installed finite type is independent of any choice of `Fintype X`. -/
def reg (X : Type) [Finite X] : Slot where
  atIdx i := Copy (lam i) → X
  finite _ := Fintype.ofFinite _

variable {X Y : Type} [Finite X] [Finite Y]

instance [Nonempty X] : Live (reg lam X) where
  nonempty _ := inferInstanceAs (Nonempty (_ → X))

instance [Subsingleton X] (i : ℕ) : Subsingleton (reg lam X i) :=
  inferInstanceAs (Subsingleton (_ → X))

theorem card_reg (X : Type) [Finite X] (i : ℕ) :
    (reg lam X).card i = Nat.card X ^ Fintype.card (Copy (lam i)) := by
  rw [Shape.card, ← Nat.card_eq_fintype_card]
  exact (Nat.card_fun).trans (congrArg (_ ^ ·) Nat.card_eq_fintype_card)

@[to_additive]
theorem prod_reg {M : Type*} [CommMonoid M] {X : Type} [Fintype X]
    (i : ℕ) (f : reg lam X i → M) :
    ∏ x, f x = ∏ x : Copy (lam i) → X, f x :=
  Fintype.prod_equiv (ι := reg lam X i) (κ := Copy (lam i) → X)
    (Equiv.refl _) f _ fun _ => rfl

theorem reg_ext {i : ℕ} {x y : reg lam X i} (h : ∀ j, x j = y j) : x = y := funext h

/-- Letterwise relabeling. -/
def letters (e : X ≃ Y) : Reindex (reg lam X) (reg lam Y) :=
  fun _ => Equiv.piCongrRight (fun _ => e)

@[simp] theorem letters_apply (e : X ≃ Y) (i : ℕ) (x : reg lam X i) (j) :
    letters lam e i x j = e (x j) := rfl

theorem letters_symm (e : X ≃ Y) :
    (letters lam e).symm = letters lam e.symm := rfl

@[simp] theorem letters_apply_symm (e : X ≃ Y) (i : ℕ) (y) (j) :
    (letters lam e i).symm y j = e.symm (y j) := rfl

variable (X Y) in
/-- Combine two registers into a register on pairs. -/
def join : Reindex (reg lam X * reg lam Y) (reg lam (X × Y)) :=
  fun _ => (Equiv.arrowProdEquivProdArrow _ (fun _ => X) (fun _ => Y)).symm

@[simp] theorem join_apply (i : ℕ) (x : (reg lam X * reg lam Y) i) (j) :
    join lam X Y i x j = (x.1 j,x.2 j) := rfl

theorem join_apply_symm (i : ℕ) (z : reg lam (X × Y) i) :
    (join lam X Y i).symm z = (fun j => (z j).1, fun j => (z j).2) := rfl

@[simp] theorem join_symm_fst (i : ℕ) (z : reg lam (X × Y) i) (j) :
    ((join lam X Y i).symm z).1 j = (z j).1 := rfl

@[simp] theorem join_symm_snd (i : ℕ) (z : reg lam (X × Y) i) (j) :
    ((join lam X Y i).symm z).2 j = (z j).2 := rfl

variable (X) in
/-- Permute copies in parallel — covariant on positions. -/
def move (r : ∀ i, Equiv.Perm (Copy (lam i))) :
    Reindex (reg lam X) (reg lam X) :=
  fun i => Equiv.arrowCongr (r i) (.refl _)

@[simp] theorem move_apply (r) (i : ℕ) (x : reg lam X i) (j) :
    move lam X r i x j = x ((r i).symm j) := rfl

@[simp] theorem move_apply_symm (r) (i : ℕ) (x : reg lam X i) (j) :
    (move lam X r i).symm x j = x (r i j) := rfl

end Block

namespace Place

variable (p : Place)

/-- The block register at a place. See `Block.reg`.

For clients working directly with slots and matrix families:

* `p.reg X i` is definitionally the word type `p.Copy i → X`. You can
  write terms of this function type directly (and use `funext`). But
  since `p.reg` (actually `Block.reg`) is semireducible, in some contexts
  you need explicit type or slot annotations.
* It carries the slot's installed choice of `Fintype` (not definitionally
  based on any choice on `X`). With `[Fintype X]`, to rewrite a sum over
  `p.reg X i` as a sum over the concrete word type with its natural
  `Fintype`, use `Block.sum_reg`.

`Block.letters`, `Block.join`, `Block.move` provide the main reindexings,
based on `p.lam`.
-/
abbrev reg (X : Type) [Finite X] := Block.reg p.lam X

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
