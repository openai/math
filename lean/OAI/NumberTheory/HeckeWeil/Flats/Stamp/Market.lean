module
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec

/-!
# Requests and supply accounting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

variable {S D : Type} [Fintype D]

/-- Bits assigned to wires with lengths specified by q. -/
@[oom_inline] abbrev Stock {D : Type} (q : D → ℕ) := ∀ i, Bits (q i)

/-- Total width, including any marked edges. -/
def qty (q : D → ℕ) := ∑ i, q i

lemma le_qty (q : D → ℕ) (i) : q i ≤ qty q :=
  Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

lemma qty_zero : qty (0 : D → ℕ) = 0 := by simp [qty]

lemma qty_add (p q : D → ℕ) : qty (p + q) = qty p + qty q := by
  simp [qty, Finset.sum_add_distrib]

lemma qty_sum {I : Type} [Fintype I] (q : I → D → ℕ) :
    qty (∑ i, q i) = ∑ i, qty (q i) := by
  simp only [qty, Finset.sum_apply]
  rw [Finset.sum_comm]

lemma qty_smul (n : ℕ) (q : D → ℕ) : qty (n • q) = n * qty q := by
  simp [qty, Finset.mul_sum]

lemma qty_single (i : D) [DecidableEq D] (n : ℕ) :
    qty (Pi.single i n : D → ℕ) = n := by
  simp [qty, Pi.single_apply]

lemma bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

lemma stock_card (q : D → ℕ) : Fintype.card (Stock q) = 2 ^ qty q := by
  simp [Stock, Fintype.card_pi, qty, Finset.prod_pow_eq_pow_sum]

lemma pins_card (q : D → ℕ) : Fintype.card (Pins q) = 2 ^ (2 * qty q) := by
  rw [mul_comm, qty, Finset.sum_mul]
  simp [Pins, Fintype.card_pi, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]

namespace Request

variable (r : Request S D)

/-- Scale up widths and mark together. -/
def scale (n : ℕ) : Request S D :=
  ⟨r.edge, n • r.width, n * r.mark⟩

lemma mass_scale (n : ℕ) : (r.scale n).mass = n * r.mass := by
  change qty (n • r.width) + _ = n * (qty r.width + _)
  rw [qty_smul, Nat.mul_add]; rfl

lemma qty_le : qty r.width ≤ r.mass := Nat.le_add_right ..

lemma mark_le : r.mark ≤ r.mass := Nat.le_add_left ..

lemma width_le (i) : r.width i ≤ r.mass := (le_qty _ _).trans r.qty_le

lemma card_le : Fintype.card (Pins r.width) ≤ 2 ^ (2 * r.mass) := by
  rw [pins_card]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ r.qty_le)

end Request

namespace Market

variable (M : Market)

instance : Nontrivial M.S := Fintype.one_lt_card_iff_nontrivial.mp M.size

/-- Not a marked edge. -/
def Live (a : M.A) : Prop := 0 < M.cost a

/-- Edge incident at the site. -/
def At (s : M.S) (a : M.A) : Prop := ∃ t, M.edge a t = s

lemma exists_at (s : M.S) : ∃ a, M.Live a ∧ M.At s a := by
  by_contra! h
  obtain ⟨s', ne⟩ := exists_ne s
  exact ne (M.connected (· = s)
    (fun a ha => iff_of_false (fun e => h a ha ⟨_, e⟩) (fun e => h a ha ⟨_, e⟩))
    s s' rfl)

/-- Distinguished site. -/
def root := Classical.ofNonempty (α := M.S)

/-- Some live edge incident at s. -/
def via (s : M.S) := (M.exists_at s).choose

lemma via_live (s) : M.Live (M.via s) := (M.exists_at s).choose_spec.1
lemma via_at (s) : M.At s (M.via s) := (M.exists_at s).choose_spec.2

/-- Supply for a public channel of d bits. -/
def publicLen (d : ℕ) (a : M.A) := if M.Live a then d else 0

lemma public_add (d e) : M.publicLen (d + e) = M.publicLen d + M.publicLen e := by
  ext; simp [publicLen]; split <;> simp

lemma public_sum {I : Type} [Fintype I] (d : I → ℕ) :
    M.publicLen (∑ i, d i) = ∑ i, M.publicLen (d i) := by
  ext a; by_cases h : M.Live a <;> simp [publicLen, h]

lemma public_zero : M.publicLen 0 = 0 := by ext; simp [publicLen]

lemma public_mul (d) : M.publicLen d = d • M.publicLen 1 := by
  ext a; by_cases h : M.Live a <;> simp [publicLen, h]

/-- Total width on marked edges. -/
def markHom : (M.A → ℕ) →+ ℕ where
  toFun q := ∑ a, if M.cost a = 0 then q a else 0
  map_zero' := by simp
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split <;> simp

/-- Supply price at market costs. -/
def charge : (M.A → ℕ) →+ ℝ where
  toFun q := ∑ a, q a * (M.cost a : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

lemma mark_eq (q) : M.markHom q = ∑ a, if M.cost a = 0 then q a else 0 := rfl

lemma mark_public (d) : M.markHom (M.publicLen d) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  split
  · simp [publicLen, Live, *]
  · rfl

lemma charge_eq (q) : M.charge q = ∑ a, q a * (M.cost a : ℝ) := rfl

lemma costs_nn (a) : 0 ≤ (M.cost a : ℝ) := by exact_mod_cast M.nn a

lemma charge_nn (q) : 0 ≤ M.charge q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (M.costs_nn _)

lemma charge_single [DecidableEq M.A] (a : M.A) (d) :
    M.charge (Pi.single a d) = d * (M.cost a : ℝ) := by
  simp [charge_eq, Pi.single_apply]

lemma mark_single [DecidableEq M.A] (a : M.A) (d) :
    M.markHom (Pi.single a d) = if M.cost a = 0 then d else 0 := by
  rw [mark_eq, Fintype.sum_eq_single a]
  · simp
  · intro b ne; simp [ne]

/-- Price of broadcasting d bits. -/
lemma charge_public (d) :
    M.charge (M.publicLen d) = d * M.charge (M.publicLen 1) := by
  rw [M.public_mul d, map_nsmul, nsmul_eq_mul]

/-- Structural bound on stock and charge overhead per public bit. -/
def overhead : ℕ := max (qty (M.publicLen 1)) ⌈M.charge (M.publicLen 1)⌉₊

lemma public_charge (d) : M.charge (M.publicLen d) ≤ d * (M.overhead : ℝ) := by
  rw [charge_public]
  gcongr
  exact (Nat.le_ceil _).trans (by unfold overhead; gcongr; exact le_max_right ..)

lemma public_qty (d) : qty (M.publicLen d) ≤ d * M.overhead := by
  rw [M.public_mul d, qty_smul]
  exact Nat.mul_le_mul_left _ (le_max_left ..)

end Market

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
