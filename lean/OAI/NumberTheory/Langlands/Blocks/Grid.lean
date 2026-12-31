module

public import OAI.NumberTheory.Langlands.Blocks.DoubleCoset

/-!
# Two-by-two double cosets

The binary specialization of `Blocks.Wire`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open MGL

/-- Two-by-two grid of subblock sizes, with given row and column sums. -/
@[ext]
structure Grid (a b c d : ℕ) where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  ab : A + B = a
  cd : C + D = b
  ac : A + C = c
  bd : B + D = d

namespace Grid

variable {n a b c d : ℕ} (g : Grid a b c d) (h : a + b = n) (h' : c + d = n)

local notation "s" => bin a b h
local notation "t" => bin c d h'

/-- Conversion to the general wire. -/
abbrev wire : (s).Wire (t) where
  num := @Bool.rec (fun _ => Bool → ℕ)
    (@Bool.rec (fun _ => ℕ) g.A g.B)
    (@Bool.rec (fun _ => ℕ) g.C g.D)
  row_sum i := by rw [Fintype.sum_bool, add_comm]; cases i; exact g.ab; exact g.cd
  col_sum j := by rw [Fintype.sum_bool, add_comm]; cases j; exact g.ac; exact g.bd

/-- Conversion from the general wire. -/
abbrev ofWire (w : (s).Wire (t)) : Grid a b c d where
  A := w.num false false
  B := w.num false true
  C := w.num true false
  D := w.num true true
  ab := by rw [add_comm]; simpa only [Fintype.sum_bool] using w.row_sum false
  cd := by rw [add_comm]; simpa only [Fintype.sum_bool] using w.row_sum true
  ac := by rw [add_comm]; simpa only [Fintype.sum_bool] using w.col_sum false
  bd := by rw [add_comm]; simpa only [Fintype.sum_bool] using w.col_sum true

@[simp]
lemma ofWire_wire : ofWire h h' (g.wire h h') = g := rfl

@[simp]
lemma wire_ofWire (w : (s).Wire (t)) : (ofWire h h' w).wire h h' = w := by
  ext i j
  cases i <;> cases j <;> rfl

lemma wire_injective : Function.Injective (fun g => wire g h h') :=
  Function.LeftInverse.injective (g := ofWire h h') (fun _ => rfl)

include g in
lemma balance : a + b = c + d := by
  have := g.ab; have := g.cd; have := g.ac; have := g.bd; omega

instance : Finite (Grid a b c d) := by
  cases isEmpty_or_nonempty (Grid a b c d) with
  | inl _ => infer_instance
  | inr h =>
    obtain ⟨g₀⟩ := h
    exact Finite.of_injective _ (wire_injective rfl g₀.balance.symm)

noncomputable instance : Fintype (Grid a b c d) := Fintype.ofFinite _

/-- The standard permutation sending column subblocks ACBD to row subblocks ABCD. -/
def perm : Equiv.Perm (Fin n) := (g.wire h h').perm

private lemma coord_bin {m : ℕ} (z : Blocks m Bool)
    (e : z.size false + z.size true = m) :
    (∀ x : Fin (z.size false), (bin _ _ e).coord false x = z.coord false x) ∧
      (∀ x : Fin (z.size true), (bin _ _ e).coord true x = z.coord true x) := by
  constructor <;> intro x <;> apply Fin.ext <;>
    simp [val_coord, offset]

@[simp]
lemma perm_A (x : Fin g.A) :
    g.perm h h' ((t).coord false ((bin _ _ g.ac).coord false x)) =
      (s).coord false ((bin _ _ g.ab).coord false x) := by
  rw [(coord_bin ((g.wire h h').col false) g.ac).1 x]
  exact (g.wire h h').perm_coord false false x

@[simp]
lemma inv_perm_A (x : Fin g.A) :
    (g.perm h h')⁻¹ ((s).coord false ((bin _ _ g.ab).coord false x)) =
      (t).coord false ((bin _ _ g.ac).coord false x) := by
  rw [← g.perm_A h h']
  exact Equiv.symm_apply_apply _ _

@[simp]
lemma perm_B (x : Fin g.B) :
    g.perm h h' ((t).coord true ((bin _ _ g.bd).coord false x)) =
      (s).coord false ((bin _ _ g.ab).coord true x) := by
  rw [(coord_bin ((g.wire h h').col true) g.bd).1 x]
  exact (g.wire h h').perm_coord false true x

@[simp]
lemma inv_perm_B (x : Fin g.B) :
    (g.perm h h')⁻¹ ((s).coord false ((bin _ _ g.ab).coord true x)) =
      (t).coord true ((bin _ _ g.bd).coord false x) := by
  rw [← g.perm_B h h']
  exact Equiv.symm_apply_apply _ _

@[simp]
lemma perm_C (x : Fin g.C) :
    g.perm h h' ((t).coord false ((bin _ _ g.ac).coord true x)) =
      (s).coord true ((bin _ _ g.cd).coord false x) := by
  rw [(coord_bin ((g.wire h h').col false) g.ac).2 x]
  exact (g.wire h h').perm_coord true false x

@[simp]
lemma inv_perm_C (x : Fin g.C) :
    (g.perm h h')⁻¹ ((s).coord true ((bin _ _ g.cd).coord false x)) =
      (t).coord false ((bin _ _ g.ac).coord true x) := by
  rw [← g.perm_C h h']
  exact Equiv.symm_apply_apply _ _

@[simp]
lemma perm_D (x : Fin g.D) :
    g.perm h h' ((t).coord true ((bin _ _ g.bd).coord true x)) =
      (s).coord true ((bin _ _ g.cd).coord true x) := by
  rw [(coord_bin ((g.wire h h').col true) g.bd).2 x]
  exact (g.wire h h').perm_coord true true x

@[simp]
lemma inv_perm_D (x : Fin g.D) :
    (g.perm h h')⁻¹ ((s).coord true ((bin _ _ g.cd).coord true x)) =
      (t).coord true ((bin _ _ g.bd).coord true x) := by
  rw [← g.perm_D h h']
  exact Equiv.symm_apply_apply _ _

/-- The grid's double coset. -/
def cell (R : Type) [CommRing R] : Set (MGL n R) :=
  (g.wire h h').cell R

lemma mem_cell {R : Type} [CommRing R] {x : MGL n R} :
    x ∈ g.cell h h' R ↔
      ∃ y ∈ (s).parabolic R, ∃ z ∈ (t).parabolic R, x = y * weyl R (g.perm h h') * z := .rfl

lemma unique_of_mem_cell {R : Type} [CommRing R] [Nontrivial R] {g k : Grid a b c d}
    {x : MGL n R} (hg : x ∈ g.cell h h' R) (hk : x ∈ k.cell h h' R) : g = k :=
  wire_injective _ _ (Wire.unique_of_mem_cell hg hk)

lemma existsUnique_mem_cell {K : Type} [Field K] (x : MGL n K) :
    ∃! g : Grid a b c d, x ∈ g.cell h h' K := by
  obtain ⟨w,hw,-⟩ := Blocks.existsUnique_mem_cell (s) (t) x
  have hx : x ∈ (ofWire h h' w).cell h h' K := by rwa [cell,wire_ofWire]
  exact ⟨_, hx, fun _ h' => unique_of_mem_cell _ _ h' hx⟩

end Grid

end OAI.NumberTheory.Langlands.Blocks
