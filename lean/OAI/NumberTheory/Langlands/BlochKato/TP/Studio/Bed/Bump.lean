module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

/-!
# Bed with one-axis margin

The inertia law for a modification will change by adding a margin (rug)
on one axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

variable {P S B : Type} [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]

variable (t : Bed P S B) (x : ℕ) (r : B)

/-- Adds a rug margin of `r` on axis `x`. -/
def bump : Bed P S B :=
  { t with rug := fun i => t.rug i + if i = x then r else 0 }

@[simp] theorem bump_pole : (t.bump x r).pole = t.pole := rfl
@[simp] theorem bump_mass : (t.bump x r).mass = t.mass := rfl
@[simp] theorem bump_b : (t.bump x r).b = t.b := rfl
@[simp] theorem bump_ask : (t.bump x r).ask = t.ask := rfl

theorem bump_rug (i : ℕ) :
    (t.bump x r).rug i = t.rug i + if i = x then r else 0 := rfl

theorem bump_due (σ : Bills B) (i : ℕ) :
    (t.bump x r).due σ i = t.due σ i + if i = x then r else 0 :=
  add_right_comm _ _ _

@[simp] theorem bump_zero : t.bump x 0 = t := by
  simp [bump]

theorem bump_add (s : B) : t.bump x (r + s) = (t.bump x r).bump x s := by
  unfold bump
  congr 1
  funext i
  by_cases hi : i = x <;> simp [hi, add_assoc]

variable [PartialOrder S] [Turn S]

@[simp] theorem bump_shift : (t.bump x r).shift = t.shift := rfl
@[simp] theorem bump_w : (t.bump x r).w = t.w := rfl

variable [Lattice B]

omit [PartialOrder S] [Turn S] in
@[simp] theorem bump_pays : (t.bump x r).Pays = t.Pays := rfl

variable [IsOrderedAddMonoid B] {t x r} {U : Set ℕ} {d : Twist P S}

omit [Turn S] in
theorem OK.bump [Lattice P] (h : t.OK) (x : ℕ) (hr : 0 ≤ r) : (t.bump x r).OK where
  pole_mono := h.pole_mono
  mass_mono := h.mass_mono
  rug_nonneg i := add_nonneg (h.rug_nonneg i) (by split <;> simp [hr])
  calm := (h.calm.insert x).subset (by
    intro i hi
    change ¬ (t.bump x r).rug i ≤ t.b i at hi
    by_cases hix : i = x
    · exact Or.inl hix
    · simp only [bump_rug, ite_eq_right hix, add_zero] at hi
      exact Or.inr hi)
  free := h.free
  cover := h.cover
  fresh := h.fresh

theorem Cold.of_bump (h : (t.bump x r).Cold U d) (hr : 0 ≤ r) : t.Cold U d := by
  obtain ⟨σ, hp, h⟩ := h
  refine ⟨σ, hp, fun i hi => (h i hi).trans ?_⟩
  rw [bump_due]
  exact neg_le_neg (le_add_of_nonneg_right (by split <;> simp [hr]))

theorem Hot.of_bump (h : (t.bump x r).Hot U d) (hr : 0 ≤ r) : t.Hot U d := by
  obtain ⟨σ, hp, h⟩ := h
  refine ⟨σ, hp, fun i hi => le_trans ?_ (h i hi)⟩
  rw [bump_due]
  exact le_add_of_nonneg_right (by split <;> simp [hr])

theorem Cold.mark_of_bump (h : (t.bump x r).Cold U d) {p : P} (hp : t.pole p ≤ r) :
    t.Cold U (d + mark x p) := by
  obtain ⟨σ, hs, h⟩ := h
  rw [bump_pays] at hs
  refine ⟨σ, by simpa using hs, fun i hi => ?_⟩
  have hh := h i hi
  rw [bump_w, bump_due, neg_add] at hh
  rw [w_add, shift_mark]
  by_cases he : i = x
  · subst i
    simp only [ite_true] at hh
    calc _ ≤ t.w d x + r := add_le_add le_rfl (by simpa using hp)
         _ ≤ _ := le_sub_iff_add_le.mp (by simpa [sub_eq_add_neg] using hh)
  · simpa [he, Ne.symm he] using hh

theorem Hot.mark_of_bump (h : (t.bump x r).Hot U d) {p : P} (hp : t.pole p ≤ r) :
    t.Hot U (d - mark x p) := by
  obtain ⟨σ, hs, h⟩ := h
  rw [bump_pays] at hs
  refine ⟨σ, by simpa using hs, fun i hi => ?_⟩
  have hh := h i hi
  rw [bump_w, bump_due] at hh
  rw [w_sub, shift_mark, le_sub_iff_add_le]
  exact (add_le_add le_rfl (by by_cases he : i = x <;> simp [he, hp])).trans hh

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed

