module

public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic

/-!
# Factoring the two-pencil matrix

For mixed width on a pair of marks (Paper 2, fc:ht:two-pencils), factor
the matrix through a finite list, separating the two sets of coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open Division (Arrow sqS sqT comp castArrow)

/-- Pair of unary marks. -/
abbrev Two := Unit ⊕ Unit

/-- The auxiliary row with norm squared two. -/
def auxRow : Unit → GaussRat := fun _ => 1 + GaussRat.I

/-- Unary width four, in a convenient form. -/
@[instance_reducible] def four : Width Unit := 0 + twice auxRow

/-- The row for plus (false) or minus (true). -/
def signed (neg : Bool) : Two → GaussRat :=
  Sum.elim 1 (if neg then -1 else 1)

/-- Split base. -/
abbrev base : Width Two := (0 : Width Unit).sum 0

/-- Positive mixed width. -/
@[instance_reducible] def mixed (neg : Bool) : Width Two := base + twice (signed neg)

/-- The negative mixed width, which gives the kernel. -/
def costWidth (neg : Bool) : Width Two := -twice (signed neg)

theorem base_zero : base = 0 := Width.sum_zero_zero

theorem four_diag : four = Width.diag (fun _ => 4) := by
  have h : star GaussRat.I = -GaussRat.I := by ext <;> simp
  apply Width.ext
  rintro ⟨⟩ ⟨⟩
  simp [four, twice, auxRow, Width.diag_val, Rat.smul_def, h]
  linear_combination -2 * GaussRat.I_mul_I

theorem mixed_flip (neg : Bool) :
    mixed neg + twice (signed (!neg)) = four.sum four := by
  rw [four_diag, mixed, base_zero, zero_add]
  apply Width.ext
  cases neg <;> rintro (_ | _) (_ | _) <;>
    norm_num [twice, signed, Width.diag_val, Rat.smul_def]

variable [Division]

/-- Epimorphism to the middle line. -/
def onto (neg : Bool) : Bool → Arrow base (mixed neg)
  | false => -sqT _ _
  | true => sqS _ _

/-- Monomorphism from the middle line. -/
def into (neg : Bool) : Bool → Arrow (mixed neg) (four.sum four)
  | false => castArrow rfl (mixed_flip neg) (sqS _ _)
  | true => castArrow rfl (mixed_flip neg) (sqT _ _)

/-- The two-pencil matrix of split arrows. -/
def matrix (neg i j : Bool) : Arrow base (four.sum four) :=
  comp (onto neg j) (into neg i)

/-- Redundant coordinates in the factorization to ensure separated factors have
full column / row rank themselves, and are strict. -/
def inj : Bool → Arrow 0 four
  | false => sqS _ _
  | true => sqT _ _

def surj : Bool → Arrow 0 four
  | false => -sqT _ _
  | true => sqS _ _

/-- Data for degrees and ranks in the two-pencil method. -/
structure Test (neg : Bool) where
  N : Type
  [fin : Fintype N]
  f : N → Bool → Arrow 0 four
  g : Bool → N → Arrow 0 four
  factor : ∀ i j, ∑ k, Division.box (f k j) (g i k) = matrix neg i j
  rows : ∀ i d, ∃ k, ∀ j, f k j = if i = j then inj d else 0
  cols : ∀ i d, ∃ k, ∀ j, g j k = if i = j then surj d else 0

attribute [instance] Test.fin

end OAI.NumberTheory.Langlands.ED.Mix

end
end

namespace OAI.NumberTheory.Langlands.ED.Mix

open Division (Arrow)

variable [Division] [Division.Laws]

private theorem decompose (a : Arrow base (four.sum four)) :
    ∃ (N : Type) (_ : Fintype N) (f g : N → Arrow 0 four),
      ∑ k, Division.box (f k) (g k) = a := by
  induction a using Division.box_induction with
  | box x y => exact ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp⟩
  | add _ _ h h' =>
    obtain ⟨N,_,f,g,rfl⟩ := h
    obtain ⟨N',_,f',g',rfl⟩ := h'
    exact ⟨N ⊕ N', inferInstance, Sum.elim f f', Sum.elim g g',
      by simp [Fintype.sum_sum_type]⟩

public theorem exists_test (neg : Bool) : Nonempty (Test neg) := by
  have zl (a : Arrow 0 four) : Division.box (0 : Arrow 0 four) a = 0 :=
    add_left_cancel ((Division.add_box (0 : Arrow 0 four) 0 a).symm.trans (by simp))
  have zr (a : Arrow 0 four) : Division.box a (0 : Arrow 0 four) = 0 :=
    add_left_cancel ((Division.box_add a (0 : Arrow 0 four) 0).symm.trans (by simp))
  choose N inst f g e using fun i j => decompose (matrix neg i j)
  let N' := (Σ i, Σ j, N i j) ⊕ ((Bool × Bool) ⊕ (Bool × Bool))
  let f' (j : Bool) : N' → Arrow 0 four :=
    Sum.elim
      (fun k => if k.2.1 = j then f _ _ k.2.2 else 0)
      (Sum.elim (fun x => if x.1 = j then inj x.2 else 0) 0)
  let g' (i : Bool) : N' → Arrow 0 four :=
    Sum.elim
      (fun k => if k.1 = i then g _ _ k.2.2 else 0)
      (Sum.elim 0 (fun x => if x.1 = i then surj x.2 else 0))
  refine ⟨{
    N := N'
    f := fun k j => f' j k
    g := g'
    factor := fun i j => ?_
    rows := fun i d => ⟨.inr (.inl (i,d)), fun _ => rfl⟩
    cols := fun i d => ⟨.inr (.inr (i,d)), fun _ => rfl⟩
  }⟩
  simp only [N', f', g', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zr, zl, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simpa using e i j
    · intro j' _ h
      simp [h,zl]
    · simp
  · intro i' _ h
    simp [h,zr]
  · simp

end OAI.NumberTheory.Langlands.ED.Mix
