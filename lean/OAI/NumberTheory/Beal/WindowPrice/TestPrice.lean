module

public import OAI.NumberTheory.Beal.WindowPrice.Test

/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

/-- An oracle telling the total price for any test. -/
structure TestPrice (K : Type) [Field K] where
  cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : ℝ

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

/-- Affine expressions in prices. -/
inductive Aff : (TestPrice K → ℝ) → Prop where
  | const (c : ℝ) : Aff (fun _ => c)
  | cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
      Aff (fun b => b.cost t)
  | add {f g} : Aff f → Aff g → Aff (fun b => f b + g b)
  | const_mul (c : ℝ) {f} : Aff f → Aff (fun b => c * f b)

/-- The oracle can be simulated (for affine inequalities) by the specified
family of oracles. -/
structure Transfer (b : TestPrice K) {ι : Sort*} (c : ι → TestPrice K) : Prop where
  le {f g} : Aff f → Aff g → (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b

variable {f g : TestPrice K → ℝ}

theorem Aff.neg (hf : Aff f) : Aff (fun b => -f b) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Aff.mul_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem Aff.sum {ι : Type*} (s : Finset ι) {f : TestPrice K → ι → ℝ}
    (hf : ∀ i ∈ s, Aff (fun b => f b i)) :
    Aff (fun b => ∑ i ∈ s, f b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const (K:=K) 0)
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (by simp)).add (ih fun j hj => hf _ (by simp [hj]))

variable {ι : Sort*} {c : ι → TestPrice K}

theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : ∀ i, f (c i) = g (c i)) : f b = g b :=
  le_antisymm (h.le hf hg fun i => (he i).le) (h.le hg hf fun i => (he i).ge)

theorem Transfer.nonempty (h : Transfer b c) : Nonempty ι := by
  by_contra! hempty
  exact not_le_of_gt zero_lt_one (h.le (.const 1) (.const 0) (by simp))

theorem transfer_of_eq (i : ι) (e : b = c i) : Transfer b c :=
  ⟨fun _ _ h => e.symm ▸ h i⟩

theorem Transfer.trans {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : ∀ i, Transfer (c i) d) : Transfer b d :=
  ⟨fun hf hg e => h.le hf hg fun i => (h' i).le hf hg e⟩

theorem Transfer.reindex {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (g : ι → ι') (he : ∀ i, c i = d (g i)) : Transfer b d :=
  h.trans fun i => transfer_of_eq (g i) (he i)

@[ext] theorem ext (e : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), b.cost t = b'.cost t) : b = b' := by
  cases b; cases b'
  congr
  funext X _ _ A t
  exact e t

/-- Agreement on all windowless tests. -/
def SameTaps (b b' : TestPrice K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
