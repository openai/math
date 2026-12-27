module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGBasic
public import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
/-!
# A bigraded vector space

An implementation building block for the PathMark class calculus.
Concrete grading: commuting orthogonal projections, finite support.
-/

abbrev Grid := ℤ × ℤ

/-- A bigraded rational vector space with direct access to projections. -/
structure Band where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module ℚ carrier]
  part : Grid → carrier →+ carrier
  part_part : ∀ i j x, part i (part j x) = if i = j then part j x else 0
  fin : ∀ x, (Function.support (fun i => part i x)).Finite
  detect : ∀ {x y}, (∀ i, part i x = part i y) → x = y

namespace Band

instance : CoeSort Band Type := ⟨carrier⟩

attribute [instance] add module

variable (B : Band)

def Pure (d : Grid) (x : B) : Prop := B.part d x = x

@[simp] lemma pure_part (d x) : B.Pure d (B.part d x) := by simp [Pure, part_part]

@[simp] lemma pure_zero (d) : B.Pure d 0 := map_zero _

lemma sum_part (x : B) (s : Finset Grid) (h : ∀ d, B.part d x ≠ 0 → d ∈ s) :
    ∑ d ∈ s, B.part d x = x := by
  apply B.detect
  intro i
  simp [part_part]
  exact fun hi => not_ne_iff.mp fun hn => hi (h i hn.symm)

variable {B} {d : Grid} {x y : B}

lemma Pure.add (h : B.Pure d x) (k : B.Pure d y) : B.Pure d (x+y) := by
  unfold Pure
  rw [map_add,h,k]

lemma Pure.neg (h : B.Pure d x) : B.Pure d (-x) := by
  unfold Pure
  rw [map_neg,h]

lemma Pure.sub (h : B.Pure d x) (k : B.Pure d y) : B.Pure d (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Pure.smul (h : B.Pure d x) (r : ℚ) : B.Pure d (r • x) := by
  unfold Pure
  rw [map_rat_smul,h]

lemma Pure.part (h : B.Pure d x) (c : Grid) :
    B.part c x = if c = d then x else 0 := by
  simpa only [show B.part d x = x from h] using B.part_part c d x

@[elab_as_elim]
lemma induction (x : B) {motive : B → Prop}
    (pure : ∀ d x, B.Pure d x → motive x)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← B.sum_part x (B.fin x).toFinset
    (fun d hd => (B.fin x).mem_toFinset.mpr hd)]
  exact Finset.sum_induction _ motive (fun _ _ => add _ _) (pure 0 0 (B.pure_zero _))
    (fun i _ => pure _ _ (B.pure_part i x))

end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
