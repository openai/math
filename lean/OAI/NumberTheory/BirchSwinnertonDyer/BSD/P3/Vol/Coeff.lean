module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Coefficient bounds and composition
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

namespace EWeight

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  {X Y Z : ∀ i, C i} {u w w' : ι → ℝ}
  {F : ∀ i, Series (X i) (Y i)}

/-- Coefficient estimates need not adjoin their degrees to the parameter. -/
lemma coeffs (hf : EWeight u w F) (c : ℝ) :
    Weight (fun i : ι × ℕ => u i.1)
      (fun i => w i.1 - c * i.2) (fun i => F i.1 i.2) := by
  refine (Weight.absorb (hf (c+1)) zero_lt_one).of_le fun i => ?_
  rw [Nat.abs_cast]
  apply le_of_eq; ring

lemma coeff (hf : EWeight u w F) (c : ℝ) (n : ι → ℕ) :
    Weight u (fun i => w i - c * n i) (fun i => F i (n i)) :=
  (hf.coeffs c).reindex (fun i => (i,n i))

lemma coeff' (hf : EWeight u w F) (n : ι → ℕ) :
    Weight u w (fun i => F i (n i)) := by
  simpa using hf.coeff 0 n

lemma comp {G : ∀ i, Series (Y i) (Z i)}
    (hf : EWeight u w F) (hg : EWeight u w' G) :
    EWeight u (fun i => w i + w' i) (fun i => F i ≫ G i) := by
  intro c
  simp only [Formal.comp_apply]
  refine ScaledWeight.finset_sum _ ?_ ?_
  · simp
    growth_bound
  · let r := fun p : Σ i : ι × ℕ, (Finset.antidiagonal i.2 : Type) => p.1.1
    refine ((((hf.reindex r).coeff c (fun p => p.2.val.1)).comp
      ((hg.reindex r).coeff c (fun p => p.2.val.2))).mono ?_).of_le ?_
    · dsimp [r]; growth_bound
    · intro p
      have h := Finset.mem_antidiagonal.mp p.2.property
      dsimp [r]
      rw [sub_add_sub_comm, ← mul_add, ← Nat.cast_add, h]

variable {J : ι → Type*} {G : ∀ i, J i → Series (X i) (Y i)}

lemma finset_sum (s : ∀ i, Finset (J i))
    (hs : Moderate u (fun i => (s i).card))
    (hg : EWeight (fun x : Σ i, (s i : Type _) => u x.1)
      (fun x => w x.1) (fun x => G x.1 x.2)) :
    EWeight u w (fun i => ∑ j ∈ s i, G i j) := by
  intro c
  simp only [Formal.sum_apply]
  refine ScaledWeight.finset_sum _ (by growth_bound) ?_
  exact (hg c).reindex (fun x : Σ i : ι × ℕ, (s i.1 : Type _) => (⟨x.1.1, x.2⟩, x.1.2))

lemma sum [∀ i, Fintype (J i)] (hs : Moderate u (fun i => Fintype.card (J i)))
    (hg : EWeight (fun x : Sigma J => u x.1) (fun x => w x.1) (fun x => G x.1 x.2)) :
    EWeight u w (fun i => ∑ j, G i j) :=
  finset_sum _ hs
    (hg.reindex (fun x : Σ i, ↥(Finset.univ : Finset (J i)) => ⟨x.1,x.2⟩))

end EWeight

namespace IsEntire

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y Z : C} {f : Series X Y}

lemma coeffs (hf : IsEntire f) (c : ℝ) :
    Weight (fun _ => 0) (fun n : ℕ => -(c * n)) (fun n => f n) := by
  simpa using (hf.eWeight (fun _ => 0)).coeff c (fun n => n)

lemma comp {g : Series Y Z} (hf : IsEntire f) (hg : IsEntire g) :
    IsEntire (f ≫ g) :=
  ((hf.eWeight (fun _ => 0)).comp (hg.eWeight _)).isEntire ()

lemma const {g : X ⟶ Y} (hg : Tame g) : IsEntire (Formal.const g) :=
  (EWeight.const hg).isEntire ()

lemma tame (hf : IsEntire f) (n : ℕ) : Tame (f n) :=
  (hf 0).tame n

end IsEntire
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
