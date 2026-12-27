module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs

/-!
# Coefficient support

Subalgebra of series endomorphisms with coefficients supported in
a given subalgebra. Some commutation and naturality lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]
  {W : C}

/-- Commutative square of series from squares on all pairs of coefficients. -/
lemma square_of_coeff {X Y Z V : Formal C} {f : X ⟶ Y} {g : X ⟶ Z}
    {f' : Z ⟶ V} {g' : Y ⟶ V}
    (h : ∀ m n, f m ≫ g' n = g n ≫ f' m) :
    f ≫ g' = g ≫ f' := by
  ext
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl (fun _ _ => h ..)

/-- Coefficient as an endomorphism (for ring/module typeclass inference). -/
abbrev en {W : C} (n : ℕ) : End (of W) →+ End W where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

lemma en_mul (n : ℕ) (f g : End (of W)) :
    en n (f*g) = ∑ p ∈ Finset.antidiagonal n, en p.1 f * en p.2 g := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rfl

lemma commute_of_coeff {X : Formal C} {f g : End X}
    (h : ∀ m n, Commute (en m f) (en n g)) : Commute f g :=
  square_of_coeff (fun _ _ => h ..)

/-- Constants as a ring map. -/
abbrev constRingHom (W : C) : End W →+* End (of W) where
  toFun := const
  map_one' := rfl
  map_zero' := const_zero
  map_mul' _ _ := const_comp ..
  map_add' := const_add

variable [Linear ℝ C]

/-- Subalgebra of series on a specified support. -/
def support (S : Subalgebra ℝ (End W)) : Subalgebra ℝ (End (of W)) where
  carrier := {f | ∀ n, en n f ∈ S}
  add_mem' hf hg n := S.add_mem (hf n) (hg n)
  mul_mem' {f g} hf hg n := by
    rw [en_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _) (hg _)
  algebraMap_mem' r n := by
    cases n
    · exact S.algebraMap_mem r
    · change r • (0 : End W) ∈ S
      simp

variable {S T : Subalgebra ℝ (End W)} {f g : End (of W)}

lemma mem_support : f ∈ support S ↔ ∀ n, en n f ∈ S := Iff.rfl

lemma support_mono (h : S ≤ T) : support S ≤ support T :=
  fun _ hf n => h (hf n)

@[simp]
lemma const_mem_support (a : End W) :
    constRingHom W a ∈ support S ↔ a ∈ S := by
  refine ⟨fun h => h 0, fun h n => ?_⟩
  cases n
  · exact h
  · exact S.zero_mem

@[simp]
lemma time_mem_support (t : ℝ) : time W t ∈ support S :=
  fun _ => S.smul_mem S.one_mem _

lemma moment_mem (hf : f ∈ support S) (p : Polynomial ℝ) :
    (moment f p : End W) ∈ S := by
  rw [moment_eq_sum]
  change (∑ n ∈ _, _ • en n f) ∈ S
  exact S.sum_mem fun _ _ => S.smul_mem (hf _) _

lemma mem_support_of_moment (h : ∀ p, (moment f p : End W) ∈ S) :
    f ∈ support S := by
  intro n
  change (f n : End W) ∈ S
  rw [← moment_to_coeff f n]
  exact S.smul_mem (h _) _

lemma support_commute (h : ∀ x ∈ S, ∀ y ∈ T, Commute x y)
    (hf : f ∈ support S) (hg : g ∈ support T) : Commute f g :=
  commute_of_coeff (fun _ _ => h _ (hf _) _ (hg _))

lemma time_natural {X Y : C} (t : ℝ) (a : Series X Y) :
    time X t ≫ a = a ≫ time Y t := by
  refine square_of_coeff fun m n => ?_
  simp [time_apply]

lemma time_commute (t : ℝ) (a : End (of W)) : Commute (time W t) a :=
  (time_natural ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
