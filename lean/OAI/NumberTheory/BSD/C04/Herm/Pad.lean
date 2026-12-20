module
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-! # Zero padding along an embedding -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι κ μ R : Type*}

/-- Convenience for proving padding formulas pointwise. -/
@[elab_as_elim]
theorem rangeCases (e : ι → κ) {P : κ → Prop} (inside : ∀ i, P (e i))
    (outside : ∀ j ∉ Set.range e, P j) (j : κ) : P j := by
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    exact inside i
  · exact outside j h

/-- Pad a vector with zeros outside the image. -/
def vecPad [Zero R] (e : ι ↪ κ) (v : ι → R) : κ → R :=
  Function.extend e v 0

section
variable [Zero R]

@[simp] theorem vecPad_apply (e : ι ↪ κ) (v : ι → R) (i : ι) :
    vecPad e v (e i) = v i :=
  e.injective.extend_apply ..

theorem vecPad_of_notMem {e : ι ↪ κ} (v : ι → R) {j : κ} (hj : j ∉ Set.range e) :
    vecPad e v j = 0 :=
  Function.extend_apply' v (0 : κ → R) j hj

/-- Characterize by restriction and support. -/
theorem eq_vecPad {e : ι ↪ κ} {v : ι → R} {w : κ → R}
    (h₁ : ∀ i, w (e i) = v i) (h₂ : ∀ j ∉ Set.range e, w j = 0) : w = vecPad e v := by
  funext j
  cases j using rangeCases e with
  | inside i => rw [vecPad_apply, h₁]
  | outside j hj => rw [vecPad_of_notMem _ hj, h₂ j hj]

@[simp] theorem vecPad_refl (v : ι → R) : vecPad (.refl ι) v = v :=
  funext fun i => vecPad_apply (.refl ι) v i

theorem vecPad_equiv (e : ι ≃ κ) (v : ι → R) :
    vecPad e.toEmbedding v = v ∘ e.symm := by
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact vecPad_apply e.toEmbedding v i

@[simp] theorem vecPad_vecPad (f : κ ↪ μ) (e : ι ↪ κ) (v : ι → R) :
    vecPad f (vecPad e v) = vecPad (e.trans f) v := by
  apply eq_vecPad
  · simp
  intro j
  cases j using rangeCases f with
  | outside j hj => exact fun _ => vecPad_of_notMem _ hj
  | inside i =>
    rw [vecPad_apply]
    intro h
    apply vecPad_of_notMem
    rintro ⟨k, rfl⟩
    exact h ⟨k, rfl⟩

@[simp] theorem vecPad_zero (e : ι ↪ κ) : vecPad e (0 : ι → R) = 0 :=
  (eq_vecPad (fun _ => rfl) (fun _ _ => rfl)).symm

theorem vecPad_injective (e : ι ↪ κ) :
    Function.Injective (vecPad (R := R) e) :=
  Function.extend_injective e.injective _

end

theorem vecPad_add [AddZeroClass R] (e : ι ↪ κ) (v w : ι → R) :
    vecPad e (v + w) = vecPad e v + vecPad e w := by
  refine (eq_vecPad (fun i => ?_) (fun j h => ?_)).symm
  · simp
  · simp [vecPad_of_notMem _ h]

theorem vecPad_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    (e : ι ↪ κ) (s : S) (v : ι → R) : vecPad e (s • v) = s • vecPad e v := by
  refine (eq_vecPad (fun i => ?_) (fun j h => ?_)).symm
  · simp
  · simp [vecPad_of_notMem _ h]

section
variable [Fintype ι] [Fintype κ] [NonUnitalNonAssocSemiring R]

theorem dotProduct_vecPad (e : ι ↪ κ) (v : ι → R) (w : κ → R) :
    w ⬝ᵥ vecPad e v = (w ∘ e) ⬝ᵥ v := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [vecPad_of_notMem _ hj, mul_zero]
  · rw [vecPad_apply]; rfl

theorem vecPad_dotProduct (e : ι ↪ κ) (v : ι → R) (w : κ → R) :
    vecPad e v ⬝ᵥ w = v ⬝ᵥ (w ∘ e) := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [vecPad_of_notMem _ hj, zero_mul]
  · rw [vecPad_apply]; rfl

@[simp] theorem dotProduct_vecPad_vecPad (e : ι ↪ κ) (v w : ι → R) :
    vecPad e v ⬝ᵥ vecPad e w = v ⬝ᵥ w := by
  rw [dotProduct_vecPad, show vecPad e v ∘ e = v from funext (vecPad_apply e v)]

end

namespace Herm

variable [Ring R] [StarRing R]

/-- Characterize by restriction and support. -/
theorem eq_pad {e : ι ↪ κ} {A : Herm ι R} {B : Herm κ R}
    (h₁ : ∀ i j, B (e i) (e j) = A i j)
    (h₂ : ∀ i ∉ Set.range e, ∀ j, B i j = 0) :
    B = A.pad e := by
  ext i j
  cases i using rangeCases e with
  | outside i hi => rw [h₂ i hi, pad_out_left _ _ hi]
  | inside i =>
    cases j using rangeCases e with
    | outside j hj => rw [pad_out_right _ _ _ hj, ← swap B, h₂ j hj, star_zero]
    | inside j => rw [pad_in, h₁]

theorem outer_vecPad (e : ι ↪ κ) (v : ι → R) :
    outer (vecPad e v) = (outer v).pad e := by
  refine eq_pad (fun i j => ?_) (fun i hi j => ?_)
  · rw [outer_apply, vecPad_apply, vecPad_apply, outer_apply]
  · rw [outer_apply, vecPad_of_notMem _ hi, zero_mul]

theorem pad_injective (e : ι ↪ κ) :
    Function.Injective (fun A : Herm ι R => A.pad e) := by
  intro A B h
  ext i j
  rw [← pad_in A e, ← pad_in B e, show A.pad e = B.pad e from h]

@[simp] theorem res_pad (A : Herm ι R) (e : ι ↪ κ) :
    (A.pad e).res e = A :=
  ext (pad_in A e)

@[simp] theorem pad_refl (A : Herm ι R) : A.pad (.refl _) = A :=
  ext (pad_in A _)

theorem pad_equiv (A : Herm ι R) (e : ι ≃ κ) :
    A.pad e.toEmbedding = A.reindex e := by
  refine (eq_pad (fun i j => ?_) (fun i hi => ?_)).symm
  · rw [reindex_apply]; simp
  · exact False.elim (hi (e.surjective i))

theorem pad_pad (A : Herm ι R) (e : ι ↪ κ) (f : κ ↪ μ) :
    (A.pad e).pad f = A.pad (e.trans f) := by
  refine eq_pad (fun i j => ?_) ?_
  · simp
  intro i
  cases i using rangeCases f with
  | outside i hi => exact fun _ j => pad_out_left _ _ hi _
  | inside i =>
    intro hi j
    cases j using rangeCases f with
    | outside j hj => exact pad_out_right _ _ _ hj
    | inside j =>
      rw [pad_in]
      apply pad_out_left
      rintro ⟨k, rfl⟩
      exact hi ⟨k, rfl⟩

@[simp] theorem pad_zero (e : ι ↪ κ) : (0 : Herm ι R).pad e = 0 :=
  (eq_pad (fun _ _ => rfl) (fun _ _ _ => rfl)).symm

theorem pad_add (A B : Herm ι R) (e : ι ↪ κ) :
    (A + B).pad e = A.pad e + B.pad e := by
  refine (eq_pad (fun i j => ?_) (fun i hi j => ?_)).symm
  · rw [add_apply, pad_in, pad_in, add_apply]
  · rw [add_apply, pad_out_left _ _ hi, pad_out_left _ _ hi, add_zero]

/-- Additive hom for zero padding. -/
def padAdd (e : ι ↪ κ) : Herm ι R →+ Herm κ R where
  toFun A := A.pad e
  map_zero' := pad_zero _
  map_add' A B := pad_add A B _

@[simp] theorem padAdd_apply (e : ι ↪ κ) (A : Herm ι R) :
    padAdd e A = A.pad e := rfl

theorem pad_neg (A : Herm ι R) (e : ι ↪ κ) :
    (-A).pad e = -(A.pad e) :=
  map_neg (padAdd e) A

theorem pad_sub (A B : Herm ι R) (e : ι ↪ κ) :
    (A - B).pad e = A.pad e - B.pad e :=
  map_sub (padAdd e) A B

theorem pad_sum {I : Type*} (s : Finset I) (f : I → Herm ι R) (e : ι ↪ κ) :
    (∑ i ∈ s, f i).pad e = ∑ i ∈ s, (f i).pad e :=
  map_sum (padAdd e) f s

section
variable {S : Type*} [Star S] [TrivialStar S]

theorem pad_smul [SMulZeroClass S R] [StarModule S R]
    (s : S) (A : Herm ι R) (e : ι ↪ κ) :
    (s • A).pad e = s • A.pad e := by
  refine (eq_pad (fun i j => ?_) (fun i hi j => ?_)).symm
  · rw [smul_apply, pad_in, smul_apply]
  · rw [smul_apply, pad_out_left _ _ hi, smul_zero]

end

end Herm
end OAI.NumberTheory.BSD
