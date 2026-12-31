module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded

/-!
# Finite homogeneous decompositions

Our Leray–Hirsch conclusion `BasisOver` says the `expand` map (coefficients
on the left) is bijective. `PowerBasis` is the instance used in PD.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

universe u

variable {K : Type} [CommRing K] {A B : GAlg K}
variable {ι : Type u}

@[ext]
structure Slot (d : ι → ℕ) (n : ℕ) where
  i : ι
  j : ℕ
  eq : j + d i = n
  deriving DecidableEq

lemma Slot.i_injective {d : ι → ℕ} {n : ℕ} :
    Function.Injective (Slot.i : Slot d n → ι) := by
  rintro ⟨_, _, rfl⟩ ⟨_, _, e⟩ h
  cases h
  exact Slot.ext rfl (Nat.add_right_cancel e).symm

variable [Finite ι]

instance (d : ι → ℕ) (n : ℕ) : Fintype (Slot d n) :=
  have := Finite.of_injective (Slot.i : Slot d n → ι) Slot.i_injective
  .ofFinite _

def expand (f : A.Hom B) (d : ι → ℕ) (v : ∀ i, B (d i)) (n : ℕ) :
    (∀ s : Slot d n, A s.j) →ₗ[K] B n :=
  ∑ s : Slot d n, (((B.cup s.eq).flip (v s.i)).comp (f _)).comp (LinearMap.proj s)

def BasisOver (f : A.Hom B) (d : ι → ℕ) (v : ∀ i, B (d i)) : Prop :=
  ∀ n, Function.Bijective (expand f d v n)

lemma expand_apply (f : A.Hom B) (d : ι → ℕ) (v : ∀ i, B (d i)) (n : ℕ)
    (x : ∀ s : Slot d n, A s.j) :
    expand f d v n x = ∑ s : Slot d n, B.cup s.eq (f _ (x s)) (v s.i) := by
  simp [expand]

variable {n : ℕ}

@[simp]
lemma expand_single (f : A.Hom B) (d : ι → ℕ) (v : ∀ i, B (d i))
    [DecidableEq (Slot d n)] (s : Slot d n) (x : A s.j) :
    expand f d v n (Pi.single s x) = B.cup s.eq (f _ x) (v s.i) := by
  rw [expand_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp
  · intro s' _ h
    simp [h]

namespace BasisOver

variable {f : A.Hom B} {d : ι → ℕ} {v : ∀ i, B (d i)} (h : BasisOver f d v)

def coord : B n ≃ₗ[K] (∀ s : Slot d n, A s.j) :=
  (LinearEquiv.ofBijective _ (h n)).symm

@[simp]
lemma coord_expand (x : ∀ s : Slot d n, A s.j) :
    h.coord (expand f d v n x) = x :=
  h.coord.apply_symm_apply x

@[simp]
lemma expand_coord (b : B n) :
    expand f d v n (h.coord b) = b :=
  h.coord.symm_apply_apply b

include h in
@[elab_as_elim]
lemma induction {motive : B n → Prop}
    (zero : motive 0)
    (cup : ∀ (s : Slot d n) (x : A s.j), motive (B.cup s.eq (f _ x) (v s.i)))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (b : B n) : motive b := by
  obtain ⟨x, rfl⟩ := (h n).2 b
  rw [expand_apply]
  exact Finset.sum_induction _ motive add zero fun s _ => cup s _

include h in
lemma injective_left (i : ι) (j : ℕ) (e : j + d i = n) :
    Function.Injective fun x : A j => B.cup e (f _ x) (v i) := by
  classical
  intro x y hx
  let s : Slot d n := ⟨i, j, e⟩
  have hs : (Pi.single s x : (t : Slot d n) → A t.j) = Pi.single s y := by
    apply (h n).1
    simpa using hx
  simpa using congrFun hs s

end BasisOver

/-- Slots at even degrees, as used for projective bundles. -/
abbrev PSlot (d : ℕ) := Slot (fun i : Fin d => 2 * i.val)

abbrev PowerBasis (f : A.Hom B) (d : ℕ) (t : B 2) : Prop :=
  BasisOver f (fun i : Fin d => 2 * i.val) (fun i => B.pow t i.val)

lemma PowerBasis.injective {d : ℕ} (hd : 0 < d) {t : B 2} {f : A.Hom B}
    (h : PowerBasis f d t) (n : ℕ) :
    Function.Injective (f n) := by
  intro x y hxy
  exact h.injective_left ⟨0, hd⟩ n rfl (by simp only [hxy])

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
