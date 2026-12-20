module
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Pi
public import OAI.NumberTheory.BSD.RADCOM.Selector.Defs
public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits

/-!
# Finite selectors

* `Selector.ofCOI`: from complete orthogonal idempotents. `MatrixUnits.selector`.
* Finite extensionality lemmas.
* `P.mix f`: assemble elements `f a` with selector applied on **left**.
* `P.combine B h` extends commuting algebra action to functions.
* `P.eval k` acts on k-valued functions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Set

variable {R S α : Type*} [Ring R] [Ring S]

namespace Selector
variable (P : Selector R α)

theorem orthogonal : OrthogonalIdempotents (fun a ↦ P {a}) where
  idem _ := P.idem _
  ortho _ _ h := P.mul_of_disjoint (disjoint_singleton.mpr h)

section COI
variable [Fintype α] {e : α → R}

theorem coi : CompleteOrthogonalIdempotents (fun a ↦ P {a}) :=
  ⟨P.orthogonal, P.sum_event⟩

theorem eq_of_coi (he : CompleteOrthogonalIdempotents e)
    {x y : R} (h : ∀ a, e a * x = e a * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← he.complete, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ h i

open Classical in
theorem mul_coi_sum (he : CompleteOrthogonalIdempotents e) (s : Set α) (i) :
    e i * (∑ j ∈ s.toFinite.toFinset, e j) = if i ∈ s then e i else 0 := by
  split
  · exact he.mul_sum_of_mem (by simpa)
  · exact he.mul_sum_of_notMem (by simpa)

def ofCOI (he : CompleteOrthogonalIdempotents e) : Selector R α where
  event s := ∑ j ∈ s.toFinite.toFinset, e j
  event_univ := by rw [Finite.toFinset_univ, he.complete]
  event_compl s := eq_of_coi he fun i ↦ by
    rw [mul_sub, mul_one, mul_coi_sum he, mul_coi_sum he]
    by_cases h : i ∈ s <;> simp [h]
  event_inter s t := eq_of_coi he fun i ↦ by
    rw [← mul_assoc, mul_coi_sum he, mul_coi_sum he]
    by_cases h : i ∈ s <;> by_cases g : i ∈ t <;> simp [h, g, mul_coi_sum he]

@[simp] theorem ofCOI_singleton (he : CompleteOrthogonalIdempotents e) (a) :
    ofCOI he {a} = e a := by
  simp [ofCOI]

theorem ofCOI_coi : ofCOI P.coi = P :=
  ext_finite fun _ ↦ ofCOI_singleton _ _

end COI

theorem eq_of_left [Finite α] {x y : R}
    (h : ∀ a, P {a} * x = P {a} * y) : x = y := by
  let := Fintype.ofFinite α
  exact eq_of_coi P.coi h

theorem eq_of_right [Finite α] {x y : R}
    (h : ∀ a, x * P {a} = y * P {a}) : x = y := by
  let := Fintype.ofFinite α
  rw [← mul_one x, ← mul_one y, ← P.sum_event, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i

theorem event_sum [Finite α] (s : Set α) :
    P s = ∑ i ∈ s.toFinite.toFinset, P {i} :=
  (congrArg P s.toFinite.coe_toFinset.symm).trans (P.event_finset _)

theorem commutes_iff [Finite α] {x : R} :
    P.Commutes x ↔ ∀ a, Commute (P {a}) x := by
  refine ⟨fun h _ ↦ h _, fun h s ↦ ?_⟩
  rw [P.event_sum]
  exact Commute.sum_left _ _ _ fun i _ ↦ h i

/-- Assemble along singleton idempotents acting on the left. Used only for finite α. -/
def mix (f : α → R) := ∑ᶠ a, P {a} * f a

theorem mix_eq [Fintype α] (f : α → R) :
    P.mix f = ∑ a, P {a} * f a := finsum_eq_sum_of_fintype _

variable [Finite α]

theorem left_mix (f : α → R) (a) : P {a} * P.mix f = P {a} * f a := by
  let := Fintype.ofFinite α
  rw [P.mix_eq, Finset.mul_sum, Finset.sum_eq_single a, ← mul_assoc, P.mul_self]
  · intro b _ h
    rw [← mul_assoc, P.orthogonal.ortho (Ne.symm h), zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ a)).elim

@[simp] theorem mix_const (x : R) : P.mix (fun _ ↦ x) = x :=
  P.eq_of_left fun _ ↦ P.left_mix _ _

theorem mix_add (f g : α → R) :
    P.mix (fun a ↦ f a + g a) = P.mix f + P.mix g :=
  P.eq_of_left fun _ ↦ by rw [mul_add, P.left_mix, mul_add, P.left_mix, P.left_mix]

theorem mix_mul (f g : α → R) (hf : ∀ a, Commute (P {a}) (f a)) :
    P.mix (fun a ↦ f a * g a) = P.mix f * P.mix g :=
  P.eq_of_left fun a ↦ by
    rw [P.left_mix, (hf a).left_comm, ← mul_assoc (P {a}), P.left_mix, (hf a).eq,
      mul_assoc, P.left_mix]

theorem commutes_mix {f : α → R} (hf : ∀ a, P.Commutes (f a)) :
    P.Commutes (P.mix f) := by
  intro s
  let := Fintype.ofFinite α
  rw [P.mix_eq]
  exact Commute.sum_right _ _ _ fun i _ ↦ (P.commute _ _).mul_right (hf i s)

theorem mix_right {f : α → R} (hf : ∀ a, P.Commutes (f a)) (a) :
    P.mix f * P {a} = f a * P {a} := by
  rw [← (P.commutes_mix hf _).eq, P.left_mix, (hf a _).eq]

theorem mix_indicator (s : Set α) (f : α → R) :
    P.mix (s.indicator f) = P s * P.mix f :=
  P.eq_of_left fun i ↦ by
    rw [P.left_mix, ← mul_assoc]
    by_cases hi : i ∈ s
    · rw [P.mul_of_subset (singleton_subset_iff.mpr hi), P.left_mix, indicator_of_mem hi]
    · rw [P.mul_of_disjoint (disjoint_singleton_left.mpr hi), zero_mul,
        indicator_of_notMem hi, mul_zero]

variable {k : Type*} [CommRing k] [Algebra k R] [Algebra k S]
  (B : S →ₐ[k] R) (h : ∀ x, P.Commutes (B x))

/-- Extend a commuting algebra homomorphism to functions. -/
def combine (h : ∀ x, P.Commutes (B x)) : (α → S) →ₐ[k] R where
  toFun f := P.mix fun a ↦ B (f a)
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by simp only [Pi.add_apply, map_add]; exact P.mix_add _ _
  map_mul' f g := by
    simp only [Pi.mul_apply, map_mul]
    exact P.mix_mul _ _ (fun _ ↦ h _ _)
  commutes' x := by simp

theorem combine_apply (f) : P.combine B h f = P.mix (fun a ↦ B (f a)) := rfl

theorem combine_const (x) : P.combine B h (fun _ ↦ x) = B x := P.mix_const _

theorem combine_indicator (s : Set α) (f) :
    P.combine B h (s.indicator f) = P s * P.combine B h f := by
  rw [P.combine_apply, P.combine_apply, ← P.mix_indicator]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem ofPi_combine : ofPi (P.combine B h) = P := by
  apply ext
  intro s
  rw [ofPi_event, P.combine_indicator, map_one, mul_one]

theorem left_combine (f a) : P {a} * P.combine B h f = P {a} * B (f a) :=
  P.left_mix _ _

theorem combine_right (f a) : P.combine B h f * P {a} = B (f a) * P {a} :=
  P.mix_right (fun _ ↦ h _) _

/-- Evaluate scalar-valued functions. -/
def eval (k : Type*) [CommRing k] [Algebra k R] : (α → k) →ₐ[k] R :=
  P.combine (Algebra.ofId k R) fun x s ↦ (Algebra.commutes x (P s)).symm

theorem ofPi_eval : ofPi (P.eval k) = P := P.ofPi_combine _ _

theorem eval_apply (f) : P.eval k f = P.mix (fun a ↦ algebraMap k R (f a)) := rfl

theorem eval_const (x) : P.eval k (fun _ ↦ x) = algebraMap k R x := P.mix_const _

theorem left_eval (f a) : P {a} * P.eval k f = P {a} * algebraMap k R (f a) :=
  P.left_mix _ _

theorem eval_ofPi (D : (α → k) →ₐ[k] R) : (ofPi D).eval k = D := by
  apply AlgHom.ext
  intro f
  apply (ofPi D).eq_of_left
  intro a
  rw [left_eval, ← D.commutes, ofPi_mul, ofPi_mul]
  congr 1
  funext b
  by_cases h : b ∈ ({a} : Set α)
  · obtain rfl : b = a := h
    simp
  · simp only [indicator_of_notMem h]

end Selector

namespace MatrixUnits

variable [Fintype α] (μ : MatrixUnits α R)

theorem coi : CompleteOrthogonalIdempotents (fun a ↦ μ.e a a) where
  idem _ := μ.mul_same _ _ _
  ortho _ _ h := μ.mul_ne _ _ _ _ h
  complete := μ.sum

def selector : Selector R α := Selector.ofCOI μ.coi

@[simp] theorem selector_singleton (a) : μ.selector {a} = μ.e a a :=
  Selector.ofCOI_singleton _ _

theorem selector_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) :
    (μ.map φ).selector = μ.selector.post φ :=
  Selector.ext_finite fun _ ↦ by
    rw [selector_singleton, Selector.post_event, selector_singleton]
    rfl

end MatrixUnits
end OAI.NumberTheory.BSD.RADCOM
