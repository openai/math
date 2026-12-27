module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Cover
public import Mathlib.Algebra.Homology.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.QuasiIso


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Paired

variable {C : Type*} [Category* C]
variable {X Y : C}

universe w

/-- An endomorphism raising through a complete test system on the kernel
of `f`. No actual subobjects need be specified. Weaker variants of completeness
would work; and separation is only required on the part acting. -/
structure TierFilter (f : X ⟶ Y) (d : X ⟶ X) where
  idx : Type w
  obj : ℕ → idx → C
  π : ∀ n i, X ⟶ obj n i
  sep : ∀ {T : C} (x y : T ⟶ X), (∀ n i, x ≫ π n i = y ≫ π n i) → x ≫ d = y ≫ d
  complete : ∀ {T : C} (x : ℕ → (T ⟶ X)),
    (∀ n m, n ≤ m → ∀ i, x m ≫ π n i = x n ≫ π n i) →
      ∃ y, ∀ n i, y ≫ π n i = x n ≫ π n i

  base : ∀ {T : C} (x y : T ⟶ X),
    (∀ i, x ≫ π 0 i = y ≫ π 0 i) → x ≫ f = y ≫ f
  start : ∀ {T : C} (x y : T ⟶ X), x ≫ f = y ≫ f →
    ∀ i, x ≫ d ≫ π 0 i = y ≫ d ≫ π 0 i
  step : ∀ (n : ℕ) {T : C} (x y : T ⟶ X),
    (∀ i, x ≫ π n i = y ≫ π n i) →
    ∀ i, x ≫ d ≫ π (n+1) i = y ≫ d ≫ π (n+1) i

namespace TierFilter

variable [Preadditive C] {T : C} {f : X ⟶ Y} {d : X ⟶ X}
variable (r : TierFilter f d)

private def picard (d : X ⟶ X) (x : T ⟶ X) : ℕ → (T ⟶ X)
  | 0 => x
  | n+1 => x - picard d x n ≫ d

include r

lemma ker (x : T ⟶ X) (h : x ≫ f = 0) : (x ≫ d) ≫ f = 0 := by
  rw [r.base (x ≫ d) 0, zero_comp]
  intro i
  rw [Category.assoc, r.start x 0 (by rw [h, zero_comp]), zero_comp, zero_comp]

private lemma picard_f (x : T ⟶ X) (h : x ≫ f = 0) (n : ℕ) :
    picard d x n ≫ f = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [picard, Preadditive.sub_comp, h, r.ker _ ih, sub_self]

private lemma picard_π (x : T ⟶ X) (h : x ≫ f = 0) (n m : ℕ) (le : n ≤ m) :
    ∀ i, picard d x m ≫ r.π n i = picard d x n ≫ r.π n i := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => intros; rfl
    | succ m =>
      intro i
      rw [picard, picard, Preadditive.sub_comp, Category.assoc,
          r.start _ 0 (by rw [r.picard_f _ h, zero_comp]),
          zero_comp, sub_zero]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro i
      rw [picard, picard, Preadditive.sub_comp, Preadditive.sub_comp,
          Category.assoc, Category.assoc, r.step _ _ _ (ih m (by omega))]

lemma preimage (x : T ⟶ X) (h : x ≫ f = 0) :
    ∃ z, z ≫ f = 0 ∧ z ≫ (𝟙 X + d) = x := by
  obtain ⟨y,hy⟩ := r.complete _ (r.picard_π x h)
  have hyf : y ≫ f = 0 := (r.base _ _ (hy 0)).trans h
  let z := x - y ≫ d
  have hz : z ≫ d = y ≫ d := by
    refine r.sep _ _ ?_
    rintro (_|n) i
    · rw [hy]
      dsimp [z, picard]
      rw [Preadditive.sub_comp, Category.assoc,
          r.start y 0 (by rw [hyf, zero_comp]), zero_comp, sub_zero]
    rw [hy, picard]
    dsimp [z]
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc,
        Category.assoc, r.step _ _ _ (hy n)]
  refine ⟨z, ?_, ?_⟩
  · exact (Preadditive.sub_comp ..).trans (by rw [h, r.ker _ hyf, sub_self])
  · rw [Preadditive.comp_add, hz, Category.comp_id]
    exact sub_add_cancel ..


lemma cancel (x y : T ⟶ X) (h : x ≫ f = y ≫ f)
    (eq : x ≫ (𝟙 X + d) = y ≫ (𝟙 X + d)) : x = y := by
  rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id, Category.comp_id] at eq
  have aux (n : ℕ) (i) (w : x ≫ d ≫ r.π n i = y ≫ d ≫ r.π n i) :
      x ≫ r.π n i = y ≫ r.π n i := by
    have a := eq =≫ r.π n i
    rwa [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
         w, add_left_inj] at a
  rw [r.sep x y, add_left_inj] at eq
  · exact eq
  intro n
  induction n with
  | zero => exact fun i => aux 0 i (r.start _ _ h i)
  | succ n ih => exact fun i => aux _ i (r.step _ _ _ ih i)


lemma isIso_kernel [HasKernel f] (P : kernel f ⟶ kernel f)
    (h : P ≫ kernel.ι f = kernel.ι f ≫ (𝟙 _ + d)) : IsIso P := by
  obtain ⟨z,hf,hz⟩ := r.preimage _ (kernel.condition f)
  refine ⟨kernel.lift f z hf, ?_, ?_⟩
  · rw [← cancel_mono (kernel.ι f), Category.assoc, kernel.lift_ι, Category.id_comp]
    apply r.cancel
    · rw [Category.assoc, hf, comp_zero, kernel.condition]
    · rw [Category.assoc, hz, h]
  · rw [← cancel_mono (kernel.ι f), Category.assoc, h, kernel.lift_ι_assoc, hz,
        Category.id_comp]

end TierFilter

section

variable [Abelian C] {I : Type*} [AddCommGroup I] [One I]
    {A B : Pair C I} (p : A ⟶ B) {e : ∀ i, B.R i ⟶ B.R i}

/-- Given a cover, to check quasi-isomorphism it suffices to exhibit
for each lane a complete test system, with one step of gain
for the pivot perturbation. -/
lemma Cover.quasiIso (h : Cover A.blocks B.blocks p.f e)
    (s : Sums A.R) (t : Sums B.R)
    (filt : ∀ i, TierFilter.{w} (p.f i) ((A.blocks - Blocks.basic _).p i)) :
    QuasiIso (Pair.complexMap' s t p) := by
  apply Pair.quasiIso_complexMap'
  · intro i
    apply (filt i).isIso_kernel
    rw [Blocks.sub_p, Blocks.basic_p, add_sub_cancel, Pair.kernelPivot, kernel.lift_ι]
  · intro i
    have eq : e i ≫ cokernel.π (p.f i) = 0 := by
      rw [h.onto i _ 0 (by rw [comp_zero, cokernel.condition]), comp_zero]

    have pivot : (B.blocks.p i - 𝟙 _) ≫ e i = B.blocks.p i - 𝟙 _ := h.dst .p i
    have z : (B.blocks.p i - 𝟙 _) ≫ cokernel.π (p.f i) = 0 := by
      rw [← pivot, Category.assoc, eq, comp_zero]
    have : Pair.cokernelPivot p i = 𝟙 _ := by
      rw [Pair.cokernelPivot, ← cancel_epi (cokernel.π (p.f i)), cokernel.π_desc,
          Category.comp_id]
      rwa [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at z
    rw [this]
    infer_instance

end
end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
