module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Tensor.Monoidal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational
import Mathlib.Algebra.Group.Pi.Torsion
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
Tensor exactness; product of graded lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat

variable {M : Type*} [AddCommGroup M] [Language M] [Rank M]
variable {X Y Z W : Obj M}

open Graph

lemma length_tensor (X Y : Obj M) :
    length (X ⊗ Y) = cauchy (length X) (length Y) := by
  change length (Tensor.obj X Y) = _
  rw [length_obj, length_obj, length_obj]
  dsimp only [Tensor.obj]
  rw [Cut.rk_sup, Cut.box_inf_box, inf_eq_left.mpr X.le, inf_eq_right.mpr Y.le]
  simp only [Cut.rk_box, sub_cauchy, cauchy_sub]
  abel

namespace Tensor

lemma exact_right (Z : Obj M) :
    PreservesFiniteLimits (tensorRight Z) ∧ PreservesFiniteColimits (tensorRight Z) := by
  have : (tensorRight Z).Additive := ⟨fun {X Y f g} => wr_add f g Z⟩
  have : (tensorRight Z).PreservesHomology := by
    apply (tensorRight Z).preservesHomology_of_map_exact
    intro S hs
    apply exact_iff.mpr
    change ran (wr S.f Z) = ker (wr S.g Z)
    rw [ran_wr, ker_wr, exact_iff.mp hs]
  exact ⟨(tensorRight Z).preservesFiniteLimits_of_preservesHomology,
    (tensorRight Z).preservesFiniteColimits_of_preservesHomology⟩

lemma exact_left (Z : Obj M) :
    PreservesFiniteLimits (tensorLeft Z) ∧ PreservesFiniteColimits (tensorLeft Z) := by
  obtain ⟨_,_⟩ := exact_right Z
  let e := (BraidedCategory.tensorLeftIsoTensorRight Z).symm
  exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩

instance : TensorExact (Obj M) where
  leftColim Z := (exact_left Z).2
  rightColim Z := (exact_right Z).2
  flat Z := ⟨(exact_left Z).1, (exact_right Z).1⟩

end Tensor

/-! ### Rational linearity

No torsion on unit gives invertibility there, then everywhere by whiskering.
-/

variable [IsAddTorsionFree M]

lemma iso_unit_nsmul (n : ℕ) (h : n ≠ 0) : IsIso (n • 𝟙 (𝟙_ (Obj M))) := by
  have hm : Mono (n • 𝟙 (𝟙_ (Obj M))) := by
    apply Graph.mono_of
    intro x hx
    have hz := ((n • 𝟙 (𝟙_ (Obj M))).ker_test
      (Graph.nsmul_r n (Graph.id_r ((n • 𝟙 (𝟙_ (Obj M))).ker_le hx)))).mp hx
    change n • x = 0 at hz
    change x = 0
    exact nsmul_right_injective h (hz.trans (smul_zero _).symm)
  exact length.isIso_of_mono_of_len_le faithful _ le_rfl Contravariant.AddLECancellable

lemma iso_obj_nsmul (n : ℕ) (h : n ≠ 0) (X : Obj M) : IsIso (n • 𝟙 X) := by
  have := iso_unit_nsmul (M := M) n h
  have h' := (tensorRight X).map_isIso (n • 𝟙 (𝟙_ (Obj M)))
  rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at h'
  have : IsIso (n • 𝟙 (𝟙_ (Obj M) ⊗ X)) := h'
  have he : (λ_ X).inv ≫ (n • 𝟙 _) ≫ (λ_ X).hom = n • 𝟙 X := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.inv_hom_id]
  rw [← he]
  infer_instance

instance : Linear ℚ (Obj M) := ratLinear iso_obj_nsmul

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
