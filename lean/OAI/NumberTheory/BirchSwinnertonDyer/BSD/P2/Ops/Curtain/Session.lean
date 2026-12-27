module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Finish


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [MonoidalCategory C] {V S : C}

theorem open_session [Linear ℚ C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C] [Length.Complete C] (p : Sampled V) : Nonempty (Session p) := by
  exact finish p

/-! ## Application to a full sampling -/

def ofSampling (p : Sampling V) : Sampled V where
  filter := p.filter
  small := p.small

omit [MonoidalCategory C] in
lemma eligible_fully (p : Sampling V) {f : S ⟶ V} (hf : f ≠ 0) :
    Eligible (ofSampling p) f := by
  refine ⟨rk f / len V, div_pos ?_ p.pos, ?_⟩
  · exact (rk_pos _).mpr hf
  · filter_upwards [p.rk_bound (imageSubobject f)] with s h i
    have H := h i
    rw [← size_push_eq_rk, ← Subobject.image_comp, size_imageSubobject, size_imageSubobject] at H
    exact le_trans (le_of_eq (by ring)) H

lemma passes_ok (p : Sampling V) {A B X : Subobject V} (ok : p.Ok A B X)
    {f : S ⟶ V} (hf : imageSubobject f ≤ A) : Passes (ofSampling p) f B X := by
  refine squeeze_zero (fun s => div_nonneg (rk_nonneg _) s.pos.le)
    (fun s => div_le_div_of_nonneg_right ?_ s.pos.le) ok
  let g := A.factorThru f (Subobject.image_le_iff.mp hf)
  have h : error s f B X = (g ⊗ₘ 𝟙 _) ≫ s.obstruction A B X := by
    rw [error, Sample.obstruction, ← Category.assoc (g ⊗ₘ _),
      tensorHom_comp_tensorHom, Category.id_comp]
    rw [show g ≫ A.arrow = f from Subobject.factorThru_arrow ..]
  rw [h]
  exact rk_comp_le_right ..

end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
