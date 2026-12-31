module

public import OAI.NumberTheory.Langlands.AG.Strong

/-! # Calibration: base-changing and post-composing operations -/

@[expose] public section

noncomputable section
open CategoryTheory Limits Function
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y X' Y' P : C} {f : Y ⟶ X} {f' : Y' ⟶ X'}

/-- A graded isomorphism with shift. -/
structure GradedIso (F : Op f → Op f') (d : ℤ) : Prop where
  bijective : Bijective F
  degree : ∀ (α : Op f) (i : ℤ), (F α).HasDegree (i + d) ↔ α.HasDegree i

namespace GradedIso

variable {X'' Y'' : C} {f'' : Y'' ⟶ X''}
  {F : Op f → Op f'} {G : Op f' → Op f''} {H : Op f → Op f''} {d d' : ℤ}

lemma comp (hg : GradedIso G d') (hf : GradedIso F d) (e : ∀ α, G (F α) = H α) :
    GradedIso H (d+d') :=
  ⟨show Bijective H from (show G ∘ F = H from funext e) ▸ hg.bijective.comp hf.bijective,
   fun α i => by rw [← e, ← add_assoc, hg.degree, hf.degree]⟩



lemma cancel_left (hg : GradedIso G d') (hh : GradedIso H (d+d'))
    (e : ∀ α, G (F α) = H α) : GradedIso F d :=
  ⟨(hg.bijective.of_comp_iff' _).mp
      ((show G ∘ F = H from funext e).symm ▸ hh.bijective),
   fun α i => by rw [← hg.degree, e, add_assoc, hh.degree]⟩

lemma cancel_right (hf : GradedIso F d) (hh : GradedIso H (d+d'))
    (e : ∀ α, G (F α) = H α) : GradedIso G d' :=
  ⟨(hf.bijective.of_comp_iff _).mp
      ((show G ∘ F = H from funext e).symm ▸ hh.bijective),
   fun β i => by
     obtain ⟨α,rfl⟩ := hf.bijective.surjective β
     rw [← sub_add_cancel i d, hf.degree, e, add_assoc, hh.degree]⟩

end GradedIso

variable [HasPullbacks C]

lemma Strong.gradedIso {Z : C} {g : Z ⟶ Y} {h : Z ⟶ X}
    {α : Op f} {d} (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) :
    GradedIso (fun β => α.thenAs β e) d :=
  ⟨ha.bijective hg e, fun β i => ⟨fun h => by simpa using ha.reflect_degree hg h,
     fun h => add_comm d i ▸ ha.degree.thenAs h _⟩⟩


variable {a : X' ⟶ X} {b : P ⟶ Y} {p : P ⟶ X'} {j : Y' ⟶ P}
  (s : IsPullback b p f a) (θ : Op j) (e : j ≫ p = f')

/-- Given a pullback square `P` of base and `f`, and an operation to `Y'`
over `P`, transform any operation over `f` by pulling and applying the operation. -/
def calibrate : Op f →ₗ[ℚ] Op f' :=
  ((thenAsₗ e).flip θ).comp (baseₗ s)

lemma calibrate_apply (α : Op f) :
    calibrate s θ e α = (α.base s).thenAs θ e := rfl

lemma HasDegree.calibrate {α : Op f} {i} (ha : α.HasDegree i)
    {d} (ht : θ.HasDegree d) :
    (calibrate s θ e α).HasDegree (i+d) :=
  (ha.base _).thenAs ht _

end OAI.NumberTheory.Langlands.AG.Op
