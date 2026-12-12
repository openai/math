import OAI.CategoryTheory.BigradedDG.Morita.OppositeKernels
import OAI.CategoryTheory.PointedTensorProduct
import OAI.CategoryTheory.TensorReindexing

/-!
Splitting a pointed kernel class and lifting its action to a quasi-functor.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y X' Y' Z : PointedCategory}

namespace KernelClass

def split : KernelClass (X.tensor Y) atObjectUnit → KernelClass X Y.op :=
  Quotient.lift (fun P => P.split.kernelClass) (fun _ _ ⟨h⟩ => eq_of h.split)

lemma split_eq (P : PointedLeftModule (X.A ⊠ Y.A) (X.basepoint, Y.basepoint)) :
    P.split.kernelClass = split (X := X) (Y := Y) P.kernelClass := rfl

lemma split_mix (c : KernelClass X X') (d : KernelClass Y Y')
    (p : KernelClass (X'.tensor Y') atObjectUnit) :
    (c.tensor d ≫ᶜ p).split = c ≫ᶜ p.split ≫ᶜ d.transpose := by
  induction c using ind
  induction d using ind
  induction p using ind
  rw [← tensor_eq, ← comp_eq, ← split_eq, ← split_eq,
      ← transpose_eq, ← comp_eq, ← comp_eq]
  exact eq_of (PointedBimodule.splitMix ..)

lemma split_bijective : Function.Bijective (split (X := X) (Y := Y)) := by
  constructor
  · intro c d
    induction c using ind
    induction d using ind
    rw [← split_eq, ← split_eq, eq_iff]
    rintro ⟨e⟩
    exact eq_of e.ofSplit
  · intro p
    induction p using ind with | pt P =>
    refine ⟨P.unsplit.kernelClass, ?_⟩
    rw [← split_eq]
    exact (eq_of P.equivSplitUnsplit).symm

end KernelClass

namespace PointedFunctor

section Op
open DG

private lemma built_op (X : PointedCategory) (P : X → Prop) (x : X) :
    X.op.category.BuiltFrom P x ↔ X.category.BuiltFrom P x := by
  constructor
  · intro e M h
    exact e.left M.transpose () h
  · intro e M h
    exact e.left (M.transpose.resL (DGCat.oppSquare.hom.app X.dgc)) () h

lemma generates_op (v : PointedFunctor X Y) : v.op.Generates ↔ v.Generates := by
  have r : v.op.Range = v.Range :=
    funext fun y => propext (exists_congr fun x => represents_op v x y)
  unfold Generates
  rw [r]
  exact forall_congr' (built_op Y v.Range)

lemma IsMoritaEquivalence.opp {v : PointedFunctor X Y} (h : v.IsMoritaEquivalence) :
    v.op.IsMoritaEquivalence :=
  ⟨(fullyFaithful_op ..).mpr h.fullyFaithful, (generates_op ..).mpr h.generates⟩

end Op

lemma kernel_atEq {f : X → Y} (F : QuasiFunctor X.A Y.A f) (h : f X.basepoint = Y.basepoint) :
    (of X Y F h).kernel = (F.pointedOfEq _ _ h).kernelClass := by
  induction h using inductionOnBasepoint
  exact kernel_pointedFunctor ..

lemma rightAdjoint_atEq {f : X → Y} {F : QuasiFunctor X.A Y.A f} (r : RightAdjoint F)
    (h : f X.basepoint = Y.basepoint) :
    (of X Y F h).rightAdjoint = (r.atEq _ _ h).kernelClass := by
  induction h using inductionOnBasepoint
  exact rightAdjoint_pointedFunctor ..

lemma FullyFaithful.arrowLift {v : PointedFunctor Y Z} (h : v.FullyFaithful)
    (w : PointedFunctor X Z)
    {f : X → Y} (e : f X.basepoint = Y.basepoint)
    (p : ∀ x : X, ∃ z, v.Represents (f x) z ∧ w.Represents x z) :
    ∃ F : QuasiFunctor X.A Y.A f, of X Y F e ≫ᵥ v = w := by
  let a := h.lift w (fun x => ⟨_, p x⟩)
  have l : a ≫ᵥ v = w := h.lift_compose ..
  have s (x : X) : a.Represents x (f x) := by
    obtain ⟨z, g, d⟩ := p x
    rw [← h.represents_compose_iff g, l]
    exact d
  obtain ⟨F, g⟩ := a.present f e s
  exact ⟨F, (congrArg (· ≫ᵥ v) g).trans l⟩

end PointedFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
