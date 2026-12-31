module

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Combining operations with a choice of input and output -/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k]

-- TEMP replace by import
instance : Limits.HasPullbacks (Space k) :=
  @Limits.hasPullbacks_of_hasLimit_cospan _ _ (fun {_ _ _ _ _} ↦ (pb.isPullback _ _).hasPullback)

variable [BM (Space k)] [Biv (Space k)]
variable {X Y Z U V : Space k} {f : Y ⟶ X} {g : V ⟶ U}

/-- Use an operation on a test pullback; push its output to a given target. -/
def send (α : Op f) [Good U] (a : U ⟶ X) (b : pb f a ⟶ V) : CH U →ₗ[ℚ] CH V :=
  (push b).comp (α.act (pb.isPullback _ _))

/-- Base change, then push the output via `b`. As with `Op.post`, for use with
`b` proper. -/
def route (a : U ⟶ X) (b : pb f a ⟶ V) (e : b ≫ g = pb.snd _ _) :
    Op f →ₗ[ℚ] Op g :=
  (postₗ b e).comp (baseₗ (pb.isPullback _ _))

lemma HasDegree.route (a : U ⟶ X) (b : pb f a ⟶ V) (e : b ≫ g = pb.snd _ _)
    {i : ℤ} {α : Op f} (ha : α.HasDegree i) : (route a b e α).HasDegree i :=
  (ha.base (pb.isPullback _ _)).post _

variable {h : Z ⟶ X}

/-- Use `α`, feed its output along `a` into `β`, and push the result along `b`. -/
def bind (a : Y ⟶ U) (b : pb g a ⟶ Z) (e : b ≫ h = pb.snd _ _ ≫ f) :
    Op f →ₗ[ℚ] Op g →ₗ[ℚ] Op h :=
  ((thenAsₗ rfl).compr₂ (postₗ b e)).compl₂ (baseₗ (pb.isPullback _ _))

lemma bind_apply (a : Y ⟶ U) (b : pb g a ⟶ Z) (e : b ≫ h = pb.snd _ _ ≫ f)
    (α : Op f) (β : Op g) :
    bind a b e α β = (α.thenOp (β.base (pb.isPullback _ _))).post b e := rfl

lemma HasDegree.bind (a : Y ⟶ U) (b : pb g a ⟶ Z) (e : b ≫ h = pb.snd _ _ ≫ f)
    {i j : ℤ} {α : Op f} {β : Op g} (ha : α.HasDegree i) (hb : β.HasDegree j) :
    (bind a b e α β).HasDegree (i+j) := by
  rw [bind_apply]
  exact (ha.thenAs (hb.base _) _).post _

end OAI.NumberTheory.Langlands.AG.Op
