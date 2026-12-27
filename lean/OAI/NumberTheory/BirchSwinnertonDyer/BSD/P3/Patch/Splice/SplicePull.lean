module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kernel

/-! Splices pull back along any affine reindexing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

open BSD.P2
namespace Splice

variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] (τ : TMap T U) (N : Net I T)
variable {s : Type} [Fintype s] [DecidableEq s]
variable {F G : U ⥤ C ⥤ Obj P} {u : Skylight (N.push τ) F} {v : Skylight (N.push τ) G}
variable {B : Grid I N.P s}
variable (η : Splice u v B)

theorem patch_pull (k) (hk : B.Clears k) (r) :
    IsPatch ((Skylight.pull τ N u).eval r) B k
      (testCol (fun a => (η.out k hk a).reindex (e := (N.cost k).val) τ.functor
        (fun x => (N.add_cost τ k x).ge)) (Obj.eval r)) := by
  exact η.patchAffine τ N k hk r

/-- Pull a splice back to the affine twists. -/
def pull : Splice (Skylight.pull τ N u) (Skylight.pull τ N v) B where
  out k hk a := (η.out k hk a).reindex τ.functor (fun x => (N.add_cost τ k x).ge)
  relax_out h hk a := by
    rw [← η.relax_out h hk a]
    rfl
  respects_out k hk a := (η.respects_out k hk a).reindex τ N _
  patch := η.patch_pull τ N

theorem out_pull (k hk a) :
    (η.pull τ N).out k hk a = (η.out k hk a).reindex τ.functor
      (fun x => (N.add_cost τ k x).ge) := rfl

theorem out_pull_app (k hk a x y h) :
    ((η.pull τ N).out k hk a).app x y h = (η.out k hk a).app (τ x) (τ y)
      ((N.add_cost τ k x).ge.trans (τ.monotone h)) := rfl

theorem back_pull (l hl a) :
    (η.pull τ N).back l hl a = (η.back l hl a).reindex τ.functor
      (fun x => (N.add_cost τ l x).ge) := by
  obtain ⟨k,hk⟩ := B.clear
  refine (η.pull τ N).out_cancel k hk fun b => ?_
  rw [back_out]
  apply Sat.ext
  intro x y h
  have h₁ := (N.add_cost τ l x).ge
  have h₂ := (N.add_cost τ k (x + N.cost l)).ge.trans
    (τ.monotone (show x + N.cost l + (N.cost k).val ≤ y from by rwa [add_assoc]))
  change _ = (η.back l hl a).app _ _ h₁ ≫ (η.out k hk b).app _ _ h₂
  rw [← Sat.comp_app, back_out]
  split <;> rfl
  rw [← add_assoc]; exact (add_le_add_left h₁ _).trans h₂

theorem back_pull_app (l hl a x y h) :
    ((η.pull τ N).back l hl a).app x y h = (η.back l hl a).app (τ x) (τ y)
      ((N.add_cost τ l x).ge.trans (τ.monotone h)) := by
  rw [back_pull]; rfl

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
