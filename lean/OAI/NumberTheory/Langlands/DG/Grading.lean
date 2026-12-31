module

public import OAI.NumberTheory.Langlands.DG.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG



theorem Gr.isInternal (G : Gr) : DirectSum.IsInternal G.piece := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · have h : G.piece = (Module.End.eigenspace G.wt) ∘ (Int.cast : ℤ → ℚ) := by
      ext n x
      exact Module.End.mem_eigenspace_iff.symm
    rw [h]
    exact (Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective
  · apply top_unique
    intro x _
    refine G.ind (fun x => x ∈ iSup G.piece) ?_ ?_ x
    · exact fun n _ h => (le_iSup G.piece n) h
    · exact fun _ _ hx hy => add_mem hx hy

instance (G : Gr) : DirectSum.Decomposition G.piece :=
  G.isInternal.chooseDecomposition _


namespace Gr

@[elab_as_elim] theorem induction {G : Gr} {motive : G → Prop} (x : G)
    (pure : ∀ n y, Deg n y → motive y)
    (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x :=
  G.ind motive pure add x

variable {G : Gr} {α : Type*} [AddCommGroup α] [Module ℚ α]

def lift (f : ∀ n, G.piece n →ₗ[ℚ] α) : G →ₗ[ℚ] α :=
  DirectSum.toModule _ _ _ f ∘ₗ (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

theorem lift_apply (f : ∀ n, G.piece n →ₗ[ℚ] α) {n : ℤ} {x : G} (h : Deg n x) :
    lift f x = f n ⟨x,h⟩ := by
  change DirectSum.toModule _ _ _ f ((DirectSum.decompose G.piece) x) = _
  rw [DirectSum.decompose_of_mem G.piece h, ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]

def signs (G : Gr) (i : ℤ) : G →ₗ[ℚ] G :=
  lift fun n => sign (i*n) • (G.piece n).subtype

theorem signs_apply (i) {n : ℤ} {x : G} (hx : Deg n x) :
    G.signs i x = sign (i*n) • x := by
  rw [signs,lift_apply _ hx]; rfl

theorem ext {f g : G →ₗ[ℚ] α} (h : ∀ n x, Deg n x → f x = g x) : f = g := by
  ext x
  induction x using induction with
  | pure => apply h; assumption
  | add _ _ h k => rw [map_add,map_add,h,k]

end Gr

/-- It suffices to check linear weight identities instead of homogeneity. -/
theorem ofDeg_iff {G H : Gr} {n : ℤ} {f : G →ₗ[ℚ] H} :
    OfDeg n f ↔ ∀ x, H.wt (f x) = (n:ℚ) • f x + f (G.wt x) := by
  constructor
  · intro h x
    induction x using Gr.induction with
    | pure i x hx =>
      rw [h hx,hx,map_smul,Int.cast_add,add_smul]
    | add x y hx hy =>
      rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]; abel
  · intro h i x hx
    rw [Deg,h,hx,map_smul,Int.cast_add,add_smul]

end OAI.NumberTheory.Langlands.DG
