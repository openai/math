module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine
public import OAI.NumberTheory.BSD.C06.Lex.Grid
public import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Scope renaming helpers

We use `RenameEq s t f` as the standard hypothesis describing a renaming
between named scopes. In particular we can use it to relabel a module,
producing a module on a specified target scope.

The induced matrix is `graphW s f` and the reverse matrix is
`(graphW s f).adj`; these are mutual inverses on the scopes.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open scoped ComplexOrder

structure RenameEq (s t : Scope) (f : Axis → Axis) : Prop extends Renames s f where
  image : s.image f = t

variable {s t u : Scope} {f g : Axis → Axis}

theorem Renames.eqImage (h : Renames s f) : RenameEq s (s.image f) f :=
  ⟨h,rfl⟩

namespace RenameEq

theorem refl (s : Scope) : RenameEq s s id := ⟨.id _,Finset.image_id⟩

theorem trans (h : RenameEq s t f) (k : RenameEq t u g) : RenameEq s u (g ∘ f) :=
  ⟨.comp (by rw [h.image]; exact k.toRenames) h.toRenames,
   by rw [← Finset.image_image, h.image, k.image]⟩

variable (h : RenameEq s t f)
include h

theorem congr (e : Set.EqOn f g s) : RenameEq s t g :=
  ⟨h.toRenames.congr (fun _ hi => e hi),
   (Finset.image_congr (fun _ hi => e hi)).symm.trans h.image⟩

theorem mem {i : Axis} (hi : i ∈ s) : f i ∈ t := by
  rw [← h.image]
  exact Finset.mem_image_of_mem _ hi

theorem surj {j : Axis} (hj : j ∈ t) : ∃ i ∈ s, f i = j :=
  Finset.mem_image.mp (by rwa [h.image])

def rev (_h : RenameEq s t f) : Axis → Axis := Function.invFunOn f s

theorem leftInv {i : Axis} (hi : i ∈ s) : h.rev (f i) = i :=
  h.inj.leftInvOn_invFunOn hi

theorem rightInv {j : Axis} (hj : j ∈ t) : f (h.rev j) = j := by
  obtain ⟨i,hi,rfl⟩ := h.surj hj
  rw [h.leftInv hi]

theorem symm : RenameEq t s h.rev where
  toRenames := by
    unfold rev
    rw [← h.image]
    exact h.toRenames.inv
  image := by
    calc
      _ = (s.image f).image h.rev := by rw [h.image]
      _ = s.image id := (Finset.image_image).trans (Finset.image_congr fun _ hi => h.leftInv hi)
      _ = s := Finset.image_id

theorem allDiv (e : AllDiv s) : AllDiv t := by
  rw [← h.image]
  exact e.image h.toRenames

theorem graph_on : (graphW s f).On s t :=
  .graph fun _ hi => h.mem hi

theorem adj_graph : (graphW s f).adj = graphW t h.rev := by
  ext1 j i
  rw [FMat.adj_apply, FMat.graph_apply, FMat.graph_apply]
  have iff : (i ∈ s ∧ f i = j) ↔ (j ∈ t ∧ h.rev j = i) := by
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨h.mem hi, h.leftInv hi⟩
    · rintro ⟨hj, rfl⟩
      exact ⟨h.symm.mem hj, h.rightInv hj⟩
  simp [iff]

theorem graph_comp (g : Axis → Axis) :
    graphW s f * graphW t g = graphW s (g ∘ f) :=
  FMat.graph_mul_graph (fun _ hi => h.mem hi) g

theorem mul_adj : graphW s f * (graphW s f).adj = projW s :=
  FMat.graph_mul_adj_self h.inj

theorem adj_mul : (graphW s f).adj * graphW s f = projW t := by
  have e := h.symm.mul_adj
  rwa [← h.adj_graph, FMat.adj_adj] at e

variable {W : Width}

theorem goodSubst_adj : GoodSubst (graphW s f).adj := by
  rw [h.adj_graph]
  exact h.symm.goodSubst

theorem pullOK_adj {i j : Bool} : PullOK i j (graphW s f).adj W := by
  rw [h.adj_graph]
  exact h.symm.pullOK

theorem pull_valid (v : GoodWidthIn s W) : GoodWidthIn t (pullW (graphW s f) W) := by
  rw [← h.image]
  exact v.rename h.toRenames

theorem adj_valid (v : GoodWidthIn t W) : GoodWidthIn s (pullW (graphW s f).adj W) := by
  rw [h.adj_graph]
  exact h.symm.pull_valid v

theorem pull_pd (p : W.PD s) : (pullW (graphW s f) W).PD t :=
  p.conj_of_left_inverse h.graph_on h.adj_mul

theorem adj_pd (p : W.PD t) : (pullW (graphW s f).adj W).PD s :=
  p.conj_of_left_inverse h.graph_on.adj h.mul_adj

theorem adj_pull (v : W.In s) : pullW (graphW s f).adj (pullW (graphW s f) W) = W := by
  rw [pullW_pullW,h.mul_adj,pullW_proj,v.restrict_eq]

theorem pull_adj (v : W.In t) : pullW (graphW s f) (pullW (graphW s f).adj W) = W := by
  rw [pullW_pullW,h.adj_mul,pullW_proj,v.restrict_eq]

theorem pull_proj : pullW (graphW s f) (projW s) = projW t := by
  rw [pullW, FMat.star_eq_adj, h.graph_on.adj.2.mul_proj, h.adj_mul]

theorem adj_proj : pullW (graphW s f).adj (projW t) = projW s := by
  rw [h.adj_graph, h.symm.pull_proj]

theorem adj_sq {i : Axis} (hi : i ∈ s) : pullW (graphW s f).adj (f i).sq = i.sq := by
  rw [h.adj_graph,pullW_graph_sq (h.mem hi), h.leftInv hi]

theorem adj_row {i : Axis} (hi : i ∈ s) : (graphW s f).adj.vecMul (f i).row = i.row := by
  rw [h.adj_graph,Axis.row_vecMul_graph _ (h.mem hi), h.leftInv hi]

theorem pull_diagonal (d : DiagonalWidthIn s W) :
    DiagonalWidthIn t (pullW (graphW s f) W) := by
  rw [← h.image]
  exact d.rename h.toRenames

theorem adj_diagonal (d : DiagonalWidthIn t W) :
    DiagonalWidthIn s (pullW (graphW s f).adj W) := by
  rw [h.adj_graph]
  exact h.symm.pull_diagonal d

theorem roundSubst_adj : RoundSubst (graphW s f).adj := by
  rw [h.adj_graph]
  exact h.symm.roundSubst

@[implicit_reducible]
def affine : WidthAffine t s :=
  .linear h.roundSubst_adj h.graph_on.adj

@[simp] theorem affine_A : h.affine.A = (graphW s f).adj := rfl

@[simp] theorem affine_T : h.affine.T = 0 := rfl

@[simp] theorem affine_wt (W) : h.affine.wt W = pullW (graphW s f).adj W := rfl

theorem affine_trans (k : RenameEq t u g) :
    (h.trans k).affine = k.affine.trans h.affine := by
  apply WidthAffine.ext
  · simp only [affine_A, WidthAffine.trans_A, ← h.graph_comp, FMat.adj_mul]
  · intro W
    simp only [affine_wt, WidthAffine.trans_wt, ← h.graph_comp, FMat.adj_mul, pullW_pullW]

theorem affine_congr (k : RenameEq s t g) (e : Set.EqOn f g s) :
    h.affine = k.affine := by
  have g' : graphW s f = graphW s g :=
    Finset.sum_congr rfl (fun i hi => by rw [e hi])
  exact WidthAffine.ext (by simp only [affine_A,g']) fun _ => by simp only [affine_wt,g']

omit h in
theorem affine_refl_A (s : Scope) : (refl s).affine.A = projW s := by
  exact FMat.adj_proj _

theorem affine_trans_symm :
    h.symm.affine.trans h.affine = (refl s).affine :=
  (h.affine_trans h.symm).symm.trans (affine_congr _ _ fun _ hi => h.leftInv hi)

theorem affine_symm_trans :
    h.affine.trans h.symm.affine = (refl t).affine :=
  (h.symm.affine_trans h).symm.trans (affine_congr _ _ fun _ hi => h.rightInv hi)

theorem affine_symm_A : h.symm.affine.A = graphW s f := by
  rw [affine_A, ← h.adj_graph, FMat.adj_adj]

theorem affine_symm_wt (W) : h.symm.affine.wt W = pullW (graphW s f) W := by
  rw [affine_wt, ← h.adj_graph, FMat.adj_adj]

end RenameEq
end OAI.NumberTheory.BSD
