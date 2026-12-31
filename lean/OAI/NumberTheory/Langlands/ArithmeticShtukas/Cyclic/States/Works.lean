module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Equivariance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-!
# Kernel-compatible morphisms

Working over the fiber, consider equivariant matrix-valued functions
that carry the kernel of `T` into itself, even after allowing a
spectator tensor factor (`Works`). Constant intertwiners and universal
arrows do so; we check tensor stability too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
universe u
variable {n : ℕ} {E : Type} {O : Coordinate n E} {θ : Equiv.Perm E}
  {s : D n E ℂ} {S : Cycles.{u} n E θ} {Φ : S.space []}
  {A B C A' B' : Word n E}

namespace States
variable (t : States S Φ (O.point θ s))

def Preserves (f : Mat A B (O.Fiber θ s)) : Prop :=
  ∀ u, t.T A u = 0 → t.T B (f * u) = 0

abbrev Iden (W : Word n E) : Mat W W (O.Fiber θ s) := 1

structure Works (f : Mat A B (O.Fiber θ s)) : Prop where
  equi : Equivariant O θ s f
  stable (W) : t.Preserves (tensor (Iden W) f)

lemma preserves_extend {f : Mat A B ℂ} (hf : Intertwines f) : t.Preserves (extend _ f) := by
  intro u h
  rw [← t.T_mul hf,h,map_zero]

lemma works_extend {f : Mat A B ℂ} (hf : Intertwines f) : t.Works (extend _ f) where
  equi := hf.equivariant _ _ _
  stable W := by
    rw [Iden,← extend_one,← extend_tensor]
    exact t.preserves_extend (intertwines_one.tensor hf)

lemma preserves_swap : t.Preserves (swap A B) := by
  have := t.preserves_extend (intertwines_swap (A := A) (B := B))
  rwa [extend,map_swap] at this

variable {t}

lemma Preserves.mul {f : Mat B C _} {g : Mat A B _} (hf : t.Preserves f) (hg : t.Preserves g) :
    t.Preserves (f * g) := by
  intro u h
  rw [Matrix.mul_assoc]
  exact hf _ (hg _ h)

lemma Works.mul {f : Mat B C _} {g : Mat A B _} (hf : t.Works f) (hg : t.Works g) :
    t.Works (f * g) where
  equi := hf.equi.mul hg.equi
  stable W := by
    have := (hf.stable W).mul (hg.stable W)
    rwa [tensor_mul,Iden,one_mul] at this

lemma Works.add {f g : Mat A B _} (hf : t.Works f) (hg : t.Works g) :
    t.Works (f + g) where
  equi := hf.equi.add hg.equi
  stable W u h := by rw [tensor_add,Matrix.add_mul,map_add,hf.stable W _ h,hg.stable W _ h,add_zero]

lemma Works.smul {f : Mat A B _} (hf : t.Works f) (c : ℂ) :
    t.Works (c • f) where
  equi := hf.equi.smul c
  stable W u h := by
    rw [← algebraMap_smul (O.Fiber θ s) c, tensor_smul,algebraMap_smul,Matrix.smul_mul,
      map_smul,hf.stable W _ h,smul_zero]

lemma Preserves.cast {f : Mat A B _} (h : t.Preserves f) (a : A' = A) (b : B' = B)
    {g : Mat A' B' _} (e : ∀ i j, f (Idxs.cast b i) (Idxs.cast a j) = g i j) : t.Preserves g := by
  subst A B
  rwa [← show f = g from Matrix.ext e]

lemma Works.preserves {f : Mat A B _} (hf : t.Works f) : t.Preserves f := by
  refine (hf.stable []).cast (A' := A) (B' := B) rfl rfl (fun i j => ?_)
  have e {W : Word n E} (k : Idxs W) :
      Idxs.cast (show W = [] ++ W from rfl) k = (.empty ⊕ₜ k) :=
    Idxs.coords_injective (by rw [Idxs.coords_cast,Idxs.coords_join]; rfl)
  rw [e,e,tensor_apply,Iden,Matrix.one_apply_eq,one_mul]

private lemma peel {W V : Word n E} (w) (v) (a : Idxs A) :
    Idxs.cast (List.append_assoc W V A).symm (w ⊕ₜ (v ⊕ₜ a)) = ((w ⊕ₜ v) ⊕ₜ a) :=
  Idxs.coords_injective (by simp)

lemma Works.left {f : Mat A B _} (hf : t.Works f) (V) :
    t.Works (tensor (Iden V) f) where
  equi := by
    refine Equivariant.tensor ?_ hf.equi
    rw [Iden,← extend_one]
    exact intertwines_one.equivariant _ _ _
  stable W := by
    refine (hf.stable (W++V)).cast (List.append_assoc ..).symm
      (List.append_assoc ..).symm (fun i j => ?_)
    obtain ⟨w,i,rfl⟩ := split i
    obtain ⟨w',j,rfl⟩ := split j
    obtain ⟨v,i,rfl⟩ := split i
    obtain ⟨v',j,rfl⟩ := split j
    rw [peel,peel,tensor_apply,tensor_apply,tensor_apply,Iden,← tensor_one,tensor_apply,mul_assoc]

variable (t)

lemma works_swap : t.Works (swap A B) := by
  have := t.works_extend (intertwines_swap (A := A) (B := B))
  rwa [extend,map_swap] at this

private lemma through (f : Mat A B (O.Fiber θ s)) (g : Mat A' B' _) :
    swap B B' * (tensor f g * swap A' A) = tensor g f := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨x,y,rfl⟩ := split i
  obtain ⟨x',y',rfl⟩ := split j
  rw [swap_mul_apply,mul_swap_apply,tensor_apply,tensor_apply,mul_comm]

lemma works_arrow : t.Works (arrow θ A (O.point θ s)) where
  equi := equivariant_arrow _ _ _
  stable W := by
    have h : t.Preserves (turn θ W A (O.point θ s)) := by
      intro u e
      rw [← t.T_rotate,e,map_zero]
    rw [← through]
    exact t.preserves_swap.mul h

variable {t}

lemma Works.tensor_right {f : Mat A B _} {g : Mat A' B' _}
    (hf : t.Works f) (hg : t.Works g) : t.Works (tensor f g) := by
  have h : t.Works (tensor f (Iden B')) := by
    rw [← through]
    exact t.works_swap.mul ((hf.left B').mul t.works_swap)
  have := h.mul (hg.left A)
  simpa only [tensor_mul,Iden,Matrix.one_mul,Matrix.mul_one] using this

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.States
