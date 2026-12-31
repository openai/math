module

public import OAI.NumberTheory.Langlands.AG.EG.Comparison
public import OAI.NumberTheory.Langlands.AG.WK.Genuine

/-! # Genuine representatives via EG -/

public section
namespace OAI.NumberTheory.Langlands.AG.WK
open EG Space Mesh
variable {k : Type} [Field k] {X : Space k} {G : GD X} {s : Set X.Pt}

theorem genuine_of_regular [MeshAPI k] (c : Coh G) (r : Regular G s) :
    genuine G s = ⊤ := by
  have h (y : EG G s) : y ∈ (genuine G s).map (euler c) := by
    induction y using Groth.induction with
    | zero => exact Submodule.zero_mem _
    | add _ _ hi hj => exact Submodule.add_mem _ hi hj
    | smul _ _ hi => exact Submodule.smul_mem _ _ hi
    | cl M m =>
      obtain ⟨N, _, e⟩ := MeshAPI.md_ext c.can (MeshAPI.cart_md c.can m.wet)
      have n : Ok G s N.net := (replete.bij e).mpr m
      obtain ⟨P, p, R⟩ := r.resolution c (CD.good_single (c.wide s) n 0)
      refine ⟨WK.of P p, Submodule.subset_span ⟨⟨P,p⟩, ⟨⟨N,n.fp,n.supp,R⟩⟩, rfl⟩, ?_⟩
      obtain ⟨_,_,i⟩ := R
      rw [euler_of, Groth.euler_qi (c.wide s) (c.good p) i, Groth.euler_single replete n]
      exact Groth.eq n m e
  refine top_unique fun x _ => ?_
  obtain ⟨w,m,e⟩ := h (euler c x)
  exact (r.bijective c).1 e ▸ m

end OAI.NumberTheory.Langlands.AG.WK
