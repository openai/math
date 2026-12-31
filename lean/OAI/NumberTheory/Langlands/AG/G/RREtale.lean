module

public import OAI.NumberTheory.Langlands.AG.RR
public import OAI.NumberTheory.Langlands.AG.FrRoot
public import OAI.NumberTheory.Langlands.AG.Cartesian

/-!
# Étale compatibility of coherent RR
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [Field k] {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y}

namespace G

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k] [QPFlatAPI k]
variable [RootGeoAPI k] [GBasic k] [GRootAPI k] [GPushAPI k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

include p

lemma fr_pull_etale (hf : Etale f) (z : G.all Y) :
    fr Set.univ (pull f _ _ z) = pull f _ _ (fr Set.univ z) := by
  have := RootGeoAPI.qp p X
  have := RootGeoAPI.qp p Y
  have h := hf.bsmooth.flat
  rw [fr_root p, fr_root p, pull_push (hf.rootProj p)
    (RootGeoAPI.proper p Y) h.flat (by exact fun _ hx => hx) (Set.subset_univ _)
    (Set.subset_univ _) (by exact fun _ _ => trivial)]
  congr 1
  induction z using K0.induction with
  | cl M hm =>
    rw [pull_cl h.flat (Set.subset_univ _) hm, root_cl p (hm.pull f (Set.subset_univ _)),
      root_cl p hm, pull_cl (h.base (hf.rootProj p).flip).flat (Set.subset_univ _) (root_coh p hm)]
    rfl
  | _ => simp only [map_zero, map_add, map_smul, *]; rfl

lemma rr_pull_etale [GSplitAPI k] [ChowModelAPI k] [RRFlatAPI k]
    (hf : Etale f) (z : G.all Y) :
    rr X (pull f _ _ z) = (flatOp f).eval (rr Y z) := by
  have h : DegMap (grading Y) (grading X) (-↑(0 : ℕ)) (pull f _ _) := by
    intro i x hx
    simp only [Nat.cast_zero, neg_zero, sub_zero]
    exact mem_eig.mpr (by rw [fr_pull_etale p hf, mem_eig.mp hx, map_smul])
  rw [← rr_pull_part hf.bsmooth.flat, h.part_self (split Y) (split X)]

end G
end OAI.NumberTheory.Langlands.AG
