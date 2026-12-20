module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualCore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairAdj
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.WeilCriterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Degree of the adjoint

The Weil criterion bounds the degree of each adjoint by that of
the original. For quasi-inverse isogenies the two bounds multiply
to equalities, because a given multiplication has the same degree
on any two isogenous abelian varieties.
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable [RigidTheory]

public lemma AbVar.mul_scheme [DualExistence] {S : Scheme.{0}} [IsLocallyNoetherian S]
    {A : AGp S} (h : A.AbVar) (n : ℕ) (hn : n ≠ 0) :
    Isogeny (n • 𝟙 A) := by
  apply IsogenyTheory.of_fibers h h
  intro k _ u
  rw [(comm_baseChange _ u).unique ((A.cart u).comm_id.natural_multiple n)]
  exact (h.baseChange u).mul_k n hn

variable {k : Type} [Field k] {A D B E : AGp (Sp k)}
  {P : Bi A D} {Q : Bi B E} {f : A ⟶ B} {g : E ⟶ D}

public lemma IsDual.adj_exists_core (p : IsDual A D P) (q : IsDual B E Q) (f : A ⟶ B) :
    ∃ g, PairAdj P Q f g := by
  have := q.right.geo
  obtain ⟨g,hg,-⟩ := Bi.Rep.universal p.rep _ (q.bi_core.pull f (𝟙 _))
  exact ⟨g,PairAdj.iff_pull.mpr hg⟩

omit [RigidTheory] in
public lemma Isogeny.degree_kernel {H : AGp (Sp k)} {i : H ⟶ A}
    (hf : Isogeny f) (hi : IsKernel i f) (x : Sp k) :
    f.degree = H.alg.π.finrank x := by
  rw [Hom.degree,hf.rank_kernel hi]; exact congrArg _ (Subsingleton.elim ..)

open Limits in
lemma degree_le (p : IsDual A D P) (q : IsDual B E Q)
    (h : PairAdj P Q f g) (hf : Isogeny f) (hg : Isogeny g) :
    g.degree ≤ f.degree := by
  have := hg.finite_kernel
  have := hg.flat_kernel
  have := (isKernel_ι g).closed
  have le := (Bi.weil_criterion (isKernel_ι f) hf p.left
    (h.killed p.bi_core (isKernel_ι g))
    (fun _ => Bi.Faithful.faithfulAt (Bi.Faithful.pull_right q.faithful _) _)).1
  rw [hg.degree_kernel (isKernel_ι g) default,hf.degree_kernel (isKernel_ι f) default]
  exact le _

variable [DualExistence]

public lemma IsDual.degree_n (p : IsDual A D P) (n : ℕ) (hn : n ≠ 0) :
    (n • 𝟙 A).degree = (n • 𝟙 D).degree := by
  obtain ⟨f,hf⟩ := p.exists_isogeny
  apply Nat.eq_of_mul_eq_mul_right hf.degree_pos
  rw [← (p.left.mul_k n hn).degree_comp hf,mul_comm,
    ← hf.degree_comp (p.right.mul_k n hn), Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp,Category.comp_id]

omit [RigidTheory] [DualExistence] in
public lemma Isogeny.of_comp_before {l : B ⟶ A} (p : A.Good) (q : B.Good)
    (h : Isogeny (l ≫ f)) (dim : A.dim ≤ B.dim) :
    Isogeny f := by
  have := h.surj
  rw [comp_alg,SFT.comp_hom] at this
  exact p.isogeny_of_surj q _ ⟨Function.Surjective.of_comp (g := l.alg.hom)
    (l.alg.hom ≫ f.alg.hom).surjective⟩ dim

public lemma PairAdj.isogeny_degree (p : IsDual A D P) (q : IsDual B E Q)
    (h : PairAdj P Q f g) (hf : Isogeny f) :
    Isogeny g ∧ g.degree = f.degree := by
  obtain ⟨n,l,hn,fa,fb⟩ := IsogenyTheory.quasiInv hf
  obtain ⟨m,k⟩ := q.adj_exists_core p l
  have gd : m ≫ g = n • 𝟙 D :=
    PairAdj.unique p.faithful (h.comp k) (fa.symm ▸ PairAdj.adj_n p.bi_core n)
  have ge : g ≫ m = n • 𝟙 E :=
    PairAdj.unique q.faithful (k.comp h) (fb.symm ▸ PairAdj.adj_n q.bi_core n)
  have ab := hf.dim p.left.toGood q.left.toGood
  have de : D.dim = E.dim := by rw [DualExistence.dim p,DualExistence.dim q,ab]
  have hl : Isogeny l := Isogeny.of_comp_before (l := f) q.left.toGood p.left.toGood
    (by rw [fa]; exact p.left.mul_k n hn) ab.ge
  have hg : Isogeny g := Isogeny.of_comp_before (l := m) q.right.toGood p.right.toGood
    (by rw [gd]; exact p.right.mul_k n hn) de.ge
  have hm : Isogeny m := Isogeny.of_comp_before (l := g) p.right.toGood q.right.toGood
    (by rw [ge]; exact q.right.mul_k n hn) de.le
  refine ⟨hg, (degree_le p q h hf hg).antisymm ?_⟩
  apply le_of_mul_le_mul_right _ hl.degree_pos
  rw [← hf.degree_comp hl,fa,p.degree_n n hn,← gd,hm.degree_comp hg,mul_comm]
  exact Nat.mul_le_mul_left _ (degree_le q p k hl hm)

end OAI.NumberTheory.Transcendence.AGp
