module

public import OAI.NumberTheory.Langlands.AG.Lyn.Graph
public import OAI.NumberTheory.Langlands.AG.NormalDefs
import OAI.AlgebraicGeometry.Langlands.PencilDegree
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.ImClosed

/-! # Degree obstruction via a pencil -/

public section

namespace OAI.NumberTheory.Langlands.AG.Pencil

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory Space QC

open scoped Polynomial

variable {k K : Type} [CommRing k] [Field K] [Algebra k K]

local notation "F" => CommAlgCat.of k K
local notation "S" => Spec F

variable [LynFacts] {X : Space k} [IrreducibleSpace X.Pt]

theorem dvd (hn : NormalP X)
    {g : X ⟶ Lyn S} (hg : FiniteMap g)
    {x : S ⟶ X} (hx : x ≫ g = Lyn.graph 0 0) (hc : ClosedImm x)
    (hd : Dense ((imIdeal (Lyn.graph 0 0)).pull g).good)
    {a n : ℕ} (I J : QIdeal X)
    (e : (imIdeal (Lyn.graph 0 0)).pull g = imIdeal x ^ a * I ^ n)
    (f : (imIdeal (Lyn.graph 0 (Sec.ofHom (𝟙 _)))).pull g = J ^ n) :
    n ∣ a := by
  obtain ⟨A,φ,i,sq⟩ := hg.affine.exists_sq (Bar.ofSpec F ≫ Lyn.chart S 0)
  obtain ⟨y,rfl⟩ : ∃ y, ofPoint y = i := (pointEquiv _ _).surjective i
  have hi := ((OpenImm.of_isIso _).comp ((Lyn.facts S).chart_open 0)).base sq.flip
  obtain ⟨u,eu,r⟩ := sq.exists_lift x (Bar.lift (𝟙 S) 0 ≫ inv (Bar.ofSpec _))
    (by rw [hx, Category.assoc, IsIso.inv_hom_id_assoc]; rfl)
  obtain ⟨ψ,rfl⟩ := Spec.map_surjective u
  have := hi.mono
  have ex := (imIdeal.defines hc).val_ker y
    (IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans eu.symm⟩)
  have ne : Nonempty (Spec A).Pt :=
    ⟨ptMap (Spec.map ψ) ((ptSpec F).symm ⊥)⟩
  have := hi.pt.preirreducibleSpace
  have : IrreducibleSpace (Spec A).Pt := ⟨ne⟩
  have := (hn.openImm hi).domain inferInstance
  have := (hn.openImm hi).integrallyClosed
  have ey : g.app y = (Lyn.chart S 0).app ((Bar.ofSpec F).app φ) := by
    apply (pointEquiv _ _).injective
    change ofPoint _ = ofPoint _
    erw [← ofPoint_comp, sq.w, ← ofPoint_comp, ← ofPoint_comp, Category.assoc]
    rfl
  have e₀ : ((imIdeal (Lyn.graph 0 0)).pull g).val y = Ideal.span {φ Polynomial.X} := by
    rw [QIdeal.val_pull, ey,Lyn.graph_val,Sec.eval_zero, sub_zero]
    rfl
  apply PencilDegree.dvd (K := K) φ.hom.toRingHom ψ.hom.toRingHom ((finiteMap_spec φ).mp (hg.base sq))
    _ _ (I.val y) (J.val y)
  · rw [e,QIdeal.val_mul,QIdeal.val_pow,QIdeal.val_pow,ex] at e₀
    exact e₀.symm
  · rw [← QIdeal.val_pow, ← f, QIdeal.val_pull, ey, Lyn.graph_val]
    rfl
  · have he : Bar.C F ≫ φ ≫ ψ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, r, ← Bar.ofSpec_π,
        Category.assoc, IsIso.inv_hom_id_assoc]
      rfl
    exact fun c => ⟨Bar.C F c, congrArg (fun h : F ⟶ F => h c) he⟩
  · obtain ⟨z,hz⟩ := (hd.preimage hi.isOpenMap).nonempty
    obtain ⟨p,hp⟩ := (range_ptMap_ofPoint y).le ⟨z,rfl⟩
    intro h
    exact (QIdeal.mem_good _ y p).mp (hp.symm ▸ hz) ((e₀.trans h).le.trans bot_le)

end OAI.NumberTheory.Langlands.AG.Pencil
