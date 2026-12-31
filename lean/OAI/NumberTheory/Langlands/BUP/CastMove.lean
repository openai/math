module

public import OAI.NumberTheory.Langlands.BUP.Cast
public import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Action data into a cast -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open DG
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {N : Ac.{0}} [Tensor N] {K : BUP U C} [Stable K.pre]
    {s : ∀ i, Performance (C i) N}
    (k : K.Cast s)
    {D : Ac.{0}} {t : ActionA D N} {F : AF D K.pre.triCat.ac}
    (m : ∀ i, t.ModData (s i).action (F.seq (K.evalAF i)))

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

include m
lemma jointMove : Nonempty (t.ModData k.pre.action F) := by
  let n i := (k.eval i).modData
  have h x a : ∃ g : IsoA (k.pre.action (F x) a) (F (t x a)),
      ∀ i, ((n i).move _ _).hom ≫ₐ (K.evalAF i).map g.hom = ((m i).move x a).hom := by
    let v i := ((n i).move (F x) a).symm.trans ((m i).move x a)
    let g : Mor (k.pre.action (F x) a) (F (t x a)) :=
      K.pre.triCat.packMor (K.hom fun i => (v i).hom)
    have e i : (K.evalAF i).map g = (v i).hom := K.eval_hom ..
    have : g.IsIso := K.eval_iso fun i => (e i).symm ▸ (v i).hom_isIso
    refine ⟨this.iso,fun i => ?_⟩
    change _ ≫ₐ (K.evalAF i).map g = _
    rw [e,show (v i).hom = _ from IsoA.trans_hom _ _,IsoA.symm_hom,raₐ% IsoA.hom_inv]
  choose g e using h
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro x y a b f l
    apply K.eval_ext
    intro i
    apply ((n i).move (F x) a).hom_isIso.cancel_left.mp
    rw [AF.map_seq,AF.map_seq,raₐ% e,← raₐ% (n i).natural,e]
    exact (m i).natural f l
  · intro x a b
    apply K.eval_ext
    intro i
    apply ((n i).move _ _).hom_isIso.cancel_left.mp
    have : ((s i).action.map ((n i).move (F x) a).hom (aid b)).IsIso :=
      ((s i).action.right b).map_isIso (IsoA.hom_isIso _)
    apply this.cancel_left.mp
    rw [AF.map_seq,AF.map_seq,AF.map_seq,raₐ% (n i).assoc,
      ← raₐ% (n i).natural, ← raₐ% (s i).action.map_seq,e,
      raₐ% e,e,Mor.aid_seq]
    exact (m i).assoc x a b
  · intro x
    apply K.eval_ext
    intro i
    apply ((n i).move _ _).hom_isIso.cancel_left.mp
    rw [AF.map_seq,raₐ% e,(n i).unit]
    exact (m i).unit x

end OAI.NumberTheory.Langlands.BUP
