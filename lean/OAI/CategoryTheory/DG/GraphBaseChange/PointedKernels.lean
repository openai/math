import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.DG.BarBaseChange

/-!
A strict Beck–Chevalley square identifies the two pointed kernel composites.
-/

/-! `BeckChevalley` of a strict square gives the equation of *pointed* kernels. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory BigradedDG.Morita.Pointed OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] tensor Cochain.coh

namespace DG.GraphBaseChange
variable {A B C D : DG.DGCat} {s : A ⟶ B} {t : A ⟶ C}
  {i : B ⟶ D} {j : C ⟶ D} {k : A ⟶ D}

private lemma graphMap_mark (h : s ≫ i = k) (a) :
    (graphMap h).mapCohomology ((graph s).mark a) = transportId D (object_eq h a) := by
  cases h
  exact Cochain.cl_congr _ (i.map_unit (s.obj a))

private abbrev cographMark (t : A ⟶ C) (a) : (cograph t).cohomology (t.obj a) a :=
  (Morita.IndexedCategory.ofCategory C).diagonalUnit (t.obj a)

private lemma barMap_mark (h : s ≫ i = t ≫ j) (a) :
    (barMap h).mapCohomology (cographMark t a ⋈ (graph s).mark a) = transportId D
      (object_eq h a) := by
  rw [barMap, Morita.BalancedPairing.barPairing]
  refine Eq.trans ?_ (graphMap_mark h a)
  exact Cochain.cl_congr _ (by
    rw [barBarAugmentation_pairing, j.map_unit, (Morita.IndexedCategory.ofCategory D).id_comp]
    rfl)

private lemma transportId_mark (j : C ⟶ D) (y z) (e : j.obj y = z) :
    transportId D e.symm = PointedFunctor.castR e ((graph j).mark y) := by
  subst z
  rfl

end DG.GraphBaseChange

lemma BigradedDG.Morita.Pointed.KernelClass.eq_of_MM_comp
    {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
      {C : Morita.IndexedCategory K}
    {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C} {i j k}
    {t : P.cohomology i j} {s : Q.cohomology j k} {r : R.cohomology i k}
    (gt : Morita.Homogeneous 0 t) (gs : Morita.Homogeneous 0 s) (gr : Morita.Homogeneous 0 r)
    (f : Morita.BimoduleMap (P ⊚ Q) R) (b : f.QuasiIso)
    (h : f.mapCohomology (t ⋈ s) = r) :
    (Morita.PointedBimodule.mk P t gt).kernelClass ≫ᶜ
      (Morita.PointedBimodule.mk Q s gs).kernelClass =
      (Morita.PointedBimodule.mk R r gr).kernelClass :=
  (comp_mk gt gs).symm.trans <|
  eq_of ⟨f.toDerivedIso b, (Morita.BimoduleMap.toDerivedIso_h ..).trans h⟩

namespace DG.GraphBaseChange
variable {A B C D : DG.DGCat} {s : A ⟶ B} {t : A ⟶ C}
  {i : B ⟶ D} {j : C ⟶ D}

private lemma back_graph (t : A ⟶ C) (a) :
    ((graph t).pointed a).rightAdjoint =
      (Morita.PointedBimodule.mk (cograph t) (cographMark t a)
          ((Morita.IndexedCategory.ofCategory C).one_degree _)).kernelClass :=
  PointedFunctor.rightAdjoint_strict (strict t) a

private abbrev pointedGraph (j : C ⟶ D) (y z) (e : j.obj y = z) :=
  PointedFunctor.pointedGraph ⟨C.bundled, y⟩ ⟨D.bundled, z⟩ (graph j) e

private lemma pointed (h : s ≫ i = t ≫ j) (b : (barMap h).QuasiIso) (a)
    (e : j.obj (t.obj a) = i.obj (s.obj a)) :
    ((graph t).pointed a).rightAdjoint ≫ᶜ ((graph s).pointed a).kernel =
      (pointedGraph j _ _ e).kernelClass ≫ᶜ ((graph i).pointed (s.obj a)).rightAdjoint := by
  rw [back_graph, PointedFunctor.kernel_pointedFunctor]
  refine Eq.trans ?_ (PointedFunctor.rightAdjoint_restrict (strict i) _ (pointedGraph j _ _ e)).symm
  exact KernelClass.eq_of_MM_comp (k := s.obj a) (i := t.obj a) (j := a) (Q := graphModule s)
    (R := restrictedDiag j i)
    (s := (graph s).mark a) (r := PointedFunctor.castR (P := graphModule j) e ((graph j).mark (t.obj a)))
    (t := cographMark t a) ((Morita.IndexedCategory.ofCategory C).one_degree (t.obj a))
    ((graph s).degree_mark a) (pointedGraph j _ _ e).point_degree _ b
    ((barMap_mark h a).trans (transportId_mark j _ _ e))

lemma pointed_eq (h : s ≫ i = t ≫ j) (w : (barMap h).QuasiIso)
    (a : A.Obj) (b : B.Obj) (c : C.Obj) (d : D.Obj)
    (hs : s.obj a = b) (ht : t.obj a = c)
    (hi : i.obj b = d) (hj : j.obj c = d) :
    (PointedFunctor.strict ⟨A.bundled, a⟩ ⟨C.bundled, c⟩ t ht).rightAdjoint ≫ᶜ
      (PointedFunctor.strict ⟨A.bundled, a⟩ ⟨B.bundled, b⟩ s hs).kernel =
    (PointedFunctor.strict ⟨C.bundled, c⟩ ⟨D.bundled, d⟩ j hj).kernel ≫ᶜ
      (PointedFunctor.strict ⟨B.bundled, b⟩ ⟨D.bundled, d⟩ i hi).rightAdjoint := by
  conv => rhs; lhs; rw [PointedFunctor.strict, PointedFunctor.kernel_of]
  cases hs; cases ht; cases hi
  exact pointed h w a hj

end DG.GraphBaseChange

lemma DG.BeckChevalley.pointed [BarBaseChange] {A B C D : PointedCategory}
    {s : A.dgc ⟶ B.dgc} {t : A.dgc ⟶ C.dgc}
    {i : B.dgc ⟶ D.dgc} {j : C.dgc ⟶ D.dgc}
    (w : BeckChevalley s t i j)
    (hs : s.obj A.basepoint = B.basepoint) (ht : t.obj A.basepoint = C.basepoint)
    (hi : i.obj B.basepoint = D.basepoint) (hj : j.obj C.basepoint = D.basepoint) :
    (PointedFunctor.strict A C t ht).rightAdjoint ≫ᶜ (PointedFunctor.strict A B s hs).kernel =
      (PointedFunctor.strict C D j hj).kernel ≫ᶜ (PointedFunctor.strict B D i hi).rightAdjoint :=
  GraphBaseChange.pointed_eq _ w.barMap_quasi _ _ _ _ hs ht hi hj

end

end OAI.CategoryTheory
