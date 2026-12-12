import OAI.CategoryTheory.BigradedDG.Morita.DerivedEvaluation
import OAI.CategoryTheory.DG.DerivedHom.Interchange

/-!
External tensor products of pointed bimodules commute with composition up to pointed equivalence.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG DG.DerivedBimodule

open DG.DerivedHom

variable {I J K I' J' K' : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'}
variable {i : I} {j : J} {k : K} {i' : I'} {j' : J'} {k' : K'} {e : Bool}

namespace BigradedDG.Morita.PointedZigzag

variable {P P' : PointedBimodule A B i j}

lemma derived_isIso (p : PointedZigzag e P P') (h : e = true) : IsIso p.map.derivedHom := by
  cases h; infer_instance

def realize (d : DerivedHom P.bimodule P'.bimodule) (mark : fiberH d P.point = P'.point)
    (iso : e = true → IsIso d) :
    PointedZigzag e P P' := by
  let p : PointedMap P P' := ⟨d.zigzag, by rw [DerivedHom.zigzag_h, mark]⟩
  cases e
  · exact p
  · have := iso rfl
    refine p.upgrade fun i j => ?_
    change Function.Bijective (fun x : P.bimodule.cohomology i j => d.zigzag.cohomMap x)
    simp only [DerivedHom.zigzag_h]
    exact fiberH_bijective d i j

def restrict (f : DGFunctor A' A) (g : DGFunctor B' B) (i' j')
    {P P' : PointedBimodule A B (f.obj i') (g.obj j')} (p : PointedZigzag e P P') :
    PointedZigzag e (P.restrict f g i' j') (P'.restrict f g i' j') :=
  realize (p.map.derivedHom.restrictBimodule f g)
    (by
      change fiberH (i := i') (j := j') (restrictBimodule f g p.map.derivedHom) _ = _
      rw [fiberH_restrictBimodule]
      exact (Zigzag.derivedHom_cohomology p.map P.point).trans p.map_point)
    (fun h => by have := p.derived_isIso h; infer_instance)

def externalTensor {Q Q' : PointedBimodule A' B' i' j'} (p : PointedZigzag e P P')
    (q : PointedZigzag e Q Q') :
    PointedZigzag e (P.externalTensor Q) (P'.externalTensor Q') :=
  realize (DerivedHom.externalTensor p.map.derivedHom q.map.derivedHom)
    (by
      change fiberH _ (Bimodule.pairH P.point Q.point) = Bimodule.pairH P'.point Q'.point
      rw [DerivedHom.externalTensor_outer, Zigzag.derivedHom_cohomology, Zigzag.derivedHom_cohomology, p.map_point, q.map_point])
    (fun h => by
      have := p.derived_isIso h
      have := q.derived_isIso h
      infer_instance)

end BigradedDG.Morita.PointedZigzag

namespace DG.DerivedBimodule

def exchangePt (P : Morita.PointedBimodule A B i j) (P' : Morita.PointedBimodule A' B' i' j')
    (Q : Morita.PointedBimodule B C j k) (Q' : Morita.PointedBimodule B' C' j' k') :
    Morita.PointedEquivalence ((P.externalTensor P').comp (Q.externalTensor Q'))
      ((P.comp Q).externalTensor (P'.comp Q')) :=
  Morita.PointedZigzag.realize (shuffle P.bimodule P'.bimodule Q.bimodule Q'.bimodule)
    (shuffle_barPair_outer _ P'.point_degree Q.point Q'.point) (fun _ => inferInstance)

def resComp (f : Morita.DGFunctor A' A) (g : Morita.DGFunctor B' B) (h : Morita.DGFunctor C' C)
    (i j k)
    (P : Morita.PointedBimodule A B (f.obj i) (g.obj j)) (Q : Morita.PointedBimodule B C (g.obj j)
        (h.obj k))
    (hb : Function.Bijective g.obj) (hg : ∀ j j', (g.map j j').QuasiIso) :
    Morita.PointedEquivalence ((P.restrict f g i j).comp (Q.restrict g h j k))
      ((P.comp Q).restrict f h i k) := by
  let p := BimoduleMapOver.res P.bimodule f g
  let q := BimoduleMapOver.res Q.bimodule g h
  let m := (p.horiz q).toBimoduleHom
  have w : m.QuasiIso :=
    BimoduleMapOver.Quasi.horiz (Morita.BimoduleMap.quasiIso_id (P.bimodule.res f g)) (Morita.BimoduleMap.quasiIso_id (Q.bimodule.res g h)) hb hg
  refine ⟨m.toDerivedIso w, ?_⟩
  rw [Morita.BimoduleMap.toDerivedIso_h]
  let x : (P.bimodule.res f g).cohomology i j := P.point
  let y : (Q.bimodule.res g h).cohomology j k := Q.point
  change (p.horiz q).classMap (x ⋈ y) = (P.point ⋈ Q.point)
  rw [BimoduleMapOver.horiz_barPair]
  have e : p.classMap x = P.point := Morita.BimoduleMap.id_h x
  have r : q.classMap y = Q.point := Morita.BimoduleMap.id_h y
  rw [e, r]

end DG.DerivedBimodule

variable {S T U S' T' U' : Morita.DGAlgebra}

abbrev DG.DerivedBimodule.prodInclusion (S T : Morita.DGAlgebra) :
    Morita.DGFunctor (S ▪ T) (S ⊠ T) :=
  (S ⊠ T).inclusionFunctor (fun _ => ((), ()))

def BigradedDG.Morita.PointedZigzag.tensor {P P' : Morita.PointedBimodule S T () ()}
    {Q Q' : Morita.PointedBimodule S' T' () ()}
    (p : Morita.PointedZigzag e P P') (q : Morita.PointedZigzag e Q Q') :
    Morita.PointedZigzag e (P.tensor Q) (P'.tensor Q') :=
  (p.externalTensor q).restrict (DG.DerivedBimodule.prodInclusion ..) (DG.DerivedBimodule.prodInclusion ..) () ()

lemma DG.DerivedBimodule.prod_as_res (P : Morita.PointedBimodule S T () ())
    (Q : Morita.PointedBimodule S' T' () ()) :
    P.tensor Q = (P.externalTensor Q).restrict (DG.DerivedBimodule.prodInclusion ..) (DG.DerivedBimodule.prodInclusion ..) () () := rfl

def DG.DerivedBimodule.exchangeProd (P : Morita.PointedBimodule S T () ())
    (P' : Morita.PointedBimodule S' T' () ())
    (Q : Morita.PointedBimodule T U () ()) (Q' : Morita.PointedBimodule T' U' () ()) :
    Morita.PointedEquivalence ((P.tensor P').comp (Q.tensor Q'))
      ((P.comp Q).tensor (P'.comp Q')) := by
  rewrite [prod_as_res, prod_as_res, prod_as_res]
  let l :=
    resComp (DG.DerivedBimodule.prodInclusion S S') (DG.DerivedBimodule.prodInclusion T T') (DG.DerivedBimodule.prodInclusion U U') () () ()
      (P.externalTensor P') (Q.externalTensor Q')
    ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩ (fun _ _ => CochainMap.quasiIso_id _)
  let r := (exchangePt P P' Q Q').restrict (prodInclusion S S') (prodInclusion U U') () ()
  let t := l.trans r
  exact t

end

end OAI.CategoryTheory
