import OAI.CategoryTheory.DG.SeamComparison
import OAI.Geometry.ExoticSphere.Annulus.PairedLabels
import OAI.Geometry.ExoticSphere.MeridianTrace.MeridianModel
import OAI.Geometry.Skein.PlacementBalance

/-!
The seam diagram identifies evaluations of unmarked morphisms on the two sides of the annular
comparison.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open _root_.CategoryTheory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.Seam.Color OAI.CategoryTheory.DG.BarGluing
open MeridianTrace OAI.CategoryTheory.DG.GrassmannH

variable {X Y Z : DGCat} {x y z : X.Obj}

private lemma parity_eq_smul {u : DGHom X x y} {d} (h : Morita.Homogeneous (0, d) u) :
    (X.homComplex x y).coh.parity u = Grassmann.paritySign ∅ • u := by
  apply Grassmann.matchesParity h
  simp [sign]

lemma mul_plain {u : DGHom X x y} {v : DGHom X y z} {d e}
    (hu : Morita.Homogeneous (0, d) u) (hv : Morita.Homogeneous (0, e) v) :
    Grassmann.coeff ∅ (mul (A := Morita.IndexedCategory.ofCategory X) (GrassmannH.pure v)
        (GrassmannH.pure u)) = v ⋄ u := by
  have k :
      mul (A := Morita.IndexedCategory.ofCategory X) (GrassmannH.pure v) (GrassmannH.pure u) =
        GrassmannH.pure (v ⋄ u) :=
    post_monomial_empty _ (parity_eq_smul hv) (parity_eq_smul hu)
  rw [k]
  have w : Morita.Homogeneous (0, e+d) (v ⋄ u) := by
    rw [show ((0, e+d) : Degree) = (0, e)+(0, d) by ext <;> simp]
    exact Morita.Homogeneous.mul hv hu
  exact Grassmann.coeff_same (parity_eq_smul w)

lemma push_plain (k : X ⟶ Y) (u : DGHom X x y) {w z : Y.Obj}
    (l : k.obj x = w) (r : k.obj y = z) :
    mapHomAt k l r (GrassmannH.pure u) = GrassmannH.pure (mapAt k l r u) :=
  map_pure ..

lemma bridge_plain (f : X ⟶ Z) (g : Y ⟶ Z)
    {w z : Y.Obj} {u : DGHom X x y} {v : DGHom Y w z} {d e}
    (hu : Morita.Homogeneous (0, d) u) (hv : Morita.Homogeneous (0, e) v) (m : f.obj y = g.obj w) :
    BundledDGHom.put (Grassmann.coeff ∅ (composeOver f g m (GrassmannH.pure u)
          (GrassmannH.pure v))) =
      ((BundledDGHom.put u).map f).compTotal ((BundledDGHom.put v).map g) := by
  rw [← BundledDGHom.put_mapAt u f rfl m, ← BundledDGHom.put_mapAt v g rfl rfl,
      BundledDGHom.put_compTotal]
  apply congrArg BundledDGHom.put
  change Grassmann.coeff ∅ (mapHomAt g rfl rfl (GrassmannH.pure v) ⋄ₕ mapHomAt f rfl m
      (GrassmannH.pure u)) = _
  rw [push_plain, push_plain]
  exact mul_plain (d := d) (e := e)
    ((Morita.CohomologyMap.ofMap _).map_degree hu) ((Morita.CohomologyMap.ofMap _).map_degree hv)

variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DGCat} {p q : s.Node}
variable (t : F.barDiagram ⟶ (CategoryTheory.Functor.const _).obj Z)
  (k : GluedHom F p q) (a : NullaryArrow p q)

def Corresponds (b : BundledDGHom (F.obj ctx⟦bimodule p q⟧)) (c : BundledDGHom Z) : Prop :=
  ∃ hit sheet, RepresentsClass t k (F.seamAction.generator a) hit sheet ∧
    BundledDGHom.put hit = b ∧ BundledDGHom.put (A := Z) sheet = c

private lemma line_gr {u : DGHom X x y} {a b : Y.Obj} (f : X ⟶ Y)
    (l : f.obj x = a) (r : f.obj y = b) {d} (hu : Morita.Homogeneous d u) :
    Morita.Homogeneous d (mapAt f l r u) :=
  (Morita.CohomologyMap.ofMap _).map_degree hu

theorem corresponds
    (m : (F.obj ctx⟦bimodule q p⟧).Obj)
    {f : BundledDGHom (F.obj ctx⟦bimodule p p⟧)} {g : BundledDGHom (F.obj ctx⟦bimodule q q⟧)}
    {d e} (pf : f.Homogeneous (0, d)) (pg : g.Homogeneous (0, e))
    (fl : f.src = k.x) (gr : g.dst = k.y)
    (fr : f.dst = (F.act (a.here q p) ≫ F.act (left p q p)).obj m)
    (gl : g.src = (F.act (a.here q p) ≫ F.act (right q p q)).obj m)
    (l : (F.act (a.here p p)).obj k.x = k.insertSource.obj (F.seamAction.generator a))
    (r : (F.act (a.here q q)).obj k.y = k.insertTarget.obj (F.seamAction.generator a))
    (middle : (F.act (a.here p p) ≫ F.act (right p p q)).obj f.dst =
      (F.act (a.here q q) ≫ F.act (left p q q)).obj g.src) :
    Corresponds t k a
      ((f.map (F.act (a.here p p) ≫ F.act (right p p q))).compTotal
        (g.map (F.act (a.here q q) ≫ F.act (left p q q))))
      ((f.map (SplitDiagram.leg t p)).compTotal (g.map (SplitDiagram.leg t q))) := by
  let o := (F.act (a.here q p)).obj m
  let u : k.SpanFactorization :=
    ⟨o, GrassmannH.pure (f.atEnds fl fr), GrassmannH.pure (g.atEnds gl gr)⟩
  let v : k.TraceFactorization :=
    { a := F.seamAction.generator a
      up := (F.act (a.here p p)).obj ((F.act (left p q p)).obj o)
      down := (F.act (a.here q q)).obj ((F.act (right q p q)).obj o)
      middle := by rw [fr,gl] at middle; exact middle
      f := GrassmannH.pure (mapAt _ l rfl (f.atEnds fl fr))
      g := GrassmannH.pure (mapAt _ rfl r (g.atEnds gl gr)) }
  refine ⟨_, _, ⟨u, v, ⟨a, m, rfl, rfl, ⟨l, rfl, push_plain ..⟩, ⟨rfl, r, push_plain ..⟩⟩,
    rfl, HEq.refl _, rfl⟩, ?_, ?_⟩
  · refine (bridge_plain (F.act (right p p q)) (F.act (left p q q))
      (line_gr _ l rfl (pf.atEnds fl fr))
      (line_gr _ rfl r (pg.atEnds gl gr))
      v.middle).trans ?_
    rw [BundledDGHom.put_mapAt, BundledDGHom.put_mapAt, f.put_atEnds, g.put_atEnds,
      ← BundledDGHom.map_comp, ← BundledDGHom.map_comp]
  · refine (bridge_plain (SplitDiagram.leg t p) (SplitDiagram.leg t q)
      (pf.atEnds fl fr) (pg.atEnds gl gr)
      (DGCat.obj_congr (F.balance t p q) o)).trans ?_
    rw [f.put_atEnds, g.put_atEnds]

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open _root_.CategoryTheory OAI.CategoryTheory.DG
variable {E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat}
  {p q r : SurfacePoints .bare Y}
open Skein.SeamAction Skein.SpatialAlgebra OAI.CategoryTheory.DG.BarGluing

open MeridianTrace

abbrev seamColors (Y : Manifold.Collars.OrientedManifold 2) := incidenceDiagram .bare Y

abbrev seamDiagram (E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat)
    (Y : Manifold.Collars.OrientedManifold 2) :
    SplitDiagram (TermContext (seamColors Y).Color) DGCat := (meridianSplit Y).cutDiagram E

lemma seamDiagram_loom :
    (seamDiagram E Y).seamAction = markedAction E Y :=
  Seam.Split.cylinderRestriction_eq ..

lemma seamDiagram_pin {p q : (seamColors Y).Node} (a : Seam.NullaryArrow p q) :
    (seamDiagram E Y).seamAction.generator a = (markedAction E Y).generator a := by
  have h : HEq ((seamDiagram E Y).seamAction.generator a) ((markedAction E Y).generator a) := by rw [seamDiagram_loom]
  exact eq_of_heq h

lemma seamDiagram_duo {p q r : (seamColors Y).Node}
    (a : Seam.NullaryArrow p q) (b : Seam.NullaryArrow q r) :
    (seamDiagram E Y).seamAction.composite a b = (markedAction E Y).composite a b := by
  have h : HEq ((seamDiagram E Y).seamAction.composite a b) ((markedAction E Y).composite a b) := by rw [seamDiagram_loom]
  exact eq_of_heq h

lemma seamDiagram_mark (a : MarkedObject E (intervalColor p q)) :
    (seamDiagram E Y).seamAction.generator a.mark = a.label :=
  (seamDiagram_pin _).trans a.pin

variable (a : MarkedObject E (intervalColor p q))

open Skein.CouponArray OAI.CategoryTheory.DG.Seam.Color

abbrev leftInsertion {x y : BoundaryColor .bare} (m : MarkedObject E x) :
    ActiveCat.mk ctx⟦y⟧ ⟶ ActiveCat.mk ctx⟦x, y⟧ :=
  ⟨_, prependConstant_active m.closedExpression.erase y⟩

lemma evaluate_mark_eq_leftInsertion (r s : (seamColors Y).Node) :
    (meridianSplit Y).evaluate.map (a.mark.here r s) = leftInsertion a := by
  apply ActiveCat.Hom.ext
  let k := (SingleSeam.keyColors (seamColors Y)).key ⟨p, q, a.closedExpression⟩ ctx⟦⟧
  have e : (a.mark.here r s).underlying = prependConstant k (bimodule r s) := by
    refine WordGrammar.hom_ext ?_
    intro i; fin_cases i <;> funext j <;> cases j <;> rfl
  change (meridianSplit Y).cutLabeling.functor.map (a.mark.here r s).underlying = _
  rw [e, SubstitutionMap.map_prependConstant]

  have f : (meridianSplit Y).cutLabeling.normalizedTerm k = a.closedExpression.erase :=
    (((meridianSplit Y).realization (incidenceDiagramMarkingAssignment .bare Y)).interpret_key ((meridianSplit Y).values _)
      ⟨p, q, a.closedExpression⟩ ctx⟦⟧).trans (Inset.weakenClosed_nil _)
  rw [f]; rfl

lemma leftInsertion_act (r s : (seamColors Y).Node) :
    (seamDiagram E Y).act (a.mark.here r s) = E.activeCat.map (leftInsertion a) := by
  rw [← evaluate_mark_eq_leftInsertion a r s]; rfl

abbrev rightInsertion {x y : BoundaryColor .bare} (m : MarkedObject E y) :
    ActiveCat.mk ctx⟦x⟧ ⟶ ActiveCat.mk ctx⟦x, y⟧ :=
  ⟨_, appendConstant_active x m.closedExpression.erase⟩

abbrev hold (i : BoundaryColor .bare) {j : BoundaryColor .bare} (b : MarkedObject E j) :
    CapPairing.label E i ⟶ E.obj ctx⟦i, j⟧ :=
  E.activeCat.map (rightInsertion b)

section
variable {x y z : BoundaryColor .bare}

private lemma rightInsertion_aux {C : Type*} [SubstitutionSystem C]
    (P : SplitDiagram (TermContext C) DGCat) {a b : C}
    (m : SubstitutionSystem.Term ctx⟦⟧ a) (n : SubstitutionSystem.Term ctx⟦⟧ b) :
    (P.map (prependConstant_active m b)).obj (P.closedTermValue n) =
    (P.map (appendConstant_active a n)).obj (P.closedTermValue m) := by
  rw [SplitDiagram.closedTermValue, SplitDiagram.closedTermValue, ← P.nullaryObject_comp,
      ← P.nullaryObject_comp,
      termArrow_prependConstant, termArrow_appendConstant]

lemma leftInsertion_rightInsertion (m : MarkedObject E x) (n : MarkedObject E y) :
    (E.activeCat.map (leftInsertion m)).obj n.label = (hold x n).obj m.label := by
  rw [← m.label_eq, ← n.label_eq]
  exact rightInsertion_aux E (a := x) (b := y) m.closedExpression.erase n.closedExpression.erase

lemma leftInsertion_first (f : BinaryExpression x y z) (m : MarkedObject E x) :
    E.activeCat.map (leftInsertion m) ≫ E.activeCat.map f.envelopeMap =
      E.map (f.left m.closedExpression).erased := by
  have h : (f.left m.closedExpression).envelopeMap = leftInsertion m ≫ f.envelopeMap :=
    ActiveCat.Hom.ext (f.erased_left _)
  rw [← CategoryTheory.Functor.map_comp, ← h]; rfl

lemma hold_second (f : BinaryExpression x y z) (n : MarkedObject E y) :
    hold x n ≫ E.activeCat.map f.envelopeMap =
      E.map (f.right n.closedExpression).erased := by
  have h : (f.right n.closedExpression).envelopeMap = rightInsertion n ≫ f.envelopeMap :=
    ActiveCat.Hom.ext (f.erased_right _)
  rw [hold, ← CategoryTheory.Functor.map_comp, ← h]; rfl

end

lemma holds_pin (r s : (seamColors Y).Node) (m : MarkedObject E (chamber r s)) :
    ((seamDiagram E Y).act (a.mark.here r s)).obj m.label =
      (hold (intervalColor p q) m).obj ((seamDiagram E Y).seamAction.generator a.mark) := by
  rw [leftInsertion_act, seamDiagram_mark]
  exact leftInsertion_rightInsertion ..

lemma hold_peel (p q r s : (seamColors Y).Node) (m : MarkedObject E (chamber r s)) :
    hold (intervalColor p q) m ≫ (seamDiagram E Y).splitPartition (ContextPartition.first (arrow p q) ctx⟦bimodule r s⟧) =
      DGCat.rightPt _ m.label := by
  rw [← m.label_eq]
  exact (congrArg (hold (intervalColor p q) m ≫ ·)
      ((meridianSplit Y).cutLabeling.peel_pull E (arrow p q) (bimodule r s))).trans
    (E.splitAt_appendConstant (intervalColor p q) m.closedExpression.erase)

variable (p' q' r' : (seamColors Y).Node)

lemma seamDiagram_left (u : SideAttachment true) :
    (seamDiagram E Y).act (Seam.left p' q' r') =
      E.activeCat.map (east p' q' r' u).envelopeMap :=
  congrArg E.activeCat.map ((meridianSplit Y).evaluate_left u p' q' r')

lemma leftInsertion_left (i : MarkedObject E (intervalColor p' q')) (u : SideAttachment true) :
    (seamDiagram E Y).act (i.mark.here q' r') ≫
      (seamDiagram E Y).act (Seam.left p' q' r') =
    E.map ((east p' q' r' u).left i.closedExpression).erased := by
  rw [leftInsertion_act, seamDiagram_left p' q' r' u]
  exact leftInsertion_first ..

lemma seamDiagram_right (u : SideAttachment false) :
    (seamDiagram E Y).act (Seam.right p' q' r') =
      E.activeCat.map (west p' q' r' u).envelopeMap :=
  congrArg E.activeCat.map ((meridianSplit Y).evaluate_right u p' q' r')

lemma leftInsertion_right (i : MarkedObject E (intervalColor q' r')) (u : SideAttachment false) :
    (seamDiagram E Y).act (i.mark.here p' q') ≫
      (seamDiagram E Y).act (Seam.right p' q' r') =
    E.map ((west p' q' r' u).left i.closedExpression).erased := by
  rw [leftInsertion_act, seamDiagram_right p' q' r' u]
  exact leftInsertion_first ..

abbrev join (E : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat)
    (Y : Manifold.Collars.OrientedManifold 2) :=
  (seamDiagram E Y).joinCone trivial

lemma join_leg :
    SplitDiagram.leg (join E Y) p' = E.map ((meridianSplit Y).closeOperation p').erased := by
  rw [join, SplitDiagram.leg_joinCone]
  exact congrArg E.activeCat.map ((meridianSplit Y).evaluate_close p')

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere
