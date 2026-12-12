import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting

/-!
Opposite pointed kernel classes preserve refinement and exchange the sides of an adjunction.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function
open DG _root_.CategoryTheory

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I} {j : J}
variable {X Y Z : PointedCategory}

abbrev PointedCategory.op (X : PointedCategory) := atObject X.A.op X.basepoint

namespace KernelClass

def transpose : KernelClass X Y → KernelClass Y.op X.op :=
  Quotient.lift (fun P => P.op.kernelClass) (fun _ _ ⟨h⟩ => eq_of h.op)

lemma transpose_eq (P : PointedBimodule A B i j) : P.op.kernelClass = P.kernelClass.transpose := rfl

lemma transpose_compose (c : KernelClass X Y) (d : KernelClass Y Z) :
    (c ≫ᶜ d).transpose = d.transpose ≫ᶜ c.transpose := by
  induction c using ind
  induction d using ind
  rw [← comp_eq, ← transpose_eq, ← transpose_eq, ← transpose_eq, ← comp_eq]
  exact eq_of (PointedBimodule.op_comp ..)

lemma transpose_unit (X : PointedCategory) :
    (unit X).transpose = unit X.op := rfl

lemma Refines.transpose {c d : KernelClass X Y} (h : c ≪ᶜ d) :
    c.transpose ≪ᶜ d.transpose := by
  induction c using ind
  induction d using ind
  rw [← transpose_eq, ← transpose_eq]
  exact refines (refines_iff.mp h).some.op

end KernelClass

namespace PointedFunctor
variable {f : I → J} {F : QuasiFunctor A B f}

private lemma op_pointedFunctor_kernel (r : RightAdjoint F) (i) :
    (F.pointed i).rightAdjoint.transpose = (r.opposite.pointed i).kernel := by
  rw [rightAdjoint_pointedFunctor r]
  rfl

attribute [local irreducible] QuasiFunctor.rightAdjointData

def op (v : PointedFunctor X Y) : PointedFunctor X.op Y.op where
  kernel := v.rightAdjoint.transpose
  representsBasepoint := by
    induction v using ind with | ofPointedQuasiFunctor _ _ F =>
    rw [op_pointedFunctor_kernel F.rightAdjointData]
    exact representsBasepoint _
  representable := by
    induction v using ind with | ofPointedQuasiFunctor _ _ F =>
    rw [op_pointedFunctor_kernel F.rightAdjointData]
    exact representable _

lemma kernel_op (v : PointedFunctor X Y) : v.op.kernel = v.rightAdjoint.transpose := rfl

lemma op_pointedFunctor (r : RightAdjoint F) (i) :
    (F.pointed i).op = r.opposite.pointed i :=
  ext (op_pointedFunctor_kernel r i)

lemma op_of {a : X → Y} {F : QuasiFunctor X.A Y.A a}
    (r : RightAdjoint F) (h : a X.basepoint = Y.basepoint) :
    (of X Y F h).op = of X.op Y.op r.opposite h := by
  induction h using inductionOnBasepoint
  exact op_pointedFunctor ..

private lemma rightAdjoint_op_pointedFunctor (r : RightAdjoint F) (i) :
    (F.pointed i).op.rightAdjoint = (F.pointed i).kernel.transpose := by
  rw [op_pointedFunctor r, rightAdjoint_pointedFunctor r.conjugate, kernel_pointedFunctor,
      ← KernelClass.transpose_eq]
  exact KernelClass.eq_of ⟨.refl _, (Zigzag.refl_cohomMap _).trans (r.conjugate_generator i)⟩

lemma rightAdjoint_op (v : PointedFunctor X Y) : v.op.rightAdjoint = v.kernel.transpose := by
  induction v using ind with | ofPointedQuasiFunctor _ _ F =>
  exact rightAdjoint_op_pointedFunctor F.rightAdjointData _

lemma op_unit (X : PointedCategory) : (unit X).op = unit X.op := by
  apply ext
  rw [kernel_op, kernel_unit, rightAdjoint_unit, KernelClass.transpose_unit]

lemma op_compose (v : PointedFunctor X Y) (w : PointedFunctor Y Z) :
    (v ≫ᵥ w).op = v.op ≫ᵥ w.op := by
  apply ext
  rw [kernel_op, kernel_compose, kernel_op, kernel_op, rightAdjoint_compose,
      KernelClass.transpose_compose]

lemma fullyFaithful_op (v : PointedFunctor X Y) : v.op.FullyFaithful ↔ v.FullyFaithful := by
  induction v using ind with | ofPointedQuasiFunctor _ _ F =>
  rw [op_pointedFunctor F.rightAdjointData, fullyFaithful_pointedFunctor,
      fullyFaithful_pointedFunctor, RightAdjoint.opposite_ff]

lemma op_marked (f : X.marked ⟶ Y.marked) (h : f.obj X.basepoint = Y.basepoint) :
    (marked X Y f h).op = marked X.op Y.op (MarkedDG.opp.map f) h := by
  induction f using MarkedDG.induction with | named _ F =>
  rw [marked_arrow, op_of F.rightAdjointData, ← marked_arrow]
  exact marked_congr (MarkedDG.opp_marked F.rightAdjointData).symm

lemma op_strict (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint = Y.basepoint) :
    (strict X Y f h).op = strict X.op Y.op (DGCat.opp.map f) h := by
  rw [← marked_strict, ← marked_strict, op_marked]
  exact marked_congr (MarkedDG.opp_strict f)

end PointedFunctor

namespace PointedCategory
open PointedFunctor

def doubleOpposite (X : PointedCategory) : PointedFunctor X X.op.op :=
  strict _ _ (DGCat.oppSquare.hom.app X.dgc) rfl

def fromDoubleOpp (X : PointedCategory) : PointedFunctor X.op.op X :=
  strict _ _ (DGCat.oppSquare.inv.app X.dgc) rfl

lemma represents_doubleOpposite (X : PointedCategory) (x : X) : X.doubleOpposite.Represents x x :=
  represents_strict (X := X) (Y := X.op.op) (DGCat.oppSquare.hom.app X.dgc) _ _

lemma doubleOpposite_fromDoubleOpp (X : PointedCategory) :
    X.doubleOpposite ≫ᵥ X.fromDoubleOpp = unit X := by
  rw [doubleOpposite, fromDoubleOpp, ← strict_comp]
  rfl

lemma op_doubleOpposite (X : PointedCategory) : X.doubleOpposite.op = X.op.doubleOpposite := by
  rw [doubleOpposite, op_strict]
  rfl

lemma fullyFaithful_doubleOpposite (X : PointedCategory) : X.doubleOpposite.FullyFaithful := by
  rw [doubleOpposite, strict, fullyFaithful_of, toQuasiFunctor_fullyFaithful_iff]
  exact fun _ _ => CochainMap.quasiIso_id _

lemma fullyFaithful_fromDoubleOpp (X : PointedCategory) : X.fromDoubleOpp.FullyFaithful := by
  rw [fromDoubleOpp, strict, fullyFaithful_of, toQuasiFunctor_fullyFaithful_iff]
  exact fun _ _ => CochainMap.quasiIso_id _

lemma rightAdjoint_fromDoubleOpp (X : PointedCategory) :
    X.fromDoubleOpp.rightAdjoint = X.doubleOpposite.kernel := by
  have h : X.doubleOpposite.kernel ≫ᶜ X.fromDoubleOpp.kernel = KernelClass.unit _ := by
    rw [← kernel_compose, doubleOpposite_fromDoubleOpp, kernel_unit]
  rw [← KernelClass.unit_compose X.fromDoubleOpp.rightAdjoint, ← h, KernelClass.assoc,
      X.fullyFaithful_fromDoubleOpp.kernel_rightAdjoint, KernelClass.compose_unit]

lemma iso_op (X : PointedCategory) (x y : X) :
    X.op.category.Isomorphic x y ↔ X.category.Isomorphic x y := by
  refine ⟨fun h => ?_, fun h => h.some.opp.symm.isIsomorphic⟩
  have hy := (X.represents_doubleOpposite x).change_right h.some.opp.symm.isIsomorphic
  exact X.fullyFaithful_doubleOpposite.iso hy (X.represents_doubleOpposite y)

end PointedCategory

namespace KernelClass

section

private abbrev toDoubleOpp (A : IndexedCategory I) : DGFunctor A A.op.op :=
  DGCat.oppSquare.hom.app A.bundled.dgCategory

private abbrev fromDoubleOpp (A : IndexedCategory I) : DGFunctor A.op.op A :=
  DGCat.oppSquare.inv.app A.bundled.dgCategory

private def doubleOppositeMM (P : Morita.Bimodule A B) :
    BimoduleMap (P.transpose.transpose.resL (toDoubleOpp A)) (P.resR (fromDoubleOpp B)) :=
  BimoduleMap.ofComponents (fun i j => (P.c i j).id)
    (fun i i' j y x => by
      change (P.pairLeft ..).braided.braided.e _ _ = _
      rw [Pairing.braided_braided]
      rfl)
    (fun i j j' y x => by
      change (P.pairRight ..).braided.braided.e _ _ = _
      rw [Pairing.braided_braided]
      rfl)

private lemma doubleOppositePt (P : Morita.Bimodule A B) {t : P.cohomology i j}
    (g : Homogeneous 0 t) :
    (PointedBimodule.mk (P.transpose.transpose.resL (toDoubleOpp A)) t g :
        PointedBimodule A B.op.op i j).kernelClass =
    (PointedBimodule.mk (P.resR (fromDoubleOpp B)) t g : PointedBimodule A B.op.op i
        j).kernelClass := by
  apply eq_of
  have q : (doubleOppositeMM P).QuasiIso := fun _ _ => CochainMap.quasiIso_id _
  refine ⟨(doubleOppositeMM P).toDerivedIso q, ?_⟩
  rw [BimoduleMap.toDerivedIso_h]
  change mapH (P.c i j).id t = t
  rw [mapH_id]
  rfl

private lemma doubleOppositeTranspose (P : PointedBimodule A B i j) :
    (atObject A i).doubleOpposite.kernel ≫ᶜ P.op.op.kernelClass =
      P.kernelClass ≫ᶜ (atObject B j).fromDoubleOpp.rightAdjoint := by
  exact (PointedFunctor.kernel_restrict (toDoubleOpp A) i P.op.op).trans <|
    (doubleOppositePt P.bimodule P.point_degree).trans (PointedFunctor.rightAdjoint_restrict (fromDoubleOpp B) j P).symm

end

lemma transpose_doubleOpposite (c : KernelClass X Y) :
    X.doubleOpposite.kernel ≫ᶜ c.transpose.transpose = c ≫ᶜ Y.doubleOpposite.kernel := by
  induction c using ind with | pt P =>
  rw [← PointedCategory.rightAdjoint_fromDoubleOpp Y, ← transpose_eq, ← transpose_eq]
  exact doubleOppositeTranspose P

lemma unturn_transpose (c : KernelClass X Y) :
    X.doubleOpposite.kernel ≫ᶜ c.transpose.transpose ≫ᶜ Y.doubleOpposite.rightAdjoint = c := by
  rw [← assoc, transpose_doubleOpposite, assoc, Y.fullyFaithful_doubleOpposite.kernel_rightAdjoint,
      compose_unit]

lemma transpose_bijective : Bijective (transpose (X := X) (Y := Y)) := by
  refine bijective_iff_has_inverse.mpr
    ⟨fun c => X.doubleOpposite.kernel ≫ᶜ c.transpose ≫ᶜ Y.doubleOpposite.rightAdjoint, unturn_transpose, ?_⟩
  intro c
  dsimp only
  rw [transpose_compose, transpose_compose, ← PointedFunctor.kernel_op,
      ← PointedFunctor.rightAdjoint_op,
    PointedCategory.op_doubleOpposite, PointedCategory.op_doubleOpposite, assoc, unturn_transpose]

lemma transpose_refines_iff (c d : KernelClass X Y) :
    c.transpose ≪ᶜ d.transpose ↔ c ≪ᶜ d := by
  refine ⟨fun h => ?_, fun h => h.transpose⟩
  rw [← unturn_transpose c, ← unturn_transpose d]
  exact (h.transpose.append _).prepend _

end KernelClass

namespace PointedFunctor

lemma op_doubleOpposite (v : PointedFunctor X Y) :
    X.doubleOpposite ≫ᵥ v.op.op = v ≫ᵥ Y.doubleOpposite := by
  apply ext
  rw [kernel_compose, kernel_compose, kernel_op, rightAdjoint_op,
      KernelClass.transpose_doubleOpposite]

lemma represents_op (v : PointedFunctor X Y) (x : X) (y : Y) :
    v.op.Represents x y ↔ v.Represents x y := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  rw [op_pointedFunctor F.rightAdjointData]
  have t := represents_pointedFunctor F.rightAdjointData.opposite X.basepoint x
  have h := represents_pointedFunctor F X.basepoint x
  exact ⟨fun l => h.change_right ((PointedCategory.iso_op ..).mp (t.iso l)),
    fun k => t.change_right ((PointedCategory.iso_op ..).mpr (h.iso k))⟩

lemma op_basepointInclusion (X : PointedCategory) :
    X.basepointInclusion.op = X.op.basepointInclusion := by
  let f : (alg X.basepointEnd).dgc ⟶ X.dgc := X.A.inclusionFunctor (fun _ => X.basepoint)
  exact op_strict f rfl

end PointedFunctor

lemma PointedCategory.fullyFaithful_op_basepointFunctor :
    atObjectUnit.op.basepointFunctor.FullyFaithful := by
  let f : atObjectUnit.dgc ⟶ atObjectUnit.op.dgc := Functor.LaxMonoidal.ε DGCat.opp
  rw [← (PointedFunctor.strict _ _ f rfl).eq_basepointFunctor, PointedFunctor.strict,
      PointedFunctor.fullyFaithful_of, toQuasiFunctor_fullyFaithful_iff]
  exact fun _ _ => CochainMap.quasiIso_id _

lemma PointedCategory.op_basepointFunctor_rightAdjoint_kernel :
    atObjectUnit.op.basepointFunctor.rightAdjoint ≫ᶜ atObjectUnit.op.basepointFunctor.kernel =
      KernelClass.unit atObjectUnit.op := by
  rw [← KernelClass.unit_compose (atObjectUnit.op.basepointFunctor.rightAdjoint ≫ᶜ _)]
  apply PointedCategory.fullyFaithful_op_basepointFunctor.rightAdjoint_kernel
  rintro ⟨⟩
  exact ⟨_, _, PointedFunctor.represents_basepoint _, PointedFunctor.represents_unit _ _⟩

namespace KernelClass

def oppositeModule (c : KernelClass X atObjectUnit) : KernelClass atObjectUnit X.op :=
  atObjectUnit.op.basepointFunctor.kernel ≫ᶜ c.transpose

lemma oppositeModule_eq (P : PointedLeftModule A i) :
    P.oppositeModule.kernelClass = P.kernelClass.oppositeModule :=
  (PointedFunctor.kernel_restrict (scalarAlgebra.op.scalar ()) () P.op).symm

lemma face_compose (c : KernelClass X Y) (d : KernelClass Y atObjectUnit) :
    (c ≫ᶜ d).oppositeModule = d.oppositeModule ≫ᶜ c.transpose := by
  rw [KernelClass.oppositeModule, KernelClass.oppositeModule, transpose_compose, assoc]

lemma oppositeModule_basepointEvaluation (X : PointedCategory) :
    X.basepointEvaluation.oppositeModule = X.op.basepointFunctor.kernel := by
  rw [KernelClass.oppositeModule, PointedCategory.basepointEvaluation, ← PointedFunctor.kernel_op,
      ← PointedFunctor.kernel_compose, PointedFunctor.basepointFunctor_compose]

lemma oppositeModule_bijective : Bijective (KernelClass.oppositeModule (X := X)) := by
  refine Bijective.comp (g := (atObjectUnit.op.basepointFunctor.kernel ≫ᶜ ·)) ?_ transpose_bijective
  exact bijective_iff_has_inverse.mpr
    ⟨(atObjectUnit.op.basepointFunctor.rightAdjoint ≫ᶜ ·),
      fun _ => by dsimp only; rw [← assoc, PointedCategory.op_basepointFunctor_rightAdjoint_kernel, unit_compose],

      fun _ => by dsimp only; rw [← assoc, PointedCategory.fullyFaithful_op_basepointFunctor.kernel_rightAdjoint, unit_compose]⟩

lemma oppositeModule_refines_iff (c d : KernelClass X atObjectUnit) :
    c.oppositeModule ≪ᶜ d.oppositeModule ↔ c ≪ᶜ d := by
  rw [KernelClass.oppositeModule, KernelClass.oppositeModule, ← transpose_refines_iff c d]
  refine ⟨fun h => ?_, fun h => h.prepend _⟩
  simpa only [← assoc, PointedCategory.op_basepointFunctor_rightAdjoint_kernel, unit_compose]
    using h.prepend atObjectUnit.op.basepointFunctor.rightAdjoint

end KernelClass

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
