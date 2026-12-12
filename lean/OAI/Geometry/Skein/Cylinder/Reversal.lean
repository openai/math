import OAI.Geometry.Skein.Cylinder.OperationFamilies
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
Reversal acts on cylinder operations and their substitutions. The interchange isomorphism identifies
the reflected and reversed descriptions.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open CylinderReparam
variable {X Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}

def Rect.rev (r : Rect X Y) : Rect X Y :=
  ⟨r.map, flipLittleDisk r.interval⟩

abbrev reflect : Field (infiniteCylinder Y) →+ Field (infiniteCylinder Y) :=
  pull _ (flipInfiniteCylinder Y)

lemma reflect_constantInTime (u : Field Y.toOpenManifold) :
    reflect (constantInTime u) = constantInTime u :=
  pull_comp (fun _ => (flipInfiniteCylinder_here _).smoothAt) (fun _ => smoothAt_fst) u

lemma restrictBand_reflect (u : Field (infiniteCylinder Y)) :
    restrictBand (reflect u) = pull _ (flipBand Y) (restrictBand u) :=
  (pull_comp (fun _ => (bandIncl_here _).smoothAt) (fun _ => (flipInfiniteCylinder_here _).smoothAt)
      u).trans
   (pull_comp (fun _ => (flipBand_here _).smoothAt) (fun _ => (bandIncl_here _).smoothAt) u).symm

lemma FixedEnds.reflect {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)}
    (hu : FixedEnds e u) : FixedEnds e.rev (reflect u) := by
  simpa only [gaugePull_one] using hu.mirror

lemma mirror_extendedDecoration {e : Cylinder.Boundary h Y} (x : DecoratedTangle e.signature) :
    x.mirror.flat.field = reflect x.flat.field := by
  rw [extendedDecoration_mirror]
  exact gaugePull_one ..

namespace Rect

variable (r : Rect X Y)

lemma rev_square : flipInfiniteCylinder Y ∘ r.rev.post.f = r.post.f ∘ flipInfiniteCylinder X := by
  funext z
  refine Prod.ext rfl ?_
  change -((flipScale r.interval.toHomothety).f z.2) = _
  rw [flipScale_f, neg_neg]
  rfl

lemma rev_square_band : flipBand Y ∘ r.rev.placement.f = r.placement.f ∘ flipBand X :=
  funext fun z => Prod.ext rfl (Subtype.ext (congrArg Prod.snd
    (congrFun r.rev_square (bandIncl z))))

lemma reflect_push (u : Field (infiniteCylinder X)) :
    reflect (r.push u) = r.rev.push (reflect u) := by
  refine r.rev.post.eq_send ?_ ?_
  · rw [reflect, pull_comp r.rev.post.smooth (fun _ => (flipInfiniteCylinder_here _).smoothAt),
      rev_square, ← pull_comp (fun _ => (flipInfiniteCylinder_here _).smoothAt) r.post.smooth,
      push, OpenInclusion.pull_push]
  · intro y hy
    exact pull_zero (r.post.push_off u (fun hz =>
      hy ((r.rev.post_range y).mpr ((r.post_range (flipInfiniteCylinder Y y)).mp hz))))

lemma push_constantInTime (u : Field X.toOpenManifold) :
    r.push (constantInTime u) = constantInTime ((OpenInclusion.place r.map).push u) := by
  symm
  refine r.post.eq_send ?_ ?_
  · rw [pick_constantInTime]; exact congrArg constantInTime ((OpenInclusion.place r.map).pull_push u)
  · intro y hy
    exact pull_zero ((OpenInclusion.place r.map).push_off u (mt (r.post_range y).mpr hy))

end Rect

abbrev modConstant :
    Field (infiniteCylinder Y) →+ (Field (infiniteCylinder Y) ⧸ constantInTime.range) :=
  QuotientAddGroup.mk' constantInTime.range

lemma modConstant_lift (u : Field Y.toOpenManifold) : modConstant (constantInTime u) = 0 :=
  (QuotientAddGroup.eq_zero_iff ..).mpr ⟨_, rfl⟩

lemma modConstant_inj {e : Cylinder.Boundary h Y} {u v : Field (infiniteCylinder Y)}
    (hu : FixedEnds e u) (hv : FixedEnds e v) (eq : modConstant u = modConstant v) : u = v := by
  have : modConstant (u-v) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff ..).mp this
  have hz : w = 0 := by
    funext y
    refine (pull_cancel (x := (y, -1)) (A := infiniteCylinder Y) surj_fst).mp ?_
    change constantInTime w _ = constantInTime 0 _
    rw [hw, Pi.sub_apply, west_eq hu _ le_rfl, west_eq hv _ le_rfl, sub_self, map_zero]
    rfl
  rw [hz, map_zero] at hw
  exact sub_eq_zero.mp hw.symm

lemma modConstant_reflect_phaseMark (K : LogField Y) :
    modConstant (reflect (phaseMark K)) = modConstant (phaseMark K.rev) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff ..).mpr
  refine ⟨makeField 0 (fun y => Circle.exp (K y 1 + K y (-1))), Field.ext ?_ ?_⟩
  · rw [Field.frame_sub]
    change 0 = 0 - (0 : _)
    exact (sub_self _).symm
  · rw [Field.phase_sub]
    funext z
    change Circle.exp (K z.1 1 + K z.1 (-1)) =
      Circle.exp (K z.1 (-z.2)) / Circle.exp (K z.1 (-z.2) - K z.1 1 - K z.1 (-1))
    rw [← Circle.exp_sub]
    congr 1
    ring

variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
variable {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y}
variable {r : ∀ i, Rect (X i) Y} {K : LogField Y}
variable {F : Insertion (fun i => (a i).signature) b.signature}
  {G : Insertion (fun i => (a i).rev.signature) b.rev.signature}

/-- The compatibility of two ops with reflection. -/
structure Reflects (F : Insertion (fun i => (a i).signature) b.signature)
    (G : Insertion (fun i => (a i).rev.signature) b.rev.signature) : Prop where
  placement (i) : flipBand Y ∘ (G.placements i).f = (F.placements i).f ∘ flipBand (X i)
  gauge (i) : G.gauges i = F.gauges i ∘ flipBand (X i)
  act (x) : (F.insert x).mirror = G.insert (fun i => (x i).mirror)
  raw (x) : b.flipRaw (F.insertRaw x) = G.insertRaw (fun i => (a i).flipRaw (x i))

variable [Finite ι]
variable (hf : GluingFormula r (phaseMark K) F) (hg : GluingFormula (fun i => (r i).rev)
    (phaseMark K.rev) G)
include hf hg

lemma GluingFormula.reflect_glueMarks {u : ∀ i, Field (infiniteCylinder (X i))}
    (hu : ∀ i, FixedEnds (a i) (u i)) :
    reflect (glueMarks a b r (phaseMark K) u) =
      glueMarks (fun i => (a i).rev) b.rev (fun i => (r i).rev) (phaseMark K.rev)
        (fun i => reflect (u i)) := by
  refine modConstant_inj ((hf.fixedEnds hu).reflect) (hg.fixedEnds (fun i => (hu i).reflect)) ?_
  let := Fintype.ofFinite ι
  simp only [glueMarks, Boundary.sourceMark, map_add, reflect_constantInTime, modConstant_lift,
      modConstant_reflect_phaseMark,
    finsum_eq_sum_of_fintype, map_sum, Rect.reflect_push, map_sub, Rect.push_constantInTime]

lemma GluingFormula.reflect_act (x : ∀ i, DecoratedTangle (a i).signature) :
    (F.insert x).mirror = G.insert (fun i => (x i).mirror) := by
  apply (ExtendedDecoration.equiv b.rev).symm.injective
  refine ExtendedDecoration.ext ?_
  change (F.insert x).mirror.flat.field = (G.insert _).flat.field
  rw [mirror_extendedDecoration, hf.act, hg.act]
  simp only [mirror_extendedDecoration]
  exact hf.reflect_glueMarks hg (fun i => (x i).flat.fixedEnds)

lemma GluingFormula.reflect_gauge (i) : G.gauges i = F.gauges i ∘ flipBand (X i) := by
  choose u hu using fun i => exists_fixedEnds (a i)
  let v := glueMarks a b r (phaseMark K) u
  have R := hg.read (fun i => (hu i).reflect) i
  rw [← hf.reflect_glueMarks hg hu, restrictBand_reflect, restrictBand_reflect] at R
  have L := hf.read hu i
  have sq : flipBand Y ∘ (G.placements i).f = (F.placements i).f ∘ flipBand (X i) := by
    rw [hg.placement, hf.placement, Rect.rev_square_band]
  funext z
  apply div_right_inj (a := (restrictBand v).phase (flipBand Y ((G.placements i).f z))) |>.mp
  calc
    _ = (restrictBand (u i)).phase (flipBand (X i) z) := without_expected_type congrArg Fiber.phase (congrFun R z)
    _ = (restrictBand v).phase ((F.placements i).f (flipBand (X i) z)) / F.gauges i (flipBand (X i) z) :=
      without_expected_type congrArg Fiber.phase (congrFun L.symm (flipBand (X i) z))
    _ = _ := congrArg (fun w => (restrictBand v).phase w / F.gauges i (flipBand (X i) z)) (congrFun sq.symm z)

omit hf hg

lemma Realizes.reflects (hf : Realizes r (phaseMark K) F)
    (hg : Realizes (fun i => (r i).rev) (phaseMark K.rev) G) :
    Reflects F G where
  placement i := by rw [hg.placement,hf.placement,Rect.rev_square_band]
  gauge := hf.toGluingFormula.reflect_gauge hg.toGluingFormula
  act := hf.toGluingFormula.reflect_act hg.toGluingFormula
  raw x := by
    have hz : (0 : LogField Y).rev = 0 := by funext y t; simp [LogField.rev]
    have k := GluingFormula.reflect_act (K := (0 : LogField Y)) (F := F.forget)
      (G := G.forget) (r := r) (a := fun i => (a i).forget) (b := b.forget)
      (by rw [map_zero]; exact hf.bare) (by rw [hz, map_zero]; exact hg.bare)
      (fun i => unphasedDecoratedTangle _ (x i))
    exact congrArg DecoratedTangle.tangle k

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG SpatialAlgebra _root_.CategoryTheory

variable {h : PhaseMode} {P : Topology.Prism} {Y : Manifold.Collars.OrientedManifold 2}

lemma Boundary.flipRaw_twice (e : Cylinder.Boundary h Y) (x : Undecorated e.signature) :
    e.rev.flipRaw (e.flipRaw x) = x := by
  let a := unphasedDecoratedTangle e.forget.signature x
  calc
    _ = _ := flipRaw_cov a.mirror
    _ = x := congrArg DecoratedTangle.tangle (mirror_mirror a)

namespace BoundaryPrism

def flip (a : BoundaryPrism h Y P) : Unary a.color.minus a.rev.color :=
  plainOperationFamily _ a.piecewiseSmooth.flip

def unflip (a : BoundaryPrism h Y P) : Unary a.color a.rev.color.minus :=
  plainOperationFamily _ a.piecewiseSmooth.unflip

lemma flip_unflip (a : BoundaryPrism h Y P) :
    a.flip.seq a.rev.unflip = Unary.id _ := by
  refine Unary.ext (fun p => ?_) (fun p x => ?_) (fun p x => ?_)
  · rw [Unary.legAt_seq]
    exact Leg.ext (Manifold.Collars.OrientedEmbedding.ext_fun (funext flipBand_involutive))
      (one_mul _) rfl
  · exact congrArg (undecoratedOpposite _) (Boundary.flipRaw_twice _ (undecoratedBack _ (x ())))
  · exact congrArg DecoratedTangle.opposite (mirror_mirror (decoratedTangleBack _ (x ())))

lemma unflip_flip (a : BoundaryPrism h Y P) :
    a.unflip.seq a.rev.flip = Unary.id _ := by
  refine Unary.ext (fun p => ?_) (fun p x => ?_) (fun p x => ?_)
  · rw [Unary.legAt_seq]
    exact Leg.ext (Manifold.Collars.OrientedEmbedding.ext_fun (funext flipBand_involutive))
      (one_mul _) rfl
  · exact Boundary.flipRaw_twice (a.get p) (x ())
  · exact mirror_mirror (x ())

end BoundaryPrism

namespace Composition

variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2} {a : ∀ i, BoundaryPrism h (X i) P}
  {b : BoundaryPrism h Y P}

lemma box_rev {m : Mode} (t : Composition m a b) (i : t.used) (hi) :
    t.rev.box ⟨i.val, hi⟩ = (t.box i).rev :=
  box_eq _ _ _ (List.mem_map.mpr ⟨_, List.mem_reverse.mpr (t.box_mem i), rfl⟩)

def flips (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) :=
  (a i).flip.atInput (fun k => (a k).color.minus) i

lemma apart_flips (a : ∀ i, BoundaryPrism h (X i) P) : DisjointUses (flips a) := by
  simp [DisjointUses, flips, Unary.used_atInput]

variable [Finite ι]

private lemma square_of (t : Composition .spaced a b)
    (z : Cylinder.Operation (fun i => (a i).rev) b.rev)
    (e : z.used = t.used)
    (hz : ∀ p, RealizedOn p
      (fun i : z.used => ((t.box ⟨i.val, e ▸ i.prop⟩).rect p).rev)
      (phaseMark (t.phaseLog p).rev) z.operationFamily) :
    b.flip.post t.operation.minus = z.sub (flips a) (apart_flips a) := by
  rcases z with ⟨s, M⟩
  change s = t.used at e
  subst s
  let z : Cylinder.Operation (fun i => (a i).rev) b.rev := ⟨_, M⟩
  have h (p : P) : Reflects (t.pointwise p) (M.op p) := (t.realizes p).reflects (hz p)
  change _ = z.sub _ _
  apply Operation.ext
  · rw [Unary.used_post, Operation.used_sub]
    change t.used = {j | ∃ i ∈ t.used, j ∈ (flips a i).used}
    simp [flips, Unary.used_atInput]
  · intro p x y e
    refine ((h p).raw (fun i => undecoratedBack _ (x ⟨i.val, (), i.prop⟩))).trans ?_
    refine congrArg (M.op p).insertRaw (funext fun i => ?_)
    exact congrArg (fun w => ((a i).get p).flipRaw (undecoratedBack _ w))
      (e i ⟨(), i.prop⟩ ⟨i, Unary.mem_atInput ..⟩)
  · intro p x y e
    refine ((h p).act (fun i => decoratedTangleBack _ (x ⟨i.val, (), i.prop⟩))).trans ?_
    refine congrArg (M.op p).insert (funext fun i => ?_)
    exact congrArg (fun w => (decoratedTangleBack _ w).mirror)
      (e i ⟨(), i.prop⟩ ⟨i, Unary.mem_atInput ..⟩)
  · rintro p i ⟨_, hi⟩ _
    rw [Unary.leg_post _ _ _ hi,
      z.leg_sub (flips a) _ _ (i := i) hi (Unary.mem_atInput ..)]
    unfold flips
    rw [Unary.leg_atInput]
    apply Leg.ext
    · apply Manifold.Collars.OrientedEmbedding.ext_fun
      change flipBand Y ∘ ((t.pointwise p).placements ⟨i, hi⟩).f =
             ((M.op p).placements ⟨i, hi⟩).f ∘ flipBand _
      conv_lhs =>
        rw [← Function.comp_id (((t.pointwise p).placements ⟨i, hi⟩).f),
          ← flipBand_involutive.comp_self, ← Function.comp_assoc (((t.pointwise p).placements ⟨i, hi⟩).f), ← (h p).placement]
      rw [← Function.comp_assoc, ← Function.comp_assoc, flipBand_involutive.comp_self,
        Function.id_comp]
    · funext x
      change 1 * (t.pointwise p).gauges ⟨i, hi⟩ x = (M.op p).gauges ⟨i, hi⟩ (flipBand _ x) * 1
      rw [one_mul, mul_one, (h p).gauge, Function.comp_apply, flipBand_involutive]
    · rfl

lemma square (t : Composition .spaced a b) :
    b.flip.post t.operation.minus = t.rev.operation.sub (flips a) (apart_flips a) := by
  apply square_of _ _ t.used_rev
  intro p
  refine (t.rev.realizes p).target (fun i => ?_)
  rw [t.box_rev ⟨_, _⟩]
  rfl

end Composition

namespace IndexedBoundary
open SpatialAlgebra.Index

private def colorFamilyIso {x : Index (allSignatures h)}
    {v : x.Pos → Color (allSignatures h) x.cell}
    (f : ∀ i, Unary (x.colors i) (v i)) (g : ∀ i, Unary (v i) (x.colors i))
    (l : ∀ i, (f i).seq (g i) = Unary.id _)
    (r : ∀ i, (g i).seq (f i) = Unary.id _) : x ≅ x.recolor v where
  hom := unaryTuple f
  inv := unaryTuple (x := x.recolor v) g
  hom_inv_id := by rw [← unaryTuple_seq,funext l,unaryTuple_id]
  inv_hom_id := by rw [← unaryTuple_seq,funext r,unaryTuple_id]

universe u
variable {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}

def flipColorFamily (x : TotalContext (IndexedBoundary h .spaced S)) :
    (operationFunctor h S ⋙ minus h).obj x ≅ ((mirror h .spaced S).totalMap ⋙ operationFunctor h
        S).obj x :=
  colorFamilyIso (x := (operationFunctor h S ⋙ minus h).obj x)
    (v := fun i => (x.fiber.color i).x.rev.color)
    (fun i => (x.fiber.color i).x.flip)
    (fun i => (x.fiber.color i).x.rev.unflip)
    (fun _ => BoundaryPrism.flip_unflip _) (fun i => (x.fiber.color i).x.rev.unflip_flip)

private lemma sub_same {ι κ : Type} {a : ι → Color (allSignatures h) P}
    {b : Color (allSignatures h) P} {d : κ → Color (allSignatures h) P}
    [Finite ι] (z : SpatialAlgebra.Operation a b) {f g : ∀ i, SpatialAlgebra.Operation d (a i)}
    (e : ∀ i, f i = g i) {hf hg} :
    z.sub f hf = z.sub g hg := by cases funext e; rfl

variable (h S)

/-- Strict-stage alignment with orientation reversal. -/
def Reversal :
    operationFunctor h S ⋙ minus h ≅ (mirror h .spaced S).totalMap ⋙ operationFunctor h S :=
  NatIso.ofComponents flipColorFamily (by
    intro x y f
    refine ext rfl ?_
    intro i
    refine (Unary.sub_atInput (u := fun i => (y.fiber.color i).x.color.minus)
      i (y.fiber.color i).x.flip
      (fun j => (read (f.fiber.term j)).operation.minus) f.fiber.apart).trans ?_
    refine (read (f.fiber.term i)).square.trans ?_
    exact sub_same _ (fun j =>
      (Unary.pull_atInput (u := fun k => (x.fiber.color k).x.color.minus)
        j (x.fiber.color j).x.flip f.base.unop).symm) (hg := by exact Composition.apart_flips (fun j => (x.fiber.color j).x)))

variable {h}
variable {x y : Index (allSignatures h)}

abbrev swapped (x : Index (allSignatures h)) : Index (allSignatures h) :=
  ⟨x.base, x.fiber.reverse⟩

def swap (x : Index (allSignatures h)) : x ≅ swapped x :=
  (Grothendieck.fiberInclusion _ x.base).mapIso x.fiber.revIso

private def interchange (f : x ⟶ y) : swapped x ⟶ swapped y :=
  ⟨f.base, TermContext.mirror.map f.fiber⟩

private lemma swap_natural (f : x ⟶ y) :
    f ≫ (swap y).hom = (swap x).hom ≫ interchange f := by
  refine Grothendieck.ext rfl ?_
  erw [eqToHom_refl, Category.id_comp]
  let r :
      SubstitutionMap (IndexedSubstitution.carry (C := ColorsOverPrism (allSignatures h)) f.base) :=
    IndexedSubstitution.rename _
  change f.fiber ≫ y.fiber.revIso.hom =
    r.raw.map x.fiber.revIso.hom ≫
    (r.raw.obj x.fiber).revIso.inv ≫ f.fiber ≫ y.fiber.revIso.hom
  erw [r.map_revHom, Iso.hom_inv_id_assoc]

private lemma renameSwap
    {C : Type*} {D : Type*} [SubstitutionSystem C] [SubstitutionSystem D] {q : C → D}
      (r : SubstitutionMap q)
    {x y : TermContext C} (f : x ⟶ y) :
    TermContext.mirror.map (r.raw.map f) = r.raw.map (TermContext.mirror.map f) := by
  unfold TermContext.mirror
  dsimp only
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, r.map_revInv, r.map_revHom]
  rfl

variable (h)
variable (m : Mode)

lemma reverses_mirror (p : Topology.Prismᵒᵖ) : ((mirror h m S).map p).Reverses :=
  fun t => (read t).order_rev

end IndexedBoundary

namespace IndexedBoundary

universe u
variable {h : PhaseMode} {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}
variable {x y : OrderedTotalContext (IndexedBoundary h .spaced S)}

private abbrev foldedOperationFunctor (h : PhaseMode)
    (S : I → Manifold.Collars.OrientedManifold 2) :=
  OrderedTotalContext.symmetric _ ⋙ (mirror h .spaced S).totalMap ⋙ operationFunctor h S

private lemma interchange_map (f : x ⟶ y) :
    interchange ((foldedOperationFunctor h S).map f) =
    (directOperationFunctor h S).map
      (((mirror h .spaced S).reverseTotalMap (reverses_mirror h S .spaced)).map f) := by
  refine Grothendieck.ext rfl ?_
  erw [eqToHom_refl, Category.id_comp]
  exact renameSwap ((operationMap h S).map y.base)
    (((mirror h .spaced S).map y.base).raw.map f.fiber.hom)

private def arrange (h : PhaseMode) (S : I → Manifold.Collars.OrientedManifold 2) :
    foldedOperationFunctor h S ≅
    (mirror h .spaced S).reverseTotalMap (reverses_mirror h S .spaced) ⋙ directOperationFunctor h
      S :=
  NatIso.ofComponents (fun _ => swap _) (fun f =>
    (swap_natural _).trans (congrArg ((swap _).hom ≫ ·) (interchange_map f)))

variable (h S)

def directReversal : directOperationFunctor h S ⋙ minus h ≅
    (mirror h .spaced S).reverseTotalMap (reverses_mirror h S .spaced) ⋙ directOperationFunctor h
      S :=
  CategoryTheory.Functor.isoWhiskerLeft (OrderedTotalContext.symmetric _)
    (Reversal h S) ≪≫ arrange h S

lemma directReversal_app (x) :
    (directReversal h S).hom.app x =
      (flipColorFamily ((OrderedTotalContext.symmetric _).obj x)).hom ≫ (swap _).hom := rfl

end IndexedBoundary

end

end OAI.Geometry.Skein.Cylinder
