import OAI.CategoryTheory.DG.PrismReflector
import OAI.CategoryTheory.DG.SegalReflection
import OAI.Geometry.Skein.PhaseExtension.StraighteningEnds
import OAI.Geometry.Skein.PhasedTangle.IsotopyTransport
import OAI.Geometry.Skein.SpatialAlgebra.DiskDensity

/-!
Trivial decorations, disk lifting and reflection supply the hypotheses for the density extension.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U} {P Q : Topology.Prism}

lemma taut (a : Color (plain U) P) (p : P) :
    ∃ (f : SpatialAlgebra.Unary (a.pull (Topology.Prism.const P p)) a)
      (g : SpatialAlgebra.Unary a (a.pull (Topology.Prism.const P p))),
      f.op p = Insertion.unit _ () ∧ g.op p = Insertion.unit _ () ∧
      f.seq g = Unary.id _ ∧ g.seq f = Unary.id _ := by
  obtain ⟨f, g, h, k, hp, kp, e⟩ := a.pp.trivialize P.cell p
  exact ⟨plainOperationFamily f h, plainOperationFamily g k, hp, kp,
    OperationFamily.ext (fun q => (e q).1) rfl,
    OperationFamily.ext (fun q => (e q).2) rfl⟩

lemma flat_plain (U : Signatures.{0} h) :
    Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat (ColorsOverPrism (plain U))) := by
  let s := IndexedSubstitution.indexedCat (ColorsOverPrism (plain U))
  intro P a
  let p := P.unop.point
  choose f g _ _ fg gf using fun i => taut (a.color i) p
  let arc (x y : Fin a.len → ColorsOverPrism (plain U) P) (k : ∀ i : Fin a.len,
        SpatialAlgebra.Unary (x i) (y i)) :
      (⟨a.len, x⟩ : TermContext (ColorsOverPrism (plain U) P)) ⟶ ⟨_, y⟩ :=
    ⟨fun i => (k i).atInput _ i, Index.unary_disjointUses (x := Index.atCell ⟨_, x⟩) (v := y) k⟩
  have t (x y : Fin a.len → ColorsOverPrism (plain U) P)
      (k : ∀ i, SpatialAlgebra.Unary (x i) (y i)) (l : ∀ i, SpatialAlgebra.Unary (y i) (x i))
      (e : ∀ i, (k i).seq (l i) = Unary.id _) :
      arc x y k ≫ arc y x l = 𝟙 _ := by
    refine TermContext.hom_ext (fun i => ?_)
    change ((l i).atInput _ i).sub (arc x y k).term (arc x y k).apart = _
    erw [Unary.sub_atInput]
    change (l i).post ((k i).atInput _ i) = _
    erw [Unary.post_atInput, e, Unary.atInput_id]
    rfl
  exact ⟨(s.act (Topology.Prism.const Topology.Prism.unit p).op).obj a,
    (Topology.Prism.const P.unop Topology.Prism.unit.point).op,
    ⟨⟨arc _ _ f, arc _ _ g, t _ _ _ _ fg, t _ _ _ _ gf⟩⟩⟩

end

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}

open Cylinder CylinderMovie OAI.Topology.HermitianLine Manifold.Gluing FramedFamily TangleCategory

lemma flatIndex : FlatIndex := ⟨flat_plain⟩

private lemma mirrorBare (h : PhaseMode) (a : Background .bare diskCylinder)
    (x : DecoratedTangle a) :
    ∃ (b : Background h diskCylinder) (y : DecoratedTangle b),
      pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk)
        (flipBand Manifold.Collars.planeDisk) x.tangle.w = y.tangle.w ∧
      pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk)
        (flipBand Manifold.Collars.planeDisk) y.tangle.w = x.tangle.w := by
  obtain ⟨e, rfl⟩ := (Boundary.signatureEquiv Manifold.Collars.planeDisk).surjective a
  change DecoratedTangle e.signature at x
  have l := congrArg Field.frame (mirror_field x)
  have r := congrArg Field.frame (mirror_read x)
  cases h with
  | bare => exact ⟨_,x.mirror,l.symm,r⟩
  | lifted => exact ⟨_,addBackgroundDecoratedTangle (x.mirror).tangle,l.symm,r⟩

private lemma invert {M N : Manifold.Collars.CollaredPiece 2} {a : Background h M}
    {b : Background h N}
    {f : PhasedTangle.Unary a b} {g : PhasedTangle.Unary b a} (x : DecoratedTangle a)
      (y : DecoratedTangle b)
    (e : (g.placements ()).f ∘ (f.placements ()).f = id)
    (p : applyUnary f x = y) (q : applyUnary g y = x) :
    nest g f = selfOp a := by
  refine Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun
      e) (fun _ => x) ?_
  exact (congrArg (applyUnary g) p).trans q

private lemma peakMirror (a : Background h diskCylinder) (x : DecoratedTangle a) :
    ∃ (b : Background h diskCylinder) (f : PhasedTangle.Unary a.opposite b)
      (g : PhasedTangle.Unary b a.opposite),
      nest g f = selfOp _ ∧ nest f g = selfOp _ := by
  obtain ⟨b, y, l, r⟩ := mirrorBare h a.forget x.forget
  obtain ⟨f, fe, p⟩ := (insertionSample_insertion (b := fun _ => a.opposite)
    (fun _ : Unit => flipPlacement Manifold.Collars.planeDisk) (fun _ _ h => (h rfl).elim)
    (fun _ => x.opposite) y (fun _ => r)).exists
  obtain ⟨g, ge, q⟩ := (insertionSample_insertion (b := fun _ => b)
    (fun _ : Unit => unflipPlacement Manifold.Collars.planeDisk) (fun _ _ h => (h rfl).elim)
    (fun _ => y) x.opposite (fun _ => l)).exists
  exact ⟨b, f, g,
    invert x.opposite y (by rw [fe, ge];exact flipBand_involutive.comp_self) p q,
    invert y x.opposite (by rw [fe,ge];exact flipBand_involutive.comp_self) q p⟩

lemma diskLifting : DiskLifting where
  reflected_in_disk {h} {P} a := by
    let p := P.point
    let x := Classical.choice (a.allowed p)
    obtain ⟨b, f, g, d, e⟩ := peakMirror (a.signature p) x
    let c : Color (diskSignatures h) P :=
      ⟨(), fun _ => b, fun _ => ⟨applyUnary f x.opposite⟩, .const _⟩
    obtain ⟨u, v, _, _, l, r⟩ := taut a.out.minus p
    let f' : SpatialAlgebra.Unary (a.out.minus.pull (Topology.Prism.const P p)) c.out :=
      constantFamilyOperationFamily P f
    let g' : SpatialAlgebra.Unary c.out (a.out.minus.pull (Topology.Prism.const P p)) :=
      constantFamilyOperationFamily P g

    have d' : f'.seq g' = Unary.id _ := OperationFamily.ext (fun _ => d) rfl
    have e' : g'.seq f' = Unary.id _ := OperationFamily.ext (fun _ => e) rfl
    exact ⟨c, v.seq f', g'.seq u,
      by rw [Unary.assoc,← Unary.assoc f',d',Unary.id_seq,r],
      by rw [Unary.assoc,← Unary.assoc u,l,Unary.id_seq,e']⟩
  phases_lift {P} a x := by
    have hv : Subsingleton (Hc diskCylinder.inside.X 2) :=
      Hc.vanish_homeo PhaseExtension.diskCylinder_inside (Hc.vanish_vector (by simp [Skein.Euclidean]))
    obtain ⟨l, w, e⟩ := DecoratedTanglePlot.lift_vanish P.cell a.pp x.pp hv
    exact ⟨⟨l, w⟩, ObjectFamily.ext e⟩

lemma extensionLaws [HasColimitsOfSize.{0, 0} DGCat] [HasCofFactorization DGCat] [CofCategory DGCat]
    [HasLimitsOfSize.{0, 0} DGCat] [MatchingAcyclicity DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat] [Finality DGCat] [ContinuousTensor DGCat] :
    ExtensionLaws where
  exists_prismExtension {_ _ _ _ W} p := by
    let o := Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat (ColorsOverPrism W))
    exact ⟨o.prismExtension DGCat p.strictOnSlots.preservesSlots (p.fiberComparison_initialLan _),
      fun Y => o.underlyingCof_eta _ Y⟩
  preserves_segal p _ m s :=
    p.segal_reflectedLan (Grothendieck.splitPrismAction _) (g := 𝟙 _) (by rw [PreservesCuts.underlyingMap, HoAction.id];exact m) s

end

end OAI.Geometry.Skein.SpatialAlgebra
