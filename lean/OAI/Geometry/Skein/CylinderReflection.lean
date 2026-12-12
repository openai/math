import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.SewingOperations

/-!
Reflection reverses the orientation of the cylinder and exchanges its ends. Applying it twice
recovers the original decoration and phase.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {k : ℕ}
variable {P : OpenManifold k} {s : Set P.X}

def Cylinder.flipInfiniteCylinder (Y : Manifold.Collars.OrientedManifold 2) :
    (Cylinder.infiniteCylinder Y).X → (Cylinder.infiniteCylinder Y).X :=
  Prod.map id Neg.neg

def Cylinder.flipBand (Y : Manifold.Collars.OrientedManifold 2) : (cylinder Y).X → (cylinder Y).X :=
  Prod.map id reverseBand

theorem Cylinder.flipInfiniteCylinder_involutive : Involutive (Cylinder.flipInfiniteCylinder Y) :=
  fun _ => Prod.ext rfl (neg_neg _)

theorem Cylinder.flipBand_involutive : Involutive (Cylinder.flipBand Y) :=
  fun _ => Prod.ext rfl (Subtype.ext (neg_neg _))

private theorem Cylinder.neg_ori :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation.neg Neg.neg :=
  Manifold.Orientation.negative_real contDiff_id.neg (by intro x; simpa only [deriv_neg, deriv_id'', neg_lt_zero] using (zero_lt_one' ℝ))

theorem Cylinder.flipInfiniteCylinder_here (z) :
    LocalDiffeoAt (Cylinder.infiniteCylinder Y) (Cylinder.infiniteCylinder Y)
      (Cylinder.flipInfiniteCylinder Y) z :=
  localDiffeoAt_id.prod (Cylinder.neg_ori.regular _)

theorem Cylinder.flip_positive :
    Manifold.Orientation.PreservesOrientation Y.cylinder.inside.orientation
      Y.cylinder.inside.orientation.neg (Cylinder.flipBand Y) := by
  have ed :
      Y.cylinder.inside.orientation = Manifold.Orientation.rightFirst Y.orientation
        Manifold.Orientation.bandOrientation :=
    Manifold.Orientation.withBand_eq _
  have eb :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation.neg reverseBand :=
    Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp Cylinder.neg_ori)
  rw [ed, ← Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.PreservesOrientation.identity _).prod eb

theorem Cylinder.flipBand_here (z) :
    LocalDiffeoAt (cylinder Y) (cylinder Y) (Cylinder.flipBand Y) z :=
  Cylinder.flip_positive.regular _

def Cylinder.flipPlacement (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.neg.inside Y.cylinder.inside :=
  ⟨Cylinder.flipBand Y, Cylinder.flip_positive.negL, Cylinder.flipBand_involutive.injective⟩

def Cylinder.unflipPlacement (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.neg.inside :=
  ⟨Cylinder.flipBand Y, Cylinder.flip_positive, Cylinder.flipBand_involutive.injective⟩

theorem Cylinder.ConstantEnds.mirror {e : Cylinder.Boundary h Y}
    {a : Field (Cylinder.infiniteCylinder Y)} {d : ℝ}
    (ha : Cylinder.ConstantEnds e a d) :
    Cylinder.ConstantEnds e.rev (gaugePull (Cylinder.infiniteCylinder Y)
        (Cylinder.flipInfiniteCylinder Y) 1 a) d where
  west z hz := (gaugePull_mono (ha.east _ (le_neg.mpr hz))).trans
    (Cylinder.pullField_comp (Cylinder.flipInfiniteCylinder_here z).smoothAt smoothAt_fst _)
  east z hz := (gaugePull_mono (ha.west _ (neg_le_neg hz))).trans
    (Cylinder.pullField_comp (Cylinder.flipInfiniteCylinder_here z).smoothAt smoothAt_fst _)

def Cylinder.ExtendedDecoration.mirror {e : Cylinder.Boundary h Y}
    (a : Cylinder.ExtendedDecoration e) :
    Cylinder.ExtendedDecoration e.rev where
  field := gaugePull (Cylinder.infiniteCylinder Y) (Cylinder.flipInfiniteCylinder Y) 1 a.field
  phaseCondition := by
    rw [e.rev.same.symm]
    intro z
    exact (a.phaseCondition (Cylinder.flipInfiniteCylinder Y z)).pull
      (Cylinder.flipInfiniteCylinder_here z).smoothAt
      (.of_forall fun _ => trivial) .refl
      (fun y => ((a.phaseCondition _).regularFrame.surjective y).comp (Cylinder.flipInfiniteCylinder_here z).bij.2)
  small := a.small.mono fun _ t _ => Cylinder.pullField_blank (t _)
  constantEnds := let ⟨_, h₀, h₁, H⟩ := a.constantEnds; ⟨_, h₀, h₁, H.mirror⟩

theorem Cylinder.ExtendedDecoration.mirror_mirror {e : Cylinder.Boundary h Y}
    (a : Cylinder.ExtendedDecoration e) :
    a.mirror.mirror = a := by
  refine Cylinder.ExtendedDecoration.ext (funext fun z => ?_)
  refine (Cylinder.pullField_comp (Cylinder.flipInfiniteCylinder_here z).smoothAt
      (Cylinder.flipInfiniteCylinder_here _).smoothAt a.field).trans ?_
  rw [Cylinder.flipInfiniteCylinder_involutive.comp_self, gaugePull_id]

theorem Cylinder.ExtendedDecoration.mirror_through (d : PhasedTangle.Boundary h Y.toOpenManifold) :
    (Cylinder.ExtendedDecoration.through d).mirror = Cylinder.ExtendedDecoration.through d :=
  Cylinder.ExtendedDecoration.ext (funext fun z => Cylinder.pullField_comp
      (Cylinder.flipInfiniteCylinder_here z).smoothAt smoothAt_fst _)

theorem Cylinder.ExtendedDecorationFamily.mirror {e : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, Cylinder.ExtendedDecoration (e p)}
    (ha : Cylinder.ExtendedDecorationFamily P s a) :
    Cylinder.ExtendedDecorationFamily P s (fun p => (a p).mirror) where
  boundary := ha.boundary.rev
  phaseCondition := by
    simp only [← fun p => (e p).rev.same]
    intro z hz
    exact Cylinder.phaseAt_fixed ha.phaseCondition hz (Cylinder.flipInfiniteCylinder_here
        _).smoothAt (Cylinder.flipInfiniteCylinder_here _).bij.2
  small := ha.small.mono fun _ t p hp _ => Cylinder.pullField_blank (t p hp _)
  constantEnds := let ⟨_, h₀, h₁, H⟩ := ha.constantEnds; ⟨_, h₀, h₁, fun p hp => (H p hp).mirror⟩

section
variable {e : Cylinder.Boundary h Y}

def PhasedTangle.DecoratedTangle.mirror (a : DecoratedTangle e.signature) :
    DecoratedTangle e.rev.signature :=
  a.flat.mirror.act

theorem Cylinder.extendedDecoration_mirror (a : DecoratedTangle e.signature) :
    a.mirror.flat = a.flat.mirror :=
  Cylinder.ExtendedDecoration.act_extendedDecoration _

theorem Cylinder.mirror_mirror (a : DecoratedTangle e.signature) : a.mirror.mirror = a := by
  rw [DecoratedTangle.mirror, Cylinder.extendedDecoration_mirror,
      Cylinder.ExtendedDecoration.mirror_mirror, DecoratedTangle.flat_decoratedTangle]

theorem Cylinder.mirror_act (a : Cylinder.ExtendedDecoration e) : a.act.mirror = a.mirror.act := by
  rw [DecoratedTangle.mirror, Cylinder.ExtendedDecoration.act_extendedDecoration]

theorem Cylinder.mirror_field (a : DecoratedTangle e.signature) :
    a.mirror.field = gaugePull (cylinder Y) (Cylinder.flipBand Y) 1 a.field := by
  rw [← a.flat_decoratedTangle, Cylinder.mirror_act]
  funext z
  exact (Cylinder.pullField_comp (Cylinder.bandIncl_here z).smoothAt
      (Cylinder.flipInfiniteCylinder_here _).smoothAt a.flat.field).trans
    (Cylinder.pullField_comp (Cylinder.flipBand_here z).smoothAt (Cylinder.bandIncl_here _).smoothAt a.flat.field).symm

theorem Cylinder.mirror_read (a : DecoratedTangle e.signature) :
    gaugePull (cylinder Y) (Cylinder.flipBand Y) 1 a.mirror.field = a.field := by
  rw [← Cylinder.mirror_field, Cylinder.mirror_mirror]

theorem Cylinder.mirror_forget (a : DecoratedTangle e.signature) :
    (DecoratedTangle.mirror (e := e.forget) a.forget) = a.mirror.forget :=
  DecoratedTangle.unphased_ext (tangle_ext <|
    (congrArg Field.frame (Cylinder.mirror_field (e := e.forget) a.forget)).trans
    (congrArg Field.frame (Cylinder.mirror_field a)).symm)

def Cylinder.Boundary.flipRaw (e : Cylinder.Boundary h Y) (a : Undecorated e.signature) :
    Undecorated e.rev.signature :=
  (unphasedDecoratedTangle e.forget.signature a).mirror.tangle

theorem Cylinder.flipRaw_read (a : Undecorated e.signature) :
    pullFrame (cylinder Y) (Cylinder.flipBand Y) (e.flipRaw a).w = a.w :=
  congrArg Field.frame (Cylinder.mirror_read (unphasedDecoratedTangle e.forget.signature a))

theorem Cylinder.flipRaw_cov (a : DecoratedTangle e.signature) :
    e.flipRaw a.tangle = a.mirror.tangle :=
  tangle_ext (congrArg (fun x => x.tangle.w) (Cylinder.mirror_forget a))

end

theorem PhasedTangle.DecoratedTangleFamilyOn.mirror
    {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, DecoratedTangle (e p).signature}
    (ha : DecoratedTangleFamilyOn P s a) :
    DecoratedTangleFamilyOn P s (fun p => (a p).mirror) :=
  ha.flat.mirror.act

theorem Cylinder.family_flip_raw {e : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, Undecorated (e p).signature}
    (ha : UndecoratedFamilyOn P s (fun p => (e p).signature) a) :
    UndecoratedFamilyOn P s (fun p => (e p).rev.signature) (fun p => (e p).flipRaw (a p)) :=
  (DecoratedTangleFamilyOn.of_unphased (a := fun p => unphasedDecoratedTangle (e p).forget.signature
        (a p)) ha).mirror.undecorated

theorem Cylinder.flip_phaseCompat (e : Cylinder.Boundary h Y) :
    GaugeOn h e.signature.phases (e.rev.signature.phases ∘ Cylinder.flipBand Y) 1 univ := by
  rw [show e.rev.signature.phases ∘ Cylinder.flipBand Y = e.signature.phases from
    funext fun _ => congrFun e.same _]
  exact .refl

theorem Cylinder.flip_phaseCompat_family (e : P.X → Cylinder.Boundary h Y) :
    GaugeOn h
      (fun z : P.X × (cylinder Y).X => (e z.1).signature.phases z.2)
      (fun z => (e z.1).rev.signature.phases (Cylinder.flipBand Y z.2)) 1
      (Prod.fst ⁻¹' s) := by
  rw [show (fun z : P.X × (cylinder Y).X => (e z.1).rev.signature.phases
        (Cylinder.flipBand Y z.2)) =
    fun z => (e z.1).signature.phases z.2 from
    funext fun z => congrFun (e z.1).same _]
  exact .refl

private theorem Cylinder.flip_all (y : (cylinder Y).X) :
    y ∈ ⋃ _ : Unit, range (Cylinder.flipBand Y) :=
  mem_iUnion.mpr ⟨(), _, Cylinder.flipBand_involutive y⟩

/-- Mirror op on a signature with orientation reversed. -/
def Cylinder.Boundary.flip (e : Cylinder.Boundary h Y) :
    Insertion (fun _ : Unit => e.signature.opposite) e.rev.signature where
  placements _ := Cylinder.flipPlacement Y
  disjoint_ranges _ _ ne := (ne rfl).elim
  insertRaw a := e.flipRaw (undecoratedBack e.signature (a ()))
  pull_insertRaw _ _ := Cylinder.flipRaw_read _
  insertRaw_eq_off _ _ _ h := (h (Cylinder.flip_all _)).elim
  gauges _ := 1
  gaugeOn _ := Cylinder.flip_phaseCompat e
  insert a := (decoratedTangleBack e.signature (a ())).mirror
  underlying_insert _ := (Cylinder.flipRaw_cov _).symm
  pull_insert _ _ := Cylinder.mirror_read _
  insert_eq_off _ _ _ h := (h (Cylinder.flip_all _)).elim

theorem Cylinder.BoundaryFamily.flip {e : P.X → Cylinder.Boundary h Y}
    (he : Cylinder.BoundaryFamily P s e) :
    InsertionFamilyOn P s (fun p => (e p).flip) where
  dom _ := he.signature.opposite
  cod := he.rev.signature
  smooth _ _ _ := ((Cylinder.flipBand_here _).smoothAt.comp smoothAt_snd).smoothGermWithin
  gauge _ := Cylinder.flip_phaseCompat_family e
  insertRaw_familyOn _ _ _ h := Cylinder.family_flip_raw (h ()).back
  insert_familyOn _ _ _ h := (h ()).back.mirror

/-- Mirror op to a signature with orientation reversed. -/
def Cylinder.Boundary.unflip (e : Cylinder.Boundary h Y) :
    Insertion (fun _ : Unit => e.signature) e.rev.signature.opposite where
  placements _ := Cylinder.unflipPlacement Y
  disjoint_ranges _ _ ne := (ne rfl).elim
  insertRaw a := undecoratedOpposite _ (e.flipRaw (a ()))
  pull_insertRaw _ _ := Cylinder.flipRaw_read _
  insertRaw_eq_off _ _ _ h := (h (Cylinder.flip_all _)).elim
  gauges _ := 1
  gaugeOn _ := Cylinder.flip_phaseCompat e
  insert a := (a ()).mirror.opposite
  underlying_insert _ := congrArg (undecoratedOpposite _) (Cylinder.flipRaw_cov _).symm
  pull_insert _ _ := Cylinder.mirror_read _
  insert_eq_off _ _ _ h := (h (Cylinder.flip_all _)).elim

theorem Cylinder.BoundaryFamily.unflip {e : P.X → Cylinder.Boundary h Y}
    (he : Cylinder.BoundaryFamily P s e) :
    InsertionFamilyOn P s (fun p => (e p).unflip) where
  dom _ := he.signature
  cod := he.rev.signature.opposite
  smooth _ _ _ := ((Cylinder.flipBand_here _).smoothAt.comp smoothAt_snd).smoothGermWithin
  gauge _ := Cylinder.flip_phaseCompat_family e
  insertRaw_familyOn _ _ _ h := (Cylinder.family_flip_raw (h ())).opposite
  insert_familyOn _ _ _ h := (h ()).mirror.opposite

theorem Cylinder.Boundary.forget_flip (e : Cylinder.Boundary h Y) : e.flip.forget = e.forget.flip :=
  Insertion.unphased_ext (fun _ => rfl) rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E} {e : s → Cylinder.Boundary h Y}

theorem Cylinder.BoundaryPiecewiseSmooth.flip (he : Cylinder.BoundaryPiecewiseSmooth e) :
    InsertionPlot (fun p => (e p).flip) :=
  Cylinder.op_plotFilter.mpr ((Cylinder.boundary_plotFilter.mp he).mono fun _ h => h.flip)

theorem Cylinder.BoundaryPiecewiseSmooth.unflip (he : Cylinder.BoundaryPiecewiseSmooth e) :
    InsertionPlot (fun p => (e p).unflip) :=
  Cylinder.op_plotFilter.mpr ((Cylinder.boundary_plotFilter.mp he).mono fun _ h => h.unflip)

theorem PhasedTangle.DecoratedTanglePlot.mirror {a : ∀ p, DecoratedTangle (e p).signature}
    (ha : DecoratedTanglePlot a) :
    DecoratedTanglePlot (fun p => (a p).mirror) :=
  Cylinder.act_plotFilter.mpr ((Cylinder.act_plotFilter.mp ha).mono fun _ h => h.mirror)

end

end OAI.Geometry.Skein
