import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.Geometry.ExoticSphere.Charge.CollarAction
import OAI.Geometry.ExoticSphere.Charge.MatchingAction
import OAI.Geometry.ExoticSphere.Detection.SlotWindows
import OAI.Geometry.ExoticSphere.Width.EasternBaseChange

/-!
The sewing and omission diagrams relate localized evaluations on the handle and cable factors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.Collar
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep

def denominators (L : Set Incidence.Seam) : Set (Morita.PolynomialRing Slot) :=
  ↑(Submonoid.closure (⋃ i ∈ L, MvPolynomial.rename Subtype.val '' seamDenominators i))

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
set_option genInjectivity false

structure SewingData (F : CollarData H b pin P)
    {Y : Manifold.Collars.CollaredPiece 2} (w : Slot → TorusCollar M (nil .lifted Y))
      (L : Set Incidence.Seam) where
  full : Morita.PolynomialLocalization (ZeroWidthSubcategory R b w) (denominators L)
  weight (s : Slot) :
    (full.endEval (emptyThinWire R b w) (MvPolynomial.X s)).val =
      (R.post .lifted _ Y (w s)).mapCohomology (i := ()) (i' := ()) pin.val
  slot (s : Slot) : Morita.AlgebraMorphism F.annular.algebra (full.endAlgebra (emptyThinWire R b w))
  commutes (s) : Nonempty (((F.annular.slot.endMap emptyTangle).compose (slot s)).MarkedIso
    ((R.post .lifted _ Y (w s)).compose (full.endMap (emptyThinWire R b w))))
  v (i : Incidence.Seam) (h : i ∈ L) : Morita.AlgebraMorphism (F.v i).algebra (full.endAlgebra (emptyThinWire R b w))
  low (s) (h : lo s ∈ L) :
    Nonempty ((slot s).MarkedIso (((F.v _).leg (low s).2).compose (v _ h)))
  high (s) (h : hi s ∈ L) :
    Nonempty ((slot s).MarkedIso (((F.annular.turn (flipSlot s)).compose
      ((F.v _).leg (high s).2)).compose (v _ h)))

  tuple : (∀ i : L, (F.v i).category) → full.perfectCategory H
  dense (I : L → Type) (g : ∀ i, I i → (F.v i).category)
    (gen : ∀ i : L, (F.v i).category.Generates (g i)) :
    (full.perfectCategory H).Generates (fun x : ∀ i, I i => tuple (fun i => g i (x i)))

namespace SewingData
variable {F : CollarData H b pin P} {Y : Manifold.Collars.CollaredPiece 2}
  {w : Slot → TorusCollar M (nil .lifted Y)}
variable {L : Set Incidence.Seam} (N : SewingData F w L)

abbrev category := N.full.perfectCategory H

abbrev unit : N.category := (N.full.perfectHull H).includeObj (emptyThinWire R b w)

abbrev algebra := N.full.endAlgebra (emptyThinWire R b w)

abbrev localization := N.full.endMap (emptyThinWire R b w)

abbrev rawEvaluation := N.full.endEval (emptyThinWire R b w)

abbrev localizedEvaluation := N.full.localizedEndEval (emptyThinWire R b w)

theorem slot_eq_eval_X (s) :
    (N.slot s).onEnd () F.annular.parameter = N.localizedEvaluation (MvPolynomial.X s) := by
  have h := (N.commutes s).some.map (i := ()) (i' := ()) pin.val
  have t :=
    ((F.annular.slot.endMap emptyTangle).compose_h (N.slot s) (i := ())
        (i' := ()) pin.val).symm.trans
    (h.trans ((R.post .lifted _ Y (w s)).compose_h (N.localization) (i := ()) (i' := ()) pin.val))
  rw [← N.weight] at t
  rw [← F.annular.pinned] at t
  exact t

structure OrthogonalBlocks (T : TorusLines F.annular) : Prop where
  blockDegree (g : ∀ i : L, IncidentLabels i) :
    let q := N.tuple (fun i => (F.v i).block T (g i))
    N.category.Orthogonal q N.unit ∨ N.category.DiagonalRetract q N.unit
  tupleDegree (x : ∀ i : L, (F.v i).category) (i : L) : (F.v i).OrthogonalComplement T (x i) → N.category.Orthogonal (N.tuple x) N.unit

end SewingData

abbrev includedSeams : Set Seam := {i | i ≠ 3}

def inc (R : PhasedCategories) (O : WestComplement P) :=
  R.post .lifted O.interior.withoutBoundary r.Y.withoutBoundary O.inclusion

structure OmissionDiagram (F : CollarData H b pin P) (O : WestComplement P)
    (w : Slot → TorusCollar M r.positiveBoundary) where
  full : SewingData F (Y := r.Y.withoutBoundary) w Set.univ
  embed (i) : Manifold.Collars.OrientedEmbedding (negativePortPiece P i).inside r.Y
  atVertex (i) : (embed i).f =
    r.seamInclusion ∘ (P.cut.incl i).point ∘ (negativePortPiece P i).interiorInclusion
  commutesVertex (i) :
    Nonempty ((((F.v i).vertex.endMap emptyTangle).compose (full.v i trivial)).MarkedIso
      ((R.post .lifted _ r.Y.withoutBoundary (embed i)).compose full.localization))
  restrictedSlots : Slot → TorusCollar M (nil .lifted O.interior.withoutBoundary)
  foot (s) : O.inclusion.f ∘ (restrictedSlots s).f = (w s).f
  omitted : SewingData F (Y := O.interior.withoutBoundary) restrictedSlots includedSeams
  restore : Morita.AlgebraMorphism omitted.algebra full.algebra
  fill : Nonempty ((omitted.localization.compose restore).MarkedIso ((inc R O).compose full.localization))
  atSlot (s) : Nonempty (((omitted.slot s).compose restore).MarkedIso (full.slot s))
  atPier (i h) : Nonempty (((omitted.v i h).compose restore).MarkedIso (full.v i trivial))

variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M r.positiveBoundary}

def OmissionDiagram.respectsDegrees (S : OmissionDiagram F O w) (T : TorusLines F.annular) : Prop :=
  S.full.OrthogonalBlocks T ∧ S.omitted.OrthogonalBlocks T

end Charge.Collar

end

end OAI.Geometry.ExoticSphere

namespace OAI

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.DiagonalRetract.vanishing
    {S : Morita.BundledCategory} {x y : S} (h : S.DiagonalRetract x y)
    {P : Morita.RightModule S.underlying} (z : Subsingleton (P.cohomology () y)) :
    Subsingleton (P.cohomology () x) := by
  obtain ⟨n, s, u, v, c, e⟩ := h
  constructor
  intro a b
  change _ = S.underlying.one x at e
  rw [← Morita.rightAction_one a, ← Morita.rightAction_one b, ← e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, ⟨t, _⟩, _⟩ := c i
  have z' : Subsingleton (P.cohomology () (s i)) := t.symm ▸ z
  rw [← Morita.rightAction_assoc, ← Morita.rightAction_assoc, z'.allEq (a ◁ v i) (b ◁ v i)]

namespace Geometry.ExoticSphere.Charge.Collar.SewingData
open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {Y : Manifold.Collars.CollaredPiece 2}
  {w : Slot → TorusCollar M (nil .lifted Y)}
variable {L : Set Incidence.Seam} {N : SewingData F (Y := Y) w L}

theorem OrthogonalBlocks.block {T : TorusLines F.annular} (vertexBlockLaws : ∀ i, (F.v i).BlockLaws T)
    (costs : N.OrthogonalBlocks T) :
    N.category.GeneratesWithOrthogonal N.unit := by
  let I := fun i : L => IncidentLabels i ⊕ Subtype ((F.v i).OrthogonalComplement T)
  let g : ∀ i, I i → (F.v i).category := fun i : L => Sum.elim ((F.v i).block T) Subtype.val
  intro Q z out
  apply N.dense I g (fun i => (vertexBlockLaws i).generates) Q
  intro x
  by_cases c : ∀ i, ∃ s, x i = Sum.inl s
  · choose s h using c
    have r : x = fun i => Sum.inl (s i) := funext h
    subst x
    exact (costs.blockDegree s).elim (out _) fun a => a.vanishing z
  push Not at c
  obtain ⟨i, h⟩ := c
  apply out
  apply costs.tupleDegree _ i
  cases e : x i with
  | inl => exact (h _ e).elim
  | inr y => exact y.prop

end Geometry.ExoticSphere.Charge.Collar.SewingData

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.Collar
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords Decomposition Incidence Sweep

variable {r : HeightSplitting} {P : SeamDecomposition r}

def handles (R : PhasedCategories) (bars : BarDecomposition P) :=
  Morita.tensorFamily fun i : Fin 3 => R.vacuumEnd .lifted
    (bars.prisms i.castSucc).page.toCollaredPiece

variable {M : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}

def cableSlots : Fin 2 → IncidentSlots 7 :=
  ![⟨2, by decide⟩, ⟨7, by decide⟩]

lemma cableSlots_pin : ∀ i, incidentCap 7 (cableSlots i) = matchCap (cableMatch i) := by decide

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily

structure CableCoefficient (F : CollarData H b pin P) where
  map : Morita.AlgebraMorphism (Morita.tensorPower F.annular.algebra (Fin 2)) (F.v 7).algebra
  via (i) : Nonempty (((Morita.includePowerFactor _ i).compose map).MarkedIso ((F.v 7).leg (cableSlots i)))

variable {F : CollarData H b pin P}

abbrev CableCoefficient.coeff (c : CableCoefficient F) := c.map.pointedBimodule.left

abbrev HandleCoefficients (F : CollarData H b pin P) (bars : BarDecomposition P) :=
  HandleCoefficient F.annular.parameter (handles R bars)

variable {bars : BarDecomposition P} {w : Slot → TorusCollar M r.positiveBoundary}

structure InducedModule (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (z : Morita.PointedRightModule (ZeroWidthSubcategory R b w) (emptyThinWire R b w)) where
  all : Morita.PointedRightModule N.full.target (emptyThinWire R b w)
  leave : Morita.PointedMap (z.comp (N.full.map.pointedAt _)) all

variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {z : Morita.PointedRightModule (ZeroWidthSubcategory R b w) (emptyThinWire R b w)}

def pageCoefficient (h : HandleCoefficients F bars) (c : CableCoefficient F) :
    Morita.PointedLeftModule (matchingAlgebra F.annular.algebra) () :=
  Morita.tensorLeftModules h.coeff c.coeff

structure DiagonalProjection (v : InducedModule N z) (h : HandleCoefficients F bars)
    (c : CableCoefficient F) (p : MatchingAction F.annular.parameter) where
  n : Morita.PointedRightModule N.algebra ()
  proj : Morita.PointedMap (Morita.atEndRight v.all) n
  decomposition : p.MatchedCapDecomposition N.slot (pageCoefficient h c) n

end Charge.Collar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.Collar
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords Decomposition Incidence Sweep
variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {M : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {bars : BarDecomposition P}
  {w : Slot → TorusCollar M r.positiveBoundary}

namespace DiagonalProjection
variable {N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ}
variable {z : Morita.PointedRightModule (ZeroWidthSubcategory R b w) (emptyThinWire R b w)}
variable {v : InducedModule N z} {h : HandleCoefficients F bars} {c : CableCoefficient F}
  {p : MatchingAction F.annular.parameter}

def tracePairing (u : DiagonalProjection v h c p) (b₀ : Morita.RightAdjoints)
    (t : Detection.Traces (R.C r.positiveBoundary) emptyTangle) (k : Morita.PointedLeftModule
        (R.C r.positiveBoundary) emptyTangle) :
    Detection.TracePairing N.algebra () :=
  ⟨(t.restrict (fun _ => emptyTangle) ()).map N.localization, u.n, b₀.ext N.localization
      (Morita.atEndLeft (A := R.C r.positiveBoundary) k)⟩

private theorem endCut {I J : Type} {A : Morita.IndexedCategory I} (f : J → I) (j)
    (k : Morita.PointedLeftModule A (f j)) :
    Morita.atEndLeft (Morita.restrictLeft f j k) = (show Morita.PointedLeftModule
        ((A.restrict f).endAlgebra j) () from Morita.atEndLeft (A := A) k) := rfl

private theorem endMarks {I J : Type} {A : Morita.IndexedCategory I} {L : Morita.IndexedCategory J}
    (f : J → I) (j)
    (F : Morita.QuasiFunctor (A.restrict f) L id) (t : Detection.Traces A (f j)) :
    ((t.restrict f j).map F).restrict (fun _ => j) () =
      (t.restrict (fun _ => f j) ()).map (F.endAt j) := rfl

private def finale {I J : Type} {A : Morita.IndexedCategory I} {L : Morita.IndexedCategory J}
    (f : J → I) (j : J)
    (t : Detection.Traces A (f j)) (k : Morita.PointedLeftModule A (f j))
    (z : Morita.PointedRightModule (A.restrict f) j)
    {S} {F : Morita.QuasiFunctor (A.restrict f) L id} (h : Morita.IsLocalization S F)
    (r : Morita.PerfectHull L) (bl : r.category.GeneratesWithOrthogonal (r.includeObj j))
    {Z : Morita.PointedRightModule L j} {n : Morita.PointedRightModule (L.endAlgebra j) ()}
    (v : Morita.PointedMap (z.comp (F.pointedAt j)) Z) (p : Morita.PointedMap
        (Morita.atEndRight Z) n)
    (b₀ : Morita.RightAdjoints) (b₁ : Morita.LocalizedEndBaseChange) (b₂ : Morita.BlockRestriction)
      (b₃ : Morita.RestrictionCalculus) :
    Detection.TraceTransport ⟨t.restrict f j, z, Morita.restrictLeft f j k⟩
      ⟨(t.restrict (fun _ => f j) ()).map (F.endAt j), n, b₀.ext (F.endAt j)
          (show Morita.PointedLeftModule ((A.restrict f).endAlgebra j) () from Morita.atEndLeft
            (A := A) k)⟩ := by
  rw [← endMarks, ← endCut f j k]
  let d : Detection.TracePairing L j :=
    ⟨(t.restrict f j).map F, Z, b₀.ext F (Morita.restrictLeft f j k)⟩
  let move : Detection.TraceTransport ⟨t.restrict f j, z, Morita.restrictLeft f j k⟩ d :=
    Detection.TraceTransport.move F (Detection.Traces.preserves ..) v (b₀.unitMap _ _)
  let corner := b₂.transport b₃ r bl d
  let left := (b₁.commute b₀ h (Morita.restrictLeft f j k)).symm.toPointedMap
  let change := Detection.TraceTransport.change (t := d.atEndAlgebra.traces) p left
  exact (move.trans corner).trans change

def normalize (u : DiagonalProjection v h c p) {T : TorusLines F.annular}
    (vertexBlockLaws : ∀ i, (F.v i).BlockLaws T) (costs : N.OrthogonalBlocks T)
    (b₀ : Morita.RightAdjoints) (b₁ : Morita.LocalizedEndBaseChange) (b₂ : Morita.BlockRestriction)
      (b₃ : Morita.RestrictionCalculus)
    (t : Detection.Traces (R.C r.positiveBoundary) emptyTangle) (k : Morita.PointedLeftModule
        (R.C r.positiveBoundary) emptyTangle) :
    Detection.TraceTransport ⟨t.restrict (underlyingWire b w) _, z, Morita.restrictLeft
        (underlyingWire b w) _ k⟩ (u.tracePairing b₀ t k) :=
  finale (underlyingWire b w) (emptyThinWire R b w) t k z N.full.isLocalization _
    (costs.block vertexBlockLaws) v.leave u.proj b₀ b₁ b₂ b₃

end DiagonalProjection

end Charge.Collar

end

end OAI.Geometry.ExoticSphere

/-! Vacuum algebra names at the joint. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep

abbrev vacuumAlgebra (R : PhasedCategories) (M : Manifold.Collars.CollaredPiece 2) : Morita.DGAlgebra :=
  R.vacuumEnd .lifted M

def invVac (R : PhasedCategories) (M : Manifold.Collars.CollaredPiece 2) :
    Morita.AlgebraMorphism (vacuumAlgebra R M.neg) (vacuumAlgebra R M).op :=
  (R.unrev (nil .lifted M)).toEnd (show PhasedTangle (nil .lifted M.neg) from emptyTangle)
    emptyTangle rfl

section leg
variable (c : Gluing) (R : PhasedCategories)
variable {b : Manifold.Gluing.OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {L N : Manifold.Collars.OrientedBody b} (s : Manifold.Collars.OrientedCut Y L N)

def vacuumFoot :
    Morita.AlgebraMorphism (vacuumAlgebra R ⟨_, L⟩ ▪ vacuumAlgebra R ⟨_, N⟩)
      (vacuumAlgebra R Y.withoutBoundary) :=
  (c.gluingFunctor R s (0 : PhasedPoints .lifted _)).toEnd (emptyTangle, emptyTangle) emptyTangle
    (c.glue_empty s .lifted)

def firstFoot :
    Morita.AlgebraMorphism (vacuumAlgebra R ⟨_, L⟩) (vacuumAlgebra R Y.withoutBoundary) :=
  (Morita.includeLeft _ _).compose (vacuumFoot c R s)

def lastFoot :
    Morita.AlgebraMorphism (vacuumAlgebra R ⟨_, N⟩) (vacuumAlgebra R Y.withoutBoundary) :=
  (Morita.includeRight _ _).compose (vacuumFoot c R s)

end leg

abbrev seamChamber (r : HeightSplitting) := r.seamPiece.toCollaredPiece

abbrev matchChamber (r : HeightSplitting) := r.matchPiece.toCollaredPiece

abbrev slotChamber (r : HeightSplitting) := r.slotPiece.toCollaredPiece

section
variable (R : PhasedCategories) (r : HeightSplitting)

abbrev barBoundary := r.barPiece.toCollaredPiece.orientedBoundary.withoutBoundary

abbrev capBoundary := r.capPiece.toCollaredPiece.orientedBoundary.withoutBoundary

abbrev matchAlgebra := vacuumAlgebra R (matchChamber r)

abbrev slotAlgebra := vacuumAlgebra R (slotChamber r)

abbrev barAlgebra := vacuumAlgebra R (barBoundary r)

abbrev capAlgebra := vacuumAlgebra R (capBoundary r)

abbrev positiveAlgebra := (R.C r.positiveBoundary).endAlgebra emptyTangle

abbrev negativeAlgebra := (R.C r.negativeBoundary).endAlgebra emptyTangle

end

structure SlotEmbedding (m : Models) {r : HeightSplitting} (P : SeamDecomposition r) where
  site : Slot → Manifold.Collars.OrientedEmbedding m.torus.cylinder.inside (slotChamber r).neg.inside
  chart (s) (z) (w : Manifold.Gluing.Band) :
    (slotChamber r).neg.interiorInclusion ((site s).f (z, w)) =
      (P.slot.component s).point (z, ⟨w.val, w.prop.1.le, w.prop.2.le⟩)

variable {m : Models} {r : HeightSplitting} {P : SeamDecomposition r}

def SlotEmbedding.τ (w : SlotEmbedding m P) (R : PhasedCategories) (s : Slot) :
    Morita.AlgebraMorphism (vacuumEnd m R) (slotAlgebra R r).op :=
  (R.post _ _ _ (w.site s)).compose (invVac R (slotChamber r))

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {b : BarDecomposition P} {c : CapDecomposition b}

section
variable (s : Detection.SewnEvaluation Q) (r : HeightSplitting)

abbrev matchToBar : Morita.AlgebraMorphism (matchAlgebra R r) (barAlgebra R r) :=
  lastFoot s.sewing.gluing R (s.polygonGluing r).left

abbrev matchToCap :
    Morita.AlgebraMorphism (vacuumAlgebra R (matchChamber r).neg) (capAlgebra R r) :=
  firstFoot s.sewing.gluing R (s.polygonGluing r).right

abbrev slotsToCap : Morita.AlgebraMorphism (slotAlgebra R r) (capAlgebra R r) :=
  lastFoot s.sewing.gluing R (s.polygonGluing r).right

def viewVac : Morita.AlgebraMorphism (positiveAlgebra R r) (negativeAlgebra R r).op :=
  (s.reverseBoundary r).functor.toEnd emptyTangle emptyTangle rfl

end

variable (s : Detection.SewnEvaluation Q) (e : EastCharts c)

abbrev Bars := (s.bars e).pointedModule

abbrev Cap := (s.cap e).pointedModule

def capEval : Morita.PointedLeftModule (capAlgebra R r) () :=
  Morita.atEndLeft (ExteriorAction.Cap s e)

variable {s e} {σ : Width.PageRows R e} (β : Width.PageLocalization s e σ)

def BarModule : Morita.PointedLeftModule (R.C (boundarySite .lifted r.barPiece)) emptyTangle :=
  ⟨β.page, β.change.cohomMap (ExteriorAction.Bars s e).point, β.change.cohomMap.map_degree
      (ExteriorAction.Bars s e).point_degree⟩

def barModuleEval : Morita.PointedLeftModule (barAlgebra R r) () := Morita.atEndLeft (BarModule β)

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere
