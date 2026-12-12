import OAI.Geometry.ExoticSphere.AxisComparison
import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.Detection.PolygonVacuum
import OAI.Geometry.ExoticSphere.FilteredComparisons

/-!
A comparison through jets restores the omitted factor and transports a cofiber bound. We give the
detection criterion in terms of the trace and its associated involution.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Restoration.OmittedFactor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose

abbrev BoundaryAlgebra (x : HeightSplitting) (R : PhasedCategories) :=
  R.vacuumEnd .lifted x.Y.withoutBoundary

abbrev restrictedModule (d : Morita.RightAdjoints) (N : OmissionDiagram F O w)
    (k : Morita.PointedLeftModule (BoundaryAlgebra x R) ()) :=
  d.ext N.omitted.localization ((inc R O).pointedBimodule.comp k)

/-- Use separate ordinary denominators in (6.O). -/
def RestrictedCofiberBound (d : Morita.RightAdjoints) (N : OmissionDiagram F O w)
    (k : Morita.PointedLeftModule (BoundaryAlgebra x R) ()) :
    Prop :=
  (restrictedModule d N k).CofiberBound 0

abbrev jetDenominators {Y : Manifold.Collars.CollaredPiece 2}
    {t : Slot → TorusCollar M (nil .lifted Y)}
    {L : Set Incidence.Seam} (V : SewingData F t L) (jet :
        Morita.AlgebraCohomology F.annular.algebra) :=
  Detection.PolygonVacuum.jetDenominators V.localizedEvaluation (fun i => (V.slot i).ring jet)

/-- Through joint ordinary and then jets. -/
structure RestorationSquare (N : OmissionDiagram F O w)
    (jet : Morita.AlgebraCohomology F.annular.algebra) where
  full : Morita.LocalizationAt (jetDenominators N.full jet)
  omitted : Morita.LocalizationAt (jetDenominators N.omitted jet)
  restore : Morita.AlgebraMorphism omitted.target full.target
  commutes : Nonempty ((N.restore.compose full.map).MarkedIso (omitted.map.compose restore))
  bc (d : Morita.RightAdjoints) (k : Morita.PointedLeftModule (BoundaryAlgebra x R) ()) :
    Nonempty (Morita.PointedEquivalence (d.ext omitted.map (restrictedModule d N k))
      (restore.pointedBimodule.comp (d.ext full.map (d.ext N.full.localization k))))

variable {N : OmissionDiagram F O w} {jet : Morita.AlgebraCohomology F.annular.algebra}
  {d : Morita.RightAdjoints}

abbrev RestorationSquare.extendedCap (a : RestorationSquare N jet) (d : Morita.RightAdjoints)
    (k : Morita.PointedLeftModule (BoundaryAlgebra x R) ()) :=
  d.ext a.full.map (d.ext N.full.localization k)

lemma RestrictedCofiberBound.bound_after_restoration {k} (h : RestrictedCofiberBound d N k)
    (a : RestorationSquare N jet) :
    (a.restore.pointedBimodule.comp (a.extendedCap d k)).CofiberBound 0 :=
  Morita.PointedBimodule.CofiberBound.equiv (Morita.PointedBimodule.CofiberBound.comp
      ((d.pairsBijectively (d.chooseAdjoint a.omitted.map)).cofiberBound 0) h) (a.bc d k).some

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Restoration.OmittedFactor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {G H : Morita.DGAlgebra}

structure RestrictionSquare (res : Morita.AlgebraMorphism G H) where
  omittedBase : Morita.DGAlgebra
  restoredBase : Morita.DGAlgebra
  omitted : Morita.AlgebraMorphism omittedBase G
  adjoinFactor : Morita.AlgebraMorphism omittedBase restoredBase
  full : Morita.AlgebraMorphism restoredBase H
  path : (omitted.compose res).MarkedIso (adjoinFactor.compose full)

def BaseChange {A B : Morita.DGAlgebra} (s : Morita.AlgebraMorphism A B)
    (fy : Morita.AlgebraMorphism G H) :=
  ∃ (t : Morita.AlgebraMorphism A G) (u : Morita.AlgebraMorphism B H),
    Morita.BaseChangeSquare s t u fy

theorem BaseChange.strict {A B : Morita.DGAlgebra} {s : Morita.AlgebraMorphism A B}
    {j : Morita.AlgebraMorphism G H}
    (c : BaseChange s j) (p : Morita.LeftStrict s) : Morita.LeftStrict j := by
  obtain ⟨_, _, h⟩ := c
  exact h.horizontal.strict p

def IteratedBaseChange {A B : Morita.DGAlgebra} (s : Morita.AlgebraMorphism A B)
    (goal : ∀ {K : Morita.DGAlgebra}, Morita.AlgebraMorphism K H → Prop)
      (j : Morita.AlgebraMorphism G H) : Prop :=
  ∃ (K : Morita.DGAlgebra) (v : Morita.AlgebraMorphism G K) (f : Morita.AlgebraMorphism K H),
    Nonempty ((v.compose f).MarkedIso j) ∧ BaseChange s v ∧ goal f

lemma IteratedBaseChange.strict {A B : Morita.DGAlgebra} {s : Morita.AlgebraMorphism A B}
    {goal : ∀ {K : Morita.DGAlgebra}, Morita.AlgebraMorphism K H → Prop}
      {j : Morita.AlgebraMorphism G H}
    (q : IteratedBaseChange s goal j) (p : Morita.LeftStrict s)
    (h : ∀ {K} {f : Morita.AlgebraMorphism K H}, goal f → Morita.LeftStrict f) :
    Morita.LeftStrict j := by
  obtain ⟨_, _, _, ⟨c⟩, t, g⟩ := q
  exact ((t.strict p).comp (h g)).path c

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Restoration.OmittedFactor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Function
variable {A B C D : Morita.DGAlgebra}
set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose

structure QuadraticBaseChange (keys : Morita.AlgebraMorphism A B) (b : Morita.AlgebraCohomology B)
    (f : Morita.AlgebraMorphism C D) where
  baseMap : Morita.AlgebraMorphism A C
  extensionMap : Morita.AlgebraMorphism B D
  baseChange : Morita.BaseChangeSquare keys baseMap extensionMap f
  basis : Bijective (fun x : Morita.AlgebraCohomology C × Morita.AlgebraCohomology C =>
    f.ring x.1 + f.ring x.2 * extensionMap.ring b)

structure SplitQuadratic {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
    {f : Morita.AlgebraMorphism C D}
    (g : QuadraticBaseChange keys b f) where
  scalingUnit : (Morita.AlgebraCohomology C)ˣ
  involution : Morita.CentralInvolution D
  factor : involution.val = f.ring scalingUnit * g.extensionMap.ring b

namespace SplitQuadratic
variable {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
  {f : Morita.AlgebraMorphism C D}
variable {g : QuadraticBaseChange keys b f} (v : SplitQuadratic g)

private lemma rebase {S R : Type} [Ring S] [Ring R] [_root_.Algebra ℂ S] [_root_.Algebra ℂ R]
    {f : S →ₐ[ℂ] R} {b y : R} {c : Sˣ} (k : y = f c * b)
    (basis : Bijective (fun x : S × S => f x.1 + f x.2 * b)) :
    Bijective (fun x : S × S => f x.1 + f x.2 * y) := by
  rw [k]
  simp_rw [← mul_assoc, ← map_mul]
  have h : Bijective (fun x : S => x * c) :=
    ⟨fun _ _ => c.isUnit.mul_right_cancel,
      fun z => ⟨z * ↑(c⁻¹), by simp⟩⟩
  exact basis.comp (bijective_id.prodMap h)

lemma basis :
    Bijective (fun x : Morita.AlgebraCohomology C × Morita.AlgebraCohomology C =>
      f.ring x.1 + f.ring x.2 * v.involution.val) := rebase v.factor g.basis

lemma positive (fr : Morita.FractionCalculus) (e : Morita.PositiveFactor v.involution) :
    Morita.LeftStrict (f.compose e.map) := by
  apply Morita.leftStrict_of_bijective fr
  constructor
  · intro x y h
    rw [← sub_eq_zero, ← map_sub, Morita.comp_algebraMap] at h
    have k := e.ker _ h
    rw [mul_add, mul_one] at k
    have : (x-y, x-y) = ((0 : Morita.AlgebraCohomology C), (0 : Morita.AlgebraCohomology C)) :=
      v.basis.1 (by simp only [k, map_zero, zero_mul, add_zero])
    exact sub_eq_zero.mp (Prod.mk.inj this).1
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨⟨a, b⟩, rfl⟩ := v.basis.2 z
    exact ⟨a +
        b, by rw [Morita.comp_algebraMap, map_add, map_add, map_add, map_mul, e.image_eq_one, mul_one]⟩

end SplitQuadratic

def RestrictionSquare.composite {res : Morita.AlgebraMorphism C D} (t : RestrictionSquare res) :=
  t.omitted.compose res

lemma RestrictionSquare.strict {res : Morita.AlgebraMorphism C D} (t : RestrictionSquare res)
    {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
      {g : QuadraticBaseChange keys b t.adjoinFactor}
    (v : SplitQuadratic g) {s : Morita.CentralInvolution D}
    (h : t.full.ring v.involution.val = s.val)
    (p : Morita.LeftStrict t.full) (fr : Morita.FractionCalculus) (z : Morita.PositiveFactors) :
    Morita.LeftStrict (t.composite.compose (z.factor s).map) := by
  obtain ⟨j, bc⟩ := z.baseChange _ h
  have x := (v.positive fr (z.factor _)).comp (bc.horizontal.strict p)
  have y := x.path (Morita.QuasiFunctor.MarkedIso.assoc ..).symm
  have w := y.path (bc.commutes.some.symm.prepend _)
  exact (w.path (Morita.QuasiFunctor.MarkedIso.assoc ..)).path (t.path.symm.append _)

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Restoration.OmittedFactor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords AxisComparison Incidence Sweep Charge.Collar
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose

open JetBounds
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} (walk : AxisComparisons s)
attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

abbrev OmittedSlots := IncidentSlots 3

abbrev HandleSeams := {i : Incidence.Seam // i.val < 3}

abbrev handleSeam_lt_six (i : HandleSeams) : i.val.val < 6 := Nat.lt_trans i.prop (by decide)

variable {G Last : Morita.DGAlgebra} {res : Morita.AlgebraMorphism G Last}

def handleMap :=
  Morita.tensorMapFamily (g := fun i : HandleSeams => (walk _
        (handleSeam_lt_six i)).enhancedAlgebra)
      (k := fun i => (s.localizedVertex i).target)
      (fun i => (walk _ (handleSeam_lt_six i)).comparison)

def OmittedBaseChange (t : RestrictionSquare res) :=
  IteratedBaseChange (Morita.tensorPowerMap OmittedSlots d.estimate.comparison)
    (fun j => BaseChange (handleMap walk) j) t.omitted

variable {wh : TorusAction d.estimate} (br : wh.SlotBaseChange)

def slotMap :=
  Morita.tensorMapFamily (g := fun i : OmittedSlots => (br.atSlot i).D)
    (k := fun _ => d.localizedSlot.target)
    (fun i => (br.atSlot i).toTarget.factor)

def FullBaseChange (t : RestrictionSquare res) :=
  IteratedBaseChange (slotMap br) (fun j =>
    IteratedBaseChange (walk 3 (by decide)).comparison (fun k => BaseChange (handleMap walk) k) j) t.full

variable {walk br}

lemma strict_handleMap (p : Morita.TensorCofiberBound) (q : StrictComparisons walk) :
    Morita.LeftStrict (handleMap walk) :=
  p.tensorFamily (fun i => q _ (handleSeam_lt_six i))

lemma OmittedBaseChange.strict {t : RestrictionSquare res} (p : Morita.TensorCofiberBound)
    (q : StrictComparisons walk)
    (c : OmittedBaseChange walk t) : Morita.LeftStrict t.omitted :=
  IteratedBaseChange.strict c (Morita.LeftStrict.tensorPower p d.estimate.strict)
    (fun t => t.strict (strict_handleMap p q))

lemma FullBaseChange.strict {t : RestrictionSquare res}
    (c : FullBaseChange walk br t) (cu : Morita.HasModuleCounits) (du : Morita.HasCofiberModels)
    (p : Morita.TensorCofiberBound) (q : StrictComparisons walk) (sg : SignRule wh) :
    Morita.LeftStrict t.full := by
  have a : Morita.LeftStrict (slotMap br) :=
    p.tensorFamily (fun i => wh.strict cu du sg (br.atSlot i) (br.surjectivity i))
  apply IteratedBaseChange.strict c a
  intro _ _ g
  exact IteratedBaseChange.strict g (q _ _) (fun t => t.strict (strict_handleMap p q))

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Restoration.OmittedFactor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose

abbrev localizedTraces (N : OmissionDiagram F O w)
    (t : Detection.Traces (R.C x.positiveBoundary) emptyTangle) :
    Detection.Traces N.full.algebra () :=
  (t.restrict (fun _ => emptyTangle) ()).map N.full.localization

abbrev RestorationSquare.traces {N : OmissionDiagram F O w} {jet} (a : RestorationSquare N jet)
    (t : Detection.Traces (R.C x.positiveBoundary) emptyTangle) :=
  (localizedTraces N t).map a.full.map

open JetBounds MvPolynomial

variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}

/-- At vertices, taking Y sign. -/
structure TraceCompatibility (g : VertexCharts F r l) (N : OmissionDiagram F O w)
    (t : Detection.Traces (R.C x.positiveBoundary) emptyTangle) where
  mark (i : Incidence.Seam) : Morita.DegreeZeroClass (F.v i).algebra ()
  square (i) :
    (mark i).toEnd ^ 2 = (F.v i).vertex.localizedEndEval emptyTangle (∏ j : IncidentSlots i, X j)
  central (i) (z) : Commute (mark i).toEnd z
  across (i h) : (g i h).rootAction = (mark i).toEnd
  atSeam (i) : ((localizedTraces N t).seam i).toEnd = (N.full.v i trivial).ring (mark i).toEnd
  atSlot (s) : ((localizedTraces N t).slot s).toEnd = N.full.localizedEvaluation (X s)

lemma TraceCompatibility.isUnit_slot_sub_scalar {N : OmissionDiagram F O w}
    {t : Detection.Traces (R.C x.positiveBoundary) emptyTangle}
    {g : VertexCharts F r l} (i : TraceCompatibility g N t)
    {jet} (a : RestorationSquare N jet) (s : Slot) (z : ℂ) :
    IsUnit (((a.traces t).slot s).toEnd - z • 1) := by
  have ok : X s - z • 1 ∈ Morita.NonvanishingPolynomials slotCap := by
    intro h
    rw [map_sub, rename_X, map_smul, map_one] at h
    apply one_ne_zero (α := ℂ)
    simpa using congrArg (aeval (fun _ => z + 1)) h
  let v := N.full.localizedEvaluation (X s - z • 1)
  have mem : (fun _ => v) ∈ Morita.generatedFamilies (jetDenominators N.full jet) :=
    Submonoid.subset_closure (s := jetDenominators N.full jet) (.inl ⟨_, ok, rfl⟩)
  have h : IsUnit (a.full.map.ring v) := a.full.isLocalization.inverts _ mem ()
  unfold v at h
  rw [map_sub, map_smul, map_one, ← i.atSlot, map_sub, map_smul, map_one] at h
  exact h

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace Restoration.OmittedFactor
variable {A B C D : Morita.DGAlgebra}

set_option genInjectivity false
structure TraceInvolution {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
    {res : Morita.AlgebraMorphism C D}
    (t : RestrictionSquare res) (g : QuadraticBaseChange keys b t.adjoinFactor)
      (l : Detection.Traces D ()) where
  split : SplitQuadratic g
  traces : Detection.Traces t.restoredBase ()
  through : Detection.PreservesTraces t.full traces l
  unit : IsUnit traces.slotProduct
  ratio : split.involution.val * traces.slotProduct = traces.seamProduct
  involution : Morita.CentralInvolution D
  map_involution : t.full.ring split.involution.val = involution.val

variable {keys : Morita.AlgebraMorphism A B} {b : Morita.AlgebraCohomology B}
  {res : Morita.AlgebraMorphism C D} {t : RestrictionSquare res}
variable {g : QuadraticBaseChange keys b t.adjoinFactor} {l : Detection.Traces D ()}

namespace TraceInvolution
variable (i : TraceInvolution t g l)

include i in
lemma invertible_bottom : Morita.IsInvertible l.slotProduct.val := by
  rw [Morita.invertible_iff_isUnit, ← i.through.slotProduct]
  exact i.unit.map t.full.ring

lemma end_ratio : i.involution.val * l.slotProduct = l.seamProduct := by
  have e : t.full.ring i.traces.slotProduct = l.slotProduct := i.through.slotProduct
  rw [← e, ← i.map_involution, ← map_mul, i.ratio]
  exact i.through.seamProduct

lemma fixes_eastern_vacuum {n : Morita.PointedRightModule D ()} (h : l.EastRelation n) :
    n.point ◁ i.involution.val.val = n.point := by
  have e : i.involution.val.val ⋄ l.slotProduct.val = l.seamProduct.val := i.end_ratio
  obtain ⟨_, w, _⟩ := i.invertible_bottom
  unfold Detection.Traces.EastRelation at h
  rw [← Morita.rightAction_one (n.point ◁ _), ← w, ← Morita.rightAction_assoc,
      Morita.rightAction_assoc n.point, e, h, Morita.rightAction_assoc, w, Morita.rightAction_one]

lemma fixes_western_vacuum {k : Morita.PointedLeftModule D ()} (h : l.WestRelation k) :
    i.involution.val.val ▷ k.point = k.point := by
  have e : l.slotProduct.val ⋄ i.involution.val.val = l.seamProduct.val :=
    (i.involution.central l.slotProduct).eq.symm.trans i.end_ratio
  obtain ⟨_, _, w⟩ := i.invertible_bottom
  unfold Detection.Traces.WestRelation at h
  rw [← Morita.one_leftAction (_ ▷ k.point), ← w, Morita.leftAction_assoc,
      ← Morita.leftAction_assoc l.slotProduct.val, e, h, ← Morita.leftAction_assoc, w,
      Morita.one_leftAction]

end TraceInvolution
end Restoration.OmittedFactor

namespace Detection.TracePairing
variable {D C : Morita.DGAlgebra}

def extend (w : TracePairing C ()) (d : Morita.RightAdjoints) (f : Morita.AlgebraMorphism C D) :
    TracePairing D () :=
  ⟨w.traces.map f, w.east.comp f.pointedBimodule, d.ext f w.west⟩

def extendTransport (w : TracePairing C ()) (d : Morita.RightAdjoints)
    (f : Morita.AlgebraMorphism C D) :
    TraceTransport w (w.extend d f) :=
  TraceTransport.move f (Traces.preserves ..) (.refl _) (d.unitMap _ _)

end Detection.TracePairing

namespace Restoration.OmittedFactor
variable {A B C D : Morita.DGAlgebra} {keys : Morita.AlgebraMorphism A B}
  {b : Morita.AlgebraCohomology B} {res : Morita.AlgebraMorphism C D} {t : RestrictionSquare res}
variable {g : QuadraticBaseChange keys b t.adjoinFactor}

lemma cofiber_bound_of_positive_restriction (z : Morita.PositiveFactors) (d : Morita.RightAdjoints)
    (q : Morita.HasModuleCounits) {f : Morita.AlgebraMorphism A B} {s : Morita.CentralInvolution B}
    {k : Morita.PointedLeftModule B ()}
    (p : (f.pointedBimodule.comp k).CofiberBound 0) (e : s.val.val ▷ k.point = k.point)
      (hs : Morita.LeftStrict (f.compose (z.factor s).map)) :
    (d.ext (z.factor s).map k).CofiberBound 0 :=
  hs.reflect_cofiberBound q (z.cofiberBound d e p)

lemma detect_of_extension {w : Detection.TracePairing B ()} (d : Morita.RightAdjoints)
    (f : Morita.AlgebraMorphism B C) {p : ℂ}
    (lit : Detection.Survives (w.east.comp f.pointedBimodule)) (price :
        (d.ext f w.west).CofiberBound 0)
    (unit : IsUnit ((w.traces.slot 10).toEnd - p • 1)) : w.markedPairing.Separates p := by
  apply (w.extendTransport d f).send.reflects_separation
  apply Detection.MarkedPairing.separates_of_invertible (w.extend d f).markedPairing lit price
  have h := unit.map f.ring
  rw [map_sub, map_smul, map_one] at h
  exact (Morita.invertible_iff_isUnit _).mpr h

theorem detect_of_trace_involution (z : Morita.PositiveFactors) (d : Morita.RightAdjoints)
    (fr : Morita.FractionCalculus) (q : Morita.HasModuleCounits)
    (hs : Morita.LeftStrict t.omitted) (fs : Morita.LeftStrict t.full)
    {w : Detection.TracePairing D ()} (i : TraceInvolution t g w.traces)
    (oath : (res.pointedBimodule.comp w.west).CofiberBound 0)
    (live : Detection.Survives w.east) (e : w.traces.EastRelation w.east)
      (a : w.traces.WestRelation w.west)
    (p : ℂ) (unit : IsUnit ((w.traces.slot 10).toEnd - p • 1)) :
    w.markedPairing.Separates p := by
  let v := z.factor i.involution
  have cost : (t.composite.pointedBimodule.comp w.west).CofiberBound 0 :=
    Morita.cofiberBound_comp (hs.of_factorization oath)
  have lit : Detection.Survives (w.east.comp v.map.pointedBimodule) :=
    ⟨(v.isLocalization.relativeBound fr).apply_zero live.1, fun h => live.2 (z.reflects_zero (i.fixes_eastern_vacuum e) h)⟩
  have s := t.strict i.split i.map_involution fs fr z
  exact detect_of_extension d v.map lit (cofiber_bound_of_positive_restriction z d q cost
      (i.fixes_western_vacuum a) s) unit

end Restoration.OmittedFactor

end

end OAI.Geometry.ExoticSphere
