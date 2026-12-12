import OAI.CategoryTheory.BigradedDG.BarFiltration
import OAI.Geometry.ExoticSphere.WesternMarkedTube

/-!
The seam diagram records torus charges, their eigenvalues after scalar extension and the grading
shifts from transferring a torus action across a collar.
-/

/-! `t` is the squared trace/determinant. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Set Function
open Polynomial AddMonoidAlgebra

namespace Width.TraceRatios

variable {I : Type}

abbrev TracePolynomial := MvPolynomial I ℂ

variable (f : I → Fin 4)

structure TraceParameters (I : Type) (S : Type) [CommRing S] [_root_.Algebra ℂ S] where
 trace : I → S
 ratio : I → Sˣ
 trace_eq (i) : trace i = 2+ ((ratio i : S)+(ratio i).inv)

variable {S : Type} [CommRing S] [_root_.Algebra ℂ S]
local notation "F" => TracePolynomial (I:=I)

variable (Q : TraceParameters I S)

def InvertsNonzeroTraces :=
  ∀ p : F, MvPolynomial.rename f p ≠ 0 → IsUnit (MvPolynomial.aeval Q.trace p)

-- Application only needs finite I.
variable [Fintype I]

def ratioMonomial (r : I → ℤ) : Sˣ := ∏ i, (Q.ratio i ^ r i)

end Width.TraceRatios

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Set MvPolynomial TraceRigidity
open TraceRigidity.TraceCoefficients (HandleCurve)
open OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG.BarFiltration (DifferentialModule MatchingOperators GradedMatching Endomorphism CommutingFamily OperatorIndex)

namespace Width.Handles

abbrev powerDegree (m : ℤ) : Degree := (-2*m, 2*m)

/-- End of the product-cap Hom (with compared punctured-torus coordinates). -/
inductive HandleEnd | source | target
 deriving DecidableEq

instance : Fintype HandleEnd := ⟨{.source, .target}, by intro x; cases x <;> simp⟩

structure EndAction where
 gradedSpace : Cochain
 differential_zero (x : gradedSpace) : gradedSpace.d x = 0
 CoeffRing : Type
 [ring : CommRing CoeffRing]
 [algebra : _root_.Algebra ℂ CoeffRing]
 act : CoeffRing →ₐ[ℂ] Endomorphism gradedSpace
 sweep : HandleEnd → Handle → PolarizedTrace (LaurentSeries CoeffRing) (FreeGroup Bool)
 coeff_mem (p : HandleEnd) (i : Handle) (g : FreeGroup Bool) (m : ℤ) (j : Degree)
    (x : gradedSpace) (h : x ∈ gradedSpace.G j) :
    act (((sweep p i).trace g).coeff m) x ∈ gradedSpace.G (powerDegree m+j)
attribute [instance] EndAction.ring EndAction.algebra

end Width.Handles

end

end OAI.Geometry.ExoticSphere

/-! ## The widths used below are taken on *this* full collar -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function Set Filter _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.PartialDiffeomorph
open scoped _root_.Manifold ContDiff _root_.Topology Function
open Skein
open ExoticSphere Manifold.TorusGluing Manifold.Gluing BoundaryFraming
open Manifold.Surface _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CollarWidth Bars
open Cap WesternCollar
open scoped Matrix

set_option synthInstance.maxSize 8192
namespace Width.SlotSlope

abbrev orientation := WesternCollar.Orientation.induced

local notation "sheetSrc" => (torusAtlas.prod bandAtlas)

local instance : ChartedSpace (bandAtlas.H) Band := bandAtlas.charts
local instance : ChartedSpace (sheetSrc).H (Manifold.TorusModel.Torus×Band) := (sheetSrc).charts
local instance : ChartedSpace torusAtlas.H Torus := torusAtlas.charts

variable {H : BallOperations} (e : Reparametrization.PreservesIdentity H)

open BoundaryFraming.BoundaryCycles Manifold.TorusGluing

open Sum
open Lattice.AttachingRegions BoundaryFraming.CycleSlots

def isTwisted (i : Incidence.Slot) : Bool := i = 4 ∨ i = 5

def slope (s : Incidence.Slot) : ℤ × ℤ := if isTwisted s then (-1, 2) else (0, 1)

end Width.SlotSlope

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Set Function OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG
open WesternCollar
namespace Width

variable {H : BallOperations} (e : Reparametrization.PreservesIdentity H)

open Handles (powerDegree)
variable {e}

structure QuasiIsoSpan (X Y : Cochain) where
 apex : Cochain
 toX : Hom apex X
 toY : Hom apex Y
 left_quasiIso : toX.QuasiIso
 right_quasiIso : toY.QuasiIso

end Width

end

end OAI.Geometry.ExoticSphere

/-! ## Local torus charges in the empty-end band categories -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function Set OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.TensorCategory
open OAI.CategoryTheory.BigradedDG.GradedRetract
namespace Width.SeamCharge

variable {I : Type} {D : UnitalCategory}

structure Splitting (D : UnitalCategory) (f : I → Fin 4) where
 splitCategory : UnitalCategory
 scalars : Type
 [ring : CommRing scalars]
 [algebra : _root_.Algebra ℂ scalars]
 parameters : TraceRatios.TraceParameters I scalars
 invertsNonzeroTraces : TraceRatios.InvertsNonzeroTraces f parameters
 inclusion : CohomologyFunctor D splitCategory
 faithful a b : Function.Injective (inclusion.map a b)
 act (a b : splitCategory.Obj) : scalars→ₐ[ℂ] Module.End ℂ (GradedRetract.Hom splitCategory a b)
 act_mem i a b j (x : GradedRetract.Hom splitCategory a b) (h : x ∈ (splitCategory.category.homComplex a b).coh.G j) : act a b i x ∈ (splitCategory.category.homComplex a b).coh.G j
 act_comp x a b c (p : GradedRetract.Hom splitCategory b c) (q : GradedRetract.Hom splitCategory a b) : compose splitCategory (act b c x p) q = act a c x (compose splitCategory p q)
 comp_act x a b c (p : GradedRetract.Hom splitCategory b c) (q : GradedRetract.Hom splitCategory a b) : compose splitCategory p (act a b x q) = act a c x (compose splitCategory p q)
 traceClass (j : I) : CentralClass D 0
 map_traceClass a i : inclusion.map a a ((traceClass i).component a) = act (inclusion.obj a) (inclusion.obj a) (parameters.trace i) (idClass (inclusion.obj a))
attribute [instance] Splitting.ring Splitting.algebra

namespace Splitting

variable {f : I → Fin 4} (P : Splitting D f)

/-- Input eigen equation on a *particular object* of P, first/last give equations on Hom in
every degree by naturality. `v` is (power of a) geometric translation. -/
def HasEigenvalue (v : CentralClass P.splitCategory 0) (a : P.splitCategory.Obj) (y : P.scalars) :=
  v.component a = P.act a a y (idClass a)

end Splitting

-- Lattice charge. Unsigned is equality modulo *simultaneous* sign.
abbrev Lattice := ℤ × ℤ

def signOrbit {M : Type} [AddCommGroup M] [DecidableEq M] (a : M) : Finset M := {a, -a}

def constantCap (c : Fin 4) : Unit → Fin 4 := fun _ => c

structure TorusModel (cap : Fin 4) where
 unsplit : UnitalCategory
 Label : Type
 obj : Label → unsplit.Obj
 empty : Label
 charge : Label → Lattice

 charge_empty : charge empty = 0
 generates : Semicategory.Generates unsplit.units obj

 split : Splitting unsplit (constantCap cap)
 Eigenlabel : Type
 eigenobject : Eigenlabel → split.splitCategory.Obj
 weight : Eigenlabel → Lattice
 translateX : CentralClass split.splitCategory 0
 translateY : CentralClass split.splitCategory 0
 eigenvalue_translateX a : split.HasEigenvalue translateX (eigenobject a) (↑(split.parameters.ratio () ^ (2 * (weight a).2)) : split.scalars)
 eigenvalue_translateY a : split.HasEigenvalue translateY (eigenobject a) (↑(split.parameters.ratio () ^ (-(2 * (weight a).1))) : split.scalars)
 generated_by_eigenobjects a : GeneratedBy split.splitCategory (split.inclusion.obj (obj a)) (fun z => ∃ b, eigenobject b = z ∧ signOrbit (charge a) = signOrbit (weight b))
 generated_by_empty a : charge a = 0 → GeneratedBy unsplit (obj a) (fun b => b = obj empty)

end Width.SeamCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function Set OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.TensorCategory
open OAI.CategoryTheory.BigradedDG.GradedRetract
namespace Width.SeamCharge

abbrev lower (s : Incidence.Slot) := Incidence.lo s

abbrev higher (s : Incidence.Slot) := Incidence.hi s

abbrev Leg (i : Incidence.Seam) := {s : Incidence.Slot // Incidence.Incident i s}

def capOfLeg (i : Incidence.Seam) (s : Leg i) := Incidence.slotCap s.val

def lowerLeg (s : Incidence.Slot) : Leg (lower s) := ⟨s, Or.inl rfl⟩

def upperLeg (s : Incidence.Slot) : Leg (higher s) := ⟨s, Or.inr rfl⟩

def IsProductSeam (i : Incidence.Seam) := i.val < 6

instance (i : Incidence.Seam) : Decidable (IsProductSeam i) := inferInstanceAs (Decidable (_ < _))

/-- Even generator or complement. -/
structure SeifertModel (i : Incidence.Seam) where
 category : UnitalCategory
 Label : Type
 obj : Label → category.Obj
 vacuum : Label
 charge : Label → Leg i → ℤ
 charge_vacuum j : charge vacuum j = 0
 parity x (a b) : Even (charge x a) ↔ Even (charge x b)
 exceptional : Label → Prop
 cable_odd x : exceptional x → ¬ IsProductSeam i ∧ ∃ j, Odd (charge x j)
 generates : Semicategory.Generates category.units obj
 generated_by_vacuum a : charge a = 0 → GeneratedBy category (obj a) (fun x => x = obj vacuum)

 split : Splitting category (capOfLeg i)
 Eigenlabel : Type
 eigenobject : Eigenlabel→ split.splitCategory.Obj
 offset : Eigenlabel → Leg i→ℤ
 generated_by_eigenobjects x : GeneratedBy split.splitCategory (split.inclusion.obj (obj x))
    (fun z => ∃ b, eigenobject b = z ∧ ∀ i, signOrbit (charge x i) = signOrbit (offset b i))
 doubleTranslation : CentralClass split.splitCategory 0
 eigenfactor : Eigenlabel → ℂˣ
 eigenvalue_doubleTranslation a : split.HasEigenvalue doubleTranslation (eigenobject a) (algebraMap ℂ split.scalars (eigenfactor a).val * ↑(TraceRatios.ratioMonomial split.parameters (offset a)))

 -- Tests before global gluing.
 disk (p : IsProductSeam i) : HomologicalBound.PlanarComplexes
 TransversePanel : Type
 panelObj : TransversePanel → split.splitCategory.Obj
 homBound (p : IsProductSeam i) (a b : TransversePanel) : HomologicalBound.BarBound (disk p) (split.splitCategory.category.homComplex (panelObj a) (panelObj b))
 generated_by_panels (p : IsProductSeam i) (a : Eigenlabel) (e : ∀ j, Even (offset a j)) : GeneratedBy split.splitCategory (eigenobject a) (fun x => x ∈ Set.range panelObj)

 translate (p : IsProductSeam i) (a : Leg i) (N : ℤ) (e : Even N) : CohomologyFunctor split.splitCategory split.splitCategory
 faithful p a N e x y : Injective ((translate p a N e).map x y)
 commonShift : Leg i → ℤ→ℤ
 translated_retract p j N e a (w : ∀ k, Even (offset a k)) :
    ∃ b : Retraction split.splitCategory ((translate p j N e).obj (eigenobject a)), ∀ l,
       b.obj l = eigenobject a ∧ (b.shift l).1 = commonShift j N - N*offset a j

namespace SeifertModel
variable {i : Incidence.Seam} (D : SeifertModel i)

def EvenCharge (x : D.Label) := ∀ j, Even (D.charge x j)

end SeifertModel
end Width.SeamCharge

end

end OAI.Geometry.ExoticSphere

/-! ## Transports of offsets on this graph at the width-zero reduction -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function Set OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.TensorCategory
open OAI.CategoryTheory.BigradedDG.GradedRetract
namespace Width.SeamCharge

variable {i : Incidence.Seam}
namespace SeifertModel
variable (D : SeifertModel i)

def halfCharge (x : D.Label) (k : Leg i) : ℤ := D.charge x k / 2

end SeifertModel

namespace Leg
-- Projections of the half charge `c`, retaining sign up to unsigned tests.
abbrev lowerCharge (c : SeamCharge.Lattice) := c.2

def upperCharge (s : Incidence.Slot) (c : SeamCharge.Lattice) :=
  (SlotSlope.slope s).1*c.2 - (SlotSlope.slope s).2*c.1

def charge (s : Leg i) (c : SeamCharge.Lattice) :=
  if lower s.val = i then lowerCharge c else upperCharge s.val c

end Leg

namespace Motion

def RelatedByShift (x y k : ℤ) := signOrbit y = signOrbit (x+k) ∨ signOrbit y = signOrbit (x + -k)

end Motion

variable (D : SeifertModel i) (s : Leg i) (T : SeamCharge.TorusModel (Incidence.slotCap s.val))

open Leg Motion

/-- This is not the data `orthogonal`. -/
structure TorusAction where
 actRight (a : T.unsplit.Obj) : DGFunctor D.category D.category
 actLeft (x : D.category.Obj) : DGFunctor T.unsplit D.category
 act_obj_eq a y : (actLeft y).obj a = (actRight a).obj y
 emptyIso (x : D.category.Obj) : ShiftedIso D.category ((actRight (T.obj T.empty)).obj x) x 0
 rightAdjoint (a : T.unsplit.Obj) : T.unsplit.Obj
 leftAdjoint (a : T.unsplit.Obj) : T.unsplit.Obj
 rightAdjunction a : GradedHomAdjunction (actRight a).cohomologyFunctor (actRight (rightAdjoint a)).cohomologyFunctor
 leftAdjunction a : GradedHomAdjunction (actRight (leftAdjoint a)).cohomologyFunctor (actRight a).cohomologyFunctor

 labelOfWeight : SeamCharge.Lattice→ T.Label
 weight_labelOfWeight (b : SeamCharge.Lattice) : signOrbit (T.charge (labelOfWeight b)) = signOrbit b
 generated_after_action (x : D.Label) (p : D.EvenCharge x) (k : T.Label) : GeneratedBy D.category ((actRight (T.obj k)).obj (D.obj x))
    (fun z => ∃ y : D.Label, z = D.obj y ∧ D.EvenCharge y ∧ RelatedByShift (D.halfCharge x s) (D.halfCharge y s) (Leg.charge s (T.charge k)) ∧
      ∀ j : Leg i, j ≠ s → signOrbit (D.halfCharge x j) = signOrbit (D.halfCharge y j))
 generated_of_charge (a : D.Label) (p : D.EvenCharge a) (k : SeamCharge.Lattice) (h : signOrbit (charge s k) = signOrbit (D.halfCharge a s)) : GeneratedBy D.category (D.obj a)
    (fun z => ∃ x : D.Label, z = (actRight (T.obj (labelOfWeight k))).obj (D.obj x) ∧ D.EvenCharge x ∧ D.halfCharge x s = 0 ∧
      ∀ j : Leg i, j ≠ s → signOrbit (D.halfCharge a j) = signOrbit (D.halfCharge x j))

end Width.SeamCharge

end

end OAI.Geometry.ExoticSphere

/-!
## Width-zero Y graph (strict signature)

Use the genuine localizations, and supply assembly H model via comparisons with the
cut-paste formula.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open Function Set OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.TensorCategory
open OAI.CategoryTheory.BigradedDG.GradedRetract
namespace Width.SeamCharge

set_option maxHeartbeats 400000

abbrev CollarEnd := Bool × Incidence.Slot

def incidentSeam : CollarEnd → Incidence.Seam | (false,i) => lower i | (true,i) => higher i

open OAI.CategoryTheory.BigradedDG.TensorCategory.TensorTree (ofFin join leaf tensorIndex)

def legTree : (i : Incidence.Seam)→ TensorTree (Leg i)
 | 0=> join (leaf ⟨0,by decide⟩) (join (leaf ⟨1,by decide⟩) (leaf ⟨3,by decide⟩))
 | 1=> join (leaf ⟨4,by decide⟩) (join (leaf ⟨6,by decide⟩) (leaf ⟨7,by decide⟩))
 | 2=> join (leaf ⟨5,by decide⟩) (join (leaf ⟨9,by decide⟩) (leaf ⟨10,by decide⟩))
 | 3=> join (leaf ⟨0,by decide⟩) (join (leaf ⟨4,by decide⟩) (leaf ⟨5,by decide⟩))
 | 4=> join (leaf ⟨6,by decide⟩) (join (leaf ⟨8,by decide⟩) (leaf ⟨9,by decide⟩))
 | 5=> join (leaf ⟨2,by decide⟩) (join (leaf ⟨3,by decide⟩) (leaf ⟨10,by decide⟩))
 | 6=> join (leaf ⟨1,by decide⟩) (leaf ⟨8,by decide⟩)
 | 7=> join (leaf ⟨2,by decide⟩) (leaf ⟨7,by decide⟩)

def toCollarEnd (i : Incidence.Seam) (k : Leg i) : CollarEnd :=
  (if lower k.val = i then false else true, k.val)

def seamEnds (i : Incidence.Seam) : TensorTree CollarEnd := (legTree i).map (toCollarEnd i)

def collarEnds (c : Incidence.Slot) : TensorTree CollarEnd :=
  join (leaf (false, c)) (leaf (true, c))

abbrev endsByCollar : TensorTree CollarEnd := ofFin collarEnds

abbrev endsBySeam : TensorTree CollarEnd := ofFin seamEnds

-- Type of oriented leg graph model.
structure SeamDiagram where
 seamModel (s : Incidence.Seam) : SeifertModel s
 torusModel (s : Incidence.Slot) : SeamCharge.TorusModel (Incidence.slotCap s)
 action (i : Incidence.Seam) (k : Leg i) : TorusAction (seamModel i) k (torusModel k.val)
 permuteEnds : endsByCollar.Permutation endsBySeam

attribute [local implicit_reducible] Semicategory.op tensorCategory

namespace SeamDiagram
variable (U : SeamDiagram)

abbrev seamCategory (i : Incidence.Seam) := (U.seamModel i).category

abbrev torusCategory (i : Incidence.Slot) := (U.torusModel i).unsplit

/-- Global incidence assignments (distinct low and high components). Traversal coordinate rooted
at `lowerLeg`. -/
abbrev ObjectPairs := Objects (fun i => envelopingCategory (U.torusCategory i))

def categoryAtEnd : CollarEnd → CategoryOn U.ObjectPairs
 | (false,i)=> CategoryOn.fromCategory (U.torusCategory i).opposite (fun f=> (f i).1)
 | (true,i)=> CategoryOn.fromCategory (U.torusCategory i) (fun f=> (f i).2)

abbrev boundaryCategory (i) := (tensorIndex U.categoryAtEnd (seamEnds i)).toCategory

def legsOnSide (i : Incidence.Seam) (s : Bool) : List (Leg i) :=
  (legTree i).indices.filter fun v => (toCollarEnd i v).1 = s

def sideObj (p : U.ObjectPairs) (s : Bool) (j : Incidence.Slot) : (U.torusCategory j).Obj :=
  if s then (p j).2 else (p j).1

def actList {i} (p : U.ObjectPairs) (s : Bool) (v : (U.seamCategory i).Obj) :
    List (Leg i)→ (U.seamCategory i).Obj
 | []=>v
 | t :: ts=> ((U.action i t).actRight (U.sideObj p s t.val)).obj (actList p s v ts)

def actedObj {i} (p : U.ObjectPairs) (s : Bool) (k : (U.seamCategory i).Obj) :=
  U.actList p s k (legsOnSide i s)

/-- From local multiple commuting collars of one seam here. -/
structure Panel (i : Incidence.Seam) (x y : (U.seamCategory i).Obj) where
 leftModule : UnitalLeftModule (U.boundaryCategory i)
 homSpan (v : U.ObjectPairs) : QuasiIsoSpan (leftModule.leftModule.C v) ((U.seamCategory i).category.homComplex (U.actedObj v false x) (U.actedObj v true y))

end SeamDiagram
open SeamDiagram

structure CutModel (V : UnitalCategory) (U : SeamDiagram) where
 glueObj : Objects U.seamCategory→ V.Obj

 insertFunctor (i : Incidence.Seam) (v : Objects U.seamCategory) : DGFunctor (U.seamCategory i) V
 insert_obj i v x : (insertFunctor i v).obj x = glueObj (update v i x)
 panel (s : Incidence.Seam) (x y : (U.seamCategory s).Obj) : U.Panel s x y
 generates : Semicategory.Generates V.units glueObj

 shift (s : Incidence.Slot) (k : (U.torusCategory s).Obj) (x : Objects U.seamCategory) : Degree
 totalDegree_zero s k x : totalDegree (shift s k x) = 0
 balancedIso (s : Incidence.Slot) (k : (U.torusCategory s).Obj) (x : Objects U.seamCategory) : ShiftedIso V
      (glueObj (update x (lower s) (((U.action _ (lowerLeg s)).actRight k).obj (x (lower s)))))
      (glueObj (update x (higher s) (((U.action _ (upperLeg s)).actRight k).obj (x (higher s))))) (shift s k x)

end Width.SeamCharge

end

end OAI.Geometry.ExoticSphere
