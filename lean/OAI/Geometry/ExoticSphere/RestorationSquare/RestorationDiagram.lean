import OAI.Geometry.ExoticSphere.Restoration.OmittedFactor
import OAI.Geometry.ExoticSphere.RestorationSquare.JointFractions

/-!
The full and omitted seam families give the two paths in a restoration square of localized algebras.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open Restoration.OmittedFactor Charge.Collar Incidence Sweep Skein.EnhancedSewing Decomposition
  AnnularWords JetBounds AxisComparison
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

def CentralParameters (F : CollarData H b pin P) : Prop :=
  ∀ (i : Incidence.Seam) (a : IncidentSlots i) (z : Morita.AlgebraCohomology F.annular.algebra),
    EvenDiagonal z →
    ∀ y, Commute (((F.v i).leg a).ring z) y

variable {Y : Manifold.Collars.CollaredPiece 2} {t : Slot → TorusCollar M (nil .lifted Y)}
  {L : Set Incidence.Seam}

abbrev CompatibleLegs (V : SewingData F t L) :=
  CompatibleFamilyOn (· ∈ L) (A := fun i _ => (F.v i).algebra) (fun i h => (V.v i h).algebraClass)

def jetDenominators (V : SewingData F t L) (r : SlotEstimate F.annular.algebra) :
    Set (Morita.AlgebraCohomology V.algebra) :=
  Set.range (fun a => (V.slot a).ring r.first)

structure LocalizedCorners (N : OmissionDiagram F O w) (r : SlotEstimate F.annular.algebra) where
  H2 : Morita.DGAlgebra
  A3 : Morita.DGAlgebra
  place : Morita.AlgebraMorphismClass H2 A3
  omitLift : Morita.AlgebraMorphismClass N.omitted.algebra H2
  fullLift : Morita.AlgebraMorphismClass N.full.algebra A3
  omittedLocalization : Localizes omitLift (RestorationSquare.jetDenominators N.omitted r)
  fullLocalization : Localizes fullLift (RestorationSquare.jetDenominators N.full r)
  via : omitLift ≫ₜ place = N.restore.algebraClass ≫ₜ fullLift

abbrev RemainingSeams := {i : Incidence.Seam // 3 < i.val}

theorem includedSeams_H (i : HandleSeams) : i.val ∈ includedSeams :=
  Fin.ne_of_lt i.property

theorem includedSeams_B (i : RemainingSeams) : i.val ∈ includedSeams :=
  Fin.ne_of_gt i.property

/-- The J-incidence through a classical or actual vertex, native coordinates. Slots agree on J
even after turns. -/
def slotMap (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6)
    (a : IncidentSlots i) :
    Morita.AlgebraMorphismClass d.estimate.parameters (s.chart i h).coefficientRing :=
  d.estimate.holonomy.algebraClass ≫ₜ (Morita.includePowerFactor _ a).algebraClass ≫ₜ
    (s.chart i h).collars.algebraClass

def targetSlotMap (s : PantsLocalizations g d) (i : Incidence.Seam) (a : IncidentSlots i) :
    Morita.AlgebraMorphismClass d.estimate.parameters (s.localizedVertex i).target :=
  d.estimate.slotMap.algebraClass ≫ₜ (s.leg i a).algebraClass

structure InitialCorner (s : PantsLocalizations g d) where
  H0 : Morita.DGAlgebra
  p (i : HandleSeams) : Morita.AlgebraMorphismClass (s.chart i (handleSeam_lt_six i)).coefficientRing H0
  q (i : RemainingSeams) : Morita.AlgebraMorphismClass (s.localizedVertex i).target H0
  handleCompatibility : CompatibleFamily p
  remainingCompatibility : CompatibleFamily q
  images_commute (i j) : CommutingImages (p i) (q j)
  edgeMap : Morita.AlgebraMorphismClass (Morita.tensorPower d.estimate.parameters OmittedSlots) H0
  slotInclusion : Slot → Morita.AlgebraMorphismClass d.estimate.parameters H0
  slotInclusion_p (i : HandleSeams) (a : IncidentSlots i) :
    RestorationSquare.slotMap s i (handleSeam_lt_six i) a ≫ₜ p i = slotInclusion a.val
  slotInclusion_q (i : RemainingSeams) (a : IncidentSlots i) :
    targetSlotMap s i a ≫ₜ q i = slotInclusion a.val
  slotInclusion_edgeMap (a : OmittedSlots) :
    (Morita.includePowerFactor _ a).algebraClass ≫ₜ edgeMap = slotInclusion a.val

def distinguishedSeamMap (s : PantsLocalizations g d) :
    Morita.AlgebraMorphismClass (Morita.tensorPower d.estimate.parameters OmittedSlots)
      (s.chart 3 (by decide)).coefficientRing :=
  (Morita.tensorPowerMap OmittedSlots d.estimate.holonomy).algebraClass ≫ₜ (s.chart 3 (by decide)).collars.algebraClass

structure RestorationDiagram (N : OmissionDiagram F O w) (walk : AxisComparisons s)
    (br : wh.SlotBaseChange)
    extends LocalizedCorners N r, InitialCorner s where
  H1 : Morita.DGAlgebra
  A0 : Morita.DGAlgebra
  A1 : Morita.DGAlgebra
  A2 : Morita.DGAlgebra
  h : Morita.AlgebraMorphismClass H0 H1
  k : Morita.AlgebraMorphismClass H1 H2
  build : Morita.AlgebraMorphismClass H0 A0
  u : Morita.AlgebraMorphismClass A0 A1
  v : Morita.AlgebraMorphismClass A1 A2
  z : Morita.AlgebraMorphismClass A2 A3
  paths_eq : h ≫ₜ k ≫ₜ place = build ≫ₜ u ≫ₜ v ≫ₜ z
  hasBC_h : HasBC (Morita.tensorPowerMap OmittedSlots d.estimate.comparison).algebraClass h
  hasBC_k : HasBC (handleMap walk).algebraClass k
  hasBC_u : HasBC (Restoration.OmittedFactor.slotMap br).algebraClass u
  hasBC_v : HasBC (walk 3 (by decide)).comparison.algebraClass v
  hasBC_z : HasBC (handleMap walk).algebraClass z
  preservesAdNilpotence_h : PreservesAdNilpotence h
  preservesAdNilpotence_build : PreservesAdNilpotence build
  preservesAdNilpotence_u : PreservesAdNilpotence (build ≫ₜ u)
  preservesAdNilpotence_v : PreservesAdNilpotence (build ≫ₜ u ≫ₜ v)

  piece : Morita.AlgebraMorphismClass (s.chart 3 (by decide)).coefficientRing A0
  preservesAdNilpotence_piece : PreservesAdNilpotence piece
  distinguishedBC : CommutingImages piece build
  beckChevalley : BeckChevalley (distinguishedSeamMap s) edgeMap piece build

  placementH (i : HandleSeams) : Morita.AlgebraMorphismClass (s.localizedVertex i).target H2
  placementA : Morita.AlgebraMorphismClass (s.localizedVertex 3).target A3

  handle_factorization (i : HandleSeams) :
    (N.omitted.v i (includedSeams_H i)).algebraClass ≫ₜ omitLift = (s.localizedVertex i).map.algebraClass ≫ₜ placementH i
  handle_compatibility (i : HandleSeams) :
    p i ≫ₜ h ≫ₜ k = (s.chart i (handleSeam_lt_six i)).comparison.algebraClass ≫ₜ placementH i
  remaining_factorization (i : RemainingSeams) :
    (N.omitted.v i (includedSeams_B i)).algebraClass ≫ₜ omitLift =
      (s.localizedVertex i).map.algebraClass ≫ₜ q i ≫ₜ h ≫ₜ k
  distinguished_factorization :
    (N.full.v 3 trivial).algebraClass ≫ₜ fullLift = (s.localizedVertex 3).map.algebraClass ≫ₜ placementA
  distinguished_compatibility :
    piece ≫ₜ u ≫ₜ v ≫ₜ z = (s.chart 3 (by decide)).comparison.algebraClass ≫ₜ placementA

end RestorationSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

open Restoration.OmittedFactor Charge.Collar Incidence Sweep Skein.EnhancedSewing Decomposition
  AnnularWords JetBounds AxisComparison
open MvPolynomial (X rename)
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
variable {N : OmissionDiagram F O w}
attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

def imageDenominators (f : Morita.AlgebraMorphismClass A B) : Set (Morita.AlgebraCohomology B) :=
  f.algebraMap '' {z | CentralAntidiagonal z}

lemma image_isDenominatorSet {f : Morita.AlgebraMorphismClass A B} (h : PreservesAdNilpotence f) :
    Denominators (imageDenominators f) where

  adLocallyNilpotent := by
    rintro _ ⟨x, (hx : CentralAntidiagonal _), rfl⟩
    exact h _ ((evenDiagonal_iff.mpr hx.degree).adNilpotentDiagonal hx.comm)
  comm := by
    rintro _ _ ⟨x, (hx : CentralAntidiagonal _), rfl⟩ ⟨y, _, rfl⟩
    exact (hx.comm y).map _

lemma imageDenominators_comm {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B C} (h : CommutingImages f g) :
    ∀ x ∈ imageDenominators f, ∀ y ∈ imageDenominators g, Commute x y := by
  rintro _ ⟨x, (hx : CentralAntidiagonal _), rfl⟩ _ ⟨y, (hy : CentralAntidiagonal _), rfl⟩
  exact h x y (evenDiagonal_iff.mpr hx.degree) (evenDiagonal_iff.mpr hy.degree)

lemma imageDenominators_compatibleFamily {I : Type} {Z : I → Morita.DGAlgebra}
    {f : ∀ i, Morita.AlgebraMorphismClass (Z i) A}
    (p : CompatibleFamily f) : Denominators (⋃ i, imageDenominators (f i)) where
  adLocallyNilpotent := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (image_isDenominatorSet (p.preservesAdNilpotence i)).adLocallyNilpotent x hi
  comm := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    by_cases e : i = j
    · subst i
      exact (image_isDenominatorSet (p.preservesAdNilpotence j)).comm _ _ hi hj
    exact imageDenominators_comm (p.adj _ _ e) x hi y hj

/-! ## Ordinary joint localization -/

abbrev SlotEvaluation (A : Morita.DGAlgebra) :=
  Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology A

def jointDenominators (p : SlotEvaluation A) := p '' Morita.NonvanishingPolynomials slotCap

lemma joint_isDenominatorSet (p : SlotEvaluation A) (h : ∀ i, AdNilpotentDegreeZero (p (X i))) :
    Denominators (jointDenominators p) :=
  denominators_polynomial p h _

lemma image_jointDenominators {p : SlotEvaluation A} {q : SlotEvaluation B}
    (f : Morita.AlgebraMorphismClass A B) (h : ∀ i, f.algebraMap (p (X i)) = q (X i)) :
    f.algebraMap '' jointDenominators p = jointDenominators q := by
  have : f.algebraMap.comp p = q := MvPolynomial.algHom_ext h
  rw [←this, jointDenominators, jointDenominators, Set.image_image]
  rfl

lemma image_seq (f : Morita.AlgebraMorphismClass A B) (g : Morita.AlgebraMorphismClass B C)
    (S : Set (Morita.AlgebraCohomology A)) :
    (f ≫ₜ g).algebraMap '' S = g.algebraMap '' (f.algebraMap '' S) := by
  rw [Set.image_image, funext (comp_algebraMap f g)]

lemma nonvanishing_X {I J : Type} (π : I → J) (i) : X i ∈ Morita.NonvanishingPolynomials π := by
  rw [Morita.NonvanishingPolynomials, Set.mem_ofPred, MvPolynomial.rename_X]
  exact MvPolynomial.X_ne_zero _

lemma rename_nonvanishing (i : Incidence.Seam) {q : Morita.PolynomialRing (IncidentSlots i)}
    (h : q ∈ seamDenominators i) :
    rename Subtype.val q ∈ Morita.NonvanishingPolynomials slotCap := by
  rw [Morita.NonvanishingPolynomials, Set.mem_ofPred, MvPolynomial.rename_rename]
  exact h

lemma legPolynomials_subset_nonvanishing (L) :
    denominators L ⊆ Morita.NonvanishingPolynomials slotCap := by
  intro q h
  change _ ∈ Submonoid.closure _ at h
  induction h using Submonoid.closure_induction with
  | mem q h =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨_, r, hr, rfl⟩ := Set.mem_iUnion.mp hi
    exact rename_nonvanishing i hr
  | one => rw [Morita.NonvanishingPolynomials,Set.mem_ofPred,map_one]; exact one_ne_zero

  | mul _ _ _ _ p q =>
    rw [Morita.NonvanishingPolynomials, Set.mem_ofPred, map_mul]
    exact mul_ne_zero p q

lemma includedSeams_lo : ∀ i, lo i ∈ includedSeams :=
  show ∀ i, lo i ≠ 3 by decide

section Net
variable {Y : Manifold.Collars.CollaredPiece 2} {wY : Slot → TorusCollar M (nil .lifted Y)}
  {L : Set Incidence.Seam}

lemma legPolynomials_X (j) (h : lo j ∈ L) : X j ∈ denominators L := by
  apply Submonoid.subset_closure
  exact Set.mem_iUnion₂.mpr
    ⟨lo j, h, X (low j).2, nonvanishing_X _ _, MvPolynomial.rename_X ..⟩

variable (V : SewingData F wY L)

lemma localizes_rawEvaluation :
    Localizes V.localization.algebraClass (V.rawEvaluation '' denominators L) :=
  localizes_iff.mpr (V.full.endMap_isLocalization _).of_generated

lemma rawEval_adNilpotentDegreeZero (j) (h : lo j ∈ L) :
    AdNilpotentDegreeZero (V.rawEvaluation (X j)) :=
  ⟨V.full.degree _ _, ((localizes_rawEvaluation V).denominators.adLocallyNilpotent _
        ⟨_, legPolynomials_X j h, rfl⟩).adLocallyNilpotent⟩

lemma localizes_rawEval_jointDenominators (t : LocalizationStep) (h : ∀ i, lo i ∈ L)
    {k : Morita.AlgebraMorphismClass V.algebra A} (m : Localizes k
        (jointDenominators V.localizedEvaluation)) :
    Localizes (V.localization.algebraClass ≫ₜ k) (jointDenominators V.rawEvaluation) :=
  (localizes_rawEvaluation V).seq_of_subset t (joint_isDenominatorSet _
      (fun i => rawEval_adNilpotentDegreeZero V i (h i)))
    (Set.image_mono (legPolynomials_subset_nonvanishing _))
    (by rw [image_jointDenominators (q := V.localizedEvaluation) _ (fun _ => rfl)]; exact m)

def legDenominators : Set (Morita.AlgebraCohomology V.algebra) :=
  ⋃ i : L, imageDenominators (V.v i i.property).algebraClass

lemma pier_legDenominators (i : Incidence.Seam) (h : i ∈ L)
    {z : Morita.AlgebraCohomology (F.v i).algebra} (hz : CentralAntidiagonal z) :
    (V.v i h).ring z ∈ legDenominators V :=
  Set.mem_iUnion.mpr ⟨⟨i, h⟩, z, hz, rfl⟩

lemma tap_localizedEval_gr {I J : Type} {U : Morita.IndexedCategory I}
    {e : Set (Morita.PolynomialRing J)}
    (t : Morita.PolynomialLocalization U e) (i : I) (p) : Morita.Homogeneous 0
      (t.localizedEndEval i p).val :=
  by
    rw [Morita.PolynomialLocalization.localizedEndEval, AlgHom.comp_apply]
    exact Morita.JetEvaluation.map_degree (t.endMap i) (t.endEval i p) (t.degree p i)

lemma parameter_gr (F : CollarData H b pin P) : Morita.Homogeneous 0 F.annular.parameter.val :=
  tap_localizedEval_gr ..

lemma centralParameters_dew (p : CentralParameters F) (i : Incidence.Seam) (a : IncidentSlots i)
    {z : Morita.AlgebraCohomology F.annular.algebra} (hz : EvenDiagonal z) :
    CentralAntidiagonal (((F.v i).leg a).ring z) :=
  ⟨evenDiagonal_iff.mp (hz.map ((F.v i).leg a).algebraClass), p i a z hz⟩

lemma centralParameters_centralDegreeZero (p : CentralParameters F) (i : Incidence.Seam)
    (a : IncidentSlots i) :
    CentralDegreeZero ((F.v i).t a) := by
  rw [← (F.v i).gives]
  exact ⟨((F.v i).leg a).mapCohomology.map_degree (parameter_gr F),
    p i a _ (evenDiagonal_of _ (parameter_gr F))⟩

lemma slot_legDenominators (p : CentralParameters F) (j) (h : lo j ∈ L)
    {z : Morita.AlgebraCohomology F.annular.algebra} (hz : EvenDiagonal z) :
    (V.slot j).ring z ∈ legDenominators V := by
  rw [Morita.algebraMap_eq_of_equivalent (V.low j h).some, Morita.comp_algebraMap]
  exact pier_legDenominators V _ h (centralParameters_dew p _ _ hz)

structure SewingConditions : Prop where
  centralParameters : CentralParameters F
  low (i : Slot) : lo i ∈ L
  compatibleLegs : CompatibleLegs V

variable {V}

namespace SewingConditions
variable (v : SewingConditions V)
include v

lemma leg_isDenominatorSet : Denominators (legDenominators V) :=
  imageDenominators_compatibleFamily (p := {
    preservesAdNilpotence _ := v.compatibleLegs.preservesAdNilpotence _ _
    adj _ _ e := v.compatibleLegs.adj _ _ _ _ (fun h => e (Subtype.ext h)) })

lemma localizedEval_legDenominators (j) : V.localizedEvaluation (X j) ∈ legDenominators V := by
  rw [←V.slot_eq_eval_X]
  exact slot_legDenominators V v.centralParameters j (v.low _) (evenDiagonal_of _ (parameter_gr _))

lemma localizedEval_adNilpotentDegreeZero (j) :
    AdNilpotentDegreeZero (V.localizedEvaluation (X j)) :=
  ⟨tap_localizedEval_gr .., (v.leg_isDenominatorSet.adLocallyNilpotent _
        (v.localizedEval_legDenominators j)).adLocallyNilpotent⟩

lemma legDenominators_localizedEval :
    ∀ x ∈ legDenominators V, ∀ d ∈ jointDenominators V.localizedEvaluation, Commute x d := by
  rintro x hx _ ⟨p, _, rfl⟩
  exact poly_commute _ _ (fun j => v.leg_isDenominatorSet.comm _ _ hx
      (v.localizedEval_legDenominators j)) _

lemma localizedEval_denominators : Denominators (jointDenominators V.localizedEvaluation) :=
  joint_isDenominatorSet _ v.localizedEval_adNilpotentDegreeZero

variable (r)

lemma jetDenominators_legDenominators :
    RestorationSquare.jetDenominators V r ⊆ legDenominators V := by
  rintro _ ⟨j, rfl⟩
  exact slot_legDenominators V v.centralParameters j (v.low _) (evenDiagonal_iff.mpr
      ⟨1, r.localizedSlots.degree 1⟩)

lemma aims_denominators : Denominators (Restoration.OmittedFactor.jetDenominators V r.first) :=
  v.localizedEval_denominators.union
    (v.leg_isDenominatorSet.mono (v.jetDenominators_legDenominators r))
    (fun x hx y hy => (v.legDenominators_localizedEval y (v.jetDenominators_legDenominators r hy) x
          hx).symm)

lemma legDenominators_final (P : Morita.LocalizationAt (Restoration.OmittedFactor.jetDenominators V r.first)) (x) (hx : x ∈ legDenominators V) :
    AdNilpotentDiagonal (P.map.ring x) :=
  (localizes_pool P).adNilpotentDiagonal (v.leg_isDenominatorSet.adLocallyNilpotent _ hx) (by
    rintro d (hd|hd)
    · exact v.legDenominators_localizedEval x hx d hd
    · exact v.leg_isDenominatorSet.comm x d hx (v.jetDenominators_legDenominators r hd))

end SewingConditions
end Net

structure JointConditions (N : OmissionDiagram F O w) : Prop where
  centralParameters : CentralParameters F
  east : CompatibleLegs N.full
  west : CompatibleLegs N.omitted
  inc_rawEval (j) : (inc R O).ring (N.omitted.rawEvaluation (X j)) = N.full.rawEvaluation (X j)

theorem JointConditions.full (c : JointConditions N) : SewingConditions N.full :=
  ⟨c.centralParameters, fun _ => trivial, c.east⟩

theorem JointConditions.omitted (c : JointConditions N) : SewingConditions N.omitted :=
  ⟨c.centralParameters, includedSeams_lo, c.west⟩

variable (N)

lemma restore_variable (j) :
    N.restore.algebraClass.algebraMap (N.omitted.localizedEvaluation (X j)) =
      N.full.localizedEvaluation (X j) := by
  rw [←N.omitted.slot_eq_eval_X, ← N.full.slot_eq_eval_X]
  exact (Morita.comp_algebraMap _ _ _).symm.trans (Morita.algebraMap_eq_of_equivalent
      (N.atSlot j).some _)

lemma restore_jetDenominators (r : SlotEstimate F.annular.algebra) :
    N.restore.algebraClass.algebraMap '' RestorationSquare.jetDenominators N.omitted r =
      RestorationSquare.jetDenominators N.full r := by
  rw [RestorationSquare.jetDenominators, RestorationSquare.jetDenominators, ← Set.range_comp]
  refine congrArg Set.range (funext fun j => ?_)
  exact (Morita.comp_algebraMap _ _ _).symm.trans (Morita.algebraMap_eq_of_equivalent
      (N.atSlot j).some _)

variable {N}

open OAI.CategoryTheory.DG.DerivedBimodule

private lemma extension_eq (d : Morita.RightAdjoints) (F : Morita.AlgebraMorphism A B)
    (k : Morita.PointedLeftModule A ()) :
    (d.ext F k).toPointedAlgebraHom =
      MarkedClass.compose (RestorationSquare.adjointClass F.algebraClass)
        k.toPointedAlgebraHom := by
  rw [adjointClass_algebraClass (d.chooseAdjoint F)]
  exact MarkedClass.comp_eq _ _

attribute [local irreducible] MarkedClass.compose

private lemma extension_bc {A' B' : Morita.DGAlgebra} (d : Morita.RightAdjoints)
    (k : Morita.PointedLeftModule B ())
    (u : Morita.AlgebraMorphism A B) (v : Morita.AlgebraMorphism C D)
      (a : Morita.AlgebraMorphism A A') (a' : Morita.AlgebraMorphism A' C)
    (b : Morita.AlgebraMorphism B B') (b' : Morita.AlgebraMorphism B' D)
    (p : BeckChevalley u.algebraClass (a.algebraClass ≫ₜ a'.algebraClass)
        (b.algebraClass ≫ₜ b'.algebraClass) v.algebraClass) :
    Nonempty (Morita.PointedEquivalence (d.ext a' (d.ext a (u.pointedBimodule.comp k)))
      (v.pointedBimodule.comp (d.ext b' (d.ext b k)))) := by
  apply MarkedClass.eq_iff.mp
  rw [extension_eq, extension_eq, MarkedClass.comp_eq, MarkedClass.comp_eq, extension_eq,
      extension_eq,
      ←forwardClass_algebraClass, ←forwardClass_algebraClass]
  rw [←MarkedClass.assoc, ←adjointClass_seq, ←MarkedClass.assoc, p.leftBC, MarkedClass.assoc,
      adjointClass_seq, MarkedClass.assoc]

attribute [local irreducible] inc PhasedCategories.post

theorem JointConditions.localizedSquare (c : JointConditions N) (t : LocalizationStep)
    (r : SlotEstimate F.annular.algebra)
    {h : Morita.AlgebraMorphismClass N.omitted.algebra A}
      {f : Morita.AlgebraMorphismClass N.full.algebra B}
    (mh : Localizes h (Restoration.OmittedFactor.jetDenominators N.omitted r.first))
    (mf : Localizes f (Restoration.OmittedFactor.jetDenominators N.full r.first)) :
    ∃ u, N.restore.algebraClass ≫ₜ f = h ≫ₜ u ∧ BeckChevalley (inc R O).algebraClass
      (N.omitted.localization.algebraClass ≫ₜ h) (N.full.localization.algebraClass ≫ₜ f) u := by

  obtain ⟨_, q, mq⟩ := Localizes.exists_loc t c.omitted.localizedEval_denominators
  obtain ⟨_, p, mp⟩ := Localizes.exists_loc t c.full.localizedEval_denominators
  obtain ⟨j, n⟩ :=
    mq.link t mp N.restore.algebraClass (image_jointDenominators _ (restore_variable N))
  have n' := (localizes_rawEval_jointDenominators N.omitted t c.omitted.low mq).beckChevalley t
    (localizes_rawEval_jointDenominators N.full t c.full.low mp) (k := j)
    (image_jointDenominators (inc R O).algebraClass c.inc_rawEval) (by
      have w :
          N.omitted.localization.algebraClass ≫ₜ N.restore.algebraClass =
            (inc R O).algebraClass ≫ₜ N.full.localization.algebraClass :=
        ofMorphism_eq.mpr N.fill
      rw [←assoc, ←w, assoc, n.comm, assoc])

  obtain ⟨a, rfl, ma⟩ := mq.factor t (Y := RestorationSquare.jetDenominators N.omitted r) mh
  obtain ⟨b, rfl, mb⟩ := mp.factor t (Y := RestorationSquare.jetDenominators N.full r) mf
  obtain ⟨u, s⟩ := ma.link t mb j (by
    rw [← image_seq, ← n.comm, image_seq, restore_jetDenominators])
  exact ⟨u, (n.paste s).comm, by rw [←assoc, ←assoc _ p]; exact n'.paste s⟩

private lemma localizedExtension_eq (p : Morita.LocalizationAt (Restoration.OmittedFactor.jetDenominators N.omitted r.first)) (q : Morita.LocalizationAt (Restoration.OmittedFactor.jetDenominators N.full r.first))
    (u : Morita.AlgebraMorphismClass p.target q.target)
    (h : BeckChevalley (inc R O).algebraClass (N.omitted.localization.algebraClass ≫ₜ
          p.map.algebraClass)
      (N.full.localization.algebraClass ≫ₜ q.map.algebraClass) u)
    (d : Morita.RightAdjoints) (k : Morita.PointedLeftModule (BoundaryAlgebra x R) ()) :
    Nonempty (Morita.PointedEquivalence (d.ext p.map (restrictedModule d N k))
      (u.representative.pointedBimodule.comp (d.ext q.map (d.ext N.full.localization k)))) :=
  extension_bc d k (inc R O) u.representative N.omitted.localization p.map N.full.localization q.map
    (by rwa [ofMorphism_representative])

def JointConditions.restorationSquare (c : JointConditions N) (fr : Morita.FractionCalculus)
    (st : Morita.LocalizationBaseChange) (r : SlotEstimate F.annular.algebra) :
    Restoration.OmittedFactor.RestorationSquare N r.first :=
  let p := fr.localize _ (c.omitted.aims_denominators r).ore
  let q := fr.localize _ (c.full.aims_denominators r).ore
  let u := c.localizedSquare ⟨fr, st⟩ r (localizes_pool p) (localizes_pool q)
  {
    full := q
    omitted := p
    restore := u.choose.representative
    commutes := by rw [←ofMorphism_eq,ofMorphism_comp,ofMorphism_comp,ofMorphism_representative]; exact u.choose_spec.1
    bc := localizedExtension_eq p q _ u.choose_spec.2
  }

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
