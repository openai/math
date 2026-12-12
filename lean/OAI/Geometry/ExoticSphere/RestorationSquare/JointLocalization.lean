import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.RestorationSquare.RestorationDiagram

/-!
Comparison of localized seam factors gives a joint localization of the restoration square with
compatible slot and seam classes.
-/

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

structure ParameterCompatibility (F : CollarData H b pin P) (r : SlotEstimate F.annular.algebra) :
    Prop where
  centralParameters : CentralParameters F
  parameter_eq : r.mark = F.annular.parameter

/-! ## The parameter enters slots -/

private lemma commutes_of_square {s : Morita.AlgebraMorphism A B} {u : Morita.AlgebraMorphism A C}
    {v : Morita.AlgebraMorphism B D} {t : Morita.AlgebraMorphism C D}
    (p : Morita.BaseChangeSquare s u v t) : s.algebraClass ≫ₜ v.algebraClass =
      u.algebraClass ≫ₜ t.algebraClass :=
  ofMorphism_eq.mpr p.commutes

lemma t_shift (d : InvertFirstJet r) :
    d.localizedSlot.map.algebraClass.algebraMap r.mark = d.estimate.slotMap.algebraClass.algebraMap
      d.estimate.generators.constantTerm := by
  have e :
      r.slotMap.algebraClass ≫ₜ d.localizedSlot.map.algebraClass =
        d.parameterMap.algebraClass ≫ₜ d.estimate.slotMap.algebraClass := by
    rw [SlotEstimate.slotMap, ofMorphism_comp, SlotEstimate.slotMap, ofMorphism_comp, assoc,
        commutes_of_square d.comparisonSquare,
      ←assoc, commutes_of_square d.parameterSquare, assoc]
  have p :
      d.parameterMap.algebraClass.algebraMap r.generators.constantTerm =
        d.estimate.generators.constantTerm := d.params 0
  change d.localizedSlot.map.algebraClass.algebraMap (r.slotMap.algebraClass.algebraMap
      r.generators.constantTerm) = _
  rw [←comp_algebraMap, e, comp_algebraMap, p]

lemma targetSlotMap_t (s : PantsLocalizations g d) (b : ParameterCompatibility F r)
    (i : Incidence.Seam) (a : IncidentSlots i) :
    (targetSlotMap s i a).algebraMap d.estimate.generators.constantTerm =
      (s.localizedVertex i).map.algebraClass.algebraMap ((F.v i).t a) := by
  have e : d.localizedSlot.map.algebraClass ≫ₜ (s.leg i a).algebraClass =
      ((F.v i).leg a).algebraClass ≫ₜ (s.localizedVertex i).map.algebraClass :=
    ofMorphism_eq.mpr (s.via i a)
  rw [targetSlotMap, comp_algebraMap, ←t_shift, b.parameter_eq, ←comp_algebraMap, e,
      comp_algebraMap, ←(F.v i).gives]
  rfl

lemma slotMap_comp_comparison (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6)
    (a : IncidentSlots i) :
    RestorationSquare.slotMap s i h a ≫ₜ (s.chart i h).comparison.algebraClass =
      targetSlotMap s i a := by
  have e : (s.chart i h).collars.algebraClass ≫ₜ (s.chart i h).comparison.algebraClass =
      (Morita.tensorPowerMap _ d.estimate.comparison).algebraClass ≫ₜ (s.chart i h).actual.algebraClass :=
    ofMorphism_eq.mpr (s.chart i h).overC
  have p :
      (Morita.includePowerFactor _ a).algebraClass ≫ₜ (s.chart i h).actual.algebraClass =
        (s.leg i a).algebraClass :=
    ofMorphism_eq.mpr ((s.chart i h).via a)
  rw [RestorationSquare.slotMap, assoc, assoc, e,
      ←assoc (Morita.includePowerFactor _ a).algebraClass, tensorPower_var, assoc, p, targetSlotMap,
      SlotEstimate.slotMap, ofMorphism_comp, assoc]

lemma includedSeams_induction {p : Incidence.Seam → Prop}
    (h : ∀ i : HandleSeams, p i) (q : ∀ i : RemainingSeams, p i) (i : Incidence.Seam)
      (ne : i ∈ includedSeams) :
    p i := by
  rcases lt_or_gt_of_ne (show i ≠ 3 from ne) with e|e
  · exact h ⟨i, e⟩
  · exact q ⟨i, e⟩

lemma includedSeams_cases {p : ∀ i, i ∈ includedSeams → Prop}
    (h : ∀ i : HandleSeams, p i (includedSeams_H i)) (q : ∀ i : RemainingSeams,
        p i (includedSeams_B i))
    (i : Incidence.Seam) (ne : i ∈ includedSeams) : p i ne :=
  includedSeams_induction (p := fun i => ∀ hi, p i hi)
    (fun i _ => h i) (fun i _ => q i) i ne ne

namespace InitialCorner

variable (c : InitialCorner s)

def slotClass (j : Slot) : Morita.AlgebraCohomology c.H0 :=
  (c.slotInclusion j).algebraMap d.estimate.generators.constantTerm

lemma slotClass_gr (j : Slot) : Morita.Homogeneous 0 (c.slotClass j).val :=
  (c.slotInclusion j).onCohomology.map_degree d.estimate.generators.constantTerm_degree

def initialImages : Set (Morita.AlgebraCohomology c.H0) :=
  (⋃ i, imageDenominators (c.p i)) ∪ (⋃ i, imageDenominators (c.q i))

lemma initialImages_denominators : Denominators c.initialImages :=
  (imageDenominators_compatibleFamily c.handleCompatibility).union
    (imageDenominators_compatibleFamily c.remainingCompatibility) (by
    intro x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact imageDenominators_comm (c.images_commute i j) x hi y hj)

lemma p_initialImages (i : HandleSeams) : imageDenominators (c.p i) ⊆ c.initialImages :=
  fun _ h => .inl (Set.mem_iUnion.mpr ⟨i, h⟩)

lemma q_initialImages (i : RemainingSeams) : imageDenominators (c.q i) ⊆ c.initialImages :=
  fun _ h => .inr (Set.mem_iUnion.mpr ⟨i, h⟩)

lemma p_slotClass (i : HandleSeams) (a : IncidentSlots i) :
    c.slotClass a = (c.p i).algebraMap ((RestorationSquare.slotMap s i
          (handleSeam_lt_six i) a).algebraMap d.estimate.generators.constantTerm) := by
  rw [slotClass, ←c.slotInclusion_p i a, comp_algebraMap]

lemma q_slotClass (i : RemainingSeams) (a : IncidentSlots i) :
    c.slotClass a = (c.q i).algebraMap ((targetSlotMap s i a).algebraMap
        d.estimate.generators.constantTerm) := by
  rw [slotClass, ←c.slotInclusion_q i a, comp_algebraMap]

variable (bs : ParameterCompatibility F r)
include bs

lemma slotClass_initialImages (j : Slot) : c.slotClass j ∈ c.initialImages := by
  suffices ∀ i ∈ includedSeams, ∀ a : IncidentSlots i, c.slotClass a ∈ c.initialImages from
    this _ (includedSeams_lo j) (low j).2
  refine includedSeams_induction ?_ ?_
  · intro i a
    rw [p_slotClass c i]
    exact c.p_initialImages i ⟨_, (s.chart i (handleSeam_lt_six i)).mild.centralAntidiagonal
      ((RestorationSquare.slotMap s i (handleSeam_lt_six i) a).onCohomology.map_degree d.estimate.generators.constantTerm_degree), rfl⟩
  · intro i a
    rw [q_slotClass c i, targetSlotMap_t s bs]
    exact c.q_initialImages i ⟨_, ((centralParameters_centralDegreeZero bs.centralParameters i
            a).localize (s.localizedVertex i).isLocalization).centralAntidiagonal, rfl⟩

lemma slotClass_adNilpotentDegreeZero (j : Slot) : AdNilpotentDegreeZero (c.slotClass j) :=
  ⟨c.slotClass_gr j, (c.initialImages_denominators.adLocallyNilpotent _
        (c.slotClass_initialImages bs j)).adLocallyNilpotent⟩

lemma has_slotEvaluation : ∃ p : SlotEvaluation c.H0, ∀ j, p (X j) = c.slotClass j :=
  eval_exists _ (fun i j => c.initialImages_denominators.comm _ _ (c.slotClass_initialImages bs i)
      (c.slotClass_initialImages bs j))

end InitialCorner

lemma localizedEval_low (N : OmissionDiagram F O w) (j : Slot) :
    N.omitted.localizedEvaluation (X j) =
      (N.omitted.v _ (includedSeams_lo j)).algebraClass.algebraMap
      ((F.v (lo j)).t (low j).2) := by
  have e : N.omitted.localizedEvaluation (X j) = (N.omitted.slot j).ring F.annular.parameter :=
    (N.omitted.slot_eq_eval_X j).symm
  rw [e, Morita.algebraMap_eq_of_equivalent (N.omitted.low j (includedSeams_lo j)).some,
      Morita.comp_algebraMap,
    ←(F.v _).gives, ofMorphism_algebraMap]
  rfl

lemma LocalizedCorners.slot_compatibility (v : LocalizedCorners N r) (j : Slot) :
    v.place.algebraMap (v.omitLift.algebraMap (N.omitted.localizedEvaluation (X j))) =
      v.fullLift.algebraMap (N.full.localizedEvaluation (X j)) := by
  rw [←comp_algebraMap, v.via, comp_algebraMap, restore_variable]

namespace RestorationDiagram
variable {walk : AxisComparisons s} {br : wh.SlotBaseChange}

variable (c : RestorationDiagram N walk br)

def omittedPath : Morita.AlgebraMorphismClass c.H0 c.H2 := c.h ≫ₜ c.k

def fullPath : Morita.AlgebraMorphismClass c.A0 c.A3 := c.u ≫ₜ c.v ≫ₜ c.z

lemma comm :
    c.omittedPath ≫ₜ c.place = c.build ≫ₜ c.fullPath := by
  rw [omittedPath, assoc, c.paths_eq]
  rfl

lemma leg_slotCompatibility (bs : ParameterCompatibility F r) (i : Incidence.Seam)
    (hi : i ∈ includedSeams) :
    ∀ a : IncidentSlots i, c.omittedPath.algebraMap (c.slotClass a) =
      c.omitLift.algebraMap ((N.omitted.v i hi).algebraClass.algebraMap ((F.v i).t a)) := by
  revert i
  apply includedSeams_cases
  · intro i a
    rw [←comp_algebraMap, c.handle_factorization, comp_algebraMap, ←targetSlotMap_t s bs,
      ←slotMap_comp_comparison s i (handleSeam_lt_six i), comp_algebraMap,
      c.toInitialCorner.p_slotClass i a, ←comp_algebraMap, omittedPath, c.handle_compatibility, comp_algebraMap]
  · intro i a
    rw [←comp_algebraMap, c.remaining_factorization, comp_algebraMap, comp_algebraMap,
      c.toInitialCorner.q_slotClass i a, targetSlotMap_t s bs]
    rfl

lemma omittedPath_slotCompatibility (bs : ParameterCompatibility F r) (j : Slot) :
    c.omittedPath.algebraMap (c.slotClass j) = c.omitLift.algebraMap
      (N.omitted.localizedEvaluation (X j)) := by
  rw [localizedEval_low, ← c.leg_slotCompatibility bs]

lemma fullPath_slotCompatibility (bs : ParameterCompatibility F r) (j : Slot) :
    c.fullPath.algebraMap (c.build.algebraMap (c.slotClass j)) =
      c.fullLift.algebraMap (N.full.localizedEvaluation (X j)) := by
  rw [←comp_algebraMap, ←c.comm, comp_algebraMap, c.omittedPath_slotCompatibility bs]
  exact c.toLocalizedCorners.slot_compatibility j

def fullImages : Set (Morita.AlgebraCohomology c.A0) :=
  (c.build.algebraMap '' c.initialImages) ∪ imageDenominators c.piece

lemma fullImages_denominators : Denominators c.fullImages := by
  have b := c.toInitialCorner.initialImages_denominators
  refine (b.map _ (fun x hx => c.preservesAdNilpotence_build x (b.adLocallyNilpotent x hx))).union
    (image_isDenominatorSet c.preservesAdNilpotence_piece) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, (hy : CentralAntidiagonal _), rfl⟩
  exact c.distinguishedBC.flip x y (b.adLocallyNilpotent x hx).1 (evenDiagonal_iff.mpr hy.degree)

lemma piece_slotClass (a : OmittedSlots) :
    c.build.algebraMap (c.slotClass a) = c.piece.algebraMap
      ((RestorationSquare.slotMap s 3 (by decide) a).algebraMap
        d.estimate.generators.constantTerm) := by
  have h :
      (Morita.includePowerFactor _ a).algebraClass ≫ₜ distinguishedSeamMap s =
        RestorationSquare.slotMap s 3 (by decide) a := by
    rw [distinguishedSeamMap, ←assoc, tensorPower_var, assoc]
    rfl
  rw [InitialCorner.slotClass, ←c.slotInclusion_edgeMap a, ←comp_algebraMap, assoc,
      ←c.beckChevalley.comm,
    ←assoc, h, comp_algebraMap]

end RestorationDiagram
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

lemma HasBC.baseChange {s : Morita.AlgebraMorphism A B} {t : Morita.AlgebraMorphism C D}
    (h : HasBC s.algebraClass t.algebraClass) :
    BaseChange s t := by
  obtain ⟨u, v, p⟩ := h
  exact ⟨u.representative, v.representative, beckChevalley_iff.mp
      (by rwa [ofMorphism_representative, ofMorphism_representative])⟩

def DescendsAlongLocalization (d : Set (Morita.AlgebraCohomology A))
    (f : Morita.AlgebraMorphismClass A B)
    (goal : ∀ {P Q : Morita.DGAlgebra}, Morita.AlgebraMorphism P Q → Prop) : Prop :=
  ∀ {P Q} {q : Morita.AlgebraMorphismClass A P} {r : Morita.AlgebraMorphismClass B Q},
    Localizes q d → Localizes r (f.algebraMap '' d) →
    ∃ h : Morita.AlgebraMorphism P Q, BeckChevalley f q r h.algebraClass ∧ goal h

lemma HasBC.descendsAlongLocalization (t : LocalizationStep) {s : Morita.AlgebraMorphism C D}
    {f : Morita.AlgebraMorphismClass A B}
    (h : HasBC s.algebraClass f) (d : Set (Morita.AlgebraCohomology A)) :
    DescendsAlongLocalization d f (fun y => BaseChange s y) := by
  intro P Q q r mq mr
  obtain ⟨y, p⟩ := mq.link t mr f rfl
  have v : BeckChevalley f q r y.representative.algebraClass := by rwa [ofMorphism_representative]
  exact ⟨_, v, (h.trans v.hasBC).baseChange⟩

lemma HasBC.cons (t : LocalizationStep) {E} {s : Morita.AlgebraMorphism D E}
    {f : Morita.AlgebraMorphismClass A B} {g : Morita.AlgebraMorphismClass B C}
    {goal : ∀ {P Q : Morita.DGAlgebra}, Morita.AlgebraMorphism P Q → Prop}
    (h : HasBC s.algebraClass f) {d : Set (Morita.AlgebraCohomology A)}
    (c : Denominators (f.algebraMap '' d)) (k : DescendsAlongLocalization
        (f.algebraMap '' d) g goal) :
    DescendsAlongLocalization d (f ≫ₜ g) (fun y => IteratedBaseChange s (fun z => goal z) y) := by
  intro P Q q r mq mr
  obtain ⟨I, j, mj⟩ := Localizes.exists_loc t c
  obtain ⟨u, pu, hu⟩ := h.descendsAlongLocalization t d mq mj
  rw [image_seq] at mr
  obtain ⟨v, pv, hv⟩ := k mj mr
  exact ⟨u.compose v,by rw [ofMorphism_comp]; exact pu.sideways pv,
    I, u, v, ofMorphism_eq.mp rfl, hu, hv⟩

lemma jointDenominators_image_eq (p : SlotEvaluation A) (q : SlotEvaluation B)
    (f : Morita.AlgebraMorphismClass A C) (g : Morita.AlgebraMorphismClass B C)
    (h : ∀ i, f.algebraMap (p (X i)) = g.algebraMap (q (X i))) :
    f.algebraMap '' jointDenominators p = g.algebraMap '' jointDenominators q := by
  rw [image_jointDenominators (q := g.algebraMap.comp q) f h,
    image_jointDenominators (q := g.algebraMap.comp q) g (fun i => rfl)]

lemma Denominators.cast_off {d : Set (Morita.AlgebraCohomology A)} (b : Denominators d)
    {f : Morita.AlgebraMorphismClass A B} (s : PreservesAdNilpotence f) :
    Denominators (f.algebraMap '' d) :=
  b.map f (fun x hx => s x (b.adLocallyNilpotent x hx))

structure ComparisonMaps (a : Restoration.OmittedFactor.RestorationSquare N r.first) (v : LocalizedCorners N r) where
  omitted : Morita.AlgebraMorphismClass v.H2 a.omitted.target
  full : Morita.AlgebraMorphismClass v.A3 a.full.target
  omitted_lift : v.omitLift ≫ₜ omitted = a.omitted.map.algebraClass
  full_lift : v.fullLift ≫ₜ full = a.full.map.algebraClass
  comm : omitted ≫ₜ a.restore.algebraClass = v.place ≫ₜ full
  omitted_loc : Localizes omitted (v.omitLift.algebraMap '' jointDenominators N.omitted.localizedEvaluation)
  full_loc : Localizes full (v.fullLift.algebraMap '' jointDenominators N.full.localizedEvaluation)

lemma factorsThroughJointLocalization (t : LocalizationStep) {Y : Manifold.Collars.CollaredPiece 2}
    {u : Slot → TorusCollar M (nil .lifted Y)}
    {L : Set Incidence.Seam} {V : SewingData F u L} {l : Morita.AlgebraMorphismClass V.algebra A}
    (m : Localizes l (RestorationSquare.jetDenominators V r)) (e : Morita.LocalizationAt (Restoration.OmittedFactor.jetDenominators V r.first)) :
    ∃ p, l ≫ₜ p = e.map.algebraClass ∧ Localizes p (l.algebraMap '' jointDenominators
        V.localizedEvaluation) :=
  m.factor t (by rw [Set.union_comm]; exact localizes_pool e)

lemma ComparisonMaps.exists_comparisonMaps (t : LocalizationStep) (a : Restoration.OmittedFactor.RestorationSquare N r.first) (v : LocalizedCorners N r) :
    Nonempty (ComparisonMaps a v) := by
  obtain ⟨p, pl, pm⟩ := factorsThroughJointLocalization t v.omittedLocalization a.omitted
  obtain ⟨q, ql, qm⟩ := factorsThroughJointLocalization t v.fullLocalization a.full
  refine ⟨p, q, pl, ql, (v.omittedLocalization.adjointRetraction t).epi ?_, pm, qm⟩
  rw [←assoc, pl, ←assoc, v.via, assoc, ql]
  exact (ofMorphism_eq.mpr a.commutes).symm

variable {walk : AxisComparisons s} {br : wh.SlotBaseChange}
variable {c : RestorationDiagram N walk br} {a : Restoration.OmittedFactor.RestorationSquare N r.first}

structure JointLocalization (a : Restoration.OmittedFactor.RestorationSquare N r.first) (c : RestorationDiagram N walk br) where
  restrictionSquare : RestrictionSquare a.restore
  baseChange_omitted : OmittedBaseChange walk restrictionSquare
  baseChange_full : FullBaseChange walk br restrictionSquare
  ends : ComparisonMaps a c.toLocalizedCorners
  slotEvaluation : SlotEvaluation c.H0
  val (j) : slotEvaluation (X j) = c.slotClass j
  left : Morita.AlgebraMorphismClass c.H0 restrictionSquare.omittedBase
  right : Morita.AlgebraMorphismClass c.A0 restrictionSquare.restoredBase
  left_loc : Localizes left (jointDenominators slotEvaluation)
  right_loc : Localizes right (c.build.algebraMap '' jointDenominators slotEvaluation)
  beckChevalley : BeckChevalley c.build left right restrictionSquare.adjoinFactor.algebraClass
  omitted_commutes : left ≫ₜ restrictionSquare.omitted.algebraClass = c.omittedPath ≫ₜ ends.omitted
  full_commutes : right ≫ₜ restrictionSquare.full.algebraClass = c.fullPath ≫ₜ ends.full

namespace JointLocalization

variable (t : LocalizationStep)
include t

private lemma omittedPath_descends (d₀ : Set (Morita.AlgebraCohomology c.H0))
    (h : Denominators d₀) :
    DescendsAlongLocalization d₀ c.omittedPath (fun y =>
      IteratedBaseChange (Morita.tensorPowerMap OmittedSlots d.estimate.comparison) (fun j => BaseChange (handleMap walk) j) y) :=
  c.hasBC_h.cons t (h.cast_off c.preservesAdNilpotence_h) (c.hasBC_k.descendsAlongLocalization t _)

private lemma fullPath_descends (d₀ : Set (Morita.AlgebraCohomology c.H0)) (h : Denominators d₀) :
    DescendsAlongLocalization (c.build.algebraMap '' d₀) c.fullPath (fun y =>
      IteratedBaseChange (Restoration.OmittedFactor.slotMap br) (fun j =>
        IteratedBaseChange (walk 3 (by decide)).comparison (fun k => BaseChange (handleMap walk) k) j) y) := by
  have hu := h.cast_off c.preservesAdNilpotence_u
  have hv := h.cast_off c.preservesAdNilpotence_v
  rw [image_seq] at hu
  rw [image_seq, image_seq] at hv
  intro _ _ _ _
  exact c.hasBC_u.cons t hu (c.hasBC_v.cons t hv (c.hasBC_z.descendsAlongLocalization t _))

lemma exists_jointLocalization (bs : ParameterCompatibility F r) (a : Restoration.OmittedFactor.RestorationSquare N r.first) (c : RestorationDiagram N walk br) :
    Nonempty (JointLocalization a c) := by
  obtain ⟨e⟩ := ComparisonMaps.exists_comparisonMaps t a c.toLocalizedCorners
  obtain ⟨f, v⟩ := c.toInitialCorner.has_slotEvaluation bs
  have d := joint_isDenominatorSet f (fun i => by rw [v]; exact c.toInitialCorner.slotClass_adNilpotentDegreeZero bs i)
  obtain ⟨H, p, mp⟩ := Localizes.exists_loc t d
  obtain ⟨A, q, mq⟩ := Localizes.exists_loc t (d.cast_off c.preservesAdNilpotence_build)
  obtain ⟨x, u⟩ := mp.link t mq c.build rfl
  have u' : BeckChevalley c.build p q x.representative.algebraClass := by rwa [ofMorphism_representative]

  have sp : Localizes e.omitted (c.omittedPath.algebraMap '' jointDenominators f) := by
    rw [jointDenominators_image_eq f N.omitted.localizedEvaluation _ c.omitLift
      (fun i => by rw [v,c.omittedPath_slotCompatibility bs])]
    exact e.omitted_loc
  have sq :
      Localizes e.full (c.fullPath.algebraMap '' (c.build.algebraMap '' jointDenominators f)) := by
    rw [←image_seq, jointDenominators_image_eq f N.full.localizedEvaluation _ c.fullLift
      (fun i => by rw [v,comp_algebraMap,c.fullPath_slotCompatibility bs])]
    exact e.full_loc

  obtain ⟨h, j, k⟩ := omittedPath_descends (c := c) t _ d mp sp
  obtain ⟨z, n, m⟩ := fullPath_descends (c := c) t _ d mq sq

  have w : (h.compose a.restore).algebraClass = (x.representative.compose z).algebraClass := by
    apply (mp.adjointRetraction t).epi
    rw [ofMorphism_comp, ofMorphism_comp, ←assoc, ←j.comm, assoc, e.comm, ←assoc, c.comm,
      assoc, n.comm, ←assoc, u'.comm, assoc]

  exact ⟨⟨H, A, h, x.representative, z, (ofMorphism_eq.mp w).some⟩, k, m, e, f, v, p, q, mp, mq, u',
      j.comm.symm, n.comm.symm⟩

end JointLocalization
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

open Function

/-! ## The two coordinates -/

private lemma pair_directSumBasis {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {e : Bool → X → Y} (sub : ∀ i x y, e i (x-y) = e i x - e i y)
    (h : CategoryTheory.HorizontalBar.DirectSumBasis e) :
    Bijective (fun p : X × X => e false p.1 + e true p.2) := by
  have eqn (x : Bool → X) :
      ∑ i : Bool, e i (x i) = e false (x false) + e true (x true) := by
    rw [show Finset.univ = ({false, true} : Finset Bool) by decide]
    simp
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ p
    change _ + _ = _ + _ at p
    have v := h.independent (fun i => if i then b-d else a-c) Finset.univ (by
      rw [eqn]
      change e false (a-c) + e true (b-d) = 0
      rw [sub, sub]
      calc
        _ = (e false a + e true b) - (e false c + e true d) := by abel
        _ = 0 := sub_eq_zero.mpr p)
    exact Prod.ext (sub_eq_zero.mp (v false (by simp))) (sub_eq_zero.mp (v true (by simp)))
  · intro y
    obtain ⟨x, s, rfl⟩ := h.spans y
    let v := fun i => if i ∈ s then x i else 0
    refine ⟨(v false, v true), (eqn v).symm.trans ?_⟩
    calc
      _ = ∑ i ∈ s, e i (v i) := (Finset.sum_subset (Finset.subset_univ s) (by
        intro i _ h
        have z : e i 0 = 0 := by simpa using sub i 0 0
        simpa [v, h])).symm
      _ = _ := Finset.sum_congr rfl (fun i hi => by simp [v, hi])

lemma pair_basis {S : Morita.AlgebraMorphism A B} {U : Morita.AlgebraMorphism A C}
    {V : Morita.AlgebraMorphism B D} {T : Morita.AlgebraMorphism C D}
    {b : Morita.AlgebraCohomology B} (p : Morita.BaseChangeSquare S U V T)
    (h : Morita.ExtensionBasis S (fun _ => 0) (fun i : Bool => if i then b else 1)) :
    Bijective (fun x : Morita.AlgebraCohomology C × Morita.AlgebraCohomology C => T.ring x.1 +
        T.ring x.2 * V.ring b) := by
  have e := pair_directSumBasis (h := directSumBasis_across p h)
    (by intros; rw [map_sub, sub_mul])
  simpa only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one] using e

abbrev legModel (d : InvertFirstJet r) (l : Morita.JetLocalizations) (i : Incidence.Seam) :=
  d.estimate.parameterRing l (seamDenominators i)

def seamMap (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6) :
    Morita.AlgebraMorphismClass (Morita.tensorPower d.estimate.parameters (IncidentSlots i))
      (s.chart i h).coefficientRing :=
  (legModel d l i).map.algebraClass ≫ₜ (s.chart i h).parameterMap.algebraClass

lemma seamMap_eq (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6) :
    seamMap s i h =
      (Morita.tensorPowerMap (IncidentSlots i) d.estimate.holonomy).algebraClass ≫ₜ
        (s.chart i h).collars.algebraClass :=
  ofMorphism_eq.mpr (s.chart i h).overJ

lemma seamMap_eval (s : PantsLocalizations g d) (i : Incidence.Seam) (h : i.val < 6)
    (a : IncidentSlots i) :
    (seamMap s i h).algebraMap ((legModel d l i).eval (X a)) =
      (RestorationSquare.slotMap s i h a).algebraMap d.estimate.generators.constantTerm := by
  have e :
      (Morita.includePowerFactor _ a).algebraClass ≫ₜ seamMap s i h =
        RestorationSquare.slotMap s i h a := by
    rw [seamMap_eq, ←assoc, tensorPower_var, assoc]
    rfl
  rw [(legModel d l i).at_var, ←e, comp_algebraMap]
  rfl

lemma pointedIso_eval (c : InitialCorner s) (a : OmittedSlots) :
    c.edgeMap.algebraMap ((legModel d l 3).eval (X a)) = c.slotClass a := by
  rw [InitialCorner.slotClass, (legModel d l 3).at_var, ←c.slotInclusion_edgeMap a, comp_algebraMap]
  rfl

abbrev distinguishedSeam (s : PantsLocalizations g d) := s.chart 3 (by decide)

abbrev QuadraticRelation (s : PantsLocalizations g d) (f : Morita.AlgebraMorphism A B) :=
  QuadraticBaseChange (distinguishedSeam s).parameterMap (distinguishedSeam s).root f

variable {walk : AxisComparisons s} {br : wh.SlotBaseChange}
variable {c : RestorationDiagram N walk br} {a : Restoration.OmittedFactor.RestorationSquare N r.first}

namespace JointLocalization

variable (n : JointLocalization a c)

lemma pointedIso_inverts (z) (hz : z ∈ (legModel d l 3).eval '' seamDenominators 3) :
    IsUnit ((c.edgeMap ≫ₜ n.left).algebraMap z) := by
  have eqn :
      c.edgeMap.algebraMap.comp (legModel d l 3).eval =
      n.slotEvaluation.comp (rename Subtype.val) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, n.val, pointedIso_eval]
  obtain ⟨z, hz, rfl⟩ := hz
  rw [comp_algebraMap, ←AlgHom.comp_apply c.edgeMap.algebraMap, eqn, AlgHom.comp_apply]
  exact n.left_loc.unit _ ⟨_, rename_nonvanishing 3 hz, rfl⟩

lemma exists_quadraticBaseChange (t : LocalizationStep) :
    ∃ gem : QuadraticRelation s n.restrictionSquare.adjoinFactor, gem.extensionMap.algebraClass =
      c.piece ≫ₜ n.right ∧
      (legModel d l 3).map.algebraClass ≫ₜ gem.baseMap.algebraClass = c.edgeMap ≫ₜ n.left := by
  have m := localizes_pool (legModel d l 3).localization
  obtain ⟨tag, e⟩ := m.descend t _ n.pointedIso_inverts
  have p :
      BeckChevalley (distinguishedSeam s).parameterMap.algebraClass tag
        (c.piece ≫ₜ n.right) n.restrictionSquare.adjoinFactor.algebraClass := by
    refine BeckChevalley.trim ?_ (m.adjointRetraction t)
    rw [e]
    change BeckChevalley (seamMap s 3 (by decide)) _ _ _
    rw [seamMap_eq]
    exact c.beckChevalley.paste n.beckChevalley
  have q :
      Morita.BaseChangeSquare (distinguishedSeam s).parameterMap tag.representative
        (c.piece ≫ₜ n.right).representative n.restrictionSquare.adjoinFactor :=
    beckChevalley_iff.mp (by rwa [ofMorphism_representative, ofMorphism_representative])
  exact ⟨⟨_, _, q, pair_basis q (distinguishedSeam s).basis⟩, ofMorphism_representative _,
      (show _ ≫ₜ tag.representative.algebraClass = _ by rwa [ofMorphism_representative])⟩

end JointLocalization
end RestorationSquare

end

end OAI.Geometry.ExoticSphere
