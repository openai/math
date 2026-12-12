import OAI.CategoryTheory.BigradedDG.CommonDenominators
import OAI.Geometry.ExoticSphere.Charge.HandleCoefficients
import OAI.Geometry.ExoticSphere.Decomposition.HandleGenerators
import OAI.Geometry.ExoticSphere.Jet.DiskComparison
import OAI.Geometry.ExoticSphere.Jet.TensorComparison

/-!
The first jet comparison at the nine matched boundary circles gives the filtered cofiber estimate
for the three handles.
-/

/-! Same axes and orientations as `Charge.Handle`, in order a,b,d. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000

namespace Jet.Handles.Incidence
open Decomposition _root_.OAI.Geometry.ExoticSphere.Holonomy JetCharts Charge.Handle
open Manifold.Gluing Manifold.Cutting Manifold.Surface

abbrev handleProductChart : Holonomy.ProductChart where
  surface := Bars.orientedInterior
  cylinder := page
  chart := {
    f := id
    inj := Function.injective_id
    preservesOrientation := by
      change Manifold.Orientation.PreservesOrientation
        (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
          Bars.surface.cell.orientation)
        (Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation Bars.surface.cell.orientation) id
      rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)]
      exact Manifold.Orientation.PreservesOrientation.identity _ }
  surjective := Function.surjective_id

lemma handle_decomposable : handleProductChart.Decomposable := ⟨Bars.torusCover⟩

abbrev HandleLegs := Legs .handle

private def generatorIndex : Edges .handle ≃ Bool where
  toFun := ![false, true]
  invFun b := if b then 1 else 0
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro b; cases b <;> rfl

def basedGenerators : LoopBasis handleProductChart .handle where
  basepoint := Bars.basepoint
  generators := fun i => Bars.PuncturedTorus.generator (generatorIndex i)
  free := (Bars.axis_free.reindex generatorIndex (fun _ => rfl)).freely_generates
  paths := LoopBasis.paths_of_decomposable handle_decomposable _

lemma peripheral_generator : Bars.loopD = basedGenerators.mappedGenerator 2 := by
  change ((Bars.loopA.trans Bars.loopB).trans _).trans _ = _
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
  rfl

def run (l : HandleLegs) : Holonomy.DirectEmbedding torus handleProductChart :=
  let a := Width.PageSeries.annulus (order l)
  annularRotation.comp (.straight _ _ ⟨a.f, a.pos, a.inj⟩)

lemma leg_placement_eq (l : HandleLegs) :
    (run l).toCylinderPlacement = annularRotation.toCylinderPlacement.comp (slotInclusion (order l)) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨y, rfl⟩ := torus.surjective x
  change (run l).toCylinderPlacement.f _ = (slotInclusion _).f (annularRotation.toCylinderPlacement.f _)
  rw [DirectEmbedding.toCylinderPlacement, DirectEmbedding.toCylinderPlacement, into_frame, into_frame]
  rfl

lemma leg_follows_generator (l : HandleLegs) :
    Bars.RepresentsLoop (Width.PageSeries.annulus (order l))
      (basedGenerators.mappedGenerator l) := by
  revert l; refine triple Bars.representsLoop_a Bars.representsLoop_b ?_
  rw [← peripheral_generator]
  exact Bars.representsLoop_d

private def reverseLoop : Path annularLoopBasis.basepoint annularLoopBasis.basepoint where
  toFun t := ((Bars.circleLoop t)⁻¹, 0)
  continuous_toFun := Bars.circleLoop.continuous.inv.prodMk continuous_const
  source' := by rw [Bars.circleLoop.source, inv_one]; rfl
  target' := by rw [Bars.circleLoop.target, inv_one]; rfl

private lemma winding_eq_one : windingNumber ⟦reverseLoop⟧ = 1 :=
  windingNumber_eq _ _ (fun t => -(2*Real.pi*t.val)) (by fun_prop)
    (fun _ => Circle.exp_neg _) (by simp [azimuth, annularLoopBasis])
    (by simp [angleAt, azimuth, annularLoopBasis])

open Path.Homotopic.Quotient in
private lemma opposite {X : Type} [TopologicalSpace X] {x y : X}
    {a : Path.Homotopic.Quotient x x} {b : Path.Homotopic.Quotient y y}
    {p : Path.Homotopic.Quotient x y} (h : a.trans p = p.trans b) :
    p.symm.trans a = b.trans p.symm := by
  have := congrArg (fun z => p.symm.trans (z.trans p.symm)) h
  rw [trans_assoc a, trans_symm, trans_refl, trans_assoc p,
    ← trans_assoc p.symm, symm_trans, refl_trans] at this
  exact this

lemma along (l : HandleLegs) : annularLoopBasis.Along basedGenerators (run l) l := by
  let a := Width.PageSeries.annulus (order l)
  obtain ⟨u, h⟩ := leg_follows_generator l (Holonomy.reflectBand 0)
  refine annularLoopBasis_along basedGenerators (run l) l reverseLoop winding_eq_one
    ((Bars.circleLoop.map (continuous_id.prodMk continuous_const)).map a.f.continuous)
    (fun t => ?_) u.symm (opposite h)
  change a.f ((Bars.circleLoop t)⁻¹⁻¹, reflectBand 0) = _
  rw [inv_inv]
  rfl

end Jet.Handles.Incidence

end

end OAI.Geometry.ExoticSphere

/-! ## Mixed denominators, and two phase shifts -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
namespace Jet.Handles.Incidence
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG BigradedTrace OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open Charge.Diagonal Charge.ExteriorAction Charge.Handle

variable {A B S E : Morita.DGAlgebra}
variable {m : ParameterLocalization S E}
variable (b : Morita.FractionCalculus)

private lemma coefficients_compatible {T : Set (Morita.AlgebraCohomology A)}
    {x y : MarkedClass A Morita.scalarAlgebra}
    (h : Inverts T x y) : LocalizesBimodule T x y := by
  induction x using MarkedClass.ind with | mk X =>
  induction y using MarkedClass.ind with | mk Y =>
  exact ⟨X, Y, rfl, rfl, inverts_iff.mp h⟩

private lemma rep_ring (f : Morita.AlgebraMorphismClass A B) (x) :
    f.representative.ring x = f.algebraMap x := by
  rw [← ofMorphism_algebraMap, ofMorphism_representative]

private lemma rep_FF {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    f.representative.FullyFaithful :=
  (ofMorphism_isIso _).mp (by rw [ofMorphism_representative]; exact h)

attribute [local irreducible] Morita.AlgebraMorphismClass.representative Morita.includeLeft
  Morita.includeRight

def mixed (g : JointAction m A) : JointLocalization (g.localizedCoefficient b) where
  parameterMap := g.envelopingTrace
  parameterMap_X := g.envelopingTrace_X
  envelopingMap := (g.envelopingMap b).representative
  parameterMap_apply i x := by rw [rep_ring]; exact g.envelopingMap_insert b i x
  fractions := by
    erw [← pointedClass_ofMorphism, ofMorphism_representative]
    exact coefficients_compatible (g.mixed_fractions b)

variable (t : MatchedIso m m) (d : MatchedIso m (oppositeLocalization m))

def positivePhase : CoordinateChange m.t where
  f := (t.localizedMap b).algebraMap
  same := t.map_parameter b
  repr := .inl ⟨_, rep_FF (t.wet_iso b), rep_ring _⟩

lemma positivePhase_shift x :
    (positivePhase b t).f (m.w.ring x) = m.w.ring (t.raw.algebraMap x) :=
  t.map_ring_commutes b x

def below : CoordinateChange m.t where
  f x := (d.inv.localizedMap b).algebraMap (oppositeElem _ ((t.localizedMap b).algebraMap x))
  same := by rw [t.map_parameter,← oppositeLocalization_t,d.inv.map_parameter]
  repr := .inr ⟨_, rep_FF ((t.wet_iso b).opposite_isIso.comp (d.inv.wet_iso b)), by
    intro x
    rw [rep_ring, comp_algebraMap, opposite_algebraMap]
    rfl⟩

lemma negativePhase_shift x :
    (below b t d).f (m.w.ring x) =
      m.w.ring (d.inv.raw.algebraMap (oppositeElem _ (t.raw.algebraMap x))) := by
  change (d.inv.localizedMap b).algebraMap (oppositeElem _ ((t.localizedMap b).algebraMap _)) = _
  rw [t.map_ring_commutes, ← oppositeLocalization_w, d.inv.map_ring_commutes]

end Jet.Handles.Incidence

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
namespace Jet.Handles.Incidence
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG BigradedTrace
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Charge.Diagonal Charge.ExteriorAction
  Charge.Handle
open JetCharts Skein.EnhancedSewing Skein.VacuumPlacement Charge.Collar Width.PageSeries

variable {P : TangleCategories} {L : PhaseLift P} {F : SweepHypotheses L} {E : Morita.DGAlgebra}
variable {m : ParameterLocalization (SlotAlgebra L.phased) E}

variable (b : Morita.FractionCalculus) (C : AlgebraAction L.phased .lifted) (v : SweepData F m)
variable (t : MatchedIso m m)

def legOrder : (Σ _ : Fin 3, Legs .handle) ≃ Fin 9 :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

lemma leg (k l) : Charge.Handle.matchIndex (legOrder ⟨k, l⟩) = (k, order l) := by
  erw [Charge.Handle.matchIndex, legOrder, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  rfl

abbrev orientationReversal := reflectMatchedIso C v.comparison v.trace_compat v.sym

def twist (i : Fin 9) : CoordinateChange m.t :=
  if i.val % 3 = 1 then below b t (orientationReversal C v)
  else positivePhase b t

attribute [local irreducible] reflectionMap Morita.tensorFamily Morita.includeFactor
  Morita.includeLeft Morita.includeRight place

private lemma raw_positivePhase {i : Fin 9} (h : i.val % 3 ≠ 1) (x) :
    (raw C).algebraMap ((Morita.includePowerFactor _ i).ring x) =
      insertSide i ((place L.phased (Charge.Handle.matchIndex i)).algebraMap x) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, raw_top C h, comp_algebraMap, insertSide,
      ite_eq_right h]
  rfl

private lemma raw_negativePhase {i : Fin 9} (h : i.val % 3 = 1) (x) :
    (raw C).algebraMap ((Morita.includePowerFactor _ i).ring
        ((orientationReversal C v).inv.raw.algebraMap (oppositeElem _ x))) =
      insertSide i ((place L.phased (Charge.Handle.matchIndex i)).algebraMap x) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, raw_bottom C v.comparison h, comp_algebraMap]
  have e :
      (reflectionMap L.phased).algebraMap ((orientationReversal C v).inv.raw.algebraMap
          (oppositeElem _ x)) =
      Morita.toEnd x.val := by
    rw [← comp_algebraMap]
    erw [(orientationReversal C v).iso.right, id_algebraMap]
    rfl
  rw [e, comp_algebraMap, opposite_algebraMap, insertSide, ite_eq_left h]
  rfl

private def flip x i :=
  (place L.phased (Charge.Handle.matchIndex i)).algebraMap (t.raw.algebraMap x)

attribute [local irreducible] raw flip insertSide JointAction.leg JointAction.envelopingMap

private lemma shift i x :
    ((jointAction C v).leg b i).ring ((twist b C v t i).f (m.w.ring x)) =
      ((jointAction C v).envelopingMap b).algebraMap (insertSide i (flip t x i)) := by
  unfold twist flip
  split
  next h =>
    rw [negativePhase_shift, JointAction.leg_comp]
    exact congrArg _ (raw_negativePhase C v h (t.raw.algebraMap x))
  next h =>
    rw [positivePhase_shift, JointAction.leg_comp]
    exact congrArg _ (raw_positivePhase C h (t.raw.algebraMap x))

variable {c : SurfaceAlgebras} {a : c.Layers}
variable (s : HandleCharts a (PageTensor L.phased))
variable (jets : ℕ → Morita.AlgebraCohomology (SlotAlgebra L.phased))

def JetCompatibility : Prop :=
  ∀ k l n, s.jetCoeff k l n =
    (place L.phased (k, order l)).algebraMap (t.raw.algebraMap (jets n))

attribute [local irreducible] tensorTrace

def orderedIncidence (stems : JetCompatibility t s jets) (base : jets 0 = m.t₀) :
    OrderedHandleLegs ((jointAction C v).localizedCoefficient b) (fun n => m.w.ring (jets n))
      a where
  handleCharts := s
  order := legOrder
  twist := twist b C v t
  base k l := by
    rw [stems, base, t.pinned, ← leg]
    exact place_tensorTrace C v (legOrder ⟨k, l⟩)
  leg k l n := by
    dsimp only
    refine (shift b C v t (legOrder ⟨k, l⟩) (jets n)).trans ?_
    rw [JointAction.envelopingMap_insert, stems, flip, leg]
    unfold insertSide
    rfl

end Jet.Handles.Incidence

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000

namespace Jet.Handles.Incidence
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.OAI.Geometry.ExoticSphere.Holonomy Holonomy.FilteredCharts OAI.CategoryTheory.GroupoidCoefficients JetCharts
open Charge.Handle BigradedTrace Width.PageSeries Skein.EnhancedSewing Charge.Collar Charge.Diagonal
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Skein.VacuumPlacement
open Manifold.Gluing Manifold.Cutting Function

private lemma on_iso {I : Type} {A B : Morita.DGAlgebra} (f : DerivedHom A B)
    [_root_.CategoryTheory.IsIso f]
    (l : List I) : IsIso (tensorAlong f l) := by
  induction l with
  | nil => rw [tensorAlong]; infer_instance
  | cons _ l ih =>
    rw [tensorAlong]; exact DerivedHom.tensor_isIso _ _

private def tensorEquiv (I : Type) [Fintype I] {A B : Morita.DGAlgebra} (f : Ho.of A ≅ Ho.of B) :
    Ho.of (Morita.tensorPower A I) ≅ Ho.of (Morita.tensorPower B I) :=
  let _ : IsIso (tensorPowerMap I f.hom) := on_iso _ _
  asIso (tensorPowerMap I f.hom)

private lemma tensorEquiv_factor {I : Type} [Fintype I] {A B : Morita.DGAlgebra}
    (f : Ho.of A ≅ Ho.of B) (k : I) (x) :
    (quasiFunctorClass (tensorEquiv I f).hom).algebraMap ((Morita.includePowerFactor _ k).ring x) =
      (Morita.includePowerFactor _ k).ring ((quasiFunctorClass f.hom).algebraMap x) := by
  have t := Represents.representative f.hom
  erw [← (tensorPowerMap_denotes I t).ring, Morita.tensorPowerMap_include, t.ring]

variable {a : surfaceAlgebras.Layers} {s : torus.Decomposable}

section
variable {R : PhasedCategories} {Q : Realization R}
variable (u : Q.SurfaceFiltration a handle_decomposable basedGenerators)

def jetChart : HandleCharts a (PageTensor R) where
  surface _ := u.filtration
  layerChart _ := u.comparison
  admitsCommutativeModel _ := u.commutativeModel
  page := tensorEquiv _ u.identify

attribute [local irreducible] Morita.tensorFamily Morita.includeFactor

lemma legJet_eq (k l n) :
    (jetChart u).jetCoeff k l n =
      (Morita.includePowerFactor _ k).ring
        ((quasiFunctorClass (Q.chart handle_decomposable basedGenerators)).algebraMap
            ((surfaceAlgebras.legSeries .handle l).coefficient n)) := by
  erw [HandleCharts.jetCoeff, tensorEquiv_factor, u.comparison_on_generators]

end

abbrev torusMap (z : AnnularWords.models.torus.X) : AnnularWords.models.torus.X :=
  (z.1, z.2⁻¹)

lemma twist_shape :
    annularRotation.toCylinderPlacement.f = Prod.map torusMap Holonomy.reflectBand := by
  funext x
  obtain ⟨y, rfl⟩ := torus.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

lemma surjective_turn : Surjective annularRotation.toCylinderPlacement.f := by
  rw [twist_shape]
  exact (show Involutive torusMap from fun _ => Prod.ext rfl (inv_inv _)).surjective.prodMap
    reflectBand_inv.surjective

variable {P : TangleCategories} {M : PhaseLift P} {F : SweepHypotheses M}
variable {Q : Realization M.phased} (C : AlgebraAction M.phased .lifted)

section
variable {E : Morita.DGAlgebra} {m : Charge.ExteriorAction.ParameterLocalization
    (SlotAlgebra M.phased) E}
variable (v : SweepData F m)

def torusTurn : MatchedIso m m where
  raw := pushforward (A := slotCylinder) (B := slotCylinder) M.phased annularRotation.toCylinderPlacement
  pinned := by
    change ((pushforward _ _).algebraMap m.t₀).val = m.t₀.val
    erw [parameterEq_place v.trace_compat, v.turns 0 _ torusMap Holonomy.reflectBand
      (by rw [isVacuum_f]; exact twist_shape)
      (by rw [isVacuum_f]; exact ⟨annularRotation.toCylinderPlacement.inj,surjective_turn⟩)]
    exact v.trace_compat
  iso := pushforward_cover C _ surjective_turn

attribute [local irreducible] Morita.tensorFamily Morita.includeFactor jetChart

lemma legJet_turn x k l :
    (place M.phased (k, order l)).algebraMap ((torusTurn C v).raw.algebraMap x) =
      (Morita.includePowerFactor _ k).ring
        ((M.phased.post .lifted torus.cylinder handleProductChart.cylinder (run l).toCylinderPlacement).ring x) := by
  rw [leg_placement_eq, place, torusTurn, ← comp_algebraMap, ← assoc, pushforward_seq C,
      comp_algebraMap]
  rfl

attribute [local irreducible] place

lemma incidence_compatible (σ : BouquetVacuum.FullyFaithful) (h : surfaceAlgebras.Compatible)
    {B : Morita.DGAlgebra}
    {p : Morita.AlgebraMorphism B (cylinderVacuumEnd M.phased torus)}
    (z : Q.TorusIdentification s p) (u : Q.SurfaceFiltration a handle_decomposable basedGenerators) :
    JetCompatibility (torusTurn C v) (jetChart u) (fun n =>
      p.ring ((quasiFunctorClass z.d).algebraMap ((surfaceAlgebras.legSeries .annulus 0).coefficient n))) := by
  intro k l n
  rw [legJet_turn, legJet_eq]
  exact congrArg _ (z.post_leg σ h handle_decomposable (run l) (along l) n).symm

end

open JetBounds

abbrev markedCore {R : PhasedCategories} {b : CylinderOps}
    (ctx : ∀ h, AnnularWords.AnnularModelAt R b AnnularWords.models h) :
      AnnularWords.AnnularModel R b :=
  ⟨AnnularWords.models, ctx⟩

variable {H : Morita.PerfectHulls} {b : CylinderOps} {ctx : ∀ h,
    AnnularWords.AnnularModelAt M.phased b AnnularWords.models h}
variable {peg : Morita.DegreeZeroClass (SlotAlgebra M.phased) ()}
variable {J : CurrentCharacterization} {T : JetRealization J (markedCore ctx)}
variable {Z : AnnularWords.AnnulusInTorus AnnularWords.models} {j : IntegrationFiltration T Z}

variable (annCmp : AnnularComparison a j peg)

abbrev annularJet (n : ℕ) : Morita.AlgebraCohomology (SlotAlgebra M.phased) :=
  j.compareVacuum.ring ((quasiFunctorClass annCmp.comparison).algebraMap
      ((surfaceAlgebras.legSeries .annulus 0).coefficient n))

variable {w : AnnularAction H b peg}

lemma jet_zero_eq_trace (s : CentralParameter w) :
    annularJet annCmp 0 = (localization w s).t₀ := by
  change (annularJet annCmp 0).val = (localization w s).t₀.val
  rw [dry_pin]
  exact annCmp.mark_eq

attribute [local irreducible] jetChart torusTurn Morita.tensorFamily Morita.includeFactor
  jointAction JointAction.localizedCoefficient

private def transportComparison {A B : Morita.DGAlgebra} (e : A = B)
    (p : HandleCoefficient w.parameter A) :
    HandleComparison (D := markedCore ctx) (w := w) p annCmp →
      HandleComparison (D := markedCore ctx) (w := w) (e ▸ p : HandleCoefficient w.parameter B)
        annCmp := by
  cases e; exact _root_.id

def handleComparison (frac : Morita.FractionCalculus) {param : CentralParameter w}
    (v : SweepData F (localization w param))
    (σ : BouquetVacuum.FullyFaithful)
    (z : Q.TorusIdentification s j.compareVacuum) (hz : annCmp.comparison = z.d)
    (u : Q.SurfaceFiltration a handle_decomposable basedGenerators) :
    HandleComparison (D := markedCore ctx) (w := w) (transportCoefficient w C param v frac)
      annCmp := by
  refine transportComparison (w := w) annCmp (PageTensor_eq _)
    ((jointAction C v).localizedCoefficient frac) ?_
  exact ⟨mixed ..,
    orderedIncidence frac C v (torusTurn C v) (jetChart u) (annularJet annCmp)
      (by
        unfold annularJet
        rw [hz]
        exact incidence_compatible C v σ annCmp.compatible z u)
      (jet_zero_eq_trace annCmp param)⟩

end Jet.Handles.Incidence

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet.Handles
open JetBounds Skein.EnhancedSewing JetCharts Charge.Collar BigradedTrace

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {R : PhasedCategories} {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R)
    ()} {w : AnnularAction H b pin}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {m : AnnularComparison a j pin}
variable {A : CategoryTheory.BigradedDG.Morita.DGAlgebra} {p : HandleCoefficient w.parameter A}

def handleChartOfComparisons (s : m.LocalizedComparison) (slotCmp : LocalizedComparison w s.record)
    (handleCmp : HandleComparison p m) (jetLoc : CategoryTheory.BigradedDG.Morita.JetLocalizations) :
    HandleChart slotCmp.slotEstimate jetLoc p :=
  Classical.choice (by
    obtain ⟨d, ⟨r⟩⟩ :=
      FilteredEstimate.exists_filtered_comparison CategoryTheory.BigradedDG.moduleLocalization
        m.compatible s.weightBounds handleCmp.orderedHandleLegs.handleCharts
    obtain ⟨l⟩ :=
      FilteredEstimate.exists_localized_comparison s slotCmp
        CategoryTheory.BigradedDG.moduleLocalization
        CategoryTheory.BigradedDG.maps_from_even_discrete
        CategoryTheory.BigradedDG.base_change_of_common_denominators handleCmp d
        (slotCmp.slotEstimate.parameterRing jetLoc handleIndices)
    exact FilteredEstimate.LocalizedComparison.estimate_of_layer_bounds r jetLoc l)

end Jet.Handles

end

end OAI.Geometry.ExoticSphere

/-! Handle estimate for the chosen nine-match coefficient. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet

namespace Handles

open _root_.OAI.Geometry.ExoticSphere.Holonomy Holonomy.FilteredCharts

def handleBar :
    Integration.transverseComparison.realization.SurfaceFiltration
      Integration.gradedModel.t.coefficients Incidence.handle_decomposable Incidence.basedGenerators :=
  Realization.surfaceFiltrationViaSingletonAtlas Incidence.handle_decomposable
    (Integration.transverseComparison.gradedRealization (A := Holonomy.singletonAtlas Incidence.handleProductChart)
        (fun _ => Incidence.handle_decomposable)).atlasFiltration Incidence.basedGenerators

def handleComparison :
    BigradedTrace.HandleComparison (w := Charge.localizedCollars.annular)
      (D := Annulus.parallelCores) Charge.handleCoefficients Holonomy.annularComparison :=
  Incidence.handleComparison (M := Excision.phaseLift) (ctx := Annulus.parallelCores.model)
    (j := transverseIntegral) (w := Charge.localizedCollars.annular) (param :=
      Charge.Localization.diagonal_commutes)
    (Excision.Phase.algebraAction .lifted) Holonomy.annularComparison
      CategoryTheory.BigradedDG.moduleLocalization Charge.Handle.sweepData
      Holonomy.fullyFaithful_of_equiv Integration.transverseComparison.torusIdentification rfl
      handleBar

end Handles

def handleEstimates :
    JetBounds.HandleChart slotComparison.slotEstimate CategoryTheory.BigradedDG.jointLocalization
      Charge.handleCoefficients :=
  Handles.handleChartOfComparisons AnnularChart.chartData slotComparison Handles.handleComparison
    CategoryTheory.BigradedDG.jointLocalization

end Jet

end

end OAI.Geometry.ExoticSphere
