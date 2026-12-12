import OAI.CategoryTheory.BigradedDG.Morita.LocalizedActions
import OAI.CategoryTheory.DG.ModuleLocalization
import OAI.Geometry.ExoticSphere.SlotAction.Compatibility

/-!
Tests on elementary charges establish the localization conditions for the full action.
-/

/-! ## Power -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Limits

variable {F : VertexDiagram}
    (b : CategoryTheory.BigradedDG.Morita.FractionCalculus) (dk : ∀ x y :
        ContextPresentation SignedColor, DGCat.DKEquivalence (F.splitSum x y))

include b dk

lemma VacuumCharge.pure (s : VacuumCharge F bandContext)
    (σ : s.TurnInvariant) (gen : ∀ x, s.Generates x) :
    F.CompatibleDenoms s.denominators where
  nullary_invertible := s.empty_test
  maps_invert hf _ := s.active_test b σ gen hf
  split_inverts c _ g := (s.split_test dk c g).trans (invertsClasses_tensor _ _ _).symm

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
    [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization] [TensorLocalizations]

lemma VacuumCharge.localizationConditions (s : VacuumCharge F bandContext)
    (σ : s.TurnInvariant) (gen : s.Generates bandContext) :
    s.LocalizationConditions :=
  have a := s.generates_all dk gen
  ⟨σ, a, s.denominators_pointwiseDenominators, (SplitDiagram.admitsLoc_iff s.segal).mpr
      (s.pure b dk σ a)⟩

lemma IntertwinesActions.power {p : SlotActions.SlotSystem}
    {u : GeneratingComparisons F p.toSlotCategories} {s : VacuumCharge F bandContext}
    (h : IntertwinesActions u p.toSlotOperations) (ok : PreservesCell (p := p) u s)
    (fuel : GeneratedByStraightObjects p) :
    s.LocalizationConditions :=
  s.localizationConditions b dk (h.steady ok) (h.spans ok fuel)

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.CategoryTheory.DG _root_.CategoryTheory Limits SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology

section
variable {A B : DGCat} {D : Type} (a : PolynomialAction D A.bundled)
  (G : Submonoid (Morita.PolynomialRing D))

lemma SlotActions.PolynomialAction.test (f : A ⟶ B) :
    InvertsClasses (familyDenoms (a.palette G)) f ↔
      ∀ p ∈ G, ∀ x, IsUnit (DGCat.mapEnd₀ f x ((a p).at x)) := by
  rw [invertsClasses_familyDenoms (A := A.bundled.underlying) (B := B.bundled.underlying) (a.ore G)]
  have e (p x) :
      (Morita.toQuasiFunctor (show Morita.DGFunctor A.bundled.underlying B.bundled.underlying from f)).onEnd x (a.evals x p) =
      (DGCat.mapEnd₀ f x ((a p).at x)).val :=
    ((MarkedDG.strict f).mapEnd₀_cls x _).symm
  constructor
  · intro h p m x
    rw [Morita.DegreeZeroEnd.unit_iff, ← e]
    exact h _ ⟨p, m, rfl⟩ x
  · rintro h _ ⟨p, m, rfl⟩ x
    have k := h p m x
    rw [Morita.DegreeZeroEnd.unit_iff, ← e] at k
    exact k

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat]
    [HasDGLocalization] [HasOreLocalization]

lemma SlotActions.PolynomialAction.localizesHoms (f : A ⟶ B)
    (w : Localizes (familyDenoms (a.palette G)) (ho f)) (x y) :
    LocalizesHoms G a (DGCat.quasiFunctor f) x y := by
  let g := DGLocalization.relabel (A := A.bundled.underlying) f
  have k := (loc_palette a G (Morita.toQuasiFunctor g.map)).mp
    (((localizes_familyDenoms_relabel (a.ore G) f).mp w).2) x y
  have e {x y} (h : A.bundled.cohomology x y) :
      (DGCat.quasiFunctor f).mapCohomology h = (Morita.toQuasiFunctor g.map).mapCohomology h :=
    (Morita.toQuasiFunctor_cohomology (show Morita.DGFunctor A.bundled.underlying B.bundled.underlying from f) x y h).trans
      (Morita.toQuasiFunctor_cohomology g.map x y h).symm
  unfold LocalizesHoms
  simp_rw [e]
  exact k

end

namespace SlotAction

open Charge.Collar VertexActions

variable {F G : VertexDiagram} {s : VacuumCharge F bandContext}

lemma VacuumCharge.LocalizationConditions.atom_test (p : s.LocalizationConditions)
    (b : Morita.FractionCalculus)
    (c : SignedColor) {A} (g : F.obj (ContextPresentation.atom c).ctx ⟶ A) :
    InvertsClasses (s.denominators _) g ↔
      ∀ f ∈ SlotAction.denominators c, ∀ x, IsUnit
        (DGCat.mapEnd₀ g x ((s.polynomialMap (.atom c) () true f).at x)) := by
  constructor
  · rw [p.caliber (.atom c), s.inverts_pointwiseDenominators]
    exact fun h => h () true
  · intro h
    rw [p.test b (fun _ => true)]
    rintro ⟨⟩ f m x _
    exact h f m x

lemma via_waist (q : Morita.PolynomialRing Unit) :
    MvPolynomial.rename (fun _ => bandSlot) q ∈ SlotAction.denominators .band ↔ q ∈
      NonzeroPolynomials := by
  rw [denominators_band, ← map_zero (MvPolynomial.rename (fun _ : Unit => bandSlot)),
    (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim ..)).ne_iff]
  rfl

lemma VacuumCharge.LocalizationConditions.slot_test (p : s.LocalizationConditions)
    (b : Morita.FractionCalculus)
    {A} (g : F.obj bandContext.ctx ⟶ A) :
    InvertsClasses (s.denominators _) g ↔
    InvertsClasses (familyDenoms (PolynomialAction.palette s.slot slotDenominators)) g := by
  rw [p.atom_test b .band g, PolynomialAction.test s.slot slotDenominators]
  constructor
  · intro h f m
    exact h _ ((via_waist f).mpr m)
  · intro h f m
    have sur : Function.Surjective (fun _ : Unit => bandSlot) :=
      fun _ => ⟨(), sub_band.elim ..⟩
    obtain ⟨f, rfl⟩ := MvPolynomial.rename_surjective _ sur f
    exact h f ((via_waist f).mp m)

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat]
    [HasDGLocalization] [HasOreLocalization]

lemma LocalizedCharges.foam (p : s.LocalizationConditions)
    (f : F ⟶ G) (segal : G.Segal)
    (onto : ∀ x, Function.Surjective (f.app x).obj)
    (loc : ∀ x, Localizes (s.denominators x) (ho (f.app x))) :
    LocalizedCharges s f where
  segal := segal
  onto := onto

  slot x y :=
    PolynomialAction.localizesHoms s.slot slotDenominators (f.app bandContext.ctx)
      ((localizes_of_tests (fun {_} => p.slot_test HasOreLocalization.fractions.some)).mp (loc _)) x y
  vertex i x y := by
    let c := SlotAction.vertex i
    let a : PolynomialAction _ (F.obj (ContextPresentation.atom c).ctx).bundled :=
      s.polynomialMap (.atom c) () true
    refine PolynomialAction.localizesHoms a (legDenominators i) (f.app _)
      ((localizes_of_tests ?_).mp (loc _)) x y
    intro _ g
    rw [PolynomialAction.test a (legDenominators i)]
    exact p.atom_test HasOreLocalization.fractions.some c g

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Limits SlotActions Decomposition
  Skein.EnhancedSewing Charge.Collar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories}
variable {b : CylinderOps} {m : PlacementData AnnularWords.models P}
variable {X : SplitDiagram (TermContext Color) DGCat} {h : PhaseMode}
variable {k : GeometricRealization X R h (CollarSlots.chamber O)}

lemma liftAction_aux (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (B : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (l : CompatibilityLaws k b m) (a : MarkedActions (m.slotOperations R b h))
    (s : VacuumCharge (GluingSquare.signedColor X) bandContext) (power : s.LocalizationConditions)
    (ok : PreservesCell (p := a.pack) k.generatingComparisons s)
    (p : DiagramLocalization X s.denominators) (foam : LocalizedCharges s p.localizeVertices) :
    Nonempty (SideAction H l a) := by
  obtain ⟨t, ⟨v⟩⟩ := foam.localizedMap l.intertwinesActions ok
  obtain ⟨plant, mount, wet⟩ := l.intertwinesActions.mix H t v foam.segal
  let flow := l.compatible.localizationData B plant
  exact ⟨s, p, flow, l, power, ok, foam.segal, mount, wet⟩

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat]
    [HasDGLocalization] [HasOreLocalization] [TensorLocalizations] [HasSegalLocalization]

lemma CompatibilityLaws.liftAction (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (l : CompatibilityLaws k b m) (a : MarkedActions (m.slotOperations R b h))
    (dk : ∀ x y, DGCat.DKEquivalence ((GluingSquare.signedColor X).splitSum x y))
    (fuel : GeneratedByStraightObjects a.pack) :
    Nonempty (SideAction H l a) := by
  let B := HasOreLocalization.fractions.some
  let s := k.generatingComparisons.vacuumCharge a.pack l.pulse
  have ok : PreservesCell (p := a.pack) k.generatingComparisons s :=
    GeneratingComparisons.cell_vacuumCharge _ _
  have power : s.LocalizationConditions := l.intertwinesActions.power B dk ok fuel
  obtain ⟨p⟩ := DiagramLocalization.nonempty l.segal power.admitsLocalization
  exact liftAction_aux H B l a s power ok p
    (LocalizedCharges.foam power p.localizeVertices (p.segal.pull _) (fun x => (p.bij_signedColor x).surjective) p.on_signedColor)

end SlotAction

end

end OAI.Geometry.ExoticSphere
