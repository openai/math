import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.SlotAction.CentralCharges
import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization
import OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction

/-!
The incidence and vertex variables induce the prescribed denominator systems and agree on the
vacuum.
-/

/-! ## Families of variables presenting the `SignedColor` localizations -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

namespace SlotAction
open _root_.CategoryTheory OAI.CategoryTheory.DG GluingSquare OAI.Algebra.BigradedComplex _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence
open OAI.Geometry.ExoticSphere.Incidence (hi lo_lt Slot)
open OAI.CategoryTheory.BigradedDG

abbrev UnderlyingDG (C : DGCat) := C.bundled.underlying

variable {F : SplitDiagram (TermContext SignedColor) DGCat}

namespace VacuumCharge

variable (s : VacuumCharge F bandContext)
    (x : ContextPresentation SignedColor)
    {I P : Type}
    (pos : I → x.ι) (side : I → Bool)
    (slot : ∀ i, (x.color (pos i)).slots → P)
    (z : P → (F.obj x.ctx).bundled.Center)

def chargeDenominators : Submonoid (OAI.CategoryTheory.BigradedDG.Morita.PolynomialRing P) :=
  Submonoid.closure (⋃ i, MvPolynomial.rename (slot i) '' SlotAction.denominators (x.color (pos i)))

attribute [local irreducible] Cochain.coh

lemma chargeDenominators_test (bill : ∀ i d, z (slot i d) = s.slotCharge x (pos i) (side i) d)
    {C : DGCat} (f : F.obj x.ctx ⟶ C) :
    InvertsClasses (((PolynomialAction.central z : PolynomialAction P
            (UnderlyingDG (F.obj x.ctx))).denominators
      (chargeDenominators x pos slot))) f ↔
      ∀ i, ∀ p ∈ SlotAction.denominators (x.color (pos i)), ∀ a,
        IsUnit (DGCat.mapEnd₀ f a ((s.polynomialMap x (pos i) (side i) p).at a)) := by
  rw [chargeDenominators, PolynomialAction.inverts_closure,
      PolynomialAction.inverts_denominators_iUnion]
  refine forall_congr' fun i => ?_
  let T : PolynomialAction P (UnderlyingDG (F.obj x.ctx)) := PolynomialAction.central z
  have e : s.polynomialMap x (pos i) (side i) =
      (MvPolynomial.aeval z).comp (MvPolynomial.rename (slot i)) :=
    MvPolynomial.algHom_ext fun d => by
      rw [polynomialMap_X, AlgHom.comp_apply, MvPolynomial.rename_X,
        MvPolynomial.aeval_X, bill]
  have test (a p) :
      ((T.denominator a (MvPolynomial.rename (slot i) p)).map f).Invertible ↔
        IsUnit (DGCat.mapEnd₀ f a ((s.polynomialMap x (pos i) (side i) p).at a)) := by
    rw [e]
    exact BasedEnd₀.inverts_iff f
      ((MvPolynomial.aeval z (MvPolynomial.rename (slot i) p)).markedEnd a)
  rw [PolynomialAction.inverts_denominators]
  constructor
  · exact fun h p hp a => (test a p).mp (h a _ ⟨p, hp, rfl⟩)
  · rintro h a _ ⟨p, hp, rfl⟩
    exact (test a p).mpr (h p hp a)

lemma LocalizationConditions.chargeDenominators {s : VacuumCharge F bandContext}
    (h : s.LocalizationConditions) (b : OAI.CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (all : Function.Surjective pos)
    (bill : ∀ i d, z (slot i d) = s.slotCharge x (pos i) (side i) d)
    {C : DGCat} (f : F.obj x.ctx ⟶ C) :
    InvertsClasses (((PolynomialAction.central z : PolynomialAction P
            (UnderlyingDG (F.obj x.ctx))).denominators
      (chargeDenominators x pos slot))) f ↔ InvertsClasses (s.denominators x.ctx) f := by
  rw [chargeDenominators_test s x pos side slot z bill]
  constructor
  · rw [h.test (x := x) b (fun _ => false)]
    intro u j
    obtain ⟨i, rfl⟩ := all j
    intro p hp a thin
    rw [thin.polynomialMap_at (pos i) false (side i)]
    exact u i p hp a
  · rw [h.caliber x, s.inverts_pointwiseDenominators]
    exact fun u i => u (pos i) (side i)

end VacuumCharge

/-! ## The denominators for the grid -/

namespace Incidence

variable {b : Bool}

abbrev inner (a : SlotAction.Incidence b) : Bool :=
  decide (hi a.s = a.i)

theorem inner_low (s : Slot) : (low b s).inner = false :=
  decide_eq_false (lo_lt s).ne'

theorem inner_high (s : Slot) (h : hi s ∈ SlotAction.live b) : (high b s h).inner = true :=
  decide_eq_true rfl

abbrev ofLocalSlot (i : SlotAction.live b) (d : ((Vertices b).color i).slots) :
    SlotAction.Incidence b :=
  ⟨i, d, d.prop⟩

variable (b)

/-- Separate nonzero per arm. -/
def incidenceDenominators : Submonoid (OAI.CategoryTheory.BigradedDG.Morita.PolynomialRing (SlotAction.Incidence b)) :=
  VacuumCharge.chargeDenominators (Incidences b) id fun a _ => a

/-- Good per vertex. -/
def vertexDenominators : Submonoid (OAI.CategoryTheory.BigradedDG.Morita.PolynomialRing (SlotAction.Incidence b)) :=
  VacuumCharge.chargeDenominators (Vertices b) id ofLocalSlot

theorem vertexDenominators_image :
    MvPolynomial.rename s '' (vertexDenominators b : Set (OAI.CategoryTheory.BigradedDG.Morita.PolynomialRing
          (SlotAction.Incidence b))) = Charge.Collar.denominators (SlotAction.live b) := by
  let G := MvPolynomial.rename (Incidence.s (b := b)) (R := ℂ)
  change (↑((vertexDenominators b).map G) : Set (MvPolynomial Slot ℂ)) = _
  rw [vertexDenominators, VacuumCharge.chargeDenominators, MonoidHom.map_mclosure]
  unfold Charge.Collar.denominators
  congr 2
  rw [Set.image_iUnion, Set.iUnion_subtype (fun i => i ∈ SlotAction.live b)]
  refine Set.iUnion_congr fun i => Set.iUnion_congr fun _ => ?_
  rw [Set.image_image]
  simp_rw [G, MvPolynomial.rename_rename]
  rfl

end Incidence

namespace VacuumCharge

variable (s : VacuumCharge F bandContext) (b : Bool)

def incidenceAction :
    PolynomialAction (SlotAction.Incidence b) (UnderlyingDG (F.obj (Incidences b).ctx)) :=
  PolynomialAction.central fun a => s.slotCharge (Incidences b) a false VertexActions.bandSlot

def slotAction : PolynomialAction (SlotAction.Incidence b) (UnderlyingDG (F.obj Bands.ctx)) :=
  PolynomialAction.central fun a => s.slotCharge Bands a.s a.inner VertexActions.bandSlot

def vertexAction :
    PolynomialAction (SlotAction.Incidence b) (UnderlyingDG (F.obj (Vertices b).ctx)) :=
  PolynomialAction.central fun a => s.slotCharge (Vertices b) a.i true a.localSlot

lemma exactA : (s.incidenceAction b).Central := PolynomialAction.central_central _

lemma exactT : (s.slotAction b).Central := PolynomialAction.central_central _

lemma exactL : (s.vertexAction b).Central := PolynomialAction.central_central _

variable {s : VacuumCharge F bandContext} (h : s.LocalizationConditions)
  (d : OAI.CategoryTheory.BigradedDG.Morita.FractionCalculus)

include h d

theorem LocalizationConditions.testA {C : DGCat} (f : F.obj (Incidences b).ctx ⟶ C) :
    InvertsClasses ((s.incidenceAction b).denominators (Incidence.incidenceDenominators b)) f ↔
      InvertsClasses (s.denominators (Incidences b).ctx) f :=
  h.chargeDenominators (Incidences b) id (fun _ => false) (fun a _ => a) _
    d Function.surjective_id
    (fun _ _ => congrArg (s.slotCharge _ _ _) (sub_band.elim ..)) f

theorem LocalizationConditions.testT {C : DGCat} (f : F.obj Bands.ctx ⟶ C) :
    InvertsClasses ((s.slotAction b).denominators (Incidence.incidenceDenominators b)) f ↔
      InvertsClasses (s.denominators Bands.ctx) f :=
  h.chargeDenominators Bands (Incidence.s (b := b)) Incidence.inner (fun a _ => a) _
    d (fun j => ⟨Incidence.low b j, rfl⟩)
    (fun _ _ => congrArg (s.slotCharge _ _ _) (sub_band.elim ..)) f

theorem LocalizationConditions.testL {C : DGCat} (f : F.obj (Vertices b).ctx ⟶ C) :
    InvertsClasses ((s.vertexAction b).denominators (Incidence.vertexDenominators b)) f ↔
      InvertsClasses (s.denominators (Vertices b).ctx) f :=
  h.chargeDenominators (Vertices b) id (fun _ => true) Incidence.ofLocalSlot _
    d Function.surjective_id (fun _ _ => rfl) f

end VacuumCharge

namespace DiagramLocalization
variable {X : SplitDiagram (TermContext Color) DGCat}
    {s : VacuumCharge (signedColor X) bandContext} (p : DiagramLocalization X s.denominators)
    (h : s.LocalizationConditions) (d : OAI.CategoryTheory.BigradedDG.Morita.FractionCalculus) (b : Bool)
include h d

lemma locA :
    Localizes ((s.incidenceAction b).denominators (Incidence.incidenceDenominators b))
      (ho (p.localizeVertices.app (Incidences b).ctx)) :=
  (localizes_of_tests (fun _ => h.testA b d)).mpr (p.on_signedColor _)

lemma locT :
    Localizes ((s.slotAction b).denominators (Incidence.incidenceDenominators b))
      (ho (p.localizeVertices.app Bands.ctx)) :=
  (localizes_of_tests (fun _ => h.testT b d)).mpr (p.on_signedColor _)

lemma locL :
    Localizes ((s.vertexAction b).denominators (Incidence.vertexDenominators b))
      (ho (p.localizeVertices.app (Vertices b).ctx)) :=
  (localizes_of_tests (fun _ => h.testL b d)).mpr (p.on_signedColor _)

lemma locZ :
    Localizes (((s.vertexAction b).denominators (Incidence.vertexDenominators b)).image
        (assembleVertices X b))
      (ho (p.f.app (Ambient b).ctx)) := by
  refine (localizes_of_tests ?_).mpr (p.on_ambient b)
  intro C g
  rw [← invertsClasses_comp, ← invertsClasses_comp]
  exact h.testL b d _

end DiagramLocalization

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

namespace SlotAction

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence
open OAI.Geometry.ExoticSphere.Incidence (hi lo_lt Slot)

namespace GluingSquare

open VertexActions

variable {x : Inputs SignedColor} (b : Bool)

lemma bandWord_slotSide (f : x ⟶ (Incidences b).toInputs) (s : Slot) :
    ((f ≫ slotSide b).term s).bandWord 0 =
      ((f.term (Incidence.low b s)).bandWord 0) ++
        (if h : hi s ∈ SlotAction.live b then
          twist (mirror s) ((f.term (Incidence.high b s h)).bandWord 0) else []) := by
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub]
  simp only [slotSide, tensorCompatible, incidentPair,↓reduceIte]
  split <;> simp

lemma bandWord_bandsAttachBand (p : SlotAction.Incidence b) (f : x ⟶ Bands.toInputs.sum band)
    (s : Slot) :
    ((f ≫ attachBand _ p.s bandSlot p.inner).term s).bandWord 0 =
      if s = p.s then
        if p.inner = false then ((f.term (.inr ())).bandWord 0) ++ ((f.term (.inl s)).bandWord 0)
        else ((f.term (.inl s)).bandWord 0) ++ ((f.term (.inr ())).bandWord 0)
      else ((f.term (.inl s)).bandWord 0) := by
  rw [bandWord_comp_attachBand]
  simp only [and_true]

open Classical in
lemma bandWord_incidencesAttachBand (p : SlotAction.Incidence b)
    (f : x ⟶ (Incidences b).toInputs.sum band) (q : SlotAction.Incidence b) :
    ((f ≫ attachBand _ p bandSlot false).term q).bandWord 0 =
      if q = p then ((f.term (.inr ())).bandWord 0) ++ ((f.term (.inl q)).bandWord 0)
      else ((f.term (.inl q)).bandWord 0) := by
  rw [bandWord_comp_attachBand]
  simp only [and_true,↓reduceIte]

lemma slot_attachBand_aux (p : SlotAction.Incidence b) (f : x ⟶ (Incidences b).toInputs.sum band) :
    (f ≫ attachBand _ p bandSlot false) ≫ slotSide b =
    (f ≫ Inputs.sumMap (slotSide b) (VertexActions.step (bridge p.i p.s))) ≫
      attachBand _ p.s bandSlot p.inner := by
  apply Inputs.hom_ext
  intro s
  apply VertexOperation.ext
  · rw [VertexOperation.vertexInput_none _ rfl, VertexOperation.vertexInput_none _ rfl]
  funext d
  by_cases e : d = 0
  swap
  · rw [VertexOperation.out _ e, VertexOperation.out _ e]
  subst d
  rw [bandWord_slotSide, bandWord_bandsAttachBand]
  rw [← Inputs.term_comp_fst (f ≫ _), ← Inputs.term_comp_snd (f ≫ _), Category.assoc,
      Category.assoc,
    Inputs.sumMap_fst, Inputs.sumMap_snd, ← Category.assoc, ← Category.assoc]

  rw [bandWord_slotSide, bandWord_comp_send, ite_eq_left rfl, Inputs.term_comp_snd]
  simp only [bandWord_incidencesAttachBand b p f, Inputs.term_comp_fst]
  by_cases e : s = p.s
  swap
  · rw [ite_eq_right e]
    have hl : Incidence.low b s ≠ p := fun k => e (congrArg Incidence.s k)
    have hh (h) : Incidence.high b s h ≠ p := fun k => e (congrArg Incidence.s k)
    simp only [ite_eq_right hl, ite_eq_right (hh _)]
  rw [ite_eq_left e]
  rcases SlotAction.Incidence.ends b p with l|⟨h,g⟩
  · have l' : p = Incidence.low b s := by rw [e]; exact l
    rw [l', Incidence.inner_low, show bridge (Incidence.low b s).i _ = _ from bridge_low s]
    simp only [↓reduceIte, ite_eq_right (Incidence.low_ne_high b _ _).symm, twist_one,
        List.append_assoc]
  · have k : hi s ∈ SlotAction.live b := by rw [e]; exact h
    have g' : p = Incidence.high b s k := by subst s; exact g
    rw [g', Incidence.inner_high, show bridge (Incidence.high b s k).i _ = _ from bridge_high s]
    simp only [↓reduceIte, Bool.true_eq_false, dite_eq_left k, ite_eq_right
        (Incidence.low_ne_high b s k),
      twist_append, rev_mirror, List.append_assoc]

lemma slot_attachBand (p : SlotAction.Incidence b) :
    attachBand _ p bandSlot false ≫ slotSide b =
      Inputs.sumMap (slotSide b) (VertexActions.step (bridge p.i p.s)) ≫
        attachBand _ p.s bandSlot p.inner := by
  simpa only [Category.id_comp] using slot_attachBand_aux b p (𝟙 _)

end GluingSquare

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

namespace PolynomialAction

variable {P : Type} {A B : DGCat}
  (t : PolynomialAction P (UnderlyingDG A)) (u : PolynomialAction P (UnderlyingDG B))

def variableEnd (i : A.Obj) (p : P) : BasedEnd₀ A :=
  ⟨i, t.eval i (MvPolynomial.X p)⟩

theorem variableEnd_central (z : P → A.bundled.Center) (i : A.Obj) (p : P) :
    (central z : PolynomialAction P (UnderlyingDG A)).variableEnd i p = (z p).markedEnd i :=
  (BasedEnd₀.ext_mk ..).mpr (CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.unique (central_var ..))

theorem preservedBy_variableEnd (f : A ⟶ B) :
    t.PreservedBy u (CategoryTheory.BigradedDG.Morita.toQuasiFunctor f) ↔
      ∀ i p, (t.variableEnd i p).map f = u.variableEnd (f.obj i) p := by
  unfold variableEnd
  simp only [BasedEnd₀.map_mk, BasedEnd₀.ext_mk]
  constructor
  · intro h i p
    apply CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.unique
    have hh := h i (MvPolynomial.X p)
    rw [CategoryTheory.BigradedDG.Morita.toQuasiFunctor_cohomology] at hh
    rw [DGCat.mapEnd₀_cls]
    exact hh
  · intro h
    apply preservedBy_of_var
    intro i p
    rw [CategoryTheory.BigradedDG.Morita.toQuasiFunctor_cohomology]
    exact (DGCat.mapEnd₀_cls ..).symm.trans
      (congrArg CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.cls (h i p))

end PolynomialAction

namespace VacuumCharge
open GluingSquare VertexActions

variable {F : SplitDiagram (TermContext SignedColor) DGCat}
    (s : VacuumCharge F bandContext) (b : Bool)

lemma incidence_variableEnd (x) (p : SlotAction.Incidence b) :
    (s.incidenceAction b).variableEnd x p = s.transportCharge (Incidences b) (Incidences b)
      (total_attachBand _ p bandSlot false) x := by
  rw [incidenceAction, PolynomialAction.variableEnd_central, slotCharge_markedEnd]

lemma slot_variableEnd (x) (p : SlotAction.Incidence b) :
    (s.slotAction b).variableEnd x p = s.transportCharge Bands Bands
      (total_attachBand _ p.s bandSlot p.inner) x := by
  rw [slotAction, PolynomialAction.variableEnd_central, slotCharge_markedEnd]

lemma vertex_variableEnd (x) (p : SlotAction.Incidence b) :
    (s.vertexAction b).variableEnd x p = s.transportCharge (Vertices b) (Vertices b)
      (total_attachBand _ p.i p.localSlot true) x := by
  rw [vertexAction, PolynomialAction.variableEnd_central, slotCharge_markedEnd]

lemma transportCharge_slide (x y : ContextPresentation SignedColor)
    {f : x.toInputs ⟶ y.toInputs} {g : band ⟶ band}
    {u : x.toInputs.sum band ⟶ x.toInputs}
    {v : y.toInputs.sum band ⟶ y.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g)
    (hu : Inputs.Total u) (hv : Inputs.Total v)
    (stay : s.cell.map (F.totalMap bandContext bandContext hg) = s.cell)
    (sq : u ≫ f = Inputs.sumMap f g ≫ v)
    (i) :
    (s.transportCharge x x hu i).map (F.totalMap x y hf) =
      s.transportCharge y y hv ((F.totalMap x y hf).obj i) := by
  rw [transportCharge_post, ← s.transportCharge_sub s x y y hf hg hv stay]
  exact s.transportCharge_congr _ _ _ _ _ sq

theorem preserves_north (h : s.TurnInvariant) :
    (s.incidenceAction b).PreservedBy (s.slotAction b)
      (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (F.totalMap (Incidences b) Bands
          (total_slotSide b))) := by
  apply (PolynomialAction.preservedBy_variableEnd ..).mpr
  intro i p
  rw [incidence_variableEnd, slot_variableEnd]
  exact s.transportCharge_slide _ _ (total_slotSide b) (total_step _)
    _ _ (h _) (slot_attachBand b p) i

lemma delete_attachBand_left (x : ContextPresentation SignedColor) (i : x.ι) (d : (x.color i).slots)
    (r : Bool) :
    x.toInputs.right band ≫ attachBand _ i d r = insertIdentity (x.color i) d ≫ x.inlet i := by
  apply eq_send
  rw [bandWord_comp_attachBand, ite_eq_left (And.intro rfl rfl)]
  have v : (((x.toInputs.right band).term (.inr ())).bandWord 0) = [((), 1)] := rfl
  split <;> simp [v]

lemma incidence_variableEnd_vacuum (p : SlotAction.Incidence b) :
    (s.incidenceAction b).variableEnd (F.distinguishedObj _) p =
      s.cell.map (F.totalMap bandContext (Incidences b) ((Incidences b).total_inlet p)) := by
  rw [incidence_variableEnd, transportCharge_vacuum]
  apply congrArg (BasedEnd₀.map · s.cell)
  apply F.totalMap_congr
  rw [delete_attachBand_left, show insertIdentity _ _ = _ from step_one, Category.id_comp]

lemma slot_variableEnd_vacuum (p : SlotAction.Incidence b) :
    (s.slotAction b).variableEnd (F.distinguishedObj _) p =
      s.cell.map (F.totalMap bandContext Bands (Bands.total_inlet p.s)) := by
  rw [slot_variableEnd, transportCharge_vacuum]
  apply congrArg (BasedEnd₀.map · s.cell)
  apply F.totalMap_congr
  rw [delete_attachBand_left, show insertIdentity _ _ = _ from step_one, Category.id_comp]

lemma vertex_variableEnd_vacuum (p : SlotAction.Incidence b) :
    (s.vertexAction b).variableEnd (F.distinguishedObj _) p =
      ((s.incidenceAction b).variableEnd (F.distinguishedObj _) p).map
        (F.totalMap (Incidences b) (Vertices b) (total_vertexSide b)) := by
  rw [incidence_variableEnd_vacuum, ← BasedEnd₀.map_comp, F.totalMap_comp, vertex_variableEnd,
      transportCharge_vacuum]
  exact congrArg (BasedEnd₀.map · s.cell) (F.totalMap_congr _ _ _ _
    ((delete_attachBand_left (Vertices b) p.i p.localSlot true).trans (inlet_vertexSide p).symm))

end VacuumCharge

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

namespace SlotAction

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open GluingSquare VertexActions

lemma GluingSquare.graft_attachBand {b : Bool} (p : SlotAction.Incidence b) :
    Inputs.sumMap (𝟙 _) (step (bridge p.i p.s)) ≫ attachBand _ p.i p.localSlot true =
      graft p := by
  apply Inputs.hom_ext; intro i
  apply VertexOperation.ext
  · rw [vertexInput_comp_attachBand, Inputs.term_sumMap_inl, comp_id, Inputs.term_fst]
    rfl
  funext d
  rw [bandWord_comp_attachBand, Inputs.term_sumMap_inl, comp_id, Inputs.term_sumMap_inr,
    bandWord_comp_send, ite_eq_left rfl, Inputs.term_snd, Inputs.term_fst]
  simp only [Bool.true_eq_false, false_and,↓reduceIte]
  change (if i = p.i ∧ d = p.s then
      ([] ++ twist _ [(Sum.inr (), 1)]) else ([])) =
    (if i = p.i ∧ d = p.s then [(Sum.inr (), bridge p.i p.s)] else [])
  simp

namespace VacuumCharge

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

private lemma transportCharge_turn {F : SplitDiagram (TermContext SignedColor) DGCat}
    (s : VacuumCharge F bandContext) (steady : s.TurnInvariant)
    (x : ContextPresentation SignedColor)
    (t : Manifold.TorusGluing.TorusMatrix)
    {f g : x.toInputs.sum band ⟶ x.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g)
    (slide : Inputs.sumMap (𝟙 _) (step t) ≫ f = g)
    (i) :
    s.transportCharge x x hg i = s.transportCharge x x hf i := by
  refine Eq.trans (s.transportCharge_congr _ _ _ (((Inputs.Total.id _).sumMap (total_step t)).comp
        hf)
    _ slide.symm) ?_
  rw [s.transportCharge_sub s x x x (.id _) (total_step t) hf (steady t), F.totalMap_id]
  rfl

variable {X : SplitDiagram (TermContext Color) DGCat}
    (s : VacuumCharge (signedColor X) bandContext)
    {b : Bool}

lemma cameo (steady : s.TurnInvariant) (p : SlotAction.Incidence b) (x) :
    (s.liftCharge (Vertices b) x).map (X.totalMap (VerticesWithBand' b) (Ambient b)
        (total_insertBand p)) =
      ((s.vertexAction b).variableEnd x p).map (fromVertices X b) := by
  rw [vertex_variableEnd, ← s.transportCharge_turn steady _ _ _ (total_graft p)
      (graft_attachBand p)]
  rw [transportCharge, ← BasedEnd₀.map_comp, ← X.totalMap_recast GluingSquare.changeOfColors _ _
      (total_graft p), fromVertices, X.totalMap_comp]

end VacuumCharge

variable {J : Type*} [Category* J] [HasProjections J]
variable (P : SplitDiagram J DGCat)

theorem entry_left {w X Y Z : J} (e : IsEmpty (Slot w))
    (u : w ⟶ X) (d : Y ⟶ w) (k : Cuts d (𝟙 Y))
    {p : Z ⟶ X} {q : Z ⟶ Y}
    (c : Cuts p q)
    {j : Y ⟶ Z} (hj : Active j)
    (l : j ≫ p = d ≫ u)
    (r : j ≫ q = 𝟙 Y) :
    P.map hj ≫ P.split c = DGCat.leftPt (P.nullaryObject e u) _ := by
  have a := Active.of_isEmpty e (f := u)
  have i : (P.unit e).inv ≫ P.map a = DGCat.point (P.nullaryObject e u) :=
    DGCat.unit_ext rfl
  rw [P.natural k c hj a (.id _) l (by rw [r, id_comp]), P.map_id,
      tensorHom_id, DGCat.leftPt, ← i,
      ← P.cons k rfl e, assoc,
      tensorHom_id, ← comp_whiskerRight, Iso.hom_inv_id_assoc]

lemma VacuumCharge.liftCharge_entry {F : SplitDiagram (TermContext SignedColor) DGCat}
    (s : VacuumCharge F bandContext) (x : ContextPresentation SignedColor) (i)
    (j : F.obj bandContext.ctx ⟶ F.obj (x.sum bandContext).ctx)
    (l : j ≫ F.splitSum x bandContext = DGCat.leftPt i _)
    (point : (F.totalMap x (x.sum bandContext) (Inputs.total_left _ _)).obj i =
      j.obj (F.distinguishedObj bandContext.ctx)) :
    s.liftCharge x i = s.cell.map j := by
  refine BasedEnd₀.cancel (s.splitSum_ff x bandContext) point ?_
  rw [s.liftCharge_splitSum, ← BasedEnd₀.map_comp, l, BasedEnd₀.map_leftPt]

end SlotAction

end

end OAI.Geometry.ExoticSphere
