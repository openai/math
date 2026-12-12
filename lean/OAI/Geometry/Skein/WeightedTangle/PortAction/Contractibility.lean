import OAI.Geometry.Skein.WeightedTangle.PortAction.KanExtension
import OAI.Geometry.Skein.WeightedTangle.PortAction.SmallScales

/-!
Small-scale existence and interpolation give contractibility criteria for the categories of labeled
and simple realizations.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace ScaleFamily

lemma aspheric : Aspheric ScaleFamily :=
  let r : Scale := ⟨1/2, by constructor <;> norm_num⟩
  Aspheric.zigzag ((Zigzag.of_hom (back r)).symm.trans
    ((Zigzag.of_hom (forth r)).trans (Zigzag.of_hom (root r)).symm))

lemma ContractibleAtSmallScales.span {F : ScaleFamily ⥤ Type} (h : ContractibleAtSmallScales F) :
    Nonempty (KanExtension.Contraction F) := by
  have := scale_filter
  obtain ⟨r, ⟨b⟩⟩ := h.eventually_nonempty.exists
  obtain ⟨t⟩ := h.scaleContraction r b
  let f : F ⟶ interpolationFunctor r ⋙ F := {
    app v := ↾(t.lift v)
    naturality _ _ g := by ext x; exact (t.natural g x).symm
  }
  exact ⟨⟨_, b, _, _, back r, forth r, root r, f, t.zero, t.one⟩⟩

end ScaleFamily

namespace SmallScaleModel

variable {K : ChamberFamily.{0}} (D : SmallScaleModel K) {H : Topology.Prismᵒᵖ} {v : ScaleFamily}
  {n : ℕ}

open ScaleFamily OAI.CategoryTheory.DG.SubstitutionSystem

abbrev EdgeSequence {C : Type} [SubstitutionSystem.{0} C] := EdgeString (ActiveCat (TermContext C))

section
variable {C : Type} [SubstitutionSystem.{0} C]

abbrev familyOfChoices (f : C → ScaleFamily ⥤ Type)
    (g : ∀ {x : TermContext C} {c}, Term x c → ScaleFamily ⥤ Type) (y : @EdgeSequence C _ n) :=
  productFamily (tuple fun i => tuple fun a => f ((y.obj i).underlying.color a))
    (tuple fun i => tuple fun a => g ((y.edge i).underlying.term a))

lemma contractible_familyOfChoices {f : C → ScaleFamily ⥤ Type}
    {g : ∀ {x : TermContext C} {c}, Term x c → ScaleFamily ⥤ Type}
    (h : ∀ c, ContractibleAtSmallScales (f c)) (k : ∀ {x : TermContext C} {c} (t : Term x c),
        ContractibleAtSmallScales (g t))
    (y : @EdgeSequence C _ n) : ContractibleAtSmallScales (familyOfChoices f g y) :=
  (contractibleAtSmallScales_tuple _ (fun _ => contractibleAtSmallScales_tuple _
        (fun _ => h _))).productFamily
    (contractibleAtSmallScales_tuple _ fun _ => contractibleAtSmallScales_tuple _ (fun _ => k _))

end

section
variable {X Y : Type} {p : X → Y} {A : Y → Type}

lemma total_bij (g : ∀ y, A y → {x // p x = y})
    (f : ∀ x, A (p x))
    (h : ∀ x, (g _ (f x)).1 = x)
    (k : ∀ y u, HEq (f (g y u).1) u)
    (y : Y) :
    Bijective (g y) := by
  constructor
  · intro u v e
    exact eq_of_heq ((k y u).symm.trans (by rw [e]; exact k y v))
  · rintro ⟨x, rfl⟩
    exact ⟨_, Subtype.ext (h x)⟩

end

abbrev admissibilityFamily (c : ExtendedSitePresheaf K H) :=
  predicateFamily _ (D.admissibleAt_map c)

section

abbrev sent (x : @EdgeSequence (D.AdmissibleColor (H, v)) _ n) :=
  x.apply (substEnv D.forgetCondition |>.fiberMap (H, v))

variable (y : @EdgeSequence (ExtendedSitePresheaf K H) _ n)

abbrev scaledOperation := familyOfChoices D.admissibilityFamily D.realizationsOf y

abbrev realizations := KanExtension.fiberAt (substEnv D.forgetCondition) H y

def wrap (b : (D.scaledOperation y).obj v) : @EdgeSequence (D.AdmissibleColor (H, v)) _ n where
  obj i := ⟨(y.obj i).underlying.len, fun a =>
    ⟨(y.obj i).underlying.color a, (b.1 i a).down⟩⟩
  edge i :=
    ⟨⟨fun a => ⟨(y.edge i).underlying.term a, (b.2 i a).val, (b.2 i a).prop.2.2⟩,
      (y.edge i).underlying.apart⟩,
      (TermContext.active_iff _).mpr ((TermContext.active_iff _).mp (y.edge i).active)⟩

def liftLabels (x : @EdgeSequence (D.AdmissibleColor (H, v)) _ n) :
    (D.scaledOperation (D.sent x)).obj v :=
  ⟨fun i a => ⟨((x.obj i).underlying.color a).admissible⟩,
    fun i a => ⟨LiftedOperation.bareOperation ((x.edge i).underlying.term a),
      fun _ => ((x.obj i.castSucc).underlying.color _).admissible,
      ((x.obj i.succ).underlying.color a).admissible, LiftedOperation.ok ((x.edge i).underlying.term a)⟩⟩

lemma realizations_contractible (h : D.SmallScaleExistence) :
    ContractibleAtSmallScales (D.realizations y) := by
  have g : ContractibleAtSmallScales (D.scaledOperation y) :=
    contractible_familyOfChoices (fun c => (h.able c).predicateFamily _) (fun t => h.operations t) y
  refine g.of_bijective (fun _ b => ⟨D.wrap y b, rfl⟩) (fun v => ?_) (fun _ _ => rfl)
  exact total_bij (p := D.sent) (fun z b => ⟨D.wrap z b, rfl⟩)
    (D.liftLabels (v := v)) (fun _ => rfl) (fun _ _ => HEq.rfl) y

end

namespace Simple

abbrev sent (x : @EdgeSequence (D.AdmissibleSite (H, v)) _ n) :=
  x.apply (substEnv D.forgetSiteCondition |>.fiberMap (H, v))

variable (y : @EdgeSequence (IndexedSitePresheaf K H) _ n)

abbrev scaledOperation := familyOfChoices (fun c => D.admissibilityFamily c.extendedSite)
  (fun t => predicateFamily _ (D.fits t)) y

abbrev admitted := KanExtension.fiberAt (substEnv D.forgetSiteCondition) H y

def wrap (b : (Simple.scaledOperation D y).obj v) :
    @EdgeSequence (D.AdmissibleSite (H, v)) _ n where
  obj i := ⟨(y.obj i).underlying.len, fun a =>
    ⟨(y.obj i).underlying.color a, (b.1 i a).down⟩⟩
  edge i :=
    ⟨⟨fun a => ⟨(y.edge i).underlying.term a, (b.2 i a).down.2.2⟩,
      (y.edge i).underlying.apart⟩,
      (TermContext.active_iff _).mpr ((TermContext.active_iff _).mp (y.edge i).active)⟩

def liftLabels (x : @EdgeSequence (D.AdmissibleSite (H, v)) _ n) :
    (Simple.scaledOperation D (Simple.sent D x)).obj v :=
  ⟨fun i a => ⟨((x.obj i).underlying.color a).admissible⟩,
    fun i a => ⟨fun _ => ((x.obj i.castSucc).underlying.color _).admissible,
      ((x.obj i.succ).underlying.color a).admissible, ((x.edge i).underlying.term a).property⟩⟩

lemma contractible (h : D.SmallScaleExistence) : ContractibleAtSmallScales (admitted D y) := by
  have g : ContractibleAtSmallScales (Simple.scaledOperation D y) :=
    contractible_familyOfChoices (fun c => (h.able c.extendedSite).predicateFamily _) (fun t => (h.plain t).predicateFamily _) y
  refine g.of_bijective (fun _ b => ⟨Simple.wrap D y b, rfl⟩) (fun v => ?_) (fun _ _ => rfl)
  exact total_bij (p := Simple.sent D) (fun z b => ⟨Simple.wrap D z b, rfl⟩)
    (Simple.liftLabels D (v := v)) (fun _ => rfl) (fun _ _ => HEq.rfl) y

end Simple

variable {D}

lemma SmallScaleExistence.admissibleColors_aspherical (h : D.SmallScaleExistence) :
    FiberwiseAspherical D.forgetCondition :=
  ⟨ScaleFamily.aspheric, fun _ {_} y => (realizations_contractible D y h).span⟩

lemma SmallScaleExistence.admissibleSites_aspherical (h : D.SmallScaleExistence) :
    FiberwiseAspherical D.forgetSiteCondition :=
  ⟨ScaleFamily.aspheric, fun _ {_} y => (Simple.contractible D y h).span⟩

end SmallScaleModel

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
