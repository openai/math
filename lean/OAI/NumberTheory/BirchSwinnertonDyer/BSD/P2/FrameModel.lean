module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import Mathlib.CategoryTheory.Abelian.Subcategory
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TermBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery

/-!
# Finite models

Given a field outputting sections V on some p, model its restriction to
any diagram of twists which all reach p by common chart bumps of width w.
When p is high this is possible for arbitrary finite diagrams.

This also lets us lift finite parts of realizations on demand: the model
only uses the input sections on p and is defined already over any additive
category containing those.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

section
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Category* J] {p : T → Prop} {r : RayData I W T} {t : J ⥤ T}

namespace RayData

structure Plan (r : RayData I W T) (p : T → Prop) (t : J ⥤ T) where
  w : Cut W
  high (j : J) (c : Chart I) : p (t.obj j + r.bump c w.val)

lemma exists_plan [IsOrderedAddMonoid W] [IsDirectedOrder W] [Finite J]
    (t : J ⥤ T) (hp : ∀ᶠ d in r.high, p d) : Nonempty (r.Plan p t) :=
  let ⟨w,hw⟩ := (eventually_all.mpr fun j => r.bump_eventually hp (t.obj j)).exists
  ⟨⟨w,hw⟩⟩

namespace Plan

variable (s : r.Plan p t) {B : Type*} [Category* B]

@[expose]
def tour : J ⥤ Chart I ⥤ Subtype p where
  obj j :=
    (show Monotone (fun c => (⟨_,s.high j c⟩ : Subtype p)) from
      fun _ _ h => add_le_add_right (r.bump_mono h s.w.2) (t.obj j)).functor
  map f := { app := fun c => homOfLE (add_le_add_left (t.map f).le (r.bump c s.w.val)) }

@[expose]
def patch (V : Subtype p ⥤ B) : J ⥤ Chart I ⥤ B :=
  s.tour ⋙ (Functor.whiskeringRight _ _ _).obj V

variable [LinearOrder I] [Preadditive B] [HasFiniteBiproducts B]

@[expose]
def model (V : Subtype p ⥤ B) : ChDiagram J B :=
  (globalComplex J I).obj (s.patch V)

lemma bounded (V : Subtype p ⥤ B) (j : J) : ((s.model V).obj j).StrictlyBounded :=
  (cech I).strictlyBounded_cochain _


def post {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (V : Subtype p ⥤ B) (F : B ⥤ D) [F.Additive] :
    s.model V ⋙ F.mapHomologicalComplex _ ≅ s.model (V ⋙ F) :=
  Functor.isoWhiskerLeft (s.patch V) ((cech I).cochainNatIso F)

end Plan
end RayData

variable {C : Type*} [Category* C] [Abelian C] {V : Subtype p ⥤ C} {R : ChDiagram T C}

namespace Outputs

lemma model_rel [LinearOrder I] (h : Outputs V R) (hr : r.Recovers R) (s : r.Plan p t) :
    DQRel (s.model V) (t ⋙ R) := by
  exact Recovery.model h hr t s.tour s.w rfl

variable {B : Type*} [Category* B] [Preadditive B] [HasFiniteBiproducts B]

variable (F : B ⥤ C) [F.Additive] {X : Subtype p ⥤ B} (h : Outputs (X ⋙ F) R)
variable (hr : r.Recovers R)
include h hr

lemma post_model_rel [LinearOrder I] (s : r.Plan p t) :
    DQRel (s.model X ⋙ F.mapHomologicalComplex _) (t ⋙ R) :=
  (DQRel.iso (s.post X F)).trans (h.model_rel hr s)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

lemma exists_model [Finite J] (t : J ⥤ T) (hp : ∀ᶠ d in r.high, p d) :
    ∃ M : ChDiagram J B, (∀ j, (M.obj j).StrictlyBounded) ∧
      DQRel (M ⋙ F.mapHomologicalComplex _) (t ⋙ R) :=
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let ⟨s⟩ := RayData.exists_plan t hp
  ⟨s.model X, s.bounded X, h.post_model_rel F hr s⟩

end Outputs


namespace RayData

abbrev SlotPlan (r : RayData I W T) (p : T → Prop) (ps : List (Cut T)) (d : T) :=
  r.Plan p ((slotFormal ps).shifts.obj d)

lemma exists_slotPlan [IsOrderedAddMonoid W] [IsDirectedOrder W]
    (hp : ∀ᶠ d in r.high, p d) (ps : List (Cut T)) (d : T) :
    Nonempty (r.SlotPlan p ps d) :=
  exists_plan _ hp

variable {B : Type*} [Category* B] [Preadditive B] [HasFiniteBiproducts B]
variable [LinearOrder I] {ps : List (Cut T)} {d : T} (s : r.SlotPlan p ps d)

@[expose]
def SlotPlan.eval (X : Subtype p ⥤ B) : CochainComplex B ℤ :=
  (slotFormal ps).cell.total (s.model X)

lemma SlotPlan.eval_bounded (X : Subtype p ⥤ B) : (s.eval X).StrictlyBounded :=
  (slotFormal ps).cell.strictlyBounded_total _ (s.bounded X)

end RayData

variable {B : Type*} [Category* B] [Preadditive B] [HasFiniteBiproducts B]

lemma Outputs.slot_rel [LinearOrder I] {ps : List (Cut T)} {d : T}
    (F : B ⥤ C) [F.Additive] {X : Subtype p ⥤ B} (h : Outputs (X ⋙ F) R)
    (hr : r.Recovers R) (s : r.SlotPlan p ps d) :
    QRel ((F.mapHomologicalComplex _).obj (s.eval X)) ((KSlot R ps).obj d) :=
  let c := (slotFormal ps).cell
  (QRel.iso (c.totalIso F _)).trans (c.qRel_total (h.post_model_rel F hr s))


variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable (Z : ObjectProperty C) [Z.IsClosedUnderIsomorphisms] [Z.IsClosedUnderKernels]
  [Z.IsClosedUnderCokernels] [Z.IsClosedUnderFiniteProducts]

theorem Outputs.property (h : Outputs V R) (hp : ∀ᶠ d in r.high, p d) (hr : r.Recovers R)
    (hz : ∀ a, Z (V.obj a)) (ps : List (Cut T)) (d : T) (n : ℤ) :
    Z (((KSlot R ps).obj d).homology n) := by
  have : Z.ContainsZero :=
    ⟨⟨_,terminalIsTerminal.isZero,Z.prop_limit _ (fun j => j.as.elim)⟩⟩
  let X := Z.lift V hz
  have h' : Outputs (X ⋙ Z.ι) R := h
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨s⟩ := RayData.exists_slotPlan hp ps d
  let e := (HomologicalComplex.mapHomologyIso (s.eval X) Z.ι n).symm ≪≫
    (h'.slot_rel Z.ι hr s).homologyIso n
  exact Z.prop_of_iso e ((s.eval X).homology n).property

end

variable {C : Type*} [Category* C] [Abelian C]
variable {B : Type*} [Category* B] [Preadditive B] [HasFiniteBiproducts B]

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}
variable [Finite I] [SeamSite S] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [Nonempty (Atlas P)]

theorem Calculates.exists_model (F : B ⥤ C) [F.Additive] {X : WideTwist P S hi ⥤ B}
    (h : Calculates (X ⋙ F) R)
    {J : Type*} [Category* J] [Finite J] (t : J ⥤ Twist I P S) :
    ∃ M : ChDiagram J B, (∀ j, (M.obj j).StrictlyBounded) ∧
      DQRel (M ⋙ F.mapHomologicalComplex _) (t ⋙ R) :=
  let A := Classical.arbitrary (Atlas P)
  h.toOutputs.exists_model F (h.cr.recovers A) t (A.wideWith_high hi)

variable (Z : ObjectProperty C) [Z.IsClosedUnderIsomorphisms] [Z.IsClosedUnderKernels]
  [Z.IsClosedUnderCokernels] [Z.IsClosedUnderFiniteProducts]

theorem Calculates.property (h : Calculates V R) (hz : ∀ a, Z (V.obj a))
    (ps : List (Cut (Twist I P S))) (d : Twist I P S) (n : ℤ) :
    Z (((KSlot R ps).obj d).homology n) :=
  let A := Classical.arbitrary (Atlas P)
  h.toOutputs.property Z (A.wideWith_high hi) (h.cr.recovers A) hz ps d n

theorem IsFrame.property (h : IsFrame lo hi G R)
    (hz : ∀ d, d.WideWith hi → Z ((R.obj d).homology 0))
    (ps : List (Cut (Twist I P S))) (d : Twist I P S) (n : ℤ) :
    Z (((KSlot R ps).obj d).homology n) :=
  h.calculates.property Z (fun a => hz _ a.2) ps d n

theorem IsFrame.cohom_property (h : IsFrame lo hi G R)
    (hz : ∀ d, d.WideWith hi → Z ((R.obj d).homology 0))
    (d : Twist I P S) (n : ℤ) :
    Z ((R.obj d).homology n) :=
  Z.prop_of_iso (HomologicalComplex.homologyMapIso ((KSlot.nil R).app d) n)
    (h.property Z hz [] d n)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
