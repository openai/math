import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.CategoryTheory.DG.RelativeResolution
import OAI.Geometry.ExoticSphere.Holonomy.ConnectedOperations
import OAI.Geometry.ExoticSphere.JetRealization.DiskDiagram

/-!
Positive models for the disk diagram and transport of the degree-zero scalar comparison along
equivalences.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
open Holonomy OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords

local notation "L" => (ReflectionContexts diskReflections)
local notation "Dpal" => (diskMatrixLabels L)

set_option genInjectivity false

/-- Prism invariance, all slots. -/
def InvertsReparametrizations (X : SplitDiagram L DGCat) : Prop :=
  ∀ x P (r : P ⟶ AtlasContexts.prism x.underlying),
    WeakEq (X.map (ReflectionContexts.includeDirectPart.map
        (AtlasContexts.reparametrize x r)).active)

/-- The frame change needed in realization. -/
structure ScalarDiagram where
  raw : SplitDiagram L DGCat
  scalarMap : (Dpal).scalarDiagram ⟶ raw

namespace ScalarDiagram
variable (p : ScalarDiagram)

def relabeled : SplitDiagram L DGCat :=
  p.raw.relabel ((SplitDiagram.objects L).map p.scalarMap)

def scalarInclusion : (Dpal).scalarDiagram ⟶ p.relabeled :=
  p.raw.relabelLift ((SplitDiagram.objects L).map p.scalarMap) p.scalarMap (𝟙 _)
    (Category.id_comp _)

end ScalarDiagram

structure FirstGenerator (A : DGCat) (w : PhasedWord → A.Obj) where
  unit (d) (u : A.bundled.cohomology (w Word.nil) (w Word.nil)) : Morita.Homogeneous d u → u ≠ 0 → d = 0
  generator : A.bundled.cohomology (w Word.nil) (w JetBounds.dualPair)
  generator_degree : Morita.Homogeneous (-1, 2) generator
  generator_ne_zero : generator ≠ 0
  factors (x) (u : A.bundled.cohomology (w Word.nil) (w x)) : Morita.Homogeneous (-1, 2) u →
    ∃ v, Morita.Homogeneous 0 v ∧ v ⋄ generator = u

structure PositiveModel (P : DiskOperations L) extends ScalarDiagram where
  segal : toScalarDiagram.relabeled.Segal
  invertsReparametrizations : InvertsReparametrizations toScalarDiagram.relabeled
  supported (x : L) : evenDiagonalCone.Supported (toScalarDiagram.relabeled.obj x)
  cohomologicallySupported (x : L) : Truncation.PositiveRegion.high.cone.CohomologicallySupported (toScalarDiagram.relabeled.obj x)
  one (x : L) (s t : (toScalarDiagram.relabeled.obj x).Obj) (d) (u : (toScalarDiagram.relabeled.obj x).bundled.cohomology s t) :
    Morita.Homogeneous d u → totalDegree d = 1 → u ≠ 0 → d.2 = 2
  zero (x : L) : Truncation.FullyFaithfulAtZero (toScalarDiagram.scalarInclusion.app x)
  firstGenerator : FirstGenerator (toScalarDiagram.relabeled.obj P.one) P.single
  scalarProjection : Truncation.zeroCohomologyDiagram.obj toScalarDiagram.relabeled ⟶ (Dpal).scalarDiagram
  scalarProjection_iso : IsIso scalarProjection
  scalarProjection_inclusion : scalarProjection ≫ toScalarDiagram.scalarInclusion = Truncation.ZeroCohomologyDiagram.inclusion (fun x => (supported x).lexNonnegative_of_evenDiagonal)

attribute [instance] PositiveModel.scalarProjection_iso

namespace PositiveModel
variable {P : DiskOperations L} (p : PositiveModel P)

lemma lowerSupported : Truncation.LowerSupported p.relabeled :=
  fun x => (p.cohomologicallySupported x).mono (fun _ h => h.imp id And.left)

lemma strictlySupported : Truncation.StrictlySupported p.relabeled :=
  fun x => (p.supported x).lexNonnegative_of_evenDiagonal

end PositiveModel

structure PositiveModelSpan {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
    {P : DiskOperations L} {Y : SplitDiagram L DGCat} (F : P.DiskDiagram D Y) where
  lowerSupported : Truncation.LowerSupported Y
  scalarProjection_we : WeakEq (F.scalarRealization.zeroComparison F.segal)
  positiveModel : PositiveModel P
  commonResolution : SplitDiagram L DGCat
  f : commonResolution ⟶ Y
  g : commonResolution ⟶ positiveModel.relabeled
  left : WeakEq f
  matchingTrivialFib : SplitDiagram.matchingTrivialFib L DGCat f
  right : WeakEq g
  square : Truncation.zeroCohomologyDiagram.map f ≫ F.scalarRealization.zeroComparison F.segal = Truncation.zeroCohomologyDiagram.map g ≫ positiveModel.scalarProjection

def PositiveReplacement : Prop :=
  ∀ {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
    {P : DiskOperations L} {Y : SplitDiagram L DGCat} (F : P.DiskDiagram D Y),
    InvertsReparametrizations Y → JetBounds.LowDiagonals D → Nonempty (PositiveModelSpan F)

end JetRealization

end

end OAI.Geometry.ExoticSphere

/-! Propagation across singleton transports and binary splits. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
open Holonomy OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords

local notation "L" => (ReflectionContexts diskReflections)
local notation "Dpal" => (diskMatrixLabels L)

namespace TransportEquivalence
universe v u

open Holonomy.ReflectionContexts

theorem iso_express {C : Type u} [Category.{v} C]
    (X : ActiveCat L ⥤ C) (st : AtlasContexts.Stable (includeDirectPart ⋙ X))
    {x y : ActiveCat L} (f : x ⟶ y) (e : Slot x.underlying ≃ Slot y.underlying)
    (w : ∀ i, slotMap f.underlying i = some (e i)) : IsIso (X.map f) := by
  obtain ⟨g, s, t⟩ := ReflectionContexts.routes_exist (ReflectionContexts.flip f.underlying) e.symm
  refine ⟨X.map g, ?_, ?_⟩
  · rw [← X.map_comp, ← X.map_id]
    apply ReflectionContexts.map_same X st
    · change (_ ^^ ReflectionContexts.flip g.underlying) = false
      rw [s]
      exact Bool.xor_self _
    · funext i
      simp only [ActiveCat.underlying_comp, ActiveCat.underlying_id, slotMap_id, slotMap_comp, w,
          Option.bind_some, t,
        Equiv.symm_apply_apply]
  · rw [← X.map_comp, ← X.map_id]
    apply ReflectionContexts.map_same X st
    · change (ReflectionContexts.flip g.underlying ^^ _) = false
      rw [s]
      exact Bool.xor_self _
    · funext i
      simp only [ActiveCat.underlying_comp, ActiveCat.underlying_id, slotMap_id, slotMap_comp, w,
          Option.bind_some, t,
        Equiv.apply_symm_apply]

variable {J : Type u} [Category.{v} J] [HasProjections J]

/-- Slot induction from nullary/singleton via binary splits. -/
@[elab_as_elim] theorem induction {motive : J → Prop} (x : J)
    (blank : ∀ x, IsEmpty (Slot x) → motive x)
    (one : ∀ x, Unique (Slot x) → motive x)
    (split : ∀ {x a b} {l : x ⟶ a} {r : x ⟶ b}, Cuts l r → motive a → motive b → motive x) :
    motive x := by
  induction n : arity x generalizing x with
  | zero => exact blank x (arity_eq_zero.mp n)
  | succ _ ih =>
    obtain ⟨s⟩ := not_isEmpty_iff.mp fun h =>
      Nat.succ_ne_zero _ (n.symm.trans (arity_eq_zero.mpr h))
    obtain ⟨a, l, p, sp⟩ := HasProjections.proj_exists x {s}
    obtain ⟨b, r, q, sq⟩ := HasProjections.proj_exists x (live l)ᶜ
    have sa : (live l).ncard = 1 := sp ▸ Set.ncard_singleton s
    refine split ⟨p, q, sq⟩ (one _ ?_) (ih b ?_)
    · have h := (HasProjections.proj_inert p).ncard_live.symm.trans sa
      obtain ⟨_, t⟩ := Nat.card_eq_one_iff_unique.mp h
      exact ⟨⟨t.some⟩, fun _ => Subsingleton.elim _ _⟩
    · have h := Set.ncard_add_ncard_compl (live l)
      rw [sa, ← sq, (HasProjections.proj_inert q).ncard_live] at h
      change Nat.card _ = _ at n
      omega

theorem we_via_one {X Y : SplitDiagram J DGCat}
    (hx : X.Segal) (hy : Y.Segal) (f : X ⟶ Y)
    (one : ∀ x, Unique (Slot x) → WeakEq (f.app x)) : WeakEq f := by
  intro x
  induction x using induction with
  | blank x h => exact (WeakEq.iso (Y.unit h).hom).left.mp (f.unit h ▸ WeakEq.iso _)
  | one x h => exact one x h
  | split c ha hb => exact (hy c).left.mp (f.split c ▸ (hx c).comp (ha.tensor hb))

end TransportEquivalence

namespace InvertsReparametrizations
variable {X Y : SplitDiagram L DGCat}

lemma express (t : InvertsReparametrizations X)
    {x y : L} {f : x ⟶ y} (h : Active f)
    (e : Slot x ≃ Slot y) (w : ∀ i, slotMap f i = some (e i)) :
    WeakEq (X.map h) := by
  refine @DGCat.dk_sat _ _ _ ?_
  exact TransportEquivalence.iso_express (X.activeCat ⋙ localizationFunctor DGCat)
    (fun _ _ _ => (t ..).isIso)
    (x := ⟨x⟩) (y := ⟨y⟩) ⟨f, h⟩ e w

lemma singleton (t : InvertsReparametrizations X) {x y : L} (hx : Unique (Slot x))
    (hy : Unique (Slot y))
    {f : x ⟶ y} (h : Active f) :
    WeakEq (X.map h) :=
  t.express h ⟨fun _ => default, fun _ => default,
      fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
    fun i => by
      obtain ⟨j, hj⟩ := h i
      exact hj.trans (congrArg some (Subsingleton.elim ..))

lemma iff {f : X ⟶ Y} (hf : WeakEq f) : InvertsReparametrizations X ↔ InvertsReparametrizations Y :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by
    rw [← (hf _).left, f.natural, (hf _).right]

lemma we {f : X ⟶ Y} (hx : InvertsReparametrizations X) (hy : InvertsReparametrizations Y)
    (sx : X.Segal) (sy : Y.Segal)
    {b : L} (hb : Unique (Slot b)) (wb : WeakEq (f.app b)) :
    WeakEq f := by
  refine TransportEquivalence.we_via_one sx sy f fun a ha => ?_
  obtain ⟨g, -⟩ := ReflectionContexts.routes_exist (x := ⟨a⟩) (y := ⟨b⟩) false (fun _ => hb.default)
  exact (hy.singleton ha hb g.active).left.mp
    (f.natural g.active ▸ (hx.singleton ha hb g.active).comp wb)

lemma zeroCohomology (h : InvertsReparametrizations X) (k : Truncation.LowerSupported X) :
    InvertsReparametrizations (Truncation.zeroCohomologyDiagram.obj X) :=
  fun _ _ _ => Truncation.ZeroCohomology.we (k.cohomologicallySupported _) (h ..)

end InvertsReparametrizations

namespace TransportEquivalence

lemma reparam_slot (x : ActiveCat (AtlasContexts diskAtlas)) (P)
    (r : P ⟶ AtlasContexts.prism x.underlying) (i) :
    slotMap (ReflectionContexts.includeDirectPart.map (AtlasContexts.reparametrize x r)).underlying
      i = some i :=
  (AtlasContexts.wire_eq_some_iff_hits (AtlasContexts.step x.underlying r) i i).mpr rfl

lemma reparam_sourceSlot (x : ActiveCat (AtlasContexts diskAtlas)) (P)
    (r : P ⟶ AtlasContexts.prism x.underlying) :
    (RepresentationTheory.Graded.SlotSystem.slots L).targetSlot
      (ReflectionContexts.includeDirectPart.map (AtlasContexts.reparametrize x r)).active = id := by
  funext i
  exact Option.some.inj (((RepresentationTheory.Graded.SlotSystem.slots L).loc_active ..).symm.trans
    (reparam_slot x P r i))

lemma invertsReparametrizations_scalarDiagram : InvertsReparametrizations (Dpal).scalarDiagram := by
  intro x P r
  have h := reparam_sourceSlot x P r
  have ff :=
    ((RepresentationTheory.Graded.unitSystemAction _ _).tensorCoefficients.map_full Dpal
        (ReflectionContexts.includeDirectPart.map (AtlasContexts.reparametrize x r)).active
    (h ▸ Function.injective_id) Function.bijective_id).ff
  refine ⟨ff, RepresentationTheory.Graded.ess_obj fun s => ⟨s, ?_⟩⟩
  refine (LabelledWord.tag_active (RepresentationTheory.Graded.SlotSystem.slots L)
      (ReflectionContexts.includeDirectPart.map (AtlasContexts.reparametrize x r)).active s).trans
    ?_
  exact h ▸ LabelledWord.push_id s

lemma scalarDiagram_segal : (Dpal).scalarDiagram.Segal :=
  (Dpal).scalarDiagram_segal (fun _ _ _ _ _ c => LabelledWord.tag_surjective _ _ c)

end TransportEquivalence
end JetRealization

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Truncation.SupportCone

attribute [local instance] DGCat.relativeDK
open Holonomy OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords

local notation "L" => (ReflectionContexts diskReflections)
local notation "Dpal" => (diskMatrixLabels L)

open Function

namespace TransportEquivalence

variable {A B : DGCat}

lemma gr_pre {U V : Cochain} {f : Morita.CohomologyMap U V} (h : Bijective f) {d} {v}
    (g : Morita.Homogeneous d v) :
    ∃ u, Morita.Homogeneous d u ∧ f u = v :=
  ⟨_, (f.inv h).graded g, f.apply_inv h v⟩

lemma map_ne_zero_iff {U V : Cochain} {f : Morita.CohomologyMap U V} (h : Bijective f)
    {u : Morita.Cohomology U} :
    f u ≠ 0 ↔ u ≠ 0 :=
  not_congr ⟨fun e => h.1 (e.trans (map_zero f.toLinearMap).symm),
      fun e => e ▸ map_zero f.toLinearMap⟩

lemma firstGenerator {f : A.marked ⟶ B.marked} (h : MarkedDG.QuasiFullyFaithful f)
    (s : PhasedWord → A.Obj) (t : PhasedWord → B.Obj) (st : ∀ x, f.obj (s x) = t x) :
    Nonempty (FirstGenerator A s) ↔ Nonempty (FirstGenerator B t) := by
  rw [← show f.obj ∘ s = t from funext st]
  constructor
  · rintro ⟨a⟩
    refine ⟨⟨?_, f.map a.generator, f.map.graded a.generator_degree,
          (map_ne_zero_iff (h ..)).mpr a.generator_ne_zero, ?_⟩⟩
    · intro d u hu
      obtain ⟨v, hv, rfl⟩ := gr_pre (h _ _) hu
      exact fun n => a.unit d v hv ((map_ne_zero_iff (h ..)).mp n)
    · intro x u hu
      obtain ⟨v, hv, rfl⟩ := gr_pre (h _ _) hu
      obtain ⟨w, hw, rfl⟩ := a.factors x v hv
      exact ⟨f.map w, f.map.graded hw, (f.map_mul ..).symm⟩
  · rintro ⟨a⟩
    obtain ⟨z, hz, e⟩ := gr_pre (h _ _) a.generator_degree
    refine ⟨⟨?_, z, hz, (map_ne_zero_iff (h ..)).mp (e ▸ a.generator_ne_zero), ?_⟩⟩
    · intro d u g n
      exact a.unit d (f.map u) (f.map.graded g) ((map_ne_zero_iff (h ..)).mpr n)
    · intro x u g
      obtain ⟨v, hv, w⟩ := a.factors x (f.map u) (f.map.graded g)
      obtain ⟨t, ht, rfl⟩ := gr_pre (h _ _) hv
      exact ⟨t, ht, (h ..).1 ((f.map_mul ..).trans (e ▸ w))⟩

lemma firstGenerator_strict {f : A ⟶ B} (h : WeakEq f)
    (s : PhasedWord → A.Obj) (t : PhasedWord → B.Obj) (st : ∀ x, f.obj (s x) = t x) :
    Nonempty (FirstGenerator A s) ↔ Nonempty (FirstGenerator B t) :=
  firstGenerator ((MarkedDG.qff_strict f).mpr h.1) s t st

def transferSupport : Truncation.SupportCone where
  contains d := Truncation.PositiveRegion.high.cone.contains d ∧ (totalDegree d = 1 → d.2 = 2)
  zero := ⟨Truncation.PositiveRegion.high.cone.zero, by decide⟩
  add := by
    intro i j h k
    refine ⟨Truncation.PositiveRegion.high.cone.add h.1 k.1, ?_⟩
    simp only [Truncation.PositiveRegion.cone, Truncation.PositiveRegion.high, evenDiagonalCone,
        totalDegree, Prod.fst_add, Prod.snd_add] at h k ⊢
    rcases h with ⟨e|h,_⟩
    · simpa [e] using k.2
    rcases k with ⟨e|k,_⟩
    · subst j
      simp
      omega
    omega

variable {p : Truncation.SupportCone}

lemma dense {I : Type} (m : I → A.Obj) (sur : ∀ a, ∃ i, A.bundled.Isomorphic (m i) a)
    (bounds : ∀ i j {d} {x : A.bundled.cohomology (m i) (m j)}, Morita.Homogeneous d x → x ≠ 0 →
        p.contains d) :
    p.CohomologicallySupported A := by
  intro a b d x g n
  obtain ⟨i, ⟨e⟩⟩ := sur a
  obtain ⟨j, ⟨f⟩⟩ := sur b
  change A.bundled.cohomology a b at x
  refine bounds i j (x := f.inv ⋄ (x ⋄ e.val)) ?_ ?_
  · change Morita.Homogeneous d x at g
    simpa using f.inv_degree.mul (g.mul e.degree)
  · intro h
    have k := congrArg (fun y => (f.val ⋄ y) ⋄ e.inv) h
    dsimp only at k
    rw [← Morita.cohomComp_assoc, f.inverse_laws.1, Morita.id_cohomComp, Morita.cohomComp_assoc,
        e.inverse_laws.1, Morita.cohomComp_id] at k
    apply n
    simpa using k

lemma forward {f : A ⟶ B} (w : WeakEq f) (h : p.CohomologicallySupported A) :
    p.CohomologicallySupported B := by
  refine dense f.obj w.2 ?_
  intro i j d x gx
  have bij := (MarkedDG.qff_strict _).mpr w.1 i j
  obtain ⟨y, gy, rfl⟩ := gr_pre bij gx
  exact fun n => h _ _ gy ((map_ne_zero_iff bij).mp n)

lemma lowerSupported {X : SplitDiagram L DGCat} (a : ∀ x, transferSupport.CohomologicallySupported
      (X.obj x)) :
    Truncation.LowerSupported X :=
  fun x => (a x).mono fun _ h => h.1.imp id And.left

lemma propagate {X : SplitDiagram L DGCat} {b : L} (t : InvertsReparametrizations X) (s : X.Segal)
    (u : Unique (Slot b)) (a : p.CohomologicallySupported (X.obj b)) (x : L) :
    p.CohomologicallySupported (X.obj x) := by
  induction x using induction with
  | blank x h =>
    have w := WeakEq.iso ((X.unit h).hom ≫ ((Dpal).scalarDiagram.unit h).inv)
    have hx : p.CohomologicallySupported ((Dpal).scalarCategory x) :=
      ((Dpal).concentrated x).cohomologicallySupported.mono fun _ (e : _ = 0) => e ▸ p.zero
    exact hx.back w.1
  | one x h =>
    obtain ⟨g, -⟩ :=
      ReflectionContexts.routes_exist (x := ⟨x⟩) (y := ⟨b⟩) false (fun _ => u.default)
    exact a.back (t.singleton h u g.active).1
  | split c hl hr =>
    exact (hl.tensor hr).back (s c).1

open scoped Classical in
lemma iso_of_label_eq {X : SplitDiagram L DGCat} {r : (Dpal).ScalarRealization X} {x : L}
    (c : ∀ s t : (X.obj x).Obj, r.FullyFaithful s t)
    {s t : (X.obj x).Obj} (e : r.label s = r.label t) :
    (X.obj x).bundled.Isomorphic s t := by
  have jam (i j : (Dpal).Label x) (h : i = j) :
      ∃ a ∈ (Dpal).scalarHom i j, ∃ b ∈ (Dpal).scalarHom j i,
        a * b = 1 ∧ b * a = 1 := by
    subst j
    have unit : (1 : Matrix _ _ ℂ) ∈ (Dpal).scalarHom i i :=
      (((Dpal).scalarCategory x).unit i).property
    exact ⟨1, unit, 1, unit, mul_one _, mul_one _⟩
  obtain ⟨a, ha, b, hb, ab, ba⟩ := jam _ _ e
  obtain ⟨u, gu, rfl⟩ := (c s t).range a ha
  obtain ⟨v, gv, rfl⟩ := (c t s).range b hb
  change (X.obj x).bundled.cohomology s t at u
  change (X.obj x).bundled.cohomology t s at v
  change Morita.Homogeneous 0 u at gu
  change Morita.Homogeneous 0 v at gv
  refine ⟨⟨u, gu, v, gv, sub_eq_zero.mp ((c t t).faithful _ ?_ ?_),
    sub_eq_zero.mp ((c s s).faithful _ ?_ ?_)⟩⟩
  · exact (gu.mul gv).sub ((X.obj x).bundled.underlying.one_degree _)
  · rw [map_sub, r.mul, r.unit, ab, sub_self]
  · exact (gv.mul gu).sub ((X.obj x).bundled.underlying.one_degree _)
  · rw [map_sub, r.mul, r.unit, ba, sub_self]

end TransportEquivalence

namespace DiskOperations.DiskDiagram

open TransportEquivalence
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b} {P : DiskOperations L}
    {Y : SplitDiagram L DGCat} (F : P.DiskDiagram D Y)

lemma firstGenerator_marks (d : JetBounds.LowDiagonals D) :
    Nonempty (FirstGenerator (Y.obj P.one) F.marks.atWord) :=
  (firstGenerator (B := (annularCategory D).underlying.toCategory) F.ff _ _ F.obj).mpr
    ⟨⟨d.unit, d.generator, d.generator_degree, d.generator_ne_zero, d.factors⟩⟩

private lemma distributeMatrix_bound (d : JetBounds.LowDiagonals D) (x y : PhasedWord)
    {i} {a : (annularCategory D).cohomology ((D.model .lifted).words.obj x)
        ((D.model .lifted).words.obj y)}
    (g : Morita.Homogeneous i a) (n : a ≠ 0) : transferSupport.contains i := by
  have h := (D.model .lifted).degrees x y i a g n
  have k := d.diagonalSupport x y i a g n
  refine ⟨?_, fun e => d.one x y i a g e n⟩
  by_cases z : i.2 = 0
  · exact .inl (Prod.ext (h.2.2 z) z)
  right
  simp only [Truncation.PositiveRegion.high, evenDiagonalCone]
  obtain ⟨⟨a, ha⟩, k⟩ := k
  refine ⟨by omega, by omega, by omega, k.1, fun e => congrArg Prod.snd (k.2 e)⟩

lemma mark_cycleQuotient : Surjective (fun x => F.scalarRealization.label (F.marks.atWord x)) := by
  have := P.slot
  intro s
  exact ⟨(show LabelledWord .lifted _ from s).w, (F.preservesLabels.single _).trans
      (LabelledWord.point_w (V := Slot _) s _)⟩

include F

lemma lowerSupport (t : InvertsReparametrizations Y) (d : JetBounds.LowDiagonals D) :
    ∀ x, transferSupport.CohomologicallySupported (Y.obj x) := by
  refine propagate t F.segal P.slot (dense F.marks.atWord ?_ ?_)
  · intro a
    obtain ⟨x, e⟩ := F.mark_cycleQuotient (F.scalarRealization.label a)
    exact ⟨x, iso_of_label_eq F.clear e⟩
  intro x y i u g n
  have a := @distributeMatrix_bound _ _ _ d x y i
  rw [← F.obj, ← F.obj] at a
  exact @a (F.K.map u) (F.K.map.graded g) ((map_ne_zero_iff (F.ff ..)).mpr n)

lemma scalarProjection_we (t : InvertsReparametrizations Y) (h : Truncation.LowerSupported Y) :
    WeakEq (F.scalarRealization.zeroComparison F.segal) := by
  refine InvertsReparametrizations.we (t.zeroCohomology h) invertsReparametrizations_scalarDiagram
    (Truncation.ZeroCohomologyDiagram.segal F.segal h.cohomologicallySupported) scalarDiagram_segal
    P.slot
    ⟨F.scalarRealization.zeroComparison_ff F.segal F.clear, RepresentationTheory.Graded.ess_obj fun s => ?_⟩
  obtain ⟨x, e⟩ := F.mark_cycleQuotient s
  exact ⟨_, e⟩

end DiskOperations.DiskDiagram
end JetRealization

end

end OAI.Geometry.ExoticSphere
