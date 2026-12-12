import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.CategoryTheory.DG.Height
import OAI.CategoryTheory.StrictBar.ReducedSubdiagram

/-!
For nonpositive morphism complexes with cohomology in degree zero, projection to cohomology gives a
trivial cover.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

variable {A B C D E F : DG.DGCat}

def Factors (p : A ⟶ B) (q : A ⟶ C) : Prop := ∃ f, p ≫ f = q

namespace Factors

variable {p : A ⟶ B} {q : A ⟶ C} {r : A ⟶ D}

lemma factor (f : B ⟶ C) (e : p ≫ f = q) : Factors p q := ⟨f, e⟩

lemma self (p : A ⟶ B) : Factors p p := factor _ (comp_id p)

lemma iso (p : A ⟶ B) [IsIso p] (q : A ⟶ C) : Factors p q :=
  factor _ (IsIso.hom_inv_id_assoc p q)

lemma post (h : Factors p q) (f : C ⟶ D) : Factors p (q ≫ f) := by
  obtain ⟨g, rfl⟩ := h
  exact factor _ (assoc _ _ _).symm

lemma trans (h : Factors p q) (k : Factors q r) : Factors p r := by
  obtain ⟨_, rfl⟩ := k
  exact h.post _

lemma pre (h : Factors p q) (f : D ⟶ A) : Factors (f ≫ p) (f ≫ q) := by
  obtain ⟨_, rfl⟩ := h
  exact factor _ (assoc ..)

lemma tensor (h : Factors p q) {s : D ⟶ E} {t : D ⟶ F} (k : Factors s t) :
    Factors (p ⊗ₘ s) (q ⊗ₘ t) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  exact factor _ (tensorHom_comp_tensorHom ..)

lemma post_iso (f : C ⟶ D) [IsIso f] : Factors p (q ≫ f) ↔ Factors p q := by
  refine ⟨fun h => ?_, fun h => h.post f⟩
  simpa using h.post (inv f)

lemma iso_right [Epi p] (f : B ⟶ C) [Epi (p ≫ f)] (h : Factors (p ≫ f) p) :
    IsIso f := by
  obtain ⟨g, e⟩ := h
  exact ⟨g, by rw [← cancel_epi p, ← assoc, e, comp_id],
    by rw [← cancel_epi (p ≫ f), ← assoc, e, comp_id]⟩

end Factors

/-- Thin preserving precisely the object set. -/
structure TrivialCover (f : A ⟶ B) : Prop where
  obj : Function.Bijective f.obj
  fiberTrivialFib : FiberTrivialFib f

lemma comp_trivialFib_chain {X Y Z : Cochain} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : trivialFib Cochain f) : trivialFib Cochain (f ≫ g) ↔ trivialFib Cochain g := by
  rw [Chains.trivialFib_iff, Chains.trivialFib_iff]
  obtain ⟨e, w⟩ := (Chains.trivialFib_iff _).mp h
  rw [w.right]
  exact and_congr_left fun _ =>
    ⟨fun _ => epi_of_epi f g, fun _ => inferInstance⟩

lemma tensor_trivialFib_chain {X Y Z W : Cochain} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : trivialFib Cochain f) (k : trivialFib Cochain g) : trivialFib Cochain (f ⊗ₘ g) := by
  obtain ⟨e, w⟩ := (Chains.trivialFib_iff _).mp h
  obtain ⟨d, u⟩ := (Chains.trivialFib_iff _).mp k
  refine (Chains.trivialFib_iff _).mpr ⟨?_, Tensor.quasi _ _ w u⟩
  rw [tensorHom_def]
  exact inferInstanceAs (Epi ((tensorRight Z).map f ≫ (tensorLeft Y).map g))

namespace TrivialCover

variable {f : A ⟶ B} {g : B ⟶ C}

lemma epi (h : TrivialCover f) : Epi f where
  left_cancellation := by
    intro X a b e
    have ho y : a.obj y = b.obj y := by
      obtain ⟨x, rfl⟩ := h.obj.2 y
      exact obj_congr e x
    apply hom_ext ho
    intro y z
    obtain ⟨u, rfl⟩ := h.obj.2 y
    obtain ⟨v, rfl⟩ := h.obj.2 z
    have := ((Chains.trivialFib_iff _).mp (h.fiberTrivialFib (a := u) (b := v) rfl rfl)).1
    rw [← cancel_epi (on f rfl rfl), on_comp, on_comp]
    exact on_congr e ..

lemma post (h : TrivialCover f) : TrivialCover (f ≫ g) ↔ TrivialCover g := by
  constructor
  · rintro ⟨o, s⟩
    constructor
    · exact (Function.Bijective.of_comp_iff _ h.obj).mp o
    · intro a b x y p q
      obtain ⟨u, rfl⟩ := h.obj.2 a
      obtain ⟨v, rfl⟩ := h.obj.2 b
      rw [← comp_trivialFib_chain (h.fiberTrivialFib rfl rfl), on_comp]
      exact s _ _
  · rintro ⟨o, s⟩
    refine ⟨o.comp h.obj, ?_⟩
    intro a b x y p q
    rw [← on_comp f g rfl rfl p q, comp_trivialFib_chain (h.fiberTrivialFib _ _)]
    exact s p q

lemma comp (h : TrivialCover f) (k : TrivialCover g) : TrivialCover (f ≫ g) := h.post.mpr k

lemma iso (f : A ⟶ B) [IsIso f] : TrivialCover f :=
  ⟨obj_bijective f, by
    intro a b x y p q
    exact (Chains.trivialFib_iff _).mpr ⟨inferInstance, WeakEq.iso _⟩⟩

lemma tensor (h : TrivialCover f) {q : C ⟶ D} (k : TrivialCover q) : TrivialCover (f ⊗ₘ q) := by
  refine ⟨(Equiv.prodCongr (Equiv.ofBijective _ h.obj)
    (Equiv.ofBijective _ k.obj)).bijective, ?_⟩
  rintro ⟨a, x⟩ ⟨b, y⟩ _ _ rfl rfl
  rw [on_tensor f q (a := a) (b := b) (a' := x) (b' := y) rfl rfl rfl rfl]
  exact tensor_trivialFib_chain (h.fiberTrivialFib _ _) (k.fiberTrivialFib _ _)

end TrivialCover

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

variable {X Y : Cochain}

lemma ConcentratedCohomology.tensor (h : ConcentratedCohomology X) (k : ConcentratedCohomology Y) :
    ConcentratedCohomology (X ⊗ Y) := by
  intro g hg z hz
  refine Morita.Kunneth.fixedDegree_induction (· = 0) rfl (by rintro _ _ _ _ rfl rfl; rw [add_zero]) ?_ z hz
  rintro d e x y hx hy rfl
  by_cases q : d.1 = 0
  · rw [k e (by simpa [q] using hg) y hy, map_zero]
  · rw [h d q x hx, map_zero]
    rfl

/-- Discrete for the h grading. -/
structure ConcentratedComplex (X : Cochain) : Prop where
  concentratedCohomology : ConcentratedCohomology X
  zeroDiff (x : X) : X.d x = 0

namespace ConcentratedComplex

lemma ext_cl (h : ConcentratedComplex X) {x y : X} {c : X.d x = 0} {d : X.d y = 0}
    (e : X.cl x c = X.cl y d) : x = y := by
  obtain ⟨z, t⟩ := (X.cl_eq c d).mp e
  rw [h.zeroDiff] at t
  exact sub_eq_zero.mp t.symm

lemma support (h : ConcentratedComplex X) (d : Degree) (hd : d.1 ≠ 0) (x : X) (hx : x ∈ X.G d) :
    x = 0 :=
  h.ext_cl ((h.concentratedCohomology d hd (X.cl x (h.zeroDiff x)) (X.cl_G _ hx)).trans
    (X.cl_zero (h.zeroDiff 0)).symm)

lemma nonpositive (h : ConcentratedComplex X) : Nonpositive X :=
  fun d hd => h.support d hd.ne'

lemma iso_pull (h : ConcentratedComplex Y) (f : X ⟶ Y) [IsIso f] : ConcentratedComplex X where
  concentratedCohomology := h.concentratedCohomology.pull f (WeakEq.iso f)
  zeroDiff x := (chain_iso_bijective f).1 ((f.comm x).trans ((h.zeroDiff _).trans (map_zero _).symm))

lemma iso_of_trivialFib (h : ConcentratedComplex X) (f : X ⟶ Y)
    (t : trivialFib Cochain f) : IsIso f := by
  obtain ⟨hp, w⟩ := (Chains.trivialFib_iff _).mp t
  refine (Chains.iso_iff _).mpr ⟨?_, (Chains.epi_iff _).mp hp⟩
  intro x y e
  apply h.ext_cl (c := h.zeroDiff x) (d := h.zeroDiff y)
  apply ((quasi_iff_total _).mp w).1
  rw [mapH_cl, mapH_cl]
  exact Y.cl_congr e

lemma unit : ConcentratedComplex (𝟙_ Cochain) where
  concentratedCohomology := by
    intro d hd x hx
    let S := 𝟙_ Cochain
    obtain ⟨y, hy, c, rfl⟩ := S.surj_G hx
    have e : y = 0 :=
      (S.cx.mem_component.mp hy).symm.trans (S.cx.proj_eq_zero_of_ne
        (fun h => hd (congrArg Prod.fst h))
        (DGCat.TensorUnit.mem_degree_zero _))
    subst y
    exact S.cl_zero c
  zeroDiff _ := rfl

lemma tensor (h : ConcentratedComplex X) (k : ConcentratedComplex Y) :
    ConcentratedComplex (X ⊗ Y) where
  concentratedCohomology := h.concentratedCohomology.tensor k.concentratedCohomology
  zeroDiff z := by
    induction z using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y => erw [Pairing.deriv (product X Y)]; simp [h.zeroDiff,k.zeroDiff]

end ConcentratedComplex

def ConcentratedCat (A : DG.DGCat) : Prop := ∀ a b, ConcentratedComplex (A.homComplex a b)

structure NonpositiveResolution (A : DG.DGCat) : Prop where
  nonpositive (a b : A.Obj) : Nonpositive (A.homComplex a b)
  concentratedCohomology (a b : A.Obj) : ConcentratedCohomology (A.homComplex a b)

namespace ConcentratedCat

variable {A B : DG.DGCat}

lemma nonpositiveResolution (h : ConcentratedCat A) : NonpositiveResolution A :=
  ⟨fun a b => (h a b).nonpositive, fun a b => (h a b).concentratedCohomology⟩

lemma pull (h : ConcentratedCat B) (f : A ⟶ B) [IsIso f] : ConcentratedCat A :=
  fun a b => (h _ _).iso_pull (on f (a := a) (b := b) rfl rfl)

lemma unit : ConcentratedCat (𝟙_ DG.DGCat) := fun _ _ => ConcentratedComplex.unit

lemma tensor (h : ConcentratedCat A) (k : ConcentratedCat B) : ConcentratedCat (A ⊗ B) :=
  fun _ _ => (h _ _).tensor (k _ _)

lemma iso (h : ConcentratedCat A) {f : A ⟶ B} (w : TrivialCover f) : IsIso f :=
  iso_of _ w.obj fun p q => (h _ _).iso_of_trivialFib _ (w.fiberTrivialFib p q)

lemma opp (h : ConcentratedCat A) : ConcentratedCat (DGCat.opp.obj A) := fun _ _ => h _ _

end ConcentratedCat

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

namespace NonpositiveResolution

variable {A B : DG.DGCat}

abbrev cohomologyCat (A : DG.DGCat) : DGCat :=
  (Morita.IndexedCategory.ofCategory A).cohomologyCategory.toCategory

private abbrev vertical : Height := ⟨Prod.fst, fun _ _ => rfl, rfl⟩

private def cohomologyModel (f : A ⟶ B) : cohomologyCat A ⟶ cohomologyCat B where
  obj := f.obj
  map x y := mapH (f.map x y)
  map_comp := by
    intro a b c x y
    obtain ⟨_, _, rfl⟩ := (A.homComplex b c).surj x
    obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj y
    exact Cochain.cl_congr _ (f.map_comp _ _)
  map_unit a := Cochain.cl_congr _ (f.map_unit a)

variable (h : NonpositiveResolution A)

def projection : A ⟶ cohomologyCat A where
  obj a := a
  map _ _ := (Morita.CohomologyMap.id _).liftToCohomology
  map_unit a := (Morita.CohomologyMap.id _).liftToCohomology_on (A.unit_closed a)
  map_comp := Height.liftToCohomology_pair (h := vertical) (h.nonpositive _ _) (h.nonpositive _ _)
    (fun _ p => h.concentratedCohomology _ _ _ p.ne) _ _ (Morita.CohomologyMap.id _) (Morita.CohomologyMap.id _) (Morita.CohomologyMap.id _)
      (fun _ _ => rfl)

lemma projects : TrivialCover h.projection := by
  refine ⟨Function.bijective_id, ?_⟩
  rintro a b _ _ rfl rfl
  let X := A.homComplex a b
  let f := Morita.CohomologyMap.id X
  change trivialFib Cochain f.liftToCohomology
  rw [Chains.trivialFib_iff, Chains.epi_iff]
  constructor
  · intro z
    obtain ⟨x, c, rfl⟩ := X.surj z
    exact ⟨_, f.liftToCohomology_on c⟩
  · apply (quasi_iff_total _).mpr
    change Function.Bijective (Morita.CohomologyMap.ofMap f.liftToCohomology)
    rw [funext f.liftToCohomology_cohomology]
    exact Morita.CohomologyMap.iteratedCohomology_bijective _

include h in
lemma cohomologyModel_concentratedCat : ConcentratedCat (cohomologyCat A) := by
  intro a b
  let X := A.homComplex a b
  change ConcentratedComplex X.coh
  refine ⟨?_, fun _ => rfl⟩
  intro d hd x hx
  obtain ⟨y, hy, c, rfl⟩ := X.coh.surj_G hx
  obtain rfl := h.concentratedCohomology a b d hd y hy
  exact X.coh.cl_zero c

private lemma natural (k : NonpositiveResolution B) (f : A ⟶ B) :
    h.projection ≫ cohomologyModel f = f ≫ k.projection := by
  refine DGCat.DGFunctor.ext' rfl fun a b => heq_of_eq <| CochainMap.eq_of_apply_eq fun x => ?_
  induction x using (A.homComplex a b).cx.toGrading.induction with
  | A _ _ u v => erw [CochainMap.map_add,u,v,CochainMap.map_add]; rfl
  | H d x hx =>
    by_cases e : d.1 = 0
    · have c := Height.NonpositiveSupport.top (h := vertical) (h.nonpositive a b) hx e.ge
      change mapH (f.map a b) ((Morita.CohomologyMap.id _).liftToCohomology x) =
        (Morita.CohomologyMap.id _).liftToCohomology (f.map a b x)
      rw [Morita.CohomologyMap.liftToCohomology_on _ c, Morita.CohomologyMap.liftToCohomology_on _
          (map_closed _ c)]
      rfl
    · exact (k.concentratedCohomology _ _ d e _
          (((h.projection ≫ cohomologyModel f).map a b).preservesDegree hx)).trans
        (k.concentratedCohomology _ _ d e _ (((f ≫ k.projection).map a b).preservesDegree hx)).symm

lemma factors_projection (k : ConcentratedCat B) (f : A ⟶ B) : Factors h.projection f := by
  have := k.iso k.nonpositiveResolution.projects
  exact (Factors.post_iso k.nonpositiveResolution.projection).mp ⟨_,
      h.natural k.nonpositiveResolution f⟩

include h in
lemma factors {D : DG.DGCat} {q : A ⟶ B} (w : TrivialCover q) (k : ConcentratedCat B)
    (l : ConcentratedCat D) (f : A ⟶ D) :
    Factors q f := by
  obtain ⟨g, rfl⟩ := h.factors_projection k q
  have := h.cohomologyModel_concentratedCat.iso (h.projects.post.mp w)
  exact Factors.trans (r := f) (q := h.projection) ⟨inv g, by simp⟩ (h.factors_projection l f)

end NonpositiveResolution

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat

section
omit [∀ i, StrandGrammar (C i)] [StrandGrammar.FunctorialWiring C]

abbrev slotProjection (x : TotalContext C) (i : Slot x) : x ⟶ singleColor (x.fiber.color i) :=
  (fiberIncl C _).map (x.fiber.pick (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim ..))

lemma slotProjection_projects (x : TotalContext C) (i : Slot x) : Projects (slotProjection x i) :=
  (Grothendieck.strictOnSlots_fiberInclusion _ _).proj (TermContext.projects_pick (fun _ => i)
    (fun {_ _} e => (e.ne (Subsingleton.elim ..)).elim))

lemma strand_arity {i : I} (c : C i) : arity (singleColor c) = 1 :=
  Nat.card_fin 1

end

namespace ReducedDiagram

variable {R : SplitDiagram (TotalContext C) DG.DGCat} {x y z : TotalContext C}

lemma trivialCover (h : ReducedDiagram R) {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) (d : StrandsOnly z) :
    TrivialCover (R.split c) :=
  ⟨h.siteGenerated.strands_split c d, h.split c⟩

lemma strand_concentratedCohomology (h : ReducedDiagram R) {i : I} (c : C i) (d : shape c = strand)
    (a b : (R.obj (singleColor c)).Obj) : ConcentratedCohomology ((R.obj _).homComplex a b) := by
  let := (h.siteGenerated.strands_unique (strandsOnly_singleton d)).some
  obtain rfl : a = strandUnitObject R c d := Subsingleton.elim ..
  obtain rfl : b = strandUnitObject R c d := Subsingleton.elim ..
  exact h.concentratedStrands c d

lemma nonpositiveResolution (h : ReducedDiagram R) (d : StrandsOnly x) :
    NonpositiveResolution (R.obj x) := by
  induction en : arity x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases isEmpty_or_nonempty (Slot x) with
    | inl e => exact (ConcentratedCat.unit.pull (R.unit e).hom).nonpositiveResolution
    | inr w =>
      obtain ⟨i⟩ := w
      obtain ⟨y, q, c⟩ := complement (slotProjection_projects x i)
      have v : arity y < n := by rw [← en,← c.arity,strand_arity]; omega
      have k := ih _ v (d.proj c.snd) rfl
      refine ⟨h.nonpositiveStrands _ d, fun a b => ConcentratedCohomology.pull ?_ _
          ((h.split c).ff a b)⟩
      exact (h.strand_concentratedCohomology _ (d i) _ _).tensor (k.concentratedCohomology _ _)

end ReducedDiagram

end

end OAI.CategoryTheory.StrictBar
