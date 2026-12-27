module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TestQi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Resolving a diagram by a Čech cover

Exactness for a limit over a preorder admitting a Čech resolution on
the diagrams of interest. The cover regions needn't literally cover
the preorder — rather, our hypotheses will ensure that each diagram
decomposes into factors "supported" on a region.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w

namespace BSD.SharedCat.CoverResolution

variable {J I : Type w} [Preorder J]
  (U : I → Set J)
  {C : Type*} [Category* C]

public abbrev Region (s : Finset I) :=
  {j // ∀ i ∈ s, j ∈ U i}

/-- Push all tests into region i, preserving membership in other regions.
Diagram inverts the push. -/
@[expose] public def Local (X : J ⥤ C) (i : I) : Prop :=
  ∃ (e : J → J) (h : ∀ j, j ≤ e j), Monotone e ∧ (∀ j, e j ∈ U i) ∧
    (∀ k j, j ∈ U k → e j ∈ U k) ∧
    ∀ j, IsIso (X.map (homOfLE (h j)))

@[expose] public def LocalProduct (X : J ⥤ C) : Prop :=
  ∃ (Y : I → J ⥤ C) (π : ∀ i, X ⟶ Y i),
    Nonempty (IsLimit (Fan.mk _ π)) ∧ ∀ i, Local U (Y i) i

section
variable [HasLimitsOfSize.{w,w} C]

abbrev incl (s) : Region U s ⥤ J where
  obj j := j.val
  map f := homOfLE f.le

abbrev sections (s : Finset I) : (J ⥤ C) ⥤ C :=
  (Functor.whiskeringLeft ..).obj (incl U s) ⋙ lim

def add {s t} (h : s ≤ t) : Region U t ⥤ Region U s where
  obj j := ⟨j.val, fun i hi => j.property i (h hi)⟩
  map f := homOfLE f.le

set_option backward.isDefEq.respectTransparency false

abbrev π (s) (X : J ⥤ C) (j : Region U s) :
    (sections U s).obj X ⟶ X.obj j.val :=
  limit.π (incl U s ⋙ X) j

lemma π_ext (s) (X : J ⥤ C) {A} {f g : A ⟶ (sections U s).obj X}
    (h : ∀ j, f ≫ π U s X j = g ≫ π U s X j) :
    f = g :=
  (limit.isLimit (incl U s ⋙ X)).hom_ext h

@[reassoc] lemma map_π (s) {X Y : J ⥤ C} (f : X ⟶ Y) (j : Region U s) :
    (sections U s).map f ≫ π U s Y j = π U s X j ≫ f.app j.val :=
  limMap_π (Functor.whiskerLeft (incl U s) f) j

def res {s t} (h : s ≤ t) (X : J ⥤ C) :
    (sections U s).obj X ⟶ (sections U t).obj X :=
  limit.pre (incl U s ⋙ X) (add U h)

@[reassoc] lemma res_π {s t} (h : s ≤ t) (X : J ⥤ C) (j) :
    res U h X ≫ π U t X j = π U s X ((add U h).obj j) :=
  limit.pre_π (incl U s ⋙ X) (add U h) j

def site : Finset I ⥤ (J ⥤ C) ⥤ C where
  obj := sections U
  map f :=
    { app := res U f.le
      naturality := by
        intro X Y g
        refine π_ext U _ _ fun j => ?_
        rw [Category.assoc, res_π, map_π, Category.assoc, map_π, res_π_assoc]
        rfl }
  map_id _ := by
    ext X
    refine π_ext U _ _ fun j => ?_
    rw [res_π, NatTrans.id_app, Category.id_comp]
    rfl
  map_comp _ _ := by
    ext X
    refine π_ext U _ _ fun j => ?_
    rw [res_π, NatTrans.comp_app, Category.assoc, res_π, res_π]
    rfl

abbrev boxes : (J ⥤ C) ⥤ Finset I ⥤ C := (site U).flip

local instance : PreservesLimitsOfSize.{w,w} (boxes U (C := C)) where
  preservesLimitsOfShape := preservesLimitsOfShape_of_evaluation _ _ fun i => by
    change PreservesLimitsOfShape _ (sections U i (C := C))
    infer_instance

def whole : ((boxes U (C := C)) ⋙ (evaluation _ _).obj ∅) ≅ lim := by
  letI : (incl U ∅).IsEquivalence :=
    { full := ⟨fun f => ⟨homOfLE f.le, rfl⟩⟩
      essSurj := ⟨fun j => ⟨⟨j, by simp⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact Functor.Initial.limIso (incl U ∅)

lemma link (s) (X : J ⥤ C) (j k : Region U s) (h : j.val ≤ k.val) :
    π U s X j ≫ X.map (homOfLE h) = π U s X k :=
  limit.w (incl U s ⋙ X) (homOfLE (show j ≤ k from h))

lemma lift (s) (X : J ⥤ C) {Z : C} (p : ∀ j : Region U s, Z ⟶ X.obj j.val)
    (w : ∀ j k (h : j.val ≤ k.val), p j ≫ X.map (homOfLE h) = p k) :
    ∃ f, ∀ j, f ≫ π U s X j = p j :=
  let c : Cone (incl U s ⋙ X) :=
    ⟨Z, { app := p, naturality := fun j k f => (Category.id_comp _).trans (w j k f.le).symm }⟩
  ⟨_, limit.lift_π c⟩

variable [LinearOrder I]

lemma inv_dir (X : J ⥤ C) (i : I) (h : Local U X i) (s : Finset I) :
    IsIso (res U (Finset.subset_insert i s) X) := by
  let t := insert i s
  obtain ⟨e, le, mono, inU, keep, iso⟩ := h
  let push (j : Region U s) : Region U t :=
    ⟨e j.val, by
      intro k hk
      obtain rfl|hk := Finset.mem_insert.mp hk
      · exact inU _
      · exact keep _ _ (j.property _ hk)⟩
  let p (j : Region U s) : (sections U t).obj X ⟶ X.obj j.val :=
    π U t X (push j) ≫ inv (X.map (homOfLE (le j.val)))
  have w (j) : p j ≫ X.map (homOfLE (le j.val)) = π U t X (push j) := by
    unfold p; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨g, hg⟩ := lift U s X p (by
    intro j k h
    rw [← cancel_mono (X.map (homOfLE (le k.val))), w, Category.assoc, ← Functor.map_comp]
    have sq : homOfLE h ≫ homOfLE (le _) = homOfLE (le _) ≫ homOfLE (mono h) := rfl
    rw [sq, Functor.map_comp, ← Category.assoc, w]
    exact link U t X (push j) (push k) (mono h))
  refine ⟨g, π_ext U s X fun j => ?_, π_ext U t X fun j => ?_⟩
  · rw [Category.id_comp, Category.assoc, hg, ← cancel_mono (X.map (homOfLE (le j.val))),
      Category.assoc, w, res_π]
    exact (link U s X j _ (le j.val)).symm
  · rw [Category.id_comp, Category.assoc, res_π, hg,
      ← cancel_mono (X.map (homOfLE (le j.val))), w]
    exact (link U t X j _ (le j.val)).symm

variable [Abelian C] [AB5StarOfSize.{w,w} C]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] AB4Star.of_AB5Star

lemma acyclic (X : J ⥤ C) (h : LocalProduct U X) :
    ((cube I).cochain ((boxes U).obj X)).Acyclic := by
  obtain ⟨Y, p, ⟨hp⟩, hY⟩ := h
  refine HomologyLimit.acyclic
    (isLimitOfPreserves (boxes U ⋙ (cube I).cochainFunctor) hp)
      fun i => Cube.acyclic ((boxes U).obj (Y i.as)) i.as fun s _ => inv_dir U _ _ (hY i.as) s

variable {A : Type*} [Category* A] [HasZeroMorphisms A]
  {K L : CochainComplex A ℤ} {f : K ⟶ L}

omit [LinearOrder I] in
/-- Čech resolution argument. To test a map of (unbounded) complexes at the
global limit, it suffices to test it on the original diagram. Needs each
term to satisfy our local-product condition **separately**, no compatibility
of the decompositions required. Use a cover of bounded overlap (on support)
with cofiltered intersections. -/
public lemma testQi_lim
    (hc : ∀ (s : Finset I), s.Nonempty → IsCofiltered (Region U s))
    (X : A ⥤ J ⥤ C) [X.PreservesZeroMorphisms]
    (h : ∀ a, LocalProduct U (X.obj a))
    (N : ℕ)
    (hu : ∀ a (s : Finset I), N < s.card →
      ∀ j : Region U s, IsZero ((X.obj a).obj j.val))
    (q : ∀ j, TestQi f (X ⋙ (evaluation _ _).obj j)) :
    TestQi f (X ⋙ lim) := by
  let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  have : (boxes U (C := C)).PreservesZeroMorphisms := by
    constructor
    intro B D
    ext s
    exact (sections U s).map_zero _ _
  refine TestQi.iso
    (TestQi.cube_apex (X ⋙ boxes U) (fun a => acyclic U _ (h a)) N ?_ ?_)
    (Functor.isoWhiskerLeft X (whole U))
  · intro a s hs
    rw [IsZero.iff_id_eq_zero]
    exact π_ext U s (X.obj a) fun j => (hu a s hs j).eq_of_tgt _ _
  · intro s hs
    have := hc s hs
    exact TestQi.of_lim (X ⋙ (Functor.whiskeringLeft ..).obj (incl U s))
      (fun j => q j.val)

end

lemma local_of_split {X Y : J ⥤ C} (p : X ⟶ Y) (v : Y ⟶ X)
    (hp : ∀ j, v.app j ≫ p.app j = 𝟙 _)
    {j k : J} (f : j ⟶ k) (r : X.obj k ⟶ X.obj j)
    (a : X.map f ≫ r = p.app j ≫ v.app j)
    (b : r ≫ X.map f = p.app k ≫ v.app k) :
    IsIso (Y.map f) := by
  refine ⟨v.app k ≫ r ≫ p.app j, ?_, ?_⟩
  · rw [v.naturality_assoc, ← Category.assoc (X.map _), a]
    simp [hp, ← Category.assoc]
  · rw [Category.assoc, Category.assoc, ← p.naturality, ← Category.assoc r, b]
    simp [hp, ← Category.assoc]

/-- A way of producing the supported factors, by splitting idempotents
locally summing to one and giving partial inverses. -/
public lemma localProduct_of_idempotents [Abelian C] (X : J ⥤ C)
    (cut : I → (X ⟶ X))
    (idem : ∀ i, cut i ≫ cut i = cut i)
    (orth : ∀ i k, i ≠ k → cut i ≫ cut k = 0)
    (cover : ∀ j, ∃ s : Finset I, ∑ i ∈ s, (cut i).app j = 𝟙 _)
    (loc : ∀ i, ∃ (e : J → J) (h : ∀ j, j ≤ e j), Monotone e ∧ (∀ j, e j ∈ U i) ∧
      (∀ k j, j ∈ U k → e j ∈ U k) ∧
      ∀ j, ∃ r, X.map (homOfLE (h j)) ≫ r = (cut i).app j ∧
        r ≫ X.map (homOfLE (h j)) = (cut i).app (e j)) :
    LocalProduct U X := by
  choose Y v p vp pv using fun i => IsIdempotentComplete.idempotents_split _ _ (idem i)
  have vv i j : (v i).app j ≫ (p i).app j = 𝟙 _ := NatTrans.congr_app (vp i) j
  have pp i j : (p i).app j ≫ (v i).app j = (cut i).app j := NatTrans.congr_app (pv i) j
  have off i k (h : i ≠ k) : v i ≫ p k = 0 := by
    have := congrArg (fun a => v i ≫ a ≫ p k) (orth i k h)
    simp only [← pv, zero_comp, comp_zero, Category.assoc, vp] at this
    rw [← Category.assoc, vp, Category.id_comp, Category.comp_id] at this
    exact this
  refine ⟨Y, p, ⟨evaluationJointlyReflectsLimits _ (fun j => ?_)⟩, fun i => ?_⟩
  · let P : Parts (fun i => (Y i).obj j) (X.obj j) :=
      { ι := fun i => (v i).app j
        π := fun i => (p i).app j
        ι_π := fun i => vv i j
        ι_π_ne := fun h => NatTrans.congr_app (off _ _ h) j
        sum_id := by simp only [pp]; exact cover j }
    exact
      { lift := fun c => P.lift (fun i => c.π.app ⟨i⟩)
        fac := fun c i => P.lift_π _ i.as
        uniq := fun c _ h => P.π_ext fun i =>
          (h ⟨i⟩).trans (P.lift_π (fun k => c.π.app ⟨k⟩) i).symm }
  · obtain ⟨e,h,m,u,k,data⟩ := loc i
    refine ⟨e,h,m,u,k,fun j => ?_⟩
    obtain ⟨r,a,b⟩ := data j
    exact local_of_split (p i) (v i) (vv i) _ r (a.trans (pp i _).symm)
      (b.trans (pp i _).symm)

end BSD.SharedCat.CoverResolution

end OAI.NumberTheory.BirchSwinnertonDyer
