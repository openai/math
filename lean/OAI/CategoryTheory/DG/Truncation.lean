import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.PositiveTruncation

/-!
Weak equivalences are compared across truncations by lifting paths through wide subcategories.
-/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

variable {A B C : DG.DGCat} {f : A ⟶ B} {g : B ⟶ C}
open Function (Bijective Surjective)

def gradedCohomologyMap (f : A ⟶ B) (a b : A.Obj) (i : Degree) :
    (A.homComplex a b).coh.G i → (B.homComplex (f.obj a) (f.obj b)).coh.G i :=
  fun x => ⟨_, (mapH (f.map a b)).preservesDegree x.property⟩

def FullyFaithfulAtZero (f : A ⟶ B) : Prop :=
  ∀ a b, Bijective (gradedCohomologyMap f a b 0)

theorem gradedCohomologyMap_comp (f : A ⟶ B) (g : B ⟶ C) (a b : A.Obj) (i : Degree) :
    gradedCohomologyMap (f ≫ g) a b i = gradedCohomologyMap g _ _ i ∘ gradedCohomologyMap f a b i :=
  funext fun x => Subtype.ext
    (congrArg (fun F => RepresentationTheory.Graded.chainMap F x.val)
        (mapH_comp (g.map _ _) (f.map a b)))

theorem gradedCohomologyMap_ff (h : DGCat.QuasiFullyFaithful f) (a b : A.Obj) (i : Degree) :
    Bijective (gradedCohomologyMap f a b i) := by
  have p := (quasi_iff_total _).mp (h a b)
  refine ⟨fun _ _ e => Subtype.ext (p.1 (congrArg Subtype.val e)), fun y => ?_⟩
  obtain ⟨x, hx, eq⟩ :=
    (RepresentationTheory.Graded.chainCompatible_map (mapH (f.map a b))).grade.lift
      (p.2 _) y.property
  exact ⟨⟨x, hx⟩, Subtype.ext eq⟩

theorem SupportCone.CohomologicallySupported.forward {p : SupportCone}
    (h : p.CohomologicallySupported A)
    (hf : DGCat.QuasiFullyFaithful f) (hs : Surjective f.obj) : p.CohomologicallySupported B := by
  intro a b
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  intro i y hy he
  obtain ⟨⟨x, hx⟩, e⟩ := (gradedCohomologyMap_ff hf a b i).2 ⟨y, hy⟩
  refine h a b hx fun w => he ((congrArg Subtype.val e).symm.trans ?_)
  exact (congrArg (RepresentationTheory.Graded.chainMap (mapH (f.map a b))) w).trans (map_zero _)

namespace FullyFaithfulAtZero

theorem of_ff (h : DGCat.QuasiFullyFaithful f) : FullyFaithfulAtZero f :=
  fun a b => gradedCohomologyMap_ff h a b 0

theorem comp (h : FullyFaithfulAtZero f) (k : FullyFaithfulAtZero g) :
    FullyFaithfulAtZero (f ≫ g) := by
  intro a b
  rw [gradedCohomologyMap_comp]
  exact (k ..).comp (h a b)

theorem pre (hg : FullyFaithfulAtZero g) (w : FullyFaithfulAtZero (f ≫ g)) :
    FullyFaithfulAtZero f := by
  intro a b
  specialize w a b
  rw [gradedCohomologyMap_comp] at w
  exact ((hg ..).of_comp_iff' _).mp w

theorem post (hf : FullyFaithfulAtZero f) (hs : Surjective f.obj)
    (w : FullyFaithfulAtZero (f ≫ g)) :
    FullyFaithfulAtZero g := by
  intro a b
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  specialize w a b
  rw [gradedCohomologyMap_comp] at w
  exact ((hf ..).of_comp_iff _).mp w

theorem zeroTruncation (A : DG.DGCat) : FullyFaithfulAtZero (ZeroTruncation.incl A) := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    obtain ⟨x, g, h, rfl⟩ := Cochain.surj_G _ hx
    obtain ⟨y, j, k, rfl⟩ := Cochain.surj_G _ hy
    apply Subtype.ext
    apply (Cochain.cl_eq ..).mpr
    exact ZeroTruncation.null (Submodule.sub_mem _ g j)
      ((Cochain.cl_eq (A.homComplex a b) (show (A.homComplex a b).d x.val = _ from congrArg Subtype.val h)
        (show (A.homComplex a b).d y.val = _ from congrArg Subtype.val k)).mp (congrArg Subtype.val e))
  · rintro ⟨x, hx⟩
    obtain ⟨x, g, h, rfl⟩ := (A.homComplex a b).surj_G hx
    have gs : x ∈ (ZeroTruncation.truncation A).homSpace a b := by
      rw [(ZeroTruncation.truncation A).mem_homSpace_iff_mem_piece g]
      dsimp only [ZeroTruncation.truncation]
      rw [ite_eq_left ZeroTruncation.cone.zero, ite_eq_left rfl]
      exact h
    exact ⟨⟨_, ((ZeroTruncation.truncatedCategory A).homComplex a b).cl_G (x := ⟨x, gs⟩)
          (Subtype.ext h)
      ((ZeroTruncation.truncation A).wideSubcategory.deg.mpr g)⟩, rfl⟩

end FullyFaithfulAtZero

end

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

namespace Restriction

variable {A B C : DG.DGCat} {I : Type}

abbrev sub (A : DG.DGCat) (w : I → A.Obj) : DGCat := (A.bundled.underlying.restrict w).toCategory

def restrictMap (f : B ⟶ A) := sub A f.obj

def incl (A : DG.DGCat) (w : I → A.Obj) : sub A w ⟶ A where
  obj := w
  map a b := 𝟙 (A.homComplex (w a) (w b))
  map_comp _ _ := rfl
  map_unit _ := rfl

def liftVia (f : A ⟶ B) {w : I → B.Obj} (s : A.Obj → I) (e : ∀ a, f.obj a = w (s a)) :
    A ⟶ sub B w where
  obj := s
  map a b := DGCat.on f (e a) (e b)
  map_comp := DGCat.on_mul f _ _ _
  map_unit a := DGCat.on_unit f (e a)

@[reassoc]
theorem edge (f : A ⟶ B) {w : I → B.Obj} (s : A.Obj → I) (e) :
    liftVia f s e ≫ incl B w = f :=
  (DGCat.hom_ext (f := f) (g := liftVia f s e ≫ incl B w) e fun _ _ => rfl).symm

theorem liftVia_ff (f : A ⟶ B) (hf : DGCat.QuasiFullyFaithful f) {w : I → B.Obj} (s : A.Obj → I)
    (e) :
    DGCat.QuasiFullyFaithful (liftVia (w := w) f s e) := by
  intro a b
  suffices ∀ x y : B.Obj, ∀ hx : f.obj a = x, ∀ hy : f.obj b = y,
      CochainMap.QuasiIso (DGCat.on f hx hy) from this _ _ (e a) (e b)
  rintro _ _ rfl rfl
  exact hf a b

def mat (f : zeroCohomology.obj A ⟶ B) (hf : FullyFaithfulAtZero f) :
    PositiveRegion.DegreeZeroLift (restrictMap f) where
  sub a b := LinearMap.range (RepresentationTheory.Graded.chainMap (f.map a b))
  unit a := ⟨_, f.map_unit a⟩
  comp := by
    rintro _ _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, f.map_comp x y⟩
  closed := by
    rintro a b _ ⟨x, rfl⟩
    exact ((f.map a b).comm _).symm.trans
      ((congrArg (RepresentationTheory.Graded.chainMap (f.map a b)) ((ZeroCohomology.point_zeroCohomology _).differential_eq_zero x)).trans (map_zero _))
  inj := by
    rintro a b _ ⟨x, rfl⟩ h
    have d := ZeroCohomology.point_zeroCohomology A
    have g := ((zeroCohomology.obj A).homComplex a b).cl_G (d.differential_eq_zero x) (d.zeroCone x)
    have : ((zeroCohomology.obj A).homComplex a b).cl x (d.differential_eq_zero x) = 0 := by
      apply congrArg Subtype.val ((hf a b).1 (a₁ := ⟨_, g⟩) (a₂ := 0) ?_)
      exact Subtype.ext (((classOf_zero_iff_range _).mpr h).trans
        (map_zero (RepresentationTheory.Graded.chainMap (mapH (f.map a b)))).symm)
    obtain ⟨y, r⟩ := (classOf_zero_iff_range _).mp this
    have k : x = 0 := r.symm.trans (d.differential_eq_zero y)
    exact (congrArg (RepresentationTheory.Graded.chainMap (f.map a b)) k).trans (map_zero _)
  surj := by
    intro a b u hu
    obtain ⟨⟨x, g⟩, e⟩ := (hf a b).2 ⟨u, hu⟩
    obtain ⟨z, hz, k, rfl⟩ := Cochain.surj_G _ g
    exact ⟨_, (f.map a b).preservesDegree hz, ⟨_, rfl⟩,
      ((f.map a b).comm z).symm.trans ((congrArg (RepresentationTheory.Graded.chainMap (f.map a b)) k).trans (map_zero _)),
      congrArg Subtype.val e⟩

end Restriction

namespace PositiveRegion

def HasEdgeLifts (S : PositiveRegion) (A : DG.DGCat) : Prop :=
  ∀ ⦃B : DG.DGCat⦄ (f : zeroCohomology.obj A ⟶ B) (h : FullyFaithfulAtZero f),
    Nonempty (S.EdgeLifts (Restriction.mat f h))

theorem low_hasEdgeLifts (A : DG.DGCat) : low.HasEdgeLifts A := fun _ _ _ => ⟨trivialEdgeLifts _⟩

end PositiveRegion

end

noncomputable section

open scoped Classical
open Module

namespace WideSubcategory
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

variable {A B C : DG.DGCat} (W : WideSubcategory A)

instance : Mono W.incl where
  right_cancellation {B} f g h := by
    refine DGCat.hom_ext (fun a => DGCat.obj_congr h a) fun a b => CochainMap.eq_of_apply_eq
      fun x => Subtype.ext ?_
    exact (congrArg (fun l => RepresentationTheory.Graded.chainMap l x) ((DGCat.on_comp f W.incl
      (DGCat.obj_congr h a) (DGCat.obj_congr h b) rfl rfl).trans
      (DGCat.on_congr h _ _ rfl rfl)))

def toHere (f : B ⟶ A) : (W.pre f).subcategory ⟶ W.subcategory :=
  W.lift ((W.pre f).incl ≫ f) fun _ _ x => x.property

theorem across (f : B ⟶ A) (g : C ⟶ B) (k : C ⟶ W.subcategory) (e : g ≫ f = k ≫ W.incl) :
    ∃ l, l ≫ (W.pre f).incl = g ∧ l ≫ W.toHere f = k := by
  have h : ∀ a b x, RepresentationTheory.Graded.chainMap ((g ≫ f).map a b) x ∈ W.homSpace _ _ := by
    rw [e]
    exact fun a b x => (RepresentationTheory.Graded.chainMap (k.map a b) x).property
  exact ⟨(W.pre f).lift g h, rfl,
    (cancel_mono W.incl).mp e⟩

end WideSubcategory

end

/-! Strict positivity through cofibration and fixed-object path. -/
noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

open Category _root_.CategoryTheory.Limits
open Function (Surjective)

variable {A B C : DG.DGCat}

private theorem lift_of_free (h : Cofibrant A) (f : A ⟶ B) {g : C ⟶ B} (k : trivialFib DG.DGCat g) :
    ∃ u, u ≫ g = f := by
  have := h g k
  let sq : CommSq (initial.to C) (initial.to A) g f :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

theorem WideSubcategory.pull {f : B ⟶ A} (W : WideSubcategory A) (h : trivialFib DG.DGCat f) :
    trivialFib DG.DGCat (W.toHere f) := by
  have sq : IsPullback (W.pre f).incl (W.toHere f) f W.incl := by
    apply IsPullback.mk'
    · rfl
    · intro _ _ _ e _
      exact (cancel_mono (W.pre f).incl).mp e
    · intro _ g k
      exact W.across f g k
  rw [← MorphismProperty.rlp_eq_of_wfs (cof DG.DGCat) (trivialFib DG.DGCat)] at h ⊢
  exact MorphismProperty.of_isPullback sq h

namespace IntervalAlgebra

theorem evalPath_we (t : Bool) (A : DG.DGCat) : WeakEq (evalPath t A) :=
  WeakEq.comp ((endpoint_we t).whiskerRight A) (WeakEq.iso _)

private theorem totalCohomology_thin (f : B ⟶ C) (h : WeakEq f) (s : Surjective f.obj)
    (k : ∀ a b, Surjective (RepresentationTheory.Graded.chainMap (f.map a b))) :
    trivialFib DG.DGCat f := by
  refine (DGCat.trivialFib_iff _).mpr ⟨s, fun a b => ?_⟩
  rw [Chains.trivialFib_iff, Chains.epi_iff]
  exact ⟨k a b, h.1 a b⟩

theorem evalPath_thin (t : Bool) (A : DG.DGCat) : trivialFib DG.DGCat (evalPath t A) := by
  refine totalCohomology_thin _ (evalPath_we _ _) (fun a => ⟨((), a), rfl⟩) ?_
  rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ x
  exact ⟨RepresentationTheory.Graded.chainMap ((constantPath A).map a b) x,
    congrArg (fun g => RepresentationTheory.Graded.chainMap g x) (DGCat.on_congr (triangle A t) (a := a) (b := b) rfl rfl rfl rfl)⟩

theorem lift_through_wideSubcategory (ha : Cofibrant A) (W : WideSubcategory B) (hw : WeakEq W.incl)
    (f : A ⟶ B) (hf : WeakEq f) :
    ∃ (g : A ⟶ W.subcategory) (l : A ⟶ path.obj B),
      WeakEq g ∧ l ≫ evalPath false B = f ∧ l ≫ evalPath true B = g ≫ W.incl := by
  let t := evalPath true B
  let i := (W.pre t).incl
  have w := trivialFib_weakEq (W.pull (evalPath_thin true B))
  have wi : WeakEq i :=
    (evalPath_we true B).left.mp (show WeakEq (W.toHere t ≫ W.incl) from WeakEq.comp w hw)
  have wa := wi.comp (evalPath_we false B)

  have k : trivialFib DG.DGCat (i ≫ evalPath false B) := by
    refine totalCohomology_thin _ wa (fun b => ⟨((), b), rfl⟩) fun a b x => ?_
    obtain ⟨y, e, h⟩ := start a b x
    refine ⟨⟨y, ?_⟩, e⟩
    change RepresentationTheory.Graded.chainMap ((evalPath true B).map a b) y ∈ W.homSpace _ _
    rw [h]
    exact Submodule.zero_mem _
  obtain ⟨u, e⟩ := lift_of_free ha f k
  exact ⟨u ≫ W.toHere t, u ≫ i,
    WeakEq.comp (wa.left.mp (e.symm ▸ hf)) w,
    (Category.assoc ..).trans e, rfl⟩

end IntervalAlgebra

private theorem weakEquivalence_of_composites {f : A ⟶ B} {g : B ⟶ C} {k : C ⟶ B}
    (w : WeakEq (f ≫ g)) (w' : WeakEq (g ≫ k)) : WeakEq f := by
  suffices WeakEq g from this.left.mp w
  apply CofCategory.sat
  let e := w.isoHo
  let d := w'.isoHo
  let l := e.inv ≫ ho f
  let r := ho k ≫ d.inv
  have a : l ≫ ho g = 𝟙 _ := by
    rw [show l = _ from rfl, Category.assoc, ← ho_comp]
    exact e.inv_hom_id
  have b : ho g ≫ r = 𝟙 _ := by
    rw [show r = _ from rfl, ← Category.assoc, ← ho_comp]
    exact d.hom_inv_id
  exact ⟨r, b, (show l = r by
    calc
      _ = (l ≫ ho g) ≫ r := by rw [Category.assoc,b,comp_id]
      _ = _ := by rw [a,id_comp]) ▸ a⟩

namespace SupportCone
open IntervalAlgebra

theorem we_of_wideSubcategory (p : SupportCone) (s : p.contains step) (ha : Cofibrant A)
    (f : A ⟶ B) (hf : WeakEq f)
    (k : B ⟶ p.reflection A) (e : f ≫ k = p.projectTo A)
    (W : WideSubcategory B) (hw : WeakEq W.incl) (q : p.Supported W.subcategory) :
    WeakEq (p.projectTo A) := by
  obtain ⟨g, l, w, h, j⟩ := lift_through_wideSubcategory ha W hw f hf
  let v := p.desc (l ≫ path.map k) (path_supported p s (p.supported_reflection A))
  have x : v ≫ evalPath false _ = 𝟙 _ := by
    apply (cancel_epi (p.projectTo A)).mp
    rw [show v = _ from rfl, desc_project_assoc, Category.assoc, evalPath_natural, ← Category.assoc,
        h, e, comp_id]
  have y : v ≫ evalPath true _ = p.desc g q ≫ W.incl ≫ k := by
    apply (cancel_epi (p.projectTo A)).mp
    rw [show v = _ from rfl, desc_project_assoc, Category.assoc, evalPath_natural, ← Category.assoc,
        j, desc_project_assoc, Category.assoc]
  apply weakEquivalence_of_composites (g := p.desc g q) (k := W.incl ≫ k)
  · exact w
  · rw [← y, (evalPath_we ..).left,
      ← (evalPath_we false _).left, x]
    exact WeakEq.id _

open Restriction

private theorem completion (p : SupportCone) (s : p.contains step) (S : PositiveRegion)
    (bound : ∀ i, S.cone.contains i → p.contains i)
    (ha : Cofibrant A) (grade : S.cone.CohomologicallySupported A) (split : S.HasEdgeLifts A)
    (f : zeroCohomology.obj A ⟶ B) (h : FullyFaithfulAtZero f)
    (u : A ⟶ restrictMap f) (w : WeakEq u) (su : Surjective u.obj)
    (k : B ⟶ p.reflection A) (e : u ≫ incl B f.obj ≫ k = p.projectTo A) :
    WeakEq (p.projectTo A) := by
  obtain ⟨L⟩ := split f h
  exact p.we_of_wideSubcategory s ha u w _ e _
    (S.we L (grade.forward w.1 su)) ((S.supported L).mono bound)

private theorem bridge (p : SupportCone) (s : p.contains step) (S : PositiveRegion)
    (bound : ∀ i, S.cone.contains i → p.contains i)
    (ha : Cofibrant A) (grade : S.cone.CohomologicallySupported A) (split : S.HasEdgeLifts A)
    (i : ZeroTruncation.truncatedCategory A ⟶ C) (r : C ⟶ A) (t : trivialFib DG.DGCat r)
    (ir : i ≫ r = ZeroTruncation.incl A)
    (f : zeroCohomology.obj A ⟶ B) (j : C ⟶ B) (wj : WeakEq j)
    (ij : i ≫ j = ZeroTruncation.projection A ≫ f)
    (k : B ⟶ p.reflection A) (jk : j ≫ k = r ≫ p.projectTo A) :
    WeakEq (p.projectTo A) := by
  have ip : FullyFaithfulAtZero i :=
    (FullyFaithfulAtZero.of_ff (trivialFib_weakEq t).1).pre
      (ir.symm ▸ FullyFaithfulAtZero.zeroTruncation A)
  have hp : FullyFaithfulAtZero f := (FullyFaithfulAtZero.of_ff (ZeroTruncation.projection_we
    (grade.mono S.cone_lexNonnegative)).1).post (fun a => ⟨a, rfl⟩)
    (ij ▸ ip.comp (FullyFaithfulAtZero.of_ff wj.1))
  have fwd (x : A.Obj) : r.obj (i.obj x) = x := DGCat.obj_congr ir _
  let b := incl C i.obj ≫ r
  have t' : trivialFib DG.DGCat b :=
    (DGCat.trivialFib_iff _).mpr ⟨fun x => ⟨x, fwd x⟩, fun _ _ => t.2 ..⟩
  obtain ⟨l, e⟩ := lift_of_free ha (𝟙 A) t'
  have le (x : A.Obj) : l.obj x = x :=
    (fwd _).symm.trans (DGCat.obj_congr e _)
  let u := liftVia (incl C i.obj ≫ j) (w := f.obj) id (DGCat.obj_congr ij)
  have wl : WeakEq l := (trivialFib_weakEq t').left.mp (e.symm ▸ WeakEq.id A)
  have wu : WeakEq u :=
    ⟨liftVia_ff (incl C i.obj ≫ j) (fun _ _ => wj.1 _ _) id _, (WeakEq.id (sub B f.obj)).2⟩
  refine completion p s S bound ha grade split f hp (l ≫ u)
    (wl.comp wu) (fun x => ⟨x, le x⟩) k ?_
  change (l ≫ u) ≫ _ = _
  dsimp only [u]
  erw [Category.assoc, edge_assoc, Category.assoc, jk, ← Category.assoc (incl C i.obj),
    ← Category.assoc l b, e, id_comp]

theorem we_reflect (p : SupportCone) (s : p.contains step) (S : PositiveRegion)
    (bound : ∀ i, S.cone.contains i → p.contains i)
    (pointed : ∀ i, p.contains i → lexNonnegative.contains i)
    (ha : Cofibrant A) (grade : S.cone.CohomologicallySupported A) (split : S.HasEdgeLifts A) :
    WeakEq (p.projectTo A) := by
  obtain ⟨C, i, r, e, h, t⟩ := MorphismProperty.factorizationData
    (cof DG.DGCat) (trivialFib DG.DGCat) (ZeroTruncation.incl A)
  have sq := IsPushout.of_hasPushout i (ZeroTruncation.projection A)
  let k := pushout.desc (r ≫ p.projectTo A)
    (zeroCohomology.map (p.projectTo A) ≫ ZeroCohomology.inclusion ((p.supported_reflection A).mono pointed))
    (by rw [← Category.assoc, e]; exact ZeroTruncation.comm ..)
  exact bridge p s S bound ha grade split i r t e
    _ _ (LeftProper.cobase sq h (ZeroTruncation.projection_we (grade.mono S.cone_lexNonnegative))) sq.w k
    (pushout.inl_desc ..)

theorem we_lexNonnegative (ha : Cofibrant A)
    (grade : PositiveRegion.low.cone.CohomologicallySupported A) :
    WeakEq (lexNonnegative.projectTo A) :=
  lexNonnegative.we_reflect lexNonnegative_step _ PositiveRegion.low.cone_lexNonnegative
    (fun _ => id) ha grade (PositiveRegion.low_hasEdgeLifts _)

theorem we_evenDiagonalCone (ha : Cofibrant A)
    (grade : PositiveRegion.high.cone.CohomologicallySupported A)
    (split : PositiveRegion.high.HasEdgeLifts A) : WeakEq (evenDiagonalCone.projectTo A) :=
  evenDiagonalCone.we_reflect evenDiagonalCone_step _ PositiveRegion.cone_evenDiagonalCone
    evenDiagonalCone_lexNonnegative ha grade split

end SupportCone

end

end OAI.CategoryTheory.DG.Truncation
