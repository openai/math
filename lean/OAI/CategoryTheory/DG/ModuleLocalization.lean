import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.ChainTests
import OAI.CategoryTheory.DG.DGLocalization.Fullness
import OAI.CategoryTheory.DG.DerivedLocalization
import OAI.CategoryTheory.DG.OreLocalization
import OAI.CategoryTheory.DG.SurjectionFamily

/-!
Restriction on DG modules characterizes localization. Descent of representable modules detects
faithfulness on cohomology.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits

namespace DGLocalization

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D] [Relative C] [Relative D]
  [Abelian D] [HasCoproducts.{0} D] [StableAbelian D]

private theorem graph {X Y Z : D} (l : Z ⟶ X) (r : Z ⟶ Y)
    (h : ∀ {W} (a : W ⟶ X) (b : W ⟶ Y), ∃ f, f ≫ l = a ∧ f ≫ r = b)
    (g : DerivedHom X Y) :
    ∃ (T : D) (p : T ⟶ Z), Epi p ∧ WeakEq (p ≫ l) ∧ ho (p ≫ l) ≫ g = ho (p ≫ r) := by
  obtain ⟨_, a, b, ha, _, e⟩ := StableAbelian.roof g
  obtain ⟨f, rfl, rfl⟩ := h a b
  obtain ⟨_, p, i, _, ep, rfl, wi, _⟩ := StableAbelian.path f
  rw [assoc] at ha
  have := wi.isIso
  refine ⟨_, p, ep, wi.right.mp ha, (cancel_epi (ho i)).mp ?_⟩
  rwa [← ho_comp_assoc, ← ho_comp, ← assoc, ← assoc]

variable [HasBinaryProducts C] {L : D ⥤ C} {F : C ⥤ D}

omit [Relative C] [Relative D] [Abelian D] [HasCoproducts.{0} D] [StableAbelian D] in
private theorem span (A : L ⊣ F) {X Y : C}
    {W : D} (a : W ⟶ F.obj X) (b : W ⟶ F.obj Y) :
    ∃ f : W ⟶ F.obj (X ⨯ Y),
      f ≫ F.map prod.fst = a ∧ f ≫ F.map prod.snd = b := by
  obtain ⟨a, rfl⟩ := (A.homEquiv ..).surjective a
  obtain ⟨b, rfl⟩ := (A.homEquiv ..).surjective b
  exact ⟨A.homEquiv _ _ (prod.lift a b), by
    rw [← A.homEquiv_naturality_right, ← A.homEquiv_naturality_right,
      prod.lift_fst, prod.lift_snd]; exact ⟨rfl, rfl⟩⟩

theorem full_of_lifts (A : L ⊣ F) (d : Homotopical F)
    (reflect : ∀ {X Y} (f : X ⟶ Y), WeakEq (F.map f) → WeakEq f)
    (lift : ∀ {X Z : C} {T : D} (s : T ⟶ F.obj X), WeakEq s →
      ∀ (p : T ⟶ F.obj Z), Epi p →
        ∃ (Q : C) (k : Q ⟶ Z) (e : F.obj Q = T),
          F.map k = eqToHom e ≫ p) :
    d.lift.Full where
  map_surjective := by

    rintro ⟨X⟩ ⟨Y⟩ (g : DerivedHom (F.obj X) (F.obj Y))
    obtain ⟨_, p, ep, we, w⟩ := graph _ _ (span A) g
    obtain ⟨Q, k, rfl, hp⟩ := lift _ we p ep
    rw [eqToHom_refl, id_comp] at hp
    subst p
    rw [← F.map_comp] at we
    rw [← F.map_comp, ← F.map_comp] at w
    have := (reflect _ we).isIso
    have := we.isIso
    refine ⟨inv (ho (k ≫ prod.fst)) ≫ ho (k ≫ prod.snd),
      (cancel_epi (ho (F.map (k ≫ prod.fst)))).mp ?_⟩
    rw [w, ← d.map_ho, d.lift_map, ← d.map_comp, IsIso.hom_inv_id_assoc, d.map_ho]

end DGLocalization

end

end OAI.CategoryTheory.DG

/-! Test denominators on representable modules. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open DGModule

variable {A B : DG.DGCat} {S : Denominators A}

theorem invertsOn_of_representables (f : A ⟶ B)
    (h : ∀ x, (restrict f (corep x)).InvertsDenominators S) :
    InvertsClasses S f := by
  intro s hs
  let t := s.map f
  have hm : t ∈ S.image f := ⟨s, hs, rfl⟩
  have hb (x : B.Obj) : Function.Bijective
      (fun z : (Morita.IndexedCategory.ofCategory B).cohomHom x t.src => t.cls ⋄ z) :=
    ((invertsDenominators_restrict_iff_image ..).mp (h x)) t hm
  obtain ⟨z, hz⟩ := (hb t.tgt).2 ((Morita.IndexedCategory.ofCategory B).one _)
  refine ⟨z, hz, (hb t.src).1 ?_⟩
  dsimp only at hz ⊢
  rw [← Morita.cohomComp_assoc, hz, Morita.id_cohomComp, Morita.cohomComp_id]

variable {f : A ⟶ B}

theorem LocalizesModules.inverts (h : LocalizesModules S f) :
    InvertsClasses S f :=
  invertsOn_of_representables f fun x =>
    (h.ess _).mp ⟨.of (corep x), ⟨Iso.refl _⟩⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open DGModule

variable {A B C : DG.DGCat} {S : Denominators A} {f : A ⟶ B}

theorem localizesModules_iff :
    LocalizesModules S f ↔
      (derivedRestrict f).functor.Faithful ∧ (derivedRestrict f).functor.Full ∧
        ∀ M : DGModule A,
          (derivedRestrict f).functor.essImage (.of M) ↔ M.InvertsDenominators S :=
  ⟨fun h => ⟨h.faithful, h.full, h.ess⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

namespace LocalizesModules

variable (h : LocalizesModules S f)

theorem faithful' (h : LocalizesModules S f) : (derivedRestrict f).functor.Faithful := h.faithful

theorem full' (h : LocalizesModules S f) : (derivedRestrict f).functor.Full := h.full

theorem ess' (h : LocalizesModules S f) (M : DGModule A) :
    (derivedRestrict f).functor.essImage (.of M) ↔ M.InvertsDenominators S := h.ess M

include h

theorem reflects : (derivedRestrict f).functor.ReflectsIsomorphisms := by
  have := h.faithful'
  have := h.full'
  infer_instance

theorem unit_iff {M : DGModule A} {N : DGModule B}
    {k : DerivedHom M (restrict f N)} (hk : UniversalArrow (derivedRestrict f) k) :
    IsIso k ↔ M.InvertsDenominators S := by
  have := h.faithful'
  have := h.full'
  exact (ess_iff f hk).symm.trans (h.ess' _)

/-- Consequence for maps from a representable. -/
theorem representable_iff (a : A.Obj) :
    (∀ x, (f.map a x).QuasiIso) ↔ (corep a).InvertsDenominators S := by
  rw [← h.unit_iff (universalArrow_corep f a)]
  change WeakEq (corepMapOver f a) ↔ _
  exact ⟨WeakEq.isIso, CofCategory.sat _⟩

theorem comp_iff (g : B ⟶ C) :
    LocalizesModules S (f ≫ g) ↔ (derivedRestrict g).functor.IsEquivalence := by
  have := h.faithful'
  have := h.full'
  rw [localizesModules_iff, derivedRestrict_functor_comp,
      ← DGLocalization.same_image_iff (derivedRestrict g).functor (derivedRestrict f).functor]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp_rw [← h.ess']
  exact ⟨fun e => by rintro ⟨M⟩; exact e M, fun e _ => e _⟩

theorem equivalence_iff :
    (derivedRestrict f).functor.IsEquivalence ↔ ∀ M : DGModule A, M.InvertsDenominators S := by
  have := h.faithful'
  have := h.full'
  simp_rw [← h.ess']
  refine ⟨fun _ M => Functor.EssSurj.mem_essImage _ _,
    fun e => { essSurj := ⟨?_⟩ }⟩
  rintro ⟨M⟩
  exact e M

omit h in

theorem of_unit
    (reflect : (derivedRestrict f).functor.ReflectsIsomorphisms)
    (local_restrict : ∀ N : DGModule B, (restrict f N).InvertsDenominators S)
    (unit : ∀ {M : DGModule A} {N : DGModule B} (k : DerivedHom M (restrict f N)),
      UniversalArrow (derivedRestrict f) k → (IsIso k ↔ M.InvertsDenominators S)) :
    LocalizesModules S f := by
  obtain ⟨_, _⟩ := full_of_unit f fun k hk =>
    (unit k hk).mpr (local_restrict _)
  rw [localizesModules_iff]
  refine ⟨inferInstance, inferInstance, fun M => ?_⟩
  obtain ⟨N, k, hk⟩ := extendsDg f M
  exact (ess_iff f hk).trans (unit k hk)

end LocalizesModules

end

end OAI.CategoryTheory.DG

/-! The strict module lifting criterion. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat} {S : Denominators A} {f : A ⟶ B}

namespace DGModule

variable {M N : DGModule A}

/-- Inversion invariant under derived isomorphism. -/
theorem invertsDenominators_iff_iso (k : DerivedHom M N) [IsIso k] :
    M.InvertsDenominators S ↔ N.InvertsDenominators S := by
  obtain ⟨Q, l, r, hl, _, e⟩ := StableAbelian.roof k
  have := hl.isIso
  have hr : WeakEq r := CofCategory.sat _ (by rw [← e]; infer_instance)
  rw [← invertsDenominators_iff_weakEq hl, invertsDenominators_iff_weakEq hr]

end DGModule

open DGModule

private theorem reflects_res
    (h : ∀ {M N : DGModule B} (s : M ⟶ N),
      WeakEq ((pull f).map s) → WeakEq s) :
    (derivedRestrict f).functor.ReflectsIsomorphisms where
  reflects := by
    rintro ⟨M⟩ ⟨N⟩ k (hk : IsIso (derivedRestrict f k))
    obtain ⟨Q, l, r, hl, _, e⟩ := StableAbelian.roof k
    have := hl.isIso
    have hr : WeakEq r := h _ (CofCategory.sat _ (by
      rw [← derivedRestrict_ho, ← e, HoAction.comp]
      infer_instance))
    have : IsIso (ho l ≫ k) := by rw [e]; exact hr.isIso
    exact IsIso.of_isIso_comp_left (ho l) k

theorem LocalizesModules.of_lifts
    (surj : Function.Surjective f.obj)
    (local_restrict : ∀ N, (restrict f N).InvertsDenominators S)
    (extend : ∀ {M : DGModule A}, M.InvertsDenominators S → ∃ N, restrict f N = M)
    (lift : ∀ {M : DGModule A}, M.InvertsDenominators S →
      ∀ {N : DGModule B} (g : M ⟶ restrict f N), (∀ a, Function.Surjective (g.app a)) →
        ∃ (Q : DGModule B) (p : Q ⟶ N) (e : restrict f Q = M), (pull f).map p = eqToHom e ≫ g) :
    LocalizesModules S f := by
  have refl : ∀ {M N : DGModule B} (s : M ⟶ N),
      WeakEq ((pull f).map s) → WeakEq s := by
    intro M N s hs b
    obtain ⟨a, rfl⟩ := surj b
    exact hs a
  have := reflects_res refl
  have : (derivedRestrict f).functor.Full :=
    DGLocalization.full_of_lifts (pushPullAdj f) (homotopical_pull f) refl
      (fun _ hs g hg =>
        lift ((invertsDenominators_iff_weakEq hs).mpr (local_restrict _)) g ((epi_iff _).mp hg))
  rw [localizesModules_iff]
  refine ⟨faithful_of_full _, inferInstance, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨N⟩, ⟨e⟩⟩
    exact (invertsDenominators_iff_iso e.hom).mp (local_restrict N)
  · intro h
    obtain ⟨N, rfl⟩ := extend h
    exact ⟨.of N, ⟨Iso.refl _⟩⟩

end

end OAI.CategoryTheory.DG

/-! Module criterion for localization in the Morita setting. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open DGModule
open Limits

variable {A B : DG.DGCat} {S : Denominators A} {f : A ⟶ B}

theorem LocalizingCell.localizesModules (h : LocalizingCell S f) :
    LocalizesModules S f :=
  .of_lifts h.bijective.surjective (invertsDenominators_restrict h.inverts)
    h.extendModule h.liftModule

theorem LocalizesModules.weakEq_of_trivial (h : LocalizesModules S f)
    (triv : InvertsClasses S (𝟙 A)) : WeakEq f :=
  (DGCat.morita_iff f).mpr (h.equivalence_iff.mpr (fun M =>
    invertsDenominators_restrict triv M))

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

/-- A strict dg functor exhibits localization iff restriction identifies the derived category of
the target with the local modules. -/
theorem localizes_iff_modules : Localizes S (ho f) ↔ LocalizesModules S f := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := S.localizingCell_invert.extend f (invertsDerived_ho.mp h.inverts)
    rw [S.localizingCell_invert.localizesModules.comp_iff, ← DGCat.morita_iff,
        ← DGCat.weakEq_morita]
    exact CofCategory.sat _ (S.localizes_invert.isIso_of_fac h (ho_comp _ _).symm)
  · intro h
    obtain ⟨k, rfl⟩ := S.localizingCell_invert.extend f h.inverts
    rw [S.localizingCell_invert.localizesModules.comp_iff, ← DGCat.morita_iff,
      ← DGCat.weakEq_morita] at h
    have := h.isIso
    rw [ho_comp]
    exact S.localizes_invert.post (ho k)

theorem Localizes.modules (h : Localizes S (ho f)) : LocalizesModules S f :=
  localizes_iff_modules.mp h

theorem Localizes.fills (h : Localizes S (ho f)) : DGCat.SplitGenerates f :=
  (DGCat.splitGenerates_iff f).mpr h.modules.reflects

end

end OAI.CategoryTheory.DG

/-! An exact square over localization lets us test the unit of extension against restricted
localness. Hence a family of such squares giving joint generation implies localization at
the family (if the functor generates). -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits DGModule
set_option backward.isDefEq.respectTransparency false

variable {A B C D : DG.DGCat}

theorem DGModule.invertsDenominators_iUnion {I : Type*} (S : I → Denominators A) (M : DGModule A) :
    M.InvertsDenominators (⋃ i, S i) ↔ ∀ i, M.InvertsDenominators (S i) := by
  simp only [InvertsDenominators, Set.mem_iUnion]
  exact ⟨fun h i s hs => h _ ⟨i, hs⟩,
    fun h s ⟨i, hs⟩ => h i s hs⟩

theorem LocalizesModules.res_unit_iff {s : A ⟶ C} {t : A ⟶ B}
    {u : C ⟶ D} {v : B ⟶ D} {S : Denominators A} (l : LocalizesModules S t)
    (sq : BeckChevalley s t u v) {M : DGModule C} {N : DGModule D} {k : DerivedHom M (restrict u N)}
    (hk : UniversalArrow (derivedRestrict u) k) :
    IsIso (derivedRestrict s k) ↔ M.InvertsDenominators (S.image s) := by
  rw [← invertsDenominators_restrict_iff_image, ← l.unit_iff (sq.exact hk)]
  unfold square

  constructor
  · intro h
    infer_instance
  · intro h
    exact IsIso.of_isIso_comp_right _ (derivedCast sq.sq.w N)

variable {I : Type*} {X Y : I → DG.DGCat}
    {s : ∀ i, X i ⟶ C} {t : ∀ i, X i ⟶ Y i}
    {u : C ⟶ D} {v : ∀ i, Y i ⟶ D} {S : ∀ i, Denominators (X i)}

theorem LocalizesModules.of_family (l : ∀ i, LocalizesModules (S i) (t i))
    (sq : ∀ i, BeckChevalley (s i) (t i) u (v i))
    (gen : C.bundled.Generates (fun x : (Σ i, (X i).Obj) => (s x.1).obj x.2))
    (fills : DGCat.SplitGenerates u) :
    LocalizesModules (⋃ i, (S i).image (s i)) u := by
  apply LocalizesModules.of_unit ((DGCat.splitGenerates_iff _).mp fills)
  · intro N
    rw [invertsDenominators_iUnion]
    intro i
    refine invertsDenominators_restrict ?_ N
    rw [← invertsClasses_comp, (sq i).sq.w]
    exact (l i).inverts.post _
  · intro M N k hk
    rw [invertsDenominators_iUnion]
    exact ⟨fun _ i => ((l i).res_unit_iff (sq i) hk).mp inferInstance,
      fun h => (DGCat.generates_res_iff s).mp gen k
        (fun i => ((l i).res_unit_iff (sq i) hk).mpr (h i))⟩

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem Localizes.of_family (l : ∀ i, Localizes (S i) (ho (t i)))
    (sq : ∀ i, BeckChevalley (s i) (t i) u (v i))
    (gen : C.bundled.Generates (fun x : (Σ i, (X i).Obj) => (s x.1).obj x.2))
    (fills : DGCat.SplitGenerates u) :
    Localizes (⋃ i, (S i).image (s i)) (ho u) :=
  localizes_iff_modules.mpr (.of_family (fun i => (l i).modules) sq gen fills)

end

end OAI.CategoryTheory.DG

/-! Detect faithfulness on cohomology via descent of representables. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization
open DGModule Function

section
variable {A B : DG.DGCat}

/-- If a representable module is in the image of derived restriction, the functor is injective
on cohomology out of that object. -/
theorem faithful_of_representable (f : A ⟶ B) (x y₀ : A.Obj)
    (P : DGModule B) (e : Ho.of (corep x) ≅ Ho.of (restrict f P)) :
    Injective (mapH (f.map x y₀)) := by
  obtain ⟨a, ha⟩ := (universalArrow_corep f x).exists_desc e.hom
  have h : IsIso (homologySetHo.map ((derivedEval y₀).map e.hom)) := by infer_instance
  rw [← ha, HoAction.comp, Functor.map_comp, derivedEval_ho,
    homologySetHo, Ho.ext_map_ho, isIso_iff_bijective] at h
  exact Function.Injective.of_comp (f :=
    ⇑(ConcreteCategory.hom (homologySetHo.map ((derivedEval y₀).map ((derivedRestrict f).map a))))) h.1

end

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

abbrev column (P : Morita.Bimodule A B) (j : J) : DGModule A.toCategory :=
  ⟨P.underlying.left j, fun _ _ => P.unital.b ..⟩

private abbrev columnMap {P Q : Morita.Bimodule A B} (f : Morita.BimoduleMap P Q) (j : J) :
    DGLocalization.column P j ⟶ DGLocalization.column Q j :=
  ⟨fun i => f.app i j, fun _ _ => f.underlying.left_natural ..⟩

private def columnIso {P Q : Morita.Bimodule A B} (f : Morita.BimoduleMap P Q) (q : f.QuasiIso)
    (j : J) :
    Ho.of (DGLocalization.column P j) ≅ Ho.of (DGLocalization.column Q j) := by
  have : IsIso (ho (columnMap f j)) := (show WeakEq (columnMap f j) from fun i => q i j).isIso
  exact asIso (ho (columnMap f j))

theorem iso_column {P Q : Morita.Bimodule A B} (z : Morita.DerivedEquivalence P Q) (j : J) :
    Nonempty (Ho.of (DGLocalization.column P j) ≅ Ho.of (DGLocalization.column Q j)) := by
  induction z with
  | forward f q => exact ⟨columnIso f (q rfl) j⟩
  | backward f q => exact ⟨(columnIso f q j).symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩

theorem faithful_of_descent (g : Morita.DGFunctor A C) (k : Morita.DGFunctor C B)
    [(homotopical_pull g).lift.Full] [(homotopical_pull g).lift.Faithful]
    (P : Morita.Bimodule B C)
    (z : Morita.DerivedEquivalence ((Morita.toQuasiFunctor (A := A) (B := B) (show A.toCategory ⟶
            B.toCategory from g ≫ k)).bimodule ⊚ P)
      (Morita.toQuasiFunctor g).bimodule)
    (x y₀ : K) : Injective (mapH (k.map x y₀)) := by
  let e :
      Ho.of (restrict g (restrict k (DGLocalization.column P x))) ≅ Ho.of (restrict g (corep x)) :=
    (iso_column ((P.asRestriction _).trans z) x).some
  exact faithful_of_representable k x y₀ (DGLocalization.column P x)
    ((homotopical_pull g).lift.preimageIso e.symm)

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open DGModule DGLocalization

namespace DGLocalization

/-- Functor over the identity, presented as maps of complexes. -/
abbrev FunctorOverHom {I : Type} (A B : Morita.IndexedCategory I) :=
  FunctorOver A.toCategory B.toCategory (fun i => i)

variable {I : Type} {A B C : Morita.IndexedCategory I}

namespace FunctorOver

private abbrev next (g : FunctorOverHom A C) (k : FunctorOverHom C B) : FunctorOverHom A B :=
  FunctorOver.of (g.map ≫ k.map)

private theorem ext_aux {X Y : DG.DGCat} (w : X.Obj → Y.Obj) (k : X ⟶ Y)
    (h : k.obj = w) : ∃ k' : FunctorOver X Y w, k'.map = k := by
  subst w
  exact ⟨FunctorOver.of k, rfl⟩

private theorem inj :
    Function.Injective (@FunctorOver.map A.toCategory B.toCategory (fun i => i)) := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ e
  cases e; rfl

private theorem factors {T : Denominators A.toCategory} {g : FunctorOverHom A C}
    (cell : LocalizingCell T g.map)
    (f : FunctorOverHom A B) (h : InvertsClasses T f.map) :
    ∃ k : FunctorOverHom C B, f = next g k := by
  obtain ⟨k, hk⟩ := cell.extend f.map h
  obtain ⟨k, rfl⟩ :=
    @ext_aux C.toCategory B.toCategory (fun i => i) k (congrArg (fun f => f.obj) hk)
  exact ⟨k, inj hk.symm⟩

private theorem via (g : FunctorOverHom A C) (k : FunctorOverHom C B) {i j : I}
    (x : A.cohomHom i j) :
    (Morita.toQuasiFunctor k.map).mapCohomology ((Morita.toQuasiFunctor g.map).mapCohomology x) =
      (Morita.toQuasiFunctor (next g k).map).mapCohomology x := by
  rw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology g.map,
      Morita.toQuasiFunctor_cohomology]
  change _ = mapH ((k.val i j).comp (g.val i j)) x
  rw [mapH_comp]
  rfl

private theorem ff_iff (f : FunctorOverHom A B) :
    (Morita.toQuasiFunctor f.map).FullyFaithful ↔ DGCat.QuasiFullyFaithful f.map :=
  forall_congr' fun i => forall_congr' fun j => by
    rw [quasi_iff_total, ← funext (Morita.toQuasiFunctor_cohomology f.map i j)]

private theorem morita (f : FunctorOverHom A B) :
    (Morita.toQuasiFunctor f.map).FullyFaithful ↔
      (derivedRestrict f.map).functor.IsEquivalence := by
  rw [ff_iff, ← DGCat.morita_iff]
  exact ⟨fun ff => ⟨ff, ((DGCat.weakEq_morita _).mp (WeakEq.id B.toCategory)).2⟩, fun h => h.1⟩

variable [HasOreLocalization] {S : Set (Morita.EndFamily A)} {g : FunctorOverHom A C}

/-- Factoring a fraction localization through a cellular localization, the comparison is fully
faithful. -/
private theorem comparison (cell : LocalizingCell (familyDenoms S) g.map)
    (k : FunctorOverHom C B)
    (l : Morita.IsLocalization S (Morita.toQuasiFunctor (next g k).map)) :
    (Morita.toQuasiFunctor k.map).FullyFaithful := by
  have h := cell.localizesModules
  have := h.faithful
  have := h.full
  have inv := (invertsClasses_familyDenoms l.ore g.map).mp cell.inverts
  obtain ⟨P, path⟩ :=
    HasOreLocalization.fractions.some.extendAlong l (Morita.toQuasiFunctor g.map) inv
  intro i j
  refine ⟨?_, surjective_of_fraction l inv (FunctorOver.via g k) i j⟩
  rw [funext (Morita.toQuasiFunctor_cohomology k.map i j)]
  exact faithful_of_descent g.map k.map P.bimodule path.eqv i j

private theorem of_cell (ore : Morita.OreSystem S)
    (cell : LocalizingCell (familyDenoms S) g.map) :
    Morita.IsLocalization S (Morita.toQuasiFunctor g.map) := by
  obtain ⟨X, f, l⟩ := HasOreLocalization.strict ore
  obtain ⟨k, rfl⟩ := factors cell f ((invertsClasses_familyDenoms ore f.map).mpr l.inverts)
  exact (loc_comp_ff (comparison cell k l) (FunctorOver.via g k)).mpr l

theorem together (ore : Morita.OreSystem S)
    (cell : LocalizingCell (familyDenoms S) g.map) (f : FunctorOverHom A B) :
    LocalizesModules (familyDenoms S) f.map ↔ Morita.IsLocalization S
      (Morita.toQuasiFunctor f.map) := by
  constructor
  · intro m
    obtain ⟨k, rfl⟩ := factors cell f m.inverts
    exact (loc_comp_ff ((morita k).mpr
      ((cell.localizesModules.comp_iff k.map).mp m)) (FunctorOver.via g k)).mp (of_cell ore cell)
  · intro l
    obtain ⟨k, rfl⟩ := factors cell f ((invertsClasses_familyDenoms ore f.map).mpr l.inverts)
    exact (cell.localizesModules.comp_iff k.map).mpr
      ((morita k).mp (comparison cell k l))

end FunctorOver
end DGLocalization

variable [HasOreLocalization] {I : Type} {A B : Morita.IndexedCategory I}
  {S : Set (Morita.EndFamily A)}

theorem localizesModules_familyDenoms_iff (ore : Morita.OreSystem S) (f : FunctorOverHom A B) :
    LocalizesModules (familyDenoms S) f.map ↔ Morita.IsLocalization S
      (Morita.toQuasiFunctor f.map) :=
  FunctorOver.together (g := FunctorOver.of (familyDenoms S).localizationMap) ore
    (familyDenoms S).localizingCell_localizationMap f

open Limits
variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem localizes_familyDenoms_iff (ore : Morita.OreSystem S) (f : FunctorOverHom A B) :
    Localizes (familyDenoms S) (ho f.map) ↔ Morita.IsLocalization S (Morita.toQuasiFunctor f.map) :=
  localizes_iff_modules.trans (localizesModules_familyDenoms_iff ore f)

namespace DGLocalization

abbrev relabel {Y : DG.DGCat} (f : A.toCategory ⟶ Y) :
    FunctorOverHom A ((Morita.IndexedCategory.ofCategory Y).restrict f.obj) :=
  ⟨f.map, @f.map_comp, f.map_unit⟩

end DGLocalization

theorem localizes_familyDenoms_relabel {Y : DG.DGCat}
    (ore : Morita.OreSystem S) (f : A.toCategory ⟶ Y) :
    Localizes (familyDenoms S) (ho f) ↔
      DGCat.SplitGenerates f ∧ Morita.IsLocalization S (Morita.toQuasiFunctor (relabel f).map) := by
  by_cases h : DGCat.SplitGenerates f
  · let j : ((Morita.IndexedCategory.ofCategory Y).restrict f.obj).toCategory ⟶ Y :=
      (Morita.IndexedCategory.ofCategory Y).inclusionFunctor f.obj
    have hj : WeakEq j := ⟨fun _ _ => CochainMap.quasiIso_id _, h⟩
    have := hj.isIso
    rw [and_iff_right h, ← localizes_familyDenoms_iff ore]
    change Localizes _ (ho ((relabel f).map ≫ j)) ↔ _
    rw [ho_comp]
    refine ⟨fun l => ?_, fun l => l.post _⟩
    simpa using l.post (inv (ho j))
  · exact ⟨fun l => (h l.fills).elim, fun hh => (h hh.1).elim⟩

end

end OAI.CategoryTheory.DG
