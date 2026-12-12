import OAI.CategoryTheory.DG.DetectHomotopyColimits
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.FilteredDG.CofibrationsAndLifting

/-!
The underlying category and associated graded functors preserve homotopy colimits. Preservation by
tensoring reduces to the corresponding property for DG categories.
-/

/-! ## Isomorphism criterion -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace PreservesFiltration

variable {X Y : Cochain} {P : WeightFiltration X} {Q : WeightFiltration Y} {f : X ⟶ Y}
  (h : PreservesFiltration P Q f)

lemma stageIsoTotal (w : ∀ n, IsIso (h.stage n)) : IsIso f := by
  simp only [Chains.iso_iff] at *
  constructor
  · intro x y e
    obtain ⟨m, a⟩ := P.exhaustive x
    obtain ⟨n, b⟩ := P.exhaustive y
    exact congrArg Subtype.val ((w (max m n)).1
      (a₁ := ⟨x, P.F_mono (le_max_left _ _) a⟩)
      (a₂ := ⟨y, P.F_mono (le_max_right _ _) b⟩)
      (Subtype.ext e))
  · intro y
    obtain ⟨n, b⟩ := Q.exhaustive y
    obtain ⟨x, hx⟩ := (w n).2 ⟨y, b⟩
    exact ⟨x.val, congrArg Subtype.val hx⟩

lemma isoStageBack (w : ∀ n, IsIso (h.stage n))
    (g : Y ⟶ X) (e : g ≫ f = 𝟙 _) : PreservesFiltration Q P g := by
  have gf (y) : f (g y) = y := DFunLike.congr_fun e y
  have inj := ((Chains.iso_iff _).mp (h.stageIsoTotal w)).1
  constructor
  · intro y
    exact inj ((gf _).trans (by rw [h.weightOperator, gf]))
  · intro n y hy
    obtain ⟨x, hx⟩ := ((Chains.iso_iff _).mp (w n)).2 ⟨y, hy⟩
    rw [show g y = x.val from inj ((gf y).trans (congrArg Subtype.val hx).symm)]
    exact x.property

lemma isoGrStage (w : IsIso h.gr) (n : ℕ) : IsIso (h.stage n) := by
  have b := (Chains.iso_iff _).mp w
  have step (m) (x : X) (hx : x ∈ P.F m) (e : f x = 0) : x = 0 := by
    have dec (k) (hk : x ∈ P.F k) : x ∈ (P.below k).σ := by
      apply (P.leadingTerm_zero hk).mp
      apply b.1
      rw [h.gr_leadingTerm, map_zero]
      exact (Q.leadingTerm_zero (h.mem hk)).mpr (by rw [e]; exact zero_mem _)
    induction m with
    | zero => exact dec 0 hx
    | succ m ih => exact ih (dec (m + 1) hx)
  rw [Chains.iso_iff]
  refine ⟨fun {x y} e => Subtype.ext ?_, h.surjective_gr.mp b.2 n⟩
  exact sub_eq_zero.mp (step n _ (sub_mem x.property y.property)
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val e)))

end PreservesFiltration

namespace FilteredCat

open DG.DGCat

variable {c : GradingBounds} {A B : FilteredCat c}

lemma iso_of (f : A ⟶ B) (obj : Function.Bijective f.underlying.obj)
    (fib : ∀ {a b x y} (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) n,
      IsIso ((filteredMap_on f ha hb).stage n)) :
    IsIso f := by
  have : IsIso f.underlying := DGCat.iso_of _ obj
    (fun ha hb => PreservesFiltration.stageIsoTotal _ (fib ha hb))
  refine ⟨⟨inv f.underlying, ?_⟩, FilteredCat.hom_ext (IsIso.hom_inv_id _),
    FilteredCat.hom_ext (IsIso.inv_hom_id _)⟩
  intro x y
  have e (z) : f.underlying.obj ((inv f.underlying).obj z) = z := obj_congr (IsIso.inv_hom_id _) _
  exact PreservesFiltration.isoStageBack _ (fib (e x) (e y)) _
    ((on_comp (inv f.underlying) f.underlying rfl rfl (e x) (e y)).trans
      (on_congr (IsIso.inv_hom_id _) _ _ rfl rfl))

instance : (grTotal c).ReflectsIsomorphisms where
  reflects f h := FilteredCat.iso_of f (obj_bijective ((grTotal c).map f)) fun ha hb n =>
    (filteredMap_on f ha hb).isoGrStage (by rw [← on_grTotal]; infer_instance) n

end FilteredCat

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open ChangeBounds

namespace ChangeBounds.TruncationFamily

variable {c d : GradingBounds} (E : TruncationFamily c d) [d.AddClosed]
  (A : FilteredCat c)

lemma sectionMap_mul {a b k : A.Obj}
    (x : (E.obj A).underlying.homComplex b k) (y : (E.obj A).underlying.homComplex a b) :
    (E.fiber A a k).sectionMap (((E.obj A).underlying.comp a b k).e x y) =
      (A.underlying.comp a b k).e ((E.fiber A b k).sectionMap x)
        ((E.fiber A a b).sectionMap y) := by
  induction x using ((E.obj A).filtration b k).induction with
  | zero => simp
  | add _ _ h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | weight w x hx =>
    by_cases hw : w ∈ d.weights
    swap
    · rw [((E.obj A).fits b k).eq_zero_of_excluded hw hx]
      simp
    induction y using ((E.obj A).filtration a b).induction with
    | zero => simp
    | add _ _ h h' => simp only [map_add,h,h']
    | weight v y hy =>
      by_cases hv : v ∈ d.weights
      swap
      · rw [((E.obj A).fits a b).eq_zero_of_excluded hv hy]
        simp
      have h := (E.fiber A a k).leftInvOnWeights (GradingBounds.AddClosed.closed hw hv)
        (A.comp_eigenspace ((E.fiber A b k).preservesWeights.eigenspace hx)
          ((E.fiber A a b).preservesWeights.eigenspace hy))
      erw [(E.μ A).map_comp, (E.fiber A b k).split x, (E.fiber A a b).split y] at h
      exact h

abbrev sectionMap : (E.obj A).underlying ⟶ A.underlying where
  obj := id
  map a b := (E.fiber A a b).sectionMap
  map_comp := E.sectionMap_mul A
  map_unit a := by
    have h := (E.fiber A a a).leftInvOnWeights d.zero_mem (A.unit_eigenspace a)
    erw [(E.μ A).map_unit] at h
    exact h

lemma sectionMap_nat {B : FilteredCat c} (f : A ⟶ B) :
    (E.map f).underlying ≫ E.sectionMap B = E.sectionMap A ≫ f.underlying :=
  DGCat.hom_ext (fun _ => rfl) fun a b =>
    ((E.fiber A a b).section_square _ (E.square f a b)
      (f.filteredMap a b) ((E.obj A).fits a b)).symm

lemma sectionMap_comp : E.sectionMap A ≫ E.μ A = 𝟙 _ :=
  DGCat.hom_ext (fun _ => rfl) fun a b => (E.fiber A a b).section_comp

def sectionMapTotal :
    Retract (E.cast ⋙ FilteredCat.total d) (FilteredCat.total c) where
  i := ⟨E.sectionMap, fun A _ f => E.sectionMap_nat A f⟩
  r := ⟨E.μ, fun _ _ f => (E.natural f).symm⟩
  retract := NatTrans.ext (funext E.sectionMap_comp)

open FilteredCat

def sectionMapIncl (cut : d.cutoff = none) :
    Retract (E.cast ⋙ incl d) (incl c) where
  i :=
    { app := fun A => ⟨E.sectionMap A, fun a b => {
        weightOperator := WeightFiltration.preservesWeights_iff.mp (E.fiber A a b).preservesWeights
        mem := fun {n} => (E.fiber A a b).section_mem (GradingBounds.not_atCutoff cut n)
      }⟩
      naturality := fun A _ f => FilteredCat.hom_ext (E.sectionMap_nat A f) }
  r := E.reflectionMap
  retract := NatTrans.ext (funext fun A => FilteredCat.hom_ext (E.sectionMap_comp A))

def sectionMapStageZero (h : ¬ d.AtCutoff 0) :
    Retract (E.cast ⋙ FilteredCat.stageZero d) (FilteredCat.stageZero c) where
  i :=
    { app := fun A => ((HomSubcategory.stageZero c).slice A).lift
        ((HomSubcategory.stageZero d).incl.app (E.obj A) ≫ E.sectionMap A)
        id (fun _ => rfl)
        (fun a b x => (E.fiber A a b).section_mem h x.property)
      naturality := fun A _ f => DGCat.hom_ext (fun _ => rfl) fun a b =>
        CochainMap.eq_of_apply_eq fun x => Subtype.ext
          (DFunLike.congr_fun (DGCat.on_congr (E.sectionMap_nat A f)
            (a := a) (b := b) rfl rfl rfl rfl) x.val) }
  r :=
    { app := fun A => ((HomSubcategory.stageZero d).slice (E.obj A)).lift
        ((HomSubcategory.stageZero c).incl.app A ≫ E.μ A)
        id (fun _ => rfl)
        (fun a b x => (E.fiber A a b).filteredMap.mem (n := 0) x.property)
      naturality := fun _ _ f => DGCat.hom_ext (fun _ => rfl) fun a b =>
        CochainMap.eq_of_apply_eq fun x => Subtype.ext
          (DFunLike.congr_fun (DGCat.on_congr (E.natural f).symm
            (a := a) (b := b) rfl rfl rfl rfl) x.val) }
  retract := NatTrans.ext (funext fun A => DGCat.hom_ext (fun _ => rfl) fun a b =>
    CochainMap.eq_of_apply_eq fun x => Subtype.ext ((E.fiber A a b).split x.val))

end ChangeBounds.TruncationFamily

namespace FilteredCat

open DG.Homotopical.KeepsColimits

attribute [local instance] DGCat.relativeDK

lemma preservesHocolims_of_reflect
    {c : GradingBounds} {D : Type*} [Category* D] [Relative D] {F : FilteredCat c ⥤ D}
    (d : Homotopical F)
    (k : ((homotopical_reflect GradingBounds.full c).through d).KeepsColimits) :
    d.KeepsColimits :=
  of_section (incl c) (asIso (reflectionAdj c).counit) (preservesHocolims_reflect
      (GradingBounds.Tighter.full c)) d k

lemma preservesHocolims_stageZero_full : (homotopical_stageZero GradingBounds.full).KeepsColimits :=
  retract (stageZeroRetract GradingBounds.full) (homotopical_stageZero _) preservesHocolims_gr_full

variable (c : GradingBounds) [c.AddClosed]

lemma preservesHocolims_total : (homotopical_total c).KeepsColimits :=
  preservesHocolims_of_reflect _ (retract (TruncationFamily.reflect GradingBounds.full
        c).sectionMapTotal _ preservesHocolims_total_full)

lemma preservesHocolims_stageZero : (homotopical_stageZero c).KeepsColimits := by
  by_cases h : c.AtCutoff 0
  · obtain ⟨_ | n, e, hn⟩ := h
    · exact (transform_iff (homotopical_stageZero c) (homotopical_total c)
        (HomSubcategory.stageZero c).incl (fun A => WeakEq.iso (trivialFiltration_cut A e).stageZeroIso.hom)).mpr
        (preservesHocolims_total c)
    · omega
  · exact preservesHocolims_of_reflect _
      (retract ((TruncationFamily.reflect GradingBounds.full c).sectionMapStageZero h) _ preservesHocolims_stageZero_full)

lemma preservesHocolims_incl_of_unbounded (h : c.cutoff = none) :
    (homotopical_incl c).KeepsColimits := by
  have idKeeps : (homotopical_incl GradingBounds.full).KeepsColimits := by
    exact fun hf => Homotopical.keeps_of_preserves (T := 𝟭 (FilteredCat GradingBounds.full))
      (homotopical_incl GradingBounds.full) (fun _ _ _ hi => hi) hf
  intro _ _ _ _ _ hf
  exact preservesHocolims_of_reflect (homotopical_incl c)
    (retract ((TruncationFamily.reflect GradingBounds.full c).sectionMapIncl h) _ idKeeps) hf

variable [GradingBounds.UnboundedOrZero c.cutoff]

lemma preservesHocolims_grTotal : (homotopical_grTotal c).KeepsColimits := by
  rcases GradingBounds.UnboundedOrZero.cases (cut := c.cutoff) with h | h
  · exact Homotopical.KeepsColimits.comp (preservesHocolims_incl_of_unbounded c h)
      preservesHocolims_gr_full
  · exact (transform_iff (homotopical_stageZero c) (homotopical_grTotal c)
      (toGr c) (fun A => WeakEq.iso (trivialFiltration_cut A h).grIso.hom)).mp (preservesHocolims_stageZero c)

lemma preservesHocolims_incl : (homotopical_incl c).KeepsColimits :=
  of_detect (e := homotopical_grTotal GradingBounds.full) (fun f => (weakEq_grTotal f).mp)
    preservesHocolims_gr_full (homotopical_incl c) (preservesHocolims_grTotal c)

end FilteredCat

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

open DG.Homotopical.KeepsColimits

attribute [local instance] DGCat.relativeDK

lemma preservesHocolims_before_incl
    {D : Type*} [Category* D] [Relative D] {c : GradingBounds} {F : D ⥤ FilteredCat c}
    (d : Homotopical F)
    (k : (d.through (homotopical_incl c)).KeepsColimits) :
    d.KeepsColimits :=
  (transform_iff
    ((d.through (homotopical_incl c)).through (homotopical_reflect GradingBounds.full c)) d
    (Functor.whiskerLeft F (reflectionAdj c).counit)
    (fun _ => WeakEq.iso ((reflectionAdj c).counit.app _))).mp
      (Homotopical.KeepsColimits.comp k (preservesHocolims_reflect (GradingBounds.Tighter.full c)))

section Clear

variable (c d : GradingBounds) [c.AddClosed] [GradingBounds.UnboundedOrZero c.cutoff]

lemma preservesHocolims_grading_bigraded (u : Weight)
    (h : ShiftAllowed c GradingBounds.bigraded u) :
    (homotopical_grading _ _ _ h).KeepsColimits :=
  of_detect (G := total GradingBounds.bigraded) (e := homotopical_total GradingBounds.bigraded)
    (fun f => (weakEq_trivialFiltration (trivialFiltration_cut _ rfl) (trivialFiltration_cut _ rfl)
          f).mpr)
    (preservesHocolims_total GradingBounds.bigraded) (homotopical_grading _ _ _ h)
      (preservesHocolims_grTotal c)

lemma preservesHocolims_grading (u : Weight) (h : ShiftAllowed c d u) :
    (homotopical_grading _ _ _ h).KeepsColimits :=
  preservesHocolims_before_incl (homotopical_grading _ _ _ h) (Homotopical.KeepsColimits.comp
    (preservesHocolims_grading_bigraded c u (fun _ _ _ => Set.mem_univ _)) (preservesHocolims_incl GradingBounds.bigraded))

end Clear

lemma preservesHocolims_firstGr : homotopical_firstGr.KeepsColimits :=
  preservesHocolims_grading _ _ _ _

lemma preservesHocolims_secondGr : homotopical_secondGr.KeepsColimits :=
  preservesHocolims_grading _ _ _ _

lemma preservesHocolims_collapse (c : GradingBounds) : (homotopical_collapse c).KeepsColimits :=
  preservesHocolims_cast (GradingBounds.unfiltered_tighter c) (ChangeBounds.TruncationFamily.cut
      (by exact le_rfl))

lemma arrow_tighter : GradingBounds.arrow.Tighter GradingBounds.filtered where
  weights := le_rfl
  earlierCutoff := fun _ h => (GradingBounds.not_atCutoff rfl _ h).elim

variable (c : GradingBounds)

namespace WeightZeroBounds

abbrev target : GradingBounds := { GradingBounds.filtered with cutoff := c.cutoff }

variable {c}

lemma mem_weightZero {V : Cochain} {P : WeightFiltration V} (h : P.Fits (target c)) (x : V) :
    x ∈ P.weightSpace 0 := by
  induction x using P.induction with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | weight w x hx =>
    by_cases hw : w = 0
    · subst w; exact hx
    · rw [h.eq_zero_of_excluded hw hx]
      exact zero_mem _

variable (E : ChangeBounds.TruncationFamily c (target c))

def project : zeroPiece c ⟶ E.cast ⋙ stageZero (target c) where
  app A := ((HomSubcategory.stageZero _).slice (E.obj A)).lift
    ((HomSubcategory.zeroPiece c).incl.app A ≫ E.μ A) id (fun _ => rfl)
    (fun a b x => (E.fiber A a b).filteredMap.mem (n := 0) x.property.1)
  naturality _ _ f := DGCat.hom_ext (fun _ => rfl) fun a b =>
    CochainMap.eq_of_apply_eq fun x => Subtype.ext
      (DFunLike.congr_fun (DGCat.on_congr (E.natural f).symm
        (a := a) (b := b) rfl rfl rfl rfl) x.val)

instance (A : FilteredCat c) : IsIso ((project E).app A) := by
  refine DGCat.iso_of _ Function.bijective_id ?_
  rintro a b _ _ rfl rfl
  rw [Chains.iso_iff]
  let s := E.fiber A a b
  constructor
  · intro x y e
    exact Subtype.ext
      ((s.leftInvOnWeights (target c).zero_mem x.property.2).symm.trans
        ((congrArg s.sectionMap (congrArg Subtype.val e)).trans
          (s.leftInvOnWeights (target c).zero_mem y.property.2)))
  · intro y
    refine ⟨⟨s.sectionMap y.val, ?_, s.preservesWeights.eigenspace
          (mem_weightZero ((E.obj A).fits a b) y.val)⟩,
      Subtype.ext (s.split y.val)⟩
    change _ ∈ (A.filtration a b).F 0
    by_cases h : c.AtCutoff 0
    · rw [(A.fits a b).top h]
      trivial
    · exact s.section_mem h y.property

end WeightZeroBounds

end FilteredCat

end

/-! ## `FilteredCat` tensor continuous -/

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

attribute [local instance] DGCat.relativeDK
open DG.TensorExport MonoidalCategory

local notation "G" => grTotal GradingBounds.full

variable (c : GradingBounds)

instance : CofibrantUnit (FilteredCat c) where
  cofibrant := unitObj_cofibrant c

variable [m : (G).Monoidal]
include m

local instance relative_full : RelativeTensor (FilteredCat GradingBounds.full) :=
  relative_of_detect G (fun f => (weakEq_grTotal f).mp) (homotopical_grTotal _)

instance : RelativeTensor (FilteredCat c) :=
  relative_of_section (reflect GradingBounds.full c) (incl c)
    (asIso (reflectionAdj c).counit) (homotopical_reflect ..) (homotopical_incl c)

local instance continuous_full [ContinuousTensor DG.DGCat] :
    ContinuousTensor (FilteredCat GradingBounds.full) :=
  continuous_of_detect G (fun f => (weakEq_grTotal f).mp)
    (homotopical_grTotal _) preservesHocolims_gr_full

instance [ContinuousTensor DG.DGCat] : ContinuousTensor (FilteredCat c) :=
  continuous_of_section (reflect GradingBounds.full c) (incl c)
    (asIso (reflectionAdj c).counit) (homotopical_reflect ..)
    (preservesHocolims_reflect (GradingBounds.Tighter.full c))

variable (J : Type) [SmallCategory J] [IsFiltered J]

instance (x : FilteredCat c) : PreservesColimitsOfShape J (tensorLeft x) :=
  preserve_of_section (reflect GradingBounds.full c) (incl c)
    (asIso (reflectionAdj c).counit) J
    (preserve_of_detect G J (fun _ => inferInstance)) x

instance (x : FilteredCat c) : PreservesColimitsOfShape J (tensorRight x) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight x)

attribute [local instance] IsFiltered.isSifted
instance : PreservesColimitsOfShape J (tensor (FilteredCat c)) :=
  sifted_tensor

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
