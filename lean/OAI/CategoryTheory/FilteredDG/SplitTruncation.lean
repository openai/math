import OAI.CategoryTheory.FilteredDG.WeakEquivalences

/-!
Projecting onto the allowed weights and imposing a filtration cutoff give a split truncation of a
filtered complex.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open scoped Classical
open DG.DGCat DG.DGCat.Subcomplexes

variable {V X : Cochain}

def GradingBounds.AtCutoff (c : GradingBounds) (n : ℕ) : Prop := ∃ k, c.cutoff = some k ∧ k ≤ n

lemma GradingBounds.atCutoff_mono {c : GradingBounds} {n m : ℕ} (h : c.AtCutoff n) (e : n ≤ m) :
    c.AtCutoff m :=
  h.imp fun _ p => ⟨p.1, p.2.trans e⟩

namespace WeightFiltration

variable (P : WeightFiltration V) (d : GradingBounds)

def cutF (n : ℕ) : Submodule ℂ V :=
  if d.AtCutoff n then ⊤ else P.F n

lemma cut_eq {n : ℕ} (h : ¬ d.AtCutoff n) : P.cutF d n = P.F n := ite_eq_right h

lemma cut_top {n : ℕ} (h : d.AtCutoff n) : P.cutF d n = ⊤ := ite_eq_left h

lemma le_cut (n : ℕ) : P.F n ≤ P.cutF d n := by
  unfold cutF; split; exact le_top; exact le_rfl

abbrev cut : WeightFiltration V where
  weightOperator := P.weightOperator
  span := P.span
  F := P.cutF d
  F_mono := by
    intro n m h
    by_cases e : d.AtCutoff n
    · rw [cut_top _ _ (GradingBounds.atCutoff_mono e h)]
      exact le_top
    · rw [cut_eq _ _ e]
      exact (P.F_mono h).trans (P.le_cut d m)
  exhaustive := fun x => by
    obtain ⟨n, h⟩ := P.exhaustive x
    exact ⟨n, P.le_cut d n h⟩
  stable := by
    intro n
    unfold cutF
    split
    · intro _ _ _; trivial
    · exact P.stable n
  diff_mem := by
    intro n x
    unfold cutF
    split
    · intros; trivial
    · exact fun h => P.diff_mem h
  weightOperator_mem := by
    intro n x
    unfold cutF
    split
    · intros; trivial
    · exact fun h => P.weightOperator_mem h

lemma cutFits {c : GradingBounds} (pc : P.Fits c) (h : c.weights ⊆ d.weights) :
    (P.cut d).Fits d where
  mask w hw := pc.mask w (fun e => hw (h e))
  cut n e := P.cut_top d ⟨n, e, le_rfl⟩

lemma toCut : PreservesFiltration P (P.cut d) (𝟙 V) :=
  ⟨fun _ => rfl, fun n _ hx => P.le_cut d n hx⟩

lemma toCut_iso {n : ℕ} (h : ¬ d.AtCutoff n) :
    IsIso ((P.toCut d).stage n) := by
  apply (Chains.iso_iff _).mpr
  constructor
  · exact fun _ _ e => Subtype.ext (congrArg
      (fun x : ((P.cut d).stage n).S => x.val) e)
  · intro x
    have h' : x.val ∈ P.F n := by rw [← P.cut_eq d h]; exact x.property
    exact ⟨⟨x.val, h'⟩, rfl⟩

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
  (w : PreservesFiltration P Q f)
include w

lemma cut (d : GradingBounds) : PreservesFiltration (P.cut d) (Q.cut d) f where
  weightOperator := w.weightOperator
  mem := by
    intro n x
    change x ∈ P.cutF d n → _ ∈ Q.cutF d n
    unfold WeightFiltration.cutF
    split
    · intros; trivial
    · exact fun h => w.mem h

lemma cut_weakEq (d : GradingBounds) (h : ∀ n, WeakEq (w.stage n)) (n : ℕ) :
    WeakEq ((w.cut d).stage n) := by
  by_cases e : d.AtCutoff n
  · exact ((w.cut d).weakEq_top (P.cut_top d e) (Q.cut_top d e)).mpr
      (w.weakEq_total h)
  · have := P.toCut_iso d e
    have := Q.toCut_iso d e
    apply (WeakEq.right (WeakEq.iso ((P.toCut d).stage n))).mp
    change WeakEq (w.stage n ≫ ((Q.toCut d).stage n))
    exact WeakEq.comp (h n) (WeakEq.iso ((Q.toCut d).stage n))

end PreservesFiltration

namespace FilteredCat

variable (c d : GradingBounds)

lemma comp_cut (A : FilteredCat c) {a b r : A.Obj}
    {n m : ℕ} {x : A.underlying.homComplex b r} {y : A.underlying.homComplex a b} :
    x ∈ (A.filtration b r).cutF d n → y ∈ (A.filtration a b).cutF d m →
    (A.underlying.comp a b r).e x y ∈ (A.filtration a r).cutF d (n+m) := by
  by_cases e : d.AtCutoff (n+m)
  · rw [WeightFiltration.cut_top _ _ e]; intros; trivial
  have en : ¬ d.AtCutoff n := fun h => e (GradingBounds.atCutoff_mono h (by omega))
  have em : ¬ d.AtCutoff m := fun h => e (GradingBounds.atCutoff_mono h (by omega))
  rw [WeightFiltration.cut_eq _ _ en, WeightFiltration.cut_eq _ _ em, WeightFiltration.cut_eq _ _ e]
  exact fun hx hy => A.comp_mem hx hy

abbrev cut (h : c.weights ⊆ d.weights) : FilteredCat c ⥤ FilteredCat d where
  obj A := {
    underlying := A.underlying
    filtration := fun a b => (A.filtration a b).cut d
    weightOperator_comp := A.weightOperator_comp
    weightOperator_unit := A.weightOperator_unit
    comp_mem := fun _ _ _ _ _ _ _ hx hy => comp_cut c d A hx hy
    unit_mem := fun a => (A.filtration a a).le_cut d 0 (A.unit_mem a)
    fits := fun a b => (A.filtration a b).cutFits d (A.fits a b) h }
  map f := ⟨f.underlying, fun a b => (f.filteredMap a b).cut d⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev stageZeroCut (h : c.weights ⊆ d.weights) (A : FilteredCat c) :
    (stageZero c).obj A ⟶ (stageZero d).obj ((cut c d h).obj A) where
  obj := id
  map a b := ((A.filtration a b).toCut d).stage 0
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma homotopical_cut (h : c.weights ⊆ d.weights) : Homotopical (cut c d h) := by
  intro A B f w
  constructor
  · exact fun a b => (f.filteredMap a b).cut_weakEq d (w.1 a b)
  · intro b
    obtain ⟨a, e⟩ := w.2 b
    exact ⟨a, e.map (quasiFunctor (stageZeroCut c d h B))⟩

abbrev collapse : FilteredCat c ⥤ FilteredCat c.unfiltered := cut _ _ (fun _ h => h)

lemma homotopical_collapse : Homotopical (collapse c) := homotopical_cut ..

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG.FilteredCat

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory DG OAI.Algebra.BigradedComplex BigradedDG
attribute [local instance] DGCat.relativeDK

variable {c : GradingBounds}

lemma weakEq_iff_of_cut (hc : c.cutoff = some 0) {A B : FilteredCat c} (f : A ⟶ B) :
    WeakEq f ↔ WeakEq f.underlying := by
  refine ⟨fun w => homotopical_total c w, fun w => ?_⟩
  have e (X : FilteredCat c) (a b : X.Obj) (n : ℕ) : (X.filtration a b).F n = ⊤ := by
    have k := (X.filtration a b).F_mono (Nat.zero_le n)
    rw [(X.fits a b).cut 0 hc] at k
    exact top_unique k
  constructor
  · exact fun a b _ => ((f.filteredMap a b).weakEq_top (e ..) (e ..)).mpr (w.1 a b)
  intro b
  let lift : B.underlying ⟶ (stageZero c).obj B :=
    ((HomSubcategory.stageZero c).slice B).lift (𝟙 _) id (fun _ => rfl)
      (fun i j _ => by
        change _ ∈ (B.filtration i j).F 0
        rw [e]; trivial)
  obtain ⟨a, h⟩ := w.2 b
  exact ⟨a, h.map (DGCat.quasiFunctor lift)⟩

lemma weakEq_bigraded_iff {A B : FilteredCat GradingBounds.bigraded} (f : A ⟶ B) :
    WeakEq f ↔ WeakEq f.underlying := weakEq_iff_of_cut rfl f

end

end OAI.CategoryTheory.FilteredDG.FilteredCat

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}

namespace GradingBounds

def EarlierCutoff (d c : GradingBounds) : Prop := ∀ ⦃n⦄, c.AtCutoff n → d.AtCutoff n

structure Tighter (d c : GradingBounds) : Prop where
  weights : d.weights ⊆ c.weights
  earlierCutoff : d.EarlierCutoff c

lemma Tighter.full (c : GradingBounds) : c.Tighter GradingBounds.full :=
  ⟨fun _ _ => trivial, by rintro _ ⟨_, h, _⟩; cases h⟩

end GradingBounds

lemma WeightFiltration.Fits.top {P : WeightFiltration X} (h : P.Fits c) {n} (hn : c.AtCutoff n) :
    P.F n = ⊤ := by
  obtain ⟨i, hi, hle⟩ := hn
  exact top_unique ((h.cut i hi).symm.le.trans (P.F_mono hle))

lemma WeightFiltration.Fits.eq_zero_of_excluded {P : WeightFiltration X} (h : P.Fits c) {w x}
    (hw : w ∉ c.weights) (hx : x ∈ P.weightSpace w) : x = 0 := by
  rwa [h.mask w hw] at hx

lemma WeightFiltration.Fits.looser {P : WeightFiltration X} (h : P.Fits d)
    (hd : d.Tighter c) : P.Fits c :=
  ⟨fun w hw => h.mask w (fun hm => hw (hd.weights hm)),
    fun n he => h.top (hd.earlierCutoff ⟨n, he, le_rfl⟩)⟩

lemma WeightFiltration.PreservesWeights.eigenspace {P : WeightFiltration X} {Q : WeightFiltration Y}
    {f : X ⟶ Y} (h : P.PreservesWeights Q f)
    {w x} (hx : x ∈ P.weightSpace w) : f x ∈ Q.weightSpace w := by
  rw [mem_eigenspace, ← preservesWeights_iff.mp h, mem_eigenspace.mp hx, map_smul]

lemma WeightFiltration.PreservesWeights.comp {P : WeightFiltration X} {Q : WeightFiltration Y}
    {R : WeightFiltration Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : P.PreservesWeights Q f) (k : Q.PreservesWeights R g) :
    P.PreservesWeights R (f ≫ g) := by
  unfold PreservesWeights
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

/-- Quotient preserving information within c. -/
structure SplitTruncation (c : GradingBounds) (P : WeightFiltration X)
    (Q : WeightFiltration Y) where
  proj : X ⟶ Y
  filteredMap : PreservesFiltration P Q proj
  sectionMap : Y ⟶ X
  split : ∀ y, proj (sectionMap y) = y
  preservesWeights : Q.PreservesWeights P sectionMap
  section_mem : ∀ ⦃n⦄, ¬ c.AtCutoff n → ∀ ⦃y⦄, y ∈ Q.F n → sectionMap y ∈ P.F n
  leftInvOnWeights : ∀ ⦃w⦄, w ∈ c.weights → ∀ ⦃x⦄, x ∈ P.weightSpace w → sectionMap (proj x) = x

namespace SplitTruncation

abbrev refl (c : GradingBounds) (P : WeightFiltration X) : SplitTruncation c P P where
  proj := 𝟙 _
  filteredMap := PreservesFiltration.id P
  sectionMap := 𝟙 _
  split _ := rfl
  preservesWeights := rfl
  section_mem := fun _ _ _ h => h
  leftInvOnWeights := fun _ _ _ _ => rfl

variable {P : WeightFiltration X} {Q : WeightFiltration Y} {R : WeightFiltration Z}
  (s : SplitTruncation c P Q)

lemma section_comp : s.sectionMap ≫ s.proj = 𝟙 _ := DFunLike.ext _ _ s.split

lemma onto : Function.Surjective s.proj := fun y => ⟨_, s.split y⟩

abbrev trans (t : SplitTruncation c Q R) : SplitTruncation c P R where
  proj := s.proj ≫ t.proj
  filteredMap := s.filteredMap.comp t.filteredMap
  sectionMap := t.sectionMap ≫ s.sectionMap
  preservesWeights := t.preservesWeights.comp s.preservesWeights
  split z := (congrArg t.proj (s.split _)).trans (t.split z)
  section_mem := fun _ h _ hz => s.section_mem h (t.section_mem h hz)
  leftInvOnWeights := fun _ h _ hx => (congrArg s.sectionMap (t.leftInvOnWeights h (s.filteredMap.eigenspace hx))).trans (s.leftInvOnWeights h hx)

lemma filteredMap_desc {f : X ⟶ Z} (hf : PreservesFiltration P R f) (h : R.Fits c) :
    PreservesFiltration Q R (s.sectionMap ≫ f) where
  weightOperator := WeightFiltration.preservesWeights_iff.mp (s.preservesWeights.comp (WeightFiltration.preservesWeights_of_filteredMap hf))
  mem := by
    intro n y hy
    by_cases k : c.AtCutoff n
    · rw [h.top k]; trivial
    exact hf.mem (s.section_mem k hy)

lemma desc_proj {f : X ⟶ Z} (hf : PreservesFiltration P R f) (h : R.Fits c) (x : X) :
    f (s.sectionMap (s.proj x)) = f x := by
  induction x using P.induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | weight w x hx =>
    by_cases k : w ∈ c.weights
    · rw [s.leftInvOnWeights k hx]
    exact (h.eq_zero_of_excluded k (hf.eigenspace (s.preservesWeights.eigenspace
            (s.filteredMap.eigenspace hx)))).trans
      (h.eq_zero_of_excluded k (hf.eigenspace hx)).symm

lemma weight_iso {w} (hw : w ∈ c.weights) : IsIso (s.filteredMap.weight w) := by
  refine (Chains.iso_iff _).mpr ⟨fun x y h => ?_, ?_⟩
  · apply Subtype.ext
    rw [← s.leftInvOnWeights hw x.property, ← s.leftInvOnWeights hw y.property]
    exact congrArg (fun z => s.sectionMap z.val) h
  intro y
  exact ⟨⟨_, s.preservesWeights.eigenspace y.property⟩, Subtype.ext (s.split _)⟩

lemma piece_iso {w n} (hw : w ∈ c.weights) (hn : ¬ c.AtCutoff n) :
    IsIso (s.filteredMap.piece n w) := by
  refine (Chains.iso_iff _).mpr ⟨fun x y h => ?_, ?_⟩
  · apply Subtype.ext
    rw [← s.leftInvOnWeights hw x.property.2, ← s.leftInvOnWeights hw y.property.2]
    exact congrArg (fun z => s.sectionMap z.val) h
  intro y
  exact ⟨⟨_, s.section_mem hn y.property.1, s.preservesWeights.eigenspace y.property.2⟩,
    Subtype.ext (s.split _)⟩

abbrev convolution {P' : WeightFiltration U} {Q' : WeightFiltration V}
    (t : SplitTruncation c P' Q') :
    SplitTruncation c (P.convolution P') (Q.convolution Q') where
  proj := s.proj ⊗ₘ t.proj
  filteredMap := s.filteredMap.convolution t.filteredMap
  sectionMap := s.sectionMap ⊗ₘ t.sectionMap
  preservesWeights := s.preservesWeights.convolution t.preservesWeights
  split := DFunLike.congr_fun (show (s.sectionMap ⊗ₘ t.sectionMap) ≫ (s.proj ⊗ₘ t.proj) = 𝟙 _ from by
    rw [tensorHom_comp_tensorHom, s.section_comp, t.section_comp, id_tensorHom_id])
  section_mem := by
    intro n k z hz
    have down (i) (h : i ≤ n) : ¬ c.AtCutoff i := fun hn => k (GradingBounds.atCutoff_mono hn h)
    exact WeightFiltration.map_mem_convolution (P := Q) (Q := Q') (P' := P) (Q' := P')
      (f := s.sectionMap) (g := t.sectionMap)
      (fun i h _ hx => s.section_mem (down i h) hx)
      (fun i h _ hx => t.section_mem (down i h) hx) z hz
  leftInvOnWeights := by
    intro w hw z hz
    refine P.convolution_eigenspace_induction P' w
      (motive := fun z => (s.sectionMap ⊗ₘ t.sectionMap) ((s.proj ⊗ₘ t.proj) z) = z)
      (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) ?_ z hz
    intro u v e x y hx hy
    subst w
    change (product X U).e (s.sectionMap (s.proj x)) (t.sectionMap (t.proj y)) = _
    rw [s.leftInvOnWeights (c.lower (show u ≤ u+v by constructor <;> simp) hw) hx,
      t.leftInvOnWeights (c.lower (show v ≤ u+v by constructor <;> simp) hw) hy]

end SplitTruncation

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

open scoped Classical

namespace WeightFiltration
variable (P : WeightFiltration X)

lemma eq_of_component {x y} (h : ∀ w, P.component w x = P.component w y) :
    x = y := by
  obtain ⟨s, hs⟩ := P.component_total x
  obtain ⟨t, ht⟩ := P.component_total y
  rw [← hs (s ∪ t) Finset.subset_union_left,
    ← ht (s ∪ t) Finset.subset_union_right]
  simp only [h]

variable (c : GradingBounds)

private lemma select_exists (x) :
    ∃ y, ∀ w, P.component w y = if w ∈ c.weights then P.component w x else 0 := by
  induction x using P.induction with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u+v, fun w => by rw [map_add, map_add, hu, hv]; split <;> simp⟩
  | weight v x hv =>
    by_cases k : v ∈ c.weights
    · refine ⟨x, fun w => ?_⟩
      split
      · rfl
      · exact P.component_complementWeight hv (by rintro rfl; contradiction)
    · refine ⟨0, fun w => ?_⟩
      rw [map_zero]
      split
      · exact (P.component_complementWeight hv (by rintro rfl; contradiction)).symm
      · rfl

private def truncateWeightsAux : X →ₗ[ℂ] X where
  toFun x := (P.select_exists c x).choose
  map_add' x y := by
    apply P.eq_of_component
    intro w
    rw [map_add, (P.select_exists c x).choose_spec w,
      (P.select_exists c y).choose_spec w, (P.select_exists c _).choose_spec w,
      map_add]
    split <;> simp
  map_smul' r x := by
    apply P.eq_of_component
    intro w
    rw [map_smul, (P.select_exists c _).choose_spec w,
      (P.select_exists c x).choose_spec w, map_smul]
    split <;> simp

private abbrev WeightProjectionFamily :=
  ∀ {X : Cochain}, WeightFiltration X → GradingBounds → X →ₗ[ℂ] X

private def truncateWeightsChoice : {f : WeightProjectionFamily // @f = @truncateWeightsAux} :=
  Classical.choice ⟨⟨@truncateWeightsAux, rfl⟩⟩

def truncateWeights : X →ₗ[ℂ] X :=
  truncateWeightsChoice.val P c

lemma component_truncateWeights (x w) :
    P.component w (P.truncateWeights c x) =
      if w ∈ c.weights then P.component w x else 0 := by
  rw [truncateWeights, truncateWeightsChoice.property]
  exact (P.select_exists c x).choose_spec w

lemma truncateWeights_stable (L : Submodule ℂ X)
    (hL : ∀ x ∈ L, P.weightOperator x ∈ L)
    {x} (hx : x ∈ L) : P.truncateWeights c x ∈ L := by
  obtain ⟨s, hs⟩ := P.component_total (P.truncateWeights c x)
  rw [← hs s Finset.Subset.rfl]
  refine L.sum_mem fun w _ => ?_
  rw [component_truncateWeights]
  split
  · exact P.component_stable L hL w hx
  · exact zero_mem _

def weightTrunc : X ⟶ X where
  map := P.truncateWeights c
  preservesDegree i _ := P.truncateWeights_stable c (X.G i) (fun _ h => P.weightOperator.preservesDegree h)
  comm x := by
    apply P.eq_of_component
    intro w
    have q t : P.component w (X.d t) = X.d (P.component w t) := (P.projector w).comm t
    rw [component_truncateWeights, q, q, component_truncateWeights]
    split <;> simp

lemma component_weightTrunc (x w) : P.component w (P.weightTrunc c x) =
    if w ∈ c.weights then P.component w x else 0 :=
  P.component_truncateWeights c x w

lemma weightTrunc_of {x w} (hw : w ∈ c.weights) (hx : x ∈ P.weightSpace w) :
    P.weightTrunc c x = x := by
  apply P.eq_of_component
  intro v
  rw [component_weightTrunc]
  split
  · rfl
  · exact (P.component_complementWeight hx (by rintro rfl; contradiction)).symm

lemma weightTrunc_of_not {x w} (hw : w ∉ c.weights) (hx : x ∈ P.weightSpace w) :
    P.weightTrunc c x = 0 := by
  apply P.eq_of_component
  intro v
  rw [component_weightTrunc, map_zero]
  split
  · exact P.component_complementWeight hx (by rintro rfl; contradiction)
  · rfl

lemma weightTrunc_filteredMap : PreservesFiltration P P (P.weightTrunc c) where
  weightOperator x := by
    apply P.eq_of_component
    intro w
    have h : PreservesFiltration P P P.weightOperator :=
      ⟨fun _ => rfl, fun _ _ h => P.weightOperator_mem h⟩
    rw [component_weightTrunc, h.component, h.component, component_weightTrunc]
    split <;> simp
  mem := fun n _ h => P.truncateWeights_stable c (P.F n) (fun _ h => P.weightOperator_mem h) h

lemma weightTrunc_twice (x) : P.weightTrunc c (P.weightTrunc c x) = P.weightTrunc c x :=
  P.eq_of_component fun w => by rw [component_weightTrunc,component_weightTrunc]; split <;> rfl

open DG.DGCat.Subcomplexes BigradedDG.Subquotient

def allowedPart : Subcomplex X where
  σ := LinearMap.range (P.weightTrunc c).map
  graded i := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hom_proj (P.weightTrunc c) i x⟩
  d_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (P.weightTrunc c).comm x⟩

def allowedPartProj : X ⟶ (P.allowedPart c).S :=
  into (P.allowedPart c) (P.weightTrunc c) fun x => ⟨x, rfl⟩

lemma weightTrunc_allowedPart (x : (P.allowedPart c).S) : P.weightTrunc c x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [←hy]
  exact P.weightTrunc_twice c y

lemma weightOperator_allowedPart (x) (hx : x ∈ (P.allowedPart c).σ) :
    P.weightOperator x ∈ (P.allowedPart c).σ := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (P.weightTrunc_filteredMap c).weightOperator y⟩

section
variable (S : Subcomplex X) (h : ∀ x ∈ S.σ, P.weightOperator x ∈ S.σ)

abbrev part : WeightFiltration S.S where
  weightOperator := submap S S P.weightOperator h
  span := by
    apply top_unique
    intro x hx
    clear hx
    induction x using P.stable_induction S.σ h with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | weight w x hx =>
      exact le_iSup (eigenspace (submap S S P.weightOperator h)) w
        (mem_eigenspace.mpr (Subtype.ext (mem_eigenspace.mp hx)))
  F n := (P.F n).comap S.inclusion.map
  F_mono := fun _ _ e => Submodule.comap_mono (P.F_mono e)
  exhaustive x := P.exhaustive x.val
  stable := by
    intro n i x hx
    change (S.inclusion _) ∈ P.F n
    rw [hom_proj]
    exact P.stable n i _ hx
  diff_mem := fun _ x k => P.diff_mem (x := x.val) k
  weightOperator_mem := fun _ x k => P.weightOperator_mem (x := x.val) k

lemma part_filteredMap : PreservesFiltration (P.part S h) P S.inclusion :=
  ⟨fun _ => rfl, fun _ _ => id⟩

end

abbrev restrictWeights : WeightFiltration (P.allowedPart c).S :=
  P.part (P.allowedPart c) (P.weightOperator_allowedPart c)

/-- The reflected flag. -/
abbrev trim := (P.restrictWeights c).cut c

lemma trim_fits : (P.trim c).Fits c where
  mask w hw := by
    apply le_bot_iff.mp
    intro x hx
    exact Subtype.ext ((P.weightTrunc_allowedPart c x).symm.trans (P.weightTrunc_of_not c hw
      ((P.part_filteredMap _ (P.weightOperator_allowedPart c)).eigenspace hx)))
  cut n hn := (P.restrictWeights c).cut_top c ⟨n, hn, le_rfl⟩

abbrev splitTruncation : SplitTruncation c P (P.trim c) where
  proj := P.allowedPartProj c
  filteredMap := {
    weightOperator := fun x => Subtype.ext ((P.weightTrunc_filteredMap c).weightOperator x)
    mem := fun n _ h => (P.restrictWeights c).le_cut c n ((P.weightTrunc_filteredMap c).mem h)
  }
  sectionMap := (P.allowedPart c).inclusion
  split x := Subtype.ext (P.weightTrunc_allowedPart c x)
  preservesWeights := rfl
  section_mem := by
    intro n k x hx
    change x ∈ (P.restrictWeights c).cutF c n at hx
    rw [cut_eq _ _ k] at hx
    exact hx
  leftInvOnWeights := fun _ hw _ hx => P.weightTrunc_of c hw hx

end WeightFiltration

end

end OAI.CategoryTheory.FilteredDG
