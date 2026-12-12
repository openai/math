import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.FilteredDG.GradedCategory

/-!
Weak equivalences are essentially surjective at stage zero and quasi-isomorphisms on Hom complexes
at every stage.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat DG.DGCat.Subcomplexes

namespace FilteredCat

variable {c : GradingBounds}

namespace StageTest

abbrev homPiece (n : ℕ) {V : Cochain} (P : WeightFiltration V) : Bool → Bool → Subcomplex V
  | false,false | true,true => P.stage 0
  | false,true => P.stage n
  | true,false => Subcomplexes.bot _

lemma filteredMap_homPiece (n : ℕ) {V V' : Cochain} {P : WeightFiltration V}
    {Q : WeightFiltration V'} {f : V ⟶ V'}
    (h : PreservesFiltration P Q f) (i j : Bool) (x)
    (hx : x ∈ (homPiece n P i j).σ) : f x ∈ (homPiece n Q i j).σ := by
  cases i <;> cases j
  · exact h.mem (n := 0) (x := x) hx
  · exact h.mem (n := n) (x := x) hx
  · rw [show x = 0 from hx, map_zero]; exact zero_mem _
  · exact h.mem (n := 0) (x := x) hx

lemma homPiece_mul (A : FilteredCat c) (n : ℕ) (i j k : Bool) (a b d : A.Obj)
    (x : A.underlying.homComplex b d) (y : A.underlying.homComplex a b)
    (hx : x ∈ (homPiece n (A.filtration b d) j k).σ)
    (hy : y ∈ (homPiece n (A.filtration a b) i j).σ) :
    (A.underlying.comp a b d).e x y ∈ (homPiece n (A.filtration a d) i k).σ := by
  have H (u v : ℕ) := A.comp_mem (a := a) (b := b) (d := d)
    (m := u) (n := v) (x := x) (y := y)
  cases i <;> cases j <;> cases k
  · exact H 0 0 hx hy
  · exact H n 0 hx hy
  · rw [show x = 0 from hx, map_zero, LinearMap.zero_apply]; exact zero_mem _
  · change _ ∈ (A.filtration a d).F n
    simpa only [zero_add] using H 0 n hx hy
  · rw [show y = 0 from hy, map_zero]; exact zero_mem _
  · rw [show y = 0 from hy, map_zero]; exact zero_mem _
  · rw [show x = 0 from hx, map_zero, LinearMap.zero_apply]; exact zero_mem _
  · exact H 0 0 hx hy

abbrev slice (A : FilteredCat c) (n : ℕ) : Slice A.underlying (Bool × A.Obj) where
  obj := Prod.snd
  part p q := homPiece n (A.filtration p.2 q.2) p.1 q.1
  mul p q r x y := homPiece_mul A n p.1 q.1 r.1 p.2 q.2 r.2 x y
  unit := by rintro ⟨(_|_),a⟩ <;> exact A.unit_mem a

abbrev stageTest (c : GradingBounds) (n : ℕ) : FilteredCat c ⥤ DG.DGCat where
  obj A := (slice A n).cat
  map {A B} f :=
    (slice B n).lift ((slice A n).inclusion ≫ f.underlying)
      (Prod.map id f.underlying.obj) (fun _ => rfl)
      (fun p q x => filteredMap_homPiece n (f.filteredMap p.2 q.2) p.1 q.1 x.val x.property)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev inclCopy (A : FilteredCat c) (n : ℕ) (i : Bool) :
    (stageZero c).obj A ⟶ (stageTest c n).obj A :=
  (slice A n).lift ((HomSubcategory.stageZero c).incl.app A) (fun a => (i, a))
    (fun _ => rfl)
    (fun _ _ x => by cases i <;> exact x.property)

end StageTest

open StageTest

def StagewiseQuasi {A B : FilteredCat c} (f : A ⟶ B) : Prop :=
  ∀ a b n, ((f.filteredMap a b).stage n).QuasiIso

def EssSurj {A B : FilteredCat c} (f : A ⟶ B) : Prop :=
  DGCat.EssSurjH₀ ((stageZero c).map f)

private lemma quasi_bot {X Y : Cochain} (f : (Subcomplexes.bot X).S ⟶ (Subcomplexes.bot Y).S) :
    f.QuasiIso := by
  have eq (V : Cochain) (a b : (Subcomplexes.bot V).S) : a = b :=
    Subtype.ext ((show a.val = 0 from a.property).trans (show b.val = 0 from b.property).symm)
  have : IsIso f :=
    ⟨0, DFunLike.ext _ _ (fun _ => eq X ..), DFunLike.ext _ _ (fun _ => eq Y ..)⟩
  exact WeakEq.iso f

private lemma stagewiseQuasi_stageTest {A B : FilteredCat c} {f : A ⟶ B} (h : StagewiseQuasi f)
    (n : ℕ) :
    DGCat.QuasiFullyFaithful ((stageTest c n).map f) := by
  rintro ⟨(_|_),a⟩ ⟨(_|_),b⟩
  · exact h a b 0
  · exact h a b n
  · exact quasi_bot (X := A.underlying.homComplex a b)
      (Y := B.underlying.homComplex (f.underlying.obj a) (f.underlying.obj b)) _
  · exact h a b 0

private lemma essSurj_stageTest {A B : FilteredCat c} {f : A ⟶ B} (h : EssSurj f) (n : ℕ) :
    DGCat.EssSurjH₀ ((stageTest c n).map f) := by
  rintro ⟨i, b⟩
  obtain ⟨a, e⟩ := h b
  exact ⟨(i, a), e.map (quasiFunctor (inclCopy B n i))⟩

attribute [local instance] DGCat.relativeDK

abbrev weakEquivalenceTest (c : GradingBounds) : Option ℕ → (FilteredCat c ⥤ DG.DGCat)
  | none => stageZero c
  | some n => stageTest c n

lemma weakEq_iff_stageTests {A B : FilteredCat c} {f : A ⟶ B} :
    (StagewiseQuasi f ∧ EssSurj f) ↔ ∀ i, WeakEq ((weakEquivalenceTest c i).map f) := by
  constructor
  · rintro ⟨h,k⟩ (_|n)
    · exact ⟨fun a b => h a b 0, k⟩
    · exact ⟨stagewiseQuasi_stageTest h n, essSurj_stageTest k n⟩
  · intro h
    exact ⟨fun a b n => (h (some n)).1 (false, a) (true, b), (h none).2⟩

instance : Relative (FilteredCat c) where
  weakEq _ _ f := StagewiseQuasi f ∧ EssSurj f
  iso _ _ := weakEq_iff_stageTests.mpr fun _ => WeakEq.iso _
  three := {
    comp_mem := by
      intro _ _ _ f g hf hg
      refine weakEq_iff_stageTests.mpr fun i => ?_
      rw [Functor.map_comp]
      exact WeakEq.comp (weakEq_iff_stageTests.mp hf i) (weakEq_iff_stageTests.mp hg i)
    of_postcomp := by
      intro _ _ _ f g hg h
      refine weakEq_iff_stageTests.mpr fun i => ?_
      have hi := weakEq_iff_stageTests.mp h i
      rw [Functor.map_comp] at hi
      exact (WeakEq.left (weakEq_iff_stageTests.mp hg i)).mp hi
    of_precomp := by
      intro _ _ _ f g hf h
      refine weakEq_iff_stageTests.mpr fun i => ?_
      have hi := weakEq_iff_stageTests.mp h i
      rw [Functor.map_comp] at hi
      exact (WeakEq.right (weakEq_iff_stageTests.mp hf i)).mp hi
  }

lemma weakEq_iff {A B : FilteredCat c} (f : A ⟶ B) :
    WeakEq f ↔ (StagewiseQuasi f ∧ EssSurj f) := .rfl

lemma homotopical_weakEquivalenceTest (c : GradingBounds) (i : Option ℕ) :
    Homotopical (weakEquivalenceTest c i) :=
  fun _ _ _ h => weakEq_iff_stageTests.mp h i

lemma homotopical_stageZero (c : GradingBounds) : Homotopical (stageZero c) :=
  homotopical_weakEquivalenceTest c none

lemma weakEq_of_isIso {A B : FilteredCat c} (f : A ⟶ B) [IsIso (ho f)] : WeakEq f := by
  refine weakEq_iff_stageTests.mpr fun i => ?_
  let d := homotopical_weakEquivalenceTest c i
  have : IsIso (ho ((weakEquivalenceTest c i).map f)) := by
    rw [← d.map_ho, ← d.lift_map]
    infer_instance
  exact DGCat.dk_sat _

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

/-! ## Grading detects weak equivalences -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat DG.DGCat.Subcomplexes

attribute [local instance] DGCat.relativeDK

variable {V X : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration V)

abbrev sequence : ℕ ⥤ Cochain where
  obj n := (P.stage n).S
  map {_ _} f := submap _ _ (𝟙 V) (fun _ h => P.F_mono f.le h)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev tower : Cocone P.sequence where
  pt := V
  ι := {
    app := fun n => (P.stage n).inclusion
    naturality := fun _ _ _ => rfl }

def towerColimit : IsColimit P.tower :=
  colimitUnion _ (fun _ _ _ e => Subtype.ext e) (fun x => by
    obtain ⟨n, h⟩ := P.exhaustive x
    exact ⟨n, ⟨x, h⟩, rfl⟩)

abbrev short (n : ℕ) : ShortComplex Cochain :=
  ShortComplex.mk
    ((P.sequence).map (homOfLE (Nat.le_succ n)))
    (show (P.stage (n+1)).S ⟶ P.layer (n+1) from (P.lower (n+1)).projection)
    (DFunLike.ext _ _ fun x => (P.lower (n+1)).projection_eq_zero.mpr x.property)

lemma short_exact (n : ℕ) : (P.short n).ShortExact :=
  shortExact _
    (fun _ _ e => Subtype.ext (congrArg (fun x : (P.stage (n+1)).S => x.val) e))
    (P.lower (n+1)).range
    (fun x h => ⟨⟨x.val, (P.lower (n+1)).projection_eq_zero.mp h⟩, rfl⟩)

abbrev quotientMap (n : ℕ) : (P.stage n).S ⟶ P.layer n := (P.lower n).projection

instance : IsIso (P.quotientMap 0) :=
  (Chains.iso_iff _).mpr ⟨
    (injective_iff_map_eq_zero (P.quotientMap 0)).mpr
      (fun _ h => Subtype.ext ((P.lower 0).projection_eq_zero.mp h)), (P.lower 0).range⟩

lemma stage_iso (n : ℕ) (e : P.F n = ⊤) : IsIso (P.tower.ι.app n) :=
  (Chains.iso_iff _).mpr ⟨(P.stage n).uniq,
    fun x => ⟨⟨x,show x ∈ P.F n by rw [e]; trivial⟩,rfl⟩⟩

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
variable (h : PreservesFiltration P Q f)

abbrev sequence : P.sequence ⟶ Q.sequence where
  app := h.stage
  naturality _ _ _ := rfl

lemma weakEq_total (w : ∀ n, WeakEq (h.stage n)) : WeakEq f :=
  MorphismProperty.IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
    _ _ _ _ P.towerColimit Q.towerColimit h.sequence w f (fun _ => rfl)

lemma weakEq_top {n : ℕ} (e : P.F n = ⊤) (e' : Q.F n = ⊤) :
    WeakEq (h.stage n) ↔ WeakEq f := by
  have := P.stage_iso _ e
  have := Q.stage_iso _ e'
  exact (WeakEq.left (WeakEq.iso (Q.tower.ι.app n))).symm.trans
    (WeakEq.right (WeakEq.iso (P.tower.ι.app n)))

abbrev layer (n : ℕ) : P.layer n ⟶ Q.layer n :=
  fromQuot (P.lower n) (h.stage n ≫ Q.quotientMap n) (by
    intro x hx
    apply (Q.lower n).projection_eq_zero.mpr
    change f x.val ∈ (Q.below n).σ
    cases n with
    | zero => rw [show x.val = 0 from hx, map_zero]; exact zero_mem _
    | succ n => exact h.mem (n := n) (x := x.val) hx)

lemma quotientMap_layer (n : ℕ) :
    P.quotientMap n ≫ h.layer n = h.stage n ≫ Q.quotientMap n := rfl

lemma layer_zero : WeakEq (h.layer 0) ↔ WeakEq (h.stage 0) := by
  rw [← WeakEq.right (g := h.layer 0) (WeakEq.iso (P.quotientMap 0)), quotientMap_layer]
  exact WeakEq.left (WeakEq.iso _)

abbrev short (n : ℕ) : P.short n ⟶ Q.short n :=
  ShortComplex.homMk (h.stage n) (h.stage (n+1)) (h.layer (n+1)) rfl rfl

lemma weakEq_layer :
    (∀ n, WeakEq (h.layer n)) ↔ (∀ n, WeakEq (h.stage n)) := by
  constructor
  · intro w n
    induction n with
    | zero => exact h.layer_zero.mp (w 0)
    | succ n ih =>
      exact Chains.weakEq_middle (h.short n) (P.short_exact n) (Q.short_exact n)
        ih (w (n+1))
  · intro w n
    cases n with
    | zero => exact h.layer_zero.mpr (w 0)
    | succ n =>
      exact Chains.weakEq_right (h.short n) (P.short_exact n) (Q.short_exact n)
        (w n) (w (n+1))

lemma layer_gr (n : ℕ) :
    Sigma.ι P.layer n ≫ h.gr = h.layer n ≫ Sigma.ι Q.layer n := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := (P.lower n).range x
  exact h.gr_leadingTerm n x hx

lemma weakEq_gr : WeakEq h.gr ↔ ∀ n, WeakEq (h.stage n) :=
  (weakEq_sigma h.gr h.layer h.layer_gr).trans h.weakEq_layer

end PreservesFiltration

namespace WeightFiltration

variable (P : WeightFiltration V)

def bottom : P.gr ⟶ (P.stage 0).S :=
  Sigma.π P.layer 0 ≫ inv (P.quotientMap 0)

lemma bottom_zero (x hx) : P.bottom (P.leadingTerm 0 x hx) = ⟨x, hx⟩ := by
  have e : P.quotientMap 0 ≫ Sigma.ι P.layer 0 ≫ Sigma.π P.layer 0 ≫ inv (P.quotientMap 0) =
      𝟙 _ := by
    rw [← Category.assoc (Sigma.ι ..), Sigma.ι_π, dite_eq_left rfl]
    exact IsIso.hom_inv_id _
  exact DFunLike.congr_fun e ⟨x, hx⟩

lemma bottom_pos {n : ℕ} (h : n ≠ 0) (x hx) : P.bottom (P.leadingTerm n x hx) = 0 := by
  have e : Sigma.ι P.layer n ≫ Sigma.π P.layer 0 ≫ inv (P.quotientMap 0) = 0 := by
    rw [← Category.assoc, Sigma.ι_π, dite_eq_right h, zero_comp]
  exact DFunLike.congr_fun e ((P.lower n).projection ⟨x, hx⟩)

end WeightFiltration

namespace FilteredCat

variable {c d : GradingBounds}

namespace Grade

variable (A : FilteredCat c)

abbrev emb : (stageZero c).obj A ⟶ underlying A where
  obj := id
  map a b := (A.filtration a b).lead 0
  map_comp := by
    intro a b d x y
    exact (comp_leadingTerm A a b d 0 0 x.val y.val x.property y.property).symm
  map_unit _ := rfl

lemma bottom_mul {a b e : A.Obj} (x : gradedHom A b e) (y : gradedHom A a b) :
    (A.filtration a e).bottom ((comp A a b e).e x y) =
      (((stageZero c).obj A).comp a b e).e ((A.filtration b e).bottom x)
        ((A.filtration a b).bottom y) := by
  induction x using (A.filtration b e).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | lc m x hx =>
    induction y using (A.filtration a b).gr_induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | lc n y hy =>
      rewrite [comp_leadingTerm]
      by_cases hm : m = 0
      · subst m
        by_cases hn : n = 0
        · subst n
          rewrite [WeightFiltration.bottom_zero, WeightFiltration.bottom_zero, WeightFiltration.bottom_zero]
          rfl
        · rewrite [WeightFiltration.bottom_pos _ (by omega : 0+n ≠ 0), WeightFiltration.bottom_pos _ hn, map_zero]
          rfl
      · rewrite [WeightFiltration.bottom_pos _ (by omega : m+n ≠ 0), WeightFiltration.bottom_pos _ hm,
          map_zero, LinearMap.zero_apply]
        rfl

abbrev proj : underlying A ⟶ (stageZero c).obj A where
  obj := id
  map a b := (A.filtration a b).bottom
  map_comp := bottom_mul A
  map_unit a := (A.filtration a a).bottom_zero _ (A.unit_mem a)

end Grade

variable {A B : FilteredCat c}

lemma essSurj_total {f : A ⟶ B} (h : EssSurj f) : DGCat.EssSurjH₀ f.underlying := by
  intro b
  obtain ⟨a, e⟩ := h b
  exact ⟨a, e.map (quasiFunctor ((HomSubcategory.stageZero c).incl.app B))⟩

lemma homotopical_total (c : GradingBounds) : Homotopical (total c) :=
  fun _ _ f h => ⟨fun a b => (f.filteredMap a b).weakEq_total (h.1 a b), essSurj_total h.2⟩

def HasTrivialFiltration (A : FilteredCat c) : Prop :=
  ∀ a b n, (A.filtration a b).F n = ⊤

lemma trivialFiltration_cut (A : FilteredCat c) (h : c.cutoff = some 0) :
    HasTrivialFiltration A := by
  intro a b n
  exact top_unique (le_trans (le_of_eq ((A.fits a b).cut _ h).symm)
    ((A.filtration a b).F_mono (Nat.zero_le n)))

abbrev trivialFiltrationLift (h : HasTrivialFiltration B) : B.underlying ⟶ (stageZero c).obj B :=
  ((HomSubcategory.stageZero c).slice B).lift (𝟙 _) id (fun _ => rfl)
    (fun a b x => show x ∈ (B.filtration a b).F 0 by rw [h]; trivial)

lemma weakEq_trivialFiltration (ha : HasTrivialFiltration A) (hb : HasTrivialFiltration B)
    (f : A ⟶ B) : WeakEq f ↔ DGCat.DKEquivalence f.underlying := by
  refine ⟨fun w => homotopical_total c w, ?_⟩
  intro h
  constructor
  · intro a b n
    exact ((f.filteredMap a b).weakEq_top (ha _ _ _) (hb _ _ _)).mpr (h.1 a b)
  · intro b
    obtain ⟨a, e⟩ := h.2 b
    exact ⟨a, e.map (quasiFunctor (trivialFiltrationLift hb))⟩

lemma weakEq_grTotal (f : A ⟶ B) : WeakEq ((grTotal c).map f) ↔ WeakEq f := by
  constructor
  · rintro ⟨h, k⟩
    constructor
    · exact fun a b => (f.filteredMap a b).weakEq_gr.mp (h a b)
    · intro b
      obtain ⟨a, e⟩ := k b
      exact ⟨a, e.map (quasiFunctor (Grade.proj B))⟩
  · rintro ⟨h, k⟩
    constructor
    · exact fun a b => (f.filteredMap a b).weakEq_gr.mpr (h a b)
    · intro b
      obtain ⟨a, e⟩ := k b
      exact ⟨a, e.map (quasiFunctor (Grade.emb B))⟩

lemma homotopical_grTotal (c : GradingBounds) : Homotopical (grTotal c) :=
  fun _ _ f => (weakEq_grTotal f).mpr

lemma weakEq_grading {u : Weight} (h : ShiftAllowed c d u) (f : A ⟶ B) :
    WeakEq ((grading c d u h).map f) ↔ WeakEq f :=
  (weakEq_trivialFiltration (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ((grading c d u h).map f)).trans (weakEq_grTotal f)

lemma homotopical_grading (c d : GradingBounds) (u : Weight) (h : ShiftAllowed c d u) :
    Homotopical (grading c d u h) :=
  fun _ _ f => (weakEq_grading h f).mpr

lemma homotopical_firstGr : Homotopical firstGr := homotopical_grading ..

lemma homotopical_secondGr : Homotopical secondGr := homotopical_grading ..

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat DG.DGCat.Subcomplexes

variable {V X : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration V)

abbrev weightProj (w : Weight) : V ⟶ (P.weight w).S :=
  into _ (P.projector w) (P.component_mem w)

abbrev pieceIncl (n : ℕ) (w : Weight) :
    (P.piece n w).S ⟶ (P.stage n).S :=
  submap _ _ (𝟙 V) fun _ h => h.1

abbrev pieceProj (n : ℕ) (w : Weight) :
    (P.stage n).S ⟶ (P.piece n w).S :=
  submap _ _ (P.projector w) fun x h =>
    ⟨P.component_stage w (n := n) (x := x) h, P.component_mem ..⟩

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
  (p : PreservesFiltration P Q f)

lemma weakEq_weight (h : WeakEq f) (w : Weight) : WeakEq (p.weight w) := by
  refine weakEq_section h (P.weight w).inclusion (P.weightProj w)
    (Q.weight w).inclusion (Q.weightProj w) ?_ ?_ rfl ?_
  · exact DFunLike.ext _ _ fun x => Subtype.ext (P.component_of (w := w) x.property)
  · exact DFunLike.ext _ _ fun x => Subtype.ext (Q.component_of (w := w) x.property)
  · exact DFunLike.ext _ _ fun x => Subtype.ext (p.component w x).symm

lemma weakEq_piece {n : ℕ} (h : WeakEq (p.stage n)) (w : Weight) :
    WeakEq (p.piece n w) := by
  refine weakEq_section h (P.pieceIncl n w) (P.pieceProj n w)
    (Q.pieceIncl n w) (Q.pieceProj n w) ?_ ?_ rfl ?_
  · exact DFunLike.ext _ _ fun x => Subtype.ext (P.component_of (w := w) x.property.2)
  · exact DFunLike.ext _ _ fun x => Subtype.ext (Q.component_of (w := w) x.property.2)
  · exact DFunLike.ext _ _ fun x => Subtype.ext (p.component w x.val).symm

end PreservesFiltration

attribute [local instance] DGCat.relativeDK

namespace FilteredCat

variable {c : GradingBounds} (A : FilteredCat c)

lemma component_zero_mul {a b d : A.Obj}
    (x : A.underlying.homComplex b d) (y : A.underlying.homComplex a b) :
    (A.filtration a d).component 0 ((A.underlying.comp a b d).e x y) =
      (A.underlying.comp a b d).e ((A.filtration b d).component 0 x)
        ((A.filtration a b).component 0 y) := by
  induction x using (A.filtration b d).induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | weight u x hx =>
    induction y using (A.filtration a b).induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | weight v y hy =>
      have ht := A.comp_eigenspace hx hy
      by_cases e : u + v = 0
      · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := by
          have e₁ : u.1 + v.1 = 0 := congrArg Prod.fst e
          have e₂ : u.2 + v.2 = 0 := congrArg Prod.snd e
          constructor <;> apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
        rw [WeightFiltration.component_of _ hx, WeightFiltration.component_of _ hy]
        exact WeightFiltration.component_of _ ht
      rw [WeightFiltration.component_complementWeight _ ht e]
      by_cases e' : u = 0
      · have ev : v ≠ 0 := fun ev => e (by rw [e', ev]; rfl)
        rw [WeightFiltration.component_complementWeight _ hy ev, map_zero]
      · rw [WeightFiltration.component_complementWeight _ hx e', map_zero, LinearMap.zero_apply]

lemma component_zero_unit (a : A.Obj) :
    (A.filtration a a).component 0 (A.underlying.unit a) = A.underlying.unit a :=
  WeightFiltration.component_of _ (A.unit_eigenspace a)

abbrev weightZeroProj : A.underlying ⟶ (weightZero c).obj A where
  obj := id
  map a b := (A.filtration a b).weightProj 0
  map_comp x y := Subtype.ext (A.component_zero_mul x y)
  map_unit a := Subtype.ext (A.component_zero_unit a)

abbrev zeroPieceProj : (stageZero c).obj A ⟶ (zeroPiece c).obj A where
  obj := id
  map a b := (A.filtration a b).pieceProj 0 0
  map_comp x y := Subtype.ext (A.component_zero_mul x.val y.val)
  map_unit a := Subtype.ext (A.component_zero_unit a)

lemma homotopical_weightZero (c : GradingBounds) : Homotopical (weightZero c) := by
  intro A B f w
  constructor
  · exact fun a b => (f.filteredMap a b).weakEq_weight ((homotopical_total c w).1 a b) 0
  · intro b
    obtain ⟨a, e⟩ := (homotopical_total c w).2 b
    exact ⟨a, e.map (quasiFunctor B.weightZeroProj)⟩

lemma homotopical_zeroPiece (c : GradingBounds) : Homotopical (zeroPiece c) := by
  intro A B f w
  constructor
  · exact fun a b => (f.filteredMap a b).weakEq_piece (w.1 a b 0) 0
  · intro b
    obtain ⟨a, e⟩ := w.2 b
    exact ⟨a, e.map (quasiFunctor B.zeroPieceProj)⟩

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

/-! ## Constants and both adjunctions -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

open DG.DGCat

namespace WeightFiltration

abbrev constant (V : Cochain) : WeightFiltration V where
  weightOperator := 𝟙 V
  span := top_unique fun x _ => le_iSup (eigenspace (𝟙 V)) 0
    (mem_eigenspace.mpr (by rw [eigenvalue_zero, one_smul]; rfl))
  F _ := ⊤
  F_mono := fun _ _ _ => le_rfl
  exhaustive _ := ⟨0, trivial⟩
  stable := by intros; exact fun _ _ _ => trivial
  diff_mem := fun _ _ _ => trivial
  weightOperator_mem := fun _ _ _ => trivial

lemma constant_mem {V : Cochain} (x : V) : x ∈ (constant V).weightSpace 0 :=
  mem_eigenspace.mpr (by rw [eigenvalue_zero, one_smul]; rfl)

lemma constant_fits (V : Cochain) (c : GradingBounds) : (constant V).Fits c := by
  refine ⟨fun w hw => eigenspace_bot _ fun x => ?_, fun _ _ => rfl⟩
  exact component_complementWeight _ (constant_mem x) (fun e => hw (e ▸ c.zero_mem))

lemma eigenspace_zero {V : Cochain} {P : WeightFiltration V} {x : V} (h : x ∈ P.weightSpace 0) :
    P.weightOperator x = x := by rw [mem_eigenspace.mp h,eigenvalue_zero,one_smul]

lemma weightProj_weightOperator {V : Cochain} (P : WeightFiltration V) (x : V) :
    P.weightProj 0 (P.weightOperator x) = P.weightProj 0 x := by
  let h : PreservesFiltration P P P.weightOperator := ⟨fun _ => rfl, @P.weightOperator_mem⟩
  exact Subtype.ext ((h.component 0 x).trans (eigenspace_zero (P.component_mem ..)))

end WeightFiltration

namespace FilteredCat

abbrev constant (c : GradingBounds) : DG.DGCat ⥤ FilteredCat c where
  obj X := {
    underlying := X
    filtration := fun _ _ => WeightFiltration.constant _
    weightOperator_comp := fun _ _ _ _ _ => rfl
    weightOperator_unit := fun _ => rfl
    comp_mem := by intros; trivial
    unit_mem := fun _ => trivial
    fits := fun _ _ => WeightFiltration.constant_fits _ c
  }
  map f := ⟨f, fun _ _ => ⟨fun _ => rfl, fun _ _ _ => trivial⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

attribute [local instance] relativeDK

variable {c : GradingBounds}

def zeroPieceEquiv (X : DG.DGCat) (A : FilteredCat c) :
    ((constant c).obj X ⟶ A) ≃ (X ⟶ (zeroPiece c).obj A) where
  toFun f :=
    ((HomSubcategory.zeroPiece c).slice A).lift f.underlying f.underlying.obj (fun _ => rfl) fun a b x =>
      ⟨(f.filteredMap a b).mem (n := 0) (x := x) trivial,
        (f.filteredMap a b).eigenspace (WeightFiltration.constant_mem x)⟩

  invFun g := {
    underlying := g ≫ (HomSubcategory.zeroPiece c).incl.app A
    filteredMap := fun a b => {
      weightOperator := fun x => (WeightFiltration.eigenspace_zero (g.map a b x).property.2).symm
      mem := fun n x _ => (A.filtration _ _).F_mono (Nat.zero_le n) (g.map a b x).property.1
    }
  }
  left_inv _ := rfl
  right_inv _ := rfl

def weightZeroEquiv (A : FilteredCat c) (X : DG.DGCat) :
    ((weightZero c).obj A ⟶ X) ≃ (A ⟶ (constant c).obj X) where
  toFun g := {
    underlying := A.weightZeroProj ≫ g
    filteredMap := fun a b => {
      weightOperator := fun x => congrArg (g.map a b) ((A.filtration a b).weightProj_weightOperator x)
      mem := fun _ _ _ => trivial
    }
  }
  invFun f := (HomSubcategory.weightZero c).incl.app A ≫ f.underlying
  left_inv g :=
    DGCat.hom_ext (fun _ => rfl) fun a b =>
      DFunLike.ext _ _ fun x => congrArg (g.map a b)
        (Subtype.ext ((A.filtration a b).component_of x.property))
  right_inv f :=
    Map.ext (DGCat.hom_ext (fun _ => rfl) fun a b =>
      DFunLike.ext _ _ fun x => ((f.filteredMap a b).component 0 x).symm.trans
        (WeightFiltration.component_of _ (WeightFiltration.constant_mem _)))

def constantZeroPiece (c : GradingBounds) : constant c ⊣ zeroPiece c :=
  Adjunction.mkOfHomEquiv ⟨zeroPieceEquiv, fun _ _ => rfl, fun _ _ => rfl⟩

def weightZeroConstant (c : GradingBounds) : weightZero c ⊣ constant c :=
  Adjunction.mkOfHomEquiv ⟨weightZeroEquiv, fun _ _ => rfl, fun _ _ => rfl⟩

instance : (constant c).IsLeftAdjoint := (constantZeroPiece c).isLeftAdjoint

instance : (zeroPiece c).IsRightAdjoint := (constantZeroPiece c).isRightAdjoint

instance : (constant c).IsRightAdjoint := (weightZeroConstant c).isRightAdjoint

instance : (weightZero c).IsLeftAdjoint := (weightZeroConstant c).isLeftAdjoint

open MonoidalCategory

abbrev objs (c : GradingBounds) := total c ⋙ DGCat.objs

abbrev unitObj (c : GradingBounds) := (constant c).obj (𝟙_ DG.DGCat)

def point {A : FilteredCat c} (a : A.Obj) : unitObj c ⟶ A :=
  (zeroPieceEquiv (𝟙_ DG.DGCat) A).symm (DGCat.point a)

lemma unitObj_ext {A : FilteredCat c} {f g : unitObj c ⟶ A}
    (e : f.underlying.obj () = g.underlying.obj ()) : f = g :=
  Map.ext (DGCat.unit_ext e)

def objsRep : (FilteredCat.objs c).CorepresentableBy (unitObj c) where
  homEquiv :=
    { toFun := fun f => f.underlying.obj ()
      invFun := FilteredCat.point
      left_inv := fun _ => unitObj_ext rfl
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (FilteredCat.objs c).IsCorepresentable := FilteredCat.objsRep.isCorepresentable

instance : (FilteredCat.objs c).IsLeftAdjoint :=
  inferInstanceAs (weightZero c ⋙ DGCat.objs).IsLeftAdjoint

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
