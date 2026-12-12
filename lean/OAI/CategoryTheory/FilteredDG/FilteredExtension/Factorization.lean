import OAI.CategoryTheory.DG.DGCat.CofibrantBaseChange
import OAI.CategoryTheory.FilteredDG.FilteredExtension.ArrowFiltration

/-!
An arity-one cohomological gap gives a two-stage model with bounds in weight $(1,0)$. A compatible
second lift factors the original map through a filtered comparison.
-/

/-! ## Fiber-sharpness -/

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits MonoidalCategory Category DG FilteredCat DG.SplitDiagram
  OAI.Algebra.BigradedComplex BigradedDG
open MorphismProperty

attribute [local instance] DGCat.relativeDK SubsetDiagram.trivialFib_mul
  SubsetDiagram.trivialFib_base

variable {J I : Type} [SmallCategory J] [HasProjections J] [Finite I]

/-- Isomorphisms on fibers. -/
def HomIso {A B : DG.DGCat} (f : A ⟶ B) : Prop :=
  ∀ a b, IsIso (C := Cochain) (f.map a b)

lemma homIso_of_isIso {A B : DG.DGCat} (f : A ⟶ B) [IsIso f] : HomIso f :=
  fun _ _ => DGCat.on_isIso f rfl rfl

lemma HomIso.comp {A B C : DG.DGCat} {f : A ⟶ B} {g : B ⟶ C}
    (hf : HomIso f) (hg : HomIso g) : HomIso (f ≫ g) := by
  intro a b
  have := hf a b
  have := hg (f.obj a) (f.obj b)
  exact inferInstanceAs (IsIso (C := Cochain) (f.map a b ≫ g.map _ _))

/-- Just thin on fibers. -/
def HomTrivialFib : MorphismProperty DGCat := fun _ _ f => ∀ a b, DG.trivialFib Cochain (f.map a b)

lemma homTrivialFib_of_trivialFib : DG.trivialFib DG.DGCat ≤ HomTrivialFib :=
  fun _ _ _ h => ((DGCat.trivialFib_iff _).mp h).2

local instance : HomTrivialFib.IsMultiplicative where
  id_mem _ := homTrivialFib_of_trivialFib _ ((DG.trivialFib DG.DGCat).id_mem _)
  comp_mem f _ _hf _hg a b :=
    (DG.trivialFib Cochain).comp_mem _ _ (_hf a b) (_hg (f.obj a) (f.obj b))

local instance : HomTrivialFib.RespectsIso :=
  respectsIso_of_isStableUnderComposition (fun _ _ f _ =>
    homTrivialFib_of_trivialFib f ((DG.trivialFib DG.DGCat).of_isIso f))

/-! ## Tips are invariant on fibers -/

section
variable {R S : SubsetDiagram I DG.DGCat} (f : R ⟶ S)

omit [Finite I]

lemma pointwise_gap {A B : SubsetDiagram I Cochain} (g : A ⟶ B) (x : Set I)
    (hg : ∀ y, IsIso (g.app y)) : IsIso (g.relMatching x) := by
  have := hg x
  have := g.isIso_matching (x := x) (fun y _ => hg y)
  exact IsIso.of_isIso_fac_right (g.relMatching_snd x)

lemma root_gap (hf : ∀ x, HomIso (f.app x)) :
    HomTrivialFib (f.relMatching Set.univ) := by
  suffices ∀ p : DGCat.objectPairs.obj (R.obj Set.univ),
      DG.trivialFib Cochain (DGCat.homFunctor.map (LaxLabels.liftHom (f.relMatching Set.univ) p)) from
    fun a b => this (a, b)
  intro p
  rw [← DGCat.objectPairs_strong.spread_univ p]
  apply ((DGCat.objectPairs_strong.spread p).post_relMatching_iff DGCat.homFunctor
      DGCat.homFunctor_mapsHomFiber f _).mpr
  have iso := pointwise_gap
    ((SubsetDiagram.post I DGCat.homFunctor).map ((DGCat.objectPairs_strong.spread p).totalMap f))
    Set.univ (fun y => hf y _ _)
  exact (DG.trivialFib Cochain).of_isIso _

lemma root_tip (hf : ∀ x, HomIso (f.app x)) (ht : DG.trivialFib DG.DGCat (S.toMatching Set.univ)) :
    HomTrivialFib (R.toMatching Set.univ) := by
  rw [← f.relMatching_fst]
  refine HomTrivialFib.comp_mem _ _ (root_gap f hf) (homTrivialFib_of_trivialFib _ ?_)
  exact (DG.trivialFib DG.DGCat).pullback_fst _ _ ht

end

variable {C Z : SplitDiagram J DG.DGCat}

lemma fullyFaithfulSplits_tip (h : FullyFaithfulSplits C) (P : SubsetProbe I J)
    {R : SubsetDiagram I DG.DGCat} (f : R ⟶ P.subsetDiagram C) (hf : ∀ x, HomIso (f.app x))
    (hn : (Set.univ : Set I).Nontrivial) :
    HomTrivialFib (R.toMatching Set.univ) := by
  obtain ⟨a, b, p⟩ := ProperSplit.exists_of_nontrivial hn
  obtain ⟨s, ha, hb⟩ := p.toDisjointUnion.exists_inter
  subst a; subst b
  have := (P.subsetDiagram C).pair_toMatching_iso s p
  refine root_tip (f ≫ (P.subsetDiagram C).separate s) ?_ ((DG.trivialFib DG.DGCat).of_isIso _)
  intro x
  apply (hf x).comp
  change HomIso ((P.subsetDiagram C).decompose (splitByInter s x))
  suffices ∀ {y u v : Set I} (q : DisjointUnion y u v),
    HomIso ((P.subsetDiagram C).decompose q) by apply this
  intro y u v q
  induction q using DisjointUnion.byParts with
  | head => rw [SubsetDiagram.decompose_emptyLeft_eq]; exact homIso_of_isIso _
  | tail => rw [SubsetDiagram.decompose_emptyRight_eq]; exact homIso_of_isIso _
  | parts q =>
    rw [SubsetDiagram.decompose_parts _ q]
    exact h (P.cuts q.toDisjointUnion)

variable {c : GradingBounds}

def TwoStage (A : FilteredCat c) := ∀ a b (n : ℕ) x, x ∈ (A.filtration a b).F (n+1)

lemma twoStage_arrow (A : FilteredCat .arrow) : TwoStage A :=
  fun a b => mem_succStage (A.fits a b) ⟨1, rfl, le_rfl⟩

lemma twoStage_iso {A B : FilteredCat c} (i : A ⟶ B) [IsIso i] (hb : TwoStage B) :
    TwoStage A := by
  intro a b n x
  suffices ∀ f : A ⟶ A, f = i ≫ inv i →
      f.underlying.map a b x ∈ (A.filtration (f.underlying.obj a) (f.underlying.obj b)).F (n+1) from
    this (𝟙 A) (IsIso.hom_inv_id _).symm
  rintro _ rfl
  exact ((inv i).filteredMap _ _).mem (hb _ _ _ _)

def succStageIso {A : FilteredCat c} (ha : TwoStage A) (a b : A.Obj) (n : ℕ) :
    ((A.filtration a b).stage (n+1)).S ≅ A.underlying.homComplex a b where
  hom := Subquotient.Subcomplex.inclusion _
  inv := DGCat.Subcomplexes.into _ (𝟙 _) (ha a b n)
  hom_inv_id := rfl
  inv_hom_id := rfl

def atZeroPiece (hc : c.weights ⊆ {0}) (A : FilteredCat c) (a b : A.Obj) :
    ((A.filtration a b).stage 0).S ≅ ((zeroPiece c).obj A).homComplex a b where
  hom := DGCat.Subcomplexes.submap ((A.filtration a b).stage 0) ((A.filtration a b).piece 0 0)
    (𝟙 _) (fun x h => ⟨h, mem_weightZero (A.fits a b) hc x⟩)
  inv := (A.filtration a b).pieceIncl 0 0
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A B : FilteredCat c}

lemma ess_zeroPiece {f : A ⟶ B} (h : DGCat.EssSurjH₀ ((zeroPiece c).map f)) : EssSurj f := by
  let i : (zeroPiece c).obj B ⟶ (FilteredCat.stageZero c).obj B :=
    ((HomSubcategory.stageZero c).slice B).lift ((zeroIncl c).app B) id (fun _ => rfl)
      (fun _ _ x => x.property.1)
  intro b
  obtain ⟨a, e⟩ := h b
  exact ⟨a, e.map (DGCat.quasiFunctor i)⟩

lemma stage_of_zeroPiece_total (W : MorphismProperty Cochain) [W.RespectsIso]
    (hc : c.weights ⊆ {0}) (ha : TwoStage A) (hb : TwoStage B)
    {f : A ⟶ B} {a b : A.Obj}
    (hh : W (((zeroPiece c).map f).map a b)) (ht : W (f.underlying.map a b))
    (n : ℕ) : W ((f.filteredMap a b).stage n) := by
  cases n with
  | zero =>
    exact (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk
      (atZeroPiece hc A a b) (atZeroPiece hc B (f.underlying.obj a) (f.underlying.obj b)) (by rfl))).mpr hh
  | succ n =>
    exact (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk
      (succStageIso ha a b n) (succStageIso hb (f.underlying.obj a) (f.underlying.obj b) n) (by rfl))).mpr ht

lemma weakEq_of_zeroPiece_total (hc : c.weights ⊆ {0}) (ha : TwoStage A) (hb : TwoStage B)
    {f : A ⟶ B}
    (hh : WeakEq ((zeroPiece c).map f)) (ht : WeakEq ((total c).map f)) : WeakEq f :=
  ⟨fun _ _ => stage_of_zeroPiece_total (equivs Cochain) hc ha hb (hh.1 _ _) (ht.1 _ _),
    ess_zeroPiece hh.2⟩

open FilteredCat.HomFibrations

lemma homTrivialFib_of_zeroPiece_total {A B : FilteredCat .arrow} {f : A ⟶ B}
    (hh : HomTrivialFib ((zeroPiece _).map f)) (ht : HomTrivialFib ((total _).map f)) :
      homTrivialFib _ f :=
  fun a b => stage_of_zeroPiece_total (DG.trivialFib Cochain) (fun _ h => h) (twoStage_arrow A)
    (twoStage_arrow B)
    (hh a b) (ht a b)

/-! ## Fiber sharpness and propagation -/

def HomAcyclicMatching (U : SplitDiagram J (FilteredCat c)) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (P : SubsetProbe I J), (Set.univ : Set I).Nontrivial →
    homTrivialFib c ((P.subsetDiagram U).toMatching Set.univ)

variable {U : SplitDiagram J (FilteredCat c)}

lemma HomAcyclicMatching.tip (h : HomAcyclicMatching U) (P : SubsetProbe I J) (s : Set I)
    (hs : s.Nontrivial) :
    homTrivialFib c ((P.subsetDiagram U).toMatching s) := by
  let Q := SubsetProbe.canonical (P.obj s)
  have e : Q.obj Set.univ = P.obj s := SubsetProbe.canonical_root _
  apply ((Q.matchingObject (FilteredCat c) Set.univ).comparison_iff (homTrivialFib c)
      (P.matchingObject (FilteredCat c) s) e U).mp
  exact h Q (by rwa [← Q.block_multiple, e, P.block_multiple])

lemma HomAcyclicMatching.split (h : HomAcyclicMatching U) :
    ∀ ⦃x a b : J⦄ {l : x ⟶ a} {r : x ⟶ b} (d : Cuts l r), homTrivialFib c (U.split d) := by
  refine @SubsetProbe.induction _ _ _ _ ?_
  intro I _ P a b l r d
  by_cases e : ProperCuts l r
  · refine P.properCases (motive := fun d => homTrivialFib c (U.split d.toCuts)) ?_ e
    intro _ _ d
    exact root_split (P.subsetDiagram U) (h.tip P) d
  have := U.split_nonproper d e
  exact homTrivialFib_iso _

lemma HomAcyclicMatching.segal (h : HomAcyclicMatching U)
    (low : ((post J (zeroPiece c)).obj U).Segal) :
    U.Segal := by
  intro _ _ _ _ _ d
  have w := low d
  rw [post_obj_split, (WeakEq.iso _).left] at w
  exact ⟨fun a b n => DG.trivialFib_weakEq (h.split d a b n), ess_zeroPiece w.2⟩

lemma homTrivialFib_post (F : FilteredCat c ⥤ DG.DGCat) [F.Braided] [PreservesFiniteLimits F]
    (P : SubsetProbe I J) (h : HomTrivialFib ((P.subsetDiagram (postObj F U)).toMatching
          Set.univ)) :
    HomTrivialFib (F.map ((P.subsetDiagram U).toMatching Set.univ)) := by
  rw [← HomTrivialFib.cancel_right_of_respectsIso _
    (SubsetDiagram.postMatching F (P.subsetDiagram U) Set.univ), SubsetDiagram.postMatching_toMatching]
  exact h

lemma iso_app {A : Type*} [Category* A] [MonoidalCategory A] [SymmetricCategory A]
    {X Y : SplitDiagram J A} (f : X ⟶ Y) [IsIso f] (x : J) : IsIso (f.app x) :=
  ⟨(inv f).app x, congrArg (·.app x) (IsIso.hom_inv_id f),
    congrArg (·.app x) (IsIso.inv_hom_id f)⟩

lemma homAcyclicMatching_arrow (hp : FullyFaithfulSplits C)
    {U : SplitDiagram J (FilteredCat .arrow)}
    (i : C ≅ postObj (zeroPiece _) U)
    (j : postObj (total _) U ⟶ Z) (hj : ∀ x, HomIso (j.app x))
    (hz : Z.AcyclicMatching) : HomAcyclicMatching U := by
  intro I _ P hn
  apply homTrivialFib_of_zeroPiece_total
  · apply homTrivialFib_post
    refine fullyFaithfulSplits_tip hp P ((P.subsetDiagramFunctor DG.DGCat).map i.inv) ?_ hn
    intro x
    have := iso_app i.inv (P.obj x)
    change HomIso (i.inv.app (P.obj x))
    exact homIso_of_isIso _
  · apply homTrivialFib_post
    exact root_tip ((P.subsetDiagramFunctor DG.DGCat).map j) (fun _ => hj _) (hz P hn)

namespace ProlongArrow

open Category Functor Functor.LaxMonoidal

lemma mono_into {A B : Type*} [Category* A] [MonoidalCategory A]
    [Category* B] [MonoidalCategory B]
    {F G H : A ⥤ B} [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]
    (i : G ⟶ H) [NatTrans.IsMonoidal i] (mono : ∀ x, Mono (i.app x)) {j : F ⟶ G}
    (comp : NatTrans.IsMonoidal (j ≫ i)) : NatTrans.IsMonoidal j := by
  constructor
  · let := mono (𝟙_ A)
    apply (cancel_mono (i.app (𝟙_ A))).mp
    rw [assoc, NatTrans.IsMonoidal.unit]
    exact comp.unit
  intro x y
  let := mono (x ⊗ y)
  apply (cancel_mono (i.app (x ⊗ y))).mp
  rw [assoc, assoc, NatTrans.IsMonoidal.tensor,
    tensorHom_comp_tensorHom_assoc]
  exact comp.tensor x y

local instance : GradingBounds.filtered.TensorCompatible GradingBounds.arrow := arrow_tighter.tensorCompatible

abbrev truncate := reflect GradingBounds.filtered GradingBounds.arrow

abbrev includeArrow := loosen arrow_tighter

abbrev adj := reflectAdj arrow_tighter

abbrev reflectTotal : total GradingBounds.filtered ⟶ truncate ⋙ total GradingBounds.arrow :=
  whiskerRight adj.unit (total GradingBounds.filtered)

abbrev reflectZeroPiece : zeroPiece GradingBounds.filtered ⟶ truncate ⋙ zeroPiece GradingBounds.arrow :=
  whiskerRight adj.unit (zeroPiece GradingBounds.filtered)

local instance : NatTrans.IsMonoidal reflectTotal where
  unit := rfl
  tensor x y := (reflect_μ x y GradingBounds.arrow).symm

local instance (d : GradingBounds) : NatTrans.IsMonoidal (zeroIncl d) := zeroPiece_isMonoidal

local instance : NatTrans.IsMonoidal reflectZeroPiece := by
  apply mono_into (whiskerLeft truncate (zeroIncl GradingBounds.arrow))
    (fun _ => (HomSubcategory.zeroPiece GradingBounds.arrow).incl_mono _)
  exact inferInstanceAs (NatTrans.IsMonoidal (zeroIncl GradingBounds.filtered ≫ reflectTotal))

lemma zeroPiece_iso (A : FilteredCat GradingBounds.filtered) : IsIso (reflectZeroPiece.app A) := by
  have hc : ¬ GradingBounds.arrow.AtCutoff 0 := by
    rintro ⟨_, e, h⟩
    cases e
    omega
  exact DGCat.iso_of _ Function.bijective_id (by
    rintro a₁ a₂ _ _ rfl rfl
    exact (A.reflectFiber GradingBounds.arrow a₁ a₂).piece_iso GradingBounds.arrow.zero_mem hc)

local instance : truncate.IsLeftAdjoint := adj.isLeftAdjoint

abbrev diagramAdj (J : Type) [SmallCategory J] [HasProjections J] :=
  Adjunction.ofIsLeftAdjoint (post J truncate)

local instance : IsIso (diagramAdj J).counit :=
  matchingPullback_counit_iso (L := truncate) adj (diagramAdj J)

variable (R : SplitDiagram J (FilteredCat GradingBounds.arrow))

abbrev prolonged := (post J truncate).rightAdjoint.obj R

abbrev counitApp : postObj truncate (prolonged R) ⟶ R := (diagramAdj J).counit.app R

abbrev counitMate (x : J) : (prolonged R).obj x ⟶ includeArrow.obj (R.obj x) :=
  adj.homEquiv _ _ ((counitApp R).app x)

lemma counitMate_iso (x : J) (hx : arity x = 1) : IsIso (counitMate R x) :=
  matchingPullback_iso (L := truncate) adj (diagramAdj J) R x hx

lemma twoStage_prolonged (x : J) (hx : arity x = 1) : TwoStage ((prolonged R).obj x) :=
  letI := counitMate_iso R x hx
  twoStage_iso (counitMate R x) (twoStage_arrow (R.obj x))

lemma homAcyclicMatching_prolonged (h : HomAcyclicMatching R) :
    HomAcyclicMatching (prolonged R) := by
  intro I _ P hn
  apply of_isPullback (P := homTrivialFib GradingBounds.filtered)
    (matchingPullback_counit (L := truncate) adj (diagramAdj J) P R _ hn.nonempty).flip
  exact h P hn

def zeroPieceMap :
    postObj (zeroPiece GradingBounds.filtered) (prolonged R) ⟶
      postObj (zeroPiece GradingBounds.arrow) R :=
  postNatComp reflectZeroPiece (prolonged R) ≫ (post J (zeroPiece GradingBounds.arrow)).map
    (counitApp R)

lemma zeroPieceMap_iso : IsIso (zeroPieceMap R) := by
  have he (x : J) : IsIso ((postNatComp reflectZeroPiece (prolonged R)).app x) :=
    zeroPiece_iso _
  have : IsIso (postNatComp reflectZeroPiece (prolonged R)) := iso_of_iso_apps _
  have : IsIso (counitApp R) := inferInstanceAs (IsIso ((diagramAdj J).counit.app R))
  unfold zeroPieceMap
  infer_instance

def totalMap :
    postObj (total GradingBounds.filtered) (prolonged R) ⟶ postObj (total GradingBounds.arrow) R :=
  postNatComp reflectTotal (prolonged R) ≫ (post J (total GradingBounds.arrow)).map (counitApp R)

lemma commutes : zeroInclusion (prolonged R) ≫ totalMap R = zeroPieceMap R ≫ zeroInclusion R :=
  SplitDiagram.Hom.ext (funext fun _ => rfl)

lemma totalMap_iso (x : J) (hx : arity x = 1) : IsIso ((totalMap R).app x) := by
  have := counitMate_iso R x hx
  have hh : IsIso ((total GradingBounds.filtered).map (counitMate R x)) :=
    (total GradingBounds.filtered).map_isIso _
  rw [counitMate, adj.homEquiv_unit] at hh
  exact hh

end ProlongArrow

open ProlongArrow

/-- A strict first-filtration model of an injective arrow to a sharp target. -/
lemma exists_firstFiltration (hp : FullyFaithfulSplits C) (hc : C.Segal) (hz : Z.AcyclicMatching)
    (f : C ⟶ Z) (hinj : ∀ x a b, Function.Injective ((f.app x).map a b)) :
    ∃ (X : SplitDiagram J (FilteredCat .filtered)) (i : C ≅ postObj (zeroPiece _) X)
      (j : postObj (total _) X ⟶ Z),
      i.hom ≫ zeroInclusion X ≫ j = f ∧
      X.Segal ∧ (∀ x, arity x = 1 → TwoStage (X.obj x)) ∧
      ∀ x, arity x = 1 → HomIso (j.app x) := by
  obtain ⟨R, i, j, hj, eq⟩ := ArrowFiltration.exists_arrowFiltration f hinj
  have h := homAcyclicMatching_arrow hp i j hj hz
  have := zeroPieceMap_iso R
  let k := i ≪≫ (asIso (zeroPieceMap R)).symm
  refine ⟨prolonged R, k, totalMap R ≫ j, ?_, (homAcyclicMatching_prolonged R h).segal ?_,
      twoStage_prolonged R, ?_⟩
  · change (i.hom ≫ inv (zeroPieceMap R)) ≫ _ = _
    rw [← assoc (zeroInclusion (prolonged R)), commutes, assoc, assoc, IsIso.inv_hom_id_assoc, eq]
  · exact (segal_weakEq (WeakEq.iso k.hom)).mp hc
  · intro x hx
    have := totalMap_iso R x hx
    exact (homIso_of_isIso _).comp (hj x)

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension

/-! ## Completing the crossing -/

namespace OAI.CategoryTheory.FilteredDG.FilteredExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory Category DG FilteredCat DG.SplitDiagram
  OAI.Algebra.BigradedComplex BigradedDG

attribute [local instance] DGCat.relativeDK truncateFirst_tensorCompatible

/-! ## Gaps on arrows, depth on graded fibers -/

lemma lift_at {Y Z : Cochain} (p : Y ⟶ Z) {g z} (hz : z ∈ Z.G g) (e : ∃ y, p y = z) :
    ∃ y ∈ Y.G g, p y = z := by
  obtain ⟨y, rfl⟩ := e
  exact ⟨_, LinearMap.mem_range_self _ y,
    (Chains.proj_natural g p y).trans (Z.cx.toGrading.mem_component.mp hz)⟩

lemma quotient_vanishesBelow {X Y Z : Cochain} (f : X ⟶ Y) (p : Y ⟶ Z)
    (mono : Function.Injective f) (epi : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ x, f x = y)
    {n : ℤ} (h : Morita.ConeBound n (Morita.CohomologyMap.ofMap f)) :
    Morita.VanishesBelow Z n := by
  intro g l z hz
  obtain ⟨z', gz, dz, rfl⟩ := Z.surj_G hz
  obtain ⟨y, gy, rfl⟩ := lift_at p gz (epi z')
  obtain ⟨x, gx, hx⟩ := lift_at f (Y.cx.d_mem gy)
    ((exactness _).mp ((p.comm y).trans dz))
  let K := Morita.Cone.chain f
  let k : K := (-x, y)
  have gk : k ∈ K.G g := by
    apply K.cx.toGrading.mem_component.mpr
    exact Prod.ext (X.cx.toGrading.mem_component.mp (neg_mem gx))
      (Y.cx.toGrading.mem_component.mp gy)
  have dk : K.d k = 0 := by
    have dx : X.d x = 0 := mono (by rw [show f (X.d x) = Y.d (f x) from f.comm _, hx, map_zero]; exact Y.cx.d_sq y)
    refine Prod.ext ?_ ?_
    · change -X.d (-x) = 0
      rw [map_neg, neg_neg, dx]
    · change f (-x) + Y.d y = 0
      rw [map_neg, hx, neg_add_cancel]

  obtain ⟨⟨u, v⟩, e⟩ := (K.cl_eq0 dk).mp ((Morita.Cone.bound_iff f).mp h l (K.cl_G dk gk))
  have eq : f u + Y.d v = y := congrArg Prod.snd e
  refine (Z.cl_eq0 dz).mpr ⟨p v, ?_⟩
  rw [← show p (Y.d v) = Z.d (p v) from p.comm _, ← eq, map_add, (exactness _).mpr ⟨_, rfl⟩,
      zero_add]

abbrev firstWeight : Weight := (1, 0)

variable {J : Type} [SmallCategory J] [HasProjections J]

section
variable {A : FilteredCat .filtered} (two : TwoStage A) (a b : A.Obj)

include two

lemma positiveWeight_lifts_stageOne (w : Weight) (hw : 1 ≤ w.1)
    (z : (A.filtration a b).gr) (hz : z ∈ ((A.filtration a b).grading firstWeight).weightSpace w) :
    ∃ y : ((A.filtration a b).stage 1).S, (A.filtration a b).lead 1 y = z ∧ (1 < w.1 → z = 0) := by
  refine (A.filtration a b).gr_induction_at firstWeight w
    (motive := fun z => ∃ y, (A.filtration a b).lead 1 y = z ∧ (1 < w.1 → z = 0))
      ⟨0, map_zero _, fun _ => rfl⟩ ?_ ?_ z hz
  · rintro _ _ ⟨s, rfl, h⟩ ⟨t, rfl, k⟩
    exact ⟨s+t, map_add .., fun e => by rw [h e, k e, add_zero]⟩
  intro n u e x hx wx
  by_cases u0 : u = 0
  · subst u
    have nw : n = w.1 := by simpa [firstWeight] using congrArg Prod.fst e
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact ⟨⟨x,hx⟩,rfl,by omega⟩
      | succ n =>
        rw [((A.filtration a b).leadingTerm_zero hx).mpr (two a b n x)]
        exact ⟨0, map_zero _, fun _ => rfl⟩
  rw [(A.fits a b).mask u u0] at wx
  rw [((A.filtration a b).leadingTerm_zero hx).mpr (by rw [show x = 0 from wx]; exact zero_mem _)]
  exact ⟨0, map_zero _, fun _ => rfl⟩

lemma acyclic_upper (w : Weight) (hw : 1 < w.1) :
    Chains.Acyclic (((firstGr.obj A).filtration a b).weight w).S := by
  apply Chains.acyclic_of_zero
  rw [Limits.IsZero.iff_id_eq_zero]
  exact DFunLike.ext _ _ (fun z => Subtype.ext
    ((positiveWeight_lifts_stageOne two a b w hw.le z.val z.property).choose_spec.2 hw))

def weightOneProj :
    A.underlying.homComplex a b ⟶ (((firstGr.obj A).filtration a b).weight firstWeight).S :=
  DGCat.Subcomplexes.into _ ((succStageIso two a b 0).inv ≫ (A.filtration a b).lead 1) (fun x => by
    have h := (A.filtration a b).leadingTerm_weight firstWeight 1 x (two a b 0 x) 0
      (mem_weightZero (A.fits a b) (fun _ e => e) _)
    rw [zero_add, one_smul] at h
    exact h)

lemma vanishesBelow_weightOne {T : Cochain} (i : T ⟶ ((zeroPiece _).obj A).homComplex a b)
    (hi : Function.Bijective i) {n : ℤ}
    (h : Morita.ConeBound n (Morita.CohomologyMap.ofMap (i ≫ ((zeroIncl _).app A).map a b))) :
    Morita.VanishesBelow (((firstGr.obj A).filtration a b).weight firstWeight).S n := by
  apply quotient_vanishesBelow _ (weightOneProj two a b) _ _ _ h
  · exact fun _ _ e => hi.injective (Subtype.ext e)
  · intro z
    obtain ⟨y, e, -⟩ := positiveWeight_lifts_stageOne two a b firstWeight le_rfl z.val z.property
    exact ⟨y.val, Subtype.ext e⟩

  · intro y
    constructor
    · intro e
      have low := ((A.filtration a b).leadingTerm_zero (two a b 0 y)).mp (congrArg Subtype.val e)
      obtain ⟨t, ht⟩ := hi.surjective ⟨y, low, mem_weightZero (A.fits a b) (fun _ e => e) y⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    · rintro ⟨t, rfl⟩
      exact Subtype.ext (((A.filtration a b).leadingTerm_zero (two a b 0 _)).mpr (i t).property.1)

end

variable {C Y : SplitDiagram J DG.DGCat} {ν : UnaryPoints C} {w : DerivedHom C Y}

local instance : Limits.PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat) :=
  sifted_tensor

set_option genInjectivity false in
structure TwoStageModel (w : DerivedHom C Y) where
  filteredDiagram : SplitDiagram J (FilteredCat .filtered)
  segal : filteredDiagram.Segal
  twoStage : ∀ x, arity x = 1 → TwoStage (filteredDiagram.obj x)
  zeroPieceIso : C ≅ postObj (zeroPiece _) filteredDiagram
  targetMap : DerivedHom Y (postObj (total _) filteredDiagram)
  [iso : IsIso targetMap]
  comm : w ≫ targetMap = ho (zeroPieceIso.hom ≫ zeroInclusion filteredDiagram)

attribute [instance] TwoStageModel.iso

lemma weakEq_of_unaryGap {B Z : SplitDiagram J DG.DGCat}
    (hb : B.Segal) (hz : Z.Segal) (good : UnaryGap ν w)
    (k : C ⟶ B) (j : B ⟶ Z)
    (hj : ∀ x, arity x = 1 → HomIso (j.app x))
    (g : DerivedHom Y Z) [IsIso g] (hg : w ≫ g = ho (k ≫ j)) :
    WeakEq j := by
  apply weakEq_arity_one hb hz
  intro x hx
  refine ⟨fun a b => @WeakEq.iso _ _ _ _ _ _ (hj x hx a b), ?_⟩
  intro z
  obtain ⟨c, e⟩ := (good _ g hg x hx).1 z
  exact ⟨(k.app x).obj c, e⟩

lemma exists_twoStageModel (hp : FullyFaithfulSplits C) (hc : C.Segal) (hy : Y.Segal)
    (good : UnaryGap ν w) :
    Nonempty (TwoStageModel w) := by
  obtain ⟨Z, hz, f, puffy, g, hg, eq⟩ := exists_acyclicMatchingRep hy w
  obtain ⟨X, i, j, r, s, t, hj⟩ := exists_firstFiltration hp hc hz f
    (fun x => DGCat.cof_inj_map (underlyingCof_app puffy x))
  rw [← r, ← assoc] at eq
  have := (weakEq_of_unaryGap (s.post (homotopical_total _)) hz.segal good _ j hj g eq).isIso
  exact ⟨{
    filteredDiagram := X
    zeroPieceIso := i
    segal := s
    twoStage := t
    targetMap := g ≫ inv (ho j)
    comm := by rw [← assoc,eq,ho_comp,assoc,IsIso.hom_inv_id,comp_id]
  }⟩

lemma active_weakEq {i : C ⟶ Y} (hi : WeakEq i)
    {x y : J} {f : x ⟶ y} (a : Active f) : WeakEq (C.map a) ↔ WeakEq (Y.map a) := by
  erw [← (hi y).left, i.natural a, (hi x).right]

lemma active_iso (i : DerivedHom C Y) [IsIso i]
    {x y : J} {f : x ⟶ y} (a : Active f) : WeakEq (C.map a) ↔ WeakEq (Y.map a) := by
  obtain ⟨_, p, _, g, j, hp, hj, e⟩ := SplitDiagram.cofibrationAxioms.zig i
  have := hp.isIso
  have := hj.isIso
  have hg := saturated g (by rw [← e]; infer_instance)
  rw [← active_weakEq hp a, active_weakEq hg a, active_weakEq hj a]

private lemma truncateFirst_vanishesBelow {A : FilteredCat .graded} (a b : A.Obj) {n : ℤ}
    (d : Morita.VanishesBelow ((A.filtration a b).weight firstWeight).S n) :
    Morita.VanishesBelow ((((truncateFirst .graded).obj A).filtration a b).weight firstWeight).S
      n := by
  let p := (A.reflectFiber GradingBounds.graded.truncateFirst a b).filteredMap.weight firstWeight
  have : IsIso p := (A.reflectFiber GradingBounds.graded.truncateFirst a b).weight_iso ⟨rfl, le_rfl⟩
  exact (Morita.ConeBound.of_bij (f := Morita.CohomologyMap.ofMap p)
      (mapH_bijective p (WeakEq.iso p))).vanishesBelow d

namespace TwoStageModel
variable (P : TwoStageModel w)

local instance (X : SplitDiagram J (FilteredCat .filtered)) : IsIso (leadMap IndexedFiltered.firstShift X) := by
  have (x : J) : IsIso ((leadMap IndexedFiltered.firstShift X).app x) :=
    iso_leadZero IndexedFiltered.firstShift (by decide) _
  exact iso_of_iso_apps _

local instance (X : SplitDiagram J (FilteredCat .graded)) : IsIso (truncWeightZeroMap X) := by
  have (x : J) : IsIso ((truncWeightZeroMap X).app x) := truncWeightZero_iso _ _
  exact iso_of_iso_apps _

def weightZeroIso : WeightZeroIso C (truncatedFirstGr P.filteredDiagram) :=
  P.zeroPieceIso ≪≫ asIso (leadMap IndexedFiltered.firstShift P.filteredDiagram) ≪≫ asIso
    (truncWeightZeroMap (firstGraded P.filteredDiagram))

lemma label_bij (x : J) : Function.Bijective (WeightZeroIso.place P.weightZeroIso x) :=
  letI := iso_app P.weightZeroIso.hom x
  DGCat.obj_bijective _

lemma stableUnderTruncation : StableUnderTruncation (firstGraded P.filteredDiagram) :=
  stableUnderTruncation_of_unaryWidthOne rfl (P.segal.post (homotopical_grading ..))
    (fun x hx a b =>
    acyclic_upper (P.twoStage x hx) a b)

lemma vanishesBelow {x : J} (hx : arity x = 1) (a b : (C.obj x).Obj)
    {n : ℤ} (h : Morita.ConeBound n (Morita.CohomologyMap.ofMap
          (((P.zeroPieceIso.hom ≫ zeroInclusion P.filteredDiagram).app x).map a b))) :
    Morita.VanishesBelow ((((truncatedFirstGr P.filteredDiagram).obj x).filtration
          (WeightZeroIso.place P.weightZeroIso x a)
      (WeightZeroIso.place P.weightZeroIso x b)).weight firstWeight).S n := by
  have := iso_app P.zeroPieceIso.hom x
  exact truncateFirst_vanishesBelow _ _ (vanishesBelow_weightOne (P.twoStage x hx) _ _
      ((P.zeroPieceIso.hom.app x).map a b)
    ((Chains.iso_iff _).mp (homIso_of_isIso (P.zeroPieceIso.hom.app x) a b)) h)

lemma firstLayerBounds (good : UnaryGap ν w) : FirstLayerBounds ν Y P.weightZeroIso where
  segal := P.stableUnderTruncation.segal.post (homotopical_truncateFirst _)
  markedBound x hx := P.vanishesBelow hx _ _ (good _ _ P.comm x hx).2.2
  vanishesBelow x hx i j := by
    obtain ⟨a, rfl⟩ := (P.label_bij x).surjective i
    obtain ⟨b, rfl⟩ := (P.label_bij x).surjective j
    exact P.vanishesBelow hx _ _ ((good _ _ P.comm x hx).2.1 a b)
  preservesUnaryEq {x y _} a hx hy hc hv := by
    have hh : WeakEq ((zeroPiece _).map (P.filteredDiagram.map a)) :=
      (active_weakEq (WeakEq.iso P.zeroPieceIso.hom) a).mp hc
    have ht : WeakEq ((total _).map (P.filteredDiagram.map a)) := (active_iso P.targetMap a).mp hv
    have wx := weakEq_of_zeroPiece_total (fun _ h => h) (P.twoStage x hx) (P.twoStage y hy) hh ht
    have wg : WeakEq (firstGr.map (P.filteredDiagram.map a)) := (weakEq_grading _ _).mpr wx
    exact homotopical_truncateFirst _ wg

def firstPresentation : FirstPresentation w where
  filteredDiagram := P.filteredDiagram
  start := ho P.zeroPieceIso.hom
  weightZeroIso := P.weightZeroIso
  stableUnderTruncation := P.stableUnderTruncation
  totalMap := inv P.targetMap
  lead_eq := by rw [← ho_comp, ← ho_comp]; rfl
  represents := by
    rw [← assoc, ← ho_comp, ← P.comm, assoc, IsIso.hom_inv_id, comp_id]

end TwoStageModel

theorem exists_comparisonFactorization : HasComparisonExtension := by
  intro J _ _ C Y ν w hp hc hy good
  obtain ⟨P⟩ := exists_twoStageModel hp hc hy good
  exact ⟨truncatedFirstGr P.filteredDiagram, P.weightZeroIso, P.firstLayerBounds good,
      fun K => P.firstPresentation.extendFactorization K⟩

end

end OAI.CategoryTheory.FilteredDG.FilteredExtension
