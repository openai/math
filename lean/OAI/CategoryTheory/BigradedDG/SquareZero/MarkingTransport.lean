import OAI.CategoryTheory.BigradedDG.SquareZero.FilteredRealization
import OAI.CategoryTheory.FilteredDG.ComparisonData
import OAI.CategoryTheory.FilteredDG.GradedTensor

/-!
We transport cell markings along grading maps and identify their leading terms.
-/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

open Category Functor.LaxMonoidal

variable {d : GradingBounds}

abbrev tensorElement (X Y : FilteredCat c) {i j k l}
    (x : totalHom X i j) (y : totalHom Y k l) :
    totalHom (X ⊗ Y) (i, k) (j, l) :=
  pack X Y i j k l ((product _ _).e x y)

lemma TransportsHom.iso {X Y : FilteredCat c} {f : X ⟶ Y} [IsIso f] {i j k l a}
    (t : TransportsHom f i j k l a) : IsIso a :=
  HomTransport.iso (f := (FilteredCat.total c).mapIso (asIso f)) t

structure GradeTransport (F : FilteredCat c ⥤ FilteredCat d) [F.Braided] where
  onObj (X : FilteredCat c) : X.Obj → (F.obj X).Obj
  map_tensor (X Y i k) :
    (μ F X Y).underlying.obj (onObj X i, onObj Y k) = onObj (X ⊗ Y) (i, k)
  link {X : FilteredCat c} {i j : X.Obj} : ℕ →
    totalHom X i j → totalHom (F.obj X) (onObj X i) (onObj X j) → Prop
  same {X : FilteredCat c} {i j n} {x : totalHom X i j} {x' x''} :
    link n x x' → link n x x'' → x' = x''
  zero {X : FilteredCat c} {i j} (n) : link n (0 : totalHom X i j) 0
  add {X : FilteredCat c} {i j n} {x y : totalHom X i j} {x' y'} :
    link n x x' → link n y y' → link n (x+y) (x'+y')
  pair {X : FilteredCat c} {i j k m n x x' y y'} :
    link m x x' → link n y y' →
    link (m+n) ((mul X i j k).e x y) ((mul (F.obj X) _ _ _).e x' y')
  follows {X Y : FilteredCat c} {f : X ⟶ Y} {i j k l a a' n x x'}
    (s : TransportsHom f i j k l a)
    (t : TransportsHom (F.map f) (onObj X i) (onObj X j) (onObj Y k) (onObj Y l) a') :
    link n x x' → link n (a x) (a' x')
  preservesTensor {X Y : FilteredCat c} {i j k l m n x x' y y' a}
    (t : TransportsHom (μ F X Y) (onObj X i, onObj Y k) (onObj X j, onObj Y l)
      (onObj (X ⊗ Y) (i, k)) (onObj (X ⊗ Y) (j, l)) a) :
    link m x x' → link n y y' →
    link (m+n) (tensorElement X Y x y) (a (tensorElement _ _ x' y'))

variable {F : FilteredCat c ⥤ FilteredCat d} [F.Braided]

namespace GradeTransport
variable (g : GradeTransport F)
  {X Y : FilteredCat c}
  {i j : X.Obj} {i' j' : (F.obj X).Obj}
  {m n p : ℕ}

/-- Link adjusted to alternate labels. -/
def Link (I : g.onObj X i = i') (J' : g.onObj X j = j') :
    ℕ → totalHom X i j → totalHom (F.obj X) i' j' → Prop := by
  cases I; cases J'
  exact g.link

variable {I : g.onObj X i = i'} {J' : g.onObj X j = j'}

lemma unique {x x' x''}
    (h : g.Link I J' n x x') (e : g.Link I J' n x x'') :
    x' = x'' := by
  cases I; cases J'
  exact g.same h e

lemma Link.pair {k k'} {K : g.onObj X k = k'}
    {x x' y y'} (h : g.Link J' K m x x') (l : g.Link I J' n y y')
    (e : m+n = p) :
    g.Link I K p ((mul X i j k).e x y) ((mul (F.obj X) _ _ _).e x' y') := by
  cases I; cases J'; cases K; cases e
  exact g.pair h l

variable {k l : Y.Obj} {k' l' : (F.obj Y).Obj}
  {K : g.onObj Y k = k'} {L : g.onObj Y l = l'}

lemma follow {f : X ⟶ Y} {a a' x x'}
    (s : TransportsHom f i j k l a) (t : TransportsHom (F.map f) i' j' k' l' a')
    (h : g.Link I J' n x x') : g.Link K L n (a x) (a' x') := by
  cases I; cases J'; cases K; cases L
  exact g.follows s t h

abbrev TensorOnLabels (i j i' j' k l k' l' a) :=
  TransportsHom (μ F X Y) (i', k') (j', l')
    (g.onObj (X ⊗ Y) (i, k)) (g.onObj (X ⊗ Y) (j, l)) a

lemma boxed {M N : Cochain}
    {u : M ⟶ totalHom X i j} {u' : M ⟶ totalHom (F.obj X) i' j'}
    {v : N ⟶ totalHom Y k l} {v' : N ⟶ totalHom (F.obj Y) k' l'}
    (hu : ∀ x, g.Link I J' m (u x) (u' x))
    (hv : ∀ y, g.Link K L n (v y) (v' y))
    {a} (t : g.TensorOnLabels i j i' j' k l k' l' a) (e : m+n = p) (z) :
    g.link p (box u v z) (a (box u' v' z)) := by
  cases e
  cases I; cases J'; cases K; cases L
  induction z using Tensor.induction with
  | _zero => rw [map_zero,map_zero,map_zero]; exact g.zero _
  | _add _ _ hx hy => rw [map_add,map_add,map_add]; exact g.add hx hy
  | _prod x y => exact g.preservesTensor t (hu x) (hv y)

lemma tensorOnLabels (I : g.onObj X i = i') (J' : g.onObj X j = j')
    (K : g.onObj Y k = k') (L : g.onObj Y l = l') :
    ∃ a, g.TensorOnLabels i j i' j' k l k' l' a := by
  cases I; cases J'; cases K; cases L
  exact TransportsHom.found _ (g.map_tensor _ _ _ _) (g.map_tensor _ _ _ _)

end GradeTransport

variable {A : SplitDiagram J DG.DGCat} {U : SplitDiagram J (FilteredCat c)}
  {t : BaseMap A (filteredDiagram U)} {s : Extension A}

/-- The cell-level input for moving a mark along postcomposition. -/
structure MarkingTransfer (g : GradeTransport F) (r : BaseMap A (filteredDiagram (U.postObj F)))
    (m : Marking t s) (n : ℕ) where
  labels_eq (x) (i : Label A x) : g.onObj (U.obj x) (t.index i) = r.index i
  respectsBase (x i j v) :
    g.Link (labels_eq x i) (labels_eq x j) 0 (t.homMap i j v) (r.homMap i j v)
  realizeHom (w : Bool) (x i j) : s.component w x i j ⟶ r.homComplex i j
  respectsRealization (w x i j v) :
    g.Link (labels_eq x i) (labels_eq x j) (componentOrder n w) (m.realizeHom w x i j v) (realizeHom w x i j v)

lemma post_split_μ (F : FilteredCat c ⥤ FilteredCat d) [F.Braided]
    (U : SplitDiagram J (FilteredCat c))
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (e : Cuts p q) :
    (U.postObj F).split e ≫ μ F (U.obj a) (U.obj b) = F.map (U.split e) := by
  change (F.map (U.split e) ≫ Functor.OplaxMonoidal.δ F _ _) ≫ _ = _
  rw [assoc, Functor.Monoidal.δ_μ, comp_id]

namespace MarkingTransfer
variable {g : GradeTransport F} {r : BaseMap A (filteredDiagram (U.postObj F))}
  {m : Marking t s} {n : ℕ}
  (G : MarkingTransfer g r m n)

lemma onBase (x i j) :
    G.realizeHom false x i j = s.augmentation x i j ≫ r.homMap i j := by
  refine DFunLike.ext _ _ (fun v => g.unique (G.respectsRealization false x i j v) ?_)
  rw [m.onBase]
  exact G.respectsBase x i j _

lemma action (w) {x y : J} {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    G.realizeHom w x i j ≫ r.action hf I J' = s.map w hf I J' ≫ G.realizeHom w y i' j' := by
  apply DFunLike.ext
  intro v
  rw [app_comp, app_comp]
  refine g.unique (g.follow (t.steps hf I J') (r.steps hf I J')
    (K := G.labels_eq y i') (L := G.labels_eq y j') (G.respectsRealization w x i j v)) ?_
  erw [← app_comp (m.realizeHom ..), m.action]
  exact G.respectsRealization w y i' j' _

lemma splitMap {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (e : Cuts p q)
    {i j i' j' i'' j''}
    (I : SplitLabels A e i i' i'') (J' : SplitLabels A e j j' j'') :
    G.realizeHom true x i j ≫ r.splitMap e I J' =
      (s.split (.l true) e I J' ≫
        box (G.realizeHom true a i' j') (G.realizeHom false b i'' j'')) +
      (s.split (.r true) e I J' ≫
        box (G.realizeHom false a i' j') (G.realizeHom true b i'' j'')) := by
  obtain ⟨h, tandem⟩ := g.tensorOnLabels
    (G.labels_eq a i') (G.labels_eq a j') (G.labels_eq b i'') (G.labels_eq b j'')
  have := TransportsHom.iso tandem
  have lay := (r.transports_split e I J').comp tandem
  change TransportsHom ((U.postObj F).split e ≫ μ F (U.obj a) (U.obj b)) _ _ _ _ _ at lay
  rw [post_split_μ] at lay
  refine (cancel_mono h).mp (DFunLike.ext _ _ (fun v => ?_))
  refine g.same (show g.link _ _ _ from g.follow (t.transports_split e I J') lay
    (K := rfl) (L := rfl) (G.respectsRealization true x i j v)) ?_
  rw [← app_comp, m.splitIdeal, Chains.add_apply, Preadditive.add_comp, Chains.add_apply]
  exact g.add
    (g.boxed (G.respectsRealization true a i' j') (G.respectsRealization false b i'' j'')
      tandem (add_zero n) _)
    (g.boxed (G.respectsRealization false a i' j') (G.respectsRealization true b i'' j'')
      tandem (zero_add n) _)

/-- The moved mark. -/
def transferMarking : Marking r s where
  realizeHom := G.realizeHom
  onBase := G.onBase
  action := G.action
  splitMap := G.splitMap
  left := by
    intro w x i j k u v
    refine g.unique (G.respectsRealization w x i k _) ?_
    rw [m.left]
    exact GradeTransport.Link.pair g (G.respectsBase x j k u) (G.respectsRealization w x i j v)
      (zero_add _)
  right := by
    intro w x i j k u v
    refine g.unique (G.respectsRealization w x i k _) ?_
    rw [m.right]
    exact GradeTransport.Link.pair g (G.respectsRealization w x j k u) (G.respectsBase x i j v)
      (add_zero _)

end MarkingTransfer

/-! Simple movement via a natural transformation on totals. -/

section

variable (f : FilteredCat.total c ⟶ F ⋙ FilteredCat.total d)

def PreservesWeights : Prop :=
  ∀ X Y : FilteredCat c,
    (f.app X ⊗ₘ f.app Y) ≫ FilteredCat.tensorComparison (F.obj X) (F.obj Y) ≫
      (μ F X Y).underlying = FilteredCat.tensorComparison X Y ≫ f.app (X ⊗ Y)

lemma preservesWeights_together (h : PreservesWeights f) (X Y i k) :
    (μ F X Y).underlying.obj ((f.app X).obj i, (f.app Y).obj k) =
      (f.app (X ⊗ Y)).obj (i, k) :=
  congrArg (fun a : X.underlying ⊗ Y.underlying ⟶ (F.obj (X ⊗ Y)).underlying => a.obj (i, k))
    (h X Y)

def ofWeightPreserving (h : PreservesWeights f) : GradeTransport F where
  onObj X := (f.app X).obj
  map_tensor := preservesWeights_together f h
  link := fun {X i j} _ x x' => (f.app X).map i j x = x'
  same e r := e.symm.trans r
  zero := by
    intro X i j n
    exact map_zero ((f.app X).map i j).map
  add := by
    rintro X i j _ _ _ _ _ rfl rfl
    exact map_add ((f.app X).map i j).map _ _
  pair := by
    rintro X _ _ _ _ _ _ _ _ _ rfl rfl
    exact (f.app X).map_comp ..
  follows := by
    rintro X Y z i j k l _ _ _ x _ s t rfl
    exact Chains.app_eq x (HomTransport.same (HomTransport.comp s (HomTransport.refl (f.app Y) k l))
      ((HomTransport.refl (f.app X) i j).comp t) (f.naturality z))
  preservesTensor := by
    rintro X Y i j k l _ _ x _ y _ _ t rfl rfl
    exact Chains.app_eq ((product _ _).e x y)
      (((packHomTransport X Y i j k l).comp (HomTransport.refl (f.app (X ⊗ Y)) _ _)).same
        (((HomTransport.refl (f.app X) i j).tensor (HomTransport.refl (f.app Y) k l)).comp
          ((packHomTransport (F.obj X) (F.obj Y) _ _ _ _).comp t))
        (h X Y).symm)

end

section
variable (c : GradingBounds)

abbrev collapseMap :
    FilteredCat.total c ⟶ FilteredCat.collapse c ⋙ FilteredCat.total c.unfiltered :=
  𝟙 _

lemma collapseMap_preservesWeights : PreservesWeights (collapseMap c) := by
  intro X Y
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [id_tensorHom_id, id_comp, comp_id]
  exact FilteredCat.cut_μ X Y _

abbrev reflectionMap (d : GradingBounds) :
    FilteredCat.total c ⟶ FilteredCat.reflect c d ⋙ FilteredCat.total d :=
  Functor.whiskerRight (FilteredCat.reflectionMap c d) (FilteredCat.total _)

lemma reflectionMap_preservesWeights (d : GradingBounds) [c.TensorCompatible d] :
    PreservesWeights (reflectionMap c d) :=
  fun X Y => FilteredCat.reflect_μ X Y d

end

/-! Taking leading coefficients. -/

section

variable {V : Cochain}

/-- Leading link. -/
structure LeadingTerm (P : WeightFiltration V) (n : ℕ) (x : V) (y : P.gr) : Prop where
  bounded : x ∈ P.F n
  lc : P.leadingTerm n x bounded = y

namespace LeadingTerm
variable {P : WeightFiltration V} {n : ℕ} {x y : V} {x' y' : P.gr}

lemma zero (P : WeightFiltration V) (n) : LeadingTerm P n 0 0 :=
  ⟨Submodule.zero_mem _, map_zero (P.lead n)⟩

lemma add (h : LeadingTerm P n x x') (k : LeadingTerm P n y y') :
    LeadingTerm P n (x+y) (x'+y') where
  bounded := Submodule.add_mem _ h.bounded k.bounded
  lc := by
    refine Eq.trans ?_ (congrArg₂ (· + ·) h.lc k.lc)
    exact map_add (P.lead n) ⟨x, h.bounded⟩ ⟨y, k.bounded⟩

lemma follows {V' : Cochain} {Q : WeightFiltration V'} {a : V ⟶ V'}
    (p : PreservesFiltration P Q a) (h : LeadingTerm P n x x') :
    LeadingTerm Q n (a x) (p.gr x') where
  bounded := p.mem h.bounded
  lc := (p.gr_leadingTerm n x h.bounded).symm.trans (congrArg p.gr h.lc)

end LeadingTerm

/-- Leading coefficient of a map. -/
def leadingPart (P : WeightFiltration V) (n : ℕ) {M : Cochain} (f : M ⟶ V)
    (h : ∀ x, f x ∈ P.F n) : M ⟶ P.gr :=
  DGCat.Subcomplexes.into (P.stage n) f h ≫ P.lead n

lemma leadingPart_spec (P : WeightFiltration V) (n : ℕ) {M : Cochain} (f : M ⟶ V)
    (h : ∀ x, f x ∈ P.F n) (x) :
    LeadingTerm P n (f x) (leadingPart P n f h x) :=
  ⟨h x, rfl⟩

end

section

variable {X Y : FilteredCat c} {i j k : X.Obj} {r s : Y.Obj} {m n : ℕ}
  {u : Weight} (h : FilteredCat.ShiftAllowed c d u)

local notation "gr" => FilteredCat.grading c d u h

lemma fg_pair {x x' y y'}
    (p : LeadingTerm (homFiltration X j k) m x x')
    (q : LeadingTerm (homFiltration X i j) n y y') :
    LeadingTerm (homFiltration X i k) (m+n) ((mul X i j k).e x y)
      ((mul ((gr).obj X) i j k).e x' y') := by
  obtain ⟨px, rfl⟩ := p
  obtain ⟨qy, rfl⟩ := q
  exact ⟨X.comp_mem px qy, (FilteredCat.Grade.comp_leadingTerm X i j k m n x y px qy).symm⟩

lemma fg_follows {f : X ⟶ Y} {a a'}
    (p : TransportsHom f i j r s a)
    (q : TransportsHom ((gr).map f) i j r s a')
    {x x'} (w : LeadingTerm (homFiltration X i j) n x x') :
    LeadingTerm (homFiltration Y r s) n (a x) (a' x') := by
  obtain ⟨rfl, rfl, rfl⟩ := p
  obtain ⟨_, _, rfl⟩ := q
  exact w.follows (f.filteredMap i j)

lemma fg_preservesTensor {a}
    (t : TransportsHom (μ gr X Y) (i, r) (j, s) (i, r) (j, s) a)
    {x x' y y'}
    (p : LeadingTerm (homFiltration X i j) m x x')
    (q : LeadingTerm (homFiltration Y r s) n y y') :
    LeadingTerm (homFiltration (X ⊗ Y) (i, r) (j, s)) (m+n)
      (tensorElement X Y x y) (a (tensorElement ((gr).obj X) ((gr).obj Y) x' y')) := by
  obtain ⟨px, rfl⟩ := p
  obtain ⟨qy, rfl⟩ := q
  refine ⟨(packPass ..).mem (WeightFiltration.product_mem_convolution _ _ le_rfl px qy), ?_⟩
  have eq := ((packHomTransport ((gr).obj X) ((gr).obj Y) i j r s).comp t).same
    (HomTransport.refl _ _ _) (FilteredCat.grading_μ h X Y)
  unfold tensorElement
  rw [← app_comp, eq]
  exact (FilteredCat.grTotal_μ_leadingTerm X Y (i, r) (j, s) m n x y px qy).symm

def leading [GradingBounds.UnboundedOrZero c.cutoff] [c.TensorCompatible d] :
    GradeTransport gr where
  onObj _ := id
  map_tensor _ _ _ _ := rfl
  link := LeadingTerm (homFiltration _ _ _)
  same p q := p.lc.symm.trans q.lc
  zero := LeadingTerm.zero _
  add := LeadingTerm.add
  pair := fg_pair h
  follows s t p := fg_follows h s t p
  preservesTensor t p q := fg_preservesTensor h t p q

end

namespace LeadingTerm

abbrev leadingWeight : Weight := (0, 1)

variable {V : Cochain} {P : WeightFiltration V} {m n : ℕ}
  {x : V} {y z : P.gr}

lemma unique (h : LeadingTerm P n x y) (g : LeadingTerm P n x z) :
    y = z :=
  h.lc.symm.trans g.lc

lemma vanishes (h : LeadingTerm P n x y) :
    y = 0 ↔ x ∈ (P.below n).σ := by
  rw [← h.lc]
  exact P.leadingTerm_zero _

lemma add_order (m n : ℕ) :
    ((m, 0) : Weight) + n • leadingWeight = (m, n) := by
  ext <;> simp [leadingWeight]

lemma ofWeightPreserving (h : LeadingTerm P n x y) (w : x ∈ P.weightSpace (m, 0)) :
    y ∈ (P.grading leadingWeight).weightSpace (m, n) := by
  rw [← h.lc, ← add_order]
  exact P.leadingTerm_weight _ _ _ _ _ w

lemma lift (f : P.Fits twoStepWeight)
    (w : y ∈ (P.grading leadingWeight).weightSpace (m, n)) :
    ∃ x, LeadingTerm P n x y ∧ x ∈ P.weightSpace (m, 0) := by
  have h : P.Fits .gradedFiltered :=
    ⟨fun v e => f.mask v (fun he => e he.1), f.cut⟩
  obtain ⟨x, eqn⟩ := P.surjective_secondLeadPiece h (add_order m n) ⟨y, w⟩
  exact ⟨x.val, ⟨x.property.1, congrArg Subtype.val eqn⟩, x.property.2⟩

lemma concentrated (f : P.Fits twoStepWeight)
    (early : ∀ x, x ∈ P.weightSpace 0 → x ∈ P.F 0) :
    Concentrated (P.grading leadingWeight) := by
  rintro ⟨_,_ | n⟩ rfl e
  · exact (e rfl).elim
  apply le_bot_iff.mp
  intro y w
  obtain ⟨x, h, k⟩ := lift f w
  exact h.vanishes.mpr (P.F_mono (Nat.zero_le n) (early _ k))

end LeadingTerm

end

end OAI.CategoryTheory.BigradedDG.SquareZero
