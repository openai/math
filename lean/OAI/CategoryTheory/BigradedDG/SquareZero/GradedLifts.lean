import OAI.CategoryTheory.BigradedDG.SquareZero.HomogeneousExtension

/-!
A lift of the base comparison induces maps on each weight compatible with splitting.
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

open Category

variable {A : SplitDiagram J DG.DGCat} {U : SplitDiagram J (FilteredCat c)}

lemma RegularGrade.intro {a : A ⟶ U.postObj (FilteredCat.weightZero c)} {n}
    (allow : (1, n) ∈ c.weights)
    (bij : ∀ x i j, Function.Bijective ((a.app x).map i j))
    (low : ∀ x i j m,
      ((U.obj x).filtration ((a.app x).obj i) ((a.app x).obj j)).weightSpace (0, m+1) = ⊥) :
    RegularGrade (baseMap a) n where
  allow := allow
  bij i j := bij _ i j
  concentrated := by
    rintro x i j ⟨_, _ | m⟩ rfl h
    · exact False.elim (h rfl)
    · exact low x i j m

lemma WHomTransport.quasiIso {X Y : FilteredCat c} {f : X ⟶ Y} {w i j i' j' a}
    (h : WHomTransport f w i j i' j' a) (g : WeakEq f) : a.QuasiIso := by
  have ff : DGCat.QuasiFullyFaithful f.underlying := (FilteredCat.homotopical_total c g).1
  obtain ⟨_, tr, _⟩ := id h
  rw [h.same (.of tr w) rfl]
  apply tr.pass.weakEq_weight
  obtain ⟨rfl, rfl, rfl⟩ := tr
  exact ff i j

namespace RegularGrade

variable {t : BaseMap A (filteredDiagram U)} {n : ℕ} (r : RegularGrade t n)

lemma bijectiveFace : BijectiveFace r.homogeneousExtension.toExtensionData := by
  intro x i j
  exact (Chains.iso_iff (r.iso i j).inv).mp inferInstance

lemma quasiIso (w) {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j')
    (g : WeakEq (U.map hf)) :
    (r.homogeneousExtension.map w hf I J').QuasiIso :=
  (r.homTransport w hf I J').quasiIso g

lemma segalCondition (h : U.Segal) : SegalCondition r.homogeneousExtension.toExtensionData := by
  change SegalCondition r.extensionData
  constructor
  · intro x a b p q d i j i' j' i'' j'' I J'
    rw [r.formula]
    apply (quasiIso_comp_left ((r.componentCoproduct_homTransport d I J' false).quasiIso (h d))
        _).mpr
    let := iso_zero (U.obj a) (U.obj b) (t.index i') (t.index j') (t.index i'') (t.index j'')
    exact WeakEq.iso (gradedProjection _ _ _ _ _ _ 0 0 0)
  · intro x a b p q d i j i' j' i'' j'' I J'
    rw [r.formula, r.formula]
    exact (HomologyProduct.pre ((r.componentCoproduct_homTransport d I J' true).quasiIso (h d))).mpr
      (homologyProduct_one _ _ _ _ _ _ rfl r.allow (r.concentrated i' j') (r.concentrated i'' j''))

/-- The inclusions of charge cells form a `Marking`. -/
def marking : Marking t r.homogeneousExtension where
  realizeHom w _ i j := r.send w i j
  onBase _ := r.onBase
  left w _ := r.left w
  right w _ := r.right w
  action := by intros; exact r.action ..
  splitMap := by
    intro x a b p q d i j i' j' i'' j'' I J'
    have z := gradedProjection_one (U.obj a) (U.obj b)
      (t.index i') (t.index j') (t.index i'') (t.index j'')
      rfl r.allow (r.concentrated i' j') (r.concentrated i'' j'')
    apply Eq.trans (r.componentCoproduct_includeWeight d I J' true).symm
    rw [← id_comp (includeWeight ..)]
    erw [← z, Preadditive.add_comp, Preadditive.comp_add]
    rfl

end RegularGrade

variable {M : SplitDiagram J (FilteredCat GradingBounds.gradedFiltered.truncateFirst.unfiltered)}
  {T : SplitDiagram J (FilteredCat .bigraded)}

lemma appIso {B : SplitDiagram J DG.DGCat} (g : A ≅ B) (x) : IsIso (g.hom.app x) :=
  ⟨g.inv.app x, congrArg (fun f : A ⟶ A => f.app x) g.hom_inv_id,
    congrArg (fun f : B ⟶ B => f.app x) g.inv_hom_id⟩

lemma regularGrade_zero_of_iso (g : A ≅ M.postObj (FilteredCat.weightZero _)) :
    RegularGrade (baseMap g.hom) 0 := by
  apply RegularGrade.intro
  · exact ⟨rfl, le_rfl⟩
  · intro x i j
    have := appIso g x
    exact (Chains.iso_iff _).mp (HomTransport.iso (f := asIso (g.hom.app x))
      (HomTransport.refl (g.hom.app x) i j))
  · intro x i j m
    apply ((M.obj x).fits _ _).mask
    intro h
    have : m+1 = 0 := h.1
    contradiction

structure BaseEquivalence (a : A ⟶ T.postObj (FilteredCat.weightZero _)) : Prop where
  bij (x i j) : Function.Bijective ((a.app x).map i j)
  ess (x) : DGCat.EssSurjH₀ (a.app x)
  weightZero (x i j m) :
    ((T.obj x).filtration ((a.app x).obj i) ((a.app x).obj j)).weightSpace (0, m+1) = ⊥

variable {a : A ⟶ T.postObj (FilteredCat.weightZero _)}

lemma BaseEquivalence.level (h : BaseEquivalence a) (n) :
    RegularGrade (baseMap a) n :=
  .intro (Set.mem_univ _) h.bij h.weightZero

abbrev GradedComparisonLift (g : A ≅ M.postObj (FilteredCat.weightZero _))
    (h : BaseEquivalence a) :=
  FilteredComparison (regularGrade_zero_of_iso g).homogeneousExtension
    (fun n => (h.level n).homogeneousExtension)

namespace Marking
variable {t : BaseMap A (filteredDiagram U)} {s : Extension A}
  (m : Marking t s) {n : ℕ}

def HasWeight (n : ℕ) : Prop :=
  ∀ x i j v, m.realizeHom true x i j v ∈ (t.bifiltration i j).weightSpace (componentWeight n true)

variable (r : RegularGrade t n) (h : m.HasWeight n)

include h in
lemma realizeHom_ok (w) (x i j v) :
    m.realizeHom w x i j v ∈ (t.bifiltration i j).weightSpace (componentWeight n w) := by
  cases w
  · rw [m.onBase, app_comp]
    exact t.weight ..
  · exact h ..

def projectedMap (w x i j) :
    s.component w x i j ⟶ r.homogeneousExtension.component w x i j :=
  m.realizeHom w x i j ≫ proj _ (componentWeight n w)

include h in
lemma projectedMap_includeWeight (w x i j) :
    m.projectedMap r w x i j ≫ r.send w i j = m.realizeHom w x i j :=
  DFunLike.ext _ _ fun _ => WeightFiltration.component_of _ (m.realizeHom_ok h ..)

include h in
lemma bad_componentWeight {w} (x i j) {w'} (e : componentWeight n w ≠ componentWeight n w') :
    m.realizeHom w x i j ≫ proj (t.bifiltration i j) (componentWeight n w') = 0 :=
  DFunLike.ext _ _ fun _ => proj_zero _ (m.realizeHom_ok h ..) e

section
variable {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
  (d : Cuts p q)
  {i j i' j' i'' j''}
  (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')

include h in
lemma projectedMap_split_total {w l k} (δ : SplitsWeight w l k) :
    m.projectedMap r w x i j ≫ r.homogeneousExtension.split δ d I J' =
      (m.realizeHom w x i j ≫ t.splitMap d I J') ≫
        projectTensor (U.obj a) (U.obj b) _ _ _ _ (componentWeight n l) (componentWeight n k) := by
  change _ ≫ r.extensionData.split δ d I J' = _
  rw [r.formula, gradedProjection, ← assoc (r.componentCoproduct ..),
      r.componentCoproduct_includeWeight]
  erw [← assoc, ← assoc _ (r.send ..), m.projectedMap_includeWeight r h]

lemma split_component {w l k} (δ : SplitsWeight w l k) (l' k' : Bool)
    (fee : componentWeight n l' + componentWeight n k' ∈ c.weights) :
    (s.split δ d I J' ≫ (m.realizeHom l a i' j' ⊗ₘ m.realizeHom k b i'' j'') ≫
      t.tensorMap i' j' i'' j'') ≫
      projectTensor (U.obj a) (U.obj b) _ _ _ _ (componentWeight n l') (componentWeight n k') =
    s.split δ d I J' ≫
      ((m.realizeHom l a i' j' ≫ proj _ (componentWeight n l')) ⊗ₘ
       (m.realizeHom k b i'' j'' ≫ proj _ (componentWeight n k'))) := by
  unfold BaseMap.tensorMap
  erw [assoc, assoc, projectTensor_pack _ _ _ _ _ _ fee, tensorHom_comp_tensorHom]

include h in
lemma lose_left
    {w l k l' k' : Bool} (δ : SplitsWeight w l k) (e : componentWeight n l ≠ componentWeight n l') :
    s.split δ d I J' ≫
      ((m.realizeHom l a i' j' ≫ proj (t.bifiltration _ _) (componentWeight n l')) ⊗ₘ
       (m.realizeHom k b i'' j'' ≫ proj (t.bifiltration _ _) (componentWeight n k'))) = 0 := by
  rw [m.bad_componentWeight h _ _ _ e, tensor_zero_left, Limits.comp_zero]

include h in
lemma projectedMap_split {w l k} (δ : SplitsWeight w l k) :
    m.projectedMap r w x i j ≫ r.homogeneousExtension.split δ d I J' =
    s.split δ d I J' ≫ (m.projectedMap r l a i' j' ⊗ₘ m.projectedMap r k b i'' j'') := by
  rw [m.projectedMap_split_total r h]
  have fee : componentWeight n l + componentWeight n k ∈ c.weights := by rw [δ.rate_add]; exact r.componentWeight_mem w
  cases w
  · rw [m.splitMap_nil, m.split_component _ _ _ _ _ _ fee]
    cases l <;> cases k
    · rfl
    all_goals simp [SplitsWeight] at δ
  · rw [m.splitMap, Preadditive.add_comp, m.split_component _ _ _ _ _ _ fee,
        m.split_component _ _ _ _ _ _ fee]
    have ne : componentWeight n false ≠ componentWeight n true := fun e => by have : (0:ℕ)=1 := congrArg Prod.fst e; contradiction
    cases l <;> cases k
    · simp [SplitsWeight] at δ
    · exact (congrArg (· + _) (m.lose_left h d I J' (k' := true) (.l true) ne.symm)).trans
        (zero_add _)
    · exact (congrArg (_ + ·) (m.lose_left h d I J' (k' := false) (.r true) ne)).trans
        (add_zero _)
    · simp [SplitsWeight] at δ

end

def realize {s' : Extension A} (k : Marking t s')
    (f : ∀ w x i j, s.component w x i j ⟶ s'.component w x i j)
    (sq : ∀ w x i j, f w x i j ≫ k.realizeHom w x i j = m.realizeHom w x i j)
    (hinj : ∀ w x i j, Function.Injective (k.realizeHom w x i j))
    (tinj : ∀ x i j, Function.Injective (t.homMap (x := x) i j))
    (split : ∀ {w l u} (δ : SplitsWeight w l u)
      {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
      {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j''),
      f w x i j ≫ s'.split δ d I J' =
        s.split δ d I J' ≫ (f l a i' j' ⊗ₘ f u b i'' j'')) :
    s.Hom s' where
  app := f
  left := by
    intros
    apply hinj
    rw [k.left, ← app_comp, sq, ← app_comp (f ..), sq, m.left]
  right := by
    intros
    apply hinj
    rw [k.right, ← app_comp, sq, ← app_comp (f ..), sq, m.right]
  map := by
    intro w x y g hg i j i' j' I J'
    have := (Chains.mono_iff _).mpr (hinj w y i' j')
    apply (cancel_mono (k.realizeHom w y i' j')).mp
    rw [assoc, assoc, ← k.action, ← assoc, sq, sq, m.action]
  split := split
  augmentation := by
    intro x i j
    have := (Chains.mono_iff _).mpr (tinj x i j)
    apply (cancel_mono (t.homMap i j)).mp
    rw [assoc, ← k.onBase, sq, m.onBase]

/-- Reading out a representation. -/
def transfer (h : m.HasWeight n) : s.Hom r.homogeneousExtension :=
  m.realize r.marking (m.projectedMap r) (m.projectedMap_includeWeight r h)
    (fun w _ => r.injective w) (fun _ => r.homMap_inj)
    (by intros; apply m.projectedMap_split r h)

end Marking

end

end OAI.CategoryTheory.BigradedDG.SquareZero
