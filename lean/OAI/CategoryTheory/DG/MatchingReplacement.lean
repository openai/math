import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.SubsetDiagram.Factorization

/-!
Successive replacements at subsets of prescribed cardinalities make the matching maps trivial
fibrations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

lemma splitByInter (s x : Set I) : DisjointUnion x (x ∩ s) (x ∩ sᶜ) :=
  ⟨disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right,
    by rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]⟩

lemma DisjointUnion.clip (p : DisjointUnion x a b) (s : Set I) :
    DisjointUnion (x ∩ s) (a ∩ s) (b ∩ s) :=
  ⟨p.disj.mono Set.inter_subset_left Set.inter_subset_left,
    by rw [← Set.union_inter_distrib_right, p.union_eq]⟩

namespace SubsetDiagram
variable (R : SubsetDiagram I C) (s : Set I)

def clip : SubsetDiagram I C where
  obj x := R.obj (x ∩ s)
  unit := (eqToIso (congrArg R.obj (Set.empty_inter s))) ≪≫ R.unit
  split p := R.decompose (p.toDisjointUnion.clip s)
  flip _ := R.decompose_flip _
  coassoc _ _ _ _ := R.decompose_coassoc _ _ _ _

def pair : SubsetDiagram I C := (R.clip s).product (R.clip sᶜ)

lemma decompose_empty {a b : Set I} (p : DisjointUnion ∅ a b) (ha : a = ∅) (hb : b = ∅) :
    R.decompose p ≫ ((eqToHom (congrArg R.obj ha) ≫ R.unit.hom) ⊗ₘ
      (eqToHom (congrArg R.obj hb) ≫ R.unit.hom)) ≫ (λ_ _).hom =
        R.unit.hom := by
  subst a; subst b
  rw [eqToHom_refl, id_comp, tensorHom_def, assoc,
    R.decompose_emptyLeft_assoc ∅, ← leftUnitor_inv_naturality_assoc]
  simp

lemma inter_compat (p : ProperSplit x a b) :
    R.decompose (splitByInter s x) ≫ (R.pair s).split p =
      R.split p ≫ (R.decompose (splitByInter s a) ⊗ₘ R.decompose (splitByInter s b)) := by
  rw [← R.decompose_parts p]
  exact R.decompose_square (splitByInter s x) (p.toDisjointUnion.clip s) (p.toDisjointUnion.clip sᶜ)
    p.toDisjointUnion (splitByInter s a) (splitByInter s b)

def separate : R ⟶ R.pair s where
  app x := R.decompose (splitByInter s x)
  unit := R.decompose_empty (splitByInter s ∅) (Set.empty_inter _) (Set.empty_inter _)
  split := R.inter_compat s

lemma decompose_iso_if_degen (p : DisjointUnion x a b) (h : a = ∅ ∨ b = ∅) :
    IsIso (R.decompose p) := by
  rcases h with e | e
  · subst a
    have := p.emptyRight_eq
    subst b
    rw [R.decompose_emptyLeft_eq x]
    infer_instance
  · subst b
    have := p.emptyLeft_eq
    subst a
    rw [R.decompose_emptyRight_eq x]
    infer_instance

lemma pair_inter_iso (x : Set I) : IsIso ((R.pair s).decompose (splitByInter s x)) := by
  rcases Set.eq_empty_or_nonempty (x ∩ s) with h | h
  · exact decompose_iso_if_degen _ _ (.inl h)
  rcases Set.eq_empty_or_nonempty (x ∩ sᶜ) with h' | h'
  · exact decompose_iso_if_degen _ _ (.inr h')
  let p : ProperSplit x (x ∩ s) (x ∩ sᶜ) := ⟨splitByInter s x, h, h'⟩
  have : IsIso (R.decompose ((splitByInter s x).clip s)) := by
    apply decompose_iso_if_degen
    exact .inr (by rw [Set.inter_assoc]; simp)
  have : IsIso (R.decompose ((splitByInter s x).clip sᶜ)) := by
    apply decompose_iso_if_degen
    exact .inl (by rw [Set.inter_assoc]; simp)
  rw [decompose_parts _ p]
  change IsIso ((R.decompose ((splitByInter s x).clip s) ⊗ₘ
    R.decompose ((splitByInter s x).clip sᶜ)) ≫ tensorμ _ _ _ _)
  let (A B D E : C) := tensorμ_iso A B D E
  infer_instance

private lemma isIso_of_composites {D : Type u} [Category.{v} D] {w x y z : D}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z)
    (l : IsIso (f ≫ g)) (r : IsIso (g ≫ h)) :
    IsIso f := by
  have : Mono g := mono_of_mono _ h
  refine ⟨g ≫ inv (f ≫ g), ?_, ?_⟩
  · rw [← assoc, IsIso.hom_inv_id]
  rw [← cancel_mono g, assoc, assoc, IsIso.inv_hom_id, comp_id, id_comp]

variable [HasLimitsOfSize.{0, 0} C]

/-- If blocks separate along the panel cut, then mixed blocks already are matching objects. -/
lemma toMatching_iso (hall : ∀ y : Set I, IsIso (R.decompose (splitByInter s y)))
    (pmix : ProperSplit x (x ∩ s) (x ∩ sᶜ)) : IsIso (R.toMatching x) := by
  -- Graft the tip, to reduce checking relations in matching objects to working directly with splits
  -- of a `SubsetDiagram` S.
  obtain ⟨S, i, e, w, v, lower⟩ := R.replaceOneSubset x pmix.nonempty
    _ (R.toMatching x) (𝟙 _) (comp_id _)
  have : IsIso (S.toMatching x) := by
    have : IsIso (i.matching x) :=
      i.isIso_matching fun y hy => lower y hy.1.ne
    rw [id_comp] at v
    exact IsIso.of_isIso_fac_left v

  have square (y : Set I) (ha : y ∩ s ≠ x) (hb : y ∩ sᶜ ≠ x) :
      IsIso (i.app y ≫ (S.separate s).app y) := by
    have := lower _ ha
    have := lower _ hb
    have := hall y
    change IsIso (i.app y ≫ S.decompose (splitByInter s y))
    rw [i.decompose]
    infer_instance
  have : IsIso ((S.separate s).matching x) := by
    apply Hom.isIso_matching
    intro y hy
    have ha : y ∩ s ⊂ x := lt_of_le_of_lt Set.inter_subset_left hy.1
    have hb : y ∩ sᶜ ⊂ x := lt_of_le_of_lt Set.inter_subset_left hy.1
    have := square y ha.ne hb.ne
    have := lower y hy.1.ne
    exact IsIso.of_isIso_comp_left (i.app y) _
  have : IsIso (i.app x) := by
    apply isIso_of_composites (i.app x) ((S.separate s).app x) ((S.pair s).toMatching x)
    · exact square x pmix.left_ssub.ne pmix.right_ssub.ne
    · rw [← Hom.toMatching_naturality]
      infer_instance
  exact IsIso.of_isIso_fac_right w

lemma pair_toMatching_iso (pmix : ProperSplit x (x ∩ s) (x ∩ sᶜ)) :
    IsIso ((R.pair s).toMatching x) :=
  (R.pair s).toMatching_iso s (R.pair_inter_iso s) pmix

omit [HasLimitsOfSize.{0, 0} C] in
lemma separate_pure (h : x ∩ s = ∅ ∨ x ∩ sᶜ = ∅) :
    IsIso ((R.separate s).app x) :=
  R.decompose_iso_if_degen (splitByInter s x) h

lemma separate_pure_relMatching (h : x ∩ s = ∅ ∨ x ∩ sᶜ = ∅) :
    IsIso ((R.separate s).relMatching x) := by
  have := R.separate_pure s h
  have : IsIso ((R.separate s).matching x) := by
    apply Hom.isIso_matching
    intro y hy
    apply separate_pure
    have sub {t : Set I} (e : x ∩ t = ∅) : y ∩ t = ∅ := by
      rw [← Set.subset_empty_iff, ← e]
      exact Set.inter_subset_inter_left _ hy.1.1
    exact Or.imp sub sub h
  exact IsIso.of_isIso_fac_right ((R.separate s).relMatching_snd x)

variable [HasCofFactorization C]
attribute [local instance] trivialFib_mul

lemma separate_relMatching_trivialFib (h : x.Nontrivial → trivialFib C (R.toMatching x)) :
    trivialFib C ((R.separate s).relMatching x) := by
  by_cases hp : x ∩ s = ∅ ∨ x ∩ sᶜ = ∅
  · have := R.separate_pure_relMatching s hp
    exact (trivialFib C).of_isIso _
  rw [not_or, ← Ne.eq_def, ← Ne.eq_def,
    ← Set.nonempty_iff_ne_empty, ← Set.nonempty_iff_ne_empty] at hp
  have p : ProperSplit x (x ∩ s) (x ∩ sᶜ) := ⟨splitByInter s x, hp.1, hp.2⟩
  have := R.pair_toMatching_iso s p
  rw [← (trivialFib C).cancel_right_of_respectsIso _
    (pullback.fst _ _), Hom.relMatching_fst]
  exact h p.nontrivial

variable [MatchingAcyclicity C] [Finite I]

lemma inter_leg_trivialFib
    (h : ∀ y, y ⊂ x → y.Nontrivial → trivialFib C (R.toMatching y))
    (p : ProperSplit x (x ∩ s) (x ∩ sᶜ)) :
    trivialFib C (R.leg p) := by
  have hm : trivialFib C ((R.separate s).matching x) :=
    MatchingAcyclicity.trivialFib_matching _ x fun y hy _ => R.separate_relMatching_trivialFib s (h y hy)
  have esta : IsIso ((R.pair s).split p) := by
    rw [← decompose_parts _ p]
    exact R.pair_inter_iso s x
  have := R.pair_toMatching_iso s p
  have : IsIso ((R.pair s).leg p) :=
    IsIso.of_isIso_fac_left ((R.pair s).toMatching_leg p)
  have : IsIso ((R.separate s).app (x ∩ s)) :=
    R.separate_pure s (.inr (by rw [Set.inter_assoc]; simp))
  have : IsIso ((R.separate s).app (x ∩ sᶜ)) :=
    R.separate_pure s (.inl (by rw [Set.inter_assoc]; simp))
  rw [← (trivialFib C).cancel_right_of_respectsIso _
    ((R.separate s).app (x ∩ s) ⊗ₘ (R.separate s).app (x ∩ sᶜ)), ← Hom.matching_leg]
  exact MorphismProperty.RespectsIso.postcomp _ _ _ hm

end SubsetDiagram

lemma DisjointUnion.exists_inter (p : DisjointUnion x a b) :
    ∃ s : Set I, a = x ∩ s ∧ b = x ∩ sᶜ := by
  refine ⟨a, (Set.inter_eq_self_of_subset_right p.left_sub).symm, ?_⟩
  rw [← p.union_eq, Set.union_inter_distrib_right]
  have := p.disj
  simp [Set.inter_eq_self_of_subset_left this.subset_compl_left]

namespace SubsetDiagram
variable [HasLimitsOfSize.{0, 0} C]

variable [HasCofFactorization C] [MatchingAcyclicity C] [Finite I]
attribute [local instance] trivialFib_mul

lemma leg_trivialFib (R : SubsetDiagram I C) (p : ProperSplit x a b)
    (h : ∀ y, y ⊂ x → y.Nontrivial → trivialFib C (R.toMatching y)) :
    trivialFib C (R.leg p) := by
  obtain ⟨s, ha, hb⟩ := p.toDisjointUnion.exists_inter
  subst a; subst b
  exact R.inter_leg_trivialFib s h p

end SubsetDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

namespace SubsetDiagram
variable [HasLimitsOfSize.{0, 0} C]

def LocalReplacement.subsingleton {K : Type*} [Category* K] (A : K ⥤ SubsetDiagram I C)
    {F : C ⥤ C} (eta : 𝟭 C ⟶ F)
    (x : Set I) (h : x.Nonempty ∧ ¬ x.Nontrivial) : LocalReplacement A x where
  core := A ⋙ ev x ⋙ F
  incl _ := eta.app _
  via k := (A.obj k).lift {
    val := fun q => (h.2 q.nontrivial).elim
    flip := fun q => (h.2 q.nontrivial).elim
    coassoc := fun q => (h.2 q.nontrivial).elim
  }
  fac _ := SubsetDiagram.hom_ext _ (fun q => (h.2 q.nontrivial).elim)
  incl_natural f := eta.naturality ((A.map f).app x)
  via_natural _ := SubsetDiagram.hom_ext _ (fun q => (h.2 q.nontrivial).elim)
  empty e := (h.1.ne_empty e).elim

section Coating
variable (I C) {F : C ⥤ C} (eta : 𝟭 C ⟶ F)

open Classical in
def singletonReplacement (x : Set I) : LocalReplacement (𝟭 (SubsetDiagram I C)) x :=
  if h : x.Nonempty ∧ ¬ x.Nontrivial then LocalReplacement.subsingleton _ eta x h
  else LocalReplacement.unchanged _ _

def replaceSingletons : SubsetDiagram I C ⥤ SubsetDiagram I C :=
  replace (singletonReplacement I C eta)

def singletonInclusion : 𝟭 (SubsetDiagram I C) ⟶ replaceSingletons I C eta :=
  replaceIncl _

lemma singletonInclusion_subsingleton (R : SubsetDiagram I C) (x : Set I)
    (h : x.Nonempty ∧ ¬ x.Nontrivial) :
    ∃ e : F.obj (R.obj x) ≅ ((replaceSingletons I C eta).obj R).obj x,
      eta.app _ ≫ e.hom = ((singletonInclusion I C eta).app R).app x := by
  change ∃ e : F.obj (R.obj x) ≅ (singletonReplacement I C eta x).core.obj R,
    eta.app _ ≫ e.hom = (singletonReplacement I C eta x).incl R
  rw [singletonReplacement, dite_eq_left h]
  exact ⟨Iso.refl _, comp_id _⟩

lemma singletonInclusion_other (R : SubsetDiagram I C) (x : Set I)
    (h : ¬ (x.Nonempty ∧ ¬ x.Nontrivial)) :
    IsIso (((singletonInclusion I C eta).app R).app x) := by
  change IsIso ((singletonReplacement I C eta x).incl R)
  rw [singletonReplacement, dite_eq_right h]
  exact inferInstanceAs (IsIso (𝟙 (R.obj x)))

end Coating

/-- The functor of forming the tip map. -/
def matchingArrow (x : Set I) : SubsetDiagram I C ⥤ Arrow C where
  obj R := Arrow.mk (R.toMatching x)
  map f := Arrow.homMk (f.app x) (f.matching x) (f.toMatching_naturality x).symm
  map_id := by
    intro R
    ext
    · rfl
    · exact id_matching R x
  map_comp := by
    intro R S T f g
    ext
    · rfl
    · exact comp_matching f g x

variable [HasCofFactorization C]

lemma LocalReplacement.factorMatching {K : Type*} [Category* K] (A : K ⥤ SubsetDiagram I C)
    (x : Set I) (hne : x.Nonempty) :
    ∃ r : LocalReplacement A x, (∀ k, cof C (r.incl k)) ∧ (∀ k, trivialFib C (r.via k)) := by
  let t := MorphismProperty.functorialFactorizationData (cof C) (trivialFib C)
  let P := A ⋙ matchingArrow x
  exact ⟨{
    core := P ⋙ t.Z
    incl := fun k => t.i.app (P.obj k)
    via := fun k => t.p.app (P.obj k)
    fac := fun k => t.fac_app (f := P.obj k)
    incl_natural := fun f => t.i.naturality (P.map f)
    via_natural := fun f => t.p.naturality (P.map f)
    empty := fun e => (hne.ne_empty e).elim
  }, fun k => t.hi (P.obj k), fun k => t.hp (P.obj k)⟩

variable (I C)

structure MatchingReplacement (p : ℕ → Prop) where
  functor : SubsetDiagram I C ⥤ SubsetDiagram I C
  eta : 𝟭 _ ⟶ functor
  cof (R : SubsetDiagram I C) : pointwiseCof I C (eta.app R)
  acyclicMatching (R : SubsetDiagram I C) : (functor.obj R).AcyclicMatchingBelow p
  fixed (R : SubsetDiagram I C) (x : Set I)
    (h : ¬ (p x.ncard ∧ x.Nontrivial)) : IsIso ((eta.app R).app x)

variable [Finite I]

lemma matchingReplacement_stage (p : ℕ → Prop) (n : ℕ) :
    Nonempty (MatchingReplacement I C (fun m => p m ∧ m < n)) := by
  induction n with
  | zero =>
    exact ⟨{
      functor := 𝟭 _
      eta := 𝟙 _
      cof := fun R x => (cof C).id_mem (R.obj x)
      acyclicMatching := fun _ _ h => (Nat.not_lt_zero _ h.2).elim
      fixed := fun R x _ => inferInstanceAs (IsIso (𝟙 (R.obj x)))
    }⟩
  | succ n ih =>
    obtain ⟨P⟩ := ih
    have one (x : Set I) : ∃ r : LocalReplacement P.functor x,
        (∀ R, cof C (r.incl R)) ∧
        (¬ (p x.ncard ∧ x.ncard = n ∧ x.Nontrivial) →
          ∀ R, IsIso (r.incl R)) ∧
        (p x.ncard ∧ x.ncard < n+1 ∧ x.Nontrivial →
          ∀ R, trivialFib C (r.via R)) := by
      by_cases h : p x.ncard ∧ x.ncard = n ∧ x.Nontrivial
      · obtain ⟨r, hr, tr⟩ := LocalReplacement.factorMatching P.functor x h.2.2.nonempty
        exact ⟨r, hr, fun hn => (hn h).elim, fun _ => tr⟩
      · refine ⟨LocalReplacement.unchanged _ _, fun R => (cof C).id_mem ((P.functor.obj R).obj x),
          fun _ R => inferInstanceAs (IsIso (𝟙 ((P.functor.obj R).obj x))), ?_⟩
        rintro ⟨hp, hn, hx⟩ R
        have lt : x.ncard < n :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp hn) fun e => h ⟨hp, e, hx⟩
        exact P.acyclicMatching R ⟨hp, lt⟩ hx
    choose r hc hi ht using one
    refine ⟨{
      functor := replace r
      eta := P.eta ≫ replaceIncl r
      cof := fun R x => (cof C).comp_mem _ _ (P.cof R x) (hc x R)
      acyclicMatching := ?_
      fixed := ?_
    }⟩
    · rintro R x ⟨hp, hn⟩ hx
      rw [← replace_toMatching]
      have : IsIso (((replaceIncl r).app R).matching x) := by
        apply Hom.isIso_matching
        intro y hy
        have lt := properPieces.lt_ncard hy
        exact hi y (fun h => by have := h.2.1; omega) R
      exact MorphismProperty.RespectsIso.postcomp _ _ _ (ht x ⟨hp, hn, hx⟩ R)
    · intro R x h
      have : IsIso ((P.eta.app R).app x) :=
        P.fixed R x (fun pp => h ⟨⟨pp.1.1, Nat.lt_succ_of_lt pp.1.2⟩, pp.2⟩)
      have : IsIso ((r x).incl R) :=
        hi x (fun pp => h ⟨⟨pp.1, by rw [pp.2.1]; exact Nat.lt_succ_self _⟩, pp.2.2⟩) R
      exact inferInstanceAs (IsIso ((P.eta.app R).app x ≫ (r x).incl R))

def matchingReplacement (p : ℕ → Prop) : MatchingReplacement I C p :=
  let P := Classical.choice (matchingReplacement_stage I C p (Nat.card I + 1))
  {
    functor := P.functor
    eta := P.eta
    cof := P.cof
    acyclicMatching := fun R x hp => P.acyclicMatching R ⟨hp, Nat.lt_succ_iff.2 x.ncard_le_card⟩
    fixed := fun R x h => P.fixed R x (fun h' => h ⟨h'.1.1, h'.2⟩)
  }

def replaceMatching (p : ℕ → Prop) : SubsetDiagram I C ⥤ SubsetDiagram I C :=
  (matchingReplacement I C p).functor

def toReplacement (p : ℕ → Prop) : 𝟭 _ ⟶ replaceMatching I C p :=
  (matchingReplacement I C p).eta

variable {I C}

lemma replaceMatching_acyclicMatching (p : ℕ → Prop) (R : SubsetDiagram I C) :
    ((replaceMatching I C p).obj R).AcyclicMatchingBelow p :=
  (matchingReplacement I C p).acyclicMatching R

lemma toReplacement_cof (p : ℕ → Prop) (R : SubsetDiagram I C) :
    pointwiseCof I C ((toReplacement I C p).app R) :=
  (matchingReplacement I C p).cof R

lemma toReplacement_fixed (p : ℕ → Prop) (R : SubsetDiagram I C) (x : Set I)
    (h : ¬ (p x.ncard ∧ x.Nontrivial)) :
    IsIso (((toReplacement I C p).app R).app x) :=
  (matchingReplacement I C p).fixed R x h

variable [MatchingAcyclicity C]
attribute [local instance] trivialFib_mul

lemma AcyclicMatchingBelow.split {p : ℕ → Prop} {R : SubsetDiagram I C}
    (h : R.AcyclicMatchingBelow p) (hp : Antitone p) (hx : p x.ncard) (q : ProperSplit x a b) :
    trivialFib C (R.split q) := by
  rw [← R.toMatching_leg q]
  exact (trivialFib C).comp_mem _ _ (h hx q.nontrivial) (R.leg_trivialFib q fun y hy hny =>
    h (hp (properPieces.lt_ncard ⟨hy, hny.nonempty⟩).le hx) hny)

variable [Relative C] [CofCategory C] [RelativeTensor C]

lemma toReplacement_app_weakEq {p : ℕ → Prop} (hp : Antitone p) {R : SubsetDiagram I C}
    (h : R.SegalBelow p) : WeakEq ((toReplacement I C p).app R) := by
  intro x
  change WeakEq (((toReplacement I C p).app R).app x)
  induction x using (wellFounded_lt (α := Set I)).induction with
  | h x ih =>
    by_cases hx : p x.ncard ∧ x.Nontrivial
    · obtain ⟨a, b, q⟩ := ProperSplit.exists_of_nontrivial hx.2
      apply (WeakEq.left (trivialFib_weakEq ((replaceMatching_acyclicMatching p R).split hp hx.1
              q))).mp
      rw [Hom.split]
      exact (h hx.1 q).comp ((ih a q.left_ssub).tensor (ih b q.right_ssub))
    · have := toReplacement_fixed p R x hx
      exact WeakEq.iso _

end SubsetDiagram

end

end OAI.CategoryTheory.DG
