import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.BigradedDG.Morita.BaseChangeMates
import OAI.CategoryTheory.BigradedDG.Morita.RestrictionOfPairings
import OAI.CategoryTheory.DG.GraphBaseChange.BarCriterion
import OAI.CategoryTheory.DG.MarkedBimodule.Spans

/-!
Mates of graph squares transport across equivalences at all four vertices while respecting their
cohomology marks.
-/

/-! ## Mate of a strict graph square -/

namespace OAI.CategoryTheory.DG.GraphBaseChange

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Bicategory MoritaObj.Coherence DerivedHom

variable {A B C D : DG.DGCat}

/-- Strict discharge for the counit. -/
def counit (t : A ⟶ C) :
    BigradedDG.Morita.BalancedPairing (cograph t) (graphModule t)
      (BigradedDG.Morita.IndexedCategory.ofCategory C).diagonal :=
  (BigradedDG.Morita.IndexedCategory.ofCategory C).diagonal.returnBalancedPairing (strict t)

def counitDerivedHom (t : A ⟶ C) :
    DerivedHom (cograph t ⊚ graphModule t) (BigradedDG.Morita.IndexedCategory.ofCategory
        C).diagonal :=
  ho (GraphBaseChange.counit t).barMap.asHom

def restrictionBarAugmentation (j : C ⟶ D) (i : B ⟶ D) :
    BigradedDG.Morita.BalancedPairing (graphModule j) (cograph i) (restrictedDiag j i) :=
  (cograph i).restrictBalancedPairing (strict j)

lemma restrictionBarAugmentation_quasi (j : C ⟶ D) (i : B ⟶ D) :
    (restrictionBarAugmentation j i).barMap.QuasiIso :=
  (cograph i).restrictMap_quasi (strict j)

def restrictionIso (j : C ⟶ D) (i : B ⟶ D) :
    Ho.of (graphModule j ⊚ cograph i) ≅ Ho.of (restrictedDiag j i) :=
  (restrictionBarAugmentation_quasi j i).weakEquiv.isoHo

lemma restrictionIso_hom (j : C ⟶ D) (i : B ⟶ D) :
    (restrictionIso j i).hom = ho (restrictionBarAugmentation j i).barMap.asHom :=
  WeakEq.isoHo_hom _

private def evalGraph (t : A ⟶ C) (j : C ⟶ D) :
    BigradedDG.Morita.BalancedPairing (cograph t) (graphModule (t ≫ j)) (graphModule j) :=
  evalRestriction t (graphModule j)

private def evalRight (j : C ⟶ D) (i : B ⟶ D) :
    BigradedDG.Morita.BalancedPairing (restrictedDiag j i) (graphModule i) (graphModule j) :=
  (graphModule j).returnBalancedPairing (strict i)

variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D} {k : A ⟶ D}

def composeGraphsDerivedHom (h : s ≫ i = k) :
    DerivedHom (graphModule s ⊚ graphModule i) (graphModule k) :=
  ho (composeGraphs h).barMap.asHom

lemma graphCompEquiv_ho (h : s ≫ i = k) :
    (graphCompEquiv h).derivedHom = composeGraphsDerivedHom h := by
  rw [graphCompEquiv, BigradedDG.Morita.BimoduleMap.toDerivedIso,
      BigradedDG.Morita.Zigzag.forward_derivedHom]
  rfl

lemma commuteGraphs_ho_composeGraphs (h : s ≫ i = t ≫ j) :
    (commuteGraphs h).derivedHom ≫ composeGraphsDerivedHom (s := t) (i := j) rfl =
      composeGraphsDerivedHom h := by
  let e := graphCompEquiv (s := t) (i := j) rfl
  rw [← graphCompEquiv_ho, ← graphCompEquiv_ho, commuteGraphs,
      BigradedDG.Morita.Zigzag.trans_derivedHom, Category.assoc]
  exact congrArg ((graphCompEquiv h).derivedHom ≫ ·) e.derivedIso.inv_hom_id |>.trans
    (Category.comp_id _)

private lemma counit_graphComp (t : A ⟶ C) (j : C ⟶ D) :
    (α (cograph t) (graphModule t) (graphModule j)).inv ≫ append (counitDerivedHom t)
      (graphModule j) ≫ (l (graphModule j)).hom =
      prepend (cograph t) (composeGraphsDerivedHom (s := t) (i := j) rfl) ≫
        ho (evalGraph t j).barMap.asHom := by
  rw [l_hom]
  exact BigradedDG.Morita.BalancedPairing.reassociate_derived (GraphBaseChange.counit t)
    (graphModule j).leftBalancedPairing
    (composeGraphs (s := t) (i := j) rfl) (evalGraph t j)
    (fun _ _ _ _ _ _ _ => ((graphModule j).underlying.assocLeft ..).symm)

private lemma graphComp_eval (h : s ≫ i = t ≫ j) :
    (α (cograph t) (graphModule s) (graphModule i)).hom ≫
      prepend (cograph t) (composeGraphsDerivedHom h) ≫ ho (evalGraph t j).barMap.asHom =
    append (ho (barMap h).asHom) (graphModule i) ≫ ho (evalRight j i).barMap.asHom := by
  refine BigradedDG.Morita.BalancedPairing.associator_derived (barBarAugmentation h) (evalRight j i)
    (composeGraphs h) (evalGraph t j) ?_
  intro y a x z v w p
  rw [barBarAugmentation_pairing, composeGraphs_pairing]
  exact ((BigradedDG.Morita.IndexedCategory.ofCategory D).assoc ..).symm

private lemma eval_counit (j : C ⟶ D) (i : B ⟶ D) :
    (α (graphModule j) (cograph i) (graphModule i)).hom ≫
      prepend (graphModule j) (counitDerivedHom i) ≫ (r (graphModule j)).hom =
    append (restrictionIso j i).hom (graphModule i) ≫ ho (evalRight j i).barMap.asHom := by
  rw [r_hom, restrictionIso_hom]
  exact BigradedDG.Morita.BalancedPairing.associator_derived (restrictionBarAugmentation j i)
    (evalRight j i)
    (GraphBaseChange.counit i) (graphModule j).rightBalancedPairing
    (fun _ _ _ _ _ _ _ => ((BigradedDG.Morita.IndexedCategory.ofCategory D).assoc ..).symm)

lemma moritaMate_commuteGraphs (h : s ≫ i = t ≫ j)
    (adj₁ : (graphModule t).morita ⊣ (cograph t).morita)
    (adj₂ : (graphModule i).morita ⊣ (cograph i).morita)
    (e₁ : DerivedHom.counit adj₁ = counitDerivedHom t) (e₂ : DerivedHom.counit adj₂ =
        counitDerivedHom i) :
    moritaMate adj₁ adj₂ (commuteGraphs h).derivedHom = ho (barMap h).asHom ≫
      (restrictionIso j i).inv := by
  rw [moritaMate_iff, e₁, e₂, counit_graphComp, ← prepend_comp_assoc,
      commuteGraphs_ho_composeGraphs, graphComp_eval, eval_counit,
      ← append_comp_assoc, Category.assoc (ho (barMap h).asHom), Iso.inv_hom_id,
      Category.comp_id]

end

end OAI.CategoryTheory.DG.GraphBaseChange

/-! Fill in a `BeckChevalley` square from one after equivalences at all four corners, including
compatibility on cohomological marks. Used via `TransfersExactSquares`. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG.MateSquare

open _root_.CategoryTheory hiding mateEquiv iterated_mateEquiv_conjugateEquiv
open _root_.CategoryTheory.Bicategory
local infixr:81 " ◁ₘ " => Bicategory.whiskerLeft
local infixl:81 " ▷ₘ " => Bicategory.whiskerRight

universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

variable {a b c d : B}

def Invertible (u : c ⟶ d) : Prop :=
  ∃ v : d ⟶ c, Nonempty (u ≫ v ≅ 𝟙 c) ∧ Nonempty (v ≫ u ≅ 𝟙 d)

variable {u : c ⟶ d}

lemma Invertible.post (h : Invertible u) (a : B) : (postcomp a u).IsEquivalence := by
  obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := h
  exact .mk' (postcomp a v)
    (associatorNatIsoLeft a u v ≪≫
      (postcomposing a c c).mapIso η ≪≫ rightUnitorNatIso ..).symm
    (associatorNatIsoLeft a v u ≪≫
      (postcomposing a d d).mapIso ε ≪≫ rightUnitorNatIso ..)

lemma Invertible.detect (h : Invertible u) {f g : a ⟶ c} (η : f ⟶ g)
    (k : IsIso (η ▷ₘ u)) : IsIso η := by
  have := h.post a
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (postcomp a u) k _

lemma Invertible.fill (h : Invertible u) {f g : a ⟶ c} (ξ : f ≫ u ⟶ g ≫ u) [IsIso ξ] :
    ∃ η : f ⟶ g, IsIso η ∧ η ▷ₘ u = ξ := by
  have := h.post a
  obtain ⟨η, e⟩ := (postcomp a u).map_surjective ξ
  change η ▷ₘ u = ξ at e
  exact ⟨η, h.detect _ (e.symm ▸ (show IsIso ξ from inferInstance)), e⟩

lemma Invertible.adj (h : Invertible u) :
    ∃ v : d ⟶ c, ∃ p : u ⊣ v, IsIso p.unit ∧ IsIso p.counit := by
  obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε
  refine ⟨v, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩, ?_, ?_⟩
  · exact (show IsIso e.unit.hom from inferInstance)
  · exact (show IsIso e.counit.hom from inferInstance)

variable {l : a ⟶ c} {r : c ⟶ a} {l' : b ⟶ d} {r' : d ⟶ b}
  {s : a ⟶ b} {j : c ⟶ d}

lemma iso_mate (L : l ⊣ r) (L' : l' ⊣ r') (hs : Invertible s) (hj : Invertible j)
    (α : s ≫ l' ⟶ l ≫ j) [IsIso α] :
    IsIso (mateEquiv L L' α) := by
  obtain ⟨_, S, _, _⟩ := hs.adj
  obtain ⟨_, J, _, _⟩ := hj.adj
  rw [← (mateEquiv J S).symm_apply_apply (mateEquiv L L' α),
    iterated_mateEquiv_conjugateEquiv, Bicategory.mateEquiv_symm_apply]
  rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_symm_apply]
  infer_instance

lemma mate_shift (L : l ⊣ r) (L' : l' ⊣ r') {s' : a ⟶ b} {j' : c ⟶ d}
    (σ : s' ⟶ s) (τ : j ⟶ j') (α : s ≫ l' ⟶ l ≫ j) :
    mateEquiv L L' (σ ▷ₘ l' ≫ α ≫ l ◁ₘ τ) =
      r ◁ₘ σ ≫ mateEquiv L L' α ≫ τ ▷ₘ r' := by
  rw [Bicategory.mateEquiv_apply', Bicategory.mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r ◁ₘ (s' ◁ₘ L'.unit ≫ σ ▷ₘ (l' ≫ r'))
        ⊗≫ r ◁ₘ α ▷ₘ r' ⊗≫ ((r ≫ l) ◁ₘ τ ≫ L.counit ▷ₘ j') ▷ₘ r' ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange, whisker_exchange L.counit τ]
      bicategory

variable {a' b' c' d' : B}
  {t : a ⟶ c} {i : b ⟶ d}
  {s' : a' ⟶ b'} {t' : a' ⟶ c'} {i' : b' ⟶ d'} {j' : c' ⟶ d'}
  {p : a ⟶ a'} {q : b ⟶ b'} {v : c ⟶ c'} {z : d ⟶ d'}
variable (σ : s ≫ q ≅ p ≫ s') (τ : t ≫ v ≅ p ≫ t')
  (φ : i ≫ z ≅ q ≫ i') (ψ : j ≫ z ≅ v ≫ j')

/-- Put together two links between sides of squares. -/
def paste : (s ≫ i) ≫ z ⟶ p ≫ (s' ≫ i') :=
  leftAdjointSquare.vcomp σ.hom φ.hom

def Commutes (α : s ≫ i ⟶ t ≫ j) (β : s' ≫ i' ⟶ t' ≫ j') : Prop :=
  α ▷ₘ z ≫ paste τ ψ = paste σ φ ≫ p ◁ₘ β

local instance : IsIso (paste σ φ) := by
  unfold paste leftAdjointSquare.vcomp
  infer_instance

open Category

lemma fill (hz : Invertible z) (β : s' ≫ i' ⟶ t' ≫ j') [IsIso β] :
    ∃ α : s ≫ i ⟶ t ≫ j, IsIso α ∧ Commutes σ τ φ ψ α β := by
  obtain ⟨α, h, e⟩ := hz.fill (paste σ φ ≫ p ◁ₘ β ≫ inv (paste τ ψ))
  exact ⟨α, h, by simp only [Commutes, e, assoc, IsIso.inv_hom_id, comp_id]⟩

lemma paste_eq {α : s ≫ i ⟶ t ≫ j} {β : s' ≫ i' ⟶ t' ≫ j'}
    (e : Commutes σ τ φ ψ α β) :
    leftAdjointSquare.vcomp α φ.inv =
      σ.hom ▷ₘ i' ≫ leftAdjointSquare.vcomp τ.inv β ≫ t ◁ₘ ψ.inv := by
  unfold Commutes paste leftAdjointSquare.vcomp at e
  rw [← cancel_epi ((α_ s i z).hom ≫ s ◁ₘ φ.hom ≫ (α_ _ _ _).inv),
    ← cancel_mono (t ◁ₘ ψ.hom ≫ (α_ _ _ _).inv ≫ τ.hom ▷ₘ j' ≫ (α_ _ _ _).hom)]
  simpa only [leftAdjointSquare.vcomp, assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    comp_id] using e

variable {k : c ⟶ a} {n : d ⟶ b} {k' : c' ⟶ a'} {n' : d' ⟶ b'}

lemma isIso_mate_of_commutes {α : s ≫ i ⟶ t ≫ j} {β : s' ≫ i' ⟶ t' ≫ j'}
    (T : t ⊣ k) (I : i ⊣ n) (T' : t' ⊣ k') (I' : i' ⊣ n')
    (hp : Invertible p) (hq : Invertible q) (hv : Invertible v) (hz : Invertible z)
    (e : Commutes σ τ φ ψ α β)
    (hb : IsIso (mateEquiv T' I' β)) : IsIso (mateEquiv T I α) := by
  have hτ := iso_mate T T' hp hv τ.inv
  have hφ := iso_mate I I' hq hz φ.inv
  have h : IsIso (mateEquiv T I' (leftAdjointSquare.vcomp α φ.inv)) := by
    rw [paste_eq σ τ φ ψ e, mate_shift, Bicategory.mateEquiv_vcomp T T' I']
    unfold rightAdjointSquare.vcomp
    infer_instance
  rw [Bicategory.mateEquiv_vcomp T I I', rightAdjointSquare.vcomp,
    isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact hq.detect _ h

end DG.MateSquare

namespace BigradedDG.Morita.QuasiFunctorSquare

open _root_.CategoryTheory Bicategory DG DG.DerivedHom Function

variable {U X Y Z : Type} {A : IndexedCategory U} {B : IndexedCategory X} {C : IndexedCategory Y}
  {D : IndexedCategory Z}
variable {s : U → X} {t : U → Y} {i : X → Z} {j : Y → Z}
variable {S : QuasiFunctor A B s} {T : QuasiFunctor A C t} {I : QuasiFunctor B D i}
  {J : QuasiFunctor C D j}
variable (k : QuasiFunctorSquare S T I J)

lemma mateMap_all_iff (p : RightAdjoint T) (n : RightAdjoint I) :
    (∀ x y, Bijective (k.mateMap p (x := x) (y := y))) ↔
      IsIso (moritaMate p.adjunction n.adjunction k.compositeEquivalence.derivedHom) := by
  simp_rw [k.mateMap_bijective_iff p n p.adjunction n.adjunction rfl rfl]
  exact ⟨fun h => isIso_of_fiberH _ (fun y x => h x y), fun _ _ _ => fiberH_bijective ..⟩

lemma exact_iff_mate_isIso (p : RightAdjoint T) (n : RightAdjoint I) :
    k.Exact ↔ IsIso (moritaMate p.adjunction n.adjunction k.compositeEquivalence.derivedHom) := by
  constructor
  · rintro ⟨q, h⟩
    exact (moritaMate_iso_change q.adjunction n.adjunction p.adjunction n.adjunction
        k.compositeEquivalence.derivedHom).mp
      ((k.mateMap_all_iff q n).mp h)
  · exact fun h => ⟨p, (k.mateMap_all_iff p n).mpr h⟩

end BigradedDG.Morita.QuasiFunctorSquare

namespace DG.GraphBaseChange

open _root_.CategoryTheory Bicategory DerivedHom

variable {A B C D : DG.DGCat}

def graphAdj (t : A ⟶ C) : (graphModule t).morita ⊣ (cograph t).morita :=
  (MarkedDG.strictRight (strict t)).adjunction

private lemma graphAdj_pairing (t : A ⟶ C) :
    DerivedHom.counit (graphAdj t) = counitDerivedHom t := by
  change (MarkedDG.strictRight (strict t)).counit.derivedHom = _
  unfold MarkedDG.strictRight
  simp only [BigradedDG.Morita.BimoduleMap.toZigzag, BigradedDG.Morita.Zigzag.forward_derivedHom]
  rfl

variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

lemma square_exact_iff (h : s ≫ i = t ≫ j) :
    (square h).Exact ↔ BeckChevalley s t i j := by
  rw [(square h).exact_iff_mate_isIso (MarkedDG.strictRight (strict t))
      (MarkedDG.strictRight (strict i)),
    ← barMap_quasi_iff_bc h]
  change IsIso (moritaMate (graphAdj t) (graphAdj i) (commuteGraphs h).derivedHom) ↔
    WeakEq (barMap h).asHom
  rw [moritaMate_commuteGraphs h _ _ (graphAdj_pairing t) (graphAdj_pairing i),
      isIso_comp_right_iff]
  exact ⟨CofCategory.sat _, WeakEq.isIso⟩

end DG.GraphBaseChange

namespace DG.GraphBaseChange

open _root_.CategoryTheory DerivedHom MoritaObj.Coherence

variable {U X Y Z U' X' Y' Z' : Type}
  {A : BigradedDG.Morita.IndexedCategory U} {B : BigradedDG.Morita.IndexedCategory X}
    {C : BigradedDG.Morita.IndexedCategory Y} {D : BigradedDG.Morita.IndexedCategory Z}
  {A' : BigradedDG.Morita.IndexedCategory U'} {B' : BigradedDG.Morita.IndexedCategory X'}
    {C' : BigradedDG.Morita.IndexedCategory Y'} {D' : BigradedDG.Morita.IndexedCategory Z'}
  {p : BigradedDG.Morita.Bimodule A A'} {q : BigradedDG.Morita.Bimodule B B'}
    {v : BigradedDG.Morita.Bimodule C C'} {z : BigradedDG.Morita.Bimodule D D'}

abbrev ComparisonIso (p : BigradedDG.Morita.Bimodule A A') (q : BigradedDG.Morita.Bimodule B B')
    (s : BigradedDG.Morita.Bimodule A B) (s' : BigradedDG.Morita.Bimodule A' B') :=
  Ho.of (s ⊚ q) ≅ Ho.of (p ⊚ s')

namespace ComparisonIso

variable {s : BigradedDG.Morita.Bimodule A B} {i : BigradedDG.Morita.Bimodule B D}
  {s' : BigradedDG.Morita.Bimodule A' B'} {i' : BigradedDG.Morita.Bimodule B' D'}
variable (σ : ComparisonIso p q s s') (φ : ComparisonIso q z i i')

abbrev moritaIso : s.morita ≫ q.morita ≅ p.morita ≫ s'.morita := σ

def paste : DerivedHom ((s ⊚ i) ⊚ z) (p ⊚ (s' ⊚ i')) :=
  (α s i z).hom ≫ prepend s φ.hom ≫ (α s q i').inv ≫
    append σ.hom i' ≫ (α p s' i').hom

def MatchesClasses {a b a' b'} (x : s.cohomology a b) (P : p.cohomology a a')
    (Q : q.cohomology b b')
    (x' : s'.cohomology a' b') : Prop :=
  fiberH σ.hom (x ⋈ Q) = P ⋈ x'

lemma paste_atH {a b d a' b' d'}
    {x : s.cohomology a b} {P : p.cohomology a a'} {Q : q.cohomology b b'}
      {x' : s'.cohomology a' b'}
    {y : i.cohomology b d} {H : z.cohomology d d'} {y' : i'.cohomology b' d'}
    (h : σ.MatchesClasses x P Q x') (k : φ.MatchesClasses y Q H y') :
    (σ.paste φ).fiberH ((x ⋈ y) ⋈ H) = P ⋈ x' ⋈ y' := by
  unfold MatchesClasses at h k
  simp only [paste, fiberH_comp, fiberH_α, prepend_barPair, k, fiberH_α_inv, append_barPair, h]

end ComparisonIso

variable {s : U → X} {t : U → Y} {i : X → Z} {j : Y → Z}
  {S : BigradedDG.Morita.QuasiFunctor A B s} {T : BigradedDG.Morita.QuasiFunctor A C t}
    {I : BigradedDG.Morita.QuasiFunctor B D i} {J : BigradedDG.Morita.QuasiFunctor C D j}
  {s' : U' → X'} {t' : U' → Y'} {i' : X' → Z'} {j' : Y' → Z'}
  {S' : BigradedDG.Morita.QuasiFunctor A' B' s'} {T' : BigradedDG.Morita.QuasiFunctor A' C' t'}
    {I' : BigradedDG.Morita.QuasiFunctor B' D' i'} {J' : BigradedDG.Morita.QuasiFunctor C' D' j'}
variable (σ : ComparisonIso p q S.bimodule S'.bimodule)
  (τ : ComparisonIso p v T.bimodule T'.bimodule)
  (φ : ComparisonIso q z I.bimodule I'.bimodule) (ψ : ComparisonIso v z J.bimodule J'.bimodule)

def CompatibleSquares (k : BigradedDG.Morita.QuasiFunctorSquare S T I J)
    (k' : BigradedDG.Morita.QuasiFunctorSquare S' T' I' J') :
    Prop :=
  append k.compositeEquivalence.derivedHom z ≫ τ.paste ψ = σ.paste φ ≫
    prepend p k'.compositeEquivalence.derivedHom

lemma realize (α : DerivedHom (S.bimodule ⊚ I.bimodule) (T.bimodule ⊚ J.bimodule)) [IsIso α] :
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T I J, k.compositeEquivalence.derivedHom = α := by
  obtain ⟨ξ, e⟩ := exists_derivedEquiv_of_isIso α
  choose cell h using fun a =>
    ((T.compose J).universal a _).surjective (ξ.cohomMap ((S.compose I).mark a))
  exact ⟨⟨cell, ξ, fun a => (h a).symm⟩, e⟩

private lemma fill_comparisonSquares (hz : MateSquare.Invertible z.morita)
    (k' : BigradedDG.Morita.QuasiFunctorSquare S' T' I' J') :
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T I J, CompatibleSquares σ τ φ ψ k k' := by
  have h : IsIso k'.compositeEquivalence.derivedHom :=
    (show IsIso k'.compositeEquivalence.derivedIso.hom from inferInstance)
  have h' :
      IsIso (show S'.bimodule.morita ≫ I'.bimodule.morita ⟶ T'.bimodule.morita ≫ J'.bimodule.morita
      from k'.compositeEquivalence.derivedHom) := h
  obtain ⟨α, hα, e⟩ := @MateSquare.fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    σ.moritaIso τ.moritaIso φ.moritaIso ψ.moritaIso hz k'.compositeEquivalence.derivedHom h'
  obtain ⟨k, w⟩ := @realize _ _ _ _ _ _ _ _ _ _ _ _ S T I J α hα
  exact ⟨k, by unfold CompatibleSquares; rw [w]; exact e⟩

/-- Lift an exact square along equivalences at its four corners. -/
lemma through_comparisonSquares (hp : MateSquare.Invertible p.morita)
    (hq : MateSquare.Invertible q.morita)
    (hv : MateSquare.Invertible v.morita) (hz : MateSquare.Invertible z.morita)
    {k' : BigradedDG.Morita.QuasiFunctorSquare S' T' I' J'} (h : k'.Exact) :
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T I J, k.Exact ∧
      CompatibleSquares σ τ φ ψ k k' := by
  obtain ⟨k, e⟩ := fill_comparisonSquares σ τ φ ψ hz k'
  refine ⟨k, (k.exact_iff_mate_isIso T.rightAdjointData I.rightAdjointData).mpr ?_, e⟩
  exact MateSquare.isIso_mate_of_commutes σ.moritaIso τ.moritaIso φ.moritaIso ψ.moritaIso
    T.rightAdjointData.adjunction I.rightAdjointData.adjunction T'.rightAdjointData.adjunction I'.rightAdjointData.adjunction
    hp hq hv hz (α := k.compositeEquivalence.derivedHom) (β := k'.compositeEquivalence.derivedHom)
    e ((k'.exact_iff_mate_isIso T'.rightAdjointData I'.rightAdjointData).mp h)

variable {σ τ φ ψ}
variable {k : BigradedDG.Morita.QuasiFunctorSquare S T I J}
  {k' : BigradedDG.Morita.QuasiFunctorSquare S' T' I' J'}

lemma CompatibleSquares.point
    (e : CompatibleSquares σ τ φ ψ k k') {a : U} {a' b' c' d' f'}
    {P : p.cohomology a a'} {Q : q.cohomology (s a) b'} {R : v.cohomology (t a) c'}
    {H : z.cohomology (i (s a)) d'} {G : z.cohomology (j (t a)) f'}
    {sx : S'.bimodule.cohomology a' b'} {tx : T'.bimodule.cohomology a' c'}
    {ix : I'.bimodule.cohomology b' d'} {jx : J'.bimodule.cohomology c' f'}
    (hσ : σ.MatchesClasses (S.mark a) P Q sx)
    (hτ : τ.MatchesClasses (T.mark a) P R tx)
    (hφ : φ.MatchesClasses (I.mark (s a)) Q H ix)
    (hψ : ψ.MatchesClasses (J.mark (t a)) R G jx)
    {w : D'.cohomHom d' f'} (hw : G ◁ w = k.cell a ▷ H) :
    P ⋈ k'.compositeEquivalence.cohomMap (sx ⋈ ix) = P ⋈ ((tx ⋈ jx) ◁ w) := by
  have h := congrArg (fun g => fiberH g ((S.mark a ⋈ I.mark (s a)) ⋈ H)) e
  have cell :
      k.compositeEquivalence.cohomMap (S.mark a ⋈ I.mark (s a)) =
        (T.mark a ⋈ J.mark (t a)) ◁ k.cell a := k.via.app _
  rw [fiberH_comp, fiberH_comp, append_barPair, BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      cell, BigradedDG.Morita.barPairing_balance, ← hw,
    ← BigradedDG.Morita.barPairing_rightAction, fiberH_rightAct, ComparisonIso.paste_atH τ ψ hτ hψ, BigradedDG.Morita.barPairing_rightAction,
    ComparisonIso.paste_atH σ φ hσ hφ, prepend_barPair, BigradedDG.Morita.Zigzag.derivedHom_cohomology] at h
  exact h.symm

lemma CompatibleSquares.matchesComposite
    (e : CompatibleSquares σ τ φ ψ k k') {a : U} {a'}
    {P : p.cohomology a a'} {Q : q.cohomology (s a) (s' a')} {R : v.cohomology (t a) (t' a')}
    {H : z.cohomology (i (s a)) (i' (s' a'))} {G : z.cohomology (j (t a)) (j' (t' a'))}
    (hσ : σ.MatchesClasses (S.mark a) P Q (S'.mark a'))
    (hτ : τ.MatchesClasses (T.mark a) P R (T'.mark a'))
    (hφ : φ.MatchesClasses (I.mark (s a)) Q H (I'.mark (s' a')))
    (hψ : ψ.MatchesClasses (J.mark (t a)) R G (J'.mark (t' a')))
    (hp : Function.Injective (fun x : (T'.bimodule ⊚ J'.bimodule).cohomology a'
          (i' (s' a')) => P ⋈ x))
    {w : D'.cohomHom (i' (s' a')) (j' (t' a'))} (hw : G ◁ w = k.cell a ▷ H) :
    w = k'.cell a' := by
  apply ((T'.compose J').universal a' _).injective
  exact (hp (e.point hσ hτ hφ hψ hw)).symm.trans (k'.via.app a')

end DG.GraphBaseChange

namespace DG.MarkedBimodule.PureEquiv
open GrassmannH GraphBaseChange _root_.CategoryTheory

variable {L W : Type*} {A A' : PointedDGCat L} {B B' : PointedDGCat L}

lemma invertible (a : PureEquiv A A') : MateSquare.Invertible a.hom.bimodule.morita :=
  ⟨a.inv.bimodule.morita, ⟨a.hom_inv.iso⟩, ⟨a.inv_hom.iso⟩⟩

def markAt (a : PureEquiv A A') {r x x'} (e : x = A.mark r) (e' : x' = A'.mark r) :
    a.hom.bimodule.cohomology x x' :=
  e.symm ▸ e'.symm ▸ a.hom_pure.classOfMark r

lemma markAt_mapHomology (a : PureEquiv A A') {r s x x' y y'}
    (e : x = A.mark r) (e' : x' = A'.mark r)
    (g : y = A.mark s) (g' : y' = A'.mark s)
    (h : A.dg.cohomHom x y) (k : x' = y') :
    ∃ w : A'.dg.cohomHom x' y', a.markAt g g' ◁ w = h ▷ a.markAt e e' ∧
      (w = transportId A'.cat k → ∀ (u : A'.mark r = A'.mark s),
        a.mapHomology (s := r) (t := s) (e ▸ g ▸ h) = transportId A'.cat u) := by
  subst_vars
  exact ⟨_, a.hom_pure.mapHomology_eq a.isEquivalence.universalLeft h, fun l _ => l⟩

section
variable (a : PureEquiv A A') (b : PureEquiv B B')
  {f : A.cat.Obj → B.cat.Obj} {f' : A'.cat.Obj → B'.cat.Obj}
  (F : BigradedDG.Morita.QuasiFunctor A.dg B.dg f) (F' : BigradedDG.Morita.QuasiFunctor A'.dg B'.dg
      f')

structure PreservesMarks (σ : ComparisonIso a.hom.bimodule b.hom.bimodule F.bimodule F'.bimodule) :
    Prop where
  map_mark {r x} : x = A.mark r → f x = B.mark r
  map_mark' {r x'} : x' = A'.mark r → f' x' = B'.mark r
  matchesClasses {r x x'} (e : x = A.mark r) (e' : x' = A'.mark r) :
    σ.MatchesClasses (F.mark x) (a.markAt e e') (b.markAt (map_mark e) (map_mark' e')) (F'.mark x')

def HasMarkedComparison : Prop :=
  ∃ σ : ComparisonIso a.hom.bimodule b.hom.bimodule F.bimodule F'.bimodule,
    PreservesMarks a b F F' σ

end

private lemma matchesClasses_coeff {U X U' X' : Type}
    {H : BigradedDG.Morita.IndexedCategory U} {K : BigradedDG.Morita.IndexedCategory X}
      {H' : BigradedDG.Morita.IndexedCategory U'} {K' : BigradedDG.Morita.IndexedCategory X'}
    {p : BigradedDG.Morita.Bimodule H H'} {q : BigradedDG.Morita.Bimodule K K'}
    {f : U → X} {f' : U' → X'}
    (F : BigradedDG.Morita.QuasiFunctor H K f) (F' : BigradedDG.Morita.QuasiFunctor H' K' f')
    (σ : ComparisonIso p q F.bimodule F'.bimodule)
    {x x'} (P : p.grassmannH x x') (Q : q.grassmannH (f x) (f' x'))
    (h : DerivedHom.mapGrassmannH σ.hom (F.grassmannMark x ⋈ₕ Q) = P ⋈ₕ F'.grassmannMark x') :
    σ.MatchesClasses (F.mark x) (Grassmann.coeff ∅ P) (Grassmann.coeff ∅ Q) (F'.mark x') := by
  rw [BigradedDG.Morita.QuasiFunctor.grassmannMark_barPairing,
      BigradedDG.Morita.QuasiFunctor.grassmannMark, GrassmannH.barPair,
      post_pure_right _ _ (F'.degree_mark x')] at h
  exact congrArg (Grassmann.coeff ∅) h

private lemma markedComparison_ofQuasiFunctor
    {D D' : DG.DGCat} {f : A.cat.Obj → D.Obj} {f' : A'.cat.Obj → D'.Obj}
    (F : BigradedDG.Morita.QuasiFunctor A.dg (BigradedDG.Morita.IndexedCategory.ofCategory D) f)
      (F' : BigradedDG.Morita.QuasiFunctor A'.dg (BigradedDG.Morita.IndexedCategory.ofCategory D')
        f')
    (a : PureEquiv A A')
    (b : PureEquiv (PointedDGCat.mk D (f ∘ A.mark)) (PointedDGCat.mk D' (f' ∘ A'.mark)))
    (h : F.markedBimodule A.mark ◆ₛ b.hom ≈ₛ a.hom ◆ₛ F'.markedBimodule A'.mark) :
    HasMarkedComparison a b F F' := by
  refine ⟨h.iso, fun e => congrArg f e, fun e => congrArg f' e, ?_⟩
  rintro r x x' rfl rfl
  exact matchesClasses_coeff F F' h.iso (a.hom.mark r) (b.hom.mark r) (h.iso_mark r)

private lemma markedComparison_aux
    {D D' : DG.DGCat} {f : A.cat.Obj → D.Obj} {f' : A'.cat.Obj → D'.Obj}
    (F : BigradedDG.Morita.QuasiFunctor A.dg (BigradedDG.Morita.IndexedCategory.ofCategory D) f)
      (F' : BigradedDG.Morita.QuasiFunctor A'.dg (BigradedDG.Morita.IndexedCategory.ofCategory D')
        f')
    {d d'} (a : PureEquiv A A')
    (b : PureEquiv (PointedDGCat.mk D d) (PointedDGCat.mk D' d'))
    (u : A ⟶ PointedDGCat.mk D d) (u' : A' ⟶ PointedDGCat.mk D' d')
    (e : u.map = F.markedMap) (e' : u'.map = F'.markedMap)
    (h : u.markedGraph ◆ₛ b.hom ≈ₛ a.hom ◆ₛ u'.markedGraph) :
    HasMarkedComparison a b F F' := by
  have hd : f ∘ A.mark = d := by
    funext r
    have t := u.map_mark r
    rw [e] at t
    exact t
  have hd' : f' ∘ A'.mark = d' := by
    funext r
    have t := u'.map_mark r
    rw [e'] at t
    exact t
  subst d d'
  have he : u = PointedDGCat.ofQuasiFunctor A F := PointedDGCat.Hom.ext e
  have he' : u' = PointedDGCat.ofQuasiFunctor A' F' := PointedDGCat.Hom.ext e'
  subst u u'
  exact markedComparison_ofQuasiFunctor F F' a b <|
    ((PointedDGCat.markedGraph_ofQuasiFunctor A F).symm.comp_right _).trans <|
      h.trans ((PointedDGCat.markedGraph_ofQuasiFunctor A' F').comp_left _)

lemma HasCommutingLifts.markedComparison
    {a : PureEquiv A A'} {b : PureEquiv B B'}
    {f : A.cat.Obj → B.cat.Obj} {F : BigradedDG.Morita.QuasiFunctor A.dg B.dg f}
    {f' : A'.cat ⟶ B'.cat} (h : a.HasCommutingLifts b F f') :
    HasMarkedComparison a b F (graph f') := by
  obtain ⟨u, u', e, e', h⟩ := h
  exact markedComparison_aux F (graph f') a b u u' e e' h

end DG.MarkedBimodule.PureEquiv

namespace DG

open MarkedBimodule GraphBaseChange

instance transfersExactSquares : TransfersExactSquares where
  transfer := by
    intro L W y z A B C A' B' C' D D' a b c d fs ft fi fj S T I J s' t' i' j' S0 T0 I0 J0 bc
    obtain ⟨σ, s⟩ := S0.markedComparison
    obtain ⟨τ, t⟩ := T0.markedComparison
    obtain ⟨φ, i⟩ := I0.markedComparison
    obtain ⟨ψ, j⟩ := J0.markedComparison
    obtain ⟨k, h, e⟩ :=
      through_comparisonSquares σ τ φ ψ a.invertible b.invertible c.invertible d.invertible
      ((square_exact_iff bc.sq.w).mpr bc)
    refine ⟨k, h, ?_⟩
    intro r e₁ e₂ e₃
    obtain ⟨w, hw, eq⟩ := d.markAt_mapHomology
      e₁ (i.map_mark' (s.map_mark' (r := r) rfl)) e₂ (j.map_mark' (t.map_mark' (r := r) rfl))
      (k.cell _) (object_eq bc.sq.w _)
    exact eq (e.matchesComposite (s.matchesClasses (r := r) rfl rfl) (t.matchesClasses rfl rfl)
      (i.matchesClasses (s.map_mark rfl) (s.map_mark' rfl)) (j.matchesClasses (t.map_mark rfl) (t.map_mark' rfl))
      (a.hom_pure.insertMark_bij a.isEquivalence.universalLeft _ _ _).injective hw) e₃

end DG

end

end OAI.CategoryTheory
