import OAI.CategoryTheory.DG.DGLocalization.DetectingFamilies
import OAI.CategoryTheory.DG.ProbeCells
import OAI.CategoryTheory.DG.SplitDiagram.Localization
import OAI.CategoryTheory.DG.SplitDiagram.MatchingResolution

/-!
We localize a split diagram by induction on arity, extending the localization across compatible cell
attachments.
-/

/-! Simultaneous cell attachment for localization. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat}

theorem invertsOn_iUnion {I : Type*} (S : I → Denominators A) (f : A ⟶ B) :
    InvertsClasses (⋃ i, S i) f ↔ ∀ i, InvertsClasses (S i) f := by
  simp only [InvertsClasses, Set.mem_iUnion]
  exact ⟨fun h i s hs => h s ⟨i, hs⟩, fun h s ⟨i, hi⟩ => h i s hi⟩

theorem invertsD_iUnion [Relative DG.DGCat] [HasCofFactorization DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat]
    [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization] {I : Type*}
      (S : I → Denominators A) (d : DerivedHom A B) :
    InvertsDerived (⋃ i, S i) d ↔ ∀ i, InvertsDerived (S i) d := by
  obtain ⟨r, rfl⟩ := (dgCat_stable B).roof d
  simp_rw [RightRoof.inverts_iff, invertsOn_iUnion]

variable {I : Type} {X Y : I → DG.DGCat} {S : ∀ i, Denominators (X i)}
    {f : ∀ i, X i ⟶ Y i} {t : ∀ i, X i ⟶ A} {a : A ⟶ B} {b : ∀ i, Y i ⟶ B}

theorem JointPushout.cellAt (w : JointPushout (fun _ => 𝟭 DG.DGCat) t f a b)
    (cells : ∀ i, LocalizingCell (S i) (f i)) :
    LocalizingCell (⋃ i, (S i).image (t i)) a where

  inverts := by
    rw [invertsOn_iUnion]
    intro i
    have e : t i ≫ a = f i ≫ b i := w.w i
    rw [← invertsClasses_comp, e]
    exact (cells i).inverts.post _
  extend g hg := by
    simp_rw [invertsOn_iUnion, ← invertsClasses_comp] at hg
    choose k hk using fun i => (cells i).extend _ (hg i)
    obtain ⟨_, e, _⟩ := w.exists_desc g k (fun i => (hk i).symm)
    exact ⟨_, e⟩
  liftSq g p u e hg hp := by
    simp_rw [invertsOn_iUnion, ← invertsClasses_comp] at hg
    have eq (i : I) : f i ≫ b i ≫ u = (t i ≫ g) ≫ p := by
      have := w.w i
      dsimp only [Functor.id_map] at this
      rw [← assoc, ← this, assoc, e, assoc]
    choose k hk wk using fun i => (cells i).liftSq _ p _ (eq i) (hg i) hp
    obtain ⟨l, el, wl⟩ := w.exists_desc g k (fun i => (hk i).symm)
    refine ⟨l, el, w.ext (by rw [← assoc, el, e]) ?_⟩
    dsimp only [Functor.id_map] at wl ⊢
    intro i
    rw [← assoc, wl, wk]

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits SplitDiagram
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization.ArityLocalize

variable {J : Type} [SmallCategory J] [HasProjections J]
variable [Relative DG.DGCat]
variable {X Y Z : SplitDiagram J DG.DGCat} {S : ∀ x, Denominators (X.obj x)}
    {f : X ⟶ Y} {n : ℕ}

/-- Approximation to localization. -/
structure Progress (S : ∀ x, Denominators (X.obj x)) (n : ℕ) (f : X ⟶ Y) : Prop where
  epi (x : J) : Epi (ho (f.app x))
  lift {x : J} {D : DG.DGCat} {d : DerivedHom (X.obj x) D} :
    InvertsDerived (S x) d → ∃ e, ho (f.app x) ≫ e = d
  inverts (x : J) : arity x ≤ n → InvertsClasses (S x) (f.app x)

namespace Progress

theorem loc (p : Progress S n f) {x} (hx : arity x ≤ n) :
    Localizes (S x) (ho (f.app x)) :=
  ⟨(p.inverts x hx).ho, p.epi x, p.lift⟩

theorem zero (h : X.AdmitsLoc S) : Progress S 0 (𝟙 X) where
  epi x := by rw [id_app, ho_id]; infer_instance
  lift _ := ⟨_, by rw [id_app, ho_id, id_comp]⟩
  inverts x hx := by
    intro s hs
    rw [id_app, HomogeneousClass.map_id]
    exact h.blank (arity_eq_zero.mp (Nat.eq_zero_of_le_zero hx)) s hs

theorem post (p : Progress S n f) {g : Y ⟶ Z} (hg : WeakEq g) :
    Progress S n (f ≫ g) where
  epi x := by
    rw [comp_app, ho_comp]
    have := p.epi x
    have := (hg x).isIso
    infer_instance
  lift {x} _ _ hd := by
    obtain ⟨k, rfl⟩ := p.lift hd
    have := (hg x).isIso
    exact ⟨inv (ho (g.app x)) ≫ k, by
      rw [comp_app, ho_comp, assoc, IsIso.hom_inv_id_assoc]⟩
  inverts x hx := (p.inverts x hx).post (g.app x)

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

theorem segalBelow [RelativeTensor DG.DGCat] (p : Progress S n f)
    (h : X.AdmitsLoc S) : Y.SegalBelow (· ≤ n) := by
  intro _ hx a b _ _ c
  change _ ≤ n at hx
  have := c.arity
  exact h.weakEq_split f c (p.loc hx) (p.loc (by omega)) (p.loc (by omega))

variable [HasLimitsOfSize.{0, 0} DG.DGCat] {κ : Type} {b : κ → MatchingFactor Y}

theorem step (p : Progress S n f)
    (h : X.AdmitsLoc S)
    (cells : ∀ i, LocalizingCell ((S _).image (f.app (b i).subsetProbe.root)) (b i).inclusion)
    (covers : ∀ x, arity x = n+1 → ∃ i, (b i).subsetProbe.root = x)
    (P : MatchingAttachment Y b) : Progress S (n+1) (f ≫ P.map) where
  epi x := by
    rw [comp_app, ho_comp]
    have := p.epi x
    have := ((P.square x).cellAt (fun r => cells r.1)).localizes.epi
    infer_instance
  lift {x} _ _ hd := by
    obtain ⟨k, rfl⟩ := p.lift hd
    suffices ∃ l, ho (P.map.app x) ≫ l = k by
      obtain ⟨l, hl⟩ := this
      exact ⟨l, by rw [comp_app, ho_comp, assoc, hl]⟩
    refine ((P.square x).cellAt (fun r => cells r.1)).localizes.lifts ?_
    rw [invertsD_iUnion]
    intro r
    rw [← invertsDerived_comp, ← invertsDerived_comp, ← ho_comp_assoc, ← f.natural, ho_comp_assoc]
    exact h.activeD _ hd
  inverts x hx := by
    rcases lt_or_eq_of_le hx with hl|he
    · exact (p.inverts x (by omega)).post (P.map.app x)
    obtain ⟨i, rfl⟩ := covers x he
    rw [comp_app, ← P.comm, invertsClasses_comp]
    exact (cells i).inverts.post _

end Progress
end DGLocalization.ArityLocalize

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits SplitDiagram
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization.ArityLocalize

variable {J : Type} [SmallCategory J] [HasProjections J]
variable [Relative DG.DGCat]
variable {X Y Z : SplitDiagram J DG.DGCat} {S : ∀ x, Denominators (X.obj x)}
    {f : X ⟶ Y} {n : ℕ}

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable [RelativeTensor DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

variable (h : X.AdmitsLoc S) (p : Progress S n f)
    (sharp : Y.AcyclicMatchingBelow (· ≤ n))
include h p sharp

theorem leg_localizes {I : Type} [Finite I] (P : SubsetProbe I J) {u a b : Set I}
    (hu : arity (P.obj u) = n+1) (q : ProperSplit u a b) :
    Localizes (S _) (ho (f.app (P.obj u) ≫ (P.subsetDiagram Y).toMatching u)) := by
  have bound (t) (ht : t ⊂ u) : t.ncard ≤ n := by
    have := Set.ncard_lt_ncard ht
    rw [P.arity_obj] at hu
    omega
  have := (trivialFib_weakEq ((P.subsetDiagram Y).leg_trivialFib q
    (fun t ht => sharp P (bound t ht)))).isIso
  rw [← localizes_cancel_right _ (ho ((P.subsetDiagram Y).leg q)),
    ← ho_comp, assoc, SubsetDiagram.toMatching_leg, P.split]
  have ar (t) (ht : t ⊂ u) : arity (P.obj t) ≤ n :=
    (P.arity_obj t).trans_le (bound _ ht)
  exact h.factors_split f _ (p.loc (ar _ q.left_ssub)) (p.loc (ar _ q.right_ssub))

theorem localizingCellAt (x : J) (e : arity x = n+1) :
    ∃ b : MatchingFactor Y, b.subsetProbe.root = x ∧
      LocalizingCell ((S _).image (f.app b.subsetProbe.root)) b.inclusion := by
  have : Nonempty (Slot x) := by
    by_contra! he
    have := arity_eq_zero.mpr he
    omega
  let P := SubsetProbe.canonical x
  have hx : P.root = x := SubsetProbe.canonical_root x
  have hu : arity P.root = n+1 := by rwa [hx]
  let T := (S _).image (f.app P.root)
  suffices ∃ k, T.invert ≫ k = (P.subsetDiagram Y).toMatching Set.univ by
    obtain ⟨k, hk⟩ := this
    exact ⟨{
      I := Slot x
      subsetProbe := P
      obj := T.target
      inclusion := T.invert
      split := k
      factor := hk
    }, hx, T.localizingCell_invert⟩
  by_cases ht : (Set.univ : Set (Slot x)).Nontrivial
  · obtain ⟨_, _, q⟩ := ProperSplit.exists_of_nontrivial ht
    exact T.localizingCell_invert.extend _ ((invertsClasses_comp ..).mp
      (invertsDerived_ho.mp (leg_localizes h p sharp P hu q).inverts))
  · let k := (P.subsetDiagram Y).isTerminal_matching_of_subsingleton ht
    exact ⟨k.from _, k.hom_ext _ _⟩

theorem advance_acyclicMatching :
    ∃ (Z : SplitDiagram J DG.DGCat) (g : Y ⟶ Z), Progress S (n+1) (f ≫ g) := by
  choose b hb loc using
    fun x : {x : J // arity x = n+1} => localizingCellAt h p sharp x.val x.property
  exact ⟨_, _, p.step h loc (fun x e => ⟨⟨x, e⟩, hb _⟩) (attachMatching Y b)⟩

omit sharp

variable [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat)]

theorem advance :
    ∃ (Z : SplitDiagram J DG.DGCat) (g : Y ⟶ Z), Progress S (n+1) (f ≫ g) := by
  have anti : Antitone (· ≤ n) := fun _ _ le he => le.trans he
  obtain ⟨Z, g, hg⟩ :=
    advance_acyclicMatching h (p.post (weakEq_matchingUnit anti (p.segalBelow h)))
    (acyclicMatchingBelow_resolveMatching _ _)
  rw [assoc] at hg
  exact ⟨Z, _, hg⟩

end DGLocalization.ArityLocalize

end

end OAI.CategoryTheory.DG

/-! Passage to the colimit. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization.ArityLocalize

private theorem towerTail_final (k : ℕ) (m : Monotone (fun j => k + j)) :
    m.functor.Final := by
  have b : Monotone (fun j => j - k) := fun _ _ le => Nat.sub_le_sub_right le _
  let t : b.functor ⊣ m.functor := {
    unit := {
      app := fun j => homOfLE (show j ≤ k + (j - k) by omega)
      naturality := fun _ _ _ => Subsingleton.elim _ _
    }
    counit := {
      app := fun j => homOfLE (show k + j - k ≤ j by omega)
      naturality := fun _ _ _ => Subsingleton.elim _ _
    }
    left_triangle_components := fun _ => Subsingleton.elim _ _
    right_triangle_components := fun _ => Subsingleton.elim _ _
  }
  have := t.isRightAdjoint
  infer_instance

private theorem weakEq_eventually {C : Type*} [Category C]
    [HasCofFactorization C] [Relative C] [CofCategory C] [HasColimitsOfSize.{0, 0} C]
    {F : ℕ ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (k : ℕ) (w : ∀ n ≥ k, WeakEq (F.map (homOfLE (Nat.le_succ n)))) :
    WeakEq (c.ι.app k) := by
  have m : Monotone (fun j => k + j) := fun _ _ le => Nat.add_le_add_left le _
  have := towerTail_final k m
  exact CofCategory.weakEq_seq ((Functor.Final.isColimitWhiskerEquiv m.functor _).symm hc)
    (fun j => w (k+j) (by omega))

private theorem tower {C : Type*} [Category C] (P : ℕ → C → Prop)
    (z : C) (hz : P 0 z)
    (next : ∀ n x, P n x → ∃ y, P (n+1) y ∧ Nonempty (x ⟶ y)) :
    ∃ F : ℕ ⥤ C, ∀ n, P n (F.obj n) := by
  choose y hy t using next
  let d : (n : ℕ) → {x : C // P n x} :=
    Nat.rec ⟨z, hz⟩ (fun n x => ⟨_, hy n x.1 x.2⟩)
  exact ⟨Functor.ofSequence (X := fun n => (d n).1)
    (fun n => (t n _ (d n).2).some), fun n => (d n).2⟩

variable {J : Type} [SmallCategory J] [HasProjections J]
    [Relative DG.DGCat] {X : SplitDiagram J DG.DGCat} {S : ∀ x, Denominators (X.obj x)}

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable [RelativeTensor DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

variable [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat)]

theorem existsLocalization (h : X.AdmitsLoc S) :
    ∃ (Y : SplitDiagram J DG.DGCat) (f : X ⟶ Y), ∀ x, Localizes (S x) (ho (f.app x)) := by
  obtain ⟨F, hF⟩ := tower (fun n (x : Under X) => Progress S n x.hom)
    (.mk (𝟙 X)) (.zero h)
    (by
      intro n x p
      obtain ⟨Z, g, hg⟩ := advance h p
      exact ⟨.mk _, hg, ⟨Under.homMk g rfl⟩⟩)
  let G := F ⋙ Under.forget X
  refine ⟨colimit G, (F.obj 0).hom ≫ colimit.ι G 0, fun x => ?_⟩

  let k := arity x
  have comm {i j} (f : i ⟶ j) :
      (F.obj i).hom ≫ G.map f = (F.obj j).hom :=
    Under.w (F.map f)
  have w : WeakEq ((colimit.ι G k).app x) := by
    let E := SplitDiagram.forget J DG.DGCat ⋙ (evaluation _ _).obj ⟨x⟩
    refine weakEq_eventually (isColimitOfPreserves E (colimit.isColimit G)) k ?_
    intro n hn
    let f := homOfLE (Nat.le_succ n)
    change WeakEq ((G.map f).app x)
    refine CofCategory.sat _ (((hF n).loc hn).isIso_of_fac ((hF (n+1)).loc
          (hn.trans (Nat.le_succ n))) ?_)
    rw [← ho_comp, ← SplitDiagram.comp_app, comm]
  have := w.isIso
  rw [← colimit.w G (homOfLE (Nat.zero_le k)), ← assoc, comm,
    SplitDiagram.comp_app, ho_comp, localizes_cancel_right]
  exact (hF k).loc le_rfl

end DGLocalization.ArityLocalize

namespace SplitDiagram
variable {J : Type} [SmallCategory J] [HasProjections J]
    [Relative DG.DGCat] {X : SplitDiagram J DG.DGCat} {S : ∀ x, Denominators (X.obj x)}

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

variable [RelativeTensor DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat]

variable [PreservesFiniteLimits (colim (J := ℕ) (C := DG.DGCat))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DG.DGCat)]

theorem AdmitsLoc.realize (h : X.AdmitsLoc S) :
    ∃ (Y : SplitDiagram J DG.DGCat) (f : X ⟶ Y),
      Y.Segal ∧ ∀ x, Localizes (S x) (ho (f.app x)) := by
  obtain ⟨Y, f, hf⟩ := DGLocalization.ArityLocalize.existsLocalization h
  exact ⟨Y, f, h.segal hf, hf⟩

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {J : Type} [SmallCategory J] [HasProjections J]

open SplitDiagram

abbrev evalSplitDiagram (x : J) : SplitDiagram J DG.DGCat ⥤ DGCat :=
  SplitDiagram.forget J DG.DGCat ⋙ (evaluation _ _).obj ⟨x⟩

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasLimitsOfSize.{0, 0} DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat] [MatchingAcyclicity DG.DGCat] [CofCategory DG.DGCat]

theorem splitDiagramDetectingFamily : DetectingFamily (evalSplitDiagram (J := J)) where
  detect _ := .rfl
  push _ := inferInstance
  factor := ⟨(factorization J DG.DGCat).ofLE
    (fun _ _ _ h x => underlyingCof_app h x)
    (fun _ _ _ h => objectwiseTrivialFib_weakEq h)⟩

variable [LeftProper DG.DGCat] [HasDGLocalization]

theorem detectsUnderLocalizations (X : SplitDiagram J DG.DGCat) :
    DetectsDiagramLocalizations (fun x => (homotopical_under X).hoAction.trans
        (SplitDiagram.derivedEval x)) :=
  (splitDiagramDetectingFamily.under X).detectsDiagramLocalizations _ (by
    intros
    rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
        SplitDiagram.derivedEval_ho]
    rfl)

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits DGLocalization
set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] [HasProjections J]
    {K : Type} [SmallCategory K]

theorem DGLocalization.preservesConnectedColimits_evalSplitDiagram
    [HasColimitsOfSize.{0, 0} DG.DGCat]
    (x : J) : PreservesConnectedColimits (evalSplitDiagram x) :=
  fun _ _ _ => inferInstance

end

end OAI.CategoryTheory.DG
