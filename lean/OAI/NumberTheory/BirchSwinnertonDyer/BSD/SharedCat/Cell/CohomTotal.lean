module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Mute

/-!
# Cohomology of cellular totals

For a finite cell, the total is an iterated extension (by shifted values).
In particular the total functor preserves quasi-isomorphisms and satisfies
the bounds implied by those of its cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell
open _root_.CochainComplex CochainComplex HomologicalComplex

/-- Induction on a finite cell using decomposition into lower and upper
parts. -/
lemma induction_finite
    (P : ∀ {I : Type u} [Preorder I] [Finite I], Cell I → Prop)
    (empty : ∀ {I} [Preorder I] [Finite I] [IsEmpty I] (c : Cell I), P c)
    (single : ∀ {I} [Preorder I] [Finite I] [Subsingleton I] (c : Cell I), I → P c)
    (step : ∀ {I J K} [Preorder I] [Preorder J] [Preorder K]
      [Finite I] [Finite J] [Finite K]
      {c : Cell I} {d : Cell J} {e : Cell K}
      {lo : Embedding c e} {hi : Embedding d e},
      Decomp lo hi → P c → P d → P e)
    {I} [Preorder I] [Finite I] (c : Cell I) : P c := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with h | h
    · exact empty c
    let := Fintype.ofFinite I
    obtain ⟨i,-,hi⟩ := Finset.univ.exists_min_image c.deg Finset.univ_nonempty
    have hs : c.ClosedLower {i} := by
      rintro j _ hj rfl
      exact absurd (hi j (Finset.mem_univ _)) (by have := c.step hj; omega)
    refine step hs.decomp (single _ ⟨i,rfl⟩) (ih _ ?_ _ rfl)
    classical
    rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)

variable {C : Type*} [Category* C] [Abelian C]
  {I : Type u} [Preorder I] [Finite I] (c : Cell I)

lemma isZero_total_empty [IsEmpty I] (X : ChDiagram I C) : IsZero (c.total X) := by
  rw [IsZero.iff_id_eq_zero]
  ext n
  exact c.totalπ_ext X (fun _ i => isEmptyElim i)

/-- The total satisfies any extension- and isomorphism-closed property
satisfied by zero and by shifted values. -/
lemma total_induction (P : CochainComplex C ℤ → Prop)
    (zero : ∀ {K}, IsZero K → P K)
    (iso : ∀ {K L}, (K ≅ L) → P K → P L)
    (extn : ∀ {K L M} {f : K ⟶ L} {g : L ⟶ M}, IsSES f g → P K → P M → P L)
    (X : ChDiagram I C) (h : ∀ i, P ((X.obj i)⟦-c.deg i⟧)) :
    P (c.total X) := by
  refine induction_finite (fun {I} _ _ c => ∀ X : ChDiagram I C,
    (∀ i, P ((X.obj i)⟦-c.deg i⟧)) → P (c.total X)) ?_ ?_ ?_ c X h
  · intro I _ _ _ c X _
    exact zero (c.isZero_total_empty X)
  · intro I _ _ _ c i X h
    exact iso (c.singletonIso X i).symm (h i)
  · intro I J K _ _ _ _ _ _ c d e lo hi dcmp ih₁ ih₂ X h
    refine extn (dcmp.totalSES X) (ih₂ _ fun j => ?_) (ih₁ _ fun i => ?_)
    · rw [hi.deg]; exact h _
    · rw [lo.deg]; exact h _

lemma homology_total_induction (P : C → Prop)
    (zero : ∀ {K}, IsZero K → P K)
    (iso : ∀ {K L}, (K ≅ L) → P K → P L)
    (exact : ∀ {K L M} {f : K ⟶ L} {g : L ⟶ M}, ExactPair f g → P K → P M → P L)
    (X : ChDiagram I C) (n) (h : ∀ i, P ((X.obj i).homology (n - c.deg i))) :
    P ((c.total X).homology n) := by
  refine c.total_induction (fun K => P (K.homology n)) ?_ ?_ ?_ X ?_
  · intro K h
    exact zero ((homologyFunctor C _ n).map_isZero h)
  · intro K L e
    exact iso ((homologyFunctor C _ n).mapIso e)
  · intro K L M f g ses
    exact exact (ses.les.exact₂ n)
  · intro i
    exact iso (((homologyFunctor C (.up ℤ) 0).shiftIso (-c.deg i) n (n - c.deg i)
      (by omega)).app (X.obj i)).symm (h i)

section

variable (X : ChDiagram I C)

lemma exactAt_total (n) (h : ∀ i, (X.obj i).ExactAt (n - c.deg i)) :
    (c.total X).ExactAt n :=
  (exactAt_iff_isZero_homology ..).mpr
    (c.homology_total_induction IsZero (fun x => x) (fun e h => h.of_iso e.symm)
      (fun h => h.isZero) X n (fun i => (h i).isZero_homology))

lemma acyclic_total (h : ∀ i, (X.obj i).Acyclic) : (c.total X).Acyclic :=
  fun n => c.exactAt_total X n fun i => h i _

lemma isGE_total (a) (h : ∀ i, (X.obj i).IsGE (a - c.deg i)) :
    (c.total X).IsGE a := by
  rw [isGE_iff]
  intro n hn
  exact c.exactAt_total X n fun i =>
    (X.obj i).exactAt_of_isGE (a - c.deg i) _ (by omega)

lemma isGE_total_add (a b) (ha : ∀ i, a ≤ c.deg i)
    (hb : ∀ i, (X.obj i).IsGE b) : (c.total X).IsGE (a + b) :=
  c.isGE_total X _ fun i =>
    (X.obj i).isGE_of_ge _ b (by have := ha i; omega)

lemma isLE_total (a) (h : ∀ i, (X.obj i).IsLE (a - c.deg i)) :
    (c.total X).IsLE a := by
  rw [isLE_iff]
  intro n hn
  exact c.exactAt_total X n fun i =>
    (X.obj i).exactAt_of_isLE (a - c.deg i) _ (by omega)

lemma isLE_total_add (a b) (ha : ∀ i, a ≥ c.deg i)
    (hb : ∀ i, (X.obj i).IsLE b) : (c.total X).IsLE (a + b) :=
  c.isLE_total X _ fun i =>
    (X.obj i).isLE_of_le b _ (by have := ha i; omega)

lemma cohBounded_total (h : ∀ i, (X.obj i).CohBounded) :
    (c.total X).CohBounded := by
  obtain ⟨a,b,h⟩ := CohBounded.uniform h
  obtain ⟨u,hu⟩ := (Set.finite_range c.deg).bddBelow
  obtain ⟨v,hv⟩ := (Set.finite_range c.deg).bddAbove
  exact ⟨_,_,
    c.isGE_total_add X u a (fun i => hu ⟨i,rfl⟩) (fun i => (h i).1),
    c.isLE_total_add X v b (fun i => hv ⟨i,rfl⟩) (fun i => (h i).2)⟩

end

lemma Decomp.totalLadder {J K : Type*} [Preorder J] [Preorder K] [Finite J] [Finite K]
    {c : Cell I} {d : Cell J} {e : Cell K}
    {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)
    {X Y : ChDiagram K C} (a : X ⟶ Y) :
    (h.totalSES X).les.ComplexLadder (h.totalSES Y).les
      (d.totalMap (hi.pullMap a)) (e.totalMap a) (c.totalMap (lo.pullMap a)) :=
  IsSES.ladder _ _ _ _ _ (hi.totalIncl_naturality _ a) (lo.totalRes_naturality _ a)

lemma totalMap_induction (P : ∀ {A B : CochainComplex C ℤ}, (A ⟶ B) → Prop)
    (zero : ∀ {A B} (a : A ⟶ B), IsZero A → IsZero B → P a)
    (iso : ∀ {A A' B B'} {a : A ⟶ B} {a' : A' ⟶ B'} (e : A ≅ A') (f : B ≅ B'),
      a ≫ f.hom = e.hom ≫ a' → P a' → P a)
    (extn : ∀ {A B D A' B' D'} {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
      {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
      {s : ComplexLES f g} {t : ComplexLES f' g'},
      s.ComplexLadder t a b d → P a → P d → P b)
    {X Y : ChDiagram I C} (a : X ⟶ Y) (h : ∀ i, P ((a.app i)⟦-c.deg i⟧')) :
    P (c.totalMap a) := by
  refine induction_finite (fun {I} _ _ c => ∀ {X Y : ChDiagram I C} (a : X ⟶ Y),
    (∀ i, P ((a.app i)⟦-c.deg i⟧')) → P (c.totalMap a)) ?_ ?_ ?_ c a h
  · intro I _ _ _ c X Y a _
    exact zero _ (c.isZero_total_empty X) (c.isZero_total_empty Y)
  · intro I _ _ _ c i X Y a h
    exact iso (c.singletonIso X i) (c.singletonIso Y i) (c.singletonIso_naturality a i) (h i)
  · intro I J K _ _ _ _ _ _ c d e lo hi dcmp ih₁ ih₂ X Y a h
    refine extn (dcmp.totalLadder a) (ih₂ _ fun j => ?_) (ih₁ _ fun i => ?_)
    · rw [hi.deg]; exact h _
    · rw [lo.deg]; exact h _

omit [Abelian C] in
private lemma epiIso {A A' B B' : C} {a : A ⟶ B} {a' : A' ⟶ B'}
    (e : A ≅ A') (f : B ≅ B') (h : a ≫ f.hom = e.hom ≫ a') (h' : Epi a') :
    Epi a := by
  rw [(Iso.eq_comp_inv f).mpr h]
  infer_instance

omit [Abelian C] in
private lemma monoIso {A A' B B' : C} {a : A ⟶ B} {a' : A' ⟶ B'}
    (e : A ≅ A') (f : B ≅ B') (h : a ≫ f.hom = e.hom ≫ a') (h' : Mono a') :
    Mono a := by
  rw [(Iso.eq_comp_inv f).mpr h]
  infer_instance

variable {X Y : ChDiagram I C} (a : X ⟶ Y)

lemma epi_mono_homology_totalMap (n m : ℤ) (hnm : n + 1 = m)
    (he : ∀ i, Epi (homologyMap (a.app i) (n - c.deg i)))
    (hm : ∀ i, Mono (homologyMap (a.app i) (m - c.deg i))) :
    Epi (homologyMap (c.totalMap a) n) ∧ Mono (homologyMap (c.totalMap a) m) := by
  let H := homologyFunctor C (.up ℤ)
  refine c.totalMap_induction (fun f => Epi (homologyMap f n) ∧ Mono (homologyMap f m))
    ?_ ?_ ?_ a ?_
  · intro A B f ha hb
    exact ⟨((H n).map_isZero hb).epi _, ((H m).map_isZero ha).mono _⟩
  · intro A A' B B' a a' e f h h'
    have w j : homologyMap a j ≫ homologyMap f.hom j =
        homologyMap e.hom j ≫ homologyMap a' j := by
      rw [← homologyMap_comp, ← homologyMap_comp, h]
    exact ⟨epiIso ((H n).mapIso e) ((H n).mapIso f) (w n) h'.1,
      monoIso ((H m).mapIso e) ((H m).mapIso f) (w m) h'.2⟩
  · intro A B D A' B' D' f g f' g' a b d s t l ha hd
    exact ⟨l.epi₂ n ha.1 hd.1 (by rw [hnm]; exact ha.2),
      l.mono₂ m (by rw [show m - 1 = n by omega]; exact hd.1) ha.2 hd.2⟩
  · intro i
    let e j := (H 0).shiftIso (-c.deg i) j (j - c.deg i) (by omega)
    exact ⟨epiIso ((e n).app _) ((e n).app _) ((e n).hom.naturality _) (he i),
      monoIso ((e m).app _) ((e m).app _) ((e m).hom.naturality _) (hm i)⟩

lemma quasiIsoAt_totalMap (n)
    (hp : ∀ i, Epi (homologyMap (a.app i) (n-1 - c.deg i)))
    (h : ∀ i, QuasiIsoAt (a.app i) (n - c.deg i))
    (hs : ∀ i, Mono (homologyMap (a.app i) (n+1 - c.deg i))) :
    QuasiIsoAt (c.totalMap a) n := by
  have := (c.epi_mono_homology_totalMap a (n-1) n (by omega) hp (fun _ => inferInstance)).2
  have := (c.epi_mono_homology_totalMap a n (n+1) rfl (fun _ => inferInstance) hs).1
  exact (quasiIsoAt_iff_isIso_homologyMap ..).mpr (isIso_of_mono_of_epi _)

lemma quasiIso_totalMap (h : ∀ i, QuasiIso (a.app i)) : QuasiIso (c.totalMap a) :=
  ⟨fun n => c.quasiIsoAt_totalMap a n (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)⟩

lemma qRel_total (h : DQRel X Y) : QRel (c.total X) (c.total Y) := by
  induction h with
  | step a h => exact .step _ (c.quasiIso_totalMap a h)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

namespace Embedding

variable {c} {J : Type*} [Preorder J] [Finite J] {d : Cell J} (f : Embedding c d)

omit [Finite I] [Finite J] in
lemma lowerDecomp (h : f.Lower) :
    Decomp f (d.partEmb _ h.compl.two) where
  isCompl := by rw [range_partEmb]; exact isCompl_compl
  lower := h

lemma quasiIso_totalRes (X : ChDiagram J C) (h : f.Lower)
    (hx : ∀ j, j ∉ Set.range f → (X.obj j).Acyclic) :
    QuasiIso (f.totalRes X h) :=
  ((f.lowerDecomp h).totalSES X).les.quasiIso_g_iff.mpr
    (acyclic_total _ _ (fun j => hx _ j.2))

lemma quasiIsoAt_totalRes (X : ChDiagram J C) (h : f.Lower) (n)
    (hx : ∀ j, j ∉ Set.range f → (X.obj j).ExactAt (n - d.deg j))
    (hx' : ∀ j, j ∉ Set.range f → (X.obj j).ExactAt (n+1 - d.deg j)) :
    QuasiIsoAt (f.totalRes X h) n :=
  ((f.lowerDecomp h).totalSES X).les.quasiIsoAt_g n
    (exactAt_total _ _ _ (fun j => hx _ j.2))
    (exactAt_total _ _ _ (fun j => hx' _ j.2))

omit [Finite I] [Finite J] in
lemma upperDecomp (h : f.Upper) :
    Decomp (d.partEmb _ h.compl.two) f where
  isCompl := by rw [range_partEmb]; exact isCompl_compl.symm
  lower := by rw [Lower, range_partEmb]; exact h.compl

lemma quasiIso_totalIncl (X : ChDiagram J C) (h : f.Upper)
    (hx : ∀ j, j ∉ Set.range f → (X.obj j).Acyclic) :
    QuasiIso (f.totalIncl X h) :=
  ((f.upperDecomp h).totalSES X).les.quasiIso_f_iff.mpr
    (acyclic_total _ _ (fun j => hx _ j.2))

lemma quasiIsoAt_totalIncl (X : ChDiagram J C) (h : f.Upper) (n)
    (hx : ∀ j, j ∉ Set.range f → (X.obj j).ExactAt (n-1 - d.deg j))
    (hx' : ∀ j, j ∉ Set.range f → (X.obj j).ExactAt (n - d.deg j)) :
    QuasiIsoAt (f.totalIncl X h) n :=
  ((f.upperDecomp h).totalSES X).les.quasiIsoAt_f n
    (exactAt_total _ _ _ (fun j => hx _ j.2))
    (exactAt_total _ _ _ (fun j => hx' _ j.2))

end Embedding
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
