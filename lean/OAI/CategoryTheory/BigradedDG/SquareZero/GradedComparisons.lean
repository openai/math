import OAI.CategoryTheory.BigradedDG.SquareZero.CellDiagrams
import OAI.CategoryTheory.BigradedDG.SquareZero.GradedLifts

/-!
Comparing the two marked weight pieces gives a homology comparison and criteria for descent of
quasi-isomorphisms.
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

open Category Limits
open Function (Injective Surjective Bijective)

section

variable {V X Y Z : Cochain}

def DescendsQuasiIso (f : V ⟶ X) (g : V ⟶ Y) : Prop :=
  Surjective f ∧ ∃ q : X ⟶ Y, q.QuasiIso ∧ f ≫ q = g

lemma descendsQuasiIso {f : V ⟶ X} {g : V ⟶ Y} (e : Bijective f) (w : g.QuasiIso) :
    DescendsQuasiIso f g := by
  have : IsIso f := (Chains.iso_iff _).mpr e
  exact ⟨e.2, inv f ≫ g, WeakEq.comp (WeakEq.iso (inv f)) w, IsIso.hom_inv_id_assoc ..⟩

lemma descend {f : V ⟶ X} (s : Surjective f) {g : V ⟶ Y}
    (k : ∀ v, f v = 0 → g v = 0) :
    ∃ p : X ⟶ Y, f ≫ p = g := by
  have : Epi f := (Chains.epi_iff _).mpr s
  have zero : kernel.ι f ≫ g = 0 :=
    DFunLike.ext _ _ fun v => k _ (Chains.app_eq v (kernel.condition f))
  exact ⟨_, Abelian.comp_epiDesc f g zero⟩

lemma Successive.descendsQuasiIso {u : Z ⟶ V} {f : V ⟶ X} {g : V ⟶ Y}
    (h : Successive u g)
    (s : Surjective f) (k : ∀ v, f v = 0 ↔ ∃ z, u z = v) :
    DescendsQuasiIso f g := by
  obtain ⟨W, p, q, rfl, t, k', w⟩ := h
  obtain ⟨d, hd⟩ := descend s (g := p) fun v => ((k v).trans (k' v).symm).mp
  obtain ⟨e, he⟩ := descend t (g := f) fun v => ((k' v).trans (k v).symm).mp
  have : Epi f := (Chains.epi_iff _).mpr s
  have : Epi p := (Chains.epi_iff _).mpr t
  have : IsIso d :=
    ⟨e, (cancel_epi f).mp (by rw [← assoc, hd, he, comp_id]),
      (cancel_epi p).mp (by rw [← assoc,he,hd,comp_id])⟩
  exact ⟨s, d ≫ q, WeakEq.comp (WeakEq.iso d) w, by rw [← assoc, hd]⟩

end

section

variable {X Y : Cochain}

def recombine (P : WeightFiltration X) : (∐ weightSpace P) ⟶ X :=
  Sigma.desc (includeWeight P)

lemma i_recombine (P : WeightFiltration X) (w) :
    Sigma.ι (weightSpace P) w ≫ recombine P = includeWeight P w :=
  Sigma.ι_comp_desc ..

private lemma total (P : WeightFiltration X) (x : (∐ weightSpace P).V) :
    ∃ s : Finset Weight, ∀ t : Finset Weight, s ⊆ t →
      ∑ w ∈ t, Sigma.ι (weightSpace P) w (proj P w (recombine P x)) = x := by
  induction x using DGCat.Subcomplexes.sigma_induction with
  | zero => exact ⟨∅,by simp⟩
  | add x y hx hy =>
    obtain ⟨s, h⟩ := hx
    obtain ⟨u, k⟩ := hy
    refine ⟨s ∪ u, fun t e => ?_⟩
    obtain ⟨l, r⟩ := Finset.union_subset_iff.mp e
    simp only [map_add, Finset.sum_add_distrib, h t l, k t r]
  | mem w x =>
    refine ⟨{w}, fun t e => ?_⟩
    rw [← app_comp, i_recombine]
    rw [Finset.sum_eq_single_of_mem w (e (Finset.mem_singleton_self w))]
    · rw [← app_comp (includeWeight ..), includeWeight_proj]; rfl
    intro v _ ne
    erw [proj_zero P x.property ne.symm, map_zero]

local instance recombine_iso (P : WeightFiltration X) : IsIso (recombine P) := by
  apply (Chains.iso_iff _).mpr
  constructor
  · intro x y e
    obtain ⟨s, h⟩ := total P x
    obtain ⟨t, k⟩ := total P y
    exact (h (s ∪ t) Finset.subset_union_left).symm.trans (by
      rw [e, k (s ∪ t) Finset.subset_union_right])
  · intro x
    induction x using P.induction with
    | zero => exact ⟨0,map_zero _⟩
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x+y, map_add ..⟩
    | weight w x h =>
      exact ⟨_, Chains.app_eq (X := weightSpace P w) ⟨x, h⟩ (i_recombine P w)⟩

lemma glue (P : WeightFiltration X) (Q : WeightFiltration Y)
    (q : ∀ w, weightSpace P w ⟶ weightSpace Q w) (h : ∀ w, (q w).QuasiIso) :
    ∃ a : X ⟶ Y, a.QuasiIso ∧ ∀ w, includeWeight P w ≫ a = q w ≫ includeWeight Q w := by
  let g := Sigma.desc (fun w => q w ≫ Sigma.ι (weightSpace Q) w)
  have hg : WeakEq g := (DGCat.Subcomplexes.weakEq_sigma g q (fun _ => Sigma.ι_comp_desc ..)).mpr h
  refine ⟨inv (recombine P) ≫ g ≫ recombine Q,
    WeakEq.comp (WeakEq.iso _) (WeakEq.comp hg (WeakEq.iso _)), fun w => ?_⟩
  rw [← i_recombine, assoc, IsIso.hom_inv_id_assoc, ← assoc]
  unfold g
  rw [Sigma.ι_comp_desc, assoc, i_recombine]

end

variable {A : SplitDiagram J DG.DGCat}
  {U V : SplitDiagram J (FilteredCat c)}

abbrev idealGrade (n : ℕ) : Weight := (1, n)

namespace Marking

variable {t : BaseMap A (filteredDiagram U)} {s : Extension A}

def gradedMap (m : Marking t s) (n : ℕ) (x i j) :
    s.component true x i j ⟶ weightSpace (t.bifiltration i j) (idealGrade n) :=
  m.realizeHom true x i j ≫ proj _ _

lemma gradedMap_includeWeight (m : Marking t s) {n} (h : m.HasWeight n) (x i j) :
    m.gradedMap n x i j ≫ includeWeight _ _ = m.realizeHom true x i j :=
  DFunLike.ext _ _ fun v => WeightFiltration.component_of _ (h x i j v)

end Marking

structure TwoWeights (c : GradingBounds) : Prop where
  level : c.cutoff = some 0
  short : ∀ w ∈ c.weights, w.1 ≤ 1

structure RegularBase (t : BaseMap A (filteredDiagram U)) : Prop where
  bijectiveBase (x i j) : Bijective (t.weightZeroMap (x := x) i j)
  concentrated (x i j) : Concentrated (t.bifiltration (x := x) i j)

structure GradedWitness (t : BaseMap A (filteredDiagram U)) (u : BaseMap A (filteredDiagram V))
    (n : ℕ) where
  s : Extension A
  L : Marking t s
  R : Marking u s
  left : L.HasWeight n
  right : R.HasWeight n
  descendsQuasiIso (x i j) : DescendsQuasiIso (L.gradedMap n x i j) (R.gradedMap n x i j)

structure GradedComparison (t : BaseMap A (filteredDiagram U))
    (u : BaseMap A (filteredDiagram V)) where
  twoWeights : TwoWeights c
  west : RegularBase t
  east : RegularBase u
  pair (n) (h : idealGrade n ∈ c.weights) : GradedWitness t u n

lemma TwoWeights.top (p : TwoWeights c) (B : FilteredCat c) (i j n) :
    (homFiltration B i j).F n = ⊤ :=
  top_unique (((B.fits i j).cut 0 p.level).symm.le.trans
    ((homFiltration B i j).F_mono (Nat.zero_le n)))

namespace TwoWeights

variable (p : TwoWeights c) {t : BaseMap A (filteredDiagram U)}
include p

lemma hidden (ct : RegularBase t) (x i j) (w)
    (ne : w ≠ 0) (miss : ¬ ∃ n, idealGrade n ∈ c.weights ∧ w = idealGrade n) :
    (t.bifiltration (x := x) i j).weightSpace w = ⊥ := by
  by_cases h : w ∈ c.weights
  · apply ct.concentrated _ _ _ w _ ne
    have : w.1 ≠ 1 := by
      intro e
      have z : w = idealGrade w.2 := Prod.ext e rfl
      exact miss ⟨w.2, z ▸ h, z⟩
    exact Nat.eq_zero_of_le_zero (by have := p.short _ h; omega)
  · exact ((U.obj x).fits _ _).mask _ h

lemma tensorElement {x i j k} {n m : ℕ} {v w}
    (hv : v ∈ (t.bifiltration (x := x) j k).weightSpace (idealGrade n))
    (hw : w ∈ (t.bifiltration i j).weightSpace (idealGrade m)) :
    ((U.obj x).underlying.comp _ _ _).e v w = 0 := by
  have h := (U.obj x).comp_eigenspace hv hw
  rw [((U.obj x).fits ..).mask _ (fun h => (by decide : ¬ 2 ≤ 1) (p.short _ h))] at h
  exact h

end TwoWeights

variable {t : BaseMap A (filteredDiagram U)} {u : BaseMap A (filteredDiagram V)}

structure HomComparison (k : GradedComparison t u) where
  comparisonMap (x i j) : t.homComplex (x := x) i j ⟶ u.homComplex i j
  quasiIso (x i j) : (comparisonMap x i j).QuasiIso
  homMap (x i j) :
    t.homMap i j ≫ comparisonMap x i j = u.homMap i j
  ideal (n h x i j) :
    (k.pair n h).L.realizeHom true x i j ≫ comparisonMap x i j = (k.pair n h).R.realizeHom true x i j

namespace GradedComparison
variable (k : GradedComparison t u)

private lemma comparison_of_zero {X Y : Cochain} (P : WeightFiltration X) (Q : WeightFiltration Y)
    (w : Weight)
    (h : P.weightSpace w = ⊥) (e : Q.weightSpace w = ⊥) :
    (0 : weightSpace P w ⟶ weightSpace Q w).QuasiIso := by
  have sub (Z : Cochain) (R : WeightFiltration Z) (f : R.weightSpace w = ⊥)
      (a b : weightSpace R w) :
      a = b := by
    have m (x : weightSpace R w) : x.val = 0 :=
      f.le x.property
    exact Subtype.ext ((m a).trans (m b).symm)
  have : IsIso (0 : weightSpace P w ⟶ weightSpace Q w) :=
    ⟨0, DFunLike.ext _ _ (fun _ => sub X P h ..), DFunLike.ext _ _ (fun _ => sub Y Q e ..)⟩
  exact WeakEq.iso (0 : weightSpace P w ⟶ weightSpace Q w)

lemma compare_weight (x i j w) :
    ∃ q : weightSpace (t.bifiltration (x := x) i j) w ⟶ weightSpace (u.bifiltration i j) w,
      q.QuasiIso ∧
      (w = 0 → t.homMap i j ≫ proj _ w ≫ q = u.homMap i j ≫ proj _ w) ∧
      (∀ n h, w = idealGrade n →
        (k.pair n h).L.realizeHom true x i j ≫ proj _ w ≫ q =
          (k.pair n h).R.realizeHom true x i j ≫ proj _ w) := by
  by_cases a : w = 0
  · subst w
    have := (Chains.iso_iff _).mpr (k.east.bijectiveBase x i j)
    obtain ⟨q, hq, e⟩ :=
      (descendsQuasiIso (k.west.bijectiveBase x i j) (WeakEq.iso (u.weightZeroMap i j))).2
    refine ⟨q, hq, fun _ => ?_, fun n _ h =>
      ((by decide : 0 ≠ (1:ℕ)) (congrArg Prod.fst h)).elim⟩
    rw [← assoc, ← t.weightZeroMap_includeWeight, ← u.weightZeroMap_includeWeight,
      assoc (t.weightZeroMap ..), assoc (u.weightZeroMap ..), includeWeight_proj, includeWeight_proj, comp_id, comp_id, e]
  by_cases b : ∃ n, idealGrade n ∈ c.weights ∧ w = idealGrade n
  · obtain ⟨n, h, rfl⟩ := b
    obtain ⟨q, hq, e⟩ := ((k.pair n h).descendsQuasiIso x i j).2
    refine ⟨q, hq, fun m => (a m).elim, ?_⟩
    intro n' h' eq
    have : n = n' := congrArg Prod.snd eq
    subst n'
    rw [← assoc]
    exact e
  exact ⟨0, comparison_of_zero _ _ _ (k.twoWeights.hidden k.west x i j w a b)
      (k.twoWeights.hidden k.east x i j w a b),
    fun h => (a h).elim, fun n h e => (b ⟨n, h, e⟩).elim⟩

private lemma homMap_self {x} (i j : Label A x) :
    t.homMap i j ≫ proj (t.bifiltration i j) 0 ≫ includeWeight _ _ = t.homMap i j :=
  DFunLike.ext _ _ fun z => WeightFiltration.component_of _ (t.weight x i j z)

lemma exists_quasiIso (x i j) :
    ∃ a : t.homComplex i j ⟶ u.homComplex i j, a.QuasiIso ∧ t.homMap i j ≫ a = u.homMap i j ∧
    ∀ n h, (k.pair n h).L.realizeHom true x i j ≫ a = (k.pair n h).R.realizeHom true x i j := by
  choose q hq hp hk using k.compare_weight x i j
  obtain ⟨a, ha, e⟩ := glue _ _ q hq
  refine ⟨a, ha, ?_, ?_⟩
  · rw [← homMap_self, assoc, assoc, e,
      ← assoc (proj ..), ← assoc, hp 0 rfl, assoc, homMap_self]
  · intro n h
    rw [← (k.pair n h).L.gradedMap_includeWeight (k.pair n h).left,
      ← (k.pair n h).R.gradedMap_includeWeight (k.pair n h).right,
      assoc, e, ← assoc, Marking.gradedMap, assoc _ (proj ..), hk _ n h rfl]
    rfl

def homComparison : HomComparison k where
  comparisonMap x i j := (k.exists_quasiIso x i j).choose
  quasiIso x i j := (k.exists_quasiIso x i j).choose_spec.1
  homMap x i j := (k.exists_quasiIso x i j).choose_spec.2.1
  ideal n h x i j := (k.exists_quasiIso x i j).choose_spec.2.2 n h

lemma induction {x} (i j : Label A x) {motive : t.homComplex i j → Prop}
    (baseHomCase : ∀ v, motive (t.homMap i j v))
    (pairedHom : ∀ n h v, motive ((k.pair n h).L.realizeHom true x i j v))
    (add : ∀ v w, motive v → motive w → motive (v+w))
    (v) : motive v := by
  have zero : motive 0 := map_zero (t.homMap i j) ▸ baseHomCase 0
  induction v using (t.bifiltration i j).induction with
  | zero => exact zero
  | add v w hv hw => exact add v w hv hw
  | weight w v hv =>
    by_cases a : w = 0
    · subst w
      obtain ⟨u, e⟩ := (k.west.bijectiveBase x i j).2 ⟨v, hv⟩
      have eq : t.homMap i j u = v := congrArg Subtype.val e
      rw [← eq]
      exact baseHomCase u
    by_cases b : ∃ n, idealGrade n ∈ c.weights ∧ w = idealGrade n
    · obtain ⟨n, h, rfl⟩ := b
      obtain ⟨u, e⟩ := ((k.pair n h).descendsQuasiIso x i j).1 ⟨v, hv⟩
      have eq : (k.pair n h).L.realizeHom true x i j u = v := by
        rw [← (k.pair n h).L.gradedMap_includeWeight (k.pair n h).left, app_comp, e]
        rfl
      rw [← eq]
      exact pairedHom n h u
    have : v = 0 := (k.twoWeights.hidden k.west x i j w a b).le hv
    rw [this]
    exact zero

lemma detect {x} {i j : Label A x} {Z : Cochain} {a b : t.homComplex i j ⟶ Z}
    (p : t.homMap i j ≫ a = t.homMap i j ≫ b)
    (h : ∀ n e, (k.pair n e).L.realizeHom true x i j ≫ a = (k.pair n e).L.realizeHom true x i j ≫
        b) :
    a = b := by
  apply DFunLike.ext
  intro v
  induction v using k.induction i j with
  | baseHomCase v => exact Chains.app_eq v p
  | pairedHom n e v => exact Chains.app_eq v (h n e)
  | add _ _ hv hw => rw [map_add,map_add,hv,hw]

end GradedComparison

namespace HomComparison

variable {k : GradedComparison t u} (l : HomComparison k)

lemma comparisonMap_homMap (x i j v) :
    l.comparisonMap x i j (t.homMap i j v) = u.homMap i j v :=
  Chains.app_eq v (l.homMap ..)

lemma comparisonMap_realizeHom (n h x i j v) :
    l.comparisonMap x i j ((k.pair n h).L.realizeHom true x i j v) =
      (k.pair n h).R.realizeHom true x i j v :=
  Chains.app_eq v (l.ideal ..)

lemma both (n h w x i j) :
    (k.pair n h).L.realizeHom w x i j ≫ l.comparisonMap x i j =
      (k.pair n h).R.realizeHom w x i j := by
  cases w
  · rw [(k.pair n h).L.onBase, (k.pair n h).R.onBase, assoc, l.homMap]
  exact l.ideal ..

lemma pass (x i j) :
    PreservesFiltration (t.bifiltration i j) (u.bifiltration i j) (l.comparisonMap x i j) := by
  constructor
  · intro v
    induction v using k.induction i j with
    | baseHomCase v =>
      rw [mem_eigenspace.mp (t.weight ..), map_smul, l.comparisonMap_homMap, mem_eigenspace.mp (u.weight ..)]
    | pairedHom n h v =>
      rw [mem_eigenspace.mp ((k.pair n h).left ..), map_smul, l.comparisonMap_realizeHom,
        mem_eigenspace.mp ((k.pair n h).right ..)]
    | add _ _ hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
  · intro n v _
    have : (u.bifiltration i j).F n = ⊤ := k.twoWeights.top ..
    rw [this]
    trivial

lemma one (x i) :
    l.comparisonMap x i i ((U.obj x).underlying.unit _) = (V.obj x).underlying.unit _ := by
  rw [← t.homMap_one, l.comparisonMap_homMap, u.homMap_one]

lemma mul (x i j d) (v : t.homComplex j d) (w : t.homComplex i j) :
    l.comparisonMap x i d (((U.obj x).underlying.comp _ _ _).e v w) =
      ((V.obj x).underlying.comp _ _ _).e (l.comparisonMap x j d v) (l.comparisonMap x i j w) := by
  induction v using k.induction j d with
  | add _ _ hv hw =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add,
      LinearMap.add_apply, hv, hw]
  | baseHomCase v =>
    induction w using k.induction i j with
    | add _ _ hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
    | baseHomCase w => rw [← t.homMap_mul,l.comparisonMap_homMap,l.comparisonMap_homMap,l.comparisonMap_homMap,u.homMap_mul]
    | pairedHom n h w =>
      rw [← (k.pair n h).L.left, l.comparisonMap_realizeHom, l.comparisonMap_homMap, l.comparisonMap_realizeHom, (k.pair n h).R.left]
  | pairedHom n h v =>
    induction w using k.induction i j with
    | add _ _ hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
    | baseHomCase w =>
      rw [← (k.pair n h).L.right, l.comparisonMap_realizeHom, l.comparisonMap_realizeHom, l.comparisonMap_homMap, (k.pair n h).R.right]
    | pairedHom m g w =>
      rw [l.comparisonMap_realizeHom, l.comparisonMap_realizeHom]
      have z :=
        k.twoWeights.tensorElement (t := t) ((k.pair n h).left x j d v) ((k.pair m g).left x i j w)
      have y :=
        k.twoWeights.tensorElement (t := u) ((k.pair n h).right x j d v)
          ((k.pair m g).right x i j w)
      rw [z, y, map_zero]

lemma active {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    t.action hf I J' ≫ l.comparisonMap y i' j' = l.comparisonMap x i j ≫ u.action hf I J' := by
  apply k.detect
  · rw [← assoc, t.homMap_action, assoc, l.homMap, ← assoc _ _ (u.action ..), l.homMap,
        u.homMap_action]
  · intro n h
    rw [← assoc, (k.pair n h).L.action, assoc, l.ideal, ← assoc _ _ (u.action ..), l.ideal,
      (k.pair n h).R.action]

lemma commutes_counit {x : J} (e : IsEmpty (Slot x)) (i j) :
    l.comparisonMap x i j ≫ u.counit e i j = t.counit e i j := by
  apply k.detect
  · rw [← assoc, l.homMap, u.homMap_counit, t.homMap_counit]
  · intro n h
    rw [← assoc, l.ideal, (k.pair n h).R.counit_true, (k.pair n h).L.counit_true]

lemma splitMap {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')
    {f : U.obj a ⟶ V.obj a} {g : U.obj b ⟶ V.obj b}
    (F : TransportsHom f (t.index i') (t.index j') (u.index i') (u.index j')
        (l.comparisonMap a i' j'))
    (G : TransportsHom g (t.index i'') (t.index j'') (u.index i'') (u.index j'')
        (l.comparisonMap b i'' j''))
    {h} (H : TransportsHom (f ⊗ₘ g) (t.index i', t.index i'') (t.index j', t.index j'')
      (u.index i', u.index i'') (u.index j', u.index j'') h) :
    l.comparisonMap x i j ≫ u.splitMap d I J' = t.splitMap d I J' ≫ h := by
  apply k.detect
  · rw [← assoc, ← assoc, l.homMap, t.splitIdeal, u.splitIdeal, assoc, box_post F G H, l.homMap,
        l.homMap]
  · intro n w
    rw [← assoc, ← assoc, l.ideal, (k.pair n w).R.splitIdeal, (k.pair n w).L.splitIdeal,
      Preadditive.add_comp, assoc, box_post F G H, assoc, box_post F G H,
      l.both, l.both, l.both, l.both]

end HomComparison

namespace HomComparisonData

variable {X Y : FilteredCat c} {I : Type} (r : I → X.Obj) (s : I → Y.Obj)
  (f : ∀ i j, totalHom X (r i) (r j) ⟶ totalHom Y (s i) (s j))

def run {x y} (a : {i // r i = x}) (b : {j // r j = y}) :
    totalHom X x y ⟶ totalHom Y (s a.val) (s b.val) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact f i j

variable
  (one : ∀ i, f i i (X.underlying.unit _) = Y.underlying.unit _)
  (pair : ∀ i j k v w, f i k ((X.underlying.comp _ _ _).e v w) =
    (Y.underlying.comp _ _ _).e (f j k v) (f i j w))
  (pass : ∀ i j, PreservesFiltration (homFiltration X _ _) (homFiltration Y _ _) (f i j))

include one in
lemma run_one {x} (a : {i // r i = x}) :
    run r s f a a (X.underlying.unit _) = Y.underlying.unit _ := by
  obtain ⟨i, rfl⟩ := a
  exact one i

include pair in
lemma run_pair {x y z}
    (a : {i // r i = x}) (b : {j // r j = y}) (c : {k // r k = z}) (v w) :
    run r s f a c ((X.underlying.comp x y z).e v w) =
      (Y.underlying.comp _ _ _).e (run r s f b c v) (run r s f a b w) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  obtain ⟨k, rfl⟩ := c
  exact pair i j k v w

include pass in
lemma run_pass {x y} (a : {i // r i = x}) (b : {j // r j = y}) :
    PreservesFiltration (homFiltration X _ _) (homFiltration Y _ _) (run r s f a b) := by
  obtain ⟨i, rfl⟩ := a
  obtain ⟨j, rfl⟩ := b
  exact pass i j

include one pair pass

lemma fitted (h : Bijective r) :
    ∃ g : X ⟶ Y, ∀ i j, TransportsHom g (r i) (r j) (s i) (s j) (f i j) := by
  let d (x) : {i // r i = x} := ⟨(h.2 x).choose, (h.2 x).choose_spec⟩
  let g : X ⟶ Y := {
    underlying := {
      obj := fun x => s (d x).val
      map := fun x y => run r s f (d x) (d y)
      map_unit := fun x => run_one r s f one (d x)
      map_comp := run_pair r s f pair _ _ _ }
    filteredMap := fun x y => run_pass r s f pass (d x) (d y) }
  have at_d (x y) :
      TransportsHom g x y (s (d x).val) (s (d y).val) (run r s f (d x) (d y)) :=
    HomTransport.refl g.underlying x y
  have eq (i) : d (r i) = ⟨i, rfl⟩ := Subtype.ext (h.1 (d (r i)).2)
  refine ⟨g, fun i j => ?_⟩
  have k := at_d (r i) (r j)
  rw [eq, eq] at k
  exact k

end HomComparisonData

namespace BaseMap

def BijectiveLabels (t : BaseMap A (filteredDiagram U)) : Prop :=
  ∀ x, Bijective (t.index (x := x))

def EssentiallySurjective (u : BaseMap A (filteredDiagram U)) : Prop :=
  ∀ x, DGCat.EssSurjH₀ (u.inclusion x)

lemma hom_ext_of_bijectiveLabels (ht : t.BijectiveLabels) {x : J} {Y : FilteredCat c} {f g : U.obj x ⟶ Y}
    (h : ∀ i j, ∃ k l a b,
      TransportsHom f (t.index i) (t.index j) k l a ∧ TransportsHom g (t.index i) (t.index j) k l b ∧ a = b) :
    f = g := by
  refine TransportsHom.ext (fun i j => ?_)
  obtain ⟨i, rfl⟩ := (ht x).2 i
  obtain ⟨j, rfl⟩ := (ht x).2 j
  exact h i j

end BaseMap

lemma baseMap_dense {a : A ⟶ U.postObj (FilteredCat.weightZero c)}
    (h : ∀ x, DGCat.EssSurjH₀ (a.app x)) :
    (baseMap a).EssentiallySurjective := by
  intro x y
  obtain ⟨i, e⟩ := h x y
  exact ⟨i, e.map (DGCat.quasiFunctor (rootAt U x))⟩

namespace TwoWeights

variable (p : TwoWeights c) {B E : FilteredCat c}

def forgetWeight (B : FilteredCat c) : B.underlying ⟶ (FilteredCat.stageZero c).obj B :=
  ((HomSubcategory.stageZero c).slice B).lift (𝟙 B.underlying) id (fun _ => rfl)
    (fun i j v => by
      change v ∈ (homFiltration B i j).F 0
      rw [p.top]
      trivial)

include p

lemma we {f : B ⟶ E} (h : DGCat.QuasiFullyFaithful f.underlying)
    (e : DGCat.EssSurjH₀ f.underlying) :
    WeakEq f := by
  refine ⟨fun i j n => ?_, ?_⟩
  · exact ((f.filteredMap i j).weakEq_top (p.top B i j n) (p.top E _ _ n)).mpr (h i j)
  · intro y
    obtain ⟨x, k⟩ := e y
    exact ⟨x, k.map (DGCat.quasiFunctor (p.forgetWeight E))⟩

end TwoWeights

lemma TransportsHom.quasiIso {X Y : FilteredCat c} {f : X ⟶ Y} {i j k l a}
    (h : TransportsHom f i j k l a) (w : a.QuasiIso) :
    (f.underlying.map i j).QuasiIso := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact w

namespace HomComparison

variable {k : GradedComparison t u} (l : HomComparison k) (ht : t.BijectiveLabels)

include ht

lemma homComparisonData (x : J) :
    ∃ g : U.obj x ⟶ V.obj x, ∀ i j, TransportsHom g
      (t.index i) (t.index j) (u.index i) (u.index j) (l.comparisonMap x i j) :=
  HomComparisonData.fitted _ _ _ (l.one x) (l.mul x) (l.pass x) (ht x)

def app (x : J) := (l.homComparisonData ht x).choose

lemma transportsHom (x i j) :
    TransportsHom (l.app ht x) (t.index i) (t.index j) (u.index i) (u.index j)
      (l.comparisonMap x i j) :=
  (l.homComparisonData ht x).choose_spec i j

lemma square (x) :
    t.inclusion x ≫ (l.app ht x).underlying = u.inclusion x := by
  refine HomTransport.ext (fun i j => ⟨u.index i, u.index j, u.homMap i j, ?_,
        HomTransport.refl (u.inclusion x) i j⟩)
  rw [← l.homMap]
  exact (HomTransport.refl (t.inclusion x) i j).comp (l.transportsHom ht x i j)

lemma app_we (hu : u.EssentiallySurjective) (x) : WeakEq (l.app ht x) := by
  apply k.twoWeights.we
  · intro i j
    obtain ⟨i, rfl⟩ := (ht x).2 i
    obtain ⟨j, rfl⟩ := (ht x).2 j
    exact (l.transportsHom ht x i j).quasiIso (l.quasiIso x i j)
  · intro y
    obtain ⟨i, e⟩ := hu x y
    rw [← l.square ht x] at e
    exact ⟨t.index i, e⟩

def comparison : U ⟶ V where
  app := l.app ht
  natural := by
    intro x y f hf
    refine BaseMap.hom_ext_of_bijectiveLabels ht (fun i j => ?_)
    obtain ⟨i', I⟩ := move A hf i
    obtain ⟨j', J'⟩ := move A hf j
    exact ⟨_, _, _, _,
      (t.steps hf I J').comp (l.transportsHom ht y i' j'),
      (l.transportsHom ht x i j).comp (u.steps hf I J'), l.active hf I J'⟩
  unit := by
    intro x e
    exact BaseMap.hom_ext_of_bijectiveLabels ht fun i j =>
      ⟨_, _, _, _, (l.transportsHom ht x i j).comp (u.transports_unit e _ _),
        t.transports_unit e _ _, l.commutes_counit e i j⟩
  split := by
    intro x a b p q d
    refine BaseMap.hom_ext_of_bijectiveLabels ht (fun i j => ?_)
    obtain ⟨i', i'', I⟩ := cut A d i
    obtain ⟨j', j'', J'⟩ := cut A d j
    have F := l.transportsHom ht a i' j'
    have G := l.transportsHom ht b i'' j''
    obtain ⟨_, H⟩ := F.tensor G
    exact ⟨_, _, _, _,
      (l.transportsHom ht x i j).comp (u.transports_split d I J'),
      (t.transports_split d I J').comp H, l.splitMap d I J' F G H⟩

end HomComparison

lemma GradedComparison.comparison {a : A ⟶ U.postObj (FilteredCat.weightZero c)}
    {b : A ⟶ V.postObj (FilteredCat.weightZero c)}
    (k : GradedComparison (baseMap a) (baseMap b)) (ht : (baseMap a).BijectiveLabels)
      (hu : (baseMap b).EssentiallySurjective) :
    ∃ f : U ⟶ V, WeakEq f ∧ a ≫ (SplitDiagram.post J (FilteredCat.weightZero c)).map f = b := by
  refine ⟨k.homComparison.comparison ht, k.homComparison.app_we ht hu, componentInclusion_detect
      (fun x => ?_)⟩
  rw [componentInclusion_post]
  exact k.homComparison.square ht x

end

end OAI.CategoryTheory.BigradedDG.SquareZero
