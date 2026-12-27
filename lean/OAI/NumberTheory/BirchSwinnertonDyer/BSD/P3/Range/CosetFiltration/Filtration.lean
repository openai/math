module

public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DropFace.DropFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Range.CosetFiltration

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat

variable {C : Type*} [Category* C] [Abelian C]
    {J U : Finset ℝ} {X Y : Finset ℝ ⥤ C}

attribute [local instance] Abelian.hasFiniteBiproducts

def addBlock (B K : Finset ℝ) : Subsets K ⥤ Finset ℝ :=
  (show Monotone (fun s : Subsets K => B ∪ s.val)
    from fun _ _ e => Finset.union_subset_union le_rfl e).functor

def Focused (J : Finset ℝ) (X : Finset ℝ ⥤ C) :=
  ∀ i : ℤ, i < J.card - 1 → ((faceCochain (-1) J).obj X).ExactAt i

def Top (U K : Finset ℝ) (X : Finset ℝ ⥤ C) :=
  ∀ i : ℤ, i < K.card → ((cubeFr K).cochain (addBlock U K ⋙ X)).ExactAt i

omit [Abelian C] in
lemma block_congr {K : Finset ℝ} (a b : Subsets K ⥤ Finset ℝ)
    (h : ∀ s, a.obj s = b.obj s) : a = b := by
  exact CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

lemma lower (hU : U ⊆ J)
    (off : ∀ A ⊆ J, ¬ U ⊆ A → IsZero (X.obj A))
    (focus : ∀ K : Finset ℝ, U ∪ K = J → Disjoint U K → Top U K X)
    {B K : Finset ℝ} (sub : B ⊆ U) (e : B ∪ K = J) (dj : Disjoint B K) :
    Top B K X := by
  induction K using Finset.strongInductionOn generalizing B with
  | _ K ih =>
    rcases eq_or_lt_of_le sub with rfl | ne
    · exact focus K e dj
    obtain ⟨v, hu, hb⟩ := Finset.exists_of_ssubset ne
    have hk : v ∈ K := (Finset.mem_union.mp (e.symm ▸ hU hu)).resolve_left hb
    let s := CubeFr.Slice.erase hk
    intro i hi
    rw [s.direction.cochain_exactAt_iff]
    constructor
    · have g : s.direction.hi (addBlock B K ⋙ X) = addBlock (insert v B) _ ⋙ X := by
        exact congrArg (· ⋙ X) (block_congr (s.top.monotone.functor ⋙ addBlock B K) _ fun t => by
          change B ∪ insert v t.val = insert v B ∪ t.val
          rw [Finset.insert_union, Finset.union_insert])
      apply IsZero.epi
      rw [g, ← exactAt_iff_isZero_homology]
      exact ih _ (Finset.erase_ssubset hk) (Finset.insert_subset hu sub) (by
          rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hk, e])
        (Finset.disjoint_insert_left.mpr ⟨s.notMem, dj.mono_right s.subset⟩) (i-1)
        (by rw [Finset.card_erase_of_mem hk]; omega)
    · apply IsZero.mono
      apply Functor.map_isZero ((cubeFr (K.erase v)).cochainFunctor ⋙ homologyFunctor C _ i)
      apply (Functor.isZero_iff _).mpr
      exact fun t => off (B ∪ t.val)
        (by rw [← e]; exact Finset.union_subset_union le_rfl (le_trans t.property s.subset))
        fun h => s.notMem (t.property ((Finset.mem_union.mp (h hu)).resolve_left hb))

lemma trivial_h (off : ∀ A ⊆ J, IsZero (X.obj A)) (i : ℤ) :
    IsZero (((faceCochain (-1) J).obj X).homology i) :=
  Functor.map_isZero (((simplex J).offset (-1)).cochainFunctor ⋙ homologyFunctor C _ i)
    ((Functor.isZero_iff (faceIncl J ⋙ X)).mpr (fun t => off _ t.property.1))

lemma supported (hU : U ⊆ J) (ne : U.Nonempty)
    (off : ∀ A ⊆ J, ¬ U ⊆ A → IsZero (X.obj A))
    (focus : ∀ K : Finset ℝ, U ∪ K = J → Disjoint U K → Top U K X) :
    Focused J X := by
  obtain ⟨v, hv⟩ := ne
  let s := CubeFr.Slice.erase (hU hv)
  intro i hi
  rw [exactAt_iff_isZero_homology]
  refine (DropFace.ses s (-1) X).les.isZero₂ i ?_ ?_
  · apply IsZero.of_iso _ (DropFace.homology s (-1) X i i (by omega)).symm
    rw [block_congr (DropFace.insertVertex (J.erase v) v) (addBlock {v} _)
        (fun t => (Finset.singleton_union _ _).symm),
      ← exactAt_iff_isZero_homology]
    exact lower hU off focus (Finset.singleton_subset_iff.mpr hv)
      (by rw [Finset.singleton_union, Finset.insert_erase (hU hv)])
      (Finset.disjoint_singleton_left.mpr s.notMem)
      i (by rw [Finset.card_erase_of_mem (hU hv)]; omega)
  · exact trivial_h (fun A h => off A (h.trans s.subset) fun g => s.notMem (h (g hv))) _

lemma isoTop {K} (f : X ⟶ Y) (iso : ∀ A ⊆ U ∪ K, U ⊆ A → IsIso (f.app A))
    (h : Top U K Y) : Top U K X := by
  let g := Functor.whiskerLeft (addBlock U K) f
  have inst t : IsIso (g.app t) :=
    iso (U ∪ t.val) (Finset.union_subset_union le_rfl t.property) Finset.subset_union_left
  have := NatIso.isIso_of_isIso_app g
  exact fun i hi => (exactAt_iff_of_quasiIsoAt
    ((cubeFr K).cochainFunctor.map g) i).mpr (h i hi)

lemma Focused.extension {Z : Finset ℝ ⥤ C} {a : X ⟶ Y} {b : Y ⟶ Z}
    (ses : IsSES a b) (x : Focused J X) (z : Focused J Z) : Focused J Y := by
  intro i hi
  rw [exactAt_iff_isZero_homology]
  exact (ses.map (faceCochain (-1) J)).les.isZero₂ i
    ((exactAt_iff_isZero_homology ..).mp (x i hi)) ((exactAt_iff_isZero_homology ..).mp (z i hi))

variable {I : Type} {Z : I → Finset ℝ ⥤ C}
    {p : ∀ i, X ⟶ Z i} {o : I} {supp : I → Finset ℝ}

structure Grading (J : Finset ℝ) (o : I) (supp : I → Finset ℝ)
    (p : ∀ i, X ⟶ Z i) : Prop where
  subset (i) : supp i ⊆ J
  empty (i) : supp i = ∅ ↔ i = o
  joint (A) (sub : A ⊆ J) {T} (x : T ⟶ X.obj A)
    (h : ∀ i, x ≫ (p i).app A = 0) : x = 0
  lift (i A) (fits : supp i ⊆ A) :
    ∃ s : (Z i).obj A ⟶ X.obj A, s ≫ (p i).app A = 𝟙 _ ∧
      ∀ j ≠ i, (supp j).card ≤ (supp i).card → s ≫ (p j).app A = 0
  smaller (i A) (outside : ¬ supp i ⊆ A) :
    ∃ j, (supp j).card < (supp i).card ∧ ∀ {T} (x : T ⟶ X.obj A),
      x ≫ (p j).app A = 0 → x ≫ (p i).app A = 0
  cube (i K) (h : (supp i).Nonempty) (union : supp i ∪ K = J)
    (dj : Disjoint (supp i) K) : Top (supp i) K (Z i)

namespace Grading

variable (g : Grading J o supp p)
include g

lemma origin_epi : Epi (p o) := by
  have a (A) : Epi ((p o).app A) := by
    obtain ⟨s, h, -⟩ := g.lift o A (by rw [(g.empty _).mpr rfl]; exact Finset.empty_subset _)
    exact epi_of_epi_fac h
  exact NatTrans.epi_of_epi_app _

lemma filtered (R : Finset I) (om : o ∉ R)
    (ord : ∀ i ∈ R, ∀ j ∉ R, (supp j).card ≤ (supp i).card)
    {W : Finset ℝ ⥤ C} (k : W ⟶ X) [Mono k]
    (kill : ∀ j ∉ R, k ≫ p j = 0)
    (univ : ∀ A {T} (x : T ⟶ X.obj A), (∀ j ∉ R, x ≫ (p j).app A = 0) →
      ∃ y, y ≫ k.app A = x) :
    Focused J W := by
  classical
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    have zero j hj A : k.app A ≫ (p j).app A = 0 := NatTrans.congr_app (kill j hj) A
    rcases R.eq_empty_or_nonempty with rfl | hR
    · have h A hA : k.app A = 0 := g.joint A hA _ fun j => zero j (by simp) A
      intro i _
      rw [exactAt_iff_isZero_homology]
      exact trivial_h (fun A hA => IsZero.of_mono_eq_zero _ (h A hA)) _
    obtain ⟨i, hi, low⟩ := R.exists_min_image (fun i => (supp i).card) hR
    have ne : (supp i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun e => om (((g.empty i).mp e) ▸ hi)
    let a := factorThruImage (k ≫ p i)
    let b := image.ι (k ≫ p i)
    have fac : a ≫ b = k ≫ p i := image.fac _
    have eq A : a.app A ≫ b.app A = k.app A ≫ (p i).app A := NatTrans.congr_app fac A
    have out (j) (e : j ≠ i) (hj : j ∉ R.erase i) : j ∉ R :=
      fun m => hj (Finset.mem_erase.mpr ⟨e, m⟩)
    refine Focused.extension (IsSES.kernel a)
      (ih _ (Finset.erase_ssubset hi) (fun m => om (Finset.mem_of_mem_erase m)) ?_
        (kernel.ι a ≫ k) ?_ ?_)
      (supported (g.subset i) ne ?_ ?_)
    · intro i' hi' j hj
      by_cases e : j = i
      · exact e.symm ▸ low _ (Finset.mem_of_mem_erase hi')
      exact ord _ (Finset.mem_of_mem_erase hi') _ (out _ e hj)
    · intro j hj
      rw [Category.assoc]
      by_cases e : j = i
      · rw [e, ← (kernel.ι a) ≫= fac, kernel.condition_assoc, zero_comp]
      · rw [kill _ (out _ e hj), comp_zero]
    · intro A T x hx
      obtain ⟨y, rfl⟩ := univ A x fun j hj => hx _ (fun m => hj (Finset.mem_of_mem_erase m))
      have h : y ≫ a.app A = 0 := by
        rw [← cancel_mono (b.app A), Category.assoc, eq, ← Category.assoc,
          hx i (Finset.notMem_erase _ _), zero_comp]
      refine ⟨((ExactPair.kernel a).app A).lift y h, ?_⟩
      rw [NatTrans.comp_app, ← Category.assoc, ExactPair.lift_f]
    · intro A _ outside
      obtain ⟨j, lt, step⟩ := g.smaller i A outside
      refine IsZero.of_mono_eq_zero (b.app A) ?_
      rw [← cancel_epi (a.app A), eq, step _ (zero j (fun hj => lt.not_ge (low _ hj)) A), comp_zero]
    · intro K e dj
      refine isoTop b (fun A _ fits => ?_) (g.cube i K ne e dj)
      obtain ⟨s, hs, hs'⟩ := g.lift i A fits
      obtain ⟨y, rfl⟩ := univ A s fun j hj => hs' j (ne_of_mem_of_not_mem hi hj).symm (ord i hi j hj)
      have : Epi (b.app A) := epi_of_epi_fac (show (y ≫ a.app A) ≫ b.app A = 𝟙 _ by
        rw [Category.assoc, eq, ← Category.assoc, hs])
      exact isIso_of_mono_of_epi _

lemma kernel_focused [Finite I] : Focused J (kernel (p o)) := by
  classical
  let := Fintype.ofFinite I
  have eq j : j ∉ Finset.univ.erase o ↔ j = o := by simp
  refine g.filtered _ ((eq o).mpr rfl) ?_ (kernel.ι (p o)) ?_ ?_
  · intro i hi j hj
    rw [(eq j).mp hj, (g.empty o).mpr rfl, Finset.card_empty]
    exact Nat.zero_le _
  · intro j hj
    rw [(eq j).mp hj, kernel.condition]
  · intro A T x hx
    exact ⟨_, ((ExactPair.kernel (p o)).app A).lift_f x (hx o ((eq o).mpr rfl))⟩

lemma origin_bound [Finite I] (i : ℤ) :
    (i < J.card - 2 → IsIso (homologyMap ((faceCochain (-1) J).map (p o)) i)) ∧
    (J.card - 1 ≤ i → Epi (homologyMap ((faceCochain (-1) J).map (p o)) i)) := by
  have := g.origin_epi
  let les := ((IsSES.kernel (p o)).map (faceCochain (-1) J)).les
  have h j hj := (exactAt_iff_isZero_homology ..).mp (g.kernel_focused j hj)
  constructor
  · intro hi
    have := les.mono_g i (h _ (by omega))
    have := les.epi_g i (h _ (by omega))
    exact isIso_of_mono_of_epi _
  · intro hi
    apply les.epi_g
    rw [← exactAt_iff_isZero_homology]
    apply ExactAt.of_isZero
    rw [IsZero.iff_id_eq_zero]
    exact faceCochain.π_ext _ _ _ fun s e => by
      have := Finset.card_le_card s.property.1
      omega

end Grading

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Range.CosetFiltration
