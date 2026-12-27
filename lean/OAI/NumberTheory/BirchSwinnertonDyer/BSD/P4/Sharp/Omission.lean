module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBigLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Posts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Sketch
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas

open _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Comparing two markings which are identified on the source object:
the marked map is epic and its kernel is still R. -/
lemma mark_kernel (X Y : Marked C)
    {R : CochainComplex C ℤ} {i : R ⟶ X.K} {g : X.K ⟶ Y.K} (ses : IsSES i g)
    (f : X.plus ⟶ Y.plus) (sq : X.incl ≫ f = g ≫ Y.incl)
    (unit : IsIso (f.f 0)) :
    IsSES (i ≫ X.incl) f := by
  apply IsSES.of_f
  intro n
  by_cases eq : n = 0
  · subst n
    have zg : IsIso (g.f 0) :=
      ⟨0, (X.below 0 le_rfl).eq_of_src .., (Y.below 0 le_rfl).eq_of_src ..⟩
    have zr : IsZero (R.X 0) := (ses.f 0).isIso_g_iff.mp zg
    have k := IsSES.kernel (f.f 0)
    exact k.of_iso ((k.isIso_g_iff.mp unit).iso zr) (.refl _) (.refl _)
      ((k.isIso_g_iff.mp unit).eq_of_src ..) (by simp)
  have zi (A : Marked C) : IsIso (A.incl.f n) := by
    rcases lt_or_gt_of_ne eq with h | h
    · exact ⟨0, (A.below _ h.le).eq_of_src .., (A.neg _ h).eq_of_src ..⟩
    · exact A.isIso_incl_f n h
  exact (ses.f n).of_iso (.refl _) (asIso (X.incl.f n)) (asIso (Y.incl.f n))
    (Category.id_comp _) (congrArg (fun h => h.f n) sq)

section
variable {I M : Type} [LinearOrder I] [Finite M]
  [HasProducts.{0} C] (X : Sketch I M C) {J K : Finset I} {z : I} {A : Set I}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- Dropping z gives a surjection on marked complexes with the
indicated complex of faces containing z as kernel. If X satisfies
Cofaces, this is concentrated in top degree by Cofaces.drop. -/
lemma omission (s : CubeFr.Slice J K z) :
    IsSES (DropFace.incl s 0 X.V ≫ (X.marked J).incl)
      (X.shrink (Finset.coe_subset.mpr s.subset)) := by
  refine mark_kernel (X.marked J) (X.marked K) (DropFace.ses s 0 X.V) _
    (X.shrink_incl _) ?_
  change IsIso ((X.shrink (Finset.coe_subset.mpr s.subset)).f 0 : X.pad ⟶ X.pad)
  rw [X.shrink_zero]
  exact inferInstanceAs (IsIso (𝟙 X.pad))

/-- Finite restriction, including the sharp injection at the edge. -/
lemma Cofaces.short (x : Cofaces X.V A) (l : K ⊆ J) (h : ↑J ⊆ A)
    (n : ℤ) (hn : n ≤ K.card) :
    Mono (homologyMap (X.shrink (Finset.coe_subset.mpr l)) n) ∧
      (n < K.card → QuasiIsoAt (X.shrink (Finset.coe_subset.mpr l)) n) := by
  induction l using DropFace.induction with
  | base =>
    rw [X.shrink_id, homologyMap_id]
    exact ⟨by infer_instance, fun _ => by infer_instance⟩
  | step J L z s e ih =>
    let l₁ := Finset.coe_subset.mpr s.subset
    let l₂ := Finset.coe_subset.mpr e
    rcases ih (l₁.trans h) with ⟨ih₁,ih₂⟩
    rw [← X.shrink_comp l₁ l₂, homologyMap_comp]
    have cj : L.card < J.card := by
      rw [← s.erase_eq]; exact Finset.card_erase_lt_of_mem s.mem
    have := Finset.card_le_card e
    have hz (m : ℤ) (hm : m < J.card) :=
      (x.drop s h m hm.ne).isZero_homology
    have m₁ : Mono (homologyMap (X.shrink l₁) n) :=
      (omission X s).les.mono_g n (hz _ (by omega))
    refine ⟨by infer_instance, fun hn' => ?_⟩
    have e₁ : Epi (homologyMap (X.shrink l₁) n) :=
      (omission X s).les.epi_g n (hz _ (by omega))
    have q₁ : QuasiIsoAt (X.shrink l₁) n :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (isIso_of_mono_of_epi _)
    have q₂ := ih₂ hn'
    infer_instance

lemma enlarge (h : ↑K ⊆ A) (ha : A.Infinite) :
    ∃ J : Finset I, K ⊂ J ∧ ↑J ⊆ A ∧ 1 < J.card := by
  obtain ⟨L,l,r⟩ := ha.exists_subset_card_eq (K.card + 2)
  have := Finset.card_le_card (Finset.subset_union_right (s₁ := K) (s₂ := L))
  refine ⟨K ∪ L, ⟨Finset.subset_union_left, fun e => ?_⟩, ?_, by omega⟩
  · have := Finset.card_le_card e; omega
  · rw [Finset.coe_union]
    exact Set.union_subset h l

/-- Restricting from infinite to finite. In particular from all axes. -/
lemma Cofaces.tall
    [HasLimitsOfShape (FaceBig.Subs A)ᵒᵖ C] [HasExactLimitsOfShape (FaceBig.Subs A)ᵒᵖ C]
    (x : Cofaces X.V A) (ha : A.Infinite) (h : ↑K ⊆ A)
    (n : ℤ) (hn : n ≤ K.card) :
    Mono (homologyMap (X.shrink h) n) ∧
      (n < K.card → QuasiIsoAt (X.shrink h) n) := by
  obtain ⟨J,l,hj,r⟩ := enlarge h ha
  have q : QuasiIsoAt (X.shrink hj) n := by
    have := Finset.card_lt_card l
    exact X.shrink_quasi hj n (FaceBig.stabilize_fin X.V _ J hj
      fun _ hL j => x.range j hL _ (by omega))
  rw [← X.shrink_comp hj (Finset.coe_subset.mpr l.1), homologyMap_comp]
  obtain ⟨m,e⟩ := x.short X l.1 hj n hn
  refine ⟨by infer_instance, fun h' => ?_⟩
  have := e h'
  infer_instance

end

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
