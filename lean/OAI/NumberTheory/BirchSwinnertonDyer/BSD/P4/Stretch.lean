module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Walls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stronghold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBigLimit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Sharp

open Rect SharedCat

variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Cohomology of K concentrated at top; comparison is isomorphic elsewhere;
at top an SES. -/
structure Stretched {K V W : Finset ℝ ⥤ C}
    (f : K ⟶ V) (g : V ⟶ W) (J : Finset ℝ) : Prop where
  top (i : ℤ) (hi : i ≠ J.card) : IsZero ((coH J i).obj K)
  iso (i : ℤ) (hi : i ≠ J.card) : IsIso ((coH J i).map g)
  ses (i : ℤ) : IsSES ((coH J i).map f) ((coH J i).map g)

/-- The extra-vertex argument. -/
lemma stretch {K V W : Finset ℝ ⥤ C} {f : K ⟶ V} {g : V ⟶ W}
    {A : Set ℝ} (inf : A.Infinite) (s : IsSES f g)
    (hk : ∀ J : Finset ℝ, ↑J ⊆ A → ∀ i : ℤ, i < J.card → IsZero ((coH J i).obj K))
    (hw : Cofaces W A) {J : Finset ℝ} (hj : ↑J ⊆ A) :
    Stretched f g J := by
  have top (i : ℤ) (hi : i ≠ J.card) : IsZero ((coH J i).obj K) := by
    rcases lt_or_gt_of_ne hi with lt | gt
    · exact hk J hj i lt
    · have : ((co J).obj K).IsStrictlyLE J.card := Simplex.isStrictlyLE _ _
      exact (CochainComplex.exactAt_of_isLE _ J.card i gt).isZero_homology
  have dd i : (co_ses s J).δ i = 0 := by
    by_cases hi : i + 1 = J.card
    · obtain ⟨a, ha, hn⟩ := inf.exists_notMem_finset J
      have hint : (↑(insert a J) : Set ℝ) ⊆ A := by simpa [Set.insert_subset_iff, ha]
      let l := Finset.subset_insert a J
      have e := hw.range l hint i (by omega)
      have : IsIso ((resH l i).app W) :=
        (quasiIsoAt_iff_isIso_homologyMap ..).mp e
      have z : (co_ses s (insert a J)).δ i = 0 :=
        (hk _ hint _ (by rw [Finset.card_insert_of_notMem hn]; omega)).eq_of_tgt _ _
      erw [← cancel_epi ((resH l i).app W), ← resH_δ s l, z, zero_comp, comp_zero]
    · exact (top _ hi).eq_of_tgt _ _
  have seq i : IsSES ((coH J i).map f) ((coH J i).map g) := by
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    exact ⟨(co_ses s J).exact₂ _,
      ((co_ses s J).exact₁ n).mono_iff.mpr (dd _),
      ((co_ses s J).exact₃ _).epi_iff.mpr (dd _)⟩
  refine ⟨top, fun i hi => ?_, seq⟩
  have := (seq i).mono_iff.mpr ((top i hi).eq_of_src _ _)
  have := (seq i).epi
  exact isIso_of_mono_of_epi _


variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

lemma stretch_limit {K V W : Finset ℝ ⥤ C} {f : K ⟶ V} {g : V ⟶ W}
    (T : Set ℝ) (inf : T.Infinite) (hw : Cofaces W T)
    (h : ∀ J : Finset ℝ, ↑J ⊆ T → Stretched f g J) :
    QuasiIso ((FaceBig.functor T).map g) := by
  constructor
  intro n
  have stage (J : Finset ℝ) (hj : ↑J ⊆ T) (hj' : n < J.card) :
      QuasiIsoAt ((faceCochain 0 J).map g) n :=
    (quasiIsoAt_iff_isIso_homologyMap ..).mpr ((h J hj).iso n hj'.ne)
  obtain ⟨I,hi,hi'⟩ := inf.exists_subset_card_eq (n.toNat+1)
  have hn : n < I.card := by omega
  have v := stage I hi hn
  have := FaceBig.stabilize_fin W n I hi fun J hj l => hw.range l hj n hn
  have : QuasiIsoAt (FaceBig.res V hi) n := by
    refine FaceBig.stabilize_fin V n I hi fun J hj l => ?_
    have := hw.range l hj n hn
    have := stage J hj (lt_of_lt_of_le hn (Int.ofNat_le.mpr (Finset.card_le_card l)))
    have : QuasiIsoAt ((faceRes 0 l).app V ≫ (faceCochain 0 I).map g) n := by
      rw [← (faceRes 0 l).naturality g]; infer_instance
    exact quasiIsoAt_of_comp_right _ ((faceCochain 0 I).map g) n
  have : QuasiIsoAt ((FaceBig.functor T).map g ≫ FaceBig.res W hi) n := by
    rw [FaceBig.res_naturality]
    have : QuasiIsoAt ((FaceBig.functor (I : Set ℝ)).map g) n := v
    infer_instance
  exact quasiIsoAt_of_comp_right _ (FaceBig.res W hi) n

lemma stretch_reel (B : Basin) {K V W : Finset ℝ ⥤ C} {f : K ⟶ V} {g : V ⟶ W}
    (hw : Cofaces W B.model.axes)
    (ev : IsZero (V.obj ∅)) (ew : IsZero (W.obj ∅))
    (h : ∀ J : Finset ℝ, ↑J ⊆ B.model.axes → Stretched f g J) :
    QuasiIso (B.reel.map g) := by
  have l : Set.range B.axis ⊆ B.model.axes := Set.range_subset_iff.mpr B.live
  have := stretch_limit _ (Set.infinite_range_of_injective B.axis.injective)
    (hw.subset l) (fun J hj => h J (hj.trans l))
  have := B.surject_isIso _ ev
  have := B.surject_isIso _ ew
  have : QuasiIso (B.surject V ≫ B.reel.map g) := by
    rw [← B.surject_nat]; infer_instance
  exact quasiIso_of_comp_left (B.surject V) _

end BSD.P4.Sharp

namespace BSD.P4.Basin.Stitch

open Rect SharedCat Sharp

variable {B : Basin}
variable {C : Type*} [Category* C] [Abelian C]
variable {J : Air B.R ⥤ C} [J.Additive]
variable {p : Site} {Y : Primary} {y : p.Admits Y}
variable (d : B.Stitch J y)

attribute [local instance] Abelian.hasFiniteBiproducts pipAB4 reel_additive

section
variable [fl : Flooring p.cfg]

private lemma walls : Cofaces (B.fabric J y) B.model.axes :=
  (B.back.sentinels y (Backdrop.nominal_standard_basin B) (B.ash J)).v

theorem stretched (I : Finset ℝ) (hi : ↑I ⊆ B.model.axes) :
    Stretched d.splice.admitK d.splice.release I :=
  stretch ((Set.infinite_range_of_injective B.axis.injective).mono
    (Set.range_subset_iff.mpr B.live))
    d.splice.pockets (fun _ h => d.quiet d.foamK h) walls hi

lemma release_quasi : QuasiIso (B.reel.map d.splice.release) :=
  stretch_reel B walls
    ((d.splice.pockets.app ∅).isZero d.foamK.empty (port_empty (B.raw J y)))
    (port_empty (B.raw J y)) d.stretched

end

open scoped TopWeight

/-- Comparison on the axis sequence. -/
instance : QuasiIso d.sew :=
  have : QuasiIso (d.splice.stitch B.reel) := d.splice.quasi d.release_quasi
  inferInstanceAs (QuasiIso (d.splice.stitch B.reel ≫ (B.rollup J y).inv))

end BSD.P4.Basin.Stitch

end OAI.NumberTheory.BirchSwinnertonDyer
