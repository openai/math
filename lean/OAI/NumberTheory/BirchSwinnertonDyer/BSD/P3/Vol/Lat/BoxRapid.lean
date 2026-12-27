module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable [P.Saturated] {I : Type*} {u : I → ℝ} {J : I → Type} {G : Grading u J}

/-- In a graded series, terms are jointly tame and their ranks decay.
Sum in order of increasing degree. -/
structure GradedSeries (G : Grading u J) {X Y : I → Lat P}
    (F : ∀ i, J i → (X i ⟶ Y i)) : Prop where
  tame : Tame G.cost (fun p ↦ F p.1 p.2)
  decay : G.Decays (fun p ↦ ENNReal.ofReal (F p.1 p.2).rank)

namespace GradedSeries

variable {X Y : I → Lat P} {F : ∀ i, J i → (X i ⟶ Y i)}

theorem rapid (h : GradedSeries G F) :
    Rapid u (fun i n ↦ ∑ j ∈ G.cut i n, F i j) := by
  constructor
  · refine Tame.finset_sum (fun p : I × ℕ ↦ G.cut p.1 p.2) (f := fun p ↦ F p.1) G.moderate_cut' ?_
    let r (p : Σ q : I × ℕ, G.cut q.1 q.2) : Sigma J := ⟨p.1.1,p.2⟩
    refine (h.tame.reindex r).mono ((Poly.refl _).of_le' fun p ↦ ?_)
    rw [abs_of_nonneg (G.cost_nonneg _)]
    exact add_le_add le_rfl (Nat.cast_le.mpr (G.mem_cut.mp p.2.prop).le)
  · refine h.decay.layer.of_le fun p ↦ ?_
    rw [G.sum_cut_succ, add_sub_cancel_left]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Hom.rank_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (rank_sum ..)

theorem exists_sum (h : GradedSeries G F) :
    ∃ f, Tame u f ∧ ∀ i, Converges (fun n ↦ ∑ j ∈ G.cut i n, F i j) (f i) :=
  h.rapid.exists_limit

end GradedSeries

namespace GoodBox

variable {X Y : I → Lat P} {Z : ∀ i, J i → Lat P} (hz : GoodBox G Z)

include hz in
theorem series_comp {F : ∀ i j, X i ⟶ Z i j} {R : ∀ i j, Z i j ⟶ Y i}
    (hf : Tame G.cost (fun p ↦ F p.1 p.2))
    (hr : Tame G.cost (fun p ↦ R p.1 p.2)) :
    GradedSeries G (fun i j ↦ F i j ≫ R i j) :=
  ⟨hf.comp hr, hz.decay.of_le fun _ ↦ ENNReal.ofReal_le_ofReal
    ((rank_comp_le_left ..).trans (Hom.rank_le_target _))⟩

theorem exists_lift_aux (F : ∀ i j, X i ⟶ Z i j)
    (hf : Tame G.cost (fun p ↦ F p.1 p.2)) :
    ∃ f : ∀ i, X i ⟶ hz.box i, Tame u f ∧ ∀ i j, f i ≫ hz.π i j = F i j := by
  obtain ⟨f,hf,hlim⟩ := (hz.series_comp (F := F) (R := hz.ι) hf hz.tame_ι).exists_sum
  refine ⟨f,hf,fun i j ↦ ((hlim i).comp (.const _)).unique ((Converges.const _).congr ?_)⟩
  filter_upwards [eventually_gt_atTop (G.deg i j)] with n hn
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j (G.mem_cut.mpr hn)]
  · simp
  · intro k _ hk
    simp [hk]

theorem exists_desc_aux (F : ∀ i j, Z i j ⟶ X i)
    (hf : Tame G.cost (fun p ↦ F p.1 p.2)) :
    ∃ f : ∀ i, hz.box i ⟶ X i, Tame u f ∧ ∀ i j, hz.ι i j ≫ f i = F i j := by
  obtain ⟨f,hf,hlim⟩ := (hz.series_comp (F := hz.π) (R := F) hz.tame_π hf).exists_sum
  refine ⟨f,hf,fun i j ↦ ((Converges.const _).comp (hlim i)).unique ((Converges.const _).congr ?_)⟩
  filter_upwards [eventually_gt_atTop (G.deg i j)] with n hn
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j (G.mem_cut.mpr hn)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

theorem rapid_trunc : Rapid u hz.trunc :=
  (hz.series_comp (F := hz.π) (R := hz.ι) hz.tame_π hz.tame_ι).rapid

theorem converges_trunc (i : I) : Converges (hz.trunc i) (𝟙 _) := by
  obtain ⟨f,-,hf⟩ := hz.rapid_trunc.exists_limit
  have e : f i = 𝟙 _ := by
    apply boxπ_ext
    intro j
    refine ((hf i).comp (.const _)).unique ((Converges.const _).congr ?_)
    filter_upwards [eventually_gt_atTop (G.deg i j)] with n hn
    rw [Category.id_comp]
    exact ((hz.trunc_π i n j).trans (_root_.ite_eq_left hn)).symm
  exact e ▸ hf i

theorem converges_matrix_mul (i : I) {A B : Lat P} (f : A ⟶ hz.box i) (g : hz.box i ⟶ B) :
    Converges (fun n ↦ ∑ j ∈ G.cut i n, (f ≫ hz.π i j) ≫ (hz.ι i j ≫ g)) (f ≫ g) := by
  have h := (Converges.const f).comp ((hz.converges_trunc i).comp (.const g))
  simpa [trunc,boxCut,π,ι,Preadditive.sum_comp,Preadditive.comp_sum] using h

theorem series_matrix_mul {f : ∀ i, X i ⟶ hz.box i} {g : ∀ i, hz.box i ⟶ Y i}
    (hf : Tame u f) (hg : Tame u g) :
    GradedSeries G (fun i j ↦ (f i ≫ hz.π i j) ≫ (hz.ι i j ≫ g i)) :=
  hz.series_comp (((hf.reindex Sigma.fst).mono G.cost_base).comp hz.tame_π)
    (hz.tame_ι.comp ((hg.reindex Sigma.fst).mono G.cost_base))

end GoodBox

namespace Rapid

variable {X Y Z : I → Lat P}

theorem const {f : ∀ i, X i ⟶ Y i} (hf : Tame u f) : Rapid u (fun i _ ↦ f i) where
  tame := (hf.reindex Prod.fst).mono ((Poly.refl _).of_le' (fun _ ↦
    le_add_of_nonneg_right (Nat.cast_nonneg _)))
  diff := by simpa using Stretched.zero (fun p : I × ℕ ↦ u p.1) (fun p ↦ p.2)

theorem comp {f : ∀ i, ℕ → (X i ⟶ Y i)} {g : ∀ i, ℕ → (Y i ⟶ Z i)}
    (hf : Rapid u f) (hg : Rapid u g) :
    Rapid u (fun i n ↦ f i n ≫ g i n) where
  tame := hf.tame.comp hg.tame
  diff := (hf.diff.add hg.diff).of_le fun _ ↦
    (ENNReal.ofReal_le_ofReal (rank_sub_comp ..)).trans (ENNReal.ofReal_add_le ..)

end Rapid

namespace GoodBox

variable {K : I → Type} {H : Grading u K} {X : ∀ i, J i → Lat P} {Y : ∀ i, K i → Lat P}
  (hx : GoodBox G X) (hy : GoodBox H Y)

theorem rapid_trunc_matrix {f : ∀ i, hx.box i ⟶ hy.box i} (hf : Tame u f) :
    Rapid u (fun i n ↦ hx.trunc i n ≫ f i ≫ hy.trunc i n) :=
  hx.rapid_trunc.comp ((Rapid.const hf).comp hy.rapid_trunc)

theorem converges_trunc_matrix (i : I) (f : hx.box i ⟶ hy.box i) :
    Converges (fun n ↦ hx.trunc i n ≫ f ≫ hy.trunc i n) f := by
  simpa using (hx.converges_trunc i).comp ((Converges.const f).comp (hy.converges_trunc i))

end GoodBox
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
