module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Block

/-!
# Operations and dimension on internal row spaces
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape Filter Topology

variable {M : WeightPlan} {K : NF} {d e f : Dim M}
variable {S R : Row d} {A : IMat d e} {a : ℝ}

namespace Row

lemma tendsto_ratio (S : Row d) :
    Tendsto (fun i => (Module.finrank KB (S i) : ℝ) / M.val i) limFilter (𝓝 S.ratio) := by
  refine tendsto_lim (fun _ => by positivity) ?_
  obtain ⟨c,hc⟩ := d.bd
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i hi
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hi
  rw [← Module.finrank_pi KB]
  exact_mod_cast Submodule.finrank_le _

lemma ratio_nonneg (S : Row d) : 0 ≤ S.ratio :=
  ge_of_tendsto' S.tendsto_ratio fun _ => by positivity

lemma ratio_bot : ratio (⊥ : Row d) = 0 :=
  tendsto_nhds_unique (tendsto_ratio _) (by simp)

lemma ratio_top : ratio (⊤ : Row d) = d.ratio :=
  tendsto_nhds_unique (tendsto_ratio _) (by simpa using d.tendsto_ratio)

lemma ratio_mono (h : ∀ᶠ i in limFilter, S i ≤ R i) : S.ratio ≤ R.ratio := by
  apply le_of_tendsto_of_tendsto S.tendsto_ratio R.tendsto_ratio
  filter_upwards [h] with i hi
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Submodule.finrank_mono hi

lemma ratio_congr (h : ∀ᶠ i in limFilter, S i = R i) : S.ratio = R.ratio :=
  (ratio_mono (h.mono fun _ h => h.le)).antisymm (ratio_mono (h.mono fun _ h => h.ge))

lemma ratio_le (S : Row d) : S.ratio ≤ d.ratio := by
  rw [← ratio_top]
  exact ratio_mono (.of_forall fun _ => le_top)

lemma ratio_sup_add_inf (S R : Row d) :
    ratio (S ⊔ R) + ratio (S ⊓ R) = S.ratio + R.ratio := by
  apply tendsto_nhds_unique ((tendsto_ratio _).add (tendsto_ratio _))
  refine (S.tendsto_ratio.add R.tendsto_ratio).congr (fun i => ?_)
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
    Pi.sup_apply, Pi.inf_apply, Submodule.finrank_sup_add_finrank_inf_eq]

lemma image_bot (A : IMat d e) : image ⊥ A = ⊥ :=
  funext fun _ => Submodule.map_bot _

lemma image_top (A : IMat d e) : image ⊤ A = A.row :=
  funext fun _ => (Submodule.map_top _).trans (range_vecMulLinear _)

lemma image_mono (h : ∀ᶠ i in limFilter, S i ≤ R i) (A : IMat d e) :
    ∀ᶠ i in limFilter, S.image A i ≤ R.image A i :=
  h.mono fun _ h => Submodule.map_mono h

lemma image_sup (S R : Row d) (A : IMat d e) :
    image (S ⊔ R) A = S.image A ⊔ R.image A :=
  funext fun _ => Submodule.map_sup ..

lemma image_zero (S : Row d) : S.image (0 : IMat d e) = ⊥ := by
  funext i
  simp only [image, Pi.zero_apply]
  have h : (0 : Matrix (d.idx i) (e.idx i) KB).vecMulLinear = 0 :=
    LinearMap.ext fun _ => Matrix.vecMul_zero _
  rw [h]
  simp

lemma image_one (S : Row d) : S.image (IMat.one d) = S := by
  classical
  funext i
  have h : (IMat.one d i).vecMulLinear = LinearMap.id :=
    LinearMap.ext fun _ => Matrix.vecMul_one _
  rw [image, h, Submodule.map_id]

lemma image_mul (S : Row d) (A : IMat d e) (B : IMat e f) :
    S.image (A.mul B) = (S.image A).image B := by
  funext i
  have h : (A.mul B i).vecMulLinear = (B i).vecMulLinear.comp (A i).vecMulLinear :=
    LinearMap.ext fun _ => (Matrix.vecMul_vecMul ..).symm
  rw [image, h, Submodule.map_comp]
  rfl

lemma image_scalar (S : Row d) {x : ℕ → KB} (hx : ∀ᶠ i in limFilter, x i ≠ 0) :
    ∀ᶠ i in limFilter, S.image (IMat.scalar d x) i = S i := by
  filter_upwards [hx] with i hi
  classical
  have h : (IMat.scalar d x i).vecMulLinear = x i • LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp [IMat.scalar, IMat.one]
  rw [image, h, Submodule.map_smul _ _ _ hi, Submodule.map_id]

end Row

namespace IMat

lemma row_zero : row (0 : IMat d e) = ⊥ := by rw [← Row.image_top, Row.image_zero]

lemma row_one : (one d).row = ⊤ := by rw [← Row.image_top, Row.image_one]

lemma row_mul (A : IMat d e) (B : IMat e f) :
    (A.mul B).row = A.row.image B := by
  rw [← Row.image_top, Row.image_mul, Row.image_top]

lemma row_fromRows (A : IMat d f) (B : IMat e f) :
    (A.fromRows B).row = A.row ⊔ B.row := by
  funext i
  simp only [row, Pi.sup_apply, ← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨(j|j), rfl⟩
    · exact .inl ⟨j,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr j,rfl⟩

lemma full_one : (one d).Full := by
  unfold Full
  rw [row_one]
  exact .of_forall fun _ => rfl

lemma full_scalar {x : ℕ → KB} (hx : ∀ᶠ i in limFilter, x i ≠ 0) : (scalar d x).Full := by
  unfold Full
  rw [← Row.image_top]
  exact Row.image_scalar ⊤ hx

lemma Full.mul {B : IMat e f} (hA : A.Full) (hB : B.Full) : (A.mul B).Full := by
  unfold Full
  rw [row_mul]
  unfold Full at hB
  rw [← Row.image_top] at hB
  filter_upwards [hA, hB] with i ha hb
  rw [Row.image, ha]
  exact hb

lemma Small.good (hA : A.Small K a) : A.row.Good K :=
  ⟨_, A, _, hA, .of_forall fun _ => rfl⟩

end IMat

namespace Row

lemma Good.congr (hS : S.Good K) (h : ∀ᶠ i in limFilter, S i = R i) : R.Good K := by
  obtain ⟨e,A,a,hA,ha⟩ := hS
  exact ⟨_, A, _, hA, (ha.and h).mono fun _ h => h.1.trans h.2⟩

lemma good_bot : Good (⊥ : Row d) K := by
  rw [← IMat.row_zero (d := d)]
  exact (IMat.small_zero (a := 0)).good

lemma good_top : Good (⊤ : Row d) K := by
  rw [← IMat.row_one]
  exact IMat.small_one.good

lemma Good.sup (hS : S.Good K) (hR : R.Good K) : Good (S ⊔ R) K := by
  obtain ⟨e,A,a,hA,ha⟩ := hS
  obtain ⟨f,B,b,hB,hb⟩ := hR
  refine ⟨_, A.fromRows B, max a b,
    (hA.mono (le_max_left ..)).fromRows (hB.mono (le_max_right ..)), ?_⟩
  rw [IMat.row_fromRows]
  filter_upwards [ha, hb] with i hai hbi
  rw [Pi.sup_apply, hai, hbi]
  rfl

lemma Good.image (hS : S.Good K) (hA : A.Small K a) : (S.image A).Good K := by
  obtain ⟨f,B,b,hB,hb⟩ := hS
  refine ⟨_, B.mul A, _, hB.mul hA, ?_⟩
  rw [IMat.row_mul]
  filter_upwards [hb] with i hi
  rw [Row.image, hi]
  rfl

lemma good_iSup {ι : Type*} [Finite ι] {S : ι → Row d} (h : ∀ i, (S i).Good K) :
    Good (⨆ i, S i) K := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction (p := fun x => Good x K) good_bot
    (fun _ ha _ hb => ha.sup hb) (fun i _ => h i)

end Row

variable {h : ℝ}

lemma Row.Good.portrait (hS : S.Good K) : Portrait K h (fun _ => S) :=
  ⟨fun _ => hS, fun _ _ _ => .of_forall fun _ => le_rfl⟩

lemma portrait_bot : Portrait K h (⊥ : ℝ → Row d) :=
  Row.good_bot.portrait

lemma portrait_top : Portrait K h (⊤ : ℝ → Row d) :=
  Row.good_top.portrait

namespace Portrait

variable {P Q : ℝ → Row d}

lemma restrict (hP : Portrait K h P) {h'} (hh : h' ≤ h) : Portrait K h' P :=
  ⟨fun hu => hP.good ⟨hu.1, hu.2.trans hh⟩, fun hu huv hv => hP.anti hu huv (hv.trans hh)⟩

lemma congr (hP : Portrait K h P)
    (heq : ∀ u ∈ Set.Ioc 0 h, ∀ᶠ i in limFilter, P u i = Q u i) :
    Portrait K h Q := by
  refine ⟨fun hu => (hP.good hu).congr (heq _ hu), ?_⟩
  intro u v hu huv hv
  filter_upwards [heq u ⟨hu, huv.trans hv⟩, heq v ⟨hu.trans_le huv, hv⟩,
    hP.anti hu huv hv] with i hu' hv' h'
  rwa [← hu', ← hv']

lemma sup (hP : Portrait K h P) (hQ : Portrait K h Q) : Portrait K h (P ⊔ Q) := by
  refine ⟨fun hu => (hP.good hu).sup (hQ.good hu), ?_⟩
  intro u v hu huv hv
  filter_upwards [hP.anti hu huv hv, hQ.anti hu huv hv] with i hi hi'
  exact sup_le_sup hi hi'

lemma image (hP : Portrait K h P) (hA : A.Small K a) :
    Portrait K h (fun u => (P u).image A) :=
  ⟨fun hu => (hP.good hu).image hA, fun hu huv hv => Row.image_mono (hP.anti hu huv hv) A⟩

/-- Extend the dimension function to the left end. -/
@[expose] def graph (P : ℝ → Row d) (u : ℝ) : ℝ :=
  if 0 < u then (P u).ratio else d.ratio

lemma antitoneOn (hP : Portrait K h P) :
    AntitoneOn (fun u => (P u).ratio) (Set.Ioc 0 h) :=
  fun _ hu _ hv huv => Row.ratio_mono (hP.anti hu.1 huv hv.2)

lemma antitoneOn_graph (hP : Portrait K h P) : AntitoneOn (graph P) (Set.Icc 0 h) := by
  intro u hu v hv huv
  by_cases hu' : 0 < u
  · simp only [graph, ite_eq_left hu', ite_eq_left (hu'.trans_le huv)]
    exact Row.ratio_mono (hP.anti hu' huv hv.2)
  simp only [graph, ite_eq_right hu']
  split
  · exact Row.ratio_le _
  · exact le_rfl

lemma integrableOn (hP : Portrait K h P) :
    MeasureTheory.IntegrableOn (fun u => (P u).ratio) (Set.Ioc 0 h) := by
  apply (MeasureTheory.IntegrableOn.mono_set
    (hP.antitoneOn_graph.integrableOn_isCompact isCompact_Icc) Set.Ioc_subset_Icc_self).congr_fun
  · exact fun u hu => ite_eq_left hu.1
  · exact measurableSet_Ioc

end Portrait

lemma portrait_iSup {ι : Type*} [Finite ι] {P : ι → ℝ → Row d}
    (hP : ∀ i, Portrait K h (P i)) : Portrait K h (⨆ i, P i) := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction portrait_bot
    (fun _ ha _ hb => ha.sup hb) (fun i _ => hP i)

end OAI.NumberTheory.BSD.RADCOM.First
