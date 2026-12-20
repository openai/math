module
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Away

/-! # Approximation from locally available cell depths -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


lemma Block.sane (b : Block E) : Away b.U := ⟨b.region,b.away⟩

lemma profile_nonneg (l : List (Block E)) (q : E) : 0 ≤ profile l q := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right ..)

lemma le_profile {l : List (Block E)} {b : Block E} (hb : b ∈ l) (q : E) :
    b.U.indicator (fun _ => b.a) q ≤ profile l q := by
  induction l with
  | nil => cases hb
  | cons c l ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact le_max_left ..
    · exact (ih hb).trans (le_max_right ..)

lemma simpleProfile_le {l : List (Block E)} {a : ℝ} (ha : 0 ≤ a) {q : E}
    (h : ∀ b ∈ l, q ∈ b.U → b.a ≤ a) : profile l q ≤ a := by
  induction l with
  | nil => exact ha
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp h
    refine max_le ?_ (ih hl)
    by_cases hq : q ∈ b.U
    · rw [Set.indicator_of_mem hq]; exact hb hq
    · rw [Set.indicator_of_notMem hq]; exact ha


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma profile_int (l : List (Block E)) : Integrable (profile l) (Λ E) := by
  induction l with
  | nil => exact integrable_zero ..
  | cons b _ ih => exact (b.sane.int _).sup ih

lemma profile_licit (l : List (Block E)) : Licit (profile l) :=
  .of_int (profile_int l)



/-- If P blocks have pointwise supremum (with 0) at least h a.e., a
finite list of such blocks suffices in L¹ payment. -/
lemma exhaust (P : Block E → Prop)
    {h : E → ℝ} (i : Licit h)
    (g : ∀ᵐ q ∂Λ E, ∀ c : ℝ, 0 < c → c < h q →
      ∃ b, P b ∧ q ∈ b.U ∧ c ≤ b.a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l, (∀ b ∈ l, P b) ∧ (∫ q, ((h q)⁺ - profile l q)⁺ ∂Λ E) < ε := by
  classical
  let region (b : Block E) := b.U ×ˢ Set.Iio b.a
  obtain ⟨S,hs,cnt,cov⟩ := TopologicalSpace.isOpen_biUnion_countable {b | P b} region
    (fun b _ => b.sane.open_.prod isOpen_Iio)
  have := cnt.to_subtype
  let l (t : Finset S) := t.toList.map Subtype.val
  let f (t : Finset S) (q : E) := ((h q)⁺ - profile (l t) q)⁺
  have lim : Tendsto (fun t => ∫ q, f t q ∂Λ E) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂Λ E)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t => ?_)
      (.of_forall fun t => .of_forall fun q => ?_) i ?_
    · exact ((Integrable.sub i (profile_int _)).pos_part).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact sup_le (sub_le_self _ (profile_nonneg ..)) (posPart_nonneg _)
    filter_upwards [g] with q hq
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (posPart_nonneg _), ?_⟩
    intro d hd
    by_cases e : h q < d
    · exact .of_forall fun t => max_lt
        ((sub_le_self _ (profile_nonneg ..)).trans_lt (max_lt e hd)) hd
    obtain ⟨b,hb,qb,cb⟩ := hq (h q - d/2) (by linarith) (by linarith)
    have : (q,h q - d) ∈ ⋃ r ∈ S, region r := by
      rw [cov]
      exact Set.mem_iUnion₂.mpr ⟨b,hb,qb,show h q - d < b.a by linarith⟩
    obtain ⟨r,hr,qr,(cr : h q - d < r.a)⟩ := Set.mem_iUnion₂.mp this
    filter_upwards [eventually_ge_atTop ({⟨r,hr⟩} : Finset S)] with t ht
    have rt : r ∈ l t := List.mem_map.mpr ⟨⟨r,hr⟩,Finset.mem_toList.mpr (ht (by simp)),rfl⟩
    have w := le_profile rt q
    rw [Set.indicator_of_mem qr] at w
    simp only [f, posPart_eq_self.mpr (show 0 ≤ h q by linarith)]
    exact max_lt (by linarith) hd
  rw [integral_zero] at lim
  obtain ⟨t,ht⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact ⟨l t,List.forall_mem_map.mpr (fun r _ => hs r.property),ht⟩


lemma exists_finite_tail {f : E → ℝ} (i : Integrable f (Λ E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ Λ E U < ⊤ ∧ (∫ q in Uᶜ, f q ∂Λ E) < ε := by
  let s (n : ℕ) := Metric.closedBall (0:E) (1 / ((n:ℝ)+1))
  have lim := tendsto_setIntegral_of_antitone (s:=s)
    (fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun m n h => Metric.closedBall_subset_closedBall (by gcongr))
    ⟨0,i.integrableOn⟩
  have z : Λ E (⋂ n, s n) = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [ae_ne_zero] with q hq
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hq)
    intro h
    exact hn.not_ge (by simpa [s] using Set.mem_iInter.mp h n)
  rw [Measure.restrict_eq_zero.mpr z, integral_zero_measure] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨(s n)ᶜ, Metric.isClosed_closedBall.isOpen_compl, finite_away_zero ?_, by simpa⟩
  rw [compl_compl]
  exact Metric.closedBall_mem_nhds _ (by positivity)


private theorem posPart_rule (x : ℝ) : x⁺ = max x 0 := rfl

attribute [local cash_rule] posPart_rule


lemma profile_dense {h : E → ℝ} (i : Licit h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l, (∫ q, |(h q)⁺ - profile l q| ∂Λ E) < ε := by
  unfold Licit at i
  have p : 0 < ε/3 := by positivity
  obtain ⟨U,o,fin,tail⟩ := exists_finite_tail i p
  have m := o.measurableSet
  have := isFiniteMeasure_restrict.mpr fin.ne
  have r := i.restrict (s:=U)
  obtain ⟨f,fd,fi⟩ := r.exists_boundedContinuous_integral_sub_le p
  let g := U.indicator (⇑f)
  have gi : Integrable g (Λ E) := (integrable_indicator_iff m).mpr fi
  have two : (∫ q, |(h q)⁺ - g q| ∂Λ E) < ε/3 + ε/3 := by
    rw [← integral_add_compl m (by exact (i.sub gi).abs)]
    refine add_lt_add_of_le_of_lt ((setIntegral_congr_fun m ?_).trans_le fd)
      ((setIntegral_congr_fun m.compl ?_).trans_lt tail)
    · intro q hq
      simp [g,hq]
    · intro q hq
      simp [g,Set.indicator_of_notMem hq,abs_of_nonneg]

  let P (b : Block E) := ∀ q ∈ b.U, b.a ≤ g q
  obtain ⟨l,lp,lc⟩ := exhaust P (Licit.of_int gi) (by
    filter_upwards [ae_ne_zero] with q hq
    intro c hc e
    have qU : q ∈ U := by
      by_contra hn
      rw [show g q = 0 from Set.indicator_of_notMem hn _] at e
      exact e.not_gt hc
    rw [show g q = f q from Set.indicator_of_mem qU _] at e
    obtain ⟨V,v,qV,sub⟩ := exists_away_nhds hq
      (inter_mem (o.mem_nhds qU) (f.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds e)))
    refine ⟨⟨V,v.cell,v.not_zero,c⟩,fun r hr => ?_,qV,le_rfl⟩
    rw [show g r = f r from Set.indicator_of_mem (sub hr).1 _]
    exact le_of_lt (sub hr).2) p
  use l
  have li := profile_int l
  refine lt_of_le_of_lt ?_ ((add_lt_add two lc).trans_eq (by ring))
  have ai : Integrable (fun q => |(h q)⁺ - g q|) (Λ E) := (i.sub gi).abs
  have bi : Integrable (fun q => ((g q)⁺ - profile l q)⁺) (Λ E) :=
    (gi.pos_part.sub li).pos_part
  rw [← integral_add ai bi]
  refine integral_mono (show Integrable (fun q => |(h q)⁺ - profile l q|) _ from
    (i.sub li).abs) (ai.add bi) (fun q => ?_)
  have le : profile l q ≤ (g q)⁺ := simpleProfile_le (posPart_nonneg _)
    (fun b hb hq => (lp b hb q hq).trans (le_posPart _))
  cash [profile_nonneg l q]
