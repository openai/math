module

import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Repeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Surface

/-!
# Joint tests and sections

One target: sharp penalty batches have a common limit. Clear sections.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} [Coherent R] (A : R.Bundle)

lemma exists_capacity (X : A.Cut) (v : ℝ) :
    ∃ Y ≤ X, A.Rational Y ∧ A.degree.capacity X v = A.valD Y + v * rk Y := by
  simpa [testBid] using A.exists_testBid [] X v

end Arith.Bundle

open FiniteTest Combinatorics.Langlands.AsymTest
open scoped Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} {A : R.Bundle} {X : A.Cut} {w : ℝ}

omit [T2Space G] [SecondCountableTopology G] in
lemma Pass.iInf {z : TimeGroup G} {X : ℝ → A.Cut}
    {ι : Type*} [Fintype ι] {S : ι → ℝ → (A.tensor (k.T w)).Cut} {D : ι → ℝ → ℝ}
    (h : ∀ i, k.Pass w z A X (S i) (D i)) (hk : k.RankLaws) :
    k.Pass w z A X (fun n => ⨅ i, S i n) (fun n => ∑ i, D i n) := by
  classical
  suffices ∀ t : Finset ι,
      k.Pass w z A X (fun n => ⨅ i ∈ t, S i n) (fun n => ∑ i ∈ t, D i n) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using top (X := X) (z := z) (w := w) hk
  | @insert i t hi ih =>
    simpa [Finset.sum_insert hi,iInf_or,iInf_inf_eq] using (h i).inf ih

namespace Good

open Combinatorics.Langlands

variable (hk : k.Good s m) [CoreAPI] [GermExactAPI]
include hk

lemma core_meet (hw : 0 ≤ w) (hx : s.Core A X) (a : Batch (Profile G) (TimeGroup G)) :
    s.Core (A.tensor (k.T w)) ((k.asymTest s w A X).meet a) :=
  hk.sample.action.core_iInf (hx.neutral.tensor (hk.source.neutral hw))
    (fun _ => hk.core_test hw hx _ _)

variable [SuccessiveAPI]

lemma pass_meet (hw : 0 ≤ w) (hx : s.Core A X) (a : Batch (Profile G) (TimeGroup G))
    {Y : ℝ → A.Cut} (hy : ∀ n, Y n ≤ X) :
    k.Pass w 1 A Y
      (fun n => s.act (A.tensor (k.T w)) (tauBack n) ((k.asymTest s w A X).meet a))
      (fun _ => a.sum (k.fee s m A X) / k.mult) := by
  unfold meet Batch.sum
  simp only [hk.sample.action.act_iInf (hx.neutral.tensor (hk.source.neutral hw))
    (fun i => hk.core_test hw hx (a.p i) (a.z i)), asymTest,
    hk.act_test hw hx, Finset.sum_div]
  apply Pass.iInf _ hk.toRankLaws
  intro i
  convert hk.pass_test 1 (a.z i) Y hw (i := ⟨X,a.p i⟩) hx using 1
  funext n
  simp [fee,hx.act_one,gap_eq_zero.mpr (hy n), mul_assoc,
    mul_div_cancel_left₀ _ hk.mult_pos.ne']

variable [UpperAPI]

lemma sharp_fee (hw : 0 ≤ w) (hx : s.Core A X) :
    (k.asymTest s w A X).Sharp (k.fee s m A X) (k.mult * A.degree.capacity X w) where
  small _ hε := hk.small_fee hx hε
  lower a := by
    rcases hw.eq_or_lt with rfl|hw'
    · rw [hx.neutral.capacity_nonpos_width X le_rfl,mul_zero]
      refine le_trans (sub_nonpos.mpr (Finset.sum_nonneg fun i _ => ?_)) (rk_nonneg _)
      exact mul_nonneg (mul_nonneg hk.mult_pos.le (a.p i).mass_nonneg) (s.err_nonneg ..)
    obtain ⟨Y,hy,hyr,he⟩ := A.exists_capacity X w
    have h := (hk.pass_meet hw hx a (fun _ => hy)).fixed hk hw' hx.neutral hyr
      (fun _ => hk.sample.action.rk_act (hk.core_meet hw hx a) _)
    rw [scale_one,one_mul,one_mul,← he,sub_le_iff_le_add,← add_div,
      le_div_iff₀' hk.mult_pos] at h
    exact sub_le_iff_le_add.mpr h
  upper _ hε := by
    obtain ⟨B,hb,h⟩ := hk.repeated hw hx hε
    refine ⟨k.mult * B,mul_pos hk.mult_pos hb, fun U hU => ?_⟩
    obtain ⟨f,hp,hf,hf'⟩ := exists_thin (h.and (eventually_mem_set.mpr hU))
    obtain ⟨a,ha,hb,he⟩ := hf hp
    refine ⟨a,fun i => by rw [ha]; exact hf', ?_, he⟩
    simpa only [asymTest,Batch.sum,Finset.mul_sum] using mul_le_mul_of_nonneg_left hb hk.mult_pos.le

lemma result (hw : 0 ≤ w) (hx : s.Core A X) :
    (k.asymTest s w A X).SharpResult (k.fee s m A X) (k.mult * A.degree.capacity X w)
      (k.sections s w A X) := by
  obtain ⟨U,hu⟩ := (hk.sharp_fee hw hx).exists_result
  have hu' : IsGreatest {V | k.IsSection s w A X V} U :=
    ⟨hu.section_prop,fun _ => hu.section_iff.mp⟩
  have hex := Exists.intro U hu'
  rw [sections,dite_eq_left hex,hex.choose_spec.unique hu']
  exact hu

/-- Sharp witnesses close in rank metric, with low total fee. -/
lemma near_sections (hw : 0 ≤ w) (hx : s.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Batch (Profile G) (TimeGroup G),
      dist (k.sections s w A X) ((k.asymTest s w A X).meet a) < ε ∧
      a.sum (k.fee s m A X) ≤ ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨_,_,h⟩ := (hk.sharp_fee hw hx).near he
  obtain ⟨a,_,_,ha,h⟩ := h _ univ_mem
  refine ⟨a,lt_of_le_of_lt ((hk.result hw hx).distance a) ?_, ?_⟩ <;>
    linarith only [ha,h,hε]

lemma core_sections (hw : 0 ≤ w) (hx : s.Core A X) :
    s.Core (A.tensor (k.T w)) (k.sections s w A X) := by
  apply (hk.sample.action.closed (A.tensor _)).closure_subset
  refine Metric.mem_closure_iff.mpr fun _ hε => ?_
  obtain ⟨a,ha,_⟩ := hk.near_sections hw hx hε
  exact ⟨_,hk.core_meet hw hx a,ha⟩

lemma act_sections (hw : 0 ≤ w) (hx : s.Core A X) (z : TimeGroup G) :
    s.act (A.tensor (k.T w)) z (k.sections s w A X) = k.sections s w A X := by
  have hc := hk.core_sections hw hx
  have hs := hk.result hw hx
  refine eq_of_le_of_rk_ge (hs.section_iff.mp ?_) (hk.sample.action.rk_act hc z).ge
  intro ε hε
  filter_upwards [hs.section_prop ε hε] with f hf y
  change gap _ (k.test ..) ≤ _
  simpa [hk.act_test hw hx] using
    (hk.sample.action.gap_act hc (hk.core_test hw hx f (y*z⁻¹)) z).trans_le (hf _)

lemma clear_sections (hw : 0 ≤ w) (hx : s.Core A X) :
    (A.tensor (k.T w)).Clear (k.sections s w A X) :=
  hk.sample.action.clear_of_fixed (hk.core_sections hw hx) (hk.act_sections hw hx)

/-- Small leakage along one thin strategy suffices for clear cuts. -/
lemma le_of_leak (hw : 0 ≤ w) (hx : s.Core A X)
    {C : Sb (A.gen ⊗ₒ (k.T w).gen)}
    (h : ∀ ε > (0 : ℝ), ∃ᶠ f in Profile.thin G,
      ∃ C', (A.tensor (k.T w)).Clear C' ∧ gap C C' ≤ ε ∧
        gap C' (X.boxPlus (k.ker w f)) < f.mass * ε) :
    C ≤ k.sections s w A X := by
  refine gap_nonpos.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have he : 0 < ε/5 := by positivity
  obtain ⟨B,hb,hb'⟩ := hk.repeated hw hx he
  let d := min (ε/5) (ε/5/B)
  have hd : 0 < d := lt_min he (div_pos he hb)
  obtain ⟨f,⟨D,hD,hC,hg⟩,ha,hfee⟩ :=
    ((h d hd).and_eventually (hb'.and (hk.small_sum_fee hx hb he))).exists
  obtain ⟨a,ha,hb',hr⟩ := ha (pos_of_mul_pos_left ((gap_nonneg ..).trans_lt hg) hd.le)
  let M := (k.asymTest s w A X).meet a
  have hdm : gap D M ≤ ε/5 := by
    calc
      _ ≤ ∑ i, (a.p i).mass * d := by
        refine (gap_iInf_right_finite _ D).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [ha]
        have hs := hk.sample.action
        have hn := hx.neutral.tensor (hk.source.neutral hw)
        have hag := hs.gap_act (hs.core_clear hn hD) (hk.core_test hw hx f 1) (a.z i)
        rw [hs.act_clear hn hD, hk.act_test hw hx, one_mul] at hag
        exact hag.trans_le (by simpa [test,hx.act_one] using hg.le)
      _ ≤ ε/5 := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right hb' hd.le).trans
          ((le_div_iff₀' hb).mp (min_le_right _ _))
  refine (gap_triangle _ M _).trans ((add_le_add (gap_triangle _ D _) (gap_le_rdist ..)).trans ?_)
  rw [rdist_comm]
  linarith only [hC.trans (min_le_left _ _), hdm, hr, (hk.result hw hx).distance a,
    hfee a ha hb']

end Good

end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
