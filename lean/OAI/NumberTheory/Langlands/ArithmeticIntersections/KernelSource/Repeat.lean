module

import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.UpperAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
public import OAI.Combinatorics.Langlands.AsymTest.SharpTest

/-!
# Joint tests for one target

Repeated single-profile tests for a large penalty to impose a constraint.
Upper rank bound with prior and mask.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest Combinatorics.Langlands.AsymTest
open scoped Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} {A : R.Bundle} {X : A.Cut} {w : ℝ}

lemma thin_mass_zero : Tendsto Profile.mass (Profile.thin G) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => .of_forall fun _ => ha.trans_le (Profile.mass_nonneg _),
    fun b hb => ?_⟩
  obtain ⟨U,hz,ho,_,hsize⟩ := Profile.Cell.exists_mem (z := (1 : TimeGroup G)) univ_mem
  obtain ⟨c,hc,hcb⟩ := exists_between (div_pos hb hsize)
  refine Profile.eventually_thin.mpr ⟨U,ho.mem_nhds hz,c,hc,fun f hf => ?_⟩
  rw [Profile.thin_one] at hf
  have hl : f ≤ U.layer c := by
    intro y
    by_cases hy : f y = 0
    · exact hy.trans_le ((U.layer c).nonneg _)
    · rw [Profile.Cell.layer_mem' (hf.1 hy) hc.le]
      exact hf.2 y
  apply (Profile.mass_le_mass hl).trans_lt
  rwa [U.mass_layer hc.le, ← lt_div_iff₀' hsize]

lemma exists_thin {P : Profile G → Prop} (hP : ∀ᶠ f in Profile.thin G, P f) :
    ∃ f, 0 < f.mass ∧ P f := by
  obtain ⟨U,t,n,_,_,he,_,hp⟩ := Profile.Cell.exists_repeat_layer hP one_pos zero_le_one
  exact ⟨_,pos_of_mul_pos_right (he.symm ▸ one_pos) (Nat.cast_nonneg n),hp⟩

omit [T2Space G] [SecondCountableTopology G] in
private lemma batch_of_repeated (f : Profile G) (p : Placement G A) {n : ℕ}
    (hp : p.trial = List.replicate n (⟨X,f⟩ : Request G A)) :
    ∃ a : Batch (Profile G) (TimeGroup G), (∀ i, a.p i = f) ∧
      a.sum Profile.mass = n * f.mass ∧
      (k.asymTest s w A X).meet a = p.cut k s w := by
  have hn : p.length = n := by simpa [Placement.trial] using congrArg List.length hp
  let a : Batch (Profile G) (TimeGroup G) :=
    ⟨Fin p.length,fun _ => f,fun i => (p.get i).z⟩
  have he (i : Fin p.length) :
      (k.asymTest s w A X).test (a.p i) (a.z i) = (p.get i).cut k s w := by
    have hi : (p.get i).toRequest ∈ p.trial := List.mem_map_of_mem (p.get_mem i)
    rw [hp] at hi
    rw [Placed.cut, (List.mem_replicate.mp hi).2]
    rfl
  refine ⟨a,fun _ => rfl,by simp [a,Batch.sum,hn], le_antisymm ?_ ?_⟩
  · rw [Placement.le_cut]
    intro _ hj
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hj
    rw [← he]
    exact iInf_le _ i
  · refine le_iInf fun i => ?_
    rw [he]
    exact p.cut_le _ _ _ (p.get_mem _)

namespace Good

variable (hk : k.Good s m)
include hk

omit [T2Space G] [SecondCountableTopology G] in
lemma rk_at_zero (Z : (A.tensor (k.T 0)).Cut) : rk Z = 0 := by
  refine le_antisymm ((rk_mono le_top).trans ?_) (rk_nonneg _)
  rw [Sb.rk_top]
  exact (R.rank_tensor ..).trans_le (by
    change A.rank * (k.T 0).rank ≤ _
    rw [hk.source.rank le_rfl,mul_zero,mul_zero])

variable [UpperAPI] [GermSpecAPI] [CoreAPI]

/-- Repetition trick for constrained capacity.
Choose a budget before seeing test thinness. -/
lemma repeated_mask (hw : 0 ≤ w) (hx : s.Core A X) (g : Profile G)
    {M : ℝ → A.Cut} (hm : A.IsMask M) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), ∀ᶠ f in Profile.thin G, 0 < f.mass → ∀ᶠ n in atTop,
      ∃ a : Batch (Profile G) (TimeGroup G), (∀ i, a.p i = f) ∧ a.sum Profile.mass ≤ B ∧
        rk ((tRight (k.T w).gen).sub (M n) ⊓
            (tLeft A.gen).sub (k.ker w (g.right (tauBack n))) ⊓
            (k.asymTest s w A X).meet a) / k.mult ≤
          A.degree.capacity (M n ⊓ X) (w-g.mass) + ε := by
  rcases hw.eq_or_lt with rfl|hw
  · refine ⟨1,one_pos, .of_forall fun f _ => .of_forall fun n =>
      ⟨⟨Fin 0,fun _ => f,fun _ => 1⟩,fun _ => rfl, ?_, ?_⟩⟩
    · simp [Batch.sum]
    · rw [hk.rk_at_zero (A := A), zero_div]
      exact add_nonneg (Degree.capacity_nonneg ..) hε.le
  have he : 0 < ε/4 := by positivity
  obtain ⟨c,hc⟩ := ((A.degree.tendsto_capacity_penalize_top X (w-g.mass)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ he))).exists
  let B : ℝ := c + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  have hs := Sample.small_err hx.neutral hk.sample hk.sample.action
  have ht : Tendsto (fun f => A.rank * √(B * f.mass)) (Profile.thin G) (𝓝 0) := by
    simpa using ((thin_mass_zero (G := G)).const_mul B).sqrt.const_mul A.rank
  filter_upwards [thin_mass_zero.eventually (ge_mem_nhds one_pos),
    ht.eventually (ge_mem_nhds he),
    (hs.small hx).eventually (ge_mem_nhds (div_pos he hb))] with f hf hr hf' hp
  let N := ⌈(c : ℝ)/f.mass⌉₊
  let b : ℝ≥0 := ⟨N*f.mass,by positivity⟩
  have hcb : c ≤ b := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hbb : (b : ℝ) ≤ B := by
    change (N : ℝ)*_ ≤ _
    calc
      _ ≤ ((c : ℝ)/f.mass+1)*f.mass :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le
      _ ≤ B := by
        rw [add_mul,div_mul_cancel₀ _ hp.ne', one_mul]
        exact add_le_add le_rfl hf
  let q : Trial G A := List.replicate N ⟨X,f⟩
  have hq : q.Splits [(b,X)] := Trial.splits_replicate _ _ _ rfl
  have hwt : q.tilt.weightSum ≤ B := by simpa [hq.weight]
  have herr : q.error (s.err m) ≤ ε/4 :=
    (q.error_le _ (c := ε/4/B) (by
      intro i hi; rw [(List.mem_replicate.mp hi).2]; exact hf')).trans
    ((mul_le_mul_of_nonneg_right hwt (div_pos he hb).le).trans
      (mul_div_cancel₀ _ hb.ne').le)
  have hsqr : A.rank * √q.squares ≤ ε/4 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((q.squares_le (c := f.mass) (by intro i hi; rw [(List.mem_replicate.mp hi).2]; exact le_rfl)).trans
        (mul_le_mul_of_nonneg_right hwt hp.le))) (R.rank_nonneg _)) hr
  filter_upwards [hk.upper_mask hx.neutral hw q (hq.valid (by simp [hx])) g hm he]
    with n ⟨p,hp,h⟩
  obtain ⟨a,ha,ha',he⟩ := batch_of_repeated (k := k) (s := s) (w := w) f p hp
  refine ⟨a,ha,ha'.trans_le hbb,?_⟩
  rw [he]
  refine h.trans ?_
  rw [hq.charges, CutTilt.charges_cons,CutTilt.charges_nil,add_zero]
  change (A.degree.penalize X b).capacity _ _ + _ + _ + _ ≤ _
  change (A.degree.penalize X c).capacity ⊤ (w-g.mass) ≤ _ at hc
  linarith only [hc, herr, hsqr,
    A.degree.capacity_penalize_sub_le X b (M n) (w-g.mass),
    A.degree.capacity_penalize_antitone X ⊤ (w-g.mass) hcb]

lemma repeated (hw : 0 ≤ w) (hx : s.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), ∀ᶠ f in Profile.thin G, 0 < f.mass →
      ∃ a : Batch (Profile G) (TimeGroup G), (∀ i, a.p i = f) ∧ a.sum Profile.mass ≤ B ∧
        rk ((k.asymTest s w A X).meet a) ≤ k.mult * A.degree.capacity X w + ε := by
  obtain ⟨B,hb,h⟩ := hk.repeated_mask hw hx 0 hx.neutral.top_mask (div_pos hε hk.mult_pos)
  refine ⟨B,hb,?_⟩
  filter_upwards [h] with f hf hp
  obtain ⟨_,a,ha,ha',he⟩ := (hf hp).exists
  exact ⟨a,ha,ha',by simpa [hk.ker_zero hw,mul_add,mul_div_cancel₀ _ hk.mult_pos.ne']
    using (div_le_iff₀' hk.mult_pos).mp he⟩

end Good

/-- Error cost per test. -/
def fee (k : KernelSource R G) (s : Sample P G) (m : ℝ) (A : R.Bundle) (X : A.Cut)
    (f : Profile G) : ℝ :=
  k.mult * f.mass * s.err m ⟨X,f⟩

namespace Good

variable [GermSpecAPI] [CoreAPI] (hk : k.Good s m)
include hk

lemma small_fee (hx : s.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, k.fee s m A X f ≤ k.mult * f.mass * ε := by
  have hs := Sample.small_err hx.neutral hk.sample hk.sample.action
  filter_upwards [(hs.small hx).eventually (ge_mem_nhds hε)] with f hf
  exact mul_le_mul_of_nonneg_left hf (mul_nonneg hk.mult_pos.le f.mass_nonneg)

lemma small_sum_fee (hx : s.Core A X) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, ∀ a : Batch (Profile G) (TimeGroup G), (∀ i, a.p i = f) →
      a.sum Profile.mass ≤ B → a.sum (k.fee s m A X) ≤ ε := by
  have hp := mul_pos hk.mult_pos hB
  filter_upwards [hk.small_fee hx (div_pos hε hp)] with f hf a ha hb
  calc
    _ ≤ ∑ i, k.mult * (a.p i).mass * (ε / (k.mult * B)) :=
      Finset.sum_le_sum fun i _ => by rw [ha]; exact hf
    _ ≤ ε := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.mult_pos.le)
        (div_pos hε hp).le).trans (mul_div_cancel₀ _ hp.ne').le

end Good

end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
