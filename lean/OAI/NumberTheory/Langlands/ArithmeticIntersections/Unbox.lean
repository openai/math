module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.ProjectKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Sb.GradeCyl

/-! Recovering a rational core cut from sections via a single box
and a radix pull. Corollary of `KernelSource.Good.ProjectKernel`. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac
open Arith Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

lemma box_thin {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    ∃ᶠ f in Profile.thin G, 0 < f.mass ∧ f.mass ≤ w ∧
      ∃ (i : Box L) (s : Set G) (ms : MeasurableSet s), i.mass < w ∧ i.bar ms = f := by
  intro e
  obtain ⟨U,hU,c,hc,k⟩ := Profile.eventually_thin.mp e
  obtain ⟨J,hJ,V,hV,h⟩ := mem_nhds_prod_iff.mp hU
  change J ∈ 𝓝 (0 : ℝ) at hJ
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (mem_nhdsWithin_of_mem_nhds hJ)
  let s := interior V
  have ms : MeasurableSet s := isOpen_interior.measurableSet
  let I : FBand L := ⟨0,min b L, lt_min hb hL, by simp⟩
  obtain ⟨a,pa,k'⟩ := exists_between (lt_min hc (div_pos hw I.len_pos))
  obtain ⟨ac,aw⟩ := lt_min_iff.mp k'
  let i : Box L := ⟨I,a,pa⟩
  have narrow : i.mass < w := (lt_div_iff₀ I.len_pos).mp aw
  refine k (i.bar ms) (Profile.thin_one.mpr ⟨?_,?_⟩)
    ⟨?_,?_,i,s,ms,narrow,rfl⟩
  · intro x hx
    obtain ⟨⟨l,u⟩,v⟩ := (i.bar_pos_iff ms).mp (((i.bar ms).nonneg x).lt_of_ne' hx)
    exact h ⟨hb' ⟨l,u.trans (min_le_left ..)⟩,interior_subset v⟩
  · intro x
    by_cases hx : 0 < i.bar ms x
    · rw [i.bar_mem ms ((i.bar_pos_iff ms).mp hx)]
      exact ac.le
    exact (not_lt.mp hx).trans hc.le
  · rw [i.mass_bar]
    refine mul_pos i.mass_pos (ENNReal.toReal_pos ?_ (MeasureTheory.measure_ne_top _ _))
    exact (isOpen_interior.measure_pos _ ⟨1,mem_interior_iff_mem_nhds.mpr hV⟩).ne'
  · rw [i.mass_bar]
    exact (mul_le_of_le_one_right i.mass_pos.le MeasureTheory.measureReal_le_one).trans narrow.le

variable [KernelAPI] [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Ambient R] {P : PrimePlaces R}
  {L : ℝ} {t : Tape P L} {l : t.Label G}
  {s : Sample P G} {m : ℝ} {A : R.Bundle} {X : A.Cut}

/-- The section plus a single box kernel, pulled back by radix from a narrower
tape, reads a cylinder on X to small relative error. -/
theorem KernelSource.Good.unbox (hL : 0 < L) (ht : t.Valid) (hl : l.Valid)
    (hk : l.source.Good s m) (hx : s.Core A X) (hr : A.Rational X)
    {p} (hp : p ∈ t.uses) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, 0 < w ∧
      ∃ (u : ℝ) (i : Box L) (V : Set G) (ms : MeasurableSet V),
        0 < u ∧ u ≤ w ∧ i.mass < w ∧
        0 < (t.T u).rank ∧
        dist ((tRight (t.T u).gen).sub X) ((A.gen ◁ₐ t.radTG p u w).pull
          (l.source.sections s w A X ⊔ (tLeft A.gen).sub (l.kernel w (i.bar ms)))) <
            ε * (t.T u).rank := by
  filter_upwards [hk.project hx hr (half_pos he),eventually_gt_atTop 0] with w h hw
  obtain ⟨f,⟨pos,le,i,V,ms,n,e⟩,k⟩ := ((box_thin hw hL).and_eventually h).exists
  have gap : 0 < (t.T f.mass).rank :=
    (mul_pos hk.source.mult_pos pos).trans_eq (hk.source.rank pos.le).symm
  refine ⟨hw,_,i,V,ms,pos,le,n,gap,?_⟩
  have bot : (t.radTG p f.mass w).pull (l.kernel w f) = ⊥ :=
    (hl.kernel_rad_pull ht hp pos.le le f).trans (hk.toRankLaws.ker_bot pos.le le_rfl)
  have eq : (A.gen ◁ₐ t.radTG p f.mass w).pull (X.boxPlus (l.kernel w f)) =
      (tRight (t.T f.mass).gen).sub X := by
    rw [Sb.boxPlus_pullR,bot]
    simp [Sb.boxPlus]
  rw [e,← eq,dist_comm]
  refine (Mor.dist_pull_le ..).trans_lt (k.trans_lt ?_)
  rw [← hk.source.rank pos.le,mul_comm ε]
  exact mul_lt_mul_of_pos_left (half_lt_self he) gap

end OAI.NumberTheory.Langlands.ArithmeticIntersections
