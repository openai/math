module

import OAI.NumberTheory.Langlands.BlochKato.Test.LotteryTest
public import OAI.NumberTheory.Langlands.BlochKato.Log
public import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-!
# Reading plan objectives by tests

All integrals and prime sums defining an engine's ordinary thermal
contribution are well-defined on valid scripts. For core engines we get
exact evaluation as a finite list of site contributions via a chart.
Applying this to a plan gives precisely the test list with lottery weights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN _root_.MeasureTheory TimeGroup

variable {A : Lab finiteKit}

namespace Eye.Basic

variable {X : Geo finiteKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {e : Eye X Ω}

lemma abs_le (h : e.Basic μ) (x : State X A) : ∀ᵐ z ∂μ, ∀ t : Tone A, t.Good →
    |e.J x t z| ≤ dist x 0 * dist (t.state X) 0 := by
  simpa only [h.zero_left, sub_zero] using h.lip x 0

lemma integrable (h : e.Basic μ) (x : State X A) {t : Ω → Tone A} {a b : Ω → ℝ}
    (ht : AEMeasurable t μ) (ha : AEMeasurable a μ) (hi : Integrable b μ)
    (hg : ∀ᵐ z ∂μ, (t z).Good ∧ ∃ d, (∀ i j, |t z i j| ≤ d) ∧ |a z| * d ≤ b z) :
    Integrable (fun z => a z * e.J x (t z) z) μ := by
  let r := Real.sqrt (rate X A)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  refine (hi.const_mul (dist x 0 * r)).mono' (ha.mul (h.meas x _ ht)).aestronglyMeasurable ?_
  filter_upwards [h.abs_le x, hg] with z hx hz
  rw [Real.norm_eq_abs, abs_mul]
  obtain ⟨htz,d,hd,hb⟩ := hz
  calc |a z| * |e.J x (t z) z|
      ≤ |a z| * (dist x 0 * (d * r)) := mul_le_mul_of_nonneg_left
        ((hx _ htz).trans (mul_le_mul_of_nonneg_left (Tone.dist_state_zero_le _ hd) dist_nonneg))
        (abs_nonneg _)
    _ = dist x 0 * r * (|a z| * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg dist_nonneg hr)

end Eye.Basic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

namespace Engine

open Analysis.Langlands

variable {E : Engine B} {s : Script B.D A} {p : Nat.Primes}

lemma rel_integrable (h : E.rel.Basic (kappa G)) (hs : s.Valid) (x) (i : Bool) :
    Integrable (fun z => (if i then Age.u z else 1) * E.Jrel s x z) (kappa G) := by
  let a (z : TimeGroup G) := if i then Age.u z else (1:ℝ)
  have ha : Measurable a := by
    cases i
    · exact measurable_const
    · exact Age.continuous_u.measurable
  have hz z : 0 < a z := by cases i; exact zero_lt_one; exact Age.u_pos z
  have hi : Integrable (fun z => a z * B.age s.peak z) (kappa G) := by
    cases i
    · simpa [a] using (B.age s.peak).integrable
    · exact Age.integrable_u _
  refine h.integrable x s.measurable_rel.aemeasurable ha.aemeasurable hi ?_
  exact Filter.Eventually.of_forall fun z =>
    ⟨hs.rel_good _, _, s.abs_see_le_peak (B.readRel z), by rw [abs_of_pos (hz z)]; exact le_rfl⟩

lemma axis_integrable {i} (h : (E.axis i p).Basic (phaseMeasure G p)) (hs : s.Valid) (x) :
    Integrable (E.Jaxis i s x p) (phaseMeasure G p) := by
  have hi : Integrable (B.depth p (B.side i s.peak)) (phaseMeasure G p) :=
    Mask.integrable _ (B.m_le p)
  have := h.integrable x (s.measurable_axis i p).aemeasurable
    (a := fun _ => 1) aemeasurable_const hi (.of_forall fun z =>
      ⟨hs.axis_good .., _, s.abs_see_le_peak (B.readAxis i p z), by
        rw [abs_one, one_mul]; exact le_rfl⟩)
  simp only [one_mul] at this
  exact this

lemma Jaxis_of_notMem {i} (h : (E.axis i p).Basic (phaseMeasure G p))
    (hp : p ∉ s.primes i) (x) : E.Jaxis i s x p = 0 := by
  ext z; simp [Jaxis, s.axis_of_notMem i hp, h.zero_right]

lemma value_sum {i} (h : ∀ p, (E.axis i p).Basic (phaseMeasure G p)) {ps : Finset Nat.Primes}
    (hp : s.primes i ⊆ ps) (x) :
    E.value i s x =
      (∫ z, (if i then Age.u z else 1) * E.Jrel s x z ∂kappa G) +
      ∑ p ∈ ps, ∫ z, E.Jaxis i s x p z ∂phaseMeasure G p := by
  rw [value, finsum_eq_finsetSum_of_support_subset]
  intro p ne; by_contra hn
  exact ne (by simp [Jaxis_of_notMem (h p) (show p ∉ s.primes i from fun hp' => hn (hp hp'))])

namespace CoreLaw

variable {ι : Type} [Fintype ι] {d : ι → B.D} {t : ι → Tone A}

/-- Exact reading as a test. -/
lemma chart (h : E.CoreLaw) (ht : Script.Good d t) (i) (x) :
    E.value i (Script.chart d t) x = (E.test i d).value (E.refs i d t) x := by
  classical
  let s (k : ι) := Script.single (d k) (t k)
  have hs (k) : (s k).Valid := .single (ht.slot k) (ht.tone k)
  let quant := Script.chart d t
  let ps := quant.primes i ∪ Finset.univ.biUnion (fun k => (s k).primes i)
  have p₀ : quant.primes i ⊆ ps := Finset.subset_union_left
  have p₁ k : (s k).primes i ⊆ ps := fun _ hp =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩)
  have re z : E.Jrel quant x z = ∑ k, E.Jrel (s k) x z :=
    ht.see_map (B.readRel z) (fun t => E.rel.J x t z) (h.rel.zero_right ..)
  have ax p z : E.Jaxis i quant x p z = ∑ k, E.Jaxis i (s k) x p z :=
    ht.see_map (B.readAxis i p z) (fun t => (E.axis i p).J x t z)
      ((h.axis i p).zero_right ..)
  trans ∑ k, E.value i (s k) x
  · change E.value i quant x = _
    simp_rw [value_sum (h.axis i) p₀, value_sum (h.axis i) (p₁ _), Finset.sum_add_distrib]
    congr 1
    · rw [← integral_finsetSum _ (fun k _ => rel_integrable h.rel (hs k) x i)]
      simp only [re, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← integral_finsetSum _ (fun k _ => axis_integrable (h.axis i p) (hs k) x)]
      simp only [ax]
  · change _ = ∑ k, B.D.deg (d k) i * E.J i (d k) x ((t k).state _)
    exact Finset.sum_congr rfl fun k _ => h.single i (ht.slot k) (ht.tone k) x

lemma value_zero (h : E.CoreLaw) (i) (x : State E.X A) :
    E.value i 0 x = 0 := by
  rw [← Script.Chart.nil_script]
  exact (h.chart Script.Chart.nil_good i x).trans
    (show (∑ _ : Empty, _) = _ from by simp)

lemma presents (h : E.CoreLaw) {C : Script.Chart B A} (hc : C.Presents s) (i) (x) :
    E.value i s x = (E.test i C.d).value (E.refs i C.d C.t) x :=
  hc.2 ▸ h.chart hc.1 i x

variable {P : Plan E.remote A}

lemma ordinary (h : E.CoreLaw) (L : P.Log) (hl : L.Good) (i) (x) :
    E.ordinary P i x = (L.near E i).value (L.heat E i) x := by
  unfold Engine.ordinary Plan.Log.near Plan.Log.heat
  rw [Test.concat_value, Test.extract_value, h.presents hl.rel]
  congr 1
  exact Lottery.avg_congr _ fun k => h.presents (hl.axis i k) _ _

lemma extra (h : E.CoreLaw) (L : P.Log) (hl : L.Good) (i) (x) :
    E.extra P i x = (L.test E i).value (L.refs E i) x := by
  unfold Engine.extra Plan.Log.test Plan.Log.refs
  rw [h.ordinary L hl, Test.concat_value]; rfl

lemma objective (h : E.CoreLaw) (L : P.Log) (hl : L.Good) (i) :
    (E.obj P).side i = (E.free.side i).aug (L.test E i) (L.refs E i) := by
  have : (E.obj P).side i = ((E.free.side i) A).perturb (E.extra P i) := by cases i <;> rfl
  rw [this, funext (h.extra L hl i)]
  rfl

end CoreLaw
end Engine
end OAI.NumberTheory.Langlands.BlochKato
