module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Optimization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlopeCode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Kernel theorem results

Conclusions of Paper 1 `transfer:kernel` through `transfer:split` (except
`transfer:filtrations` and `transfer:volume`), for a fixed kernel source,
apart from things specific to tape phase data and persistence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open Arith FiniteTest
open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Ambient R] {P : PrimePlaces R}

structure Motion (s : Sample P G) (A : R.Bundle) : Prop where
  one {X} (hx : s.Core A X) : s.act A 1 X = X
  mul {X} (hx : s.Core A X) (z y : TimeGroup G) :
    s.act A (z * y) X = s.act A y (s.act A z X)
  core {X} (hx : s.Core A X) (z : TimeGroup G) :
    s.Core A (s.act A z X)
  continuous : Continuous (fun p : TimeGroup G × {X | s.Core A X} => s.act A p.1 p.2.val)
  family {X} (hx : s.Core A X) : s.IsCoreFamily A (fun z => s.act A z X)
  isometric {X Y} (hx : s.Core A X) (hy : s.Core A Y) (z : TimeGroup G) :
    dist (s.act A z X) (s.act A z Y) = dist X Y
  iInf {ι : Type} {X : ι → A.Cut} (hA : A.Neutral) (h : ∀ i, s.Core A (X i)) :
    s.Core A (⨅ i, X i) ∧ ∀ z, s.act A z (⨅ i, X i) = ⨅ i, s.act A z (X i)
  iSup {ι : Type} {X : ι → A.Cut} (hA : A.Neutral) (h : ∀ i, s.Core A (X i)) :
    s.Core A (⨆ i, X i) ∧ ∀ z, s.act A z (⨆ i, X i) = ⨆ i, s.act A z (X i)

def Successive (k : KernelSource R G) (s : Sample P G) (m : ℝ) : Prop :=
  ∀ {A : R.Bundle} {w : ℝ}, 0 ≤ w → ∀ {F : Profile G} {M : ℝ},
    LowerSemicontinuous F.toFun → (∀ z, F z ≤ M) → A.Neutral →
    ∀ {ι : Type} [Fintype ι] (U : ι → Profile.Cell G) {t : ι → ℝ}, (∀ i, 0 ≤ t i) →
    ∀ {X Y : ι → ℝ → A.Cut}, (∀ i, A.Cheap (Y i)) →
    ∀ {D : ι → ℝ → ℝ}, (∀ i, Allows s m F (U i) (t i) A (X i) (Y i) (D i)) →
    ∀ {Z : ℝ → (A.tensor (k.T w)).Cut}, (∀ n, (A.tensor (k.T w)).Rational (Z n)) →
    (∀ i n, Z n ≤ (X i n).boxPlus (k.ker w F)) →
    let B := A.tensor (k.T w)
    let S i := k.lowTest w A (Y i) ((U i).layer (t i))
    let J b := (B.d b).toReal + F.moment * rk b
    let cost i n := k.mult * F.moment * ((kappa G).real (U i) * (t i + M)) * D i n
    ∃ W : ℝ → B.Cut, ∃ e : ℝ → ℝ, (∀ n, B.Rational (W n)) ∧
      Tendsto (fun n => dist (Z n ⊓ Finset.univ.inf fun i => S i n) (W n)) atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ n, J (Z n) - (∑ i, cost i n) - e n ≤ J (W n)

/-- Kernel theorem and associated results. -/
structure Results (k : KernelSource R G) (s : Sample P G) (m : ℝ) : Prop where
  /-- So sources satisfying this result pair with one another.
  Also includes contact (`transfer:germ-inclusion`). -/
  good : k.Good s m
  /-- Formula for capacity H as the indicated maximum. -/
  capacity (A : R.Bundle) (X : A.Cut) (v : ℝ) :
    IsGreatest ((fun Y => A.d Y + ↑(v * rk Y)) '' Set.Iic X)
      ↑(A.degree.capacity X v)
  /-- Action; (1). -/
  action : s.Action
  motion (A : R.Bundle) : Motion s A
  /-- Sections; (1) and (2), also rank in `transfer:jets`. -/
  sections : k.SectionLaws s
  /-- Direct sum commutation for (1) and (2). -/
  sum {A B : R.Bundle} {X Y} (hx : s.Core A X) (hy : s.Core B Y) :
    s.Core (A.bip B) (X.prod Y) ∧
    (∀ z, s.act (A.bip B) z (X.prod Y) = (s.act A z X).prod (s.act B z Y)) ∧
    ∀ {w : ℝ}, 0 ≤ w → k.sections s w (A.bip B) (X.prod Y) =
      ((tRight (k.T w).gen).bipIso A.gen B.gen).hom.pull
        ((k.sections s w A X).prod (k.sections s w B Y))
  /-- (3), `transfer:regular`, `transfer:masked`, plus one-coordinate removal. -/
  pair {l : KernelSource R G} (h : l.Good s m) : k.PairLaws l s
  /-- Also `transfer:slope` (first part). -/
  regular : k.RegularLaws
  /-- `transfer:slope` (second part, in ordinary units). -/
  nearCode {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ (A : R.Bundle) (X : A.Cut) (hx : s.Code A X),
      A.rank = 1 ∧ 1 - rk X < ε ∧
      ∫ t, |t+b| ∂hx.rational.subbundle.slope < ε
  /-- `transfer:focus-slopes`. The quotient is named by `residue`
  at late indices. Its measure is in physical units; thus the integral
  is multiplied by the constant multiplier, compared with normalized units. -/
  concentration {ι : Type} {l : Filter ι} {z : TimeGroup G} {F : ι → Profile G}
      {v : ι → ℝ} {w : ℝ} (h : k.Aims l v z F) (hw : 0 < w) (hv : Tendsto v l (𝓝 w)) :
    (∀ᶠ i in l, ∃ hi : (k.T (v i)).Rational (k.ker (v i) (F i)),
      k.residue (v i) (F i) = hi.quotBundle) ∧
    Tendsto (fun i =>
      (∫ t, |t - w * scale z| ∂(k.residue (v i) (F i)).slope) / (F i).mass) l (𝓝 0)
  /-- In the above uses of Bochner integrals. -/
  integrable (A : R.Bundle) (b : ℝ) : Integrable (fun t => |t-b|) A.slope
  /-- `transfer:optimization`. -/
  optimization : s.Optimization
  /-- `transfer:finite`, with the errors even shared between kernel sources. -/
  estimates {A : R.Bundle} (ha : A.Neutral) :
    ∃ e, Small s e ∧ ∀ {l : KernelSource R G}, l.Good s m → Estimates l s A e
  /-- The "value" there is the indicated maximum. -/
  trial (A : R.Bundle) (q : Trial G A) (v : ℝ) :
    IsGreatest (Set.range (fun X => A.d X + ↑(v * rk X - q.tilt.charge X))) ↑(q.value v)
  /-- `transfer:successive`. -/
  successive : k.Successive s m
  /-- `transfer:jets` error, uniform also in kernel source. -/
  jet {A : R.Bundle} {X : A.Cut} (hx : s.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, ∀ {l : KernelSource R G}, l.Good s m → ∀ {w : ℝ}, 0 ≤ w →
      ∀ M z, gap (l.prior s w A X M) ((s.act A z X).boxPlus (l.ker w (M + f.right z)))
        ≤ l.mult * f.mass * ε
  /-- `transfer:jets` degree. -/
  jetDegree {A : R.Bundle} {X : A.Cut} (hx : s.Code A X)
      {v : ℝ} (hv : 0 ≤ v) {M : Profile G} (hM : LowerSemicontinuous M) :
    (A.tensor (k.T v)).height (k.prior s v A X M) =
      ENNReal.ofReal k.mult * ∫⁻ t, k.height (v+t) M ∂hx.rational.subbundle.slope

private lemma max_capacity {A : R.Bundle} (D : Degree A.Cut) (X : A.Cut) (v : ℝ) :
    IsGreatest (D.reward v '' Set.Iic X) ↑(D.capacity X v) := by
  rw [← D.optVal_bot]
  have h := D.topOpt_mem (bot_le (a := X)) v
  refine ⟨⟨_, h.1.2, h.2⟩, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact D.reward_le_optVal ⟨bot_le, hY⟩ v

variable {s : Sample P G}

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
private lemma motion (hs : s.Action) (A : R.Bundle) : Motion s A where
  one h := h.act_one
  mul := hs.act_mul
  core h := h.act_core
  continuous := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    let F (q : TimeGroup G × {X | s.Core A X}) := s.act A q.1 p.2.val
    have hp : s.Core A p.2.val := p.2.property
    have hF : Continuous F := hp.continuous.comp continuous_fst
    refine (hF.tendsto p).congr_dist ?_
    have h (q : TimeGroup G × {X | s.Core A X}) :
        dist (F q) (s.act A q.1 q.2.val) = dist q.2.val p.2.val := by
      rw [dist_comm]
      exact hs.dist_act q.2.property hp _
    simp_rw [h]
    exact tendsto_iff_dist_tendsto_zero.mp (continuous_snd.subtype_val.tendsto p)
  family h := h.family
  isometric := hs.dist_act
  iInf hA h := ⟨hs.core_iInf hA h, hs.act_iInf hA h⟩
  iSup hA h := ⟨hs.core_iSup hA h, hs.act_iSup hA h⟩

variable [T2Space G] [SecondCountableTopology G]

theorem Good.results_of [KernelAPI] [OptimizationAPI] [FiniteTestAPI]
    [FocusSlopeAPI] [JetDegreeAPI] [SuccessiveAPI] [DeviationAPI]
    {m : ℝ} {k : KernelSource R G} (hk : k.Good s m) : k.Results s m where
  good := hk
  capacity A := max_capacity A.degree
  action := hk.sample.action
  motion := motion hk.sample.action
  sections := hk.sectionLaws
  sum {A B X Y} hx hy := by
    have hs := hk.sample.action
    have hl := hk.sectionLaws
    have hn := hx.neutral.bip hy.neutral
    have hf : (A.bip B).Integral A bip.fst := ⟨_, A.map_fst B⟩
    have hg : (A.bip B).Integral B bip.snd := ⟨_, A.map_snd B⟩
    have hu := hs.core_pull hx hn hf
    have hv := hs.core_pull hy hn hg
    refine ⟨hs.core_inf hu hv, fun z => ?_, fun {w} hw => ?_⟩
    · unfold Sb.prod
      rw [hs.act_inf hu hv, hs.act_pull hx hn hf, hs.act_pull hy hn hg]
    · unfold Sb.prod
      rw [hl.sections_inf hw hu hv, hl.sections_pull hw hx hn hf, hl.sections_pull hw hy hn hg,
        Mor.pull_inf, ← Mor.seq_pull, ← Mor.seq_pull, AF.bipIso_hom_fst, AF.bipIso_hom_snd]
      rfl
  pair h := hk.pair h
  regular := hk.regular
  nearCode hb he := by
    obtain ⟨A, X, hx, h, h', -, ht⟩ := hk.slope_code hb he
    rw [DeviationAPI.dAbs_integral] at ht
    simp_rw [sub_neg_eq_add] at ht
    exact ⟨A, X, hx, h, h', ht⟩
  concentration h hw hv := by
    refine ⟨(h.rational hk.toRankLaws hw hv).mono fun i hi => ⟨hi, residue_eq hi⟩, ?_⟩
    simpa only [DeviationAPI.dAbs_integral] using hk.concentration h hw hv
  integrable A b := by
    have h : Integrable id A.slope := A.degree.hn_l1
    exact (h.sub (integrable_const _)).abs
  optimization := hk.optimizerLaws.optimization
  estimates := FiniteTestAPI.estimates hk.sample
  trial A q v := by
    let D := A.degree + q.tilt.charges
    have h := max_capacity D ⊤ v
    rw [Degree.capacity_top, Set.Iic_top, Set.image_univ] at h
    unfold Trial.value
    convert h using 2
    ext X
    unfold D
    rw [Degree.add_charges_reward, Degree.reward, Bundle.degree_apply,
      add_assoc, ← EReal.coe_add, sub_eq_add_neg]
  successive := by
    intro A w hw F M hf hM hA ι _ U t ht X Y hy D hd Z hz hx
    exact hk.successive hw hf hM hA U ht hy hd hz hx
  jet := KernelAPI.jet m
  jetDegree := hk.height_prior

end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
