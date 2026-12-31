module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fair
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Surcharge

/-! Phase measurability via the trajectory limit formulas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


private lemma through {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ → ℝ}
    (c : ∀ᵐ w ∂μ, Continuous (f w))
    (m : ∀ a, AEMeasurable (fun w => f w a) μ) :
    AEMeasurable (fun w => ∫ a, f w a) μ := by
  classical
  let g a w := if Continuous (f w) then f w a else 0
  have cg w : Continuous (fun a => g a w) := by
    by_cases h : Continuous (f w)
    · simp [g,h]
    · simp [g,h]
      exact continuous_const
  have mg a : NullMeasurable (g a) μ :=
    ((m a).congr (c.mono fun _ hw => (ite_eq_left hw).symm)).nullMeasurable
  have ok : NullMeasurable (fun w => ∫ a, g a w) μ := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_left
    exact (measurable_uncurry_of_continuous_of_measurable cg mg).stronglyMeasurable
  exact ok.aemeasurable.congr (c.mono fun w hw => by simp [g,hw])

namespace Basin.Level

variable
    {p : Nat.Primes} {R : Radar F} {M : F.Model} {C : FlagChain F.Generic n}
    {b : Basin F p}

local notation "o" => shadow R M p
local notation "μ" => legMeasure G p

variable (h : b.Level R M) (k : ∀ᵐ z ∂legMeasure G p, (shadow R M p z).Clean C)

private lemma trail {f : PhasePair G p → ℝ → ℝ≥0∞} {s r} {d}
    (mf : ∀ t, AEMeasurable (fun z => f z t) μ)
    (a : ∀ᵐ z ∂μ, Trail s (f z) r (d z)) :
    AEMeasurable d μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop (by intro t; fun_prop)
    (a.mono fun _ hz => hz.limit)

variable [F.Sound] [AxisAPI] [BasicAPI]
include h k
lemma meas_depth (s : b.m.Index) (i) :
    AEMeasurable (fun z => (o z).depth s.val (b.Y z s) (C.cut i)) μ := by
  have t : AEMeasurable (fun z => -(o z).depth s.val (b.Y z s) (C.cut i)) μ := by
    refine trail (s := s.val) (r := rk (C.cut i)) (f := fun z t => R.j p z (M.tip (C.cut i)) (b.Y z s t))
      (fun t => (h.gaps s t).rhs _) ?_
    filter_upwards [k,h.floats] with z c q
    exact c.read (q s) s.pos i
  exact t.neg.congr (Eventually.of_forall fun _ => neg_neg _)

lemma meas_call (s : b.m.Index) (i a) :
    AEMeasurable (fun z => (o z).call s.val (b.Y z s) C i a) μ := by
  refine trail (s := s.val) (r := 0)
    (f := fun z t => R.j p z ((o z).fragmentAt (b.Y z s) C i t)
      (F.triangle p s.val (t+a) ((o z).space C i))) (fun t => (h.gaps s t).lhs
      (M.tip (C.hi i)) (F.rep (C.lo i)) (F.triangle p s.val (t+a) (M.sect (C.lo i) (C.hi i)))) ?_
  filter_upwards [k,h.floats] with z c q
  exact (c.berth (q s) s.pos i).call a

lemma meas_curve (i) : AEStronglyMeasurable (b.curve R M C i) μ := by
  have profile j : AEStronglyMeasurable (fun z => (o z).profile (b.Y z) (C.cut j)) μ :=
    Curve.valueEquiv.symm.continuous_of_finiteDimensional.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun s => h.meas_depth k s j).aestronglyMeasurable
  exact (profile i.succ).sub (profile i.castSucc)

lemma meas_scatter (s : b.m.Index) (i) :
    AEMeasurable (fun z => (o z).variance s.val (b.Y z s) C i) μ := by
  refine aemeasurable_const.mul ?_
  refine through (f := fun z => (o z).excess s.val (b.Y z s) C i) ?_ (fun a => ?_)
  · filter_upwards [k,h.floats] with z c q
    exact (c.excess_properties s.pos (q s) i).1
  · exact (h.meas_call k s i a).sub (aemeasurable_const.max
      (aemeasurable_const.add ((h.meas_depth k s i.succ).sub (h.meas_depth k s i.castSucc))))

lemma meas_spread (s) : AEMeasurable (b.spread R M C s) μ :=
  Finset.aemeasurable_fun_sum Finset.univ fun i _ => h.meas_scatter k s i
