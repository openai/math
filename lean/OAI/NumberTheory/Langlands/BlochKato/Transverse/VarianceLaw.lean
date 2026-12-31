module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shadow.Expense
import OAI.Probability.Langlands.CallPair
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Reconstructing the displacement law (center first). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


open Set

private lemma convex_mid {c : ℝ → ℝ} (hc : Continuous c)
    (mid : ∀ x y, 2*c ((x+y)/2) ≤ c x + c y) :
    ConvexOn ℝ univ c := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain rfl : b = 1-a := by linarith
  let edge (t : ℝ) := t*x+(1-t)*y
  let D t := c (edge t)-(t*c x+(1-t)*c y)
  have hD : Continuous D := by unfold D edge; fun_prop
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hD.continuousOn
  suffices D t ≤ 0 from sub_nonpos.mp ((hmax (show a ∈ Icc 0 1 from ⟨ha,by linarith⟩)).trans this)
  obtain ⟨u,v⟩ := ht
  rcases le_total (2*t) 1 with h|h
  · have low : D (2*t) ≤ D t := hmax (show 2*t ∈ Icc 0 1 from ⟨by linarith,h⟩)
    have m := mid (edge (2*t)) y
    rw [show (edge (2*t) + y)/2 = edge t by unfold edge; ring] at m
    unfold D at *
    linarith only [low,m]
  · have high : D (2*t-1) ≤ D t := hmax (show 2*t-1 ∈ Icc 0 1 from ⟨by linarith,by linarith⟩)
    have m := mid (edge (2*t-1)) x
    rw [show (edge (2*t-1) + x)/2 = edge t by unfold edge; ring] at m
    unfold D at *
    linarith only [high,m]

private lemma displacement {r e : ℝ} (hr : 0 < r) (c v : ℝ → ℝ)
    (hc : Continuous c) (mid : ∀ x y, 2*c ((x+y)/2) ≤ c x + c y)
    (low : ∀ a, max 0 (r*a+e) ≤ c a)
    (ex : ∀ a, v a = c a - max 0 (r*a+e)) (hv : Integrable v) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = r ∧ MemLp (fun d => d) 2 μ ∧
      (∀ a, c a = ∫ d, max 0 (d+a) ∂μ) ∧ (∫ d, d ∂μ) = e ∧
      (∫ d, (d-e/r)^2 ∂μ) = 2 * ∫ a, v a := by
  let z := e/r
  have rz : r*z = e := mul_div_cancel₀ e hr.ne'
  have zero (t) : r*(t+-z)+e = r*t := by linarith only [rz]
  let f t := c (-t + -z)
  let g t := c (t + -z) - r*t
  have cf : ConvexOn ℝ univ f := by
    refine convex_mid (by unfold f; fun_prop) fun x y => ?_
    unfold f
    rw [show -((x+y)/2)+-z = ((-x + -z) + (-y + -z))/2 by ring]
    exact mid _ _
  have cg : ConvexOn ℝ univ g := by
    refine convex_mid (by unfold g; fun_prop) fun x y => ?_
    unfold g
    rw [show (x+y)/2+-z = ((x + -z)+(y + -z))/2 by ring]
    linarith only [mid (x + -z) (y + -z)]
  let w t := v (t + -z)
  have hw : Integrable w := hv.comp_add_right _
  have F : EqOn (fun t => w (-t)) f (Ioi 0) := by
    intro t ht
    dsimp only [w,f]
    rw [ex, zero, mul_neg,
      max_eq_left (neg_nonpos.mpr (mul_pos hr (mem_Ioi.mp ht)).le), sub_zero]
  have G : EqOn w g (Ioi 0) := by
    intro t ht
    unfold w g
    rw [ex, zero, max_eq_right (mul_pos hr (mem_Ioi.mp ht)).le]
  obtain ⟨μ,_,mass,mem,mean,left,right⟩ := exists_callPayoff_pair (d := 0) (m := r)
    cf cg (fun t => (le_max_left ..).trans (low _))
    (fun t => sub_nonneg.mpr ((zero t).symm.le.trans ((le_max_right ..).trans (low _))))
    (hw.comp_neg.integrableOn.congr_fun F measurableSet_Ioi)
    (hw.integrableOn.congr_fun G measurableSet_Ioi) (by intro; unfold f g; ring)
  have sum : (∫ d, d^2 ∂μ) = 2 * ∫ a, v a := by
    have cut := integral_add_compl (s := Iic 0) measurableSet_Iic hw
    rw [compl_Iic] at cut
    rw [integral_sq_eq_callPayoff mem,left,right,setIntegral_congr_fun measurableSet_Ioi F.symm,
      setIntegral_congr_fun measurableSet_Ioi G.symm, integral_comp_neg_Ioi,neg_zero,cut]
    rw [show (∫ a, w a) = _ from integral_add_right_eq_self v (-z)]
  have m := (measurable_add_const z).aemeasurable (μ := μ)
  refine ⟨μ.map (· + z), inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simp [measureReal_def, Measure.map_apply_of_aemeasurable m] at mass ⊢
    exact mass
  · exact (memLp_map_measure_iff (by fun_prop) m).mpr (mem.add (memLp_const _))
  · intro a
    rw [integral_map m (by fun_prop), show c a = f (-(z+a)) by simp [f,add_comm], ← left]
    simp only [callPayoff, sub_neg_eq_add, add_assoc, max_comm]
  · have i : Integrable (fun d => d) μ := mem.integrable (by norm_num)
    rw [integral_map m (by fun_prop), integral_add i (integrable_const z), mean, zero_add,
      integral_const, mass, smul_eq_mul, rz]
  · rw [integral_map m (by fun_prop)]
    simp [z,sum]

private lemma Berth.mid {g : Gap F} {p : Nat.Primes} {x} {Y} {s r e}
    (h : Berth g p x Y s r e) (a b) :
    2*buoy g p x Y s ((a+b)/2) ≤ buoy g p x Y s a + buoy g p x Y s b := by
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm a, add_comm (buoy _ _ _ _ _ a)]; exact this _ _ (le_of_not_ge hab)
  have step := h.increment_mono (show a ≤ (a+b)/2 by linarith)
    (show 0 ≤ (b-a)/2 by linarith)
  rw [show (a+b)/2+(b-a)/2 = b by ring, show a+(b-a)/2 = (a+b)/2 by ring] at step
  linarith

variable [F.Sound] [AxisAPI] [BasicAPI]

lemma Shadow.Clean.award {o : Shadow F} {C : FlagChain F.Generic n} (c : o.Clean C) :
    o.Award C (o.tally C) := by
  refine ⟨fun m Y total P twice pos h => ⟨fun s => ?_,c.energy pos h⟩,
    fun _ _ pos => still_paid c.film pos⟩
  have b := c.berth (h.valid s) s.pos
  have tail := c.integrable_excess pos h s
  exact ⟨c.read (h.valid s) s.pos,fun i => (b i).call,tail,
    fun i => displacement (c.positive i) _ (o.excess s.val (Y s) C i)
      (b i).call_cont (b i).mid (b i).floor (fun _ => rfl) (tail i)⟩

/-- **Variance energy theorem, trajectory variant** (pointwise). -/
theorem awards [RRAPI] {R : Radar F} (jet : R.JetLaws) {M : F.Model} (hm : M.Admissible) :
    Awards R M := by
  intro n C hc p hp
  filter_upwards [Shadow.clean_ae jet hm hc hp] with z c
  rw [Radar.defect_ding]
  exact c.award
