module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalLaw
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.Analysis.Langlands.Order
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reduction of evaluated comparison to ordinary torsion comparison

Uses Hahn–Banach to reduce to one comparison and a slope indicator sequence.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open Analysis.Langlands

open Law

variable {R : Arith} (v : R.Place)

/-- Testing with all torsion probes suffices to order all evaluated lengths. -/
def ProbeOrder : Prop :=
  ∀ ⦃X Y⦄, (∀ T : R.Tors,
    Langlands.len R.Tors (R.torsAction T (v.forget X)) ≤
      Langlands.len R.Tors (R.torsAction T (v.forget Y))) →
    ∀ e : v.Eval, e.length X ≤ e.length Y

def probe (T : R.Tors) : AF v.Tors R.Tors :=
  v.forget.seq (R.torsAction.left T)

theorem rightExact_probe (T : R.Tors) : (v.probe T).RightExact :=
  v.torsSub.incl_exact.rightExact.seq (R.good_torsAction.rightExact_left _)

def bill (T : R.Tors) (X) := Langlands.len R.Tors (v.probe T X)


variable [AllLengths R.N] in
theorem bill_scale (T : R.Tors) {r : ℝ} (hr : 0 ≤ r) :
    ∃ U, v.bill U = r • v.bill T := by
  obtain ⟨a, ha⟩ := AllLengths.exists_len (C := R.N) _ hr
  refine ⟨R.torsAction T (R.nObj a), ?_⟩
  funext X
  have e : IsoA (v.probe (R.torsAction T (R.nObj a)) X)
      (R.torsAction (v.probe T X) (R.nObj a)) :=
    (R.torsAction.assoc ..).trans (((R.torsAction.left T).iso (tBraid ..)).trans
      (R.torsAction.assoc ..).symm)
  rw [Pi.smul_apply, bill, bill, (Langlands.len _).iso e, R.len_torsAction,
    show R.rk (R.nObj a) = r from (R.rank_iso (R.ofN a).iso).trans ha, smul_eq_mul, mul_comm]

variable [AllLengths R.N] in
theorem mem_closure_bill (h : v.ProbeOrder) (l : Length v.Tors ℝ) (hl : v.EvalPositive l) :
    (fun X => l X) ∈ closure (Set.range v.bill) := by
  refine mem_closure_of_order ?_ ?_ ?_ ?_ ?_ ?_
    (fun X Y hy => hl (h (fun T => hy _ ⟨T,rfl⟩)))
  · rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ r s hr hs _
    obtain ⟨S',hS⟩ := v.bill_scale S hr
    obtain ⟨T',hT⟩ := v.bill_scale T hs
    rw [← hS, ← hT]
    refine ⟨bip S' T', funext fun X => ?_⟩
    exact ((Langlands.len _).iso ((R.torsAction.right (v.forget X)).bipIso S' T')).trans
      ((Langlands.len _).bip ..)
  · simpa using v.bill_scale 0 (le_refl 0)
  · rintro _ ⟨T,rfl⟩ X
    exact (Langlands.len _).nonneg _
  · rintro _ ⟨T,rfl⟩ r hr
    exact v.bill_scale T hr
  · refine ⟨0, ?_⟩
    rintro _ (rfl | ⟨T,rfl⟩)
    · exact l.zero
    · exact (Langlands.len _).isZero ((v.probe T).map_isZero (.zero _))
  · intro X Y
    refine ⟨bip X Y, ?_⟩
    rintro _ (rfl | ⟨T,rfl⟩)
    · exact l.bip ..
    · exact ((Langlands.len _).iso ((v.probe T).bipIso X Y)).trans ((Langlands.len _).bip ..)

variable [NeutralTensor R]

/-- Convert would-be object length to a linear assignment of ranks by cokernels. -/
def reactor (l : v.Tors → ℝ) : TLaw v.Tors R.N :=
  internal v.nTors (fun {_ Y} f => l Y - l f.range.quot)

theorem reactor_length (l : Length v.Tors ℝ) :
    v.reactor l = internal v.nTors l.rk := by
  funext t
  simp only [reactor, internal]
  rw [l.add (t.pair v.nTors).range.short, add_sub_cancel_right]
  rfl

theorem reactor_bill (T : R.Tors) :
    v.reactor (v.bill T) =
      (R.torsAction.restrict R.nObjT).law.pull (v.probe T) := by
  have he : (R.torsAction.restrict R.nObjT).law.pull (v.probe T) =
      observeBi (v.nTors.post (v.probe T)) :=
    observeBi_iso (H := R.torsAction.pre (v.probe T) R.nObj)
      (K := v.nTors.post (v.probe T)) ⟨fun X a => R.torsAction.assoc T (v.forget X) (R.nObj a),
      fun f g => R.torsAction.assoc_nat (aid T) (v.forget.map f) (R.nObj.map g)⟩
  rw [he]
  funext t
  simp only [reactor, bill, internal, observeBi, Test.pair]
  rw [← Fmt.map_pair]
  generalize Fmt.pair v.nTors.toBiAF t.left t.right = f
  obtain ⟨e, ep⟩ := v.rightExact_probe T f.exact_range f.range.proj_epic
  rw [sub_eq_iff_eq_add, ← (Langlands.len _).rk_epic ep]
  exact ((Langlands.len _).rk_add e).symm

variable [AllLengths R.N] in
theorem realizable_eval (h : v.ProbeOrder)
    (hr : (R.torsAction.restrict R.nObjT).IsRealizable)
    (l : Length v.Tors ℝ) (hl : v.EvalPositive l) :
    Realizable (internal v.nTors l.rk) := by
  have hc : Continuous v.reactor := continuous_pi (fun _ =>
    (continuous_apply _).sub (continuous_apply _))
  rw [← v.reactor_length]
  refine closure_minimal ?_ (isClosed_realizable.preimage hc)
    (v.mem_closure_bill h l hl)
  rintro _ ⟨T,rfl⟩
  change Realizable (v.reactor _)
  rw [reactor_bill]
  exact Realizable.pull hr _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open Law Filter Topology MeasureTheory

variable {R : Arith} (v : R.Place)

/-- Approximate characteristic functions of strict comparisons by slope probes. -/
def EvalGate : Prop :=
  ∀ X Y : v.Tors, ∃ (T : ℕ → R.Tors) (a : ℕ → ℝ),
    (∀ i, 0 ≤ a i) ∧
    (∀ e : v.Eval, ∀ i, a i * e.slope (R.forgetTors (T i)) 0 ≤ 1) ∧
    ∀ (e : v.Eval) (t) (_ : 0 ≤ t), Tendsto (fun i => a i * e.slope (R.forgetTors (T i)) t)
      atTop (𝓝 (if e.length Y < e.length X then 1 else 0))

variable [SlopeTensor R]

theorem probeOrder (h : v.EvalGate) : v.ProbeOrder := by
  intro X Y hXY
  obtain ⟨T, a, ha, h1, ht⟩ := h X Y
  let f (Z : R.C) (i : ℕ) (e : v.Eval) :=
    a i * e.len (R.forgetTors (T i) ⊗ₒ Z)
  have hf {Z} (hz : v.IsLocal Z) i (e : v.Eval) : 0 ≤ f Z i e ∧ f Z i e ≤ e.len Z := by
    refine ⟨mul_nonneg (ha i) (e.len_nonneg _),
      (mul_le_mul_of_nonneg_left (e.len_le_slope_mul _ hz) (ha i)).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (e.len_nonneg _) (h1 e i)
  have hp {Z} (hz : v.IsLocal Z) (e : v.Eval) :
      Tendsto (fun i => f Z i e) atTop
        (𝓝 ((if e.length Y < e.length X then 1 else 0) * e.len Z)) := by
    obtain ⟨t, htz⟩ := hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((ht e t htz.1).mul_const _) ((ht e 0 le_rfl).mul_const _) ?_ ?_
    · intro i
      simp only [f, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (ha i)
      rw [← e.trace_eq_len htz, ← e.trace_eq_len (htz.tensor_left _)]
      exact e.slope_mul_trace_le ..
    · intro i
      simp only [f, mul_assoc]
      exact mul_le_mul_of_nonneg_left (e.len_le_slope_mul _ htz.isLocal) (ha i)
  let g (e : v.Eval) := max (e.len (v.forget X) - e.len (v.forget Y)) 0
  have hgc : Continuous g :=
    ((Eval.continuous_len _ _).sub (Eval.continuous_len _ _)).max continuous_const
  have hx := v.forget_local X
  have hy := v.forget_local Y
  have hi Z i : Integrable (f Z i) v.law :=
    (v.integrable_len _).const_mul _
  have hL : Tendsto (fun i => ∫ e, f (v.forget X) i e - f (v.forget Y) i e ∂v.law)
      atTop (𝓝 (∫ e, g e ∂v.law)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun i => ((hi _ i).sub (hi _ i)).aestronglyMeasurable)
      ((v.integrable_len (v.forget X)).add (v.integrable_len (v.forget Y))) ?_ ?_
    · intro i
      refine Eventually.of_forall fun e => ?_
      obtain ⟨h1,h2⟩ := hf hx i e
      obtain ⟨h3,h4⟩ := hf hy i e
      rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [h1, h2, h3, h4]
    · refine Eventually.of_forall fun e => ?_
      convert (hp hx e).sub (hp hy e) using 2
      unfold g
      rw [Eval.length_forget, Eval.length_forget]
      split
      · rw [max_eq_left (by linarith), one_mul, one_mul]
      · rw [max_eq_right (by linarith), zero_mul, zero_mul, sub_self]
  have hle : (∫ e, g e ∂v.law) ≤ 0 := by
    refine le_of_tendsto hL (Eventually.of_forall fun i => ?_)
    rw [integral_sub (hi ..) (hi ..), sub_nonpos]
    simp only [f, integral_const_mul]
    rw [v.integral_len (hx.tensor_left _), v.integral_len (hy.tensor_left _)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hXY (T i)) v.weight_pos.le) (ha i)
  intro e
  by_contra! hn
  have : 0 < g e := lt_max_of_lt_left (sub_pos.mpr hn)
  exact hle.not_gt (hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => le_max_right ..) this.ne')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
