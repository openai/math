module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalReduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltConsequences
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail
import OAI.Probability.Langlands.ConvolutionPower
import OAI.NumberTheory.Langlands.BTBasic
import OAI.Probability.Langlands.Call

/-!
# Strict gates and evaluated comparison

The displacement law is read by the slope probe on a lattice edge,
by identifying traces with call-price increments.
Using tensor powers with a sublinear offset, detect strict order at evaluations.
This discharges the gate hypothesis in `EvalReduction`.
-/

@[expose] public section

noncomputable section

open OAI.Probability.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

open _root_.MeasureTheory

variable {R : Arith} {v : R.Place} (e : v.Eval) {A : R.Bundle} {x y : v.Lat A}
variable {X : R.C}

theorem trace_edge_tail [TraceKit R] (h : x.Edge y X) {t : ℝ} (ht : 0 ≤ t) :
    e.trace X t = e.value y - e.value (x ⊔ BT.shift y (-t)) := by
  apply le_antisymm
  · let q := v.cutTail t X
    obtain ⟨z,h₁,h₂⟩ := h.refine
      ⟨q.ker.incl_monic,q.exact_ker,v.cutTail_epic t X⟩
    have k := (h₂.killed_iff ht).mp (v.killed_tail ht X)
    exact ((e.value_sub h₂).symm.trans_le (sub_le_sub_left
      (e.value_mono (sup_le h₁.le k)) _))
  · obtain ⟨U,_,hc⟩ := h.split le_sup_left (sup_le h.le (shift_le y (neg_nonpos.mpr ht)))
    have k := (hc.killed_iff ht).mpr le_sup_right
    rw [e.value_sub hc, ← e.trace_eq_len k]
    exact e.trace_le_of_epic U.proj_epic t

theorem trace_edge [TraceKit R] (h : x.Edge y X) {t : ℝ} (ht : 0 ≤ t) :
    e.trace X t = e.value (BT.shift x t ⊓ y) - e.value x := by
  have hm := e.value_modular x (BT.shift y (-t))
  have hs := e.value_shift (x ⊓ BT.shift y (-t)) t
  rw [shift_inf, shift_shift, neg_add_cancel, shift_zero] at hs
  rw [e.trace_edge_tail h ht]
  linarith only [hm, hs, e.value_shift y (-t)]

/-- Width slope on the positive edge at offset `s` equals the strict tail
of the displacement law. -/
theorem slope_edge_strike [SlopeKit R] {s : ℝ} (h : (BT.shift x s ⊓ y).Edge y X)
    {t : ℝ} (ht : 0 ≤ t) :
    e.slope X t = (e.disp x y).real (Set.Ioi (s+t)) := by
  let f (u : ℝ) := callPayoff (e.disp x y) s - callPayoff (e.disp x y) (s+u)
  have hf (u) (hu : 0 ≤ u) : e.trace X u = f u := by
    unfold f
    rw [e.trace_edge h hu, shift_inf, shift_shift, inf_assoc,
      inf_of_le_right (le_shift y hu), e.call_disp, e.call_disp]
    ring
  have hd : HasDerivWithinAt f ((e.disp x y).real (Set.Ioi (s+t))) (Set.Ioi t) t := by
    have hd := HasDerivWithinAt.comp t
      ((callSecants_callPayoff (e.integrable_disp x y)).right (s+t))
      (((hasDerivAt_id' t).const_add s).hasDerivWithinAt (s := Set.Ioi t))
      (fun _ hu => add_lt_add_right hu s)
    simpa using! hd.const_sub (callPayoff (e.disp x y) s)
  exact (uniqueDiffWithinAt_Ioi t).eq_deriv _ (e.hasDeriv_trace X ht)
    (hd.congr (fun u hu => hf u (ht.trans (le_of_lt hu))) (hf _ ht))

theorem slope_edge [SlopeKit R] (h : x.Edge y X) {t : ℝ} (ht : 0 ≤ t) :
    e.slope X t = (e.disp x y).real (Set.Ioi t) := by
  simpa using e.slope_edge_strike
    (show (BT.shift x 0 ⊓ y).Edge y X from by simpa [h.le]) ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open _root_.MeasureTheory Filter Topology

variable {R : Arith} (v : R.Place)

private theorem gap_pair (X Y : v.Tors) :
    ∃ (A : R.Bundle) (x y : v.Lat A), 0 < A.rank ∧
      ∀ e : v.Eval, e.value y - e.value x = e.length X - e.length Y := by
  obtain ⟨A,x,hA,hx⟩ := (v.forget_local X).exists_edge
  obtain ⟨B,y,hB,hy⟩ := (v.forget_local Y).exists_edge
  refine ⟨_, x.bip 0, Lat.bip 0 y, ?_, fun e => ?_⟩
  · change 0 < R.rank (bip A.gen B.gen)
    rw [R.rank_bip]
    exact add_pos hA hB
  · rw [e.value_bip,e.value_bip]
    change _ = e.len (v.forget X) - e.len (v.forget Y)
    rw [← e.value_sub hx, ← e.value_sub hy]; ring

-- use four-tensors iterated.
variable [EvalSimplex]

private theorem power_pair (m σ : v.Eval → ℝ) {A : R.Bundle} {x y : v.Lat A}
    (hA : 0 < A.rank) (h : ∀ e : v.Eval, Moments (e.disp x y) (m e) (σ e)) (n : ℕ) :
    ∃ (B : R.Bundle) (a b : v.Lat B), 0 < B.rank ∧
      ∀ e : v.Eval, Moments (e.disp a b) (4^n * m e) (4^n * σ e) := by
  induction n with
  | zero =>
    exact ⟨A,x,y,hA,by simpa using h⟩
  | succ n ih =>
    obtain ⟨B,a,b,hB,hb⟩ := ih
    refine ⟨_, (a.tensor a).tensor (a.tensor a), (b.tensor b).tensor (b.tensor b),
      ?_, fun e => ?_⟩
    · change 0 < R.rank ((B.gen ⊗ₒ B.gen) ⊗ₒ (B.gen ⊗ₒ B.gen))
      rw [R.rank_tensor,R.rank_tensor]
      exact mul_pos (mul_pos hB hB) (mul_pos hB hB)
    · have hs : Moments (e.disp (a.tensor a) (b.tensor b))
          (4^n * m e + 4^n * m e) (4^n * σ e + 4^n * σ e) := by
        rw [e.disp_tensor]
        exact (hb e).conv (hb e)
      rw [e.disp_tensor]
      convert hs.conv hs using 1 <;> ring

theorem evalGate [SlopeKit R] : v.EvalGate := by
  intro X Y
  obtain ⟨A,x,y,hA,hxy⟩ := gap_pair v X Y
  let m (e : v.Eval) := (e.length X - e.length Y) / A.rank
  have hm (e : v.Eval) : ∃ σ, Moments (e.disp x y) (m e) σ := by
    refine Moments.exists_of_mean (e.memLp_disp x y) (by simpa using hA) ?_
    rw [e.integral_disp, hxy, e.disp_univ]
    exact (mul_div_cancel₀ _ hA.ne').symm
  choose σ hs using hm
  choose B a b hB hb using power_pair v m σ hA hs
  have hh (i : ℕ) := Lat.edge_difference
    (inf_le_right (a := BT.shift (a i) (3^i)) (b := b i))
  refine ⟨fun i => ⟨_, (hh i).isLocal.isTorsion⟩, fun i => (B i).rank⁻¹,
    fun i => inv_nonneg.mpr (hB i).le, ?_, ?_⟩
  · intro e i
    erw [e.slope_edge_strike (hh i) le_rfl, inv_mul_le_iff₀ (hB i), mul_one,
      ← e.disp_univ (a i) (b i)]
    exact measureReal_mono (Set.subset_univ _)
  · intro e t ht
    have ht' := Moments.test_positive _ (fun i => hb i e) (fun i => by simpa using hB i) ht
    simp only [show 0 < m e ↔ e.length Y < e.length X from
      (div_pos_iff_of_pos_right hA).trans sub_pos] at ht'
    refine ht'.congr fun i => ?_
    erw [e.slope_edge_strike (hh i) ht, e.disp_univ, div_eq_inv_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Tilt law gives evaluated laws. -/
theorem TiltComparison.eval {R : Arith} [NeutralTensor R] [AllLengths R.N]
    [Truncates R] [EvalSimplex] [SlopeTensor R]
    (h : R.TiltComparison) : R.EvalComparison :=
  fun v => v.realizable_eval (v.probeOrder v.evalGate) h.tors

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
