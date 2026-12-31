module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ConvergenceOfSweeps
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Transmission and telescope

Concludes `SolverTheory` via the leading-stress approximation on
adding one slot.

The main comparison is between two runs with the *same*
inputs, ending just before/after slot k. They entail two-point
boundary conditions: no deformation change at the root and a
given stress change at node k. We predict stress change at
each node, by the leading term (transmit frozen stress), times
the squared wavelength ratio.

The error metric `Slack` includes stress error as well as deformation
and knob changes; the proof is an a priori absorption argument.
The choice of metric is such that improvement can be proved *locally*:
from the bounds with given slack as input, each cell readily outputs
bounds with smaller slack, using the transmission structure.
In particular `height` will allow slack to shrink even in the
stress transmission step.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix.Norms.Elementwise

variable {J : ℕ} {A : Type}

namespace Transmission

variable [Scale]

def height (t : Terms J) (j : Node J) := t.total - j.val * t.q

variable {t : Terms J}

theorem heights (h : t.OK) (j : Node J) : t.q ≤ height t j ∧ height t j ≤ t.total := by
  have e : (j.val : ℝ) + 1 ≤ (J : ℝ) + 2 := by exact_mod_cast j.isLt
  unfold height
  constructor
  · unfold Terms.total
    have g := mul_le_mul_of_nonneg_right e h.q_pos.le
    rw [add_mul, one_mul] at g
    tiny_linarith
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.q_pos.le)

theorem height_eq (t : Terms J) (i : Slot J) : height t i.castSucc = height t i.succ + t.q := by
  simp [height, add_mul, ← sub_sub]

/-- Squared wavelength ratio and log price, transporting node-k stress to node j. -/
def rho (t : Terms J) (k : Slot J) (j : Node J) : 𝓡 :=
  (t.ell k.castSucc * (t.ell j)⁻¹) ^ 2

def shift (t : Terms J) (k : Slot J) (j : Node J) : ℝ :=
  2 * (t.w j - t.w k.castSucc)

theorem shift_eq (t : Terms J) (k i : Slot J) :
    shift t k i.castSucc = 2 * (t.w i.castSucc - t.w i.succ) + shift t k i.succ := by
  unfold shift
  tiny_linarith

theorem rho_self (h : t.OK) (k) : rho t k k.castSucc = 1 := by
  rw [rho, mul_inv_cancel₀ (h.ell_ne _), one_pow]

theorem shift_self (t : Terms J) (k) : shift t k k.castSucc = 0 := by
  rw [shift, sub_self, mul_zero]

theorem rho_price (h : t.OK) (k j) : ‖rho t k j‖ = Real.exp (shift t k j) := by
  rw [rho, norm_pow, norm_mul, h.norm_ell, h.norm_inv_ell,
    mul_comm, ← Real.exp_add, sq, ← Real.exp_add, shift, two_mul]
  rfl

/-! ## Leading terms -/

variable [NormedCommRing A] [Algebra ℚ A]
         {b : Batch A J} {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A}
         {k i : Slot J}

section
omit [Scale]

theorem lead_here (w : DifferentialLayer.Stack A J) (b : Batch A J) (k) :
    leadAt w b k k.castSucc = (b.seat k).sigma (w.cell k) := by
  rw [leadAt, Fin.reverseInduction_castSucc]
  simp only [lt_self_iff_false, ↓reduceIte]

theorem lead_send (w : DifferentialLayer.Stack A J) (b : Batch A J) (e : i < k) :
    leadAt w b k i.castSucc = (b.seat i).send (w.cell i) (leadAt w b k i.succ) := by
  unfold leadAt
  rw [Fin.reverseInduction_castSucc]
  simp only [ite_eq_left e]

private theorem backwards (P : Node J → Prop) (base : P k.castSucc)
    (step : ∀ i : Slot J, i < k → P i.succ → P i.castSucc) :
    ∀ j, j ≤ k.castSucc → P j := by
  intro j e
  induction j using Fin.reverseInduction with
  | last =>
    exact ((Fin.castSucc_lt_last k).not_ge e).elim
  | cast i ih =>
    rcases (show i ≤ k from e).eq_or_lt with rfl | lt
    · exact base
    · exact step i lt (ih lt)

end

variable [NormedAlgebra 𝓡 A]

structure Fine (w : DifferentialLayer.Stack A J)
    (s : LayerSplice.Stock A) (t : Terms J) (b : Batch A J)
    (k : Slot J) (j : Node J) : Prop where
  loc : DifferentialLayer.MPred (w.compactAt j) (leadAt w b k j)
  symm : (leadAt w b k j).transpose = leadAt w b k j
  bound : s.S.B (leadAt w b k j) (height t j)

def scaled (w : DifferentialLayer.Stack A J) (t : Terms J) (b : Batch A J)
    (k : Slot J) (j : Node J) : DifferentialLayer.Mat3 A :=
  rho t k j • leadAt w b k j

variable [IsUltrametricDist A]

section
variable (h : Setup w s t)
include h

theorem scale_ratio (b : Batch A J) (k i : Slot J) :
    (w.ratio i) ^ 2 • scaled w t b k i.succ = rho t k i.castSucc • leadAt w b k i.succ := by
  rw [h.ratio_eq, ← map_pow, scaled, algebraMap_smul, smul_smul,
    rho, ← mul_pow, mul_mul_mul_comm, mul_inv_cancel₀ (h.terms.ell_ne _), mul_one, rho,
    mul_comm (t.ell k.castSucc)]

theorem loc_mul (a : 𝓡) {j S} (p : DifferentialLayer.MPred (w.compactAt j) S) :
    DifferentialLayer.MPred (w.compactAt j) (a • S) := by
  rw [← algebraMap_smul A]
  exact fun k l => Stack.Structure.compact_mul h.toStructure (h.constants j a) (p k l)

variable [CompleteSpace A] [CellTheory]

theorem fine (r : Ready w s t b k.succ) : ∀ j, j ≤ k.castSucc → Fine w s t b k j := by
  have z := h.bench r le_rfl
  apply backwards
  · constructor
    all_goals rw [lead_here]
    · exact z.sigma_loc
    · exact Seat.sigma_symm ..
    · exact (r.seat k le_rfl).sigma_bound.mono (heights h.terms _).1
  · intro i e p
    have e' := (Fin.succ_lt_succ_iff.mpr e).le
    constructor <;> rw [lead_send w b e]
    · exact (h.bench r e').send_loc p.loc p.bound
    · exact Seat.send_symm _ _ p.symm
    · rw [height_eq]
      exact (r.seat i e').send_cost p.loc p.bound

theorem scaled_fee (r : Ready w s t b k.succ) {j} (e : j ≤ k.castSucc) :
    s.S.B (scaled w t b k j) (height t j + shift t k j) :=
  h.stock.pay_S.smul (fine h r j e).bound (rho_price h.terms ..).le

/-- Transporting stress error (after supply conversion). -/
theorem transport (r : Ready w s t b k.succ) (e : i < k)
    {S d p} (loc : DifferentialLayer.MPred (w.compactAt i.succ) (w.ratio i ^ 2 • S))
    (fee : s.S.B (w.ratio i ^ 2 • S) p)
    (err : s.S.B (S - scaled w t b k i.succ) d) :
    s.S.B ((b.seat i).send (w.cell i) (w.ratio i ^ 2 • S) - scaled w t b k i.castSucc)
      (2 * (t.w i.castSucc - t.w i.succ) + d + t.q) := by
  have e' := (Fin.succ_lt_succ_iff.mpr e).le
  have c := h.bench r e'
  have m := h.supply_fee i err
  rw [smul_sub, scale_ratio h] at m
  have l := fine h r i.succ e
  have f := h.stock.pay_S.smul l.bound (rho_price h.terms k i.castSucc).le
  rw [scaled, lead_send w b e, ← c.send_smul _ l.loc l.bound,
    ← c.send_sub loc (loc_mul h _ l.loc) fee f]
  exact (r.seat i e').send_cost (c.cp.subM loc (loc_mul h _ l.loc)) m

theorem marked {m : Mark A} {b : 𝓡 → Batch A J}
    (r : ∀ x : 𝓡, ‖x‖ < 1 → Ready w s t (b x) k.succ)
    (f : Family m w s b k.succ) :
    ∀ j, j ≤ k.castSucc → m.mat.ok (fun x => leadAt w (b x) k j) := by
  have l := (f.cell k).toLaws
  apply backwards
  · simp only [lead_here]
    exact ((h.est k).frozen_mark (f.cell k) (x := fun x => ((b x).seat k).base)
      ⟨f.F _ Fin.castSucc_lt_succ.le, l.mat.zero, f.knob k le_rfl⟩).2.1
  intro i e p
  simp only [lead_send _ _ e]
  let S x := leadAt w (b x) k i.succ
  have e' := (Fin.succ_lt_succ_iff.mpr e).le
  have em : m.state.ok (fun x => ((b x).seat i).emit (w.cell i) (S x)) :=
    l.state.neg (Sweeping.eval_mark h f e' (y := fun x => (0, S x, 0))
      ⟨l.defo.zero, p, l.knob.zero⟩).2.2
  let sh x := ((b x).seat i).shift (w.cell i) (S x)
  have sm : m.knob.ok sh :=
    f.back i e' em fun x hx =>
      let c := h.bench (r x hx) e'
      let m := fine h (r x hx) i.succ e
      ⟨c.emit_loc m.loc, c.emit_cost m.bound⟩
  exact (Sweeping.eval_mark h f e' (y := fun x => (0, S x, sh x))
    ⟨l.defo.zero, p, sm⟩).2.1

end

/-! ## Error control -/

open Sweeping

structure Slack (w : DifferentialLayer.Stack A J)
    (s : LayerSplice.Stock A) (t : Terms J) (b : Batch A J)
    (k : Slot J) (x y : Sheet A J) (r : ℝ) : Prop where
  F (j) : j ≤ k.castSucc →
    s.F.B (x.1 j - y.1 j) (shift t k j + r - t.a j)
  err (j) : j ≤ k.castSucc →
    s.S.B (x.2.1 j - y.2.1 j - scaled w t b k j)
      (shift t k j + r + 2 * height t j - t.h k / 2)
  knob (i : Slot J) : i < k →
    s.knob.B (x.2.2 i - y.2.2 i) (shift t k i.castSucc + r + t.total + 2 * tax (t.p i))

variable [CompleteSpace A] [CellTheory]
variable {x y : Sheet A J} {r : ℝ}
variable (u : Sweeping.Rest w s t b k.succ x) (v : Sweeping.Rest w s t b k.castSucc y)
include u

theorem stress_diff (hr : 0 ≤ r) (c : Slack w s t b k x y r) {j} (e : j ≤ k.castSucc) :
    s.S.B (x.2.1 j - y.2.1 j) (shift t k j + r + height t j) := by
  rw [← sub_add_cancel (x.2.1 j - y.2.1 j) (scaled w t b k j)]
  have h := u.setup.terms
  exact ((c.err j e).mono (by tiny_linarith [heights h j, h.room k])).add
    ((scaled_fee u.setup u.ready e).mono (by tiny_linarith))

include v

private theorem coarse (hr : t.h k ≤ r) (hb : ∀ j, t.h k ≤ shift t k j + r) :
    Slack w s t b k x y r := by
  have h := u.setup.terms
  have hh := h.room k
  constructor
  · intro j e
    exact ((u.dom.F (e.trans Fin.castSucc_lt_succ.le)).trans (v.dom.F e).symm).mono
      (by tiny_linarith [hb j])
  · intro j e
    have ht := heights h j
    exact (((u.dom.S j).sub (v.dom.S j)).mono (by tiny_linarith [hb j])).sub
      ((scaled_fee u.setup u.ready e).mono (by tiny_linarith))
  · intro i e
    have q : i.succ ≤ k.castSucc := e
    exact ((u.dom.knob (q.trans Fin.castSucc_lt_succ.le)).trans (v.dom.knob q).symm).mono
      (by tiny_linarith [hb i.castSucc, h.room i])

private theorem terminal (hr : 0 ≤ r) :
    s.S.B (x.2.1 k.castSucc - y.2.1 k.castSucc - scaled w t b k k.castSucc)
      (shift t k k.castSucc + r + 2 * height t k.castSucc - t.h k / 2) := by
  have h := u.setup.terms
  rw [scaled, lead_here, rho_self h, one_smul, v.Send _ le_rfl, sub_zero, shift_self]
  exact (u.terminal rfl).1.mono (by tiny_linarith [heights h k.castSucc, h.room k])

private theorem slot (hr : 0 ≤ r) (c : Slack w s t b k x y (r + t.q)) (e : i < k) :
    s.F.B (x.1 i.succ - y.1 i.succ) (shift t k i.succ + r - t.a i.succ) ∧
    s.S.B (x.2.1 i.castSucc - y.2.1 i.castSucc - scaled w t b k i.castSucc)
      (shift t k i.castSucc + r + 2 * height t i.castSucc - t.h k / 2) ∧
    s.knob.B (x.2.2 i - y.2.2 i) (shift t k i.castSucc + r + t.total + 2 * tax (t.p i)) := by
  have h := u.setup
  have g := h.terms
  have short : i.succ ≤ k.castSucc := e
  have long := short.trans Fin.castSucc_lt_succ.le
  have a := h.bench u.ready long
  have room := g.room i
  have dist := shift_eq t k i
  have gap := (g.amp_hi k).trans (g.a_decreasing.antitone short)
  have ht := height_eq t i
  have ht₀ := heights g i.castSucc

  -- The supplied stress, in local units.
  let ds := (data w x i).2.1 - (data w y i).2.1
  have eq : w.ratio i ^ 2 • (x.2.1 i.succ - y.2.1 i.succ) = ds := smul_sub ..
  have loc : DifferentialLayer.MPred (w.compactAt i.succ) ds :=
    a.cp.subM (Stack.Structure.supplied_loc h.toStructure u.dom.region i)
      (Stack.Structure.supplied_loc h.toStructure v.dom.region i)
  have fee : s.S.B ds (shift t k i.castSucc + r + t.total) := by
    rw [← eq]
    exact (h.supply_fee i (stress_diff u (add_nonneg hr g.q_pos.le) c short)).mono
      (by tiny_linarith)

  have fi := c.F _ (Fin.castSucc_lt_succ.le.trans short)
  have data_fee : s.ins.B (data w x i - data w y i)
      (shift t k i.castSucc + (r + t.q) + t.total + 2 * tax (t.p i)) :=
    ⟨fi.mono (by tiny_linarith), fee.mono (by tiny_linarith), c.knob i e⟩
  have b0 := (g.b_pos i).le
  have bg := g.b_le i
  have nx := u.close long
  have ny := v.close short
  constructor
  · -- Even the rough cost leaves room in the child deformation.
    rw [u.F long, v.F short]
    exact ((a.change b0 bg nx ny data_fee).mono (by tiny_linarith)).1

  -- Transmit. The key is that the error cost *subtracts*
  -- the already large local b, which dominates the terminal h.
  obtain ⟨tk, ts⟩ := a.transmit b0 bg nx ny (u.knob long) (v.knob short)
    (u.loc_cash long) (v.loc_cash short) (u.fee_cash long) (v.fee_cash short)
    data_fee loc (fi.mono (by tiny_linarith)) le_rfl
  constructor
  · have p := transport h u.ready e (eq.symm ▸ loc) (eq.symm ▸ fee) (c.err _ short)
    rw [eq] at p
    rw [u.S long, v.S short]
    exact (ts.mono (by tiny_linarith)).trans (p.mono (by tiny_linarith))
  · rw [← sub_add_cancel (x.2.2 i - y.2.2 i) ((b.seat i).shift (w.cell i) ds)]
    exact (tk.mono (by tiny_linarith)).add ((a.shift_cost loc fee).mono (by tiny_linarith))

private theorem improve (hr : 0 ≤ r) (c : Slack w s t b k x y (r + t.q)) :
    Slack w s t b k x y r := by
  constructor
  · intro j e
    cases j using Fin.cases with
    | zero => rw [u.root, v.root]; exact s.F.refl
    | succ i => exact (slot u v hr c (show i < k from e)).1
  · refine backwards _ (terminal u v hr) ?_
    exact fun i e _ => (slot u v hr c e).2.1
  · exact fun i e => (slot u v hr c e).2.2

theorem zero_slack : Slack w s t b k x y 0 := by
  obtain ⟨m, hm⟩ := (Set.finite_range (shift t k)).bddBelow
  have hq := u.setup.terms.q_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((t.h k - m) / t.q)
  have g (j) : t.h k ≤ shift t k j + n * t.q := by
    have a := hm (Set.mem_range_self j)
    tiny_linarith only [a, (div_lt_iff₀ hq).mp hn]
  have c := coarse u v (by simpa only [shift_self, zero_add] using g k.castSucc) g
  clear hn g
  induction n with
  | zero => simpa using c
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at c
    exact ih (improve u v (by positivity) c)

theorem change : Change s t (parse x) (parse y) k := by
  have c := zero_slack u v
  constructor
  · intro j e
    have a := c.F j e
    rw [add_zero] at a
    exact a
  · intro j e
    have a := stress_diff u le_rfl c e
    rw [add_zero] at a
    exact a.mono (add_le_add le_rfl (heights u.setup.terms j).2)
  · intro i e
    have a := c.knob i e
    rw [add_zero] at a
    exact a

theorem root :
    Cheap w s t ((rho t k 0)⁻¹ • (x.2.1 0 - y.2.1 0)) ∧
    s.S.B ((rho t k 0)⁻¹ • (x.2.1 0 - y.2.1 0) - lead w b k) (-t.h k / 3) := by
  have h := u.setup
  have c := zero_slack u v
  have e := Fin.zero_le k.castSucc
  have r := rho_price h.terms k 0
  have p : ‖(rho t k 0)⁻¹‖ ≤ Real.exp (-shift t k 0) := by rw [norm_inv, r, Real.exp_neg]
  have pay := h.stock.pay_S
  have ht := heights h.terms 0
  refine ⟨⟨loc_mul h _ ((Stack.Structure.compact_inv h.toStructure 0).subM
    (u.dom.region.S 0) (v.dom.region.S 0)), ?_, ?_⟩, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.transpose_sub, u.symm, v.symm]
  · exact (pay.smul (stress_diff u le_rfl c e) p).mono (by tiny_linarith)
  · have a := pay.smul (c.err 0 e) p
    have nz : rho t k 0 ≠ 0 := norm_pos_iff.mp (r.symm ▸ Real.exp_pos _)
    rw [smul_sub, scaled, inv_smul_smul₀ nz] at a
    exact a.mono (by tiny_linarith [h.terms.room k])

omit u v

theorem telescope (h : Setup w s t) (r : Ready w s t b k.succ) :
    Telescope w s t b k := by
  have u := (convergence h r).1
  have v := (convergence h (r.mono Fin.castSucc_lt_succ.le)).1
  have f := fine h r 0 (Fin.zero_le _)
  have e : coin w b k =
      (rho t k 0)⁻¹ • ((solve w b k.succ).S 0 - (solve w b k.castSucc).S 0) := by
    rw [coin, stress, stress, Stack.stress,
      Stack.stress, ← smul_sub, h.ell_eq, h.ei_eq,
      ← map_pow, ← map_pow, algebraMap_smul, algebraMap_smul, smul_smul, rho, ← mul_pow, ← inv_pow,
      mul_inv, inv_inv]
  constructor
  · exact change u v
  · rw [e]; exact (root u v).1
  · exact ⟨f.loc, f.symm, f.bound.mono (heights h.terms 0).2⟩
  · rw [e]; exact (root u v).2

end Transmission

/-- Solver theorem. -/
public theorem solver_theory [CellTheory] : SolverTheory where
  facts h := {
    yield := fun _ _ r => (Sweeping.convergence h r).1.good
    unique := fun _ _ _ r => (Sweeping.convergence h r).2.1 _
    telescope := fun _ _ => Transmission.telescope h
    marked := fun _ _ _ => Sweeping.marked h
    lead_marked := fun _ _ _ r f => Transmission.marked h r f 0 (Fin.zero_le _)
    tendsto := fun _ _ r => (Sweeping.convergence h r).2.2
  }

end PressureFeedback.NonlinearStack


end

end OAI.MathematicalPhysics.NavierStokes
