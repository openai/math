module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Wrapper.PrincipalInversion
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure

/-! # Cross from frozen update identities to principal layers

First use the score identity `Frozen` to identify the incremental
frames and rates as fast Jacobians on each peg. Then transfer their
properties: ripple cancellations and motion, skew update
(`stage`). At a shifted strong slot, also prepare principal
criteria (`pitch`, `tunable`). We also include a complexification
helper for the principal column test.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Principal

open Analysis.AsymptoticField Matrix
open scoped FastCol Matrix Matrix.Norms.Elementwise Fast

variable [Scale]

lemma up_asymptoticUnitVec : cVec (asymptoticUnitVec 2) = up := by
  ext i
  by_cases h : i = 2 <;> simp [h, up, asymptoticUnitVec, cVec_apply]

lemma columns_real {F C : AsymptoticMatrix3} {γ Z : ℝ}
    (short : ∀ i : Fin 3, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ γ)
    (height : ‖F *ᵥ asymptoticUnitVec 2‖ ≤ Z) (le : γ ≤ Z)
    (lower : 1 ≤ γ * ‖C *ᵥ asymptoticUnitVec 2‖) :
    Columns (cMat F) (cMat C) γ Z := by
  simp only [mulVec_asymptoticUnitVec] at short height
  constructor
  · intro i ne
    change ‖cVec _‖ ≤ _
    rw [norm_cVec]
    exact short i ne
  · rw [norm_cMat, ← norm_transpose]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans height)).mpr fun i => ?_
    rcases eq_or_ne i 2 with rfl | ne
    · exact height
    · exact (short i ne).trans le
  · rwa [← up_asymptoticUnitVec, ← cVec_mulVec, norm_cVec]

end PressureFeedback.Principal

namespace PressureFeedback.Vertical.Wrapper

open Analysis.AsymptoticField Set PressureFeedback Principal Realm
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast
open Matrix NonlinearStack

variable [Scale] {X ι E : Type} [Fintype ι] [DecidableEq ι]
variable {R : Realm X ι} {w : World ι} {m : ℕ}

namespace PhaseCrossingData

variable {b : PhaseCrossingData R E w m}

open PressureFeedback.SymbolAlgebra (A)

lemma frame_B {x θ n} {F D}
    (hF : R.me x θ (b.F n) = cMat F) (hD : R.me x θ (b.D n) = cMat D) :
    R.me x θ (b.frame n).B = cMat (Fᵀ * D - Dᵀ * F) := by
  simp only [frame, map_sub, map_mul, me_transpose, hF, hD, cMat_transpose]

lemma ReadsM.iff {B : Mat R.A} {G : Mat w.Sym} :
    b.ReadsM B G ↔ ∀ e t, t ∈ b.base.I → ∀ θ,
      R.me (b.base.path e t) θ B = cMat (A.mat (b.point e t θ) G) :=
  ⟨fun h e t ht θ => Matrix.ext fun r c => h r c e t ht θ,
   fun h r c e t ht θ => Matrix.ext_iff.mpr (h e t ht θ) r c⟩

/-! ## Identifying update symbols H,J -/

abbrev h (b : PhaseCrossingData R E w m) (j) := A.prim ∘ b.v j
abbrev jac (b : PhaseCrossingData R E w m) (j) := DifferentialLayer.jacobian (b.s.fast j)
abbrev H (b : PhaseCrossingData R E w m) (j) := b.jac j (b.h j)
abbrev J (b : PhaseCrossingData R E w m) (j) := b.jac j (b.v j)

namespace OK
variable {p : Packet R} (s : b.OK p)
include s

section
variable (j : Fin (m + 1)) {t : 𝓡} {e : E} {θ : Θ ι}

lemma child :
    let n := b.f j.castSucc
    b.f j.succ = (n.1 * (1 + b.H j), n.2 * (1 + b.H j) + n.1 * b.J j) := by
  dsimp only
  rw [← s.frozen.child, DifferentialLayer.Cell.fChild, Score.parent_eq (s.frozen.pref _)]
  rfl

lemma pref_h : DifferentialLayer.VPred (b.s.stack.pref j.succ) (b.h j) :=
  fun r => s.score.pref_prim (s.frozen.velocity j r)

lemma dtH : (b.H j).map A.dt = b.J j :=
  Matrix.ext fun r c => by
    change A.dt (b.s.fast j c (A.prim (b.v j r))) = _
    rw [← (s.score.curved_fast ..).dt, A.dt_prim]; rfl

lemma detF (n) : (b.F n).det = 1 :=
  b.base.ext fun e t ht θ => by
    rw [eval_det, ReadsM.iff.mp (s.F n) e t ht, det_cMat,
      (s.det n e θ t ht).self_of_nhds, map_one, map_one]

lemma leap_read :
    b.ReadsM (b.leap j.castSucc j.succ) (1 + b.H j) :=
  ReadsM.iff.mpr fun e t ht θ => by
    rw [leap, map_mul, me_adjugate, ReadsM.iff.mp (s.F _) e t ht,
      ReadsM.iff.mp (s.F _) e t ht, ← cMat_adj,
      ← map_mul, s.child j]
    dsimp only
    rw [A.mat_mul, ← Matrix.mul_assoc, adjugate_mul,
      (s.det _ _ _ _ ht).self_of_nhds, one_smul, one_mul]

lemma readH : b.ReadsM (b.stack.H (j.val + 2)) (b.H j) :=
  ReadsM.iff.mpr fun e t ht θ => by
    simp only [stack]
    rw [map_sub, index_prev, index_next, ReadsM.iff.mp (s.leap_read j) e t ht,
      A.mat_add, A.mat_one,
        map_add, map_one, map_one, add_sub_cancel_left]

lemma readJ : b.ReadsM (b.stack.J (j.val + 2)) (b.J j) :=
  ReadsM.iff.mpr fun e t ht θ => by
    simp only [stack, index_prev, index_next, map_mul, map_sub, me_adjugate]
    rw [ReadsM.iff.mp (s.F _) e t ht, ReadsM.iff.mp (s.D _) e t ht,
      ReadsM.iff.mp (s.D _) e t ht, ReadsM.iff.mp (s.leap_read j) e t ht,
      ← cMat_adj, ← map_mul, ← map_sub, ← map_mul, s.child j]
    dsimp only
    rw [A.mat_add, A.mat_mul,
      add_sub_cancel_left, A.mat_mul, ← Matrix.mul_assoc,
      adjugate_mul, (s.det _ _ _ _ ht).self_of_nhds, one_smul, one_mul]

open scoped Topology

/-! ## Nilpotent increments and cancellations

On real paths H has trace zero by the rank-one condition
(`outer`) and frame determinant hypothesis. This argument on a
neighborhood, then differentiate: J also has zero trace.
-/

lemma trace_h (ht : t ∈ b.base.I) :
    ∀ᶠ u in 𝓝 t, (b.H j).trace (b.point e u θ) = 0 := by
  obtain ⟨k, hM⟩ := s.mask j e θ
  filter_upwards [s.det j.castSucc e θ t ht, s.det j.succ e θ t ht,
    s.score.world.open_U.mem_nhds (s.times ht)] with u l r hu
  obtain ⟨x, hx⟩ := s.outer (fun c => (s.pref_h j c).2) hM (fun _ _ => rfl) hu
  change A.mat _ (b.H j) = _ at hx
  rw [s.child j] at r
  dsimp only at r
  rw [A.mat_mul, det_mul, l, one_mul, A.mat_add, A.mat_one,
    hx, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    add_eq_left, dotProduct_comm] at r
  rw [A.trace_apply, hx]
  exact r

lemma trace_j (ht : t ∈ b.base.I) :
    (b.J j).trace (b.point e t θ) = 0 := by
  have eq : (b.J j).trace = A.dt (b.H j).trace := by
    rw [← s.dtH j]
    simp [trace]
  rw [eq]
  exact (s.time (s.times ht) e θ (b.H j).trace).unique
    ((hasDerivAt_const t (0 : 𝓡)).congr_of_eventuallyEq (s.trace_h j ht))

lemma flow (r c) : b.base.Rate (b.stack.H (j.val + 2) r c) (b.stack.J (j.val + 2) r c) :=
  s.rate_read (s.readH j r c) (by
    have rd := s.readJ j r c
    rw [← s.dtH] at rd
    exact rd)

variable {j} {x : X} {β : Θ ι} {k : AsymptoticVector3}

lemma rowH (hM : b.Mask j (b.peg x) θ k) (hβ : β ∈ circle R (j.val + 2) θ) :
    Row (R.me x β (b.stack.H (j.val + 2))) (cVec k) :=
  s.row (fun r => (s.pref_h j r).2) (s.readH j) hM hβ

lemma rowJ (hM : b.Mask j (b.peg x) θ k) (hβ : β ∈ circle R (j.val + 2) θ) :
    Row (R.me x β (b.stack.J (j.val + 2))) (cVec k) :=
  s.row (fun r => (s.frozen.velocity j r).2) (s.readJ j) hM hβ

lemma ripple {v : Vec w.Sym} {B : Mat R.A} (hv : DifferentialLayer.VPred (b.s.stack.pref j.succ) v)
    (rd : b.ReadsM B (b.jac j v))
    (trace : ∀ t ∈ b.base.I, ∀ e θ, (b.jac j v).trace (b.point e t θ) = 0) :
    p.Ripple (j.val + 2) B ∧ ∀ r c, Still (b.tick j) (B r c) := by
  have free : R.freeM (j.val + 2 + 1) B := by
    refine fun r c => s.free_read (by omega) (rd r c) ?_
    rw [index_next]
    exact ((s.score.curved_fast j c).pref s.score (hv r)).1
  have quiet r c := s.still (j := j) (hv r).2 (rd r c) (free r c)
  refine ⟨⟨free, ?_, fun r => s.closed (hv r) (rd r), ?_⟩, quiet⟩
  · refine b.base.ext fun e t ht θ => ?_
    rw [map_zero]
    have eq := trace t ht e θ
    simp only [Matrix.trace, diag_apply, A.sum_apply] at eq
    simp only [Matrix.trace, diag_apply, map_sum, rd _ _ e _ ht]
    rw [← map_sum, eq, map_zero]
  · intro r c
    rw [← s.tick]
    exact (quiet r c).zero (by rw [s.tick]; exact free r c)

variable (j)

lemma rippleH :
    let B := b.stack.H (j.val + 2)
    p.Ripple (j.val + 2) B ∧ ∀ r c, Still (b.tick j) (B r c) :=
  s.ripple (s.pref_h j) (s.readH j) fun _ ht _ _ => (s.trace_h j ht).self_of_nhds

lemma rippleJ :
    let B := b.stack.J (j.val + 2)
    p.Ripple (j.val + 2) B ∧ ∀ r c, Still (b.tick j) (B r c) :=
  s.ripple (s.frozen.velocity j) (s.readJ j) fun _ ht _ _ => s.trace_j j ht

/-! ## Algebraic updates (frame and skew pullback) -/

omit s in
lemma jump (q) : 1 + b.stack.H q = b.leap (index m q) (index m (q + 1)) :=
  add_sub_cancel ..

lemma step (q) :
    (b.stack.N (q + 1)).F = (b.stack.N q).F * (1 + b.stack.H q) := by
  rw [jump, leap]
  simp only [stack, frame]
  rw [← Matrix.mul_assoc, mul_adjugate, s.detF, one_smul, one_mul]

lemma skew (q) :
    let A := 1 + b.stack.H q; let D := b.stack.J q; let n := b.stack.N q
    (b.stack.N (q + 1)).B = Aᵀ * n.B * A + Aᵀ * n.G * D - Dᵀ * n.G * A := by
  intro A D n
  let i := index m q; let r := index m (q + 1)
  have d : b.D r = b.D i * A + b.F i * D := by
    change _ = _ + b.F i * ((b.F i).adjugate * (b.D r - b.D i * _))
    unfold A
    rw [jump, ← Matrix.mul_assoc (b.F i), mul_adjugate, s.detF, one_smul, one_mul,
      add_sub_cancel]
  have F : b.F r = b.F i * A := s.step q
  change (b.F r)ᵀ * b.D r - (b.D r)ᵀ * b.F r =
    _ * ((b.F i)ᵀ * b.D i - (b.D i)ᵀ * b.F i) * _ + _ - _
  rw [F, d]
  have G : n.G = (b.F i)ᵀ * b.F i := rfl
  simp only [transpose_mul, transpose_add, mul_add, add_mul, G,
    sub_mul, mul_sub, Matrix.mul_assoc]
  abel

lemma blank : b.stack.H 1 = 0 ∧ b.stack.J 1 = 0 := by
  have eq : index m (1 + 1) = index m 1 := rfl
  simp only [stack, eq, leap, adjugate_mul, s.detF, one_smul, sub_self, mul_one, mul_zero,
    and_self]

end

/-! ## Passing to principal stage -/

lemma node (pay : b.Paid p) {q} (hq : 1 ≤ q) :
    p.Framed q (b.stack.N q) := by
  let n := index m q
  have f : R.freeM q (b.F n) := fun i j =>
    s.free_read hq (s.F n i j) ((s.frozen.pref n).1 i j).1
  have d : R.freeM q (b.D n) := fun i j =>
    s.free_read hq (s.D n i j) ((s.frozen.pref n).2 i j).1
  exact {
    freeF := f
    freeB := (f.transpose.mul d).sub (d.transpose.mul f)
    sizeF := pay.F n
    sizeB := pay.B n
    det x θ := by
      change (R.me x θ (b.F n)).det = _
      rw [← eval_det, s.detF, map_one]
    sector := pay.sector n
  }

theorem stage (pay : b.Paid p) (v : p.Valid) (l : 1 ≤ p.b) : p.Stage b.stack where
  valid := v
  layer {q} hq := by
    have q1 := l.trans hq.1
    have here : p.Here q := ⟨v, hq⟩
    have p := s.node pay q1
    have c := s.node pay (q1.trans q.le_succ)
    have frame := s.step q
    have skew := s.skew q
    rcases slot_cases q1 (s.count ▸ hq.2) with rfl | ⟨j, rfl⟩
    · exact {
        here := here
        parent := p
        child := c
        frame := frame
        skew := skew
        rippleH := by rw [s.blank.1]; exact .zero
        rippleJ := by rw [s.blank.2]; exact .zero
        rank _ _ := by
          rw [s.blank.1, s.blank.2, map_zero]
          exact ⟨0, star_zero _, ⟨0, by simp⟩, 0, by simp⟩
        moves _ _ _ _ _ _ _ := by simp [s.blank]
      }
    · exact {
        here := here
        parent := p
        child := c
        frame := frame
        skew := skew
        rippleH := (s.rippleH j).1
        rippleJ := (s.rippleJ j).1
        rank x θ := by
          obtain ⟨k, h⟩ := s.mask j (b.peg x) θ
          exact ⟨_, star_cVec _, s.rowH h (fun _ _ => rfl), s.rowJ h (fun _ _ => rfl)⟩
        moves r c := s.tests _ _ (s.flow j r c)
      }

/-! ## Shifted strong slots -/

variable {j : Fin (m + 1)} {i : ι}

lemma pitch {T : Tube X} {f : Fiber p p.b T} {k : AsymptoticVector3}
    (leaf : p.b = j.val + 2)
    (line : f.Line i (cVec k)) (one : k 2 = 1)
    (mask : ∀ t ∈ T.I, b.Mask j (b.peg (T.path t)) f.center k) :
    Pitch f b.stack i (cVec k) := by
  have circ : f.circle = circle R (j.val + 2) f.center := by rw [← leaf]; rfl
  refine ⟨line, star_cVec _, by rw [cVec_apply, one, map_one], ?_, ?_⟩
  · intro t ht θ hθ
    rw [congrArg b.stack.H leaf]
    exact s.rowH (mask _ ht) (circ ▸ hθ)
  · intro t ht θ hθ
    rw [congrArg b.stack.J leaf]
    exact s.rowJ (mask _ ht) (circ ▸ hθ)

/-- Vertical shift at moderate slot, with size uniform in the workspace.
Prepares the gauge (still have to check wave membership). -/
lemma tunable
    (leaf : p.b = j.val + 2) (tick : b.tick j = i)
    (layer : p.Layer b.stack p.b)
    (ρ : E → 𝓒)
    (vertical : ∀ x θ, R.ve x θ (p.ξ p.b) = ρ (b.peg x) • up)
    (peg : ∀ e t, b.peg (b.base.path e t) = e)
    (size : ∀ e, ‖ρ e‖ ≤ p.C)
    (pitch : ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, ∃ k, Pitch f b.stack i k) :
    Tunable b.base p b.stack i where
  raw := layer
  slot := by rw [← tick, s.tick, leaf]
  vertical x θ := by rw [vertical]; simp [up]
  size x θ := by rw [vertical, norm_smul, up_size, mul_one]; exact size _
  pitch := pitch
  stillH := by rw [leaf, ← tick]; exact (s.rippleH j).2
  stillJ := by rw [leaf, ← tick]; exact (s.rippleJ j).2
  realH := by rw [leaf]; exact real (s.readH j 2 2)
  realJ := by rw [leaf]; exact real (s.readJ j 2 2)
  flow := by rw [leaf]; exact s.flow j 2 2
  fixed e θ t _ := by
    unfold Base.ev
    simp_rw [← ve_apply, vertical, peg, map_zero]
    exact hasDerivWithinAt_const ..
  tests := s.tests

end OK
end PhaseCrossingData
end PressureFeedback.Vertical.Wrapper
end

end OAI.MathematicalPhysics.NavierStokes
