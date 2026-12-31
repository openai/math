module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

/-! # Triple kinematic filter: finite-dimensional algebra

* At a regular step, the backwards label map (`Step.back`) is invertible in the
  labels at fixed affine time (matrix A of step).
* Over a triple linked by affine transmissions, the composite backwards
  map has matrices A in labels and B in the three times. Assume B
  nonsingular (`Triple.Ok`); now can adjust the times to compensate for
  arbitrary displacement in final labels and keep initial labels fixed.
  Corresponding spacetime displacements at each step: matrices
  `dp`, `dq`, `dr`.
* Continuity of the determinant in step and (inverse) link data at regular steps.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

namespace Step

variable (s : Step)

lemma back_eq (y : X 3) (t : ℝ) : s.back y t = s.A.mv y + t • s.v := by
  rw [back, Label.rayAt, Mat.mv_add, Mat.mv_smul, A, Mat.mm_mv, v]

lemma back_add (y z : X 3) (a b : ℝ) :
    s.back (y + z) (a + b) = s.back y a + s.back z b := by
  rw [back, Label.rayAt_add, Mat.mv_add]
  rfl

lemma v_two : s.v 2 = (mink 3).bil s.minus.cov s.plus.cov := by
  rw [v, Label.proj_phase, Mat.bil_eq_dot, Label.mv_cov]

def swap : Step := ⟨s.plus, s.minus⟩

namespace Ok
variable {s} (h : s.Ok)
include h

lemma minus : s.minus.Ok := h.1
lemma plus : s.plus.Ok := h.2.1

lemma v_last_ne : s.v 2 ≠ 0 := by
  rw [v_two]
  exact h.minus.bil_cov_ne h.plus h.2.2

lemma leftInv : s.swap.A.mm s.A = Mat.one 3 := by
  refine Mat.ext_mv ?_
  intro y
  change ((s.plus.proj.mm s.minus.lift).mm (s.minus.proj.mm s.plus.lift)).mv y = _
  rw [Mat.mm_mv, Mat.mm_mv, Mat.mm_mv, h.minus.lift_proj (s.plus.lift_mv_zero y),
    h.plus.proj_mv_lift, Mat.one_mv]

lemma A_det_ne : s.A.det ≠ 0 := Mat.det_ne_of_left_inv h.leftInv

lemma A_inv : s.A.inv = s.swap.A := Mat.inv_eq_left_inv h.leftInv

end Ok
end Step

namespace Triple

variable (T : Triple)

lemma B_mv (t : X 3) :
    T.B.mv t = t 0 • T.p.v + t 1 • T.pqA.mv T.q.v +
      t 2 • T.pqA.mv (T.qrA.mv T.r.v) := by
  funext i
  rw [Mat.mv_apply, Fin.sum_univ_three, B, mul_comm _ (t 0), mul_comm _ (t 1),
    mul_comm _ (t 2)]
  rfl

lemma linear_back (z a : X 3) :
    T.p.back (T.pq.A.inv.mv
      (T.q.back (T.qr.A.inv.mv (T.r.back z (a 2))) (a 1))) (a 0) =
      T.A.mv z + T.B.mv a := by
  rw [A, B_mv]
  simp only [Step.back_eq, Mat.mv_add, Mat.mv_smul, pqA, qrA, Mat.mm_mv]
  abel

lemma back_add (y z t a : X 3) :
    T.back (y + z) (t + a) = T.back y t + (T.A.mv z + T.B.mv a) := by
  rw [← T.linear_back, back, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    T.r.back_add, T.qr.back_add, T.q.back_add, T.pq.back_add, T.p.back_add, back]

lemma back_eq (y t : X 3) :
    T.back y t = T.back 0 0 + (T.A.mv y + T.B.mv t) := by
  rw [← T.back_add, zero_add, zero_add]

structure Ok : Prop where
  p : T.p.Ok
  q : T.q.Ok
  r : T.r.Ok
  pq : T.pq.Ok
  qr : T.qr.Ok
  det_ne : T.det ≠ 0

/-- Adjusting integration variables to compensate output label change. -/
def adjust (y : X 3) : X 3 := -T.B.inv.mv (T.A.mv y)

/-- Linear displacement maps for the last, middle and first gate events.
Column `i` realizes unit displacement `i` of the last output while
preserving first input labels and respecting the linearized transmission. -/
def dr : Mat 4 3 :=
  Mat.tp fun i => T.r.plus.rayAt (Mat.one 3 i) (T.adjust (Mat.one 3 i) 2)

def dq : Mat 4 3 :=
  Mat.tp fun i => T.q.plus.rayAt
    (T.qr.A.inv.mv (T.r.minus.proj.mv (T.dr.tp i))) (T.adjust (Mat.one 3 i) 1)

def dp : Mat 4 3 :=
  Mat.tp fun i => T.p.plus.rayAt
    (T.pq.A.inv.mv (T.q.minus.proj.mv (T.dq.tp i))) (T.adjust (Mat.one 3 i) 0)

private lemma col_mm {d e f : ℕ} (M : Mat d e) (N : Mat e f) (i : Fin f) :
    (M.mm N).tp i = M.mv (N.tp i) := rfl

private lemma ext_col {d e : ℕ} {M N : Mat d e} (h : ∀ i, M.tp i = N.tp i) : M = N :=
  congrArg Mat.tp (funext h)

namespace Ok
variable {T} (h : T.Ok)
include h

lemma adjust_eq (y : X 3) : T.A.mv y + T.B.mv (T.adjust y) = 0 := by
  have e : T.B.det ≠ 0 := h.det_ne
  rw [adjust, Mat.mv_neg, Mat.mv_inv_mv e, add_neg_cancel]

lemma back_adjust (y z t : X 3) : T.back (y + z) (t + T.adjust z) = T.back y t := by
  rw [back_add, h.adjust_eq, add_zero]

lemma first : T.p.minus.proj.mm T.dp = 0 := by
  refine ext_col fun i => ?_
  exact (T.linear_back _ _).trans (h.adjust_eq (Mat.one 3 i))

lemma pq_match :
    T.pq.A.mm (T.p.plus.proj.mm T.dp) = T.q.minus.proj.mm T.dq := by
  refine ext_col fun i => ?_
  rw [col_mm, col_mm, dp, Mat.tp_tp, h.p.plus.proj_rayAt, Mat.mv_inv_mv h.pq.det_ne, col_mm]

lemma qr_match :
    T.qr.A.mm (T.q.plus.proj.mm T.dq) = T.r.minus.proj.mm T.dr := by
  refine ext_col fun i => ?_
  rw [col_mm, col_mm, dq, Mat.tp_tp, h.q.plus.proj_rayAt, Mat.mv_inv_mv h.qr.det_ne, col_mm]

lemma last :
    T.r.plus.proj.mm T.dr = Mat.one 3 := by
  refine ext_col fun i => ?_
  rw [col_mm, dr, Mat.tp_tp, h.r.plus.proj_rayAt, Mat.tp_one]

end Ok

end Triple

open Filter Topology

section
open Extensions

variable {α : Type*} {l : Filter α} {s : α → Step} {s₀ : Step}

lemma Step.tendsto_v
    (hm : Tendsto (fun i => (s i).minus) l (𝓝 s₀.minus))
    (hp : Tendsto (fun i => (s i).plus) l (𝓝 s₀.plus)) :
    Tendsto (fun i => (s i).v) l (𝓝 s₀.v) :=
  Filter.Tendsto.mv (Label.continuous_proj.continuousAt.tendsto.comp hm)
    (Label.continuous_ray.continuousAt.tendsto.comp hp)

lemma Step.tendsto_A (h : s₀.Ok)
    (hm : Tendsto (fun i => (s i).minus) l (𝓝 s₀.minus))
    (hp : Tendsto (fun i => (s i).plus) l (𝓝 s₀.plus)) :
    Tendsto (fun i => (s i).A) l (𝓝 s₀.A) :=
  Filter.Tendsto.mm (Label.continuous_proj.continuousAt.tendsto.comp hm)
    ((Label.continuousAt_lift h.plus.freq_ne).tendsto.comp hp)

variable {T : α → Triple} {T₀ : Triple}

lemma Triple.tendsto_det (hp : T₀.p.Ok) (hq : T₀.q.Ok)
    (hpm : Tendsto (fun i => (T i).p.minus) l (𝓝 T₀.p.minus))
    (hpp : Tendsto (fun i => (T i).p.plus) l (𝓝 T₀.p.plus))
    (hqm : Tendsto (fun i => (T i).q.minus) l (𝓝 T₀.q.minus))
    (hqp : Tendsto (fun i => (T i).q.plus) l (𝓝 T₀.q.plus))
    (hrm : Tendsto (fun i => (T i).r.minus) l (𝓝 T₀.r.minus))
    (hrp : Tendsto (fun i => (T i).r.plus) l (𝓝 T₀.r.plus))
    (hpq : Tendsto (fun i => (T i).pq.A.inv) l (𝓝 T₀.pq.A.inv))
    (hqr : Tendsto (fun i => (T i).qr.A.inv) l (𝓝 T₀.qr.A.inv)) :
    Tendsto (fun i => (T i).det) l (𝓝 T₀.det) := by
  have ap : Tendsto (fun i => (T i).pqA) l (𝓝 T₀.pqA) :=
    Filter.Tendsto.mm (Step.tendsto_A hp hpm hpp) hpq
  have aq : Tendsto (fun i => (T i).qrA) l (𝓝 T₀.qrA) :=
    Filter.Tendsto.mm (Step.tendsto_A hq hqm hqp) hqr
  unfold det B
  apply Mat.continuous_det.continuousAt.tendsto.comp
  apply Filter.Tendsto.tp
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact Step.tendsto_v hpm hpp
  · exact ap.mv (Step.tendsto_v hqm hqp)
  · exact ap.mv (aq.mv (Step.tendsto_v hrm hrp))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
