module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra

/-!
# Stress transmission through a stroke

* Linearity and inversion of stress transmission along a path (§RD.l).
  The skew coefficient in the tangent solve may be nonzero.
* The local-in-time energy identity (`bill_via`).
* Axial column transfer for instantaneous transmission; congruences.

The two forms `pass` (instantaneous) and `via` (general) share the
linearity of the feed. We keep some lemmas separate since the
instantaneous pass works on a wider class (e.g., `pass_add` vs
`via_add`: only NI, not Reg, needed for the inputs).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField PlaneKinematics Matrix
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]

namespace Stroke
open Set

section
variable {D : Set 𝓡} {a b e t : 𝓡}
variable {s : Stroke} {ν M S : 𝓡 → AsymptoticMatrix3}

/-! ## Stress transmission -/

theorem B_zero (s : Stroke) (t) : s.B 0 t = 0 := by simp [B, DifferentialLayer.beta]

theorem flat_zero (s : Stroke) (D) : s.Flat D 0 := by
  simp [Flat, B_zero]

theorem Good.solver_zero (h : s.Good D) (ha : a ∈ D) :
    s.Solver D a 0 s.instant := (flat_zero s D).solver h ha

namespace Tangent

variable {r z v w : 𝓡 → AsymptoticVector3}

theorem zero (s : Stroke) (D a ν) : s.Tangent D a ν 0 0 :=
  ⟨.const _, fun _ _ => dotProduct_zero _, fun t _ _ _ => by
    have z : intervalIntegral a t (0 : 𝓡 → AsymptoticVector3) =
      0 := by rw [show (0 : 𝓡 → AsymptoticVector3) = fun _ => 0 from rfl]; simp
    rw [z]; simp⟩

theorem change_rhs (hv : s.Tangent D a ν r v)
    (hr : ∀ t ∈ D, ∀ u : AsymptoticVector3, s.k ⬝ᵥ u = 0 → u ⬝ᵥ r t = u ⬝ᵥ z t) :
    s.Tangent D a ν z v :=
  ⟨hv.reg, hv.tan, fun _ ht u hu => (hv.test _ ht u hu).trans (hr _ ht u hu)⟩

theorem congr (hv : s.Tangent D a ν r v) (hr : EqOn r z D) :
    s.Tangent D a ν z v := hv.change_rhs fun _ ht _ _ => by rw [hr ht]

theorem add (hv : s.Tangent D a ν r v) (hw : s.Tangent D a ν z w)
    (h : s.Good D) (ha : a ∈ D) :
    s.Tangent D a ν (fun t => r t + z t) (fun t => v t + w t) := by
  refine ⟨hv.reg.add hw.reg, fun _ ht => by
    rw [dotProduct_add, hv.tan _ ht, hw.tan _ ht, add_zero], ?_⟩
  intro t ht u hu
  have sub := h.ord.uIcc_subset ha ht
  rw [intervalIntegral_add (hv.reg.ni.mono sub) (hw.reg.ni.mono sub), mulVec_add, mulVec_add,
    add_add_add_comm, dotProduct_add, hv.test _ ht u hu, hw.test _ ht u hu, dotProduct_add]

theorem smul (hv : s.Tangent D a ν r v) (c : 𝓡)
    (h : s.Good D) (ha : a ∈ D) :
    s.Tangent D a ν (fun t => c • r t) (fun t => c • v t) := by
  refine ⟨.smul (.const _) hv.reg, fun _ ht => by
    rw [dotProduct_smul, hv.tan _ ht, smul_zero], ?_⟩
  intro t ht u hu
  rw [intervalIntegral_smul (hv.reg.ni.mono (h.ord.uIcc_subset ha ht)), mulVec_smul, mulVec_smul,
    ← smul_add, dotProduct_smul, hv.test _ ht u hu, dotProduct_smul]

end Tangent

theorem via_symm (s : Stroke) (T a) (hs : (S t)ᵀ = S t) :
    (s.via T a S t)ᵀ = s.via T a S t := by
  rw [via, DifferentialLayer.odot, transpose_add, hs,
    transpose_add, transpose_vecMulVec, transpose_vecMulVec]
  abel

namespace Good

variable (h : s.Good D)
include h

theorem column_reg (hS : RegularOn S D) : RegularOn (s.column S) D :=
  h.reg.transpose.mulVec (hS.mulVec h.K_reg)

theorem feed_reg (he : e ∈ D) (hS : RegularOn S D) : RegularOn (s.feed e S) D :=
  h.prim_reg he (h.column_reg hS)

end Good

namespace Good

variable {A B C : 𝓡 → AsymptoticMatrix3}
variable (hs : s.Good D) (he : e ∈ D)
include hs he

private theorem feed_add (hA : NearlyInternalOn A D) (hB : NearlyInternalOn B D)
    (hc : EqOn C (fun t => A t + B t) D) :
    EqOn (s.feed e C) (fun t => s.feed e A t + s.feed e B t) D := by
  intro t ht
  have h := hs.ord.uIcc_subset he ht
  simp only [feed]
  rw [← intervalIntegral_add ((hs.column_ni hA).mono h) ((hs.column_ni hB).mono h)]
  exact intervalIntegral_congr fun _ hu => by simp only [column, hc (h hu), add_mulVec, mulVec_add]

private theorem feed_scale {a : 𝓡} (hA : NearlyInternalOn A D)
    (hc : EqOn C (fun t => a • A t) D) :
    EqOn (s.feed e C) (fun t => a • s.feed e A t) D := by
  intro t ht
  have h := hs.ord.uIcc_subset he ht
  simp only [feed]
  rw [← intervalIntegral_smul ((hs.column_ni hA).mono h)]
  exact intervalIntegral_congr fun _ hu => by simp only [column, hc (h hu), smul_mulVec, mulVec_smul]

theorem pass_add (hA : NearlyInternalOn A D) (hB : NearlyInternalOn B D)
    (hc : EqOn C (fun t => A t + B t) D) :
    EqOn (s.pass e C) (fun t => s.pass e A t + s.pass e B t) D := by
  intro t ht
  simp only [pass, via, instant, hc ht, hs.feed_add he hA hB hc ht,
    mulVec_add, DifferentialLayer.odot_add]
  rw [add_add_add_comm]

theorem pass_scale {a : 𝓡} (hA : NearlyInternalOn A D)
    (hc : EqOn C (fun t => a • A t) D) :
    EqOn (s.pass e C) (fun t => a • s.pass e A t) D := by
  intro t ht
  simp only [pass, via, instant, hc ht, hs.feed_scale he hA hc ht,
    mulVec_smul, DifferentialLayer.odot_smul, smul_add]

end Good

namespace Solver

variable {T : Op}
variable (p : s.Solver D a ν T) (h : s.Good D) (ha : a ∈ D)
variable (hS : RegularOn S D) (ht : t ∈ D)
include p h ha hS

theorem force : s.Tangent D a ν (s.feed a S) (T (s.feed a S)) :=
  p.solves (h.feed_reg ha hS)

theorem via_reg : RegularOn (s.via T a S) D :=
  let hf := h.reg.mulVec (p.force h ha hS).reg
  hS.add ((h.N_reg.vecMulVec hf).add (hf.vecMulVec h.N_reg))

include ht

theorem via_K : s.via T a S t *ᵥ s.K t = S t *ᵥ s.K t := by
  rw [via, DifferentialLayer.odot, add_mulVec, add_mulVec,
    GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    dotProduct_comm (s.N t), h.KN ht, zero_smul, add_zero,
    dotProduct_comm, K_dot (h.det _ ht), (p.force h ha hS).tan _ ht, zero_smul, add_zero]

omit ht in
theorem via_start :
    s.via T a S a = S a := by
  have c := p.force h ha hS
  have z := (tangent_iff h.ord ha h.det c.reg (fun _ _ _ _ _ _ => rfl)).mp c a ha
  rw [via, z, feed, intervalIntegral_same, intervalIntegral_same]
  simp [DifferentialLayer.odot]

theorem via_same (hM : RegularOn M D)
    (eq : ∀ u ∈ D, S u *ᵥ s.K u = M u *ᵥ s.K u) :
    s.via T a S t - S t = s.via T a M t - M t := by
  have hf : EqOn (s.feed a S) (s.feed a M) D :=
    fun _ hu => intervalIntegral_congr fun _ hx => by
      rw [column, column, eq _ (h.ord.uIcc_subset ha hu hx)]
  rw [via, via, p.uniq ((p.force h ha hS).congr hf) (p.force h ha hM) ht]
  abel

theorem via_add (hM : RegularOn M D) :
    s.via T a (fun t => S t + M t) t = s.via T a S t + s.via T a M t := by
  have hf := h.feed_add ha hS.ni hM.ni (C := fun t => S t + M t) (fun _ _ => rfl)
  rw [via, p.uniq ((p.force h ha (hS.add hM)).congr hf)
    ((p.force h ha hS).add (p.force h ha hM) h ha) ht, via, via]
  rw [mulVec_add, DifferentialLayer.odot_add, add_add_add_comm]

theorem via_smul {c : 𝓡} (he : EqOn M (fun t => c • S t) D) :
    s.via T a M t = c • s.via T a S t := by
  have hm := ((RegularOn.const c).smul hS).congr he
  rw [via, he ht, p.uniq ((p.force h ha hm).congr (h.feed_scale ha hS.ni he))
    ((p.force h ha hS).smul c h ha) ht, via, mulVec_smul, DifferentialLayer.odot_smul, smul_add]

theorem via_eq_of_normal
    (hn : ∀ u ∈ D, ∃ c : 𝓡, S u *ᵥ s.K u = c • s.K u) :
    s.via T a S t = S t := by
  have hz : s.Tangent D a ν (s.feed a S) 0 := by
    refine (Tangent.zero ..).change_rhs ?_
    intro u hu v hv
    have sub := h.ord.uIcc_subset ha hu
    rw [feed, dot_intervalIntegral v ((h.column_reg hS).ni.mono sub), Pi.zero_apply, dotProduct_zero]
    refine Eq.symm (intervalIntegral_eq_zero_of_uIcc fun x hx => ?_)
    obtain ⟨c, e⟩ := hn x (sub hx)
    rw [column, e, mulVec_smul, trans_K (h.det _ (sub hx)), dotProduct_smul,
      dotProduct_comm, hv, smul_zero]
  rw [via, p.uniq (p.force h ha hS) hz ht]; simp [DifferentialLayer.odot]

/-- Right inverse: subtract correction computed on output. -/
theorem via_inverse :
    s.via T a (fun u => S u - (s.via T a S u - S u)) t = S t := by
  have hr := hS.sub ((p.via_reg h ha hS).sub hS)
  have eq := p.via_same h ha hS ht hr (fun _ hu => by
    rw [sub_mulVec, sub_mulVec, p.via_K h ha hS hu, sub_self, sub_zero])
  rw [← sub_add_cancel (s.via T a _ t) (S t - (s.via T a S t - S t)), ← eq]
  abel

end Solver

theorem Good.pass_reg (h : s.Good D) (he : e ∈ D) (hS : RegularOn S D) : RegularOn (s.pass e S) D :=
  (h.solver_zero he).via_reg h he hS

/-!
## Transmission preserves energy

Pointwise (in angle) identity underlying Lemma RDpass.
It suffices that beta in the tangent solve is time-constant;
it needn't be the physical beta, since as a skew pairing it costs
nothing in the energy. In particular for instantaneous strokes
we can always just take zero beta.
-/

section
/-- Physical velocity gradient along the path. -/
def grad (D : Set 𝓡) (F : 𝓡 → AsymptoticMatrix3) (t : 𝓡) := dirDerivWithin D 1 F t * (F t)⁻¹

/-- Energy discrepancy. -/
def bill (D : Set 𝓡) (A S : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  dirDerivWithin D 1 (fun t => (S t).trace) t + 2 * ((A t)ᵀ * S t).trace

lemma bill_add (h : UniqueDiffOn 𝓡 D) (A) (hM : RegularOn M D) (hS : RegularOn S D)
    (ht : t ∈ D) :
    bill D A (fun t => M t + S t) t = bill D A M t + bill D A S t := by
  simp only [bill, trace_add, Matrix.mul_add]
  rw [(hM.trace.cdr h ht).dirDerivWithin_add (hS.trace.cdr h ht)]
  ring

variable {v w r z : 𝓡 → AsymptoticVector3}

/-- It suffices that beta is constant on tangent pairs. -/
def Still (s : Stroke) (D : Set 𝓡) (ν : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∀ t ∈ D, ∀ b ∈ D, ∀ x y : AsymptoticVector3, s.k ⬝ᵥ x = 0 → s.k ⬝ᵥ y = 0 →
    x ⬝ᵥ (s.B ν t *ᵥ y) = x ⬝ᵥ (s.B ν b *ᵥ y)

theorem still_zero (s : Stroke) (D) : s.Still D 0 := by simp [Still, B_zero]

namespace Good

variable (h : s.Good D) (ha : a ∈ D) (st : s.Still D ν)
include h

theorem grad_vec (ht : t ∈ D) (x : AsymptoticVector3) :
    grad D s.F t *ᵥ (s.F t *ᵥ x) = dirDerivWithin D 1 s.F t *ᵥ x := by
  rw [grad, mulVec_mulVec, Matrix.mul_assoc, inv_mul_of_det_one (h.det _ ht), mul_one]

theorem child_grad (ha : a ∈ D) (ht : t ∈ D) :
    grad D (s.child a) t = grad D s.F t + vecMulVec (s.N t) (s.K t) := by
  rw [grad, h.dirDerivWithin_child ha ht, h.gradient ha ht, grad]

include ha st

private theorem work (hv : s.Tangent D a ν r v) (hr : RegularOn r D)
    (ht : t ∈ D) {x : AsymptoticVector3} (hx : s.k ⬝ᵥ x = 0) :
    (s.F t *ᵥ v t) ⬝ᵥ (grad D s.F t *ᵥ (s.F t *ᵥ x)) +
      (s.F t *ᵥ x) ⬝ᵥ dirDerivWithin D 1 (fun u => s.F u *ᵥ v u) t +
      x ⬝ᵥ (s.B ν t *ᵥ v t) =
        x ⬝ᵥ dirDerivWithin D 1 r t := by
  have e : EqOn (fun u =>
      (s.F u *ᵥ x) ⬝ᵥ (s.F u *ᵥ v u) + x ⬝ᵥ (s.B ν t *ᵥ intervalIntegral a u v))
      (fun u => x ⬝ᵥ r u) D := fun _ hu => by
    dsimp only
    rw [st _ ht _ hu x _ hx (h.intervalIntegral_tan ha hu hv.reg.ni hv.tan), ← hv.test _ hu x hx,
      dotProduct_add, G_dot]
  -- Differentiate the tangent equation in this form (with skew
  -- coefficient frozen, which "Still" allows under the pairing).
  have d := cds_congr e ht [1]
  have hx' : RegularOn (fun _ => x) D := .const _
  have hf := h.reg.mulVec hx'
  have hu := h.reg.mulVec hv.reg
  have hb : RegularOn (fun _ => s.B ν t) D := .const _
  have hi := h.prim_reg ha hv.reg
  have cy := (hb.mulVec hi).cdr h.unique ht
  have cx := hx'.cdr h.unique ht
  rw [cds_singleton, cds_singleton,
    ((hf.dot hu).cdr h.unique ht).dirDerivWithin_add ((hx'.dot (hb.mulVec hi)).cdr h.unique ht),
    (hf.cdr h.unique ht).dirDerivWithin_dot (hu.cdr h.unique ht),
    cx.dirDerivWithin_dot cy, cx.dirDerivWithin_dot (hr.cdr h.unique ht),
    (h.reg.cdr h.unique ht).dirDerivWithin_mulVec cx,
      (hb.cdr h.unique ht).dirDerivWithin_mulVec (hi.cdr h.unique ht),
    h.dirDerivWithin_prim ha hv.reg ht, dirDerivWithin_const, dirDerivWithin_const] at d
  rw [h.grad_vec ht, dotProduct_comm]
  simpa using d

theorem bill_odot (hv : s.Tangent D a ν r v) (hr : RegularOn r D)
    (hw : s.Tangent D a ν z w) (hz : RegularOn z D) (ht : t ∈ D) :
    bill D (grad D s.F) (fun t => DifferentialLayer.odot (s.F t *ᵥ v t) (s.F t *ᵥ w t)) t =
      2 * (w t ⬝ᵥ dirDerivWithin D 1 r t + v t ⬝ᵥ dirDerivWithin D 1 z t) := by
  -- Use the two tangent equations differentiated against one
  -- another's instantaneous velocities. The skew terms cancel.
  have hv' := h.work ha st hv hr ht (hw.tan _ ht)
  have hw' := h.work ha st hw hz ht (hv.tan _ ht)
  have neg : v t ⬝ᵥ (s.B ν t *ᵥ w t) = -(w t ⬝ᵥ (s.B ν t *ᵥ v t)) :=
    DB.beta_skew _ _ _
  rw [neg] at hw'
  have fv := h.reg.mulVec hv.reg
  have fw := h.reg.mulVec hw.reg
  simp only [bill, DifferentialLayer.odot, Matrix.mul_add,
    trace_add, trace_vecMulVec, trace_pair_outer]
  rw [((fv.dot fw).cdr h.unique ht).dirDerivWithin_add ((fw.dot fv).cdr h.unique ht),
    (fv.cdr h.unique ht).dirDerivWithin_dot (fw.cdr h.unique ht),
    (fw.cdr h.unique ht).dirDerivWithin_dot (fv.cdr h.unique ht),
    dotProduct_comm (dirDerivWithin D 1 _ t) (s.F t *ᵥ w t),
    dotProduct_comm (dirDerivWithin D 1 _ t) (s.F t *ᵥ v t)]
  linear_combination 2 * hv' + 2 * hw'

variable {g : AsymptoticVector3}

theorem bill_square (hv : s.Tangent D a ν (fun _ => g) v) (ht : t ∈ D) :
    bill D (grad D s.F) (fun t => vecMulVec (s.F t *ᵥ v t) (s.F t *ᵥ v t)) t = 0 := by
  have e := h.bill_odot ha st hv (.const _) hv (.const _) ht
  have fv := h.reg.mulVec hv.reg
  unfold DifferentialLayer.odot at e
  rw [bill_add h.unique _ (fv.vecMulVec fv) (fv.vecMulVec fv) ht,
    dirDerivWithin_const, dotProduct_zero, add_zero, mul_zero] at e
  linear_combination e / 2

/-- Energy identity for pointwise transmission with stationary beta. -/
theorem bill_via {T : Op} (p : s.Solver D a ν T)
    (hn : s.Tangent D a ν (fun _ => g) s.n)
    (hS : RegularOn S D) (ht : t ∈ D) :
    bill D (grad D s.F) (s.via T a S) t = bill D (grad D (s.child a)) S t := by
  have hw := p.force h ha hS
  have fw := h.reg.mulVec hw.reg
  have rf : dirDerivWithin D 1 (s.feed a S) t = s.column S t :=
    h.dirDerivWithin_prim ha (h.column_reg hS) ht
  unfold via N
  have hO : RegularOn (fun t => DifferentialLayer.odot
    (s.F t *ᵥ s.n t) (s.F t *ᵥ T (s.feed a S) t)) D :=
    (h.N_reg.vecMulVec fw).add (fw.vecMulVec h.N_reg)
  rw [bill_add h.unique _ hS hO ht,
    h.bill_odot ha st hn (.const _) hw (h.feed_reg ha hS) ht,
    dirDerivWithin_const, dotProduct_zero, zero_add, rf,
      column, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [bill, bill, h.child_grad ha ht, transpose_add, Matrix.add_mul, trace_add, trace_outer_pair,
    mul_add, N, add_assoc]

omit st in
/-- Energy identity for instantaneous stroke. -/
theorem bill_pass (hn : s.Flash D g) (hS : RegularOn S D) (ht : t ∈ D) :
    bill D (grad D s.F) (s.pass a S) t = bill D (grad D (s.child a)) S t :=
  h.bill_via ha (s.still_zero D) (h.solver_zero ha)
    (((s.flat_zero D).tangent_n_iff h ha g).mpr hn) hS ht

end Good
end

/-! ## Planar stresses -/

theorem push_L (hd : (s.F t).det = 1) (v) :
    s.F t *ᵥ s.L t *ᵥ v = projector (s.K t) *ᵥ (s.F t)⁻¹ᵀ *ᵥ v := by
  rw [L, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_of_det_one hd, one_mul, mulVec_mulVec]

/-- Exact transfer law for the axial stress column. For the integral in this
formula, see `Good.feed_dot`; it too only reads that column. -/
theorem pass_axis (hd : (s.F t).det = 1) {d : AsymptoticVector3} (hk : s.k ⬝ᵥ d = 0)
    (hn : (s.F t *ᵥ d) ⬝ᵥ s.N t = 0) :
    (s.pass a S t)ᵀ *ᵥ (s.F t *ᵥ d) =
      (S t)ᵀ *ᵥ (s.F t *ᵥ d) + (d ⬝ᵥ s.feed a S t) • s.N t := by
  have hw := test_L hd hk (s.feed a S t)
  rw [G_dot, dotProduct_comm] at hw
  rw [pass, via, instant, DifferentialLayer.odot, transpose_add, transpose_add, transpose_vecMulVec,
    transpose_vecMulVec, add_mulVec, add_mulVec, GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    dotProduct_comm (s.N _), hn, hw, zero_smul, zero_add]

namespace Good

variable (h : s.Good D) (ha : a ∈ D) {d : AsymptoticVector3}
include h ha

theorem feed_dot (hS : NearlyInternalOn S D) (ht : t ∈ D) (d : AsymptoticVector3) :
    d ⬝ᵥ s.feed a S t = intervalIntegral a t (fun u => s.K u ⬝ᵥ (S u)ᵀ *ᵥ (s.F u *ᵥ d)) := by
  rw [feed, dot_intervalIntegral d ((h.column_ni hS).mono (h.ord.uIcc_subset ha ht))]
  refine intervalIntegral_congr (fun u _ => ?_)
  rw [column, dotProduct_transpose_mulVec, dotProduct_comm, ← dotProduct_transpose_mulVec]

theorem feed_plane (hS : NearlyInternalOn S D)
    (hp : ∀ u ∈ D, (S u)ᵀ *ᵥ (s.F u *ᵥ d) = 0) (ht : t ∈ D) :
    d ⬝ᵥ s.feed a S t = 0 := by
  rw [h.feed_dot ha hS ht]
  refine intervalIntegral_eq_zero_of_uIcc fun u hu => ?_
  rw [hp _ (h.ord.uIcc_subset ha ht hu), dotProduct_zero]

theorem pass_plane (hk : s.k ⬝ᵥ d = 0) (hS : NearlyInternalOn S D)
    (hp : ∀ u ∈ D, (S u)ᵀ *ᵥ (s.F u *ᵥ d) = 0)
    (ht : t ∈ D) (hn : (s.F t *ᵥ d) ⬝ᵥ s.N t = 0) :
    (s.pass a S t)ᵀ *ᵥ (s.F t *ᵥ d) = 0 := by
  rw [pass_axis (h.det _ ht) hk hn, h.feed_plane ha hS hp ht, hp _ ht, zero_smul, add_zero]

theorem pass_symm_plane (hk : s.k ⬝ᵥ d = 0) (hS : NearlyInternalOn S D)
    (hs : ∀ u ∈ D, (S u)ᵀ = S u)
    (hp : ∀ u ∈ D, S u *ᵥ (s.child a u *ᵥ d) = 0)
    (ht : t ∈ D) (hn : (s.F t *ᵥ d) ⬝ᵥ s.N t = 0) :
    (s.pass a S t)ᵀ = s.pass a S t ∧ s.pass a S t *ᵥ (s.F t *ᵥ d) = 0 := by
  have es : (s.pass a S t)ᵀ = s.pass a S t := s.via_symm _ _ (hs _ ht)
  refine ⟨es, ?_⟩
  rw [← es]
  exact h.pass_plane ha hk hS (fun _ hu => by
    rw [hs _ hu, ← s.child_tangent a _ hk, hp _ hu]) ht hn

end Good

theorem via_axial {d : AsymptoticVector3} (hn : d ⬝ᵥ s.N t = 0) (T a S) :
    d ⬝ᵥ (s.via T a S t *ᵥ d) = d ⬝ᵥ (S t *ᵥ d) := by
  rw [via, DifferentialLayer.odot, add_mulVec, add_mulVec,
    GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    dotProduct_comm (s.N t), hn, zero_smul, add_zero, dotProduct_add, dotProduct_smul,
    hn, smul_zero, add_zero]

end

/-! ## Matching strokes -/

structure Match (D : Set 𝓡) (s r : Stroke) : Prop where
  F : EqOn s.F r.F D
  k : s.k = r.k
  n : EqOn s.n r.n D

namespace Match

variable {D : Set 𝓡} {s r : Stroke}

theorem flash (F : EqOn s.F r.F D) (k : s.k = r.k)
    {g} (hs : s.Flash D g) (hr : r.Flash D g) : Match D s r :=
  ⟨F, k, fun t ht => by
    rw [hs t ht, hr t ht]
    simp only [L, Stroke.K, F ht, k]⟩

variable {a : 𝓡} (h : Match D s r) (o : D.OrdConnected) (ha : a ∈ D)
include h o ha

theorem H_eq : EqOn (s.H a) (r.H a) D := by
  intro t ht
  have e : s.l a t = r.l a t := intervalIntegral_congr (h.n.mono (o.uIcc_subset ha ht))
  simp only [H, e, h.k]

theorem child : EqOn (s.child a) (r.child a) D := by
  intro t ht
  rw [Stroke.child, Stroke.child, h.H_eq o ha ht, h.F ht]

theorem pose {μ ν} (rate : EqOn μ ν D) {t} (ht : t ∈ D) :
    (s.child a t, s.rate a μ t) = (r.child a t, r.rate a ν t) := by
  simp only [h.child o ha ht, Stroke.rate, rate ht, h.H_eq o ha ht, N, h.F ht, h.n ht, h.k]

theorem feed (M) : EqOn (s.feed a M) (r.feed a M) D := by
  intro t ht
  exact intervalIntegral_congr fun _
    hb => by simp only [column, Stroke.K, h.F (o.uIcc_subset ha ht hb), h.k]

theorem pass (M) : EqOn (s.pass a M) (r.pass a M) D := by
  intro t ht
  simp only [Stroke.pass, via, instant, h.feed o ha M ht, L, Stroke.K, N, h.F ht, h.n ht, h.k]

theorem carry {M M' t} (ht : t ∈ D) (e : EqOn M M' (uIcc a t)) :
    s.carry a M t = r.carry a M' t := by
  have eq : s.dl a M t = r.dl a M' t := intervalIntegral_congr fun _ hz => by
    have g := o.uIcc_subset ha ht hz
    simp only [dn, L, Stroke.K, N, h.F g, h.n g, h.k, e hz]
  simp only [Stroke.carry, Stroke.K, eq, h.F ht, h.k, e right_mem_uIcc]

end Match

theorem child_idle {D : Set 𝓡} {s : Stroke} {a}
    (idle : EqOn s.n 0 D) (o : D.OrdConnected) (ha : a ∈ D) :
    EqOn (s.child a) s.F D := by
  intro t ht
  have e : s.l a t = 0 := intervalIntegral_eq_zero_of_uIcc fun _ hu => idle (o.uIcc_subset ha ht hu)
  simp [child, H, e]

theorem pass_idle {s : Stroke} {a t : 𝓡} {M} (hn : s.n t = 0) : s.pass a M t = M t := by
  simp [pass, via, N, hn, DifferentialLayer.odot]

end Stroke
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
