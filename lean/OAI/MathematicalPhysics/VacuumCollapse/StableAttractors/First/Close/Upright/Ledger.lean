module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Positivity by the mixed pole identity

We test the q-component of a balanced 'board'. Two of its sheets
perturb the baseline energy argument; both are approximately thin.
The calculation is given here without analysis of those sheets: we just
rely on the 'Struck' condition on the kick, and 'Corrects' condition
on the energy correction. The board then has skew principal component
and almost nonnegative Weyl component.

The patch forces any unit test vector violating positivity
to have very small image under the principal
symbol L. We would be near null, and after expanding the thin terms, there
is only one dangerous contribution: a multiple of a derivative dL. Its
argument is built from background-hit and energy-correction data, and
is almost tangent to the quadric (by the transport condition in 'Corrects').
A useful incarnation of principal-type cancellation follows directly by
differentiating both pole identities, in the given and a transverse direction:
dL is small **modulo left or right multiples of L**.
Since we are testing against near-kernel vectors, this suffices.

Main results: `hot_board`, `cold_board`. See `Board` for the inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

attribute [local instance] Run.curr

open scoped Dominance Est

open Solve
open scoped Matrix.Norms.Elementwise
open Solve.Sheet (test vol)
open Complex (I)

/-! ## Thin sheet algebra -/

section
variable (A : Sheet) (X : Fin 4 → Staff) (q : Staff)

theorem hash_left :
    Sheet.hash (thin X q) A = thin (fun i => X i * A.a)
      (q * A.a + (I / 2) • ∑ i, X i * A.dk i) := by
  simp [thin, Sheet.hash, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, neg_div, Pi.zero_def]

theorem hash_right :
    Sheet.hash A (thin X q) = thin (fun i => A.a * X i)
      (A.a * q + (-I / 2) • ∑ i, A.dk i * X i) := by
  simp [thin, Sheet.hash, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, Pi.zero_def]

theorem star_thin : star (thin X q) = thin (star X) (star q) := by
  simp only [thin, Prod.star_def, star_zero]

theorem test_left (x) : (test x (thin X q) A).q =
    star q * A.a + (I / 2) • ∑ i, star (X i) * A.dk i := by
  rw [test, star_thin, hash_left, Sheet.hash_a]
  simp_rw [Sheet.hash_dk]
  simp [Sheet.q, thin, vol, Sheet.dk, Sheet.a]

theorem vol_thin (x) : Sheet.hash (vol x) (thin X q) = thin X q := by
  rw [hash_right]
  simp [vol, Sheet.dk, Sheet.a]

theorem test_right (x) : (test x A (thin X q)).q =
    star A.a * q + (-I / 2) • ∑ i, star (A.dk i) * X i := by
  rw [test, vol_thin, hash_right]
  rfl

theorem test_sub (x) : (test x A (Sheet.sub q)).q = star A.a * q := by
  simpa using! test_right A 0 q x

end

/-- Everything except the patch contribution. -/
def center (x : X 4) (A B P K C : Sheet) : Staff :=
  (test x B (Sheet.hash K A)).q + (test x C (Sheet.hash (P+K) A)).q

theorem board_q {A B P : Sheet} {p} (h : Nom p A B P) (x K C patch) :
    (board x A B P K C patch).q =
      center x A B P K C + (p.S * patch) • (lamp p.z * lamp p.z) := by
  rw [board, Sheet.test_add, Sheet.hash_subSheet, Sheet.add_q, Sheet.add_q, test_sub,
    h.P0, h.B0, add_right_comm]
  simp [star_smul, smul_smul, center, mul_comm patch]

theorem center_zero (x A B P) : center x A B P 0 0 = 0 := by
  simp [center, test, Sheet.zero_hash, Sheet.hash_zero, Sheet.q]

theorem board_a {A B P K C : Sheet} {p} (h : Nom p A B P) (hk : star K.a = K.a)
    (hc : ∃ r : ℝ, C.a = r • 1) (x patch) :
    star (board x A B P K C patch).a = -(board x A B P K C patch).a := by
  rcases hc with ⟨r, hr⟩
  simp only [board, Sheet.add_a, Sheet.test_a, Sheet.hash_a, Sheet.sub_a, mul_zero, add_zero,
    h.A0, h.B0, h.P0, hr, mul_smul_comm, star_smul, smul_mul_assoc, star_one, one_mul, mul_one,
    star_add, hk, h.starL]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, star_trivial r,
    neg_mul, neg_smul, neg_add]

theorem staff_smul (r : ℝ) (A : Staff) : r • A = (r : ℂ) • A := by simp

/-! ## The expansion against thin sheets -/

/-- Left multiplier for a term proportional to `lamp`. -/
def shift (p : Pad) (X : X 4) (C : Sheet) : Staff :=
  (I * p.a) • star C.q + ∑ i, (-(X i * p.aK i)/2) • 1

/-- Skew contribution (for Hermitian noise `n`). -/
def hum (p : Pad) (n : Staff) : Staff := (p.S * (I * p.a)) • n

/-- Direction tangent to the quadric (approximately, by the transport condition). -/
def way (p : Pad) (h : Hits) (X : X 4) : Plane := (target p h, -X)

section
variable {p : Pad} {A B P : Sheet} (nm : Nom p A B P)

include nm

theorem kick_terms (h n x) :
    (test x B (Sheet.hash (thinK p h n) A)).q =
      hum p n + ∑ i, (p.key i / 2) • riseHit p h i := by
  rw [thinK, hash_left, test_right]
  simp only [nm.Bk, nm.B0, nm.Ak, nm.A0, staff_smul, mul_smul_comm, mul_one, star_smul,
    Complex.star_def, Complex.conj_ofReal, star_one, smul_mul_assoc, one_mul,
    hum, smul_add, Finset.smul_sum, smul_smul, add_assoc, ← Finset.sum_add_distrib,
    ← add_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e := Complex.I_mul_I
  unfold Pad.key
  push_cast
  linear_combination -(p.χ * (p.a * p.SK i - p.S * p.aK i) - p.S * p.a * p.χK i) / 2 * e

omit nm in
theorem add_dk (A B : Sheet) (i) : (A+B).dk i = A.dk i + B.dk i := rfl

theorem correction_terms (h n x X C) :
    (test x (thinC X C) (Sheet.hash (P + thinK p h n) A)).q =
      shift p X C * lamp p.z +
      ∑ i, (-(p.a * X i)/2) • rise p.z (0, axis (StableAttractors.X 4) i) := by
  have za : (thinK p h n).a = 0 := rfl
  have zk (i) : (thinK p h n).dk i = 0 := rfl
  rw [thinC, test_left, shift, add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  simp only [Sheet.hash_a, Sheet.hash_dk, Sheet.add_a, add_dk, za, zk, add_zero, nm.Pk, nm.P0,
    nm.A0, nm.Ak, staff_smul, mul_smul_comm, mul_one, star_smul,
    Complex.star_def, Complex.conj_ofReal,
    star_one, smul_mul_assoc, one_mul, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · congr 1
    push_cast
    linear_combination X i * p.aK i / 2 * Complex.I_mul_I
  · congr 1
    push_cast
    linear_combination p.a * X i / 2 * Complex.I_mul_I

/-- Exact expansion on the thin model. -/
theorem center_thin (res : ∀ i, p.key i = p.a * p.W i) (x h n X C) :
    center x A B P (thinK p h n) (thinC X C) =
      hum p n + shift p X C * lamp p.z + (p.a/2) • rise p.z (way p h X) := by
  have ax : ∑ i, X i • axis (StableAttractors.X 4) i = X := Axes.expansion X
  have w : way p h X =
      (∑ i, p.W i • (h i, 0)) + ∑ i, (-X i) • (0, axis (StableAttractors.X 4) i) := by
    apply Prod.ext <;> simp [way, target, Prod.fst_sum, Prod.snd_sum, ax]
  rw [center, kick_terms nm, correction_terms nm, add_add_add_comm, w, map_add, smul_add]
  simp only [res, riseHit, map_sum, map_smul, Finset.smul_sum, smul_smul,
    div_mul_eq_mul_div, mul_neg, neg_div]

end

theorem hum_skew (p) {n} (hn : star n = n) : star (hum p n) = -hum p n := by
  simp [hum, star_smul, hn]

/-- Mixed pole identity. -/
theorem mixed {z} (hz : z ∈ zone) {w : Plane} (hw : w.1.Symm) :
    let t := (0, dualRay z)
    rise z w =
      grad z w • rise z t - lamp z * (wash z w * rise z t) +
        (rise z w * wash z t) * lamp z := by
  intro t
  have nw : rise z w * reflPole z + lamp z * wash z w = grad z w • 1 :=
    (principal_pole_variation z.2 w.2 hz.1 hz.2 hw).1
  have nt : reflPole z * rise z t + wash z t * lamp z = grad z t • 1 :=
    (principal_pole_variation z.2 t.2 hz.1 hz.2 (h := 0) (fun _ _ => rfl)).2
  rw [show grad z t = 1 from vert_unit hz, one_smul] at nt
  conv_lhs => rw [← mul_one (rise z w), ← nt]
  rw [mul_add, ← mul_assoc, eq_sub_of_add_eq nw, sub_mul, smul_mul_assoc, one_mul,
    mul_assoc, mul_assoc]

theorem way_sym (p : Pad) {h : Hits} (sym : ∀ i, (h i).Symm) (X) : (way p h X).1.Symm := by
  intro i j
  simp only [way, target, Finset.sum_apply, Pi.smul_apply, sym _ i j]

/-! ## Forms -/

open Solve.StaffForm

theorem skew {A} (h : star A = -A) (v) : qeval v A = 0 := by
  have e := qeval_star v A
  rw [h, map_neg] at e
  linarith

theorem norm_sq_le_size (v) : ‖v‖ ^ 2 ≤ size v := by
  rw [← Real.le_sqrt (norm_nonneg _) (size_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.le_sqrt (norm_nonneg _) (size_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Skew principal component, approximately positive Weyl component. -/
@[expose] public def Valid (r : ℝ) (S : Sheet) : Prop :=
  star S.a = -S.a ∧ ∀ v, -r * size v ≤ qeval v S.q

theorem valid {r : ℝ} {S : Sheet} (ha : star S.a = -S.a)
    (hq : ∀ v, ‖v‖ = 1 → -r * size v ≤ qeval v S.q) : Valid r S := by
  refine ⟨ha, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, size, qeval_zero]
  have hv := norm_pos_iff.mpr hv
  have h := hq (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_cancel₀ hv.ne'])
  rwa [qeval_smul, size_scale, mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at h

/-- Cold case: only the patch, positive. -/
public theorem cold_board {A B P} {p} (nm : Nom p A B P)
    (pos : 0 ≤ p.S) (x) {patch} (nn : 0 ≤ patch) {r} (hr : 0 ≤ r) :
    Valid r (board x A B P 0 0 patch) := by
  refine ⟨board_a nm (star_zero _) ⟨0, (zero_smul ..).symm⟩ _ _, fun v => ?_⟩
  rw [board_q nm, center_zero, zero_add, map_smul, smul_eq_mul, qeval_square _ _ nm.starL]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (size_nonneg _)).trans
    (mul_nonneg (by positivity) (size_nonneg _))

/-! ## Costs -/

variable [Run]

section
variable {r s : ℋ ℝ}

theorem cost2 {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) {u : ℋ E} {v : ℋ F}
    (hu : N.g.Dom u r) (hv : N.g.Dom v s) : N.g.Dom (L u v) (r*s) :=
  hu.bilinear hv (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

theorem mul_cost {A B : ℋ Staff} (ha : N.g.Dom A r) (hb : N.g.Dom B s) :
    N.g.Dom (A*B) (r*s) :=
  cost2 (LinearMap.mul ℝ Staff) ha hb

theorem mv_cost {A : ℋ Staff} {v : ℋ StaffForm.Vec} (ha : N.g.Dom A r) (hv : N.g.Dom v s) :
    N.g.Dom (A.mulVec v) (r*s) :=
  cost2 (E := Staff) (F := StaffForm.Vec) (G := StaffForm.Vec) (Matrix.mulVecBilin ℝ ℝ) ha hv

theorem hash_cost {A B : ℋ Sheet} (ha : N.g.Dom A r) (hb : N.g.Dom B s) :
    N.g.Dom (Sheet.hash A B) (r*s) :=
  cost2 Sheet.hashLM ha hb

theorem star_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [StarAddMonoid E] [StarModule ℝ E]
    {A : ℋ E} (ha : N.g.Dom A r) : N.g.Dom (star A) r :=
  ha.clm (LinearMap.toContinuousLinearMap (starLinearEquiv ℝ).toLinearMap)

theorem pair_cost {v w : ℋ StaffForm.Vec} (hv : N.g.Dom v r) (hw : N.g.Dom w s) :
    N.g.Dom (star v ⬝ᵥ w).re (r*s) :=
  ((star_cost hv).dot hw).clm Complex.reCLM

theorem vol_cost (x : ℋ (X 4)) : N.g.Dom (vol x) 1 := by
  refine sheet_cost (.const _) (fun i => ?_) (fun _ => .zero) .zero
  have h : N.g.Dom (x i / len x) 1 := by
    apply Gauge.Dom.of_le
    apply Ev.all
    intro
    by_cases hx : len x = 0
    · simp [hx]
    rw [abs_one, norm_div, Real.norm_of_nonneg (len_nonneg _), div_le_one
      (lt_of_le_of_ne (len_nonneg _) (Ne.symm hx))]
    exact norm_apply_le_len ..
  simp only [mul_div_assoc]
  est
  dominance only

theorem bill (x : ℋ (X 4)) {A B : ℋ Sheet} (ha : N.g.Dom A r) (hb : N.g.Dom B s) :
    N.g.Dom (test x A B).q (r*s) :=
  (hash_cost (star_cost ha) (hash_cost (vol_cost x) hb)).snd.snd.snd.trans (by dominance only)

theorem form_cost {A : ℋ Staff} {v : ℋ StaffForm.Vec} (ha : N.g.Dom A r) (hv : N.g.Dom v 1) :
    N.g.Dom (qeval v A) r :=
  (pair_cost hv (mv_cost ha hv)).trans (by dominance only)

end

omit [Run] in
theorem center_diff (x A B P K C K' C') :
    center x A B P K C - center x A B P K' C' =
      (test x B (Sheet.hash (K-K') A)).q +
      ((test x C' (Sheet.hash (K-K') A)).q +
       (test x (C-C') (Sheet.hash (P+K) A)).q) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = K'+k := ⟨_, (add_sub_cancel K' K).symm⟩
  obtain ⟨c, rfl⟩ : ∃ c, C = C'+c := ⟨_, (add_sub_cancel C' C).symm⟩
  rw [add_sub_cancel_left, add_sub_cancel_left, center, center, Sheet.add_test, Sheet.add_hash,
    Sheet.test_add, Sheet.add_q, Sheet.add_q]
  generalize test x c _ = D
  rw [← add_assoc P, Sheet.add_hash _ k, Sheet.test_add, Sheet.add_q]
  abel

variable {η : ℝ} {p : ℋ Pad} {A B P K C : ℋ Sheet}

theorem center_approx (pos : 0 < η) (ns : SlowSheets p A B P) (hk : N.g.Dom K 1)
    (hc : N.g.Dom C (powN (2*η))) {K' C' : ℋ Sheet}
    (dk : N.g.Dom (K-K') (powN (-10*η))) (dc : N.g.Dom (C-C') (powN (-10*η)))
    (x : ℋ (X 4)) :
    N.g.Dom (center x A B P K C - center x A B P K' C') (powN (-8*η)) := by
  have hc' : N.g.Dom C' (powN (2*η)) := by
    simpa using hc.sub (dc.trans (powN_dom (by linarith only [pos])))
  have h := hash_cost dk ns.A
  simp only [center_diff]
  refine ((bill x ns.B h).trans ?_).add (((bill x hc' h).trans ?_).add
    ((bill x dc (hash_cost (ns.P.add hk) ns.A)).trans ?_))
  all_goals dominance only [pos, N_facts]

theorem center_cost (pos : 0 < η) (ns : SlowSheets p A B P) (hk : N.g.Dom K 1)
    (hc : N.g.Dom C (powN (2*η))) (x : ℋ (X 4)) :
    N.g.Dom (center x A B P K C) (powN (2*η)) := by
  refine ((bill x ns.B (hash_cost hk ns.A)).trans ?_).add
    ((bill x hc (hash_cost (ns.P.add hk) ns.A)).trans ?_)
  all_goals dominance only [pos, N_facts]

theorem shift_cost (tun : Tuned p) (hc : N.g.Dom C (powN (2*η))) {X : ℋ (X 4)}
    (hx : N.g.Dom X (powN (2*η))) : N.g.Dom (shift p X C) (powN (2*η)) := by
  have pa : N.g.Dom (fun [Cur] => (p.a : ℂ)) 1 := tun.a.clm Complex.ofRealCLM
  simp only [shift, div_eq_mul_inv]
  est [tun.aK, star_cost hc.snd.snd.snd]
  dominance only

/-! ## Testing near characteristic vectors -/

/-- Approximate unit kernel vector. -/
structure Probe (η : ℝ) (p : ℋ Pad) (v : ℋ StaffForm.Vec) : Prop extends Tuned p where
  η_pos : 0 < η
  unit : Ev (‖v‖ = 1)
  small : N.g.Dom ((lamp p.z).mulVec v) (powN (-3*η))

namespace Probe

variable {v : ℋ StaffForm.Vec} (pv : Probe η p v)
include pv

theorem cost : N.g.Dom v 1 :=
  .of_le (pv.unit.mono fun h => by rw [h, abs_one])

theorem quad_small : N.g.Dom (quad p.z) (powN (-3*η)) := by
  refine ((mv_cost pv.safe.pole_cost pv.small).trans (by dominance only)).mono_left ?_
  evt [pv.unit, pv.safe.mem] with hv hz
  have pole : reflPole p.z * lamp p.z = quad p.z • 1 :=
    (principal_pole _ hz.1 hz.2).2
  rw [Matrix.mulVec_mulVec, pole, Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, hv, mul_one]

theorem keys : Ev (∀ i, p.key i = p.a * p.W i) := by
  have hb : Ev (0 < bank) := Ev.all bank_pos
  have hq : Ev (|quad p.z| ≤ bank⁻¹) := by
    dominance only [hb, pv.quad_small, pv.η_pos, bank_cost, N_facts]
  evt [pv.resonate, hq] with hs hq
  exact hs hq

theorem right {M : ℋ Staff} (hm : N.g.Dom M (powN (2*η))) :
    N.g.Dom (qeval v (M * lamp p.z)) (powN (-η/10)) := by
  simp only [qeval_apply, ← Matrix.mulVec_mulVec]
  exact (pair_cost pv.cost (mv_cost hm pv.small)).trans (by dominance only [pv.η_pos, N_facts])

theorem left {M : ℋ Staff} (hm : N.g.Dom M (powN (2*η))) :
    N.g.Dom (qeval v (lamp p.z * M)) (powN (-η/10)) := by
  refine ((pair_cost pv.small (mv_cost hm pv.cost)).trans
    (by dominance only [pv.η_pos, N_facts])).congr ?_
  evt [pv.safe.mem] with hz
  have hh : star (lamp p.z) = lamp p.z := principal_star _ hz.1
  rw [qeval_apply, ← Matrix.mulVec_mulVec, dot_move (lamp _), hh]

/-- Near-tangent variations are small when compressed. -/
theorem tangent {w : ℋ Plane} (sym : Ev w.1.Symm)
    (nw : N.g.Dom w (powN (2*η)))
    (dq : N.g.Dom (grad p.z w) (powN (-η/10))) :
    N.g.Dom (qeval v (rise p.z w)) (powN (-η/10)) := by
  have nt : N.g.Dom ((0 : Mat 4), dualRay p.z) 1 := .prodMk .zero pv.safe.dual_cost
  have ht := pv.safe.lamp_der nt
  have l := pv.left ((mul_cost (pv.safe.pole_der nw) ht).trans (by dominance only))
  have r := pv.right ((mul_cost (pv.safe.lamp_der nw) (pv.safe.pole_der nt)).trans
    (by dominance only))
  have f := form_cost (r := powN (-η/10)) ((dq.smul ht).trans (by dominance only)) pv.cost
  refine ((f.sub l).add r).congr ?_
  evt [sym, pv.safe.mem] with sym hz
  rw [← map_sub, ← map_add, ← mixed hz sym]

variable {X : ℋ (X 4)} {h : ℋ Hits}
    (hk : Struck η p h K) (hc : Corrects η p h C X)

include hk hc

theorem transport_form :
    N.g.Dom ((p.a / 2) * qeval v (rise p.z (way p h X))) (powN (-η/10)) := by
  have a : N.g.Dom (p.a / 2) 1 := by dominance only [pv.a]
  refine (a.mul (pv.tangent ?_ ?_ ?_)).trans (by dominance only)
  · have s : Ev (∀ i, (h i).Symm) := Ev.forall_finite.mpr hk.sym
    exact s.mono fun hi => way_sym p hi X
  · unfold way target
    refine Gauge.Dom.prodMk ?_ hc.bounded.neg
    est [hk.bounded, pv.W]
    dominance only [pv.η_pos, N_facts]
  · refine hc.transport.neg.congr ?_
    evt [pv.safe.mem] with hz
    rw [show way p h X = (target p h, 0) - (0, X) by ext <;> simp [way],
      map_sub, vert hz.1, neg_sub]

/-- Sharp error bound for the non-patch terms (on such vectors). -/
theorem sharp (ns : SlowSheets p A B P) (x : ℋ (StableAttractors.X 4)) :
    N.g.Dom (qeval v (center x A B P K C)) (powN (-η/10)) := by
  obtain ⟨n, hn, hk'⟩ := hk.approx
  have err := form_cost (center_approx pv.η_pos ns hk.size hc.size hk' hc.approx x) pv.cost
  have sh := pv.right (shift_cost pv.toTuned hc.size hc.bounded)
  refine ((err.trans ?_).add (sh.add (pv.transport_form hk hc))).congr ?_
  · exact powN_dom (by linarith only [pv.η_pos])
  · evt [ns.exact_eq, pv.keys, hn] with nm keys hn
    rw [map_sub, center_thin nm keys, map_add, map_add, map_smul, smul_eq_mul,
      skew (hum_skew _ hn), zero_add, sub_add_cancel]

end Probe

/-! ## Patch and positivity -/

theorem patch_gain (tun : Tuned p) {w : ℋ StaffForm.Vec} {f : ℋ ℝ}
    (hf : N.g.Dom f (powN (2*η))) (h : Ev (f + p.S * powN (8*η) * size w < 0)) :
    N.g.Dom w (powN (-3*η)) := by
  have a : Ev (bank⁻¹ * powN (8*η) * ‖w‖^2 ≤ |f|) := by
    evt [tun.pos, h] with pos h
    have := powN_pos (8*η)
    have sp := (inv_pos.mpr bank_pos).trans_le pos
    calc
      _ ≤ p.S * powN (8*η) * size w := by gcongr; exact norm_sq_le_size w
      _ ≤ -f := by linarith only [h]
      _ ≤ _ := neg_le_abs _
  have hb : Ev (0 < bank) := Ev.all bank_pos
  apply Gauge.Dom.of_norm
  dominance only [hb, bank_cost, a, hf, N_facts]

section
variable {h : ℋ Hits} {X : ℋ (X 4)} (pos : 0 < η)
    (tun : Tuned p) (ns : SlowSheets p A B P) (hk : Struck η p h K)
    (hc : Corrects η p h C X) (x : ℋ (StableAttractors.X 4))

include pos tun ns hk hc

theorem hot_form (v : ℋ StaffForm.Vec) (uv : Ev (‖v‖ = 1)) :
    Ev (-powN (-η/1000) * size v ≤ qeval v (center x A B P K C) +
      p.S * powN (8*η) * size ((lamp p.z).mulVec v)) := by
  let f : ℋ ℝ := qeval v (center x A B P K C)
  let w : ℋ StaffForm.Vec := (lamp p.z).mulVec v
  by_cases neg : Ev (f + p.S * powN (8*η) * size w < 0)
  · have weak : N.g.Dom f (powN (2*η)) :=
      form_cost (center_cost pos ns hk.size hc.size x)
        (.of_le (uv.mono fun hv => by rw [hv, abs_one]))
    have pv : Probe η p v := ⟨tun, pos, uv, patch_gain tun weak neg⟩
    have sharp : N.g.Dom f (powN (-η/10)) := pv.sharp hk hc ns x
    have bound : Ev (|f| ≤ powN (-η/1000)) := by dominance only [pos, sharp, N_facts]
    evt [bound, uv, tun.pos] with bound uv pos
    have sp := (inv_pos.mpr bank_pos).trans_le pos
    have vv : 1 ≤ size v := by simpa only [uv, one_pow] using norm_sq_le_size v
    calc
      _ ≤ -powN (-η/1000) := by
        rw [neg_mul, neg_le_neg_iff]
        exact le_mul_of_one_le_right (powN_pos _).le vv
      _ ≤ f := (abs_le.mp bound).1
      _ ≤ _ := le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg sp.le (powN_pos _).le) (size_nonneg _))
  · evt [Ev.not_iff.mpr neg] with nn
    rw [neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg (powN_pos _).le (size_nonneg _))).trans (le_of_not_gt nn)

/-- High-frequency board bound. -/
public theorem hot_board :
    Ev (Valid (powN (-η/1000)) (board x A B P K C (powN (8*η)))) := by
  have hf : Ev (∀ v, ‖v‖ = 1 → -powN (-η/1000) * size v ≤ qeval v (center x A B P K C) +
      p.S * powN (8*η) * size ((lamp p.z).mulVec v)) :=
    Ev.forall_imp.mpr (hot_form pos tun ns hk hc x)
  evt [ns.exact_eq, hk.herm, hc.central, hf] with nm hk hc hf
  refine valid (board_a nm hk hc _ _) fun v hv => ?_
  rw [board_q nm, map_add, map_smul, smul_eq_mul, qeval_square _ _ nm.starL]
  exact hf v hv

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright
