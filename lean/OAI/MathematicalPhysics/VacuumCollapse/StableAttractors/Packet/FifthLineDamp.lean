module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineMatrixODE
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- end internal

/-!
# Central transport damping

For packet flights from both senders to slots and detectors, use the subprincipal
matrix in the Weyl envelope equations on a **central ray**. The marker from
`Third.Packet.Glass` is triangular; here bound the corresponding propagator
(on the full positive branch, and diagonal blocks separately). The physical
block is neutral after unit-rate adjustment; the constraint and gauge blocks
have damping to spare.

See EPacket, PLine, QLine.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

noncomputable section

open scoped VDom

open Ep (K)
open ER PS Set
open scoped Matrix.Norms.Elementwise

@[expose] public section

/-- Central matrix ODE, after unit-rate adjustment. -/
def Glass.central (G : Glass) (z : ℝ → Z4) (t : ℝ) : Matrix BIndex BIndex ℝ :=
  G.turn (z t) - 1

/-- Pointwise damping conditions along a ray segment. The nominal physical
scale rate is −1. On each subsegment redshift/blueshift is bounded by
unit-rate exponential up to subpowers. -/
structure Damped (G : ℋ Glass) (z : ℋ (ℝ → Z4)) (s t : ℋ ℝ) : Prop where
  width : K.Bd 0 (t - s)
  path : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (HasDerivAt z (G.path (z r)) r)
  reg : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (G.Reg (z r))
  scale : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (Raw.z (G.fr.a (z r).1) = -dtCov)
  norms : ∃ N : ℋ (X 4 → Norms), ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
    Ev (G.fr.Damped G.g N (z r).1) ∧ Ev (DifferentiableAt ℝ N (z r).1) ∧
      K.Bd 0 (N (z r).1) ∧ K.Bd 0 (invTen (N (z r).1).1) ∧ K.Bd 0 (invTen (N (z r).1).2)
  continuity : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
    Ev (ContDiffAt ℝ 0 (G.central z) r)
  ordinary_bound : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ordinary.Dom (G.central z r) 1
  redshift : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) →
    K.Bd 0 (Glass.n (z v) / Glass.n (z u) * Real.exp (-|v-u|))

/-- Subpower estimate for the fundamental solution of the central ODE
and its principal submatrices, with damping in the first and last. -/
structure Gentle (A : ℋ (ℝ → Matrix BIndex BIndex ℝ)) (s t : ℋ ℝ) : Prop where
  continuity : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (ContDiffAt ℝ 0 A r)
  forward : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → Ev (u ≤ v) →
    K.Bd 0 (Ode.matProp A u v)
  short : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → ordinary.Dom (u - v) 1 →
    K.Bd 0 (Ode.matProp A u v)
  phys : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) →
    K.Bd 0 (Ode.matProp (fun r => (A r).submatrix BIndex.y BIndex.y) u v)
  constraint : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → Ev (u ≤ v) →
    K.g.Dom (Ode.matProp (fun r => (A r).submatrix BIndex.c BIndex.c) u v) (Real.exp (-90*(v-u)))
  gauge : ∀ u v : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → Ev (u ≤ v) →
    K.g.Dom (Ode.matProp (fun r => (A r).submatrix BIndex.x BIndex.x) u v) (Real.exp (-90*(v-u)))

end

-- begin internal

/-!
# Central propagator bound

The physical block is a rotation. The strict Lyapunov inequality furnished
by `Frozen.Damped`, with a frequency-power correction, yields exponential
decay for the first and last blocks modulo red/blueshift. Triangularity
then bounds full forward transport by variation of constants.
-/

namespace Damping

open Ode Action.Lyapunov
open scoped Accelerate Matrix

/-! ## Exact central transport -/

variable {ι : Type} [Fintype ι]

/-- Principal submatrix coefficient. -/
def block (A : ℝ → Matrix BIndex BIndex ℝ) (b : ι → BIndex) (r : ℝ) :=
  (A r).submatrix b b

section Exact
open VacuumCollapse.Extensions

variable {G : Glass} {z : ℝ → Z4} {N : X 4 → Norms} {u v r : ℝ}

lemma block_coeff {A : ℝ → Matrix BIndex BIndex ℝ} (h : MatCoeff A u v) (b : ι → BIndex) :
    MatCoeff (block A b) u v :=
  fun _ ht => contDiffAt_matrix.mpr fun i j => contDiffAt_matrix.mp (h _ ht) (b i) (b j)

lemma matProp_deriv [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (h : MatCoeff A u v) (w : ι → ℝ) (hr : r ∈ uIcc u v) :
    HasDerivAt (fun t => matProp A u t *ᵥ w) (A r *ᵥ matProp A u r *ᵥ w) r := by
  rw [Matrix.mulVec_mulVec]
  exact (h.mono left_mem_uIcc hr).deriv_right.mulVec_const _

omit [Fintype ι] in
lemma block_eq [DecidableEq ι] {b : ι → BIndex} (hb : Function.Injective b) :
    block (G.central z) b r = (G.turn (z r)).submatrix b b - 1 := by
  rw [← Matrix.submatrix_one b hb]; rfl

structure At (G : Glass) (z : ℝ → Z4) (N : X 4 → Norms) (r : ℝ) : Prop where
  path : HasDerivAt z (G.path (z r)) r
  reg : G.Reg (z r)
  scale : Raw.z (G.fr.a (z r).1) = -dtCov
  damp : G.fr.Damped G.g N (z r).1
  diff : DifferentiableAt ℝ N (z r).1

lemma At.gain (h : At G z N r) : G.gain (z r) = 1 := by
  rw [Glass.gain, h.scale, neg_dotProduct, neg_neg, dtCov, single_dotProduct, one_mul]
  rfl

lemma injY : Function.Injective BIndex.y :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

lemma physical (ha : ∀ t ∈ uIcc u v, At G z N t) (hc : MatCoeff (G.central z) u v)
    (i j : Fin 2) :
    |matProp (block (G.central z) BIndex.y) u v i j| ≤ 1 := by
  let A := block (G.central z) BIndex.y
  let w t := matProp A u t *ᵥ Pi.single j (1 : ℝ)
  let f t := (w t 0)^2 + (w t 1)^2
  have deriv (t) (ht : t ∈ uIcc u v) : HasDerivAt f 0 t := by
    have dw : HasDerivAt w (A t *ᵥ w t) t :=
      matProp_deriv (block_coeff hc BIndex.y) _ ht
    unfold A at dw
    rw [block_eq injY, (ha t ht).reg.turn_yy, Matrix.sub_mulVec,
      Glass.turnY_mul, (ha t ht).gain, one_smul, Matrix.one_mulVec, add_sub_cancel_right] at dw
    refine (((hasDerivAt_pi.mp dw 0).fun_pow 2).add
      ((hasDerivAt_pi.mp dw 1).fun_pow 2)).congr_deriv ?_
    simp [Raw.ttDrift]
    ring
  have eq : f v = f u := by
    simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (C := 0)
      (fun _ ht => (deriv _ ht).hasDerivWithinAt) (by simp) (convex_Icc ..)
      left_mem_uIcc right_mem_uIcc
  have h : (w v 0)^2 + (w v 1)^2 = 1 := eq.trans (by fin_cases j <;> simp [f, w])
  suffices |w v i| ≤ 1 by simpa [w, A] using this
  rw [← abs_one, ← sq_le_sq]
  rw [one_pow, ← h]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

def index : Side → Fin 4 → BIndex
| .c => BIndex.c
| .x => BIndex.x

/-- Frequency correction for a damping block. -/
def weight : Side → Z4 → ℝ
| .c => Glass.n
| .x => fun p => (Glass.n p)⁻¹

def rate (G : Glass) : Side → Z4 → ℝ
| .c => G.nRate
| .x => fun p => -G.nRate p

variable (j : Side)

lemma index_inj : Function.Injective (index j) := by
  cases j
  · exact fun _ _ h => Sum.inl.inj h
  · exact fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

lemma At.weight_pos (h : At G z N r) : 0 < weight j (z r) := by
  cases j
  · exact h.reg.cone
  · exact inv_pos.mpr h.reg.cone

lemma At.weight_deriv (h : At G z N r) :
    HasDerivAt (fun t => weight j (z t)) (weight j (z r) * rate G j (z r)) r := by
  have dn : HasDerivAt (fun t => Glass.n (z t)) (G.D Glass.n (z r)) r := by
    have : DifferentiableAt ℝ Glass.n (z r) :=
      (differentiableAt_pi.mp
        (show DifferentiableAt ℝ Prod.snd (z r) from differentiableAt_snd) 0).neg
    exact this.hasFDerivAt.comp_hasDerivAt _ h.path
  cases j
  · rw [weight, rate, Glass.nRate, mul_div_cancel₀ _ h.reg.cone.ne']
    exact dn
  · refine (dn.inv h.reg.cone.ne').congr_deriv ?_
    simp only [weight, rate, Glass.nRate]
    ring

lemma At.block (h : At G z N r) (w : X 4) :
    block (G.central z) (index j) r *ᵥ w =
    (G.speed (z r))⁻¹ • j.drift G.fr G.g (z r).1 (G.cov (z r)) w - rate G j (z r) • w := by
  rw [block_eq (index_inj _), Matrix.sub_mulVec, Matrix.one_mulVec]
  cases j
  · rw [index, h.reg.turn_cc, Glass.turnC_mul, h.gain, sub_smul, one_smul]
    simp only [rate, Side.drift, Glass.inv]
    abel
  · rw [index, h.reg.turn_xx, Glass.turnX_mul, h.gain, add_smul, one_smul]
    simp only [rate, Side.drift, Glass.inv, neg_smul]
    abel

/-- After weighting, only the principal block drift remains. -/
lemma At.corrected (h : At G z N r) {b : ℝ → X 4}
    (hb : HasDerivAt b (Damping.block (G.central z) (index j) r *ᵥ b r) r) :
    let W t := weight j (z t) • b t
    HasDerivAt W ((G.speed (z r))⁻¹ • j.drift G.fr G.g (z r).1 (G.cov (z r)) (W r)) r := by
  apply ((h.weight_deriv j).smul hb).congr_deriv
  rw [← Matrix.mulVec_smul, h.block j, smul_smul, mul_comm (rate ..), sub_add_cancel]

lemma At.velocity (h : At G z N r) :
    let u := invTen (G.g (z r).1)
    let k := Raw.mv u (G.cov (z r))
    Raw.quad u (G.cov (z r)) = 0 ∧ k 0 ≠ 0 ∧ HasDerivAt (fun t => (z t).1) ((k 0)⁻¹ • k) r := by
  refine ⟨h.reg.quad, h.reg.speed_pos.ne', ?_⟩
  have d : HasDerivAt (fun t => (z t).1) (G.path (z r)).1 r :=
    (ContinuousLinearMap.fst ℝ (X 4) (X 3)).hasFDerivAt.comp_hasDerivAt _ h.path
  rw [h.reg.path_fst] at d
  exact d

lemma quad_smul (a : ℝ) (M : Ten ℝ) (w : X 4) :
    Raw.quad M (a • w) = a^2 * Raw.quad M w := by
  rw [Raw.quad, Glass.bil_smul₂, ← mul_assoc, ← sq]
  rfl

def factor (z : ℝ → Z4) (j : Side) (u v : ℝ) :=
  Real.exp (-100 * (v-u)) * (weight j (z u) / weight j (z v))

lemma drop (ha : ∀ t ∈ uIcc u v, At G z N t) (hc : MatCoeff (G.central z) u v)
    (huv : u ≤ v) (i l : Fin 4) :
    2 * |matProp (block (G.central z) (index j)) u v i l| ≤
      factor z j u v * (j.norm (N (z u).1) s(l, l) + invTen (j.norm (N (z v).1)) s(i, i)) := by
  have decay := fun t ht => Action.decay_of_strict (ha t ht).damp
  have pos : Mat.PosDef (unpack (j.norm (N (z v).1))) := by
    cases j
    · exact (decay _ right_mem_uIcc).pos.2
    · exact (decay _ right_mem_uIcc).pos.1
  have hv := (ha _ right_mem_uIcc).weight_pos j
  apply Action.drop_entry pos _ _ _ (mul_pos (Real.exp_pos _)
    (div_pos ((ha _ left_mem_uIcc).weight_pos j) hv))
  intro w
  let W r := weight j (z r) • (matProp (block (G.central z) (index j)) u r *ᵥ w)
  have h := Action.Lyapunov.drop (W := W) (x := fun t => (z t).1)
    (ξ := fun t => G.cov (z t)) j huv
    (fun t ht => by
      obtain ⟨a, b, c⟩ := (ha t ht).velocity
      exact ⟨a, b, c.hasDerivWithinAt⟩)
    (fun t ht => (ha t ht).diff) decay
    (fun t ht => ((ha t ht).corrected j
      (matProp_deriv (block_coeff hc (index j)) w ht)).hasDerivWithinAt)
  unfold W at h
  rw [quad_smul, quad_smul, matProp_self, Matrix.one_mulVec, ← mul_assoc, ← mul_pow] at h
  rw [← mul_div_assoc, div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hv), mul_comm]
  exact h

end Exact

/-! ## Bounds for the diagonal blocks -/

lemma matrix {M : ℋ (Matrix ι ι ℝ)} {a : ℋ ℝ}
    (h : ∀ i l, K.g.Dom (M i l) a) : K.g.Dom M a :=
  Gauge.Dom.pi (y := fun i l => M i l) fun i => .pi (h i)

variable {s t u v r : ℋ ℝ} {G : ℋ Glass} {z : ℋ (ℝ → Z4)}

lemma sub (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t)) (hr : Ev (r ∈ uIcc u v)) :
    Ev (r ∈ uIcc s t) := by
  evt [hu, hv, hr] with hu hv hr
  exact uIcc_subset_uIcc hu hv hr

section

variable (h : Damped G z s t) (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t))
include h hu hv

lemma coeff : Ev (MatCoeff (G.central z) u v) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr => h.continuity _ (sub hu hv hr)

lemma exists_at :
    ∃ N : ℋ (X 4 → Norms), Ev (∀ r ∈ uIcc u v, At G z N r) ∧
      K.g.Dom (N (z u).1) 1 ∧
      ∀ j : Side, K.g.Dom (invTen (j.norm (N (z v).1))) 1 := by
  obtain ⟨N, hn⟩ := h.norms
  refine ⟨N, Ev.forall_iff.mpr (fun r => Ev.imp_iff.mpr fun hr => ?_), ?_, ?_⟩
  · have hh := sub hu hv hr
    evt [h.path _ hh, h.reg _ hh, h.scale _ hh, (hn _ hh).1, (hn _ hh).2.1] with a b c d e
    exact ⟨a, b, c, d, e⟩
  · vdom [(hn _ hu).2.2.1]
  · rintro (_ | _)
    · change K.g.Dom (invTen (N (z v).1).2) 1
      vdom [(hn _ hv).2.2.2.2]
    · change K.g.Dom (invTen (N (z v).1).1) 1
      vdom [(hn _ hv).2.2.2.1]

lemma phys : K.g.Dom (matProp (block (G.central z) BIndex.y) u v) 1 := by
  apply matrix; intro i l
  obtain ⟨_, ha, -⟩ := exists_at h hu hv
  have hi : Ev (|matProp (block (G.central z) BIndex.y) u v i l| ≤ 1) := by
    evt [ha, coeff h hu hv] with a b
    exact physical a b i l
  vdom [hi]

variable (huv : Ev (u ≤ v))
include huv

lemma factor_dom (j : Side) : K.g.Dom (factor z j u v) (Real.exp (-90*(v-u))) := by
  have hr : K.Bd 0 (weight j (z u) / weight j (z v) * Real.exp (-|v-u|)) := by
    cases j
    · simpa only [abs_sub_comm] using! h.redshift v u hv hu
    · simpa only [weight, inv_div_inv] using h.redshift u v hu hv
  have eq : Ev (factor z j u v =
      (weight j (z u) / weight j (z v) * Real.exp (-|v-u|)) * Real.exp (-99*(v-u))) := by
    evt [huv] with huv
    rw [factor, mul_assoc, ← Real.exp_add, abs_of_nonneg (sub_nonneg.mpr huv), mul_comm]
    congr 2
    ring
  have hi : Ev (|Real.exp (-99*(v-u))| ≤ Real.exp (-90*(v-u))) := by
    evt [huv] with huv
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith only [huv]
  vdom [hr, eq, hi]

lemma decay (j : Side) :
    K.g.Dom (matProp (block (G.central z) (index j)) u v) (Real.exp (-90*(v-u))) := by
  apply matrix; intro i l
  obtain ⟨N, ha, nu, nv⟩ := exists_at h hu hv
  have d : Ev (2 * |matProp (block (G.central z) (index j)) u v i l| ≤
      factor z j u v * (j.norm (N (z u).1) s(l, l) + invTen (j.norm (N (z v).1)) s(i, i))) := by
    evt [ha, coeff h hu hv, huv] with a b c
    exact drop j a b c i l
  have ldom : K.g.Dom (j.norm (N (z u).1) s(l, l)) 1 :=
    (nu.clm j.norm).clm (.proj s(l, l))
  have idom : K.g.Dom (invTen (j.norm (N (z v).1)) s(i, i)) 1 :=
    (nv j).clm (.proj s(i, i))
  vdom [d, ldom, idom, factor_dom h hu hv huv j]

lemma decay_bd (j : Side) :
    K.g.Dom (matProp (block (G.central z) (index j)) u v) 1 := by
  have hi : Ev (|Real.exp (-90*(v-u))| ≤ 1) := by
    evt [huv] with huv
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith only [huv]
  vdom [decay h hu hv huv j, hi]

end

/-! ## Full forward transport

Apply a Duhamel formula in each diagonal block, treating already
bounded components as forcing terms.
-/

variable [DecidableEq ι]

section column

variable {A : ℝ → Matrix BIndex BIndex ℝ} {b : ι → BIndex}

def forcing (A : ℝ → Matrix BIndex BIndex ℝ) (b : ι → BIndex)
    (l : BIndex) (u r : ℝ) (i : ι) :=
  ∑ j ∈ (Finset.univ.image b)ᶜ, A r (b i) j * matProp A u r j l

lemma project {u v : ℝ} (hc : MatCoeff A u v)
    (hb : Function.Injective b) (l : BIndex) :
    (fun i => matProp A u v (b i) l) =
      matProp (block A b) u v *ᵥ (fun i => (1 : Matrix _ _ ℝ) (b i) l) +
      ∫ r in u..v, matProp (block A b) r v *ᵥ forcing A b l u r := by
  have dy (j : BIndex) (r) (hr : r ∈ uIcc u v) :
      HasDerivAt (fun r => matProp A u r j l) ((A r * matProp A u r) j l) r :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hc.mono left_mem_uIcc hr).deriv_right j) l
  rw [← matProp_self (A := A) (s := u)]
  refine (block_coeff hc b).duhamel (f := fun r i => matProp A u r (b i) l) ?_ ?_
  · have ca : ContinuousOn (fun r i j => A r i j) (uIcc u v) :=
      fun r hr => (hc r hr).continuousAt.continuousWithinAt
    exact ContinuousOn.intervalIntegrable (continuousOn_pi.mpr fun i =>
      continuousOn_finsetSum _ fun j _ => (continuousOn_pi.mp (continuousOn_pi.mp ca (b i)) j).mul
        (fun r hr => (dy j r hr).continuousAt.continuousWithinAt))
  · intro r hr
    refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.mpr fun i => (dy (b i) r hr).congr_deriv ?_)
    rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl (Finset.univ.image b),
      Finset.sum_image hb.injOn]
    rfl

end column

lemma mv_dom {M : ℋ (Matrix ι ι ℝ)} {x : ℋ (ι → ℝ)}
    (hm : K.g.Dom M 1) (hx : K.g.Dom x 1) : K.g.Dom (M *ᵥ x) 1 := by
  simpa only [mul_one] using!
    (hm.clm (asCLM (ι := ι)).toContinuousLinearMap).eval hx

def Row (G : ℋ Glass) (z : ℋ (ℝ → Z4)) (s t : ℋ ℝ) (k : BIndex) : Prop :=
  ∀ {u v : ℋ ℝ}, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → Ev (u ≤ v) →
    ∀ l, K.g.Dom (matProp (G.central z) u v k l) 1

section

variable (h : Damped G z s t)
include h

/-- Forward induction step on blocks for the full propagator. -/
lemma step {b : ι → BIndex} (hb : Function.Injective b)
    (diag : ∀ {u v : ℋ ℝ}, Ev (u ∈ uIcc s t) → Ev (v ∈ uIcc s t) → Ev (u ≤ v) →
      K.g.Dom (matProp (block (G.central z) b) u v) 1)
    (ind : ∀ j ∉ range b, Row G z s t j ∨ ∀ (g : Glass) a, g.Reg a →
      ∀ i, g.turn a (b i) j = 0)
    (i : ι) : Row G z s t (b i) := by
  intro u v hu hv huv l
  suffices hh : K.g.Dom (fun i => matProp (G.central z) u v (b i) l) 1 from hh.clm (.proj i)
  have size : K.g.Dom (v-u) 1 := by
    have le : Ev (|v-u| ≤ |t-s|) := by
      evt [hu, hv] with hu hv
      exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hu hv)
    vdom [le, h.width]
  refine ((mv_dom (diag hu hv huv)
    (.const (fun i => (1 : Matrix _ _ ℝ) (b i) l))).add
      ((Mass.one size).dom_integral
        (f := fun r => matProp (block (G.central z) b) r v *ᵥ forcing (G.central z) b l u r) ?_)
    ).congr ((coeff h hu hv).mono fun hc => (project hc hb l).symm)
  intro r hr
  have hm := sub hu hv hr
  have hi : Ev (r ∈ Icc u v) := by
    evt [hr, huv] with hr huv
    rwa [uIcc_of_le huv] at hr
  simp only [mul_one]
  refine mv_dom (diag hm hv (hi.mono fun h => h.2)) (Gauge.Dom.pi fun k => ?_)
  unfold forcing
  refine Gauge.Dom.sum _ fun j hj => ?_
  have hj' : j ∉ range b := by simpa using hj
  rcases ind j hj' with row | vanish
  · have ha : K.g.Dom (G.central z r (b k) j) 1 := by
      have ho : K.g.Dom (fun i l => G.central z r i l) 1 := by
        change K.g.Dom (G.central z r) 1
        vdom [h.ordinary_bound r hm]
      exact (ho.clm (.proj (b k))).clm (.proj j)
    vdom [ha, row hu hm (hi.mono fun h => h.1) l]
  · refine (Gauge.Dom.const (0 : ℝ)).congr ?_
    evt [h.reg r hm] with hr
    rw [Glass.central, Matrix.sub_apply, vanish _ _ hr k, Matrix.one_apply,
      ite_eq_right (fun he => hj' ⟨_, he⟩), sub_self, zero_mul]

lemma rows : ∀ j, Row G z s t j := by
  have c : ∀ i, Row G z s t (BIndex.c i) := by
    refine step h (index_inj .c) (fun a b d => decay_bd h a b d .c) ?_
    rintro (j | j | j) hj
    · exact (hj ⟨j, rfl⟩).elim
    · exact .inr fun _ _ h i => Matrix.ext_iff.mpr h.turn_cy i j
    · exact .inr fun _ _ h i => Matrix.ext_iff.mpr h.turn_cx i j
  have y : ∀ i, Row G z s t (BIndex.y i) := by
    refine step h injY (fun a b _ => phys h a b) ?_
    rintro (j | j | j) hj
    · exact .inl (c j)
    · exact (hj ⟨j, rfl⟩).elim
    · exact .inr fun _ _ h i => Matrix.ext_iff.mpr h.turn_yx i j
  have x : ∀ i, Row G z s t (BIndex.x i) := by
    refine step h (index_inj .x) (fun a b d => decay_bd h a b d .x) ?_
    rintro (j | j | j) hj
    · exact .inl (c j)
    · exact .inl (y j)
    · exact (hj ⟨j, rfl⟩).elim
  rintro (j | j | j)
  · exact c j
  · exact y j
  · exact x j

end

end Damping

-- end internal

namespace Damping

open MeasureTheory Ode

/-- Short intervals in either direction. No triangularity or damping needed. -/
public lemma short_matrix {ι : Type} [Fintype ι] [DecidableEq ι] {u v : ℋ ℝ}
    {A : ℋ (ℝ → Matrix ι ι ℝ)} (hw : ordinary.Dom (v-u) 1) (hc : Ev (MatCoeff A u v))
    (ha : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) → ordinary.Dom (A r) 1) :
    K.Bd 0 (matProp A u v) := /-impl-/ by
  apply Scale.Bd.zero_iff.mpr
  have h : Ev (Coeff (fun r => asCLM (A r)) u v) :=
    hc.mono fun hc _ hr =>
      (asCLM (ι := ι)).contDiff.contDiffAt.comp _ (hc _ hr)
  have p := (Mass.one hw).dom_prop h (fun r hr => (ha r hr).clm asCLM.toContinuousLinearMap)
    (.all left_mem_uIcc) (.all right_mem_uIcc)
  exact (p.clm asCLM.symm.toContinuousLinearMap).of_ordinary

end Damping

/-- Central propagator bounds, by blockwise Lyapunov decay after
frequency-weighting, then Duhamel. -/
public theorem Damped.gentle {G : ℋ Glass} {z : ℋ (ℝ → Z4)} {s t : ℋ ℝ}
    (h : Damped G z s t) : Gentle (G.central z) s t := /-impl-/ by
  open Packet.Damping Ode in
  exact {
    continuity := h.continuity
    forward := by
      intro u v hu hv huv
      have d := matrix (fun i l => rows h i hu hv huv l)
      vdom [d]
    short := by
      intro u v hu hv hw
      exact short_matrix (by vdom [hw]) (coeff h hu hv)
        (fun r hr => h.ordinary_bound r (sub hu hv hr))
    phys := by
      intro u v hu hv
      change K.Bd 0 (matProp (block (G.central z) BIndex.y) u v)
      vdom [phys h hu hv]
    constraint := fun _ _ hu hv huv => decay h hu hv huv .c
    gauge := fun _ _ hu hv huv => decay h hu hv huv .x
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
