module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 P6.Esis P4 Plate
open Nat (Primes)
open scoped Real ComplexConjugate _root_.Matrix

section FE

open Complex

variable (E : EC ℚ) (S : Finset Primes) (t : ℕ)

private lemma scale_ne : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

theorem patchL_deriv :
    deriv (E.patchL S) (1-↑(t+1 : ℕ)) =
      (-1)^t * t.factorial / (2*π : ℂ)^t * E.capXi S (-t) := by
  have hu : Differentiable ℂ (fun s : ℂ => (2*π : ℂ)^s) :=
    differentiable_id.const_cpow (Or.inl scale_ne)
  have he : E.patchL S = fun s => (2*π : ℂ)^s * E.capXi S s * (Gamma s)⁻¹ := by
    ext1 s
    rw [patchL, entireL_eq_xi, capXi]
    ring
  rw [he, show (1:ℂ)-↑(t+1 : ℕ) = -t by push_cast; ring,
      (((hu _).hasDerivAt.fun_mul (E.differentiable_capXi S _).hasDerivAt).fun_mul
        (hasDerivAt_invGamma_neg_nat t)).deriv,
      Gamma_neg_nat_eq_zero, _root_.inv_zero, cpow_neg, cpow_natCast]
  ring

theorem patchL_deriv_flip :
    deriv (E.patchL S) (1-↑(t+1 : ℕ)) * (2*π : ℂ)^(2*t+2) =
      (-1)^t * E.rootNumber * E.euler.L (t+1) *
        (∏ q ∈ S, (E.pFactor q (-(t+1)) : ℂ)) *
        E.conductor ^ (t+1) * t.factorial * (t+1).factorial := by
  calc
    _ = (-1)^t * t.factorial * ((2*π : ℂ)^(t+2) * E.capXi S (-t)) := by
      rw [patchL_deriv, show 2*t+2 = t + (t+2) by omega, pow_add _ t (t+2)]
      field_simp [scale_ne]
    _ = _ := by rw [capXi_neg_nat]; ring

theorem patchL_deriv_real :
    (deriv (E.patchL S) (1-↑(t+1 : ℕ)) |>.re : ℂ) =
      deriv (E.patchL S) (1-↑(t+1 : ℕ)) := by
  have hl : conj (E.euler.L (t+1)) = E.euler.L (t+1) := by
    have h := E.eulerCompatible.good.L_pos E.eulerCompatible.isReal
      (x := (t:ℝ)+1) (by linarith [show 0 ≤ (t:ℝ) from Nat.cast_nonneg _])
    push_cast at h
    exact conj_eq_iff_im.mpr h.2.symm
  rw [← conj_eq_iff_re]
  rw [← mul_left_inj' (pow_ne_zero (2*t+2) scale_ne)]
  rw [patchL_deriv_flip]
  simpa only [map_mul, map_pow, map_prod, map_neg, map_one, map_ofNat, map_intCast,
    map_natCast, map_ratCast, conj_ofReal, hl]
    using congrArg conj (patchL_deriv_flip E S t)

theorem signed_of_arch {E : EC ℚ} {n : ℕ} (hn : 0 < n) {y : E.cofShape → ℤ}
    {S : Finset Primes} {x : Symbol (E.cof.shift n)} (hb : x.Backed)
    (ha : E.brace (fun i => (y i : ℂ)) x.arch =
          I * deriv (E.patchL S) (1-n) / (2*π)) :
    E.Signed y n S x := by
  refine ⟨hb, ha, ?_⟩
  obtain _ | t := n
  · omega
  have e : E.brace (fun i => (y i : ℂ)) x.arch * (2*π : ℂ)^(2*(t+1)+1) =
      I * ((-1)^t * E.rootNumber * E.euler.L (t+1) *
        (∏ q ∈ S, (E.pFactor q (-(t+1)) : ℂ)) *
        E.conductor ^ (t+1) * t.factorial * (t+1).factorial) := by
    rw [ha, ← patchL_deriv_flip, pow_succ, Nat.mul_add, Nat.mul_one]
    field_simp [scale_ne]
  have ns : |(E.rootNumber : ℝ)| = 1 := by
    rcases E.rootNumber_eq with h|h <;> simp [h]
  simpa [Calibrated, ns, abs_of_pos Real.pi_pos] using congrArg norm e

end FE

/-- Extension classes, with n as in positive marks (so the kernel uses
twist n+1). -/
abbrev BridgeExt (E : EC ℚ) (n : ℕ) :=
  (Cord.unit meshQ).Ext (E.qp.cordOne.twist (↑(n+1 : ℕ)))

abbrev Align (E : EC ℚ) (n : ℕ) :
    E.BridgeExt n → Symbol (E.cof.shift n) → Prop :=
  (E.coordinates n).Aligned

variable {E : EC ℚ} {n : ℕ} {S : Finset Primes} {y : E.cofShape → ℤ}
variable {x x' : Symbol (E.cof.shift n)} {ξ ξ' : E.BridgeExt n}

lemma align_zero (E : EC ℚ) {n : ℕ} (hn : 0 < n) :
    E.Align n 0 0 := by
  apply (Cord.Coordinates.aligned_zero (E.qp.cordOne_negative _ (by omega))).2
  refine ⟨0, Matrix.mulVec_zero _, ?_⟩
  ext <;> simp [Symbol.arch_loop, Symbol.z_loop, Matrix.mulVec, dotProduct]

lemma align_loop (hn : 0 < n) (h : E.Align n ξ x) (h' : E.Align n ξ x') :
    ∃ w, (E.cof.shift n).conj.castInt ℚ *ᵥ w = w ∧ x' = x + Symbol.loop _ w := by
  have hz := h'.add (h.smul (-1))
  rw [neg_one_smul, add_neg_cancel, neg_one_smul] at hz
  obtain ⟨w, hw, he⟩ := (Cord.Coordinates.aligned_zero (E.qp.cordOne_negative _ (by omega))).1 hz
  exact ⟨w, hw, by rw [he]; abel⟩

lemma align_coin (hn : 0 < n) (h : E.Align n ξ x) (h' : E.Align n ξ x') (p : Primes) :
    Patch.Coin ((E.cof.shift n).actQ p) (x.z p) (x'.z p) := by
  obtain ⟨w, -, rfl⟩ := align_loop hn h' h
  refine ⟨fun i => (w i : ℚ_[p]), funext fun g => ?_⟩
  rw [Symbol.z_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Symbol.z_loop, Patch.post, Patch.act_eq]

lemma align_sum (hn : 0 < n) {ι : Type} {f : ι → E.BridgeExt n}
    {g : ι → Symbol (E.cof.shift n)}
    (h : ∀ i, E.Align n (f i) (g i)) (s : Finset ι) :
    E.Align n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using align_zero E hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _).add ih

/-- K and arch readings at one class. -/
def Presents (E : EC ℚ) (y : E.cofShape → ℤ) (n : ℕ) (S : Finset Primes)
    (ξ : E.BridgeExt n) (a : ℚ) : Prop :=
  ξ ∈ PathMark.backlot E (n+1) ∧ ∃ x, E.Align n ξ x ∧
    E.brace (fun i => (y i : ℂ)) x.arch =
      a * (Complex.I * deriv (E.patchL S) (1-n) / (2*π))

namespace Presents

variable {a a' : ℚ}

lemma smul (h : E.Presents y n S ξ a) (r : ℚ) :
    E.Presents y n S (r • ξ) (r * a) := by
  obtain ⟨hm, x, hx, ha⟩ := h
  refine ⟨Submodule.smul_mem _ r hm, r • x, hx.smul r, ?_⟩
  rw [Symbol.arch_smul, ← Rat.cast_smul_eq_qsmul ℂ, brace_smul_right, ha, Rat.cast_mul, mul_assoc]

lemma add (h : E.Presents y n S ξ a) (h' : E.Presents y n S ξ' a') :
    E.Presents y n S (ξ + ξ') (a + a') := by
  obtain ⟨hm, x, hx, ha⟩ := h
  obtain ⟨hm', x', hx', ha'⟩ := h'
  refine ⟨Submodule.add_mem _ hm hm', x+x', hx.add hx', ?_⟩
  rw [Symbol.arch_add, brace_add_right, ha, ha', Rat.cast_add, add_mul]

lemma zero (hn : 0 < n) : E.Presents y n S 0 0 := by
  refine ⟨Submodule.zero_mem _, 0, align_zero E hn, ?_⟩
  simp [brace]

lemma sum (hn : 0 < n) {ι : Type} {f : ι → E.BridgeExt n} {g : ι → ℚ}
    (h : ∀ i, E.Presents y n S (f i) (g i)) (s : Finset ι) :
    E.Presents y n S (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (S := S) (y := y) hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _).add ih

theorem read (h : E.Presents y n S ξ 1) (hn : 0 < n)
    (hy : E.Vane ((-1)^n) y) (hx : E.Align n ξ x) :
    E.Signed y n S x := by
  obtain ⟨hm, v, hv, ha⟩ := h
  have backed := RegImage.backed_aligned hn
    (RegImage.backlot_le_reg E _ (by omega) hm) hx
  obtain ⟨w, hw, rfl⟩ := align_loop hn hv hx
  refine signed_of_arch hn backed ?_
  rw [Symbol.arch_add, brace_add_right, Symbol.arch_loop, ha,
    Rat.cast_one, one_mul, add_eq_left]
  have hz := (hy.fixed_shift _).1 hw
  have e := E.map_brace (fun i => (y i : ℚ)) w (Rat.castHom ℂ)
  rw [hz, map_zero] at e
  simpa [Function.comp_def] using! e.symm

end Presents

/-- Combine with proof of local conditions. -/
structure Delivered (E : EC ℚ) (y : E.cofShape → ℤ) (n : ℕ) (S : Finset Primes)
    (ξ : E.BridgeExt n) : Prop where
  pos : 0 < n
  vane : E.Vane ((-1)^n) y
  presents : E.Presents y n S ξ 1
  bk {x : Symbol (E.cof.shift n)} (ha : E.Align n ξ x) : x.BK

namespace Delivered

variable (h : E.Delivered y n S ξ)
include h

theorem signed (hx : E.Align n ξ x) : E.Signed y n S x :=
  h.presents.read h.pos h.vane hx

theorem twin :
    ∃ T : OneTwin E.qp (n+1), T.seq.cls = ξ ∧
      ∃ L : T.Link,
        E.Signed y n S (L.mark (E.coordinates n)) ∧
        (L.mark (E.coordinates n)).BK := by
  have hn := h.pos
  obtain ⟨C, rfl⟩ := RegImage.chip_of_mem hn
    (RegImage.backlot_le_reg E _ (by omega) h.presents.1)
  have hx := (E.coordinates n).aligned_mark C
  exact ⟨⟨_, _, _, C.seq, C.honest⟩, rfl,
    ⟨C.neg,C.lift,C.p_lift,C.real_lift,C.col,C.arch,C.gal⟩,
    h.signed hx, h.bk hx⟩

end Delivered

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
