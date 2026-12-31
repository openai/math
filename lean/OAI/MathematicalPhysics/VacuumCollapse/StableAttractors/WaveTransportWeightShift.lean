module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportShift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula

/-!
# Weyl calculus with Sobolev weights

* `wc_skew`: Hamiltonian derivative from Weyl commutator
  `[a, −ip]`, with full two-order remainder given two strong
  derivatives.
* Applied to a Sobolev weight W this yields `shift_skew`:
  conjugation of `−ip` by W adds precisely the instantaneous log-weight
  rate in the second term. Here W and its reciprocal are assumed to
  have orders w and v; if the Sobolev exponent j varies we can have a
  loss `w+v` in estimating the remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive Wave.FastMat

@[expose] public section
noncomputable section

section
namespace Wave.HF

open PDO Torus
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type}

/-- Weyl commutator. -/
def wc [Fintype ι] (a b : Symb d (EndMat ι)) : Symb d (EndMat ι) :=
  compM (1/2) a b - compM (1/2) b a

/-- Instantaneous log-`brR` rate. -/
def logRate (R : ℝ) (p : Symb d ℝ) : Symb d ℝ :=
  fun z => (z.2 ⬝ᵥ (Ray.hamil p z).2) / brR R z.2 ^ 2

def rateM [DecidableEq ι] (R j : ℝ) (p : Symb d ℝ) : Symb d (EndMat ι) :=
  fun z => (j * logRate R p z) • 1

theorem conjTranspose_skew [DecidableEq ι] (p : Symb d ℝ) (z : Ray.Phase d) :
    (skew p z : EndMat ι).conjTranspose = -skew p z := /-impl-/ by simp [skew]

variable [Fintype ι] [DecidableEq ι]

/-- Real-linear map in `skew`. -/
def skewL : ℝ →L[ℝ] EndMat ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (-Complex.I * x) • (1 : EndMat ι)
      map_add' := by intros; rw [Complex.ofReal_add, mul_add, add_smul]
      map_smul' := by
        intro x y
        rw [smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, ← Complex.coe_smul x, smul_smul,
          mul_left_comm] }

theorem pd_skew (i : Letter d) {p : Symb d ℝ} {z : Ray.Phase d} (hp : DifferentiableAt ℝ p z) :
    pd i (skew p : Symb d (EndMat ι)) z = (-Complex.I * pd i p z) • 1 := /-impl-/
  pd_clm i (skewL (ι := ι)) hp

-- With −ip scalar, the second term in Weyl composition is
-- half a Hamiltonian derivative (sign according to side).

theorem term_skew (a : Symb d (EndMat ι)) {p : Symb d ℝ} {z : Ray.Phase d}
    (hp : DifferentiableAt ℝ p z) :
    compTerm (1/2) 1 a (skew p) z = (1/2:ℝ) • hamD p a z ∧
    compTerm (1/2) 1 (skew p) a z = -(1/2:ℝ) • hamD p a z := /-impl-/ by
  simp only [compTerm, hamD, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, dx, dv,
    pd_skew _ hp, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    Finset.smul_sum, ← Finset.sum_sub_distrib, ← Complex.coe_smul,
    Nat.cast_zero, zero_add, div_one]
  have cancel (x y : ℂ) : -Complex.I * (x * (-Complex.I * y)) = -(x*y) := by
    rw [mul_left_comm, ← mul_assoc (-Complex.I), neg_mul_neg, Complex.I_mul_I, neg_one_mul,
      mul_neg]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;> push_cast <;>
    simp only [smul_sub, smul_smul, cancel] <;> module

-- begin internal

private theorem weight_rate {R : ℝ} (hR : 0 < R) (j : ℝ) (p : Symb d ℝ) (z : Ray.Phase d) :
    hamD p (weightM ι R j) z * weightM ι R (-j) z = rateM R j p z := by
  rw [← fderiv_hamil]
  unfold rateM logRate weightM
  have e (y : Ray.Phase d) (m : ℝ) :
      brR R y.2 ^ m = (R^2 + len y.2 ^ 2) ^ (m/2) := by
    rw [brR_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hf : DifferentiableAt ℝ (fun y : Ray.Phase d => len y.2 ^ 2) z :=
    ((contDiff_len_sq (n := 1)).comp contDiff_snd).differentiable (by simp) z
  have pos : 0 < R^2 + len z.2 ^ 2 := by positivity
  have g := ((hf.hasFDerivAt.const_add (R^2)).rpow_const (p := j/2) (.inl pos.ne')).smul_const
    (1 : EndMat ι)
  simp only [e]
  rw [g.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    fderiv_len_sq_comp differentiableAt_snd, fderiv_snd, ContinuousLinearMap.coe_snd',
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  rw [brR_eq, Real.sq_sqrt pos.le, ← mul_assoc, mul_left_comm _ (j/2), ← Real.rpow_add pos,
    neg_div, ← add_sub_assoc, neg_add_cancel, zero_sub, Real.rpow_neg_one]
  ring

-- end internal

end Wave.HF
end

namespace PDO.Plan

open Wave.HF
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type} [Fintype ι] {P : Plan d} {T : Clock} {D : ℋ ℝ}
  {q r l : ℕ∞} {m n : ℝ} {A B : ℋ ℝ}

/-! ## Commutator estimates -/

section
variable {a b : ℋ (ℝ → Symb d (EndMat ι))}

theorem TStrong.wc_sym (ha : P.TStrong T D q r m A a) (hb : P.TStrong T D q r n B b)
    (hc : Ev (∀ t ∈ T.dom, ∀ z, a t z * b t z = b t z * a t z))
    (hl : l+1 ≤ r) :
    P.TStrong T D q l (m+n-1) (A*B * D^2) (fun t => wc (a t) (b t)) := /-impl-/ by
  have h₁ := ha.compSub hb (1/2) hl
  have h₂ := hb.compSub ha (1/2) hl
  refine (h₁.sub (h₂.relabel (by ring) (by intros; ring))).congr ?_
  evt [hc]
  intro t ht
  funext z
  simp only [Wave.HF.wc, Pi.sub_apply, hc t ht z, sub_sub_sub_cancel_right]

variable [DecidableEq ι] {p : ℋ (ℝ → Symb d ℝ)}

theorem TStrong.skew_sym (hp : P.TStrong T D q r m A p) :
    P.TStrong T D q r m A (fun t => skew (p t) : ℋ (ℝ → Symb d (EndMat ι))) := /-impl-/
  hp.map (skewL (ι := ι))

theorem TStrong.wc_skew (ha : P.TStrong T D q r m A a)
    (hp : P.TStrong T D q r n B p) (hl : l+2 ≤ r) :
    P.TStrong T D q l (m+n-2) (A*B * D^4)
      (fun t => wc (a t) (Wave.HF.skew (p t)) - hamD (p t) (a t)) := /-impl-/ by
  have h₁ := ha.compRemM hp.skew_sym (1/2) 2 hl
  have h₂ := hp.skew_sym.compRemM ha (1/2) 2 hl
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  refine (h₁.sub (h₂.relabel (by ring) (by intros; ring))).congr ?_
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  evt [(hp.eval t ht).sy.diff le_top] with h
  funext z
  have e : compTerm (1/2) 0 (a t) (Wave.HF.skew (p t)) z =
      compTerm (1/2) 0 (Wave.HF.skew (p t)) (a t) z := by
    simp [compTerm, Wave.HF.skew]
  obtain ⟨e₁, e₂⟩ := term_skew (a t) (h z)
  simp only [PDO.compRemM, Wave.HF.wc, Pi.sub_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Pi.add_apply, e, e₁, e₂]
  module

end

/-! ## Shift by Sobolev weight -/

section
variable {κ ν : Type} [Fintype κ] [Fintype ν] {C : ℋ ℝ} {k : ℝ}
  {a b : ℋ (Symb d (Matrix ι κ ℂ))} {c e : ℋ (Symb d (Matrix κ ν ℂ))}

theorem S.sub_compM (ha : P.S m A a) (hb : P.S n B b) (hc : P.S k C c) (τ : ℝ) :
    Ev (compM τ (a-b) c = compM τ a c - compM τ b c) := /-impl-/ by
  evt [ha.add_compM (hb.const_smul (-1:ℂ)) hc τ] with h
  rw [smul_compM, neg_one_smul, neg_one_smul] at h
  simpa only [sub_eq_add_neg] using h

theorem S.compM_sub (ha : P.S m A a) (hc : P.S n B c) (he : P.S k C e) (τ : ℝ) :
    Ev (compM τ a (c-e) = compM τ a c - compM τ a e) := /-impl-/ by
  evt [ha.compM_add hc (he.const_smul (-1:ℂ)) τ] with h
  rw [compM_smul, neg_one_smul, neg_one_smul] at h
  simpa only [sub_eq_add_neg] using h

end

variable [DecidableEq ι]

-- begin internal

section
variable {a : ℋ (Symb d (EndMat ι))} {C : ℋ ℝ} {k : ℝ}

private theorem weight_comp {j : ℋ ℝ} (hw : P.S m A (weightM ι P.R j))
    (hv : P.S n B (weightM ι P.R (-j))) (τ : ℝ) :
    Ev (compM τ (weightM ι P.R j) (weightM ι P.R (-j)) = (1 : Symb d (EndMat ι))) := by
  evt [P.one_le_R, hw.compM_freq (ν := ι), hw.rebaseM_compM hv 0 τ] with hR h g
  have e : compM 0 (weightM ι P.R j) (weightM ι P.R (-j)) = (1 : Symb d (EndMat ι)) := by
    refine (h (fun x => (Torus.brR P.R x ^ (-j)) • 1)).trans ?_
    funext z
    unfold weightM
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← Real.rpow_add (Torus.brR_pos (zero_lt_one.trans_le hR) _),
      add_neg_cancel, Real.rpow_zero, one_smul]
    rfl
  have rb (k : ℝ) : rebaseM (d := d) (0-τ) (weightM ι P.R k) = weightM ι P.R k :=
    rebaseM_freq _ (fun x => Torus.brR P.R x ^ k • 1)
  rw [rb, rb, e] at g
  exact g.symm.trans (rebaseM_freq _ (fun _ => 1))

private theorem shift_wc {j : ℋ ℝ}
    (hw : P.S m A (weightM ι P.R j)) (hv : P.S n B (weightM ι P.R (-j)))
    (ha : P.S k C a) :
    Ev (shiftM P.R j a - a =
        compM (1/2) (wc (weightM ι P.R j) a) (weightM ι P.R (-j))) := by
  evt [S.sub_compM (hw.compM ha (1/2)) (ha.compM hw (1/2)) hv (1/2),
    hw.compM_assoc ha hv (1/2), ha.compM_assoc hw hv (1/2),
    weight_comp hw hv (1/2), ha.compM_one (1/2)] with f g h k l
  unfold wc shiftM
  rw [f, g, h, k, l]

end

-- end internal

section
variable {w v : ℝ} {j : ℋ ℝ}

theorem S.shift_add {x y : ℋ (Symb d (EndMat ι))}
    (hx : P.S m A x) (hy : P.S n B y)
    (hw : P.S w 1 (weightM ι P.R j)) (hv : P.S v 1 (weightM ι P.R (-j))) :
    Ev (Wave.HF.shiftM P.R j (x+y) = Wave.HF.shiftM P.R j x + Wave.HF.shiftM P.R j y) := /-impl-/ by
  evt [hx.add_compM hy hv (1/2),
    hw.compM_add (hx.compM hv (1/2)) (hy.compM hv (1/2)) (1/2)] with f g
  unfold Wave.HF.shiftM
  rw [f, g]

variable {a : ℋ (ℝ → Symb d (EndMat ι))}
  {p : ℋ (ℝ → Symb d ℝ)}
  (hw : P.Strong D ⊤ w 1 (Wave.HF.weightM ι P.R j))
  (hv : P.Strong D ⊤ v 1 (Wave.HF.weightM ι P.R (-j)))

include hw hv

-- begin internal

omit hv in
private theorem wc_wt (ha : P.TStrong T D q r m A a) (hl : l+1 ≤ r) :
    P.TStrong T D q l (w+m-1) (A * D^2) (fun t => wc (weightM ι P.R j) (a t)) := by
  have h := (hw.tStrong.lower le_top).wc_sym ha (by
    evt []
    intro t _ z
    simp [weightM]) hl
  simpa only [one_mul] using h

-- end internal

/-- One-order bound on change by conjugation. -/
theorem TStrong.shift_sub (ha : P.TStrong T D q r m A a) (hl : l+1 ≤ r) :
    P.TStrong T D q l (m+w+v-1) (A * D^2) (fun t => shiftM P.R j (a t) - a t) := /-impl-/ by
  have h := (wc_wt hw ha hl).compM (hv.tStrong.lower le_top) (1/2)
  refine (h.relabel (by ring) (mul_one _)).congr ?_
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  exact (shift_wc hw.sy hv.sy (ha.eval t ht).sy).mono (fun g => g.symm)

/-- Expansion of conjugation of a skew-scalar symbol. -/
theorem TStrong.shift_skew (hp : P.TStrong T D q r m A p) (hl : l+2 ≤ r) :
    P.TStrong T D q l (m+w+v-2) (A * D^4)
      (fun t => shiftM P.R j (skew (p t)) - skew (p t) -
        (rateM P.R j (p t) : Symb d (EndMat ι))) := /-impl-/ by
  have ha := wc_wt hw hp.skew_sym (l := l+1) (by simpa [add_assoc, one_add_one_eq_two] using hl)
  -- Writing V for W⁻¹ and C=[W,−ip], expand
  -- C # V − rate = (C # V − C V) + (C − hamD p W) V.
  have h₁ := ha.compSub (hv.tStrong.lower le_top) (1/2) le_rfl
  have h₂ := ((hw.tStrong.lower le_top).wc_skew hp hl).mat_mul (hv.tStrong.lower le_top)
  refine ((h₁.relabel (by ring) (by intros; ring)).add
    (h₂.relabel (by ring) (by intros; ring))).congr ?_
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  evt [P.one_le_R, shift_wc hw.sy hv.sy (hp.skew_sym.eval t ht).sy] with hR h
  rw [h]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_mul,
    weight_rate (zero_lt_one.trans_le hR)]
  abel

theorem TStrong.conj_shift (ha : P.TStrong T D q r m A a) :
    P.TStrong T D q r (m+w+v) A (fun t => shiftM P.R j (a t)) := /-impl-/
  ((hw.tStrong.lower le_top).compM (ha.compM (hv.tStrong.lower le_top) _)
    _).relabel (by ring) (by simp)

variable {x : ℋ (Symb d (EndMat ι))} {y : ℋ (Symb d ℝ)}

theorem Strong.shift_sub (ha : P.Strong D r m A x) (hl : l+1 ≤ r) :
    P.Strong D l (m+w+v-1) (A * D^2) (shiftM P.R j x - x) := /-impl-/
  ((ha.tStrong (T := fullClock) (q := 0)).shift_sub hw hv hl).eval 0 (Ev.all trivial)

theorem Strong.shift_skew (hp : P.Strong D r m A y) (hl : l+2 ≤ r) :
    P.Strong D l (m+w+v-2) (A * D^4)
      (shiftM P.R j (skew y) - skew y - (rateM P.R j y : Symb d (EndMat ι))) := /-impl-/
  ((hp.tStrong (T := fullClock) (q := 0)).shift_skew hw hv hl).eval 0 (Ev.all trivial)

theorem Strong.conj_shift (ha : P.Strong D r m A x) :
    P.Strong D r (m+w+v) A (shiftM P.R j x) := /-impl-/
  ((ha.tStrong (T := fullClock) (q := 0)).conj_shift hw hv).eval 0 (Ev.all trivial)

omit hw hv

theorem Strong.skew_sym (hp : P.Strong D r m A y) :
    P.Strong D r m A (skew (ι := ι) y) := /-impl-/
  hp.map (skewL (ι := ι))

theorem Strong.wc_skew (ha : P.Strong D r m A x) (hp : P.Strong D r n B y) (hl : l+2 ≤ r) :
    P.Strong D l (m+n-2) (A*B * D^4) (wc x (skew y) - hamD y x) := /-impl-/
  ((ha.tStrong (T := fullClock) (q := 0)).wc_skew hp.tStrong hl).eval 0 (Ev.all trivial)

/-- Shift to subprincipal order, for principally skew scalar generators (unit costs). -/
theorem TStrong.shift_skew_lower
    (hw : P.Strong 1 ⊤ w 1 (weightM ι P.R j))
    (hv : P.Strong 1 ⊤ v 1 (weightM ι P.R (-j)))
    (hp : P.TStrong T 1 q (l+2) 1 1 p)
    (ha : P.TStrong T 1 q (l+1) 0 1 (fun t => a t - skew (p t))) :
    P.TStrong T 1 q l (w+v-1) 1 (fun t => shiftM P.R j (a t) - a t - rateM P.R j (p t)) := /-impl-/ by
  have h₁ := hp.shift_skew hw hv le_rfl
  have h₂ := ha.shift_sub hw hv le_rfl
  rw [show 1+w+v-2 = w+v-1 by ring] at h₁
  simp only [zero_add, one_pow, one_mul] at h₁ h₂
  refine (h₁.add h₂).congr (Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_)
  evt [(ha.eval t ht).sy.shift_add (hp.skew_sym.eval t ht).sy hw.sy hv.sy] with e
  rw [sub_add_cancel] at e
  rw [Pi.add_apply, e]
  abel

end

end PDO.Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
