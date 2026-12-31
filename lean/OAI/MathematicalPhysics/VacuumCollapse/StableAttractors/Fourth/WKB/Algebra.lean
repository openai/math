module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# WKB differential algebra

Here everything is standard smooth calculus at a single point.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

open scoped Accelerate FastAdditive

set_option autoImplicit false

open Wave Filter
open scoped Topology

variable (τ : ℝ)

section Matrix

theorem ell_symm (q : WP) (i j : Fin 4) :
    ell τ q i j = ell τ q j i := /-impl-/ by
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [ell, X.cons, add_comm]

theorem ell_one (q : WP) (h : ∀ i j, q.c i j = q.c j i) :
    ell 1 q = q.ell := /-impl-/ by
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [ell, X.cons, Fin.cons_zero, Fin.cons_succ, WP.ell, Pi.neg_apply]
  rw [h i j]
  ring

end Matrix

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (P : LinearEq ι) {φ : X 4 → ℝ} {x : X 4}

theorem op_one (a : X 4 → ι → F) :
    op 1 P a = Twin.single P a := /-impl-/ by
  funext x
  simp [op, Twin.single]

private theorem principal {a : X 4 → F} (q : WP) (ha : CAt 2 a x) :
    (∑ i, ∑ j, ell τ q i j • pds [i, j] a x) =
      τ • pds [0, 0] a x - q.acc a x := /-impl-/ by
  have swap (i j) : pds [i, j] a x = pds [j, i] a x := pd_comm i j ha
  have swap0 (i : Fin 3) : pds [0, i.succ] a x = pds [i.succ, 0] a x := swap 0 i.succ
  have transpose :
      (∑ i : Fin 3, ∑ j : Fin 3, q.c j i • pds [i.succ, j.succ] a x)
        = ∑ i, ∑ j, q.c i j • pds [i.succ, j.succ] a x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [swap]
  have flip (b c : ℝ) (v : F) :
      (-(b+c) / 2) • v = (-1/2 : ℝ) • (b • v + c • v) := by module
  simp only [Fin.sum_univ_succ (n := 3), ell, X.cons, Fin.cons_zero, Fin.cons_succ,
    Pi.neg_apply, swap0, flip, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, transpose]
  dsimp only [WP.acc, WP.vel]
  simp only [two_mul, add_smul, Finset.sum_add_distrib]
  simp only [pds, List.foldr]
  module

theorem op_eq {a : X 4 → ι → F} (ha : CAt 2 a x) (k : ι) :
    op τ P a x k =
      (∑ i, ∑ j, ell τ (P x).p i j • pds [i, j] a x k) -
        (∑ j, (P x).low none k j • a x j) -
        ∑ i, ∑ j, (P x).low (some i) k j • pd i a x j := /-impl-/ by
  rw [op, Coeff.acc, Coeff.vel]
  rw [← sub_sub]
  change (_ - (P x).p.acc a x - _) k = _
  rw [← principal τ _ ha]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Coeff.lower,
    Fintype.sum_option, jet_pd]
  rw [← sub_sub]
  rfl

section Wave

theorem pd_carrier (M : ℝ) (hφ : DifferentiableAt ℝ φ x) (i : Fin 4) :
    pd i (carrier φ M) x =
      (carrier φ M x * (Complex.I * M) * pd i φ x : ℂ) := /-impl-/ by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  refine (pd_of i ((h.const_mul (Complex.I * M)).cexp)).trans ?_
  simp [carrier, pd, mul_assoc]

variable (M : ℝ) {a : X 4 → ι → ℂ}

theorem carrier_cAt (n : ℕ∞) (hφ : CAt n φ x) :
    CAt n (carrier φ M) x := /-impl-/ by
  exact (contDiffAt_const.mul (hφ.clm Complex.ofRealCLM)).cexp

theorem wave_cAt (n : ℕ∞) (hφ : CAt n φ x) (ha : CAt n a x) :
    CAt n (wave φ M a) x := /-impl-/ by
  exact (carrier_cAt M n hφ).smul ha

theorem pd_wave (hφ : CAt 1 φ x) (ha : CAt 1 a x) (i : Fin 4) :
    pd i (wave φ M a) x =
      carrier φ M x • (pd i a x + (Complex.I * M * pd i φ x) • a x) := /-impl-/ by
  unfold wave
  rw [pd_smul _ (carrier_cAt M _ hφ).diff1 ha.diff1, pd_carrier M hφ.diff1]
  module

theorem pd2_wave (hφ : CAt 2 φ x) (ha : CAt 2 a x) (i j : Fin 4) :
    pds [i, j] (wave φ M a) x = carrier φ M x • (
      pds [i, j] a x
      + ((Complex.I * M)^2 * pd i φ x * pd j φ x) • a x
      + (Complex.I * M * pds [i, j] φ x) • a x
      + (Complex.I * M * pd i φ x) • pd j a x
      + (Complex.I * M * pd j φ x) • pd i a x) := /-impl-/ by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  let b := fun y => Complex.I * M * pd j φ y
  let c := fun y => pd j a y + b y • a y
  have eq : pd j (wave φ M a) =ᶠ[𝓝 x] wave φ M c := by
    filter_upwards [hφ.ev (by decide), ha.ev (by decide)] with y hy haz
    exact pd_wave M (hy.lower h12) (haz.lower h12) _
  have hd : CAt 1 (pd j a) x := ha.pd _ le_rfl
  have hz : CAt 1 (pd j φ) x := hφ.pd _ le_rfl
  have hw := hz.clm Complex.ofRealCLM
  have hb : CAt 1 b x := contDiffAt_const.mul hw
  have d : pd i b x = Complex.I * M * pd i (pd j φ) x := by
    change pd i (fun y => Complex.I * M * Complex.ofRealCLM (pd j φ y)) x = _
    rw [pd_mul i (differentiableAt_const _) hw.diff1, pd_clm i _ hz.diff1]
    simp
  have hc : CAt 1 c x := hd.add (hb.smul (ha.lower h12))
  refine (pd_congr i eq).trans ((pd_wave M (hφ.lower h12) hc _).trans ?_)
  congr 1
  unfold c
  rw [pd_add _ hd.diff1 (hb.diff1.fun_smul (ha.diff h12)),
    pd_smul i hb.diff1 (ha.diff h12), d]
  simp only [b, pds, List.foldr]
  module

private theorem principal_calc (l H A : Fin 4 → Fin 4 → ℂ) (p B : Fin 4 → ℂ)
    (a z c : ℂ) (hl : ∀ i j, l i j = l j i) :
    (∑ i, ∑ j, l i j * (c * (
      A i j + z^2 * p i * p j * a + z * H i j * a + z * p i * B j + z * p j * B i))) =
    c * ((∑ i, ∑ j, l i j * A i j) + z * (
      z * (∑ i, ∑ j, l i j * p i * p j) * a +
      ((∑ i, 2 * (∑ j, l i j * p j) * B i) + (∑ i, ∑ j, l i j * H i j) * a))) := /-impl-/ by
  have hz : (∑ i, ∑ j, l i j * c * z * p j * B i) =
      ∑ i, ∑ j, l i j * c * z * p i * B j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hl]
  have aux {a b x y : ℂ} (h : x = y) (s : a + x - y = b) : a = b := by simpa [h] using s
  apply aux hz
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem first_calc (B : Fin 4 → ι → ℂ) (p : Fin 4 → ℂ)
    (a : ι → ℂ) (A : Fin 4 → ι → ℂ) (z c : ℂ) :
    (∑ i, ∑ j, B i j * (c * (A i j + z * p i * a j))) =
      c * ((∑ i, ∑ j, B i j * A i j) + z * (∑ i, ∑ j, p i * B i j * a j)) := /-impl-/ by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem zero_calc (B a : ι → ℂ) (c : ℂ) :
    (∑ j, B j * (c * a j)) = c * ∑ j, B j * a j := /-impl-/ by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem op_wave_aux (hφ : CAt 2 φ x) (ha : CAt 2 a x) :
    op τ P (wave φ M a) x = carrier φ M x • (
      op τ P a x + (Complex.I * M) • (
        (Complex.I * M * eik τ P φ x) • a x + trans τ P φ a x)) := /-impl-/ by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  funext k
  rw [op_eq τ P (wave_cAt M _ hφ ha)]
  simp only [Pi.smul_apply, Pi.add_apply, op_eq τ P ha,
    pd2_wave M hφ ha, pd_wave M (hφ.lower h12) (ha.lower h12)]
  simp only [wave, trans, eik, cov, Mat.bil, Mat.mv, Pi.add_apply, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  rw [principal_calc (A := fun i j => pds [i, j] a x k) (B := fun i => pd i a x k),
    first_calc, zero_calc]
  · ring
  · intro i j
    rw [ell_symm]

/-- Wave operator conjugation formula. -/
theorem op_wave {M : ℝ} (hφ : CAt 2 φ x) (ha : CAt 2 a x) (hm : M ≠ 0) :
    op τ P (wave φ M a) x =
      (carrier φ M x * (Complex.I * M)) • expand τ P φ M a x := /-impl-/ by
  have hm' : Complex.I * M ≠ 0 := by simp [hm]
  rw [op_wave_aux τ P M hφ ha, expand, mul_smul (carrier φ M x), smul_add (Complex.I * M)
      (_ + _) _, smul_inv_smul₀ hm']
  rw [add_comm]

/-- Conjugation when the phase satisfies the eikonal equation. -/
theorem single_wave {M : ℝ} (hφ : CAt 2 φ x) (ha : CAt 2 a x)
    (he : eik 1 P φ x = 0) (hm : M ≠ 0) :
    Twin.single P (wave φ M a) x =
      (carrier φ M x * (Complex.I * M)) • Q P φ M a x := /-impl-/ by
  rw [← op_one, op_wave 1 P hφ ha hm, expand, he, op_one]
  simp [Q, T]

end Wave

section Linear

theorem op_vanish {a : X 4 → ι → F} (ha : a =ᶠ[𝓝 x] 0) :
    op τ P a x = 0 := /-impl-/ by
  have h : pds [0, 0] a x = 0 := (pds_congr _ ha).trans (pds_zero _)
  rw [op, Coeff.acc_congr _ ha, Coeff.acc_zero, h, smul_zero, sub_zero]

theorem op_add {a b : X 4 → ι → F} (ha : CAt 2 a x) (hb : CAt 2 b x) :
    op τ P (a + b) x = op τ P a x + op τ P b x := /-impl-/ by
  have h : pds [0, 0] (a+b) x = _ := pds_add _ ha hb
  rw [op, op, op, h, smul_add, Coeff.acc_add _ ha hb]
  abel

variable (φ)

theorem trans_vanish {a : X 4 → ι → F} (ha : a =ᶠ[𝓝 x] 0) :
    trans τ P φ a x = 0 := /-impl-/ by
  change a =ᶠ[𝓝 x] (fun _ => 0) at ha
  funext k
  simp [trans, pd_congr _ ha, ha.eq_of_nhds]

theorem T_add {a b : X 4 → ι → F} (ha : CAt 1 a x) (hb : CAt 1 b x) :
    T P φ (a+b) x = T P φ a x + T P φ b x := /-impl-/ by
  have h (i) : pd i (a+b) x = _ := pd_add _ ha.diff1 hb.diff1
  funext k
  simp only [T, trans, h, Pi.add_apply, smul_add, Finset.sum_add_distrib, Pi.sub_apply]
  abel

theorem Q_add (M : ℝ) {a b : X 4 → ι → ℂ} (ha : CAt 2 a x) (hb : CAt 2 b x) :
    Q P φ M (a+b) x = Q P φ M a x + Q P φ M b x := /-impl-/ by
  simp only [Q, ← op_one, op_add _ _ ha hb,
    T_add _ _ (ha.lower (by decide)) (hb.lower (by decide)), smul_add]
  abel

end Linear

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
