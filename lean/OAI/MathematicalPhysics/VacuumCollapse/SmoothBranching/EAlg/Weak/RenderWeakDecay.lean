module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.RenderWeakTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.Star.Real

/-!
# Oscillatory testing for elliptic regularity

Suppose $L$ solves $L(Pu)=⟨h, u⟩$ where $P$ is the positive-principal-type
gauge operator. Test on a wave times a compact amplitude. The principal
symbol can be inverted smoothly, so a bound on $L$ on waves improves by
a power at the cost of differentiating the amplitude (up to twice). We
use crude estimates with ample regularity; the argument directly applies
to uniformly bounded families.

This is part of the V.C toolkit; compare also the similar argument for
spatial constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

variable {m n : ℕ} {U : Set X} {ι : Type}

open Micro

/-- Weak equation. -/
def Solves (m : ℕ) (U : Set X) (g : Connection) (B : X → Mat 10 10)
    (L : (X → X) →ₗ[ℝ] ℝ) (h : X → X) : Prop :=
  ∀ u, Test (m+2:ℕ) U u → L (elliptic g B u) = pairing h u

def wave (z : ℂ) (k : Λ 4) (x : X) := (z * osc k x).re

namespace WKB
open SmoothBranching.Extensions

variable {g : Connection} {B : X → Mat 10 10}

local notation:max "ρ " k:max => brk (freq k)

/-! ## Normalized symbol -/

/-- Symbol of divergence. -/
def Q (ξ : X) : Mat 4 10 := ∑ i, ξ i • q i

theorem Q_inj {ξ} (hx : ξ ≠ 0) : Function.Injective (Q ξ)ᵀ.mulVec := by
  let f : X →ₗ[ℝ] Mat 10 4 :=
    { toFun := symGauge
      map_add' := symGauge_add
      map_smul' := symGauge_smul }
  have h : (Q ξ)ᵀ = (2⁻¹:ℝ) • f ξ := by
    unfold Q q
    rw [transpose_sum]
    simp only [transpose_smul, transpose_transpose]
    calc
      _ = ∑ i, (2⁻¹:ℝ) • f (Pi.single i (ξ i)) :=
        Finset.sum_congr rfl fun i _ => by
          change ξ i • (2⁻¹:ℝ) • f (Pi.single i 1) = _
          rw [smul_comm, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [← Finset.smul_sum, ← map_sum, Finset.univ_sum_single]
  rw [h]
  intro v w e
  rw [smul_mulVec, smul_mulVec] at e
  exact symGauge_inj hx (smul_right_injective _ (by norm_num : (2⁻¹:ℝ) ≠ 0) e)

private def shell : Set (ℝ × X) :=
  Metric.closedBall 0 1 ∩ {p | 1 ≤ p.1 + 4 * ‖p.2‖}

private theorem compact_shell : IsCompact shell :=
  (isCompact_closedBall ..).inter_right (isClosed_le (by fun_prop) (by fun_prop))

private def par (k : Λ 4) : ℝ × X := ((ρ k)⁻¹, (ρ k)⁻¹ • freq k)

private theorem par_shell (k) : par k ∈ shell := by
  have hp := brk_pos (freq k)
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, par, Prod.norm_def]
    simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    exact max_le (inv_le_one_of_one_le₀ (one_le_brk _))
      ((inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact norm_le_brk _))
  · simp only [mem_ofPred, par, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    have h : ρ k ≤ 1 + 4 * ‖freq k‖ := by simpa using brk_le (freq k)
    refine le_trans ?_ (le_of_eq (show (ρ k)⁻¹ * (1+4 * ‖freq k‖) = _ from by ring))
    rwa [le_inv_mul_iff₀ hp, mul_one]

private def Qk (k : Λ 4) := Q (par k).2

private def symb (p : ℝ × X) (b : Mat 10 10) : Mat 4 4 :=
  Q p.2 * b * (Q p.2)ᵀ + (p.1 ^ 2) • (1 : Mat 4 4)

private theorem sym_pos {p} {b : Mat 10 10} (hp : p ∈ shell) (hb : b.PosDef) :
    (symb p b).PosDef := by
  by_cases hz : p.2 = 0
  · have h : 1 ≤ p.1 := by simpa [hz] using hp.2
    rw [symb, hz, show Q 0 = 0 by simp [Q], Matrix.zero_mul, Matrix.zero_mul, zero_add]
    exact PosDef.one.smul (by positivity)
  unfold symb
  refine PosDef.add_posSemidef ?_ (PosSemidef.one.smul (sq_nonneg _))
  simpa using hb.conjTranspose_mul_mul_same (Q_inj hz)

theorem Q_smooth {l : ℕ∞ω} : ContDiff ℝ l Q :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const

private theorem sym_smooth {l : ℕ∞ω} : ContDiff ℝ l (Function.uncurry symb) :=
  let h : ContDiff ℝ l (fun t : (ℝ × X) × Mat 10 10 => Q t.1.2) :=
    Q_smooth.comp contDiff_fst.snd
  ((h.matrix_mul contDiff_snd).matrix_mul h.matrix_transpose).add
    ((contDiff_fst.fst.pow 2).smul contDiff_const)

private theorem par_bound (U) (k : ι → Λ 4) (n) :
    LocalBounded n U (fun i _ => par (k i)) :=
  LocalBounded.param (C := 1) (fun i => by simpa using (par_shell (k i)).1)

private theorem Q_bound (U) (k : ι → Λ 4) (n) :
    LocalBounded n U (fun i _ => Qk (k i)) :=
  (par_bound U k n).map (fun p => Q p.2) (Q_smooth.comp contDiff_snd)

private theorem resolve {g : ι → Connection} {B : ι → X → Mat 10 10}
    (hc : FieldCoeff n U g B) (k : ι → Λ 4)
    {u : ι → X → X} (hu : Packet n U u) :
    ∃ v : ι → X → X, Packet n U v ∧
      ∀ i x, symb (par (k i)) (B i x) *ᵥ v i x = u i x := by
  let R i x := (symb (par (k i)) (B i x))⁻¹
  have hR : LocalBounded n U R := by
    refine ((par_bound U k n).prod hc.mat).map_clean
      (fun p => (symb p.1 p.2)⁻¹) (fun A hA hs => ?_)
    obtain ⟨K, hK, h, hm⟩ := hc.clean A hA hs
    exact ⟨shell ×ˢ K, compact_shell.prod hK,
      fun z hz => sym_smooth.contDiffAt.matrix_inv ((isUnit_iff_isUnit_det _).mp
        (sym_pos hz.1 (h _ hz.2)).isUnit).ne_zero,
      fun i x hx => ⟨par_shell _, hm i hx⟩⟩
  refine ⟨fun i x => R i x *ᵥ u i x,
    hu.post ((hR.prod hu.loc).map (fun z => z.1 *ᵥ z.2)
      (contDiff_fst.matrix_mulVec contDiff_snd)) (fun _ _ h => by simp [h]),
    fun i x => ?_⟩
  by_cases hx : x ∈ U
  · rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      (sym_pos (par_shell _) ((hc.coeff i).pos x hx)).isUnit), one_mulVec]
  simp [(hu.test i).inside.off_eq hx]

/-! ## Waves and their growth -/

def rot (z : ℂ) := z * Complex.I

theorem wave_cd {l : ℕ∞ω} (z k) : ContDiff ℝ l (wave z k) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_osc k))

theorem wave_test {l : ℕ∞ω} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z k) {u : X → E} (hu : Test l U u) :
    Test l U (wave z k • u) :=
  ⟨(wave_cd z k).smul hu.cd, hu.inside.post (fun _ h => by simp [h])⟩

theorem wave_pd (z k i x) :
    pd i (wave z k) x = freq k i * wave (rot z) k x := by
  let L := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ z)
  change pd i (fun y => L (osc k y)) x = _
  rw [pd_clm_comp L ((contDiff_osc k (k := 1)).differentiable one_ne_zero x), pd_osc]
  change (z * _).re = _
  rw [show z * (Complex.I * (freq k i) * osc k x) =
    (freq k i : ℂ) * (rot z * osc k x) from by unfold rot; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private theorem wave_size (k x) (n : ℕ) {z} (hz : ‖z‖ ≤ 1) :
    jnorm n (wave z k) x ≤ 4^n * (ρ k)^n := by
  have h (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖wave w k x‖ ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_osc, mul_one]; exact hw)
  have hp := one_le_brk (freq k)
  induction n generalizing z with
  | zero => rw [jnorm_zero, pow_zero, pow_zero, one_mul]; exact h z hz
  | succ n ih =>
    refine (jnorm_succ_le_of_pd (fun i => ((wave_cd z k).pd i le_rfl).contDiffAt)).trans ?_
    refine max_le ((h z hz).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ hp))) ?_
    calc
      _ ≤ ∑ _i : Fin 4, ρ k * (4^n * (ρ k)^n) := Finset.sum_le_sum fun i _ => by
        rw [show pd i (wave z k) = freq k i • wave (rot z) k from funext (wave_pd z k i),
          jnorm_const_smul _ (wave_cd _ _).contDiffAt]
        exact mul_le_mul (abs_le_brk _ _) (ih (by simpa [rot] using hz))
          (jnorm_nonneg ..) (brk_nonneg _)
      _ = _ := by simp; ring

private theorem wave_bound (U) (n : ℕ) (k : ι → Λ 4)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    LocalBounded n U (fun i => ((ρ (k i))^n)⁻¹ • wave z (k i)) := by
  refine ⟨fun i _ _ => contDiffAt_const.smul (wave_cd _ _).contDiffAt,
    fun _ _ _ => ⟨4^n, fun i x _ => ?_⟩⟩
  have hp := brk_pos (freq (k i))
  rw [jnorm_const_smul _ (wave_cd _ _).contDiffAt,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
  exact wave_size _ _ n hz

private theorem wave_integral {u : ι → X → ℝ} (hu : Packet n U u)
    (k : ι → Λ 4) (z : ℂ) :
    ∃ C, ∀ i, |∫ x, wave z (k i) x * u i x| * (ρ (k i))^n ≤ C := by
  let v i x := z * u i x
  have hv : Packet n U v :=
    hu.post (hu.loc.map _ (contDiff_const.mul Complex.ofRealCLM.contDiff))
      (fun _ _ h => by simp [v, h])
  obtain ⟨S, hS, _, hs⟩ := hv.supp
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  let R := max 0 r
  obtain ⟨B, _, hB⟩ := hv.bound
  let d := Fintype.card (Fin 4)
  refine ⟨(1+d:ℝ)^n * B * (2*R)^d, fun i => ?_⟩
  have hd := norm_ft_decay (B := B) one_pos (le_max_left 0 r) (hv.test i).cd
    ((hs i).trans (hr.trans (Metric.closedBall_subset_closedBall (le_max_right ..))))
    (fun l hl x => by
      rw [inv_one, one_pow, mul_one]
      exact (norm_pds_le ((hv.test i).lower_nat hl).cd.contDiffAt).trans
        ((iteratedFDeriv_le_jnorm hl).trans (hB i x))) (-freq (k i))
  rw [one_smul, brk_neg, ft] at hd
  simp only [neg_dotProduct, neg_neg, smul_eq_mul] at hd
  let f x := osc (k i) x * v i x
  have hf : Integrable f :=
    ((continuous_osc _).mul (hv.test i).cd.continuous).integrable_of_hasCompactSupport
      (hv.test i).inside.1.mul_left
  have e : (fun x => wave z (k i) x * u i x) = fun x => Complex.reCLM (f x) := by
    funext x
    change _ = (osc _ x * (z * _)).re
    rw [← mul_assoc, mul_comm _ z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    rfl
  rw [e, Complex.reCLM.integral_comp_comm hf]
  exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
    (pow_nonneg (brk_nonneg _) _)).trans hd

/-! ## Commutators -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pd_wave {u : X → E} (hu : ContDiff ℝ 1 u)
    (z k i x) :
    pdL i (wave z k • u) x =
      wave z k x • pdL i u x + freq k i • wave (rot z) k x • u x := by
  have d := hu.differentiable one_ne_zero x
  have w := (wave_cd z k (l := 1)).differentiable one_ne_zero x
  rw [pdL_eq (w.smul d), pdL_eq d, pd_smul w d, wave_pd, mul_smul, add_comm]

private theorem freq_i (k i) : ρ k * (par k).2 i = freq k i :=
  mul_inv_cancel_left₀ (brk_pos _).ne' _

private def front (k) (v : X → X) (x) := (Qk k)ᵀ *ᵥ v x

private def back (k) (w : X → G) (x) := Qk k *ᵥ w x

private theorem d_wave {u : X → G} (hu : ContDiff ℝ 1 u)
    (g : Connection) (z k) :
    dOp g (wave z k • u) =
      wave z k • dOp g u + ρ k • (wave (rot z) k • back k u) := by
  funext x
  simp only [dOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
    pd_wave hu, mulVec_add, mulVec_smul, Finset.sum_add_distrib, back, Qk, Q,
    sum_mulVec, smul_mulVec, smul_add, Finset.smul_sum]
  rw [← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (wave (rot z) k x), ← mul_smul (ρ k), freq_i]

private theorem k_wave {u : X → X} (hu : ContDiff ℝ 1 u)
    (g : Connection) (z k) :
    kOp g (wave z k • u) =
      wave z k • kOp g u - ρ k • (wave (rot z) k • front k u) := by
  funext x
  simp only [kOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply',
    pd_wave hu, mulVec_add, mulVec_smul, Finset.sum_add_distrib, front, Qk, Q,
    transpose_sum, transpose_smul, sum_mulVec, smul_mulVec, smul_sub, Finset.smul_sum]
  rw [sub_add_eq_sub_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (wave (rot z) k x), ← mul_smul (ρ k), freq_i]

private theorem mat_wave (z k s) :
    matOp B (wave z k • s) = wave z k • matOp B s :=
  funext fun x => mulVec_smul (B x) (wave z k x) (s x)

private theorem wave_rot2 (z k) : wave (rot (rot z)) k = -wave z k := by
  funext x
  simp [wave, rot, mul_assoc z Complex.I]

private theorem packet_front {v : ι → X → X} (hv : Packet n U v) (k : ι → Λ 4) :
    Packet n U (fun i => front (k i) (v i)) :=
  hv.post (((Q_bound U k n).prod hv.loc).map _
    (contDiff_fst.matrix_transpose.matrix_mulVec contDiff_snd))
    (fun _ _ h => by simp [front, h])

private theorem packet_back {v : ι → X → G} (hv : Packet n U v) (k : ι → Λ 4) :
    Packet n U (fun i => back (k i) (v i)) :=
  hv.post (((Q_bound U k n).prod hv.loc).map _
    (contDiff_fst.matrix_mulVec contDiff_snd))
    (fun _ _ h => by simp [back, h])

private theorem leading (k : Λ 4) {u v : X → X}
    (he : ∀ x, symb (par k) (B x) *ᵥ v x = u x) (z) :
    (ρ k)^2 • (wave z k • u) =
      ρ k • ρ k • (wave z k • back k (matOp B (front k v))) + wave z k • v := by
  funext x
  change (ρ k)^2 • wave z k x • u x = _
  rw [← he, symb, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec,
    one_mulVec, smul_add, smul_add,
    smul_comm _ ((par k).1 ^ 2), show (par k).1 ^ 2 = ((ρ k)^2)⁻¹ from inv_pow ..,
    smul_inv_smul₀ (pow_ne_zero _ (brk_pos _).ne'), sq, mul_smul]
  rfl

private theorem equation (hc : Coeff 2 U g B) (k z) {u v : X → X}
    (hv : Test 2 U v) (he : ∀ x, symb (par k) (B x) *ᵥ v x = u x) :
    (ρ k)^2 • (wave z k • u) =
      elliptic g B (wave z k • v) - wave z k • elliptic g B v -
      ρ k • (wave (rot z) k • back k (matOp B (kOp g v))) +
      ρ k • (wave (rot z) k • dOp g (matOp B (front k v))) +
      wave z k • v := by
  have h1 := hc.lower (Nat.le_succ 1)
  have hw := ((hv.k (n := 1) hc.con).mat h1.mat).cd
  have hw' := (((packet_front (hv.lower_nat (Nat.le_succ 1)).packet (fun _ => k)).test
    ()).mat h1.mat).cd
  simp only [elliptic, LinearMap.comp_apply]
  rw [leading k he, k_wave (hv.lower (by decide)).cd, map_sub, map_smul _ (ρ k),
    mat_wave, mat_wave, map_sub, map_smul _ (ρ k), d_wave hw, d_wave hw',
    wave_rot2, neg_smul, smul_neg, smul_add, smul_neg]
  abel

/-! ## Induction -/

private def Est (k : ι → Λ 4) (j a : ℕ) (z : ι → ℝ) : Prop :=
  ∃ C, ∀ i, |z i| * (ρ (k i))^j ≤ C * (ρ (k i))^a

namespace Est
variable {k : ι → Λ 4} {j a : ℕ} {z w : ι → ℝ}

private theorem plus (h : Est k j a z) (g : Est k j a w) :
    Est k j a (z + w) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := g
  refine ⟨C+D, fun i => ?_⟩
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg (brk_nonneg _) _)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (hC i) (hD i)

private theorem minus (h : Est k j a z) (g : Est k j a w) :
    Est k j a (z - w) := by
  obtain ⟨D, hD⟩ := g
  rw [sub_eq_add_neg]
  exact plus h ⟨D, fun i => by rw [Pi.neg_apply, abs_neg]; exact hD i⟩

private theorem raise {b} (h : Est k j a z) (hab : a ≤ b) :
    Est k j b z := by
  obtain ⟨C, h⟩ := h
  refine ⟨max 0 C, fun i => (h i).trans ?_⟩
  exact mul_le_mul (le_max_right ..) (pow_le_pow_right₀ (one_le_brk _) hab)
    (pow_nonneg (brk_nonneg _) _) (le_max_left ..)

private theorem mul_freq (h : Est k j a z) :
    Est k j (a+1) (fun i => ρ (k i) * z i) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun i => ?_⟩
  rw [abs_mul, abs_of_pos (brk_pos _), mul_assoc, pow_succ', mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h i) (brk_nonneg _)

private theorem step (h : Est k j (a+1) z)
    (he : ∀ i, (ρ (k i))^2 * w i = z i) : Est k (j+1) a w := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun i => ?_⟩
  specialize h i
  rw [← he, abs_mul, abs_of_nonneg (sq_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (brk_pos (freq (k i)))
  convert! h using 1 <;> ring

end Est

section
variable {g : ι → Connection} {B : ι → X → Mat 10 10}
variable {L : ι → (X → X) →ₗ[ℝ] ℝ} {h : ι → X → X}

private theorem gain (hl : Order m U L) (hs : ∀ i, Solves m U (g i) (B i) (L i) (h i))
    {σ : Type} (p : σ → ι) (k : σ → Λ 4)
    (j : ℕ) (hc : FieldCoeff (m+2*j) U g B) (hh : LocalBounded j U h)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {u : σ → X → X} (hu : Packet (m+2*j) U u) :
    Est k j m (fun i => L (p i) (wave z (k i) • u i)) := by
  induction j generalizing z u with
  | zero =>
    have hw : Packet m U
        (fun i => ((ρ (k i))^m)⁻¹ • (wave z (k i) • u i)) := by
      have hloc := (wave_bound U m k hz).prod hu.loc
      apply hu.post
      · simp only [← smul_assoc]
        exact hloc.map _ (contDiff_fst.smul contDiff_snd)
      · intro i x hx
        simp [hx]
    obtain ⟨C, hC⟩ := hl p _ hw
    refine ⟨C, fun i => ?_⟩
    have hi := hC i
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by have := brk_pos (freq (k i)); positivity),
      inv_mul_le_iff₀ (pow_pos (brk_pos _) _)] at hi
    rw [pow_zero, mul_one, mul_comm C]
    exact hi
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hu hc
    obtain ⟨v, hv, he⟩ := resolve (hc.pull p) k hu
    have hc' := hc.lower (Nat.le_succ _)
    have hih := @ih (hc'.lower (Nat.le_succ _)) (hh.lower j.le_succ)
    have h0 : Est k j 0
        (fun i => L (p i) (elliptic (g (p i)) (B (p i)) (wave z (k i) • v i))) := by
      have hw := (hv.lower (show j ≤ _ by omega)).dot ((hh.pull p).lower j.le_succ)
      obtain ⟨C, hC⟩ := wave_integral hw k z
      refine ⟨C, fun i => ?_⟩
      have ht := wave_test z (k i) ((hv.test i).lower_nat (show m+2 ≤ _ by omega))
      dsimp only
      rw [hs _ _ ht, pairing_eq ht (hh.1 (p i)), pow_zero, mul_one]
      simp only [Pi.smul_apply', smul_dotProduct, smul_eq_mul]
      exact hC i
    have hr : ‖rot z‖ ≤ 1 := by simpa [rot] using hz
    replace hc := hc.pull p
    replace hc' := hc'.pull p
    have h1 := hih hz (hv.ell hc)
    have h2 := hih hr ((packet_back ((hv.k hc.con).mat hc'.mat) k).lower (Nat.le_succ _))
    have h3 := hih hr ((((packet_front hv k).lower (Nat.le_succ _)).mat hc'.mat).d hc'.con)
    have h4 := hih hz (hv.lower (by omega))
    refine Est.step (((((h0.raise (Nat.zero_le (m+1))).minus (h1.raise m.le_succ)).minus
      h2.mul_freq).plus h3.mul_freq).plus (h4.raise m.le_succ)) (fun i => ?_)
    have e := congrArg (L (p i)) (equation ((hc.coeff i).lower (by omega)) (k i) z
      ((hv.test i).lower_nat (show 2 ≤ _ by omega)) (he i))
    simp only [map_smul _ (_ : ℝ), map_add, map_sub] at e
    exact e

/-- Uniform mode decay for weak solutions of order `m`. -/
theorem decay (hl : Order m U L) (hs : ∀ i, Solves m U (g i) (B i) (L i) (h i))
    (hc : FieldCoeff (3*m + 2*n) U g B) (hh : LocalBounded (m+n) U h)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {u : X → X} (hu : Test ∞ U u) :
    ∃ C, ∀ i k, |L i (wave z k • u)| * (ρ k)^n ≤ C := by
  obtain ⟨C, hC⟩ := gain hl hs Prod.fst Prod.snd (m+n)
    (hc.lower (by omega)) hh hz (hu.finite _).packet
  refine ⟨C, fun i k => ?_⟩
  specialize hC (i, k)
  rw [add_comm, pow_add, ← mul_assoc] at hC
  exact le_of_mul_le_mul_right hC (pow_pos (brk_pos _) _)

end

end WKB

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak
