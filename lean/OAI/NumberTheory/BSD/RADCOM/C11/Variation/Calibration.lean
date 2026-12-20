module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Pipeline
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Coverage

/-!
# Calibration of the additive Euler correction

Phase-aligned real probes, centering (including same-side sesquilinear
terms), and error bound at these probes.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Variation
namespace PairData
open scoped Quaternion RealInnerProductSpace
noncomputable section

variable {β : ℝ} (P : PairData β) {r : ℕ} {Λ : Type}

local notation "Vec" => ((Fin r → ℝ) × (Fin r → ℝ))
local notation "Idx" => (Fin r × Bool)

def side (z : Vec) : Bool → Fin r → ℝ
  | false => z.1
  | true => z.2

def phase : Bool → ℍ
  | false => 1
  | true => P.off⁻¹ • star (P.q false true)

def amp (r : ℕ) : ℝ := Real.sqrt ((2 * P.off * Real.sqrt r)⁻¹)

def probe : Vec →ₗ[ℝ] QCol Idx where
  toFun z := QMat.ofMatrix (Matrix.of fun p _ => (P.amp r * side z p.2 p.1) • P.phase p.2)
  map_add' z u := by
    apply QMat.ext
    rintro ⟨i, _|_⟩ _ <;> simp [side, mul_add, add_smul]
  map_smul' c z := by
    apply QMat.ext
    rintro ⟨i, _|_⟩ _ <;> simp [side, smul_smul, mul_left_comm]

lemma probe_apply (z : Vec) (p : Idx) :
    P.probe z p () = (P.amp r * side z p.2 p.1) • P.phase p.2 := rfl

lemma amp_sq : (P.amp r)^2 = (2 * P.off * Real.sqrt r)⁻¹ := by
  have h : 0 ≤ P.off := norm_nonneg _
  exact Real.sq_sqrt (by positivity)

lemma amp_four : (P.amp r)^4 = (4 * P.off^2 * r)⁻¹ := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, amp_sq, inv_pow]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ r)]
  norm_num

def factor (b c : Bool) : ℍ := star (P.phase b) * P.q b c * P.phase c

variable {P} (ho : 0 < P.off)
include ho

lemma norm_phase (b : Bool) : ‖P.phase b‖ = 1 := by
  cases b
  · simp [phase]
  · rw [phase, norm_smul, norm_star, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ho), inv_mul_cancel₀ ho.ne']

lemma factor_lr : P.factor false true = P.off := by
  rw [factor, phase, phase, star_one, one_mul, mul_smul_comm, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self]
  change P.off⁻¹ • (↑(P.off * P.off) : ℍ) = _
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel_left₀ ho.ne']

lemma factor_rl : P.factor true false = P.off := by
  rw [← Quaternion.star_coe P.off, ← factor_lr ho]
  simp [factor, mul_assoc, HMat.star_apply]

def axis : Idx → Vec
  | (i,false) => (Pi.single i 1, 0)
  | (i,true) => (0, Pi.single i 1)

omit ho in
lemma probe_axis (P : PairData β) (p q : Idx) :
    P.probe (axis p) q () = if q = p then P.amp r • P.phase p.2 else 0 := by
  rcases p with ⟨i, _|_⟩ <;> rcases q with ⟨j, _|_⟩ <;>
    simp [probe_apply, side, axis, Pi.single_apply]

lemma trace_probe :
    (∑ i : Fin r, (P.probe (Pi.single i 1, 0)).cov) +
      (∑ i : Fin r, (P.probe (0, Pi.single i 1)).cov) =
    (2 * P.off * Real.sqrt r)⁻¹ • (1 : HMat Idx) := by
  have h : (∑ p : Idx, (P.probe (axis p)).cov) = (P.amp r)^2 • (1 : HMat Idx) := by
    refine HMat.ext (QMat.ext fun p q => ?_)
    simp only [HMat.mat_sum, QMat.sum_apply, HMat.mat_cov, QMat.mul_apply_fintype,
      Fintype.sum_unique, show (default : Unit) = () from rfl, QMat.adj_apply, probe_axis,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, HMat.mat_smul,
      HMat.mat_one, QMat.smul_apply, QMat.one_apply]
    split
    · next h =>
      rw [ite_eq_left h.symm, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
        Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_phase ho,
        one_mul, Quaternion.coe_one, pow_two]
    · next h => simp [Ne.symm h]
  simpa [Fintype.sum_prod_type_right, axis, add_comm, amp_sq] using h

omit ho
variable (P) (M : Match (Fin r) Λ)

def perm (l : Λ) : Bool → Equiv.Perm (Fin r)
  | false => Equiv.refl _
  | true => M.π l

lemma probe_match (z : Vec) (l : Λ) (i : Fin r) (b : Bool) :
    matched M l (P.probe z) (i,b) () =
      (P.amp r * side z b (perm M l b i)) • P.phase b := by
  rw [matched_apply, probe_apply]
  cases b <;> rfl

def dotSide (z u : Vec) (l : Λ) (b c : Bool) : ℝ :=
  ∑ i, side z b (perm M l b i) * side u c (perm M l c i)

lemma dot_same (z u : Vec) (l : Λ) (b : Bool) :
    dotSide M z u l b b = ∑ i, side z b i * side u b i :=
  Equiv.sum_comp (perm M l b) (fun i => side z b i * side u b i)

lemma dot_symm (z u : Vec) (l : Λ) (b c : Bool) :
    dotSide M z u l b c = dotSide M u z l c b :=
  Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma size_pos [Nonempty (Fin r)] : 0 < (r : ℝ) := by
  have h : 0 < Fintype.card (Fin r) := Fintype.card_pos
  rw [Fintype.card_fin] at h
  exact_mod_cast h

lemma dot_lr [Nonempty (Fin r)] (z u : Vec) (l : Λ) :
    dotSide M z u l false true = Real.sqrt r * M.laneData.raw (z.1,u.2) l := by
  rw [LaneData.raw, PermCharge.slope, Fintype.card_fin,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr size_pos).ne']
  rfl

/-! ### Centered sesquilinear evaluation -/

def sesq (x y : QCol Idx) : HMat Idx →ₗ[ℝ] ℍ where
  toFun g := (x.adj * g.mat * y) () ()
  map_add' := by simp [QMat.mul_add, QMat.add_mul]
  map_smul' := by simp

lemma sesq_slope (x y : QCol Idx) (l : Λ) :
    sesq x y (P.slope M l) =
      sesq (matched M l x) (matched M l y) (P.diag (Fin r)) := by
  simp [sesq, slope, matched, QMat.mul_assoc]

lemma sesq_diag (x y : QCol Idx) :
    sesq x y (P.diag (Fin r)) =
      ∑ b, ∑ c, ∑ i, star (x (i,b) ()) * P.q b c * y (i,c) () := by
  simp only [sesq, LinearMap.coe_mk, AddHom.coe_mk, QMat.mul_assoc, QMat.mul_apply_fintype,
    Fintype.sum_prod_type_right, diag, HMat.mat_blockDiag, QMat.blockDiag_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, QMat.adj_apply,
    Finset.mul_sum, mul_assoc, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sesq_probe (z u : Vec) (l : Λ) :
    sesq (P.probe z) (P.probe u) (P.slope M l) =
      ∑ b, ∑ c, (P.amp r ^ 2 * dotSide M z u l b c) • P.factor b c := by
  rw [sesq_slope, sesq_diag]
  simp only [probe_match, dotSide, Finset.mul_sum, Finset.sum_smul]
  iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
  rw [star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, factor, pow_two, mul_mul_mul_comm]

def fixedSide (z u : Vec) (b : Bool) : ℍ :=
  (P.amp r ^ 2 * ∑ i, side z b i * side u b i) • P.factor b b

section
variable {P} [Nonempty (Fin r)]
include ho

lemma amp_norm (t : ℝ) :
    (P.amp r ^ 2 * (Real.sqrt r * t)) • (P.off : ℍ) = ↑(2⁻¹ * t) := by
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
  congr 1
  rw [amp_sq]
  have h := Real.sqrt_pos.mpr (size_pos (r := r))
  field_simp

lemma sesq_probe' (z u : Vec) (l : Λ) :
    sesq (P.probe z) (P.probe u) (P.slope M l) =
      (P.fixedSide z u false + P.fixedSide z u true) +
      ↑(2⁻¹ * (M.laneData.raw (z.1,u.2) l + M.laneData.raw (u.1,z.2) l)) := by
  rw [sesq_probe]
  simp only [Fintype.sum_bool, dot_same, dot_symm M z u l true false, dot_lr,
    factor_lr ho, factor_rl ho, amp_norm ho, fixedSide, mul_add, Quaternion.coe_add]
  abel

variable [Fintype Λ] {M} (hm : M.Valid)

omit ho [Nonempty (Fin r)] in
lemma av_coe_raw (M : Match (Fin r) Λ) (f : Λ → ℝ) :
    av M.wt (fun l => (f l : ℍ)) = ↑(av M.wt f) :=
  av_map M.wt (Algebra.linearMap ℝ ℍ) f

omit ho [Nonempty (Fin r)] in
lemma lane_c (M : Match (Fin r) Λ) (z : Vec) (l : Λ) :
    M.laneData.c z l = M.laneData.raw z l - av M.wt (M.laneData.raw z) := by
  rw [av_eq_sum']
  rfl

include hm

lemma sesq_centered (z u : Vec) (l : Λ) :
    sesq (P.probe z) (P.probe u) (P.centered M l) = ↑(M.laneData.polar z u l) := by
  rw [centered, mean_eq_av, map_sub, ← av_map]
  simp only [sesq_probe' ho]
  rw [av_add, hm.av_const, add_sub_add_left_eq_sub, av_coe_raw, av_mul, av_add,
    ← Quaternion.coe_sub, LaneData.polar, lane_c, lane_c]
  congr 1
  ring

lemma quad_centered (z : Vec) (l : Λ) :
    (P.centered M l).quad (P.probe z) = M.laneData.c z l := by
  rw [HMat.quad, QMat.tr_fintype, Fintype.sum_unique]
  change (sesq _ _ _).re = _
  rw [sesq_centered ho hm, Quaternion.re_coe, LaneData.polar, Prod.mk.eta]
  ring

lemma norm_sq_centered (z u : Vec) (l : Λ) :
    ‖(P.probe z).adj * (P.centered M l).mat * P.probe u‖ ^ 2 = M.laneData.polar z u l ^ 2 := by
  rw [QMat.norm_sq_eq_sum (QMat.rows_univ _) (QMat.cols_univ _),
    Fintype.sum_unique, Fintype.sum_unique]
  change ‖sesq _ _ _‖^2 = _
  rw [sesq_centered ho hm]
  simp

lemma corr_probe (z u : Vec) :
    P.corr M (P.probe z).cov (P.probe u).cov = M.laneData.model β z u := by
  simp only [corr_apply, QEuler.corr_cov, quad_centered ho hm, norm_sq_centered ho hm]
  rw [av_sub, av_mul]
  simp only [av_eq_sum', pow_two]
  rfl

end

/-! ### Penalty bound -/

lemma scalar_four (x y z w : ℝ) :
    (x^2 + y^2) * (z^2 + w^2) ≤ (x^4 + y^4) + (z^4 + w^4) := by
  linarith only [sq_nonneg ((x^2 + y^2) - (z^2 + w^2)),
    sq_nonneg (x^2 - y^2), sq_nonneg (z^2 - w^2)]

lemma quart_perm (z : Vec) (l : Λ) :
    LaneData.quart z = ∑ i,
      ((side z false (perm M l false i))^4 + (side z true (perm M l true i))^4) := by
  rw [LaneData.quart, Finset.sum_add_distrib]
  exact congrArg _ (Equiv.sum_comp (perm M l true) (fun i => z.2 i ^ 4)).symm

variable {P}
include ho

local notation "mp" l:arg z:arg => matched M l (probe P z)

lemma mass_probe (z u : Vec) (l : Λ) :
    mass (mp l z) (mp l u) ≤
      P.amp r ^ 4 * (LaneData.quart z + LaneData.quart u) := by
  rw [quart_perm M z l, quart_perm M u l, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [norm_slot, probe_match, norm_smul, norm_phase ho, mul_one,
    Real.norm_eq_abs, sq_abs, mul_pow, ← mul_add]
  rw [mul_mul_mul_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (scalar_four ..) (by change 0 ≤ P.amp r ^ 4; positivity)

lemma transfer_probe (z u : Vec) (l : Λ) (b c : Bool) :
    transfer (mp l z) (mp l u) b c = P.amp r ^ 4 * dotSide M z u l b c ^ 2 := by
  simp only [transfer, probe_match, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_phase ho, one_pow, mul_one]
  rw [dotSide, pow_two (∑ _, _), Finset.sum_mul]
  simp only [Finset.mul_sum]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

variable [Nonempty (Fin r)]

lemma penalty_probe (z u : Vec) (l : Λ) :
    penalty (mp l z) (mp l u) ≤ (P.off^2)⁻¹ *
      ((LaneData.quart z + LaneData.quart u) / r +
        M.laneData.raw (z.1,u.2) l ^ 2 + M.laneData.raw (u.1,z.2) l ^ 2) := by
  have h : penalty (mp l z) (mp l u) ≤ 4 * penalty (mp l z) (mp l u) := by
    linarith only [penalty_nonneg (mp l z) (mp l u)]
  refine h.trans ?_
  rw [penalty, transfer_probe ho, transfer_probe ho, dot_symm M z u l true false, dot_lr, dot_lr]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mass_probe ho M z u l)
    le_rfl) le_rfl) (by norm_num)).trans ?_
  have hr := size_pos (r := r)
  apply le_of_eq
  simp only [amp_four, mul_pow, Real.sq_sqrt hr.le]
  field_simp

variable {M} [Fintype Λ]

lemma corrected_probe (hp : P.Laws) (hm : M.Valid) (z u : Vec) :
    |P.corrected M (P.probe z).cov (P.probe u).cov - M.laneData.model β z u|
      ≤ (2^18 * P.err / P.off^2) * M.laneData.errorScale z u := by
  have h : 0 ≤ 2^18 * P.err := mul_nonneg (by norm_num) hp.err_nonneg
  rw [corrected_cov, corr_probe ho hm, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg h (av_nonneg hm.nonneg fun _ => penalty_nonneg _ _)),
    div_eq_mul_inv, mul_assoc (2^18 * P.err)]
  apply mul_le_mul_of_nonneg_left _ h
  refine (av_mono hm.nonneg (penalty_probe ho M z u)).trans ?_
  rw [av_mul, av_add, av_add, hm.av_const]
  simp only [av_eq_sum', pow_two]
  exact le_rfl

end
end PairData

public theorem calc_service : Calc := by
  intro C _ _ _ β P hp hc ho Λ _ n _ M hm
  obtain ⟨r, hr⟩ := P.corrected_coverage hp hc hm
  refine ⟨P.corrected M, r, P.corrected_isSymm M, hr, ?_⟩
  intro W w d hs
  exact ⟨P.probe, hs, P.trace_probe ho, fun l z => P.quad_centered ho hm z l,
    P.corrected_probe ho hp hm⟩

end OAI.NumberTheory.BSD.RADCOM.Variation
