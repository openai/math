module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.PSeries

/-!
# The Cartesian oscillator

Proof of `OscAPI`.

* `Osc.Proof` works with Hermites in arbitrary finite dimension. We characterize
  the basis by its Gaussian short-time Fourier transform, making construction,
  symmetries, norm bounds, and completeness fairly direct.
* `Grav.Proof` specializes to dimension four and a specific unitary basis.
  We match the coherent beams and modes; establish expansion and energy
  identities in the chiral sector; prove cyclicity under real quadratic
  multiplications by tracking circular ladder operations on occupancies;
  and finally deduce a uniqueness principle for compatible sesquilinear
  forms by analyzing the induced action on the ground level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section
section
namespace Osc.Proof
open scoped RealArith

open Filter MeasureTheory Matrix ADS.Tree
open scoped FastInstances FastInstances.Normed ComplexConjugate
open scoped ContDiff Topology CartVolume

attribute [local irreducible] ip2 norm2 spn hn

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b : X ι → ℂ}

/-! ## Elementary ladders

We first work in the coordinate basis; R raises and L lowers.
-/

@[expose] public def Xmul (i : ι) (a : X ι → ℂ) : X ι → ℂ := fun x ↦ x i * a x

omit [DecidableEq ι] in
public theorem tame_X [SchAPI] (i : ι) : TameOp 1 (Xmul i) :=
  (show Lin (fun x : X ι ↦ (x i : ℂ)) by
    constructor <;> intros <;> simp [Complex.real_smul]).tame_mul

public theorem tame_D (i : ι) : TameOp 1 (partialD i) :=
  tame_fderiv_apply _

theorem DX (ha : Rapid a) (i j : ι) :
    partialD i (Xmul j a) = Xmul j (partialD i a) + if i = j then a else 0 := by
  let M : X ι →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  funext x
  change fderiv ℝ (fun y ↦ M y * a y) x _ = _
  rw [fderiv_fun_mul M.differentiableAt (ha.differentiable x), M.fderiv]
  change _ + a x * (((Pi.single i 1 : X ι) j : ℝ) : ℂ) = _
  split_ifs with h
  · rw [h, Pi.single_eq_same, Complex.ofReal_one, mul_one]; rfl
  · rw [Pi.single_eq_of_ne (Ne.symm h), Complex.ofReal_zero, mul_zero]; rfl

theorem DD (ha : Rapid a) (i j : ι) :
    partialD i (partialD j a) = partialD j (partialD i a) := by
  funext x
  have ha' := ha.fderiv.differentiable x
  unfold partialD
  rw [fderiv_clm_apply ha' (differentiableAt_const _),
    fderiv_clm_apply ha' (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ha.smooth.contDiffAt.isSymmSndFDerivAt (by
    simp) _ _

def r : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem rr : r*r = 2⁻¹ := by
  unfold r
  rw [← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

def R (i : ι) (a : X ι → ℂ) := r • (Xmul i a - partialD i a)
def L (i : ι) (a : X ι → ℂ) := r • (Xmul i a + partialD i a)

variable [SchAPI]

theorem tame_R (i : ι) : TameOp 1 (R i) :=
  ((tame_X i).op_sub (tame_D i)).op_smul _

theorem tame_L (i : ι) : TameOp 1 (L i) :=
  ((tame_X i).op_add (tame_D i)).op_smul _

theorem ip_R (i : ι) (ha : Rapid a) (hb : Rapid b) : ip2 (R i a) b = ip2 a (L i b) := by
  have hX : ip2 (Xmul i a) b = ip2 a (Xmul i b) := by
    unfold ip2 Xmul
    congr 1
    funext
    rw [map_mul, Complex.conj_ofReal, mul_comm _ (conj _), mul_assoc]
  have hD : ip2 (partialD i a) b = -ip2 a (partialD i b) := ha.ip2_fderiv hb _
  rw [R, L, ip2_smul_left, ip2_smul_right, (rapObs_ip2' hb).sub, ha.ip2_add_right,
    hX, hD, sub_neg_eq_add]
  · simp only [r, map_inv₀, Complex.conj_ofReal]
  all_goals first | exact (tame_X i).rapid ‹_› | exact (tame_D i).rapid ‹_›

theorem RL (ha : Rapid a) (i j : ι) :
    R i (L j a) = (2⁻¹ : ℂ) •
      (Xmul i (Xmul j a) + Xmul i (partialD j a) -
      (Xmul j (partialD i a) + (if i = j then a else 0) + partialD i (partialD j a))) := by
  have hX := (tame_X j).rapid ha
  have hD := (tame_D j).rapid ha
  rw [L, (tame_R i).csmul _ (hX.add hD), R, smul_smul, rr,
    (tame_X i).add hX hD, (tame_D i).add hX hD, DX ha]

theorem LR (ha : Rapid a) (i j : ι) :
    L i (R j a) = R j (L i a) + if i = j then a else 0 := by
  have hX := (tame_X j).rapid ha
  have hD := (tame_D j).rapid ha
  have he : Xmul i (Xmul j a) = Xmul j (Xmul i a) := funext fun _ ↦ mul_left_comm ..
  rw [RL ha, R, (tame_L i).csmul _ (hX.sub hD), L, smul_smul, rr,
    (tame_X i).toRapOp.sub hX hD, (tame_D i).toRapOp.sub hX hD, DX ha, he,
    DD ha i j]
  simp only [eq_comm (a:=j) (b:=i)]
  module

theorem RL_diag (ha : Rapid a) (i : ι) (x : X ι) :
    R i (L i a) x = (2⁻¹ : ℂ) * ((x i * (x i : ℂ) - 1) * a x - partialD i (partialD i a) x) := by
  rw [RL ha, ite_eq_left rfl]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Xmul]
  ring

omit [SchAPI] in
public theorem fderiv_disp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]
    {f : E → ℂ} (hf : Differentiable ℝ f) (Z : E × E) (x v : E) :
    fderiv ℝ (disp Z f) x v = disp Z (fun y ↦
      fderiv ℝ f y v + Complex.I * pairing Z.2 v * f y) x := by
  let L := Complex.ofRealCLM ∘L pairingL Z.2
  have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const ((2:ℝ)⁻¹ • Z.1))
  have h' := (h.const_mul Complex.I).cexp.mul
    ((hf _).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const Z.1))
  unfold disp
  erw [h'.fderiv]
  simp only [L, id_eq, Function.comp_apply, ContinuousLinearMap.comp_apply, pairingL_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.comp_id, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

omit [SchAPI] in
theorem L_disp (i : ι) (Z) :
    L i (disp Z oscVac) = label Z i • disp Z oscVac := by
  funext x
  simp only [L, Pi.smul_apply, Pi.add_apply, Xmul, partialD, smul_eq_mul]
  rw [fderiv_disp rapid_oscVac.differentiable]
  simp only [disp, fderiv_oscVac, label, r, pairing_pi, single_dotProduct, one_mul,
    dotProduct_single, mul_one, Pi.sub_apply, Complex.ofReal_sub]
  ring

/-! ## Change of basis -/

section
variable (U : Matrix ι ι ℂ) (i j : ι)

omit [SchAPI] in
theorem create_eq : create U i a = ∑ j, U j i • R j a := by
  funext
  simp only [Finset.sum_apply, Pi.smul_apply, R, r, Pi.sub_apply, Xmul, smul_eq_mul,
    create, div_eq_inv_mul, mul_left_comm _ (_⁻¹)]

omit [SchAPI] in
theorem annih_eq : annih U i a = ∑ j, conj (U j i) • L j a := by
  funext
  simp only [Finset.sum_apply, Pi.smul_apply, L, r, Pi.add_apply, Xmul, smul_eq_mul,
    annih, div_eq_inv_mul, mul_left_comm _ (_⁻¹)]

theorem tame_create : TameOp 1 (create U i) := by
  rw [funext (fun a ↦ create_eq U i (a:=a))]
  exact tame_sum fun j _ ↦ (tame_R j).op_smul _

theorem tame_annih : TameOp 1 (annih U i) := by
  rw [funext (fun a ↦ annih_eq U i (a:=a))]
  exact tame_sum fun j _ ↦ (tame_L j).op_smul _

theorem adjoint (ha : Rapid a) (hb : Rapid b) :
    ip2 (create U i a) b = ip2 a (annih U i b) := by
  rw [create_eq, annih_eq, (rapObs_ip2' hb).sum (fun j _ ↦ ((tame_R j).rapid ha).smul _),
    ha.rapObs_ip2.sum (fun j _ ↦ ((tame_L j).rapid hb).smul _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ip2_smul_left, ip_R j ha hb, ip2_smul_right]

omit [SchAPI] in
theorem annih_disp (Z) :
    annih U i (disp Z oscVac) = ((Uᴴ *ᵥ label Z) i) • disp Z oscVac := by
  simp only [annih_eq, L_disp, mulVec, dotProduct, conjTranspose_apply, Complex.star_def,
    Finset.sum_smul, smul_smul]

theorem annih_R (ha : Rapid a) :
    annih U i (R j a) = R j (annih U i a) + conj (U j i) • a := by
  rw [annih_eq, annih_eq,
    (tame_R j).toRapOp.sum (fun k _ ↦ ((tame_L k).rapid ha).smul _)]
  simp_rw [LR ha, smul_add,
    fun k c ↦ (tame_R j).csmul c ((tame_L k).rapid ha)]
  simp only [Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem annih_create (hU : Uᴴ * U = 1) (ha : Rapid a) :
    annih U i (create U j a) = create U j (annih U i a) + if i = j then a else 0 := by
  rw [create_eq, create_eq,
    (tame_annih U i).toRapOp.sum (fun k _ ↦ ((tame_R k).rapid ha).smul _)]
  simp_rw [fun k c ↦ (tame_annih U i).csmul c ((tame_R k).rapid ha),
    fun k ↦ annih_R U i k ha, smul_add, smul_smul, mul_comm _ (conj _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  change _ + (Uᴴ * U) i j • a = _
  rw [hU, one_apply]; split <;> simp only [one_smul, zero_smul]
end

variable {U : Matrix ι ι ℂ}

omit [SchAPI] in
theorem recover_L (hU : Uᴴ * U = 1) (j) :
    ∑ i, U j i • annih U i a = L j a := by
  have h (k) : ∑ i, U j i * conj (U k i) = if j = k then 1 else 0 := by
    change (U * Uᴴ) j k = _
    rw [mul_eq_one_comm.mp hU, one_apply]
  simp_rw [annih_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem number_eq_RL (ha : Rapid a) : number a = ∑ i, R i (L i a) := by
  funext x
  simp only [number, pairing_pi, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_apply, RL_diag ha, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_eq_inv_mul]

theorem number_eq (hU : Uᴴ * U = 1) (ha : Rapid a) :
    number a = ∑ i, create U i (annih U i a) := by
  simp_rw [number_eq_RL ha, create_eq]
  rw [Finset.sum_comm (f:=fun i j ↦ U j i • _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← recover_L hU, (tame_R j).toRapOp.sum (fun i _ ↦ ((tame_annih U i).rapid ha).smul _)]
  exact Finset.sum_congr rfl fun i _ ↦ (tame_R j).csmul _ ((tame_annih U i).rapid ha)

public theorem tame_number : TameOp 2 (number (ι:=ι)) :=
  (tame_sum (s:=Finset.univ) (fun j _ ↦ (tame_R j).comp (tame_L j))).congr
    (fun _ ha ↦ (number_eq_RL ha).symm)

theorem ip_number (ha : Rapid a) (hb : Rapid b) :
    ip2 (number a) b = ip2 a (number b) := by
  rw [number_eq_RL ha, number_eq_RL hb,
    (rapObs_ip2' hb).sum (fun j _ ↦ ((tame_R j).comp (tame_L j)).rapid ha),
    ha.rapObs_ip2.sum (fun j _ ↦ ((tame_R j).comp (tame_L j)).rapid hb)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ip_R _ ((tame_L j).rapid ha) hb, ← ip2_conj, ← ip_R _ ((tame_L j).rapid hb) ha, ip2_conj]

public theorem ladders : LadderTheory where
  rapOp_create U i := (tame_create U i).toRapOp
  create_smul U i _ ha c := (tame_create U i).csmul c ha
  rapOp_annih U i := (tame_annih U i).toRapOp
  annih_smul U i _ ha c := (tame_annih U i).csmul c ha
  ip_create U i _ _ ha hb := adjoint U i ha hb
  annih_coherent := annih_disp
  annih_create hU i j _ ha := annih_create _ i j hU ha
  number_eq hU _ ha := number_eq hU ha
  rapOp_number := tame_number.toRapOp
  number_smul ha c := tame_number.csmul c ha
  ip_number := ip_number
  spn_number_est := tame_number.tame

/-! ## Multi-index arithmetic -/

section
omit [SchAPI]
variable (n : ι → ℕ) (i : ι)

omit [Fintype ι] in
public theorem up_self : up i n i = n i + 1 := by simp [up]

omit [Fintype ι] in
public theorem up_ne {j} (h : j ≠ i) : up i n j = n j := by simp [up, h]

omit [Fintype ι] in
public theorem down_self : down i n i = n i - 1 := by simp [down]

omit [Fintype ι] in
public theorem down_ne {j} (h : j ≠ i) : down i n j = n j := by simp [down, h]

omit [Fintype ι] in
public theorem down_up : down i (up i n) = n := by funext; simp [down, up]

omit [Fintype ι] in
public theorem up_down (h : 0 < n i) : up i (down i n) = n := by
  funext j
  rcases eq_or_ne j i with rfl | hn
  · rw [up_self, down_self, Nat.sub_add_cancel h]
  · rw [up_ne _ _ hn, down_ne _ _ hn]

public theorem deg_up : deg (up i n) = deg n + 1 := by
  simp [deg, up, Finset.sum_add_distrib, Pi.single_apply]

omit [DecidableEq ι] in
public theorem deg_ge : n i ≤ deg n :=
  Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)

@[elab_as_elim]
theorem occ_induction {motive : (ι → ℕ) → Prop} (zero : motive 0)
    (up : ∀ n i, motive n → motive (up i n)) : motive n := by
  refine (measure deg).wf.induction n (fun n ih ↦ ?_)
  by_cases hz : ∀ i, n i = 0
  · exact (show n = 0 from funext hz) ▸ zero
  · obtain ⟨i,hi⟩ := not_forall.mp hz
    have he := up_down _ _ (Nat.pos_of_ne_zero hi)
    have hd := deg_up (down i n) i
    rw [he] at hd
    rw [← he]
    exact up _ _ (ih _ (show deg (down i n) < _ from hd.ge))

def factor (i : ι) (n : ι → ℕ) : ℂ := Real.sqrt ((n i : ℝ)+1)

omit [Fintype ι] [DecidableEq ι] in
theorem factor_ne : factor i n ≠ 0 := by
  rw [factor, Ne, Complex.ofReal_eq_zero]; positivity

omit [Fintype ι] [DecidableEq ι] in
theorem conj_factor : conj (factor i n) = factor i n := Complex.conj_ofReal _

omit [Fintype ι] [DecidableEq ι] in
theorem factor_sq : factor i n * factor i n = (n i : ℂ)+1 := by
  rw [factor, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

theorem mono_up (v : ι → ℂ) :
    factor i n * mono (up i n) v = v i * mono n v := by
  unfold mono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj ↦ by
    rw [up_ne _ _ (Finset.mem_erase.mp hj).1])
  rw [up_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity), Complex.ofReal_mul, ← factor,
    mul_div, mul_div_mul_left _ _ (factor_ne n i), pow_succ', mul_div]

end

/-! ## Characterization by the window coefficients -/

def Spec (U : Matrix ι ι ℂ) (n : ι → ℕ) (a : X ι → ℂ) : Prop :=
  Rapid a ∧ ∀ Z, ip2 a (disp Z oscVac) =
    Complex.exp (-(pairing Z Z : ℂ)/4) * mono n (Uᴴ *ᵥ label Z)

omit [DecidableEq ι] in
public theorem osc_ext (ha : Rapid a) (hb : Rapid b)
    (h : ∀ Z, ip2 a (disp Z oscVac) = ip2 b (disp Z oscVac)) : a = b :=
  vac_ext ha hb fun Z ↦ by rw [stft, stft, ← ip2_conj, h, ip2_conj]

omit [DecidableEq ι] in
theorem Spec.uniq {n} (h : Spec U n a) (h' : Spec U n b) : a = b :=
  osc_ext h.1 h'.1 (fun Z ↦ (h.2 Z).trans (h'.2 Z).symm)

omit [DecidableEq ι] [SchAPI] in
theorem spec_zero : Spec U 0 oscVac :=
  ⟨rapid_oscVac, fun Z ↦ by
    rw [← ip2_conj, ← stft, stft_oscVac]
    simp only [← Complex.exp_conj, mono, map_div₀, map_neg, map_ofNat, Complex.conj_ofReal,
      Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      pow_zero, div_one, Finset.prod_const_one, mul_one]⟩

theorem Spec.up {n} (h : Spec U n a) (i) :
    Spec U (up i n) ((factor i n)⁻¹ • create U i a) :=
  ⟨((tame_create U i).rapid h.1).smul _, fun Z ↦ by
    rw [ip2_smul_left, adjoint _ _ h.1 (rapid_oscVac.disp _), annih_disp,
      ip2_smul_right, h.2, mul_left_comm ((Uᴴ *ᵥ label Z) i), ← mono_up, map_inv₀,
      conj_factor, mul_left_comm, inv_mul_cancel_left₀ (factor_ne n i)]⟩

theorem spec (U : Matrix ι ι ℂ) (n : ι → ℕ) : Spec U n (hn U n) := by
  unfold hn
  refine Classical.epsilon_spec (show ∃ a, Spec U n a from ?_)
  induction n using occ_induction with
  | zero => exact ⟨_, spec_zero⟩
  | up n i ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨_, ha.up i⟩

theorem hn_zero (U : Matrix ι ι ℂ) : hn U 0 = oscVac := (spec ..).uniq spec_zero

theorem create_hn (U : Matrix ι ι ℂ) (i n) :
    create U i (hn U n) = factor i n • hn U (up i n) := by
  rw [(spec _ (up i n)).uniq ((spec U n).up i), smul_smul, mul_inv_cancel₀ (factor_ne n i),
    one_smul]

/-! ## Lowering, normalization, orthogonality -/

section
variable (hU : Uᴴ * U = 1) (i : ι)

include hU

theorem annih_zero {n} (hi : n i = 0) : annih U i (hn U n) = 0 := by
  induction n using occ_induction with
  | zero =>
    rw [hn_zero, ← zero_disp oscVac, annih_disp]
    have hz : label (ι:=ι) 0 = 0 := by funext; simp [label]
    simp [hz]
  | up n j ih =>
    have hij : i ≠ j := by rintro rfl; rw [up_self] at hi; contradiction
    rw [up_ne _ _ hij] at hi
    apply (smul_right_inj (factor_ne n j)).mp
    rw [← (tame_annih U i).csmul _ (spec ..).1, ← create_hn,
      annih_create _ _ _ hU (spec ..).1, ih hi, ite_eq_right hij,
      (tame_create ..).toRapOp.zero, smul_zero, add_zero]

theorem annih_up_of_count {n}
    (hc : create U i (annih U i (hn U n)) = (n i : ℂ) • hn U n) :
    annih U i (hn U (up i n)) = factor i n • hn U n := by
  apply (smul_right_inj (factor_ne n i)).mp
  rw [← (tame_annih U i).csmul _ (spec ..).1, ← create_hn,
    annih_create _ _ _ hU (spec ..).1, hc, ite_eq_left rfl, smul_smul,
    factor_sq, add_smul, one_smul]

theorem count (n) : create U i (annih U i (hn U n)) = (n i : ℂ) • hn U n := by
  induction n using (measure (fun n : ι → ℕ ↦ n i)).wf.induction with
  | h n ih =>
    rcases Nat.eq_zero_or_pos (n i) with hz|hp
    · rw [annih_zero hU i hz, (tame_create ..).toRapOp.zero, hz, Nat.cast_zero, zero_smul]
    · obtain ⟨m,rfl⟩ : ∃ m, up i m = n := ⟨_, up_down n i hp⟩
      have hl : m i < up i m i := by rw [up_self]; exact Nat.lt_succ_self _
      rw [annih_up_of_count hU i (ih m hl), (tame_create U i).csmul _ (spec ..).1,
        create_hn, smul_smul, factor_sq, up_self, Nat.cast_add, Nat.cast_one]

theorem annih_up (n) : annih U i (hn U (up i n)) = factor i n • hn U n :=
  annih_up_of_count hU i (count hU i n)

theorem annih_hn (n) :
    annih U i (hn U n) = (Real.sqrt (n i) : ℂ) • hn U (down i n) := by
  rcases Nat.eq_zero_or_pos (n i) with hz|hp
  · rw [annih_zero hU i hz, hz, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
  · rw [← up_down n i hp, annih_up hU, down_up, up_self, Nat.cast_add, Nat.cast_one, factor]

theorem number_hn (n) : number (hn U n) = (deg n : ℂ) • hn U n := by
  simp_rw [number_eq hU (spec U n).1, count hU,
    ← Finset.sum_smul, deg, Nat.cast_sum]

theorem ip_self (n) : ip2 (hn U n) (hn U n) = 1 := by
  induction n using occ_induction with
  | zero => rw [hn_zero, ip2_oscVac]
  | up n j ih =>
    have h := adjoint U j (spec U n).1 (spec U (up j n)).1
    rw [create_hn, annih_up hU, ip2_smul_left, conj_factor, ip2_smul_right, ih] at h
    exact mul_left_cancel₀ (factor_ne n j) h

theorem norm2_hn (n) : norm2 (hn U n) = 1 := by
  have h := ip_self hU n
  rw [ip2_self, ← Complex.ofReal_one, Complex.ofReal_inj, ← one_pow 2] at h
  exact (sq_eq_sq₀ (norm2_nonneg _) zero_le_one).mp h

theorem count_ip (n m) :
    (n i : ℂ) * ip2 (hn U n) (hn U m) =
      ip2 (annih U i (hn U n)) (annih U i (hn U m)) := by
  rw [← adjoint _ _ ((tame_annih ..).rapid (spec ..).1) (spec ..).1,
    count hU, ip2_smul_left, map_natCast]

theorem ip_hn (n m) :
    ip2 (hn U n) (hn U m) = if n = m then 1 else 0 := by
  split_ifs with h
  · rw [h, ip_self hU]
  by_contra he
  apply h
  funext j
  have ht := congrArg conj (count_ip hU j m n)
  rw [map_mul, map_natCast, ip2_conj, ip2_conj, ← count_ip hU] at ht
  exact_mod_cast mul_right_cancel₀ he ht.symm

end

/-! ## Transformation rules -/

public theorem transform {V : Matrix ι ι ℂ} {n}
    {M} (h : PairIsom M)
    (ha : Rapid a)
    (hip : ∀ Z, ip2 a (disp (M Z) oscVac) = ip2 (hn U n) (disp Z oscVac))
    {p : ι → ℂ} (hp : ∀ i, ‖p i‖ = 1)
    (he : ∀ Z i, (Vᴴ *ᵥ label (M Z)) i = p i * (Uᴴ *ᵥ label Z) i) :
    a = (∏ i, p i ^ n i) • hn V n := by
  refine osc_ext ha ((spec ..).1.smul _) (fun Z' ↦ ?_)
  obtain ⟨Z, rfl⟩ := h.surjective Z'
  rw [hip, ip2_smul_left, (spec ..).2, (spec ..).2, h.pair, mul_left_comm (conj _)]
  congr 1
  rw [map_prod, mono, mono, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [he, map_pow, mul_div, mul_pow, ← mul_assoc, ← mul_pow, Complex.conj_mul', hp,
      Complex.ofReal_one, one_pow, one_pow, one_mul]

theorem mp_hn (U V : Matrix ι ι ℂ)
    {M} (h : PhaseRotation M) {p : ι → ℂ} (hp : ∀ i, ‖p i‖ = 1)
    (he : ∀ Z i, (Vᴴ *ᵥ label (M Z)) i = p i * (Uᴴ *ᵥ label Z) i) (n) :
    mpCompact M (hn U n) = (∏ i, p i ^ n i) • hn V n :=
  transform h.toPairIsom (h.rapid_mp (spec ..).1) (fun Z ↦ by
    rw [← h.mp_coherent, h.ip2_mp (spec ..).1 (rapid_oscVac.disp _)]) hp he

theorem sft_hn (U : Matrix ι ι ℂ) (n) :
    SFT (hn U n) = ((-Complex.I) ^ deg n) • hn U n := by
  rw [deg, ← Finset.prod_pow_eq_pow_sum]
  refine transform (M:=fun Z ↦ (Z.2, -Z.1)) ⟨fun Z W ↦ ?_⟩ (spec ..).1.sft
    (fun Z ↦ ?_) (U:=U) (p:=fun _ ↦ -Complex.I) (by simp)
    (fun Z i ↦ ?_)
  · simp [pairing_prod, pairing_neg_left, pairing_neg_right, add_comm]
  · rw [← (spec U n).1.ip2_SFT (rapid_oscVac.disp Z), rapid_oscVac.SFT_disp,
      SFT_oscVac]
  · suffices label (Z.2, -Z.1) = (-Complex.I) • label Z by
      rw [this, mulVec_smul]; rfl
    funext
    simp only [label, Pi.neg_apply, Complex.ofReal_neg, mul_neg, Pi.smul_apply, smul_eq_mul,
      ← mul_div_assoc, mul_add, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    ac_rfl

theorem conj_hn_one (n : ι → ℕ) (x) : conj (hn 1 n x) = hn 1 n x := by
  refine congrFun (osc_ext (spec 1 n).1.conj (spec 1 n).1 (fun Z ↦ ?_)) x
  let W := (Z.1,-Z.2)
  have hd (y) : conj (disp W oscVac y) = disp Z oscVac y := by
    simp only [W, disp, pairing_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
      map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul_neg, conj_oscVac]
  have he : ip2 (fun y ↦ conj (hn 1 n y)) (disp Z oscVac) =
      conj (ip2 (hn 1 n) (disp W oscVac)) := by
    simp only [ip2, ← integral_conj, map_mul, hd]
  rw [he, (spec ..).2, (spec ..).2]
  simp only [W, pairing_prod, pairing_neg_left, pairing_neg_right, neg_neg, mono, label,
    conjTranspose_one, one_mulVec, map_mul, ← Complex.exp_conj, map_div₀, map_neg,
    map_prod, map_pow, map_add, Complex.conj_ofReal, map_ofNat, Complex.conj_I,
    Pi.neg_apply, Complex.ofReal_neg, neg_mul_neg]

public theorem hermite : HermiteTheory where
  rapid_hn _ _ := (spec ..).1
  ip_hn_coherent _ _ := (spec ..).2
  hn_zero _ := hn_zero _
  create_hn _ := create_hn _
  annih_hn := annih_hn
  number_hn := number_hn
  conj_hn_one := conj_hn_one
  SFT_hn _ := sft_hn _
  mp_hn _ _ _ := mp_hn _ _
  norm2_hn := norm2_hn
  ip_hn := ip_hn

/-! ## Bounds

Outside the ball at the square-root energy scale we have Gaussian
decay: compare the window coefficient at `Z` with that at `Z/2`.
-/

section
variable (n : ι → ℕ)

theorem ip_bound (hU : Uᴴ * U = 1) (Z) :
    ‖ip2 (hn U n) (disp Z oscVac)‖ ≤ 1 :=
  ((spec ..).1.ip2_le (rapid_oscVac.disp Z)).trans_eq (by
    rw [norm2_hn hU, norm2_disp, norm2_oscVac, mul_one])

omit [DecidableEq ι] [SchAPI] in
public theorem mono_smul (v : ι → ℂ) (c : ℂ) :
    mono n (c • v) = c ^ deg n * mono n v := by
  simp only [mono, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deg]

theorem ip_double (U : Matrix ι ι ℂ) (Z) :
    ip2 (hn U n) (disp Z oscVac) =
      Complex.exp (-3/16 * pairing Z Z) * 2^deg n *
      ip2 (hn U n) (disp ((2:ℝ)⁻¹ • Z) oscVac) := by
  have hl : label Z = (2:ℂ) • label ((2:ℝ)⁻¹ • Z) := by
    funext
    simp only [label, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [(spec ..).2, (spec ..).2, hl, mulVec_smul, mono_smul,
    mul_mul_mul_comm _ (2^deg n), ← Complex.exp_add, smul_pairing, pairing_smul]
  congr 2
  push_cast; ring

theorem ip_tail (hU : Uᴴ * U = 1) (Z)
    (h : 8 * deg n ≤ pairing Z Z) :
    ‖ip2 (hn U n) (disp Z oscVac)‖ ≤ ‖Complex.exp (-((16:ℂ)⁻¹) * pairing Z Z)‖ := by
  rw [ip_double, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
    Complex.norm_exp, Complex.norm_exp]
  have he : (2:ℝ)^deg n ≤ Real.exp (deg n) := by
    rw [← mul_one (deg n : ℝ), Real.exp_nat_mul]
    gcongr
    exact (by norm_num : (2:ℝ) ≤ 1+1).trans (Real.add_one_le_exp 1)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (ip_bound _ hU _) (norm_nonneg _) (by positivity)) ?_
  rw [mul_one, ← Real.exp_add, Real.exp_le_exp]
  norm_num; rarith [h]

end

theorem window_est (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃U : Matrix ι ι ℂ⦄, Uᴴ * U = 1 → ∀ n Z,
      (1 + ‖Z‖)^(2*l) * ‖stft oscVac (hn U n) Z‖ ≤ C * weight n ^ l := by
  let G (Z : X ι × X ι) := Complex.exp (-((16:ℂ)⁻¹) * pairing Z Z)
  have hg : Rapid G := rapid_gaussian (by norm_num)
  obtain ⟨c,hc,h⟩ := exists_mul_norm_sq_le_pairing (X ι × X ι)
  refine ⟨max ((2 + 16/c)^l) (spn (2*l) G), by positivity, fun U hU n Z ↦ ?_⟩
  have hw : 1 ≤ weight n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [stft, ← ip2_conj, Complex.norm_conj]
  rcases le_total (8 * (deg n : ℝ)) (pairing Z Z) with ht|ht
  · exact le_trans (mul_le_mul_of_nonneg_left (ip_tail n hU Z ht) (by positivity))
      ((hg.norm_bound _ _).trans ((le_max_right ..).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (pow_nonneg (zero_le_one.trans hw) _))
    rw [pow_mul, ← mul_pow]
    refine (mul_le_of_le_one_right (by positivity) (ip_bound _ hU _)).trans
      (pow_le_pow_left₀ (by positivity) ?_ _)
    have hs : ‖Z‖^2 ≤ 8/c * deg n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; exact (h Z).trans ht
    unfold weight
    rw [div_eq_mul_inv] at hs ⊢
    rarith [hs, sq_nonneg (1-‖Z‖), Nat.cast_nonneg (α:=ℝ) (deg n), inv_pos.mpr hc]

theorem spn_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃U : Matrix ι ι ℂ⦄, Uᴴ * U = 1 →
      ∀ n, spn k (hn U n) ≤ C * weight n ^ (k + Fintype.card ι + 2) := by
  obtain ⟨A,hA,ha⟩ := spn_from_stft_est (E:=X ι) rapid_oscVac norm2_oscVac k
  obtain ⟨B,hB,hb⟩ := window_est (ι:=ι) (k + Fintype.card ι + 2)
  refine ⟨A*B, by positivity, fun U hU n ↦ ?_⟩
  rw [mul_assoc]
  refine ha (spec ..).1 (fun Z ↦ le_trans ?_ (hb hU n Z))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (norm_nonneg _)) (by
      rw [Module.finrank_fintype_fun_eq_card]; omega)) (norm_nonneg _)

theorem coeff_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃U : Matrix ι ι ℂ⦄, Uᴴ * U = 1 →
      ∀ ⦃a⦄, Rapid a → ∀ n,
        weight n ^ k * ‖ip2 (hn U n) a‖ ≤ C * spn (2*k + Fintype.card ι + 1) a := by
  induction k with
  | zero =>
    obtain ⟨C,hC,h⟩ := norm2_est (E:=X ι)
    rw [Module.finrank_fintype_fun_eq_card] at h
    refine ⟨C,hC,fun U hU a ha n ↦ ?_⟩
    rw [pow_zero, one_mul, mul_zero, zero_add]
    refine ((spec ..).1.ip2_le ha).trans ?_
    rw [norm2_hn hU, one_mul]
    exact h ha
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    have ht := (tame_id.mono (Nat.zero_le _)).op_add (tame_number (ι:=ι))
    obtain ⟨A,hA,hb⟩ := ht.tame (2*k + Fintype.card ι + 1)
    refine ⟨C*A, by positivity, fun U hU a ha n ↦ ?_⟩
    have he : ip2 (hn U n) (a + number a) = weight n * ip2 (hn U n) a := by
      rw [(spec ..).1.ip2_add_right ha (tame_number.rapid ha),
        ← ip_number (spec ..).1 ha, number_hn hU, ip2_smul_left, map_natCast]
      simp [weight, add_mul]
    have hw : 0 ≤ weight n := by unfold weight; positivity
    have hi := h hU (ht.rapid ha) n
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] at hi
    rw [pow_succ, mul_assoc, mul_assoc C]
    rw [show 2*(k+1) + Fintype.card ι + 1 = 2*k + Fintype.card ι + 1 + 2 by omega]
    exact hi.trans (mul_le_mul_of_nonneg_left (hb ha) hC.le)

omit [SchAPI] in
theorem boxes :
    Tendsto (fun s : Finset ℕ ↦ Fintype.piFinset (fun _ : ι ↦ s)) atTop atTop := by
  refine tendsto_atTop.mpr fun u ↦ ?_
  filter_upwards [eventually_ge_atTop (u.biUnion (fun n ↦ Finset.univ.image n))] with s hs
  exact fun n hn ↦ Fintype.mem_piFinset.mpr fun i ↦
    hs (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

omit [SchAPI] in
theorem sum_weight : Summable fun n : ι → ℕ ↦ (weight n ^ (2*Fintype.card ι))⁻¹ := by
  let f (_ : ι) (k : ℕ) := ((1 + k : ℝ)^2)⁻¹
  have hf (i) : Summable (f i) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    simpa [f, add_comm] using h
  have hp (n : ι → ℕ) : 0 ≤ (weight n ^ (2*Fintype.card ι))⁻¹ := by
    unfold weight; positivity
  refine summable_of_sum_le (c:=∏ i, ∑' k, f i k) hp fun u ↦ ?_
  obtain ⟨s,hs⟩ := (tendsto_atTop.mp boxes u).exists
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ hp _)).trans ?_
  refine le_trans ?_ (Finset.prod_le_prod₀
    (fun i _ ↦ Finset.sum_nonneg (s:=s) (f:=f i) fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    (fun i _ ↦ (hf i).sum_le_tsum _ (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))))
  rw [← Finset.sum_prod_piFinset]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [pow_mul, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  unfold f weight
  gcongr
  exact deg_ge n i

public theorem bounds : BoundsTheory where
  summable_weight := sum_weight
  spn_hn_est := spn_est
  coeff_hn_est := coeff_est

/-! ## Completeness

We check the reproducing kernel on the coherent family,
using the exponential series.
-/

omit [SchAPI] in
theorem mono_kernel (y z : ι → ℂ) :
    Tendsto (fun s ↦ ∑ n ∈ Fintype.piFinset (fun _ : ι ↦ s), conj (mono n y) * mono n z)
      atTop (𝓝 (Complex.exp (star y ⬝ᵥ z))) := by
  let f i k := (conj (y i) * z i)^k / (Nat.factorial k : ℂ)
  have he (n : ι → ℕ) : conj (mono n y) * mono n z = ∏ i, f i (n i) := by
    rw [mono, mono, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity), map_pow, ← mul_pow, Complex.ofReal_natCast]
  simp_rw [he, Finset.sum_prod_piFinset, dotProduct, Complex.exp_sum]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (conj (y i) * z i)

omit [SchAPI] in
public theorem dot_label_rotated (hU : Uᴴ * U = 1) (Z W) :
    star (Uᴴ *ᵥ label Z) ⬝ᵥ (Uᴴ *ᵥ label W) =
      (pairing Z W + Complex.I * dispPair Z W) / 2 := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose,
    mul_eq_one_comm.mp hU, vecMul_one]
  simp only [dispPair, pairing_prod, pairing_pi, dotProduct, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_div, Pi.star_apply, Complex.star_def, label]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    linear_combination -(Z.2 i : ℂ) * (W.2 i : ℂ) * Complex.I_sq

theorem coherent_kernel (hU : Uᴴ * U = 1) (Z W) :
    Tendsto (fun s ↦ ∑ n ∈ Fintype.piFinset (fun _ : ι ↦ s),
      conj (oscCoeff (hn U) (disp Z oscVac) n) * oscCoeff (hn U) (disp W oscVac) n)
      atTop (𝓝 (ip2 (disp Z oscVac) (disp W oscVac))) := by
  have ht := (mono_kernel (Uᴴ *ᵥ label Z) (Uᴴ *ᵥ label W)).const_mul
    (conj (Complex.exp (-(pairing Z Z : ℂ)/4)) * Complex.exp (-(pairing W W : ℂ)/4))
  have he : ip2 (disp Z oscVac) (disp W oscVac) =
      conj (Complex.exp (-(pairing Z Z : ℂ)/4)) * Complex.exp (-(pairing W W : ℂ)/4) *
      Complex.exp (star (Uᴴ *ᵥ label Z) ⬝ᵥ (Uᴴ *ᵥ label W)) := by
    rw [ip2_disp_oscVac, dot_label_rotated hU, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add, pairing_sub_left, pairing_sub_right, pairing_sub_right,
      pairing_comm W Z, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
    congr 1
    push_cast
    ring
  rw [he]
  refine ht.congr (fun s ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [oscCoeff, oscCoeff, (spec U n).2, (spec U n).2, map_mul, mul_mul_mul_comm]

def expand (U : Matrix ι ι ℂ) (a) := oscSynth (hn U) (oscCoeff (hn U) a)

attribute [local instance] hermite bounds

theorem rapid_expand (hU : Uᴴ * U = 1) (ha : Rapid a) : Rapid (expand U a) :=
  (system_hn hU).rapid_synth ((system_hn hU).coeff_rapid ha)

theorem expand_coherent (hU : Uᴴ * U = 1) (W) :
    expand U (disp W oscVac) = disp W oscVac := by
  have hw := rapid_oscVac.disp W
  refine vac_ext (rapid_expand hU hw) hw fun Z ↦ ?_
  have h := system_hn hU
  have hs := h.ip_synth (h.coeff_rapid hw) (rapid_oscVac.disp Z)
  exact tendsto_nhds_unique (Tendsto.comp hs boxes) (coherent_kernel hU Z W)

theorem ip_expand (hU : Uᴴ * U = 1) (ha : Rapid a) (hb : Rapid b) :
    ip2 (expand U a) b = ip2 a (expand U b) := by
  have h := system_hn hU
  rw [← ip2_conj, expand, expand, ← (h.ip_synth (h.coeff_rapid ha) hb).tsum_eq,
    ← (h.ip_synth (h.coeff_rapid hb) ha).tsum_eq, Complex.conj_tsum]
  exact tsum_congr fun _ ↦ by rw [map_mul, starRingEnd_self_apply, mul_comm]

public theorem complete : CompletenessTheory where
  synth_coeff_hn hU a ha := by
    refine vac_ext (rapid_expand hU ha) ha fun Z ↦ ?_
    rw [stft, stft, ← expand, ← ip_expand hU (rapid_oscVac.disp Z) ha, expand_coherent hU]

end Osc.Proof
end

section
namespace Grav.Proof

open Filter MeasureTheory Matrix Spin Osc ADS.Tree
open scoped FastInstances FastInstances.Normed ComplexConjugate
open scoped ContDiff Topology CartVolume Real

attribute [local irreducible] ip2 norm2 spn hn
attribute [local instance] Osc.Proof.ladders Osc.Proof.hermite Osc.Proof.bounds Osc.Proof.complete

/-! ## Circular basis and beams -/

local notation "r" => (Real.sqrt 2 : ℂ)
local notation "I" => Complex.I

theorem asSpin_eq (x : V 4) (i : Fin 2) :
    asSpin x i = (x (idxL i) : ℂ) + x (idxR i) * I := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem r_sq : r^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

local macro "basis_simp" : tactic =>
  `(tactic| simp [fockBasis, Fin.sum_univ_four, idxL, idxR,
    Matrix.mulVec, dotProduct, div_eq_mul_inv])

theorem adjL (i : Fin 2) (u : CV 4) :
    (fockBasisᴴ *ᵥ u) (idxL i) = (u (idxL i) + I * u (idxR i)) / r := by
  fin_cases i <;> basis_simp <;> ring

theorem adjR (i : Fin 2) (u : CV 4) :
    (fockBasisᴴ *ᵥ u) (idxR i) = (u (idxL i) - I * u (idxR i)) / r := by
  fin_cases i <;> basis_simp <;> ring

theorem basL (i : Fin 2) (u : CV 4) :
    (fockBasis *ᵥ u) (idxL i) = (u (idxL i) + u (idxR i)) / r := by
  fin_cases i <;> basis_simp <;> ring

theorem basR (i : Fin 2) (u : CV 4) :
    (fockBasis *ᵥ u) (idxR i) = -I * (u (idxL i) - u (idxR i)) / r := by
  fin_cases i <;> basis_simp <;> ring

@[elab_as_elim] theorem lrCases {P : Fin 4 → Prop}
    (l : ∀ i, P (idxL i)) (rh : ∀ i, P (idxR i)) (j) : P j :=
  @Fin.addCases 2 2 P l rh j

theorem unitary : fockBasisᴴ * fockBasis = 1 := by
  refine ext_of_mulVec_single fun j ↦ ?_
  rw [← mulVec_mulVec, one_mulVec]
  generalize (Pi.single j 1 : CV 4) = u
  funext k
  cases k using lrCases with
  | l i =>
    rw [adjL, basL, basR, ← mul_div_assoc, ← add_div, div_div, ← sq, r_sq,
      ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring
  | rh i =>
    rw [adjR, basL, basR, ← mul_div_assoc, ← sub_div, div_div, ← sq, r_sq,
      ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring

theorem labL Z i : (fockBasisᴴ *ᵥ label Z) (idxL i) = labelV Z i := by
  rw [adjL, labelV]
  simp only [label, Pi.smul_apply, Pi.add_apply, asSpin_eq, smul_eq_mul]
  rw [← mul_div_assoc, ← add_div, div_div, ← sq, r_sq]
  ring

theorem labR Z i : (fockBasisᴴ *ᵥ label Z) (idxR i) = conj (labelW Z i) := by
  rw [adjR, labelW]
  simp only [label, Pi.smul_apply, Pi.sub_apply, asSpin_eq, smul_eq_mul, map_add, map_sub,
    map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← mul_div_assoc, ← sub_div, div_div, ← sq, r_sq]
  ring

theorem sum_four {R : Type} [AddCommMonoid R] (f : Fin 4 → R) :
    ∑ j, f j = ∑ i, f (idxL i) + ∑ i, f (idxR i) :=
  Fin.sum_univ_add (a:=2) (b:=2) f

theorem ip Z W :
    star (labelV Z) ⬝ᵥ labelV W + star (labelW W) ⬝ᵥ labelW Z =
      (pairing Z W + I * dispPair Z W) / 2 := by
  rw [← Osc.Proof.dot_label_rotated unitary]
  unfold dotProduct
  rw [sum_four]
  simp only [Pi.star_apply, Complex.star_def, labL, labR, starRingEnd_self_apply,
    mul_comm (labelW Z _)]

theorem centV v w : labelV (center v w) = v := by
  simp only [labelV, center, asSpin_asReal]
  rw [smul_smul, mul_neg, Complex.I_mul_I]
  module

theorem centW v w : labelW (center v w) = w := by
  simp only [labelW, center, asSpin_asReal]
  rw [smul_smul, mul_neg, Complex.I_mul_I]
  module

theorem cent Z : center (labelV Z) (labelW Z) = Z := by
  have h : labelV Z + labelW Z = asSpin Z.1 := by unfold labelV labelW; module
  have h' : labelV Z - labelW Z = I • asSpin Z.2 := by unfold labelV labelW; module
  rw [center, h, h', smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    asReal_asSpin, asReal_asSpin]

theorem coh x ξ : coherent x ξ = disp (x,ξ) oscVac := by
  have h : Real.sqrt (Real.sqrt π) ^ Module.finrank ℝ (V 4) = π := by
    have hd : Module.finrank ℝ (V 4) = 2*2 := by simp [V]
    rw [hd, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le]
  funext z
  simp only [coherent, disp, oscVac, inv_pow, ← Complex.ofReal_pow, h, pairing_pi,
    Complex.exp_add]
  ring

theorem dot_swap (x y : V 4) :
    star (asSpin x) ⬝ᵥ asSpin y =
      2 * (x ⬝ᵥ y : ℝ) - star (asSpin y) ⬝ᵥ asSpin x := by
  rw [eq_sub_iff_add_eq, Matrix.star_dotProduct (asSpin y), Complex.star_def,
    Complex.add_conj, re_dot_asSpin, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem amplitude Z :
    beam (labelV Z) (labelW Z) =
      (π * Complex.exp ((pairing Z Z : ℂ) / 4)) • coherent Z.1 Z.2 := by
  obtain ⟨x,ξ⟩ := Z
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext z
  rw [Pi.smul_apply, smul_eq_mul, coherent, mul_mul_mul_comm,
    mul_inv_cancel₀ hp, one_mul, ← Complex.exp_add, beam]
  congr 1
  simp only [labelV, labelW, pairing_prod, pairing_pi, dotProduct_smul, smul_dotProduct,
    star_smul, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_add, smul_eq_mul,
    dot_asSpin_self, Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
  rw [dot_swap z x, dot_swap ξ z, dot_swap ξ x, dotProduct_comm x z]
  push_cast
  linear_combination -(ξ ⬝ᵥ ξ : ℝ) / 4 * Complex.I_sq

theorem beam_kernel Z W :
    ip2 (beam (labelV Z) (labelW Z)) (beam (labelV W) (labelW W)) =
      π^2 * Complex.exp (star (labelV Z) ⬝ᵥ labelV W + star (labelW W) ⬝ᵥ labelW Z) := by
  rw [amplitude, amplitude, ip, coh, coh, ip2_smul_left, ip2_smul_right,
    ip2_disp_oscVac Z W, map_mul, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal,
    Complex.conj_ofReal, map_ofNat, ← mul_assoc, mul_mul_mul_comm, ← sq,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_add, pairing_sub_left,
    pairing_sub_right, pairing_sub_right, pairing_comm W Z]
  push_cast
  congr 2
  ring

theorem rot {A B : CM 2} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    PhaseRotation (rotPhase A B) := by
  have h Z W : pairing (rotPhase A B Z) (rotPhase A B W) = pairing Z W ∧
      dispPair (rotPhase A B Z) (rotPhase A B W) = dispPair Z W := by
    have hu := ip (rotPhase A B Z) (rotPhase A B W)
    conv_lhs at hu =>
      simp only [rotPhase, centV, centW, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
        ha, hb, vecMul_one, ip]
    rw [div_left_inj' (by norm_num)] at hu
    simpa [Complex.ext_iff] using hu.symm
  exact ⟨⟨fun Z W ↦ (h Z W).1⟩,fun Z W ↦ (h Z W).2⟩

public theorem beams : BeamTheory where
  labelV_center := centV
  labelW_center := centW
  center_label := cent
  ip_label := ip
  coherent_eq := coh
  beam_label := amplitude
  ip2_beam v w v' w' := by
    simpa only [centV, centW] using beam_kernel (center v w) (center v' w')
  beam_phase θ v w x := by
    have hp : phase θ x ⬝ᵥ phase θ x = x ⬝ᵥ x := (ortho_phase θ).map_pairing ..
    simp only [beam, hp, asSpin_phase, star_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
    rw [← mul_assoc (Complex.exp (-I * _)) (Complex.exp _), ← Complex.exp_add,
      neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  rotation_rotPhase := rot

attribute [local instance] beams

/-! ## Circular basis phase -/

def pre (t : ℝ) (a : GravOsc) : GravOsc := fun x ↦ a (phase t x)

theorem pre_beam t v w :
    pre t (beam v w) = beam (Complex.exp (-I*t) • v) (Complex.exp (-I*t) • w) :=
  funext (beam_phase t v w)

section
variable [SchAPI] {a : GravOsc}

theorem c_pre (t) : CRapOp (pre t) :=
  (ortho_phase t).tame.toCRapOp

theorem c_rot {A B : CM 2} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    CRapOp (rotate A B) :=
  ⟨rapOp_rotate hA hB, fun _ _ _ ↦ rotate_smul ..⟩

theorem beam_ext {S T : GravOsc → GravOsc}
    (hs : CRapOp S) (ht : CRapOp T)
    (ha : Rapid a) (h : ∀ v w, S (beam v w) = T (beam v w)) :
    S a = T a := by
  funext x
  have s := (cRapObs_eval x).comp hs
  have t := (cRapObs_eval x).comp ht
  exact s.toRapObs.ext_beam t.toRapObs s.csmul t.csmul (fun v w ↦ congrFun (h v w) x) ha

theorem rot_state {A B : CM 2} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (ha : State a) :
    State (rotate A B a) where
  rapid := (c_rot hA hB).rapid ha.rapid
  chiral t x := by
    have he := beam_ext ((c_pre t).comp (c_rot hA hB)) ((c_rot hA hB).comp (c_pre t))
      ha.rapid (fun v w ↦ by simp only [pre_beam, rotate_beam hA hB, mulVec_smul])
    have hp : pre t a = Complex.exp (-4*I*t) • a := funext (ha.chiral t)
    rw [hp, rotate_smul] at he
    exact congrFun he x

theorem phase_circular n t x :
    circular n (phase t x) = Complex.exp (-(charge n : ℂ)*I*t) * circular n x := by
  let z := Complex.exp (-I*t)
  let A : CM 2 := z • 1
  let p : CV 4 := arr4 z z (conj z) (conj z)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have hA : Aᴴ * A = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, one_mul, smul_smul,
      Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow, one_smul]
  have hp i : ‖p i‖ = 1 := by fin_cases i <;> simp [p, hz]
  have lab Z j :
      (fockBasisᴴ *ᵥ label (rotPhase A A Z)) j = p j * (fockBasisᴴ *ᵥ label Z) j := by
    cases j using lrCases with
    | l i =>
      have : p (idxL i) = z := by fin_cases i <;> rfl
      rw [labL, labL, rotPhase, centV, smul_mulVec, one_mulVec, Pi.smul_apply, this]
      rfl
    | rh i =>
      have : p (idxR i) = conj z := by fin_cases i <;> rfl
      rw [labR, labR, rotPhase, centW, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        map_mul, this]
  have pr : ∏ j, p j ^ n j = Complex.exp (-(charge n : ℂ)*I*t) := by
    simp only [p, z, charge, Fin.prod_univ_four, arr4_0, arr4_1, arr4_2, arr4_3,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have he := beam_ext (c_pre t) (c_rot hA hA) (rapid_hn unitary n) (fun v w ↦ by
    rw [pre_beam, rotate_beam hA hA, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec])
  rw [rotate, mp_hn unitary unitary (rot hA hA) hp lab, pr] at he
  exact congrFun he x

end

/-! ## Circular coordinate ladders. The two blocks of creation
coefficients are conjugate, so derivatives cancel in the relevant sums. -/

theorem cols i j : conj (fockBasis j (idxL i)) = fockBasis j (idxR i) := by
  fin_cases i <;> fin_cases j <;> simp [fockBasis, idxL, idxR]

theorem add_ladders (a : GravOsc) (x : V 4) (j k : Fin 4)
    (h : ∀ l, conj (fockBasis l j) = fockBasis l k) :
    create fockBasis k a x + annih fockBasis j a x =
      (fockBasisᴴ *ᵥ fun l ↦ (x l : ℂ)) j * (2 / r) * a x := by
  unfold create annih mulVec dotProduct
  rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [conjTranspose_apply, Complex.star_def, h]
    ring

theorem coordinate i a x :
    create fockBasis (idxR i) a x + annih fockBasis (idxL i) a x =
      asSpin x i * a x := by
  rw [add_ladders a x _ _ (cols i), adjL, div_mul_div_comm, ← sq, r_sq, asSpin_eq]
  ring

theorem conj_coordinate i a x :
    create fockBasis (idxL i) a x + annih fockBasis (idxR i) a x =
      conj (asSpin x i) * a x := by
  rw [add_ladders, adjR, div_mul_div_comm, ← sq, r_sq, asSpin_eq, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  · ring
  · intro l; rw [← cols, starRingEnd_self_apply]

def pos (i : Fin 2) (a : GravOsc) : GravOsc := fun x ↦ asSpin x i * a x
def bar (i : Fin 2) (a : GravOsc) : GravOsc := fun x ↦ conj (asSpin x i) * a x
def prodQ (i j : Fin 2) (a : GravOsc) : GravOsc := bar i (pos j a)

theorem quad_eq i j a :
    quadMul i j a = (2:ℂ)⁻¹ • (prodQ i j a + prodQ j i a) := by
  funext x
  simp only [quadMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, prodQ, bar, pos]
  rw [Complex.re_eq_add_conj, map_mul, starRingEnd_self_apply]
  ring

section
variable [SchAPI]

theorem op_pos i : RapOp (pos i) :=
  ((rapOp_create _ _).op_add (rapOp_annih _ _)).congr
    (fun a _ ↦ funext (coordinate i a))

theorem op_bar i : RapOp (bar i) :=
  ((rapOp_create _ _).op_add (rapOp_annih _ _)).congr
    (fun a _ ↦ funext (conj_coordinate i a))

theorem op_prod i j : RapOp (prodQ i j) :=
  (op_bar i).comp (op_pos j)

theorem op_quad i j : RapOp (quadMul i j) :=
  (((op_prod i j).op_add (op_prod j i)).op_smul _).congr (fun _ _ ↦ (quad_eq ..).symm)

public theorem circulars : CircularTheory where
  unitary_fockBasis := unitary
  label_L := labL
  label_R := labR
  circular_phase := phase_circular
  proj_circular n := proj_phase _ (phase_circular n)
  asSpin_mul_circular i n x := by
    rw [← coordinate, circular, create_hn unitary, annih_hn unitary]
    rfl
  conj_asSpin_mul_circular i n x := by
    rw [← conj_coordinate, circular, create_hn unitary, annih_hn unitary]
    rfl
  rapOp_quadMul := op_quad
  state_quadMul i j a ha :=
    { rapid := (op_quad i j).rapid ha.rapid
      chiral := fun t x ↦ by
        simp only [quadMul, asSpin_phase, Pi.smul_apply, smul_eq_mul, map_mul,
          ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, ha.chiral t x]
        rw [mul_mul_mul_comm (Complex.exp _), ← Complex.exp_add, neg_mul,
          neg_add_cancel, Complex.exp_zero, one_mul, mul_left_comm] }

attribute [local instance] circulars

/-! ## Energy -/

variable {a b : GravOsc}

theorem rapid_circ n : Rapid (circular n) := rapid_hn unitary n

theorem ext (ha : Rapid a) (hb : Rapid b)
    (h : ∀ n, ip2 (circular n) a = ip2 (circular n) b) : a = b := by
  have h' : oscCoeff (hn fockBasis) a = oscCoeff (hn fockBasis) b := funext h
  rw [← synth_coeff_hn unitary ha, h', synth_coeff_hn unitary hb]

omit [SchAPI] in
public theorem energy_number (a) : energy a = (2:ℂ)⁻¹ • number a + a := by
  funext x
  simp only [energy, number, partialD, pairing_pi, Fintype.card_fin, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
  unfold partialD
  ring

public theorem tame_energy : TameOp 2 energy :=
  ((Osc.Proof.tame_number.op_smul _).op_add (tame_id.mono (by decide))).congr
    (fun a _ ↦ (energy_number a).symm)

theorem ip_energy (ha : Rapid a) (hb : Rapid b) :
    ip2 (energy a) b = ip2 a (energy b) := by
  rw [energy_number, energy_number, ((rapOp_number.rapid ha).smul _).ip2_add_left ha hb,
    ha.ip2_add_right ((rapOp_number.rapid hb).smul _) hb,
    ip2_smul_left, ip2_smul_right, map_inv₀, map_ofNat, ip_number ha hb]

theorem energy_circ n :
    energy (circular n) = ((deg n : ℂ)/2 + 1) • circular n := by
  rw [energy_number, circular, number_hn unitary, smul_smul, add_smul, one_smul,
    div_eq_inv_mul]

theorem coeff_proj (ha : Rapid a) n :
    ip2 (circular n) (proj a) = if charge n = 4 then ip2 (circular n) a else 0 := by
  rw [← ip2_proj (rapid_circ _) ha, proj_circular]
  split_ifs
  · rfl
  exact (rapObs_ip2' ha).zero

theorem comm (ha : Rapid a) : energy (proj a) = proj (energy a) := by
  have hp := (state_proj ha).rapid
  have he := tame_energy.rapid ha
  refine ext (tame_energy.rapid hp) (state_proj he).rapid fun n ↦ ?_
  rw [coeff_proj he, ← ip_energy (rapid_circ _) hp, ← ip_energy (rapid_circ _) ha,
    energy_circ, ip2_smul_left, ip2_smul_left, coeff_proj ha]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem sft_D (ha : Rapid a) i :
    SFT (partialD i a) = fun ξ ↦ I * ξ i * SFT a ξ := by
  unfold partialD
  rw [ha.SFT_fderiv]
  simp only [pairing_pi, single_dotProduct, one_mul]

theorem lap (ha : Rapid a) :
    iSFT (fun x ↦ (pairing x x : ℂ) * SFT a x) =
      -∑ i, partialD i (partialD i a) := by
  have hd i := (Osc.Proof.tame_D i).rapid ha
  have h i := (Osc.Proof.tame_D i).rapid (hd i)
  have hs := rapid_sum (s:=Finset.univ) (fun i _ ↦ h i)
  convert hs.neg.iSFT_SFT using 2
  rw [rapOp_SFT.neg hs, rapOp_SFT.sum (fun i _ ↦ h i)]
  funext ξ
  rw [pairing_pi, dotProduct, Complex.ofReal_sum, Finset.sum_mul, Pi.neg_apply,
    Finset.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Complex.ofReal_mul, sft_D (hd i), sft_D ha]
    linear_combination (ξ i : ℂ)^2 * SFT a ξ * Complex.I_sq

public theorem energies : EnergyTheory where
  rapOp_energy := tame_energy.toRapOp
  energy_smul ha c := tame_energy.csmul c ha
  ip2_energy := ip_energy
  spn_energy_est := tame_energy.tame
  energy_eq {a} ha := by
    rw [lap ha]
    funext x
    rw [energy, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, div_eq_inv_mul]
    rfl
  energy_circular := energy_circ
  energy_proj := comm
  state_energy {a} ha := by
    rw [← ha.proj_eq, comm ha.rapid]
    exact state_proj (tame_energy.rapid ha.rapid)
  state_rotate hA hB _ ha := rot_state hA hB ha

/-! ## Identification with graviton modes -/

omit [SchAPI] in
theorem spin_normalize n v (i : Fin (n+1)) :
    spinVec n v i / (Real.sqrt n.factorial : ℂ) =
      (v 0 ^ (n-i.val) / (Real.sqrt (n-i.val).factorial : ℂ)) *
      (v 1 ^ i.val / (Real.sqrt i.val.factorial : ℂ)) := by
  have h : (Spin.bin n i : ℂ) * (Real.sqrt i.val.factorial : ℂ) *
      (Real.sqrt (n-i.val).factorial : ℂ) = (Real.sqrt n.factorial : ℂ) := by
    rw [Spin.bin, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial (by omega)]
  have hn (k : ℕ) : (Real.sqrt k.factorial : ℂ) ≠ 0 := by
    have := Nat.factorial_pos k
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0:ℝ) < k.factorial by positivity)
  rw [div_mul_div_comm, div_eq_div_iff (hn _) (mul_ne_zero (hn _) (hn _)), spinVec, ← h]
  ring

omit [SchAPI] in
theorem monomial (k : GMode) Z :
    k.monomial (labelV Z) (labelW Z) = mono k.occupation (fockBasisᴴ *ᵥ label Z) := by
  rw [GMode.monomial, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
    ← div_mul_div_comm, spin_normalize, ← Complex.conj_ofReal (Real.sqrt k.1.factorial),
    ← map_div₀, spin_normalize, mono, Fin.prod_univ_four, GMode.occupation]
  simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal, ← labL, ← labR, mul_assoc]
  rfl

def Spec (k : GMode) (a : GravOsc) : Prop :=
  Rapid a ∧ ∀ v w, ip2 a (beam v w) = π * k.monomial v w

theorem occ_spec (k : GMode) : Spec k (circular k.occupation) := by
  refine ⟨rapid_circ _, fun v w ↦ ?_⟩
  suffices ∀ Z, ip2 (circular k.occupation) (beam (labelV Z) (labelW Z)) =
      π * k.monomial (labelV Z) (labelW Z) by
    simpa only [centV, centW] using this (center v w)
  intro Z
  rw [amplitude, coh, ip2_smul_right, circular, ip_hn_coherent unitary _ Z,
    monomial, mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add,
    neg_div, add_neg_cancel, Complex.exp_zero, one_mul]

theorem fock_spec (k : GMode) : Spec k k.fock :=
  Classical.epsilon_spec (show ∃ a, Spec k a from ⟨_,occ_spec k⟩)

public theorem focks : GMode.FockTheory where
  fock_ip2_beam k := (fock_spec k).2
  fock_eq k := by
    refine Osc.Proof.osc_ext (fock_spec k).1 (occ_spec k).1 ?_
    rintro ⟨x,ξ⟩
    rw [← coh, coherent_label, ip2_smul_right, ip2_smul_right, (fock_spec k).2, (occ_spec k).2]

attribute [local instance] focks

theorem expand (ha : Rapid a) : GMode.synth (GMode.coeff a) = proj a := by
  have hc := GMode.rapid_coeff ha
  have hs := GMode.state_synth hc
  rw [← hs.proj_eq]
  refine ext (state_proj hs.rapid).rapid (state_proj ha).rapid fun n ↦ ?_
  rw [coeff_proj hs.rapid, coeff_proj ha]
  split_ifs with h
  · obtain ⟨k,rfl⟩ := GMode.exists_occupation h
    rw [← GMode.fock_eq]
    exact congrFun (GMode.coeff_synth hc) k
  · rfl

public theorem expansion : GMode.ExpansionTheory where
  synth_coeff_proj := expand
  synth_coeff ha := (expand ha.rapid).trans ha.proj_eq

end

attribute [local instance] circulars focks expansion

/-! ## Cyclicity

Use the circular ladder twice. Modulo lower degrees, the complex
quadratic raises exactly one left and one right occupancy. But we
only assume access to the real quadratics, symmetric in the two
colors. First, diagonal quadratics suffice when both sides have an
occupied color in common. Then, in general, we lower a left occupancy
of at least two: in raising back, the unwanted transposed term is
already known by the first step.
-/

local notation "L" => idxL
local notation "R" => idxR

abbrev Occ := Fin 4 → ℕ

open Osc.Proof (up_self up_ne down_up up_down deg_up)

variable {n : Occ}

theorem lr i j : L i ≠ R j := by fin_cases i <;> fin_cases j <;> decide

theorem chL i n : charge (up (L i) n) = charge n + 1 := by
  fin_cases i <;> simp [up, idxL, charge] <;> ring

theorem chR i n : charge (up (R i) n) = charge n - 1 := by
  fin_cases i <;> simp [up, idxR, charge] <;> ring

def liftOcc (i j : Fin 2) (n : Occ) := up (R j) (up (L i) n)

theorem ch_lift i j n : charge (liftOcc i j n) = charge n := by rw [liftOcc, chR, chL]; omega

theorem deg_lift i j n : deg (liftOcc i j n) = deg n + 2 := by rw [liftOcc, deg_up, deg_up]

theorem peel {i j} (hi : 0 < n (L i)) (hj : 0 < n (R j)) :
    ∃ m, n = liftOcc i j m := by
  refine ⟨down (L i) (down (R j) n), ?_⟩
  rw [liftOcc, up_down, up_down _ _ hj]
  rwa [Osc.Proof.down_ne _ _ (lr i j)]

def inc (i : Fin 4) (n : Occ) : ℂ := Real.sqrt ((n i : ℝ)+1)
def dec (i : Fin 4) (n : Occ) : ℂ := Real.sqrt (n i)

theorem inc_ne i n : inc i n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

def low (j : Fin 2) (n : Occ) :=
  dec (L j) n • circular (down (L j) n)

def lead (i j : Fin 2) (n : Occ) :=
  inc (L i) n • inc (R j) (up (L i) n) • circular (liftOcc i j n)

theorem quad_diag i a : quadMul i i a = prodQ i i a := by rw [quad_eq]; module

theorem pos_circ [SchAPI] j n :
    pos j (circular n) =
      inc (R j) n • circular (up (R j) n) + low j n :=
  funext (asSpin_mul_circular j n)

theorem split_prod [SchAPI] i j n :
    prodQ i j (circular n) =
      lead i j n + inc (L i) n • low j (up (L i) n) +
      dec (R i) n • pos j (circular (down (R i) n)) := by
  calc
    _ = inc (L i) n • pos j (circular (up (L i) n)) +
        dec (R i) n • pos j (circular (down (R i) n)) := by
          funext x
          simp only [prodQ, bar, pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inc, dec]
          rw [mul_left_comm, conj_asSpin_mul_circular]
          ring
    _ = _ := by rw [pos_circ, smul_add]; rfl

section
variable {M : Submodule ℂ GravOsc} {D : ℕ}
  (ih : ∀ {n}, charge n = 4 → deg n < D → circular n ∈ M)
include ih

theorem low_mem j (hc : charge n = 5) (hd : deg n ≤ D) :
    low j n ∈ M := by
  rw [low]
  rcases Nat.eq_zero_or_pos (n (L j)) with h|h
  · simp [dec, h]
  · rw [← up_down _ _ h, chL] at hc
    rw [← up_down _ _ h, deg_up] at hd
    exact M.smul_mem _ (ih (by omega) (by omega))

variable [SchAPI]

theorem pos_mem j (hc : charge n = 5) (hd : deg n + 1 < D) :
    pos j (circular n) ∈ M := by
  rw [pos_circ]
  exact M.add_mem (M.smul_mem _ (ih (by rw [chR, hc]; decide) (by rwa [deg_up])))
    (low_mem ih j hc (by omega))

theorem prod_iff i j (hc : charge n = 4) (hd : deg n < D) :
    prodQ i j (circular n) ∈ M ↔ circular (liftOcc i j n) ∈ M := by
  rw [split_prod, M.add_mem_iff_left, M.add_mem_iff_left, lead,
    M.smul_mem_iff (inc_ne _ _), M.smul_mem_iff (inc_ne _ _)]
  · exact M.smul_mem _ (low_mem ih _ (by rw [chL, hc]; decide) (by rwa [deg_up]))
  · rcases Nat.eq_zero_or_pos (n (R i)) with h|h
    · simp [dec, h]
    · rw [← up_down _ _ h, chR] at hc
      rw [← up_down _ _ h, deg_up] at hd
      exact M.smul_mem _ (pos_mem ih j (by omega) hd)

variable (q : ∀ i j, ∀ a ∈ M, quadMul i j a ∈ M)
include q

theorem overlap (hc : charge n = 4) (hd : deg n = D)
    {i} (hi : 0 < n (L i)) (hi' : 0 < n (R i)) : circular n ∈ M := by
  obtain ⟨m,rfl⟩ := peel hi hi'
  rw [ch_lift] at hc
  rw [deg_lift] at hd
  rw [← prod_iff ih _ _ hc (by omega), ← quad_diag]
  exact q i i _ (ih hc (by omega))

theorem step (hc : charge n = 4) (hd : deg n = D) (high : 4 < D) :
    circular n ∈ M := by
  obtain ⟨i,hi⟩ : ∃ i, 2 ≤ n (L i) := by
    unfold charge at hc
    by_cases h : 2 ≤ n 0
    · exact ⟨0,h⟩
    · exact ⟨1,show 2 ≤ n 1 by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, 0 < n (R j) := by
    unfold charge at hc
    rw [deg, Fin.sum_univ_four] at hd
    by_cases h : 0 < n 2
    · exact ⟨0,h⟩
    · exact ⟨1,show 0 < n 3 by omega⟩
  obtain ⟨m,rfl⟩ := peel (by omega : 0 < n (L i)) hj
  rw [ch_lift] at hc
  rw [deg_lift] at hd
  have lt : deg m < D := by omega
  have hji : circular (liftOcc j i m) ∈ M := by
    refine overlap ih q (by rwa [ch_lift]) (by rwa [deg_lift]) (i:=i) ?_ ?_
    · rw [liftOcc, up_ne _ _ (lr i j), up_self] at hi
      rw [liftOcc, up_ne _ _ (lr i i), up, Pi.add_apply]
      omega
    · rw [liftOcc, up_self]
      omega
  have h := q i j _ (ih hc lt)
  rw [quad_eq, M.smul_mem_iff (by norm_num),
    M.add_mem_iff_left ((prod_iff ih _ _ hc lt).mpr hji), prod_iff ih _ _ hc lt] at h
  exact h

omit ih in
theorem generate (low : ∀ k : GMode, k.1 = 0 → k.fock ∈ M) (hc : charge n = 4) :
    circular n ∈ M := by
  induction hd : deg n using Nat.strong_induction_on generalizing n with
  | h D ih =>
    by_cases h : 4 < D
    · exact step (fun c d ↦ ih _ d c rfl) q hc hd h
    obtain ⟨k,rfl⟩ := GMode.exists_occupation hc
    rw [GMode.deg_occupation] at hd
    rw [← GMode.fock_eq]
    exact low k (by omega)

end

def g (p : Fin 5) : GMode := ⟨0,p,0⟩

theorem cyclic [SchAPI] (P : GravOsc → Prop)
    (ground : ∀ k : GMode, k.1 = 0 → P k.fock)
    (add : ∀ {a b}, State a → State b → P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) {a}, State a → P a → P (c • a))
    (quad : ∀ i j {a}, State a → P a → P (quadMul i j a))
    (k : GMode) : P k.fock := by
  have z := smul 0 (g 0).state_fock (ground _ rfl)
  rw [zero_smul] at z
  let M : Submodule ℂ GravOsc :=
    { carrier := {a | State a ∧ P a}
      add_mem' := fun ha hb ↦ ⟨ha.1.add hb.1, add ha.1 hb.1 ha.2 hb.2⟩
      zero_mem' := ⟨.zero,z⟩
      smul_mem' := fun c _ ha ↦ ⟨ha.1.csmul _, smul c ha.1 ha.2⟩ }
  suffices k.fock ∈ M from this.2
  rw [GMode.fock_eq]
  exact generate (fun i j _ ha ↦ ⟨state_quadMul i j ha.1, quad i j ha.1 ha.2⟩)
    (fun l h ↦ ⟨l.state_fock, ground l h⟩) k.charge_occupation

/-! ## Ground level and sesquilinear uniqueness

In the ground level the conjugate-coordinate multipliers are pure
creation. Hence the compressed quadratics are computed by a single
inner product. One is diagonal simple; another couples all neighbours.
-/

theorem quad_ip i j a b :
    ip2 (quadMul i j a) b = ip2 a (quadMul i j b) := by
  unfold ip2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [quadMul, map_mul, Complex.conj_ofReal]
  ring

theorem prod_ip i j a b :
    ip2 a (prodQ i j b) = ip2 (bar j a) (bar i b) := by
  unfold ip2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [prodQ, bar, pos, map_mul, starRingEnd_self_apply]
  ring

def gn (p : Fin 5) := (g p).occupation

theorem as_ground {k : GMode} (h : k.1 = 0) : ∃ p, k = g p := by
  obtain ⟨n,i,j⟩ := k
  change n = 0 at h
  subst n
  obtain rfl : j = 0 := Fin.ext (by omega)
  exact ⟨i,rfl⟩

variable [SchAPI]

theorem bar_ground i p :
    bar i (g p).fock = inc (L i) (gn p) • circular (up (L i) (gn p)) := by
  have e : (g p).occupation (R i) = 0 := by fin_cases i <;> rfl
  rw [GMode.fock_eq]
  funext x
  rw [bar, conj_asSpin_mul_circular, e, Nat.cast_zero, Real.sqrt_zero,
    Complex.ofReal_zero, zero_mul, add_zero]
  rfl

theorem prod_ground i j p q :
    ip2 (g p).fock (prodQ i j (g q).fock) =
      if up (L j) (gn p) = up (L i) (gn q) then inc (L j) (gn p) * inc (L i) (gn q) else 0 := by
  rw [prod_ip, bar_ground, bar_ground, ip2_smul_left, ip2_smul_right, circular, circular,
    ip_hn unitary, inc, Complex.conj_ofReal]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero, mul_zero]

theorem diag_ground p q :
    ip2 (g p).fock (quadMul 1 1 (g q).fock) = if p = q then (p.val : ℂ)+1 else 0 := by
  rw [quad_diag, prod_ground]
  split_ifs with h he he
  · cases he
    rw [inc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    rfl
  · have hh := congrFun h (L 1)
    rw [up_self, up_self] at hh
    exact (he (Fin.ext (Nat.add_right_cancel hh))).elim
  · cases he; contradiction
  · rfl

theorem neighbor (p q : Fin 5) (h : p.val + 1 = q.val) :
    ip2 (g p).fock (quadMul 0 1 (g q).fock) ≠ 0 := by
  have he : up (L 1) (gn p) = up (L 0) (gn q) := by
    funext j
    fin_cases j <;> simp [up, gn, g, GMode.occupation, idxL] <;> omega
  have h' : up (L 0) (gn p) ≠ up (L 1) (gn q) := by
    intro e
    have t := congrFun e (L 1)
    rw [up_self, up_ne _ _ (by decide)] at t
    change p.val = q.val + 1 at t
    omega
  have hq i j := (op_prod i j).rapid (g q).rapid_fock
  rw [quad_eq, ip2_smul_right, (g p).rapid_fock.ip2_add_right (hq ..) (hq ..),
    prod_ground, prod_ground, ite_eq_left he, ite_eq_right h', add_zero]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (inc_ne _ _) (inc_ne _ _))

structure Compatible (B : GravOsc → GravOsc → ℂ) : Prop where
  left : ∀ {b}, State b → RapObs (fun a ↦ B a b)
  right : ∀ {a}, State a → RapObs (B a)
  smul_left : ∀ (c : ℂ) {a b}, State a → State b → B (c • a) b = conj c * B a b
  smul_right : ∀ (c : ℂ) {a b}, State a → State b → B a (c • b) = c * B a b
  orth : ∀ k l : GMode, k.freq ≠ l.freq → B k.fock l.fock = 0
  quad : ∀ i j {a b}, State a → State b → B (quadMul i j a) b = B a (quadMul i j b)

namespace Compatible

variable {B : GravOsc → GravOsc → ℂ} (h : Compatible B)
include h

/-- Expand one argument when the other is ground and at most one term
on that level contributes. Both orderings at once. -/
theorem isolate {a} (ha : State a) p q
    (sparse : ∀ j, j ≠ p → ip2 (g j).fock a = 0 ∨
      B (g j).fock (g q).fock = 0 ∧ B (g q).fock (g j).fock = 0) :
    B a (g q).fock = conj (ip2 (g p).fock a) * B (g p).fock (g q).fock ∧
    B (g q).fock a = ip2 (g p).fock a * B (g q).fock (g p).fock := by
  have z (k : GMode) (hk : k ≠ g p) :
      ip2 k.fock a = 0 ∨ B k.fock (g q).fock = 0 ∧ B (g q).fock k.fock = 0 := by
    by_cases hk' : k.1 = 0
    · obtain ⟨j,rfl⟩ := as_ground hk'
      exact sparse j (fun e ↦ hk (congrArg g e))
    have hf : k.freq ≠ (g q).freq := by simp [GMode.freq, g, hk']
    exact Or.inr ⟨h.orth _ _ hf, h.orth _ _ hf.symm⟩
  have hq := (g q).state_fock
  constructor
  · rw [← (GMode.hasSum_fock ha (h.left hq)).tsum_eq, tsum_eq_single (g p)]
    · exact h.smul_left _ (g p).state_fock hq
    · intro k hk
      rw [h.smul_left _ k.state_fock hq, GMode.coeff_apply]
      rcases z k hk with e|⟨e,_⟩ <;> simp [e]
  · rw [← (GMode.hasSum_fock ha (h.right hq)).tsum_eq, tsum_eq_single (g p)]
    · exact h.smul_right _ hq (g p).state_fock
    · intro k hk
      rw [h.smul_right _ hq k.state_fock, GMode.coeff_apply]
      rcases z k hk with e|⟨_,e⟩ <;> simp [e]

theorem diagonal {p q} (ne : p ≠ q) : B (g p).fock (g q).fock = 0 := by
  have ht p q := h.isolate (state_quadMul 1 1 (g p).state_fock) p q
    (fun j hj ↦ .inl (by rw [diag_ground, ite_eq_right hj]))
  have e := h.quad 1 1 (g p).state_fock (g q).state_fock
  rw [(ht p q).1, (ht q p).2, diag_ground, diag_ground, ite_eq_left rfl, ite_eq_left rfl,
    map_add, map_natCast, map_one] at e
  by_contra hh
  exact ne (Fin.ext (by exact_mod_cast add_right_cancel (mul_right_cancel₀ hh e)))

theorem test {a} (ha : State a) p :
    B a (g p).fock = ip2 a (g p).fock * B (g p).fock (g p).fock ∧
    B (g p).fock a = ip2 (g p).fock a * B (g p).fock (g p).fock := by
  rw [← ip2_conj (g p).fock a]
  exact h.isolate ha p p (fun _ hj ↦ .inr ⟨h.diagonal hj,h.diagonal hj.symm⟩)

theorem constant p :
    B (g p).fock (g p).fock = B (g 0).fock (g 0).fock := by
  have step (p q : Fin 5) (hp : p.val + 1 = q.val) :
      B (g q).fock (g q).fock = B (g p).fock (g p).fock := by
    have e := h.quad 0 1 (g p).state_fock (g q).state_fock
    rw [(h.test (state_quadMul 0 1 (g p).state_fock) q).1,
      (h.test (state_quadMul 0 1 (g q).state_fock) p).2, quad_ip] at e
    exact mul_left_cancel₀ (neighbor p q hp) e
  induction p using Fin.induction with
  | zero => rfl
  | succ p ih => exact (step _ _ rfl).trans ih

theorem unique : ∃ c : ℂ, ∀ ⦃a b⦄, State a → State b → B a b = c * ip2 a b := by
  let c := B (g 0).fock (g 0).fock
  let P a := ∀ b, State b → B a b = c * ip2 a b
  have scale (z : ℂ) {a} (ha : State a) (pa : P a) : P (z • a) := by
    intro b hb
    rw [h.smul_left _ ha hb, pa b hb, ip2_smul_left, mul_left_comm]
  have all : ∀ k : GMode, P k.fock := by
    refine Proof.cyclic P ?_ ?_ scale ?_
    · intro k hk b hb
      obtain ⟨p,rfl⟩ := as_ground hk
      rw [(h.test hb p).2, h.constant p, mul_comm]
    · intro x y hx hy px py b hb
      rw [(h.left hb).add hx.rapid hy.rapid, px b hb, py b hb,
        hx.rapid.ip2_add_left hy.rapid hb.rapid, mul_add]
    · intro i j a ha pa b hb
      rw [h.quad i j ha hb, pa _ (state_quadMul i j hb), quad_ip]
  refine ⟨c, fun a b ha hb ↦ ?_⟩
  rw [← (GMode.hasSum_fock ha (h.left hb)).tsum_eq,
    ← (GMode.hasSum_fock ha (rapObs_ip2' hb.rapid)).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun k ↦ scale _ k.state_fock (all k) b hb

end Compatible

public theorem cyclicity : CyclicTheory where
  cyclic := cyclic
  sesqui_unique _ l t hl ht o q := Compatible.unique ⟨l,t,hl,ht,o,q⟩

end Grav.Proof
end

public theorem osc_provider [SchAPI] : OscAPI where
  toLadderTheory := Osc.Proof.ladders
  toHermiteTheory := Osc.Proof.hermite
  toBoundsTheory := Osc.Proof.bounds
  toCompletenessTheory := Osc.Proof.complete
  toBeamTheory := Grav.Proof.beams
  toCircularTheory := Grav.Proof.circulars
  toEnergyTheory := Grav.Proof.energies
  toFockTheory := Grav.Proof.focks
  toExpansionTheory := Grav.Proof.expansion
  toCyclicTheory := Grav.Proof.cyclicity

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.osc_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
