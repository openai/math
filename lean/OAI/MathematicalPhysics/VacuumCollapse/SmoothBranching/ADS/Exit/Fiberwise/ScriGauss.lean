module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise.ScriCylinder

/-!
# Frame and news on the calibration cylinder

We use the compact Bondi clock and compute fiberwise (modulo
flat errors). Inputs to this part are:

* curve relations: also radial degree of the calibration fields;
* scale tractor parallelism;
* curvature algebra at scri;
* angular metric normalization on the early cut.

The algebra here detects the *round* geometry. In differentiating
angular fields we use three Cartesian parameters, not two coordinates.
A trick in checking Gauss is to artificially add one Euclidean slot,
the radial derivative of radius (see `T`, `H` and `gauss`).

References: compact calibration, ADd / ADS exit. News identification
uses curvature in the tractor convention of Cartan.Frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra ZoomCalc
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix

-- Keep characteristic zero explicitly for the residue field; avoid
-- costly repeated (failed) CharZero searches on the function ring.

local instance [Zoom] : CharZero K := by infer_instance
attribute [-instance] FloorSemiring.instCharZero RCLike.charZero_rclike
  IsStrictOrderedRing.toCharZero

/-! ### A few calculation rules -/

scoped macro "wick" : tactic => `(tactic| exact (by
  simp (maxDischargeDepth := 15) +decide only [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise.fiber_live]))

section Calculus

variable [Zoom] [Arena] [Link]

theorem diff_ip (m : Fin 4) {v w : Vec 6} {a : R} (h : ip v w = a)
    (hv : LV 2 v := by wick) (hw : LV 2 w := by wick) :
    ip (D m v) w + ip v (D m w) = d m a := by
  rw [← h, d_ip _ hv hw]

theorem diff_norm (m : Fin 4) {v : Vec 6} {a : R} (h : ip v v = a)
    (ha : d m a = 0 := by simp) (hv : LV 2 v := by wick) : ip (D m v) v = 0 := by
  apply two_cancel
  rw [two_mul, mul_zero]
  simpa only [ip_comm v (D m v), ha] using diff_ip m h hv hv

end Calculus

/-! ### Inputs and fields -/

variable [Zoom] [Arena] [Cylinder] [Link]

class Stage where
  I : Vec 6
  V₀ : Vec 6
  ξ : Vec 6
  w : Vec 6
  liveI : LV 7 I
  liveV : LV 7 V₀
  liveξ : LV 7 ξ
  livew : LV 7 w
  xi : ξ = I + s • V₀
  di (m : Fin 4) : D m I = 0
  dxi : D 0 ξ = V₀
  vv : ip V₀ V₀ = 0
  vx : ip V₀ ξ = 0
  xx : ip ξ ξ = 0
  wi : ip w I = 1
  kill (m n : Fin 4) : Ωform m n *ᵥ ξ = 0
  lower (m n : Fin 4) (u : Vec 6) : ip u ξ = 0 →
    ∃ a : R, Ωform m n *ᵥ u = a • ξ
  radial : ∑ i : Fin 3, x i • D i.succ V₀ = 0
  early (i j : Fin 3) (c : Spot) :
    ip (r • D i.succ V₀) (r • D j.succ V₀) (start c) = proj i j (start c)

namespace Dawn

open Stage
variable [Stage]

def E (i : Fin 3) := D i.succ V₀
def e (i : Fin 3) := r • E i
def T (i : Fin 3) := e i + θ i • V₀
def H (i j : Fin 3) := D i.succ (T j)
def J (i j : Fin 3) := r • H i j - proj i j • V₀

def N : Vec 6 := (-(2⁻¹ : R)) • ∑ i, J i i

def z := w - ip w V₀ • (N - V₀) - ip w N • V₀ - ∑ i, ip w (e i) • e i
def L := z - (2⁻¹ * ip z z) • I
def TF (i j : Fin 3) := J i j + proj i j • N
def P (i j : Fin 3) := ip N (TF i j)
def Q (i j : Fin 3) := ip L (TF i j)

variable (i j k : Fin 3) {n : ℕ}

@[fiber_live] theorem live_I (h : n ≤ 7) : LV n I := liveI.mono h
@[fiber_live] theorem live_V (h : n ≤ 7) : LV n V₀ := liveV.mono h
@[fiber_live] theorem live_w (h : n ≤ 7) : LV n w := livew.mono h
@[fiber_live] theorem live_ξ (h : n ≤ 7) : LV n ξ := liveξ.mono h

@[fiber_live] theorem live_E (h : n ≤ 6) : LV n (E i) := by
  suffices LV 6 (E i) from this.mono h
  unfold E
  wick

@[fiber_live] theorem live_e (h : n ≤ 6) : LV n (e i) := by
  suffices LV 6 (e i) from this.mono h
  unfold e
  wick

@[fiber_live] theorem live_T (h : n ≤ 6) : LV n (T i) := by
  suffices LV 6 (T i) from this.mono h
  unfold T
  wick

@[fiber_live] theorem live_H (h : n ≤ 5) : LV n (H i j) := by
  suffices LV 5 (H i j) from this.mono h
  unfold H
  wick

@[fiber_live] theorem live_J (h : n ≤ 5) : LV n (J i j) := by
  suffices LV 5 (J i j) from this.mono h
  unfold J
  wick

@[fiber_live] theorem live_N (h : n ≤ 5) : LV n N := by
  suffices LV 5 N from this.mono h
  unfold N
  wick

@[fiber_live] theorem live_z (h : n ≤ 5) : LV n z := by
  suffices LV 5 z from this.mono h
  unfold z
  wick

@[fiber_live] theorem live_L (h : n ≤ 5) : LV n L := by
  suffices LV 5 L from this.mono h
  unfold L
  wick

@[fiber_live] theorem live_TF (h : n ≤ 5) : LV n (TF i j) := by
  suffices LV 5 (TF i j) from this.mono h
  unfold TF
  wick

@[fiber_live] theorem live_P (h : n ≤ 5) : Live n (P i j) := by
  suffices Live 5 (P i j) from this.mono h
  unfold P
  wick

@[fiber_live] theorem live_Q (h : n ≤ 5) : Live n (Q i j) := by
  suffices Live 5 (Q i j) from this.mono h
  unfold Q
  wick

/-! ### Generator equations -/

attribute [local simp] Stage.di Stage.vv Stage.vx Stage.xx Stage.wi Stage.kill

theorem Isplit : I = ξ - s • V₀ := by rw [xi]; abel

theorem dV : D 0 V₀ = 0 := by
  refine s_cancel_vec (by wick) .zero ?_
  have h := dxi
  rw [xi, map_add, di, zero_add, D_smul, d0_s, one_smul] at h
  · rw [smul_zero]
    exact add_eq_left.mp h
  all_goals wick

theorem dξ : D i.succ ξ = s • E i := by
  rw [E, xi, map_add, di, D_smul, di_s, zero_smul, zero_add, zero_add]
  all_goals wick

@[simp] theorem vI : ip V₀ I = 0 := by simp [Isplit]

@[simp] theorem Iv : ip I V₀ = 0 := by rw [ip_comm, vI]

@[simp] theorem II : ip I I = 0 := by simp [Isplit, ip_comm ξ V₀]

@[simp] theorem EI : ip (E i) I = 0 := by simpa [E] using diff_ip i.succ vI

@[simp] theorem E_v : ip (E i) V₀ = 0 := diff_norm _ vv

@[simp] theorem Ex : ip (E i) ξ = 0 := by simp [xi]

theorem curvV (a b : Fin 4) : Ωform a b *ᵥ V₀ = 0 := by
  refine s_cancel_vec (by wick) .zero ?_
  have h := D_comm a b (x := I) (by wick)
  rw [di, di, map_zero, map_zero, sub_zero, Isplit, Matrix.mulVec_sub,
    Matrix.mulVec_smul, kill] at h
  simpa using h.symm

theorem dE : D 0 (E i) = 0 := by
  have h := D_comm 0 i.succ (x := V₀) (by wick)
  simpa only [E, dV, map_zero, sub_zero, curvV] using h

theorem de : D 0 (e i) = 0 := by
  rw [e, D_smul, d0_r, zero_smul, dE, smul_zero, add_zero]
  all_goals wick

@[simp] theorem ee : ip (e i) (e j) = proj i j := by
  let a := ip (e i) (e j) - proj i j
  have ha : Live 2 a := by unfold a; wick
  have hd : d 0 a = 0 := by
    unfold a
    rw [map_sub, d_ip, de, de, ip_zero_left, ip_zero_right,
      d0_proj, add_zero, sub_zero]
    all_goals wick
  apply sub_eq_zero.mp
  have he (c : Spot) : a (start c) = 0 := sub_eq_zero.mpr (early i j c)
  exact funext fun c => (ha.propagate hd c).trans (he c)

theorem e_radial : ∑ i, θ i • e i = 0 := by
  simpa only [e, E, ← mul_smul, mul_comm (θ _), r_θ] using radial

@[simp] theorem ev_zero : ip (e i) V₀ = 0 := by simp [e]
@[simp] theorem eI : ip (e i) I = 0 := by simp [e]
@[simp] theorem ve : ip V₀ (e i) = 0 := by rw [ip_comm, ev_zero]

theorem proj_e : ∑ j, proj i j • e j = e i := by rw [proj_sum_smul, e_radial]; simp

/-! ### The Gauss exchange -/

theorem T_eq : T i = D i.succ (r • V₀) := by
  rw [T, D_smul, di_r, add_comm]
  · rfl
  all_goals wick

theorem sum_T : ∑ i, x i • T i = r • V₀ := by
  simp only [← r_θ, mul_smul, ← Finset.smul_sum]
  congr 1
  simp only [T, smul_add, ← mul_smul, Finset.sum_add_distrib, e_radial, zero_add,
    ← Finset.sum_smul, sum_θ, one_smul]

theorem H_radial : ∑ j, x j • H i j = 0 := by
  have eq := congrArg (D i.succ) sum_T
  rw [← T_eq, map_sum] at eq
  simpa [D_smul _ (live_x _) (live_T _ (by decide)), δ,
    Finset.sum_add_distrib, H] using eq

@[simp] theorem TI : ip (T i) I = 0 := by simp [T]
@[simp] theorem Tv : ip (T i) V₀ = 0 := by simp [T]
@[simp] theorem Tx_zero : ip (T i) ξ = 0 := by simp [xi]

theorem H_symm : H i j = H j i := by
  rw [H, H, T_eq, T_eq, ← sub_eq_zero, D_comm, Matrix.mulVec_smul, curvV, smul_zero]
  wick

theorem TT_eq : ip (T i) (T j) + θ i * θ j = δ i j := by simp [T, proj]

theorem normal_H : ip (H i j) (T k) + d i.succ (θ j) * θ k = 0 := by
  let B := fun i j k => ip (H i j) (T k) + d i.succ (θ j) * θ k
  have sym i j k : B i j k = B j i k := by
    unfold B
    rw [H_symm, di_θ, di_θ, proj_symm]
  have anti i j k : B i j k = -(B i k j) := by
    have eq := congrArg (d i.succ) (TT_eq j k)
    rw [map_add, d_ip, d_mul, ip_comm (T j), d_δ] at eq
    · unfold B H
      linear_combination eq
    all_goals wick
  change B i j k = 0
  apply two_cancel
  linear_combination sym i j k + anti j i k - sym j k i - anti k j i + sym k i j + anti i k j

variable (l : Fin 3)

theorem dhH_symm : ip (D k.succ (H i j)) (T l) = ip (D i.succ (H k j)) (T l) := by
  obtain ⟨a,ha⟩ := lower k.succ i.succ (T j) (Tx_zero _)
  rw [← sub_eq_zero, ← ip_sub_left, H, H, D_comm, ha, ip_smul_left, ip_comm, Tx_zero, mul_zero]
  wick

theorem gauss :
    ip (H i j) (H k l) + d i.succ (θ j) * d k.succ (θ l) =
      ip (H k j) (H i l) + d k.succ (θ j) * d i.succ (θ l) := by
  have step p q :
      ip (D p.succ (H q j)) (T l) + ip (H q j) (H p l) +
        (d p.succ (d q.succ (θ j)) * θ l + d q.succ (θ j) * d p.succ (θ l)) = 0 := by
    have eq := congrArg (d p.succ) (normal_H q j l)
    rw [map_add, d_ip, d_mul, map_zero] at eq
    · exact eq
    all_goals wick
  have a := step k i
  rw [dhH_symm, d_comm _ _ (live_θ _)] at a
  linear_combination a - step i k

/-! ### Completing the frame -/

theorem J_symm : J i j = J j i := by rw [J, J, H_symm, proj_symm]

theorem J_radial : ∑ i, θ i • J i j = 0 := by
  simp only [J, smul_sub, ← mul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
    fun i => mul_comm (θ i) r, r_θ]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [H_symm]
  simp only [H_radial, fun i => proj_symm i j, θ_proj, zero_smul, sub_zero]

@[simp] theorem JI : ip (J i j) I = 0 := by
  have h : ip (H i j) I = 0 := by simpa [H] using diff_ip i.succ (TI j)
  simp [J,h]

@[simp] theorem Jv : ip (J i j) V₀ = -proj i j := by
  have h : ip (H i j) V₀ + ip (T j) (E i) = 0 := diff_ip i.succ (Tv j) |>.trans (map_zero _)
  rw [J, ip_sub_left, ip_smul_left, ip_smul_left, vv, mul_zero, sub_zero,
    eq_neg_of_add_eq_zero_left h, mul_neg, ← ip_smul_right]
  change -ip (T j) (e i) = _
  simp [T, proj_symm j i]

@[simp] theorem Je : ip (J i j) (e k) = 0 := by
  have hh : ip (J i j) (T k) = -(proj i j * θ k) := by
    rw [J, ip_sub_left, ip_smul_left, ip_smul_left, ip_comm V₀, Tv, mul_zero, sub_zero,
      eq_neg_of_add_eq_zero_left (normal_H i j k), mul_neg, ← mul_assoc, di_θ, r_inv_cancel]
  rw [T, ip_add_right, ip_smul_right, Jv] at hh
  linear_combination hh

@[simp] theorem NI : ip N I = 0 := by simp [N]
@[simp] theorem Ne_zero : ip N (e i) = 0 := by simp [N]

@[simp] theorem Nv : ip N V₀ = 1 := by
  simp [N, proj_trace]
  rw [mul_comm, two_half]

@[simp] theorem IN : ip I N = 0 := by rw [ip_comm, NI]
@[simp] theorem eN : ip (e i) N = 0 := by rw [ip_comm, Ne_zero]
@[simp] theorem vN : ip V₀ N = 1 := by rw [ip_comm, Nv]

@[simp] theorem zI : ip z I = 1 := by simp [z]
@[simp] theorem zv : ip z V₀ = 0 := by simp [z]

@[simp] theorem ze : ip z (e i) = 0 := by
  have h := congrArg (ip w) (proj_e i)
  simp only [ip_sum_right, ip_smul_right] at h
  rw [z]
  simp [fun j => proj_symm j i, fun j => mul_comm (ip w (e j)), h]

@[simp] theorem Ie : ip I (e i) = 0 := by rw [ip_comm, eI]
@[simp] theorem LI : ip L I = 1 := by simp [L]
@[simp] theorem Lv : ip L V₀ = 0 := by simp [L]
@[simp] theorem Le_zero : ip L (e i) = 0 := by simp [L]
@[simp] theorem IL : ip I L = 1 := by rw [ip_comm, LI]
@[simp] theorem vL : ip V₀ L = 0 := by rw [ip_comm, Lv]
@[simp] theorem eL : ip (e i) L = 0 := by rw [ip_comm, Le_zero]
@[simp] theorem LL : ip L L = 0 := by
  simp [L, ip_comm I z]
  linear_combination -ip z z * two_half

theorem basis : Separates θ I V₀ L N e :=
  ⟨II,Iv,IL,IN,vv,vL,vN,LL,eI,ev_zero,eL,eN,ee⟩

/-! ### Splitting the trace-free part -/

theorem TF_symm : TF i j = TF j i := by rw [TF, TF, J_symm, proj_symm]

theorem TF_radial : ∑ i, θ i • TF i j = 0 := by
  simp only [TF, smul_add, ← mul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    J_radial, fun i => proj_symm i j, θ_proj, zero_smul, add_zero]

theorem TF_trace : ∑ i, TF i i = 0 := by
  simp only [TF, Finset.sum_add_distrib, ← Finset.sum_smul, proj_trace]
  rw [N, ← mul_smul, mul_neg, two_half, neg_smul, one_smul, add_neg_cancel]

theorem TF_tt (u : Vec 6) : TT (fun i j => ip u (TF i j)) :=
  ⟨fun _ _ => by rw [TF_symm],
    by simpa using congrArg (ip u) TF_trace,
    fun j => by simpa using congrArg (ip u) (TF_radial j)⟩

theorem P_tt : TT P := TF_tt _
theorem Q_tt : TT Q := TF_tt _

@[simp] theorem TFI : ip (TF i j) I = 0 := by simp [TF]
@[simp] theorem TFv : ip (TF i j) V₀ = 0 := by simp [TF]
@[simp] theorem TFe : ip (TF i j) (e k) = 0 := by simp [TF]

theorem TF_split : TF i j = P i j • V₀ + Q i j • I := by
  apply basis.sep
  · simp
  · simp
  · simp [Q, ip_comm L]
  · simp [P, ip_comm N]
  · simp

theorem H_split : r • H i j =
    proj i j • (V₀ - N) + (P i j • V₀ + Q i j • I) := by
  rw [← TF_split, TF, J, smul_sub]
  abel

theorem gauss_form :
    r * (r * (ip (H i j) (H k l) + d i.succ (θ j) * d k.succ (θ l))) =
      ((ip N N - 1) * proj i j - P i j) * proj k l - proj i j * P k l := by
  rw [mul_add, mul_add, ← ip_smul_right, ← ip_smul_left, di_θ, di_θ,
    H_split, H_split]
  have scale (u v : R) : r * (r * ((r⁻¹ * u) * (r⁻¹ * v))) = u * v := by
    rw [← mul_assoc r (r⁻¹ * u), r_inv_cancel, mul_left_comm, r_inv_cancel]
  rw [scale]
  simp
  ring

@[simp] theorem NN : ip N N = 1 := by
  apply sub_eq_zero.mp
  apply P_tt.scalar
  intro i j k l
  rw [← gauss_form, ← gauss_form, gauss]

@[simp] theorem LN : ip L N = 0 := by simp [L, z]

@[simp] theorem NL : ip N L = 0 := by rw [ip_comm, LN]
@[simp] theorem xL : ip ξ L = 1 := by simp [xi]
@[simp] theorem xN : ip ξ N = s := by simp [xi]

/-! ### Frame transport and news -/

theorem along_x (m n : Fin 4) {u : Vec 6} (hu : ip u ξ = 0) :
    Ωform m n *ᵥ u = ip (Ωform m n *ᵥ u) L • ξ := by
  obtain ⟨a,ha⟩ := lower m n u hu
  rw [ha, ip_smul_left, xL, mul_one]

theorem dT : D 0 (T i) = 0 := by
  rw [T, map_add, de, D_smul, d0_θ, dV, zero_smul, smul_zero, zero_add, zero_add]
  all_goals wick

theorem dH : D 0 (H i j) = Ωform 0 i.succ *ᵥ T j := by
  rw [H, ← D_comm, dT, map_zero, sub_zero]
  wick

theorem dJ : D 0 (J i j) = r • (Ωform 0 i.succ *ᵥ T j) := by
  rw [J, map_sub, D_smul, D_smul, d0_r, d0_proj, dV, zero_smul,
    zero_smul, smul_zero, add_zero, sub_zero, zero_add, dH]
  all_goals wick

theorem dJ_along : D 0 (J i j) = ip (D 0 (J i j)) L • ξ := by
  rw [dJ, ip_smul_left, mul_smul, ← along_x _ _ (Tx_zero j)]

theorem dN : D 0 N = 0 := by
  have along : D 0 N = ip (D 0 N) L • ξ := by
    rw [N, D_smul, map_neg, d_half, neg_zero, zero_smul, zero_add, map_sum,
      ip_smul_left, mul_smul, ip_sum_left, Finset.sum_smul]
    · simp only [← dJ_along]
    all_goals wick
  have hz : ip (D 0 N) L = 0 := by
    refine s_cancel (by wick) Live.zero ?_
    rw [mul_zero, mul_comm]
    calc
      _ = ip (ip (D 0 N) L • ξ) N := by rw [ip_smul_left, xN]
      _ = 0 := by rw [← along]; exact diff_norm _ NN
  rw [along, hz, zero_smul]

theorem dL : D 0 L = 0 := by
  apply basis.sep
  · simpa using diff_ip 0 LI
  · simpa [dV] using diff_ip 0 Lv
  · simp only [diff_norm 0 LL, ip_zero_left]
  · simpa [dN] using diff_ip 0 LN
  · intro i
    simpa [de] using diff_ip 0 (Le_zero i)

theorem dJ_split :
    D 0 (J i j) = d 0 (P i j) • V₀ + d 0 (Q i j) • I := by
  have eq := congrArg (D 0) (TF_split i j)
  rw [TF, map_add, map_add, D_smul, D_smul, D_smul] at eq
  · simpa [dV, dN] using eq
  all_goals wick

theorem dJ_flux : D 0 (J i j) = d 0 (Q i j) • ξ := by
  rw [dJ_along, dJ_split]
  simp

theorem curvature :
    r^2 • (Ωform 0 i.succ *ᵥ E j) = d 0 (Q i j) • ξ := by
  rw [← dJ_flux, dJ, T, e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    curvV, smul_zero, add_zero, ← mul_smul, sq]

theorem news : d 0 (P i j) = s * d 0 (Q i j) := by
  have eq := congrArg (fun u => ip u N) ((dJ_split i j).symm.trans (dJ_flux i j))
  simpa [mul_comm s] using eq

/-! ### Angular equations -/

@[simp] theorem HN : ip (H i j) N = r⁻¹ * P i j := by
  apply r_cancel
  rw [← ip_smul_left, H_split]
  simp

@[simp] theorem HL : ip (H i j) L = r⁻¹ * Q i j := by
  apply r_cancel
  rw [← ip_smul_left, H_split]
  simp

@[simp] theorem NDv : ip (D i.succ N) V₀ = 0 := by
  have a := diff_ip i.succ Nv
  have b : ip N (D i.succ V₀) = 0 := by
    apply r_cancel; rw [mul_zero, ← ip_smul_right]; exact Ne_zero i
  rwa [b, add_zero, d_one] at a

@[simp] theorem LDv : ip (D i.succ L) V₀ = 0 := by
  have a := diff_ip i.succ Lv
  have b : ip L (D i.succ V₀) = 0 := by
    apply r_cancel; rw [mul_zero, ← ip_smul_right]; exact Le_zero i
  rwa [b, add_zero, map_zero] at a

@[simp] theorem NDI : ip (D i.succ N) I = 0 := by simpa using diff_ip i.succ NI
@[simp] theorem LDI : ip (D i.succ L) I = 0 := by simpa using diff_ip i.succ LI

@[simp] theorem NDN : ip (D i.succ N) N = 0 := diff_norm _ NN
@[simp] theorem LDL : ip (D i.succ L) L = 0 := diff_norm _ LL

def ζ (i : Fin 3) := ip (D i.succ L) N

theorem NDL : ip (D i.succ N) L = -ζ i := by
  have h := diff_ip i.succ NL
  rw [ip_comm N, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem NDe : ip (D i.succ N) (e j) = r⁻¹ * (proj i j - P i j) := by
  have t : ip N (T j) = θ j := by simp [T]
  have h : ip (D i.succ N) (T j) + ip N (H i j) = _ := diff_ip i.succ t
  rw [ip_comm N, HN, di_θ, T, ip_add_right, ip_smul_right, NDv] at h
  linear_combination h

theorem LDe : ip (D i.succ L) (e j) = -(r⁻¹ * Q i j) := by
  have t : ip L (T j) = 0 := by simp [T]
  have h : ip (D i.succ L) (T j) + ip L (H i j) = _ := diff_ip i.succ t
  rw [ip_comm L, HL, map_zero, T, ip_add_right, ip_smul_right, LDv] at h
  linear_combination h

theorem E_eq : E i = r⁻¹ • e i := by rw [e, ← mul_smul, inv_r, one_smul]

omit [Cylinder] [Link] [Stage] in
theorem project_right {a : Fin 3 → Fin 3 → R} (h : TT a) :
    ∑ k, a i k * proj k j = a i j := by
  rw [h.symm i j, ← h.project]
  exact Finset.sum_congr rfl (fun _ _ => by rw [mul_comm, proj_symm, h.symm])

theorem angular_N :
    D i.succ N = (∑ j, (proj i j - P i j) • E j) - ζ i • I := by
  simp_rw [E_eq]
  apply basis.sep
  · simp
  · simp
  · simp [NDL]
  · simp
  intro j
  rw [NDe]
  simp only [ip_sub_left, ip_sum_left, ip_smul_left, Ie, mul_zero, sub_zero, ee]
  simp only [fun k => mul_left_comm (proj i k - P i k) r⁻¹, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, project_right _ _ P_tt]
  simp only [fun k => proj_symm k j, proj_proj]

theorem angular_L :
    D i.succ L = ζ i • V₀ - ∑ j, Q i j • E j := by
  simp_rw [E_eq]
  apply basis.sep
  · simp
  · simp
  · simp
  · simp [ζ]
  intro j
  rw [LDe]
  simp only [ip_sub_left, ip_sum_left, ip_smul_left, ve, mul_zero, zero_sub, ee]
  simp only [fun k => mul_left_comm (Q i k) r⁻¹, ← Finset.mul_sum, project_right _ _ Q_tt]

/-! ### Tip vanishing criterion -/

theorem HND : ip (H i j) (D k.succ N) = 0 := by
  apply r_cancel
  rw [ip_comm, ← ip_smul_right, H_split]
  simp

theorem codazzi : Codazzi (fun i j => r⁻¹ * P i j) where
  live _ _ := by wick
  symm _ _ := by rw [P_tt.symm]
  tr := by rw [← Finset.mul_sum, P_tt.tr, mul_zero]
  radial j := by
    simp only [mul_left_comm (x _) r⁻¹, ← Finset.mul_sum, P_tt.radial_x, mul_zero]
  equation k i j := by
    refine ⟨ip (Ωform k.succ i.succ *ᵥ T j) L, by wick, ?_⟩
    rw [← diff_ip _ (HN i j), ← diff_ip _ (HN k j), HND, HND, add_zero, add_zero,
      ← ip_sub_left, H, H, D_comm, mul_comm s]
    · calc
        _ = ip (ip (Ωform k.succ i.succ *ᵥ T j) L • ξ) N := by
          rw [← along_x _ _ (Tx_zero j)]
        _ = _ := by rw [ip_smul_left, xN]
    · wick

theorem tip_P {f : RawM 3 3}
    (rep : ∀ i j, Realizes 3 (fun p => f p i j) (P i j))
    (rad : Ev (∀ i j, Radial (fun p => f p i j)))
    (hf : Full) {c} (hc : AtZero c) : P i j c = 0 :=
  codazzi.mul_radius i j P_tt rep rad hf hc

/-! ### Other forms for bridging -/

theorem radial_E : ∑ i, x i • E i = 0 := radial

theorem proj_E : ∑ j, proj i j • E j = E i := by
  apply r_smul_cancel
  simpa only [Finset.smul_sum, smul_comm r (proj i _), e] using proj_e i

theorem EE : ip (E i) (E j) = proj i j * (r⁻¹)^2 := by
  simp only [E_eq, ip_smul_left, ip_smul_right, ee]; ring

@[simp] theorem EN : ip (E i) N = 0 := by simp [E_eq]
@[simp] theorem EL : ip (E i) L = 0 := by simp [E_eq]

theorem J_eq : J i j =
    r^2 • D i.succ (E j) + x i • E j + x j • E i := by
  rw [J, H, T, e, map_add, D_smul, D_smul, di_r, di_θ]
  · simp only [smul_add, ← mul_smul, r_inv_cancel, r_θ, E, sq]
    abel
  all_goals wick

theorem z_eq : z =
    w - ip w V₀ • (N - V₀) - ip w N • V₀ - r^2 • (∑ i, ip w (E i) • E i) := by
  rw [z, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [e, ip_smul_right, smul_comm _ r, ← mul_smul, ← mul_smul, sq, mul_assoc]

/-! ### Tip alignment

At the vertex the angular index of the pulled connection
vanishes (to be supplied). The last two angular identities
now rigidify how the frame can move. Use the columns below.
Their angular derivatives have zero middle slots even though
the full columns might not be constant.
-/

def time := N - V₀
def space (i : Fin 3) := e i + θ i • N
def col : Fin 4 → Vec 6 := Fin.cons time space

@[fiber_live] theorem live_time (h : n ≤ 5) : LV n time :=
  (live_N h).sub (live_V (by omega))

theorem live_col (a : Fin 4) : LV 5 (col a) := by
  induction a using Fin.cases with
  | zero => exact live_time le_rfl
  | succ i =>
    change LV 5 (e i + θ i • N)
    wick

theorem sum_space : ∑ i, θ i • space i = N := by
  simp only [space, smul_add, ← mul_smul, Finset.sum_add_distrib, e_radial, zero_add,
    ← Finset.sum_smul, sum_θ, one_smul]

theorem proj_space : ∑ j, proj i j • space j = e i := by
  simp only [space, smul_add, ← mul_smul, Finset.sum_add_distrib, proj_e, ← Finset.sum_smul,
    proj_θ, zero_smul, add_zero]

theorem space_eq : space i = T i + θ i • time := by
  rw [space, T, time, smul_sub]
  abel

theorem Dtime :
    D i.succ time = -(∑ j, P i j • E j) - ζ i • I := by
  rw [time, map_sub, angular_N, ← E]
  simp only [sub_smul, Finset.sum_sub_distrib, proj_E]
  abel

theorem Dspace :
    D i.succ (space j) =
      r⁻¹ • (P i j • V₀ + Q i j • I) + θ j • D i.succ time := by
  rw [space_eq, map_add, D_smul, di_θ, ← H, ← add_assoc]
  · congr 1
    apply r_smul_cancel
    rw [smul_add, H_split, ← mul_smul, r_inv_cancel, ← mul_smul, r_inv, one_smul,
      time, ← neg_sub V₀ N, smul_neg]
    abel
  all_goals wick

theorem col_gram (a b : Fin 4) : ip (col a) (col b) = castR (eta 4 a b) := by
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp [col, space, time, proj, δ, eta, Matrix.diagonal_apply,
      (fun (t : Fin 3) => (Fin.succ_ne_zero t).symm), apply_ite castR]
  ring

section Middle
omit [Arena] [Cylinder] [Link] [Stage]

def mid : Tr K →ₗ[K] (Fin 4 → K) where
  toFun v i := v i.succ.succ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def η : Matrix (Fin 4) (Fin 4) K := (eta 4).map K.real

theorem reads_mid {v : Tr K} {v' : Hy (V 6)} (h : Reads v v') :
    Reads (mid v) (Cartan.middle v') := fun i => h.apply i.succ.succ

theorem reads_η : Reads η (eta 4) := fun _ _ => .real _

theorem ip_slots (u v : Tr K) :
    ip u v = u 0 * v 1 + u 1 * v 0 + mid u ⬝ᵥ η *ᵥ mid v := by
  obtain ⟨u', hu⟩ := exists_reads u
  obtain ⟨v', hv⟩ := exists_reads v
  exact (hu.fiber_ip hv).eq
    ((((hu.apply 0).mul (hv.apply 1)).add ((hu.apply 1).mul (hv.apply 0))).add
      ((reads_mid hu).fiber_dot (reads_η.mulVec (reads_mid hv))))
    (.of_forall (Cartan.pair_slots ..))

@[simp] theorem midχ : mid χ = 0 := by
  rw [χ_eq]
  funext i
  change (Pi.single 1 1 : Tr K) i.succ.succ = 0
  exact Pi.single_eq_of_ne (fun e => (Fin.succ_ne_zero i) (Fin.succ_inj.mp e)) _

end Middle

/-- Matrix of middle columns at an angle. -/
def lor (c : Spot) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => mid (snap c (col j)) i

structure Apex : Prop where
  full : Full
  flat (c : Spot) (hc : AtZero c) (i : Fin 3) : snapM c (Aform i.succ) = 0
  vanish (c : Spot) (hc : AtZero c) (i j : Fin 3) : P i j c = 0
  line (c : Spot) : ∃ a : K, a ≠ 0 ∧ snap c ξ = a • χ

namespace Apex
variable {c b : Spot}

theorem midI (h : Apex) (hc : AtZero c) : mid (snap c I) = 0 := by
  obtain ⟨_, _, e⟩ := h.line c
  simp [Isplit, hc.s_zero, e]

theorem top_col (h : Apex) (hc : AtZero c) (a : Fin 4) :
    snap c (col a) 0 = 0 := by
  obtain ⟨l,ln,he⟩ := h.line c
  have hz : ip ξ (col a) c = 0 := by
    induction a using Fin.cases with
    | zero => simp [col, time, ip_comm ξ V₀, hc.s_zero, -snap_ip]
    | succ i => simp [col, space, e, ip_comm ξ (E _), hc.s_zero, -snap_ip]
  rw [snap_ip, he, ip_smul_left, ip_χ] at hz
  exact (mul_eq_zero.mp hz).resolve_left ln

theorem lorentz (h : Apex) (hc : AtZero c) :
    (lor c)ᵀ * η * lor c = η := by
  rw [Matrix.mul_assoc]
  ext a b
  change mid (snap c (col a)) ⬝ᵥ η *ᵥ mid (snap c (col b)) = _
  have eq := congrFun (col_gram a b) c
  rw [snap_ip, ip_slots, h.top_col hc, h.top_col hc b,
    zero_mul, mul_zero, add_zero, zero_add] at eq
  exact eq

theorem mid_d_col (h : Apex) (hc : AtZero c) (i : Fin 3) (a : Fin 4) :
    mid (snap c (dv i.succ (col a))) = 0 := by
  have dt : mid (snap c (D i.succ time)) = 0 := by
    simp [Dtime, h.vanish c hc, h.midI hc]
  suffices mid (snap c (D i.succ (col a))) = 0 by
    simpa [D_def, h.flat c hc] using this
  induction a using Fin.cases with
  | zero => exact dt
  | succ j => simp [col, Dspace, h.vanish c hc, h.midI hc, dt]

theorem constant (h : Apex) (hc : AtZero c) (hb : AtZero b) : lor c = lor b := by
  ext i j
  exact (((live_col j).mono (by decide : 2 ≤ 5)).entry i.succ.succ).singleTip h.full
    (fun c hc k => congrFun (h.mid_d_col hc k j) i) hc hb

end Apex

theorem lor_mul (c : Spot) (u : K) (z : Fin 3 → K) :
    lor c *ᵥ (Fin.cons u z : Fin 4 → K) =
      u • mid (snap c time) + ∑ i, z i • mid (snap c (space i)) := by
  funext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  change ∑ a : Fin 4, mid (snap c (col a)) j * (Fin.cons u z : Fin 4 → K) a = _
  rw [Fin.sum_univ_succ]
  simp only [col, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
  simp only [mul_comm]

theorem mid_N (c : Spot) :
    mid (snap c N) = lor c *ᵥ (Fin.cons 0 (snap c θ) : Fin 4 → K) := by
  rw [lor_mul, zero_smul, zero_add, ← sum_space]
  simp only [map_sum, snap_smul, map_smul]
  rfl

theorem mid_V (c : Spot) :
    mid (snap c V₀) = lor c *ᵥ (Fin.cons (-1) (snap c θ) : Fin 4 → K) := by
  have e := mid_N c
  rw [lor_mul, zero_smul, zero_add] at e
  rw [lor_mul, neg_smul, one_smul, ← e, time, map_sub, map_sub]
  abel

theorem mid_e (c : Spot) :
    mid (snap c (e i)) = lor c *ᵥ (Fin.cons 0 (snap c (proj i)) : Fin 4 → K) := by
  rw [lor_mul, zero_smul, zero_add, ← proj_space]
  simp only [map_sum, snap_smul, map_smul]
  rfl

/-- Extraction at paired axis samples. -/
theorem sample (h : Apex) {c bp bm : Spot}
    (hc : AtZero c) (hp : AtZero bp) (hm : AtZero bm)
    (hep : snap bp θ = Pi.single i 1) (hem : snap bm θ = -Pi.single i 1)
    (a : Fin 4) :
    lor c a 0 = -(1/2) * (mid (snap bp V₀) a + mid (snap bm V₀) a) ∧
      lor c a i.succ = (1/2) * (mid (snap bp V₀) a - mid (snap bm V₀) a) := by
  rw [mid_V, mid_V, hep, hem, h.constant hp hc, h.constant hm hc]
  simp only [Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ]
  simp [Pi.single_apply]
  constructor <;> ring

/-! ### Transverse vector recovery -/

theorem recover_side (c : Spot) (u : Tr K)
    (uu : ip u u = 0) (ux : ip u (snap c ξ) = 0)
    (ui : ip u (snap c I) = 1)
    (ue : ∀ i, ip u (snap c (E i)) = 0)
    (uj : ∀ i j, ip u (snap c (J i j)) = 0) :
    s c ≠ 0 ∧ u = snap c L + (s c)⁻¹ • (snap c V₀ - snap c N) +
      (2 * (s c)^2)⁻¹ • snap c I := by
  rw [xi, map_add, snap_smul, ip_add_right, ip_smul_right, ui] at ux
  have hn : s c ≠ 0 := fun e => by rw [e, zero_mul, add_zero] at ux; exact one_ne_zero ux
  refine ⟨hn, ?_⟩
  have uv : ip u (snap c V₀) = -(s c)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [mul_neg, mul_inv_cancel₀ hn]
    linear_combination ux
  have un : ip u (snap c N) = 0 := by simp [N, uj]
  have ue' (i) : ip u (snap c (e i)) = 0 := by simp [e, ue]
  let p := ip u (snap c L)
  have ea : u = snap c L + (s c)⁻¹ • (snap c V₀ - snap c N) + p • snap c I := by
    apply (basis.specialize c).sep <;>
      simp [ui, uv, un, ue', ← snap_ip, p]
  have ep : p = (2 * (s c)^2)⁻¹ := by
    nth_rw 2 [ea] at uu
    rw [ip_add_right, ip_add_right, ip_smul_right, ip_smul_right,
      ip_sub_right, uv, un, ui] at uu
    change p + _ + _ = 0 at uu
    linear_combination uu / 2
  rw [← ep]
  exact ea

end Dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise
