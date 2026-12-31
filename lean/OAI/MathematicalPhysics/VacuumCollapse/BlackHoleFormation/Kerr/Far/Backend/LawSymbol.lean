module

public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrFarLawOperators
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin.WeylPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Symbol algebra for the far system

Here we verify the desired properties of the operators appearing in
`weylShape`. We also establish their relation to

* the full principal symbol,
* curvature (raising property for highest weight),
* and connection terms in the Bianchi system.

This is internal to the construction of the far system
(see `exists_law`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend

open scoped Extensions.Matrix

set_option autoImplicit false
open scoped Matrix ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

noncomputable section
open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing

/-!
## Boost polynomial, positivity and spectral projection

Verification of the linear structure (`Shape.Good`) for the asymptotic
Bianchi system. Key calculation: a quintic satisfied by the radial boost;
this gives both positivity and the spectral projection. Equivariance of the
coefficients under rotations is deduced using this polynomial expression for
the projection.
-/

section
open SmoothBranching.CEFE

public section

theorem ρ_br (m k) :
    ρ (m.br k) = ρ m * ρ k - ρ k * ρ m :=
  ContinuousLinearMap.ext (Spin.act_br m k)

theorem g_symm (y z) : g y z = g z y := by vring

theorem g_pos (y) (hy : y ≠ 0) : 0 < g y y := by
  let b : Fin 5 → ℝ := Spin.row5 1 4 6 4 1
  have hb (i) : 0 < b i := by fin_cases i <;> norm_num [b, Spin.row5]
  obtain ⟨i,j,hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra! h
    exact hy (funext fun i => funext (h i))
  have he : g y y = ∑ i, b i * ∑ j, y i j * y i j := by
    simp only [Fin.sum_univ_five, Fin.sum_univ_two]
    vring
  rw [he]
  exact Finset.sum_pos'
    (fun k _ => mul_nonneg (hb k).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hb i) (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩)⟩

theorem g_nn (y) : 0 ≤ g y y := by
  by_cases h : y = 0
  · rw [h, map_zero]
  · exact (g_pos y h).le

theorem R_skew (i y z) : g (R i y) z = -g y (R i z) := by
  unfold R
  generalize e3 i = v
  vring

theorem H_symm (n y z) : g (H n y) z = g y (H n z) := by vring_mod [z,y,n]

variable {n : V 3}

/-- The quintic factors as x (x²−1) (x²−4). -/
theorem H_min (hn : dot n n = 1) (y : Spin) :
    H n (H n (H n (H n (H n y)))) =
      (5 : ℝ) • H n (H n (H n y)) - (4 : ℝ) • H n y := by
  vring_mod [y, hn]

theorem P_apply (n y) : P n y =
    let z := H n (H n (H n y)) - H n y
    (1/24 : ℝ) • (H n z + (2 : ℝ) • z) := rfl

theorem H_P (hn : dot n n = 1) (y) : H n (P n y) = (2 : ℝ) • P n y := by
  simp only [P_apply, map_smul, map_add, map_sub, H_min hn]
  module

theorem P_fix {y} (hy : H n y = (2 : ℝ) • y) : P n y = y := by
  simp only [P_apply, hy, map_smul, map_sub]
  module

theorem P_P (hn : dot n n = 1) (y) : P n (P n y) = P n y := P_fix (H_P hn y)

theorem P_H (hn : dot n n = 1) (y) : P n (H n y) = (2 : ℝ) • P n y := by
  rw [← H_P hn]
  simp only [P_apply, map_sub, map_smul, map_add]

theorem P_symm (n y z) : g (P n y) z = g y (P n z) := by
  simp only [P_apply, map_smul, map_add, map_sub, add_apply, sub_apply, smul_apply, H_symm]

theorem A_apply (n y) : A n y = (1/8 : ℝ) • ((2 : ℝ) • y - H n y) := rfl

theorem A_P (hn : dot n n = 1) (y) : A n (P n y) = 0 := by
  rw [A_apply, H_P hn, sub_self, smul_zero]

theorem A_symm (n y z) : g (A n y) z = g y (A n z) := by
  simp only [A_apply, map_smul, map_sub, sub_apply, smul_apply, H_symm]

-- Positivity certificate: with v = 2−H and r = 4−H², we have
-- 4v = v² + r, and 12r = 3r² + (r H)² by H_min.

theorem A_squares (hn : dot n n = 1) (y) :
    let v := (2 : ℝ) • y - H n y
    let r := (4 : ℝ) • y - H n (H n y)
    384 * g y (A n y) = 12 * g v v + (3 * g r r + g (H n r) (H n r)) := by
  simp only [A_apply, map_smul, map_sub, sub_apply, smul_apply, H_symm, H_min hn,
    smul_eq_mul]
  ring

theorem A_pos (hn : dot n n = 1) (y) (hy : P n y ≠ y) : 0 < g y (A n y) := by
  have hv : (2 : ℝ) • y - H n y ≠ 0 := fun h => hy (P_fix (sub_eq_zero.mp h).symm)
  apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ 384 by norm_num)
  rw [A_squares hn]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (g_pos _ hv))
    (add_nonneg (mul_nonneg (by norm_num) (g_nn _)) (g_nn _))

theorem A_nn (hn : dot n n = 1) (y) : 0 ≤ g y (A n y) := by
  by_cases h : P n y = y
  · rw [← h, A_P hn, map_zero]
  · exact (A_pos hn y h).le

theorem S_apply (n y) : S n y = (1/4 : ℝ) • ((2 : ℝ) • y + H n y) := rfl

theorem S_symm (n y z) : g (S n y) z = g y (S n z) := by
  simp only [S_apply, map_smul, map_add, add_apply, smul_apply, H_symm]

theorem S_P (hn : dot n n = 1) (y) : S n (P n y) = P n y := by
  rw [S_apply, H_P hn]
  module

theorem T_symm (n y z) : g (T n y) z = g y (T n z) := by
  simp only [T, add_apply, map_add, A_symm, S_symm]

theorem T_P (hn : dot n n = 1) (y) : T n (P n y) = P n y := by
  rw [T, add_apply, A_P hn, S_P hn, zero_add]

theorem T_pos (hn : dot n n = 1) (y) (hy : y ≠ 0) : 0 < g y (T n y) := by
  have e : T n y = (1/2 : ℝ) • y + A (-n) y := by
    simp only [T, add_apply, A_apply, S_apply, map_neg, neg_apply]
    module
  rw [e, map_add, map_smul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (g_pos y hy))
    (A_nn (by vring_mod [hn]) y)

theorem B_symm (i n y z) : g (B i n y) z = g y (B i n z) := by
  simp only [B, smul_apply, map_smul, H_symm]

theorem cross_eq (v w : V 3) : v ⨯₃ w = cross v w := by vring

theorem dot_eq (v w : V 3) : v ⬝ᵥ w = dot v w := by
  rw [dotProduct, Fin.sum_univ_three]
  rfl

theorem rot_boost (v w) : (rot v).br (boost (-w)) = boost (-(cross v w)) := by vring

theorem ad_H (i n) : R i * H n - H n * R i = H (cross (e3 i) n) := by
  exact ((ρ_br (rot (e3 i)) (boost (-n))).symm).trans (congrArg ρ (rot_boost _ _))
end

/-! ## Infinitesimal rotation equivariance -/

local notation "ad" => (weylShape.spin.hom weylShape.spin)

private def EquivAt (n : V 3) (f : V 3 → EndSpin) : Prop :=
  DifferentiableAt ℝ f n ∧ ∀ i,
    fderiv ℝ f n (e3 i ⨯₃ n) = (ad).rot i (f n)

namespace EquivAt

variable {n : V 3} {f h : V 3 → EndSpin}

private lemma add (hf : EquivAt n f) (hh : EquivAt n h) :
    EquivAt n (fun m => f m + h m) :=
  ⟨hf.1.add hh.1, fun i => by rw [fderiv_fun_add hf.1 hh.1, add_apply, hf.2, hh.2, map_add]⟩

private lemma sub (hf : EquivAt n f) (hh : EquivAt n h) :
    EquivAt n (fun m => f m - h m) :=
  ⟨hf.1.sub hh.1, fun i => by rw [fderiv_fun_sub hf.1 hh.1, sub_apply, hf.2, hh.2, map_sub]⟩

private lemma smul (c : ℝ) (hf : EquivAt n f) : EquivAt n (fun m => c • f m) :=
  ⟨hf.1.const_smul c, fun i => by rw [fderiv_fun_const_smul hf.1, smul_apply, hf.2, map_smul]⟩

private lemma mul (hf : EquivAt n f) (hh : EquivAt n h) :
    EquivAt n (fun m => f m * h m) := by
  refine ⟨hf.1.mul hh.1, fun i => ?_⟩
  rw [fderiv_fun_mul' hf.1 hh.1, add_apply, smul_apply, smul_apply, hf.2, hh.2]
  change f n * (R i * h n - h n * R i) + (R i * f n - f n * R i) * h n =
    R i * (f n * h n) - f n * h n * R i
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma one : EquivAt n (fun _ => 1) := by
  refine ⟨differentiableAt_const _, fun i => ?_⟩
  rw [fderiv_fun_const]
  change 0 = R i * 1 - 1 * R i
  rw [mul_one, one_mul, sub_self]

private lemma base : EquivAt n H :=
  ⟨H.differentiableAt, fun i => by rw [H.fderiv, cross_eq]; exact (ad_H i n).symm⟩

private lemma done_ (hf : EquivAt n f) (i) : (ad).rotD i f n = 0 :=
  sub_eq_zero.mpr (hf.2 i)

private lemma proj : EquivAt n P :=
  smul _ (mul (mul (add base (smul _ one)) (sub (mul base base) one)) base)

private lemma lhs : EquivAt n A := smul _ (sub (smul _ one) base)

private lemma time : EquivAt n T := lhs.add (smul _ (add (smul _ one) base))

end EquivAt

private lemma cross_eps (n i k) :
    cross (e3 k) (cross (e3 i) n) - cross (e3 i) (cross (e3 k) n) =
    ∑ j, eps i j k • cross (e3 j) n := by
  unfold e3
  simp only [eps, cross_eq, Fin.sum_univ_three]
  generalize (Pi.single i 1 : V 3) = v
  fin_cases k <;> vring

private lemma dB (n i k) :
    (ad).rotD i (B k) n = ∑ j, eps i j k • B j n := by
  let C := ((plin% (cross (e3 k))).mk' _).toContinuousLinearMap
  have hb (w) : fderiv ℝ (B k) n w = B k w := by
    change fderiv ℝ (fun v => (-1/4 : ℝ) • ((H ∘ C) v)) n w = _
    rw [fderiv_fun_const_smul (H.differentiableAt.comp _ C.differentiableAt),
      fderiv_comp _ H.differentiableAt C.differentiableAt, H.fderiv, C.fderiv,
      smul_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [Rep.rotD, hb]
  change B k (e3 i ⨯₃ n) - (ad).rot i (B k n) = _
  have had (m) : (ad).rot i (H m) = H (cross (e3 i) m) := ad_H i m
  unfold B
  rw [cross_eq, map_smul, had, ← smul_sub, ← map_sub, cross_eps, map_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

private lemma valid : weylShape.spin.Valid := by
  intro i j y
  have hm : (rot (e3 i)).br (rot (e3 j)) =
      ∑ k, eps i j k • rot (e3 k) := by
    simp only [eps, cross_eq, Fin.sum_univ_three]
    vring
  have hr : R i * R j - R j * R i = ∑ k, eps i j k • R k := by
    rw [R, R, ← ρ_br, hm, map_sum]
    simp only [map_smul, R]
  exact (DFunLike.congr_fun hr y).trans (by rw [sum_apply]; rfl)

public theorem good_shape : weylShape.Good where
  valid := valid
  symm := g_symm
  pos := g_pos
  skew := R_skew
  sphere {n} hn :=
    have h : dot n n = 1 := (dot_eq n n).symm.trans (rad_eq_one.mp hn)
    { symP := P_symm n
      symT := T_symm n
      symA := A_symm n
      symB := fun i => B_symm i n
      PP := P_P h
      TP := T_P h
      AP := A_P h
      posT := T_pos h
      posA := fun y hy hp => A_pos h y (fun hf => hy (hf.symm.trans hp))
      rotP := EquivAt.proj.done_
      rotT := EquivAt.time.done_
      rotA := EquivAt.lhs.done_
      rotB := dB n }

end

/-!
## Algebra of the highest weight projection

At fixed unit sphere point n, the projection P in the wave system keeps just
the boost-weight +2 modes. The boost generator k also splits the Lorentz algebra
into weights −1,0,1. Thus:

* Weight +1 annihilates the projection (would send it into weight 3).
* Evaluating a projected Weyl tensor on any two vectors gives an element of
  the weight +1 space: as a map from bivectors to bivectors it increases weight
  by 2.
-/

section
open SmoothBranching.CEFE

variable {n : V 3}

@[expose] public section

def k (n : V 3) := boost (-n)

/-- Outgoing null vector. -/
def l (n : V 3) := tx 1 n
/-- Incoming null vector. -/
def b (n : V 3) := (2 : ℝ)⁻¹ • tx 1 (-n)

/-- Weight +1. -/
def High (n : V 3) (m : LorAlg) := (k n).br m = m

lemma cubic (hn : dot n n = 1) (m) :
    (k n).br ((k n).br ((k n).br m)) = (k n).br m := by vring_mod [hn]

lemma high_up (hn : dot n n = 1) (m) : High n (up n m) := by
  unfold High
  vring_mod [hn]

lemma High.fixed {m} (h : High n m) : up n m = m := by
  unfold High k at h
  simp only [up, h]
  module

lemma High.act {m} (h : High n m) (hn : dot n n = 1) : m.act (b n) = 0 := by
  rw [← h.fixed]
  vring_mod [hn]

lemma up_sub (n m m') : up n (m - m') = up n m - up n m' := by vring

lemma up_smul (n) (r : ℝ) (m) : up n (r • m) = r • up n m := by vring

lemma H_ρ (n m y) : H n (ρ m y) = ρ m (H n y) + ρ ((k n).br m) y := by
  rw [ρ_br, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    show ρ (k n) = H n from rfl, add_sub_cancel]

lemma weight_three (hn : dot n n = 1) {y} (h : H n y = (3 : ℝ) • y) : y = 0 := by
  have e := H_min hn y
  simp only [h, map_smul] at e
  -- 3⁵ - 5*3³ + 4*3 = 120
  linear_combination (norm := module) (1/120 : ℝ) • e

lemma High.annihilates {m} (h : High n m) (hn : dot n n = 1) (y) : ρ m (P n y) = 0 := by
  apply weight_three hn
  rw [H_ρ, H_P hn, show (k n).br m = m from h, map_smul]
  module

lemma vanish_PP_br (hn : dot n n = 1) (m y) :
    P n (ρ ((k n).br m) (P n y)) = 0 := by
  have e := congrArg (P n) (H_ρ n m (P n y))
  rw [P_H hn, H_P hn, map_add, map_smul, map_smul] at e
  exact (add_eq_left.mp e.symm)

lemma sandwich_H (hn : dot n n = 1) (v y) :
    P n (H v (P n y)) = (2 * dot n v) • P n y := by
  have dec : k v = dot n v • k n + (k n).br (rot (cross v n)) := by vring_mod [hn]
  change P n (ρ (k v) _) = _
  rw [dec, map_add, map_smul, add_apply, smul_apply, map_add, vanish_PP_br hn, add_zero,
    map_smul, show ρ (k n) = H n from rfl, H_P hn, map_smul, P_P hn]
  module

end

-- A weight-raising-by-2 map can only land in weight 1.

private lemma weights {E : Type} [AddCommGroup E] [Module ℝ E]
    (D : E →ₗ[ℝ] E) (c : ∀ x, D (D (D x)) = D x)
    (r : E → E) (h : ∀ x, D (r x) = r (D x) + (2 : ℝ) • r x) (x) :
    D (r x) = r x := by
  have key (y) : r (D (D y)) + (2 : ℝ) • r (D y) + r y = 0 := by
    have e := c (r y)
    simp only [h, map_add, map_smul] at e
    rw [c] at e
    linear_combination (norm := module) (1/6 : ℝ) • e
  have h₁ := key (D x)
  rw [c] at h₁
  rw [h]
  linear_combination (norm := module) key x - (1/2 : ℝ) • h₁

-- Two-form as a map on bivectors.

private def biv (w : Two LorAlg) (m : LorAlg) : LorAlg :=
  sum3 fun i => m.1 i • w.1 i - m.2 i • w.2 i

private lemma biv_skew (w u v) : biv w (skew u v) = on₂ w u v := by vring

private lemma biv_br (a : LorAlg) (w m) :
    a.br (biv w m) = biv w (a.br m) + biv (infrot a w) m := by
  vring_mod [w, a, m]

private lemma biv_double (w m) : biv ((2 : ℝ) • w) m = (2 : ℝ) • biv w m := by vring

/-- Curvature of the projected mode takes values in the raising subalgebra. -/
public lemma high_Weyl (hn : dot n n = 1) (y u v) :
    High n (on₂ (Spin.toTwo (P n y)) u v) := by
  rw [← biv_skew]
  let D := (plin% ((k n).br)).mk' _
  refine weights D (cubic hn) (biv (Spin.toTwo (P n y))) (fun m => ?_) _
  have h : Spin.act (k n) (P n y) = (2 : ℝ) • P n y := H_P hn y
  change (k n).br (biv _ m) = _
  rw [biv_br, ← Spin.toTwo_act, h, Spin.lin_toTwo.map_smul, biv_double]
  rfl

end

/-!
## Spin-2 characteristic symbol

The evolution part of the Bianchi equations has a symmetric symbol `C`,
normalized so that on the highest-weight component the derivative along
the incoming null vector has coefficient 1.

We represent covectors as rows, using ordinary Euclidean pairing with vectors.
-/

open SmoothBranching.CEFE

@[expose] public section

/-- The symbol, taking a row covector in the moving frame. -/
def C : V 4 →L[ℝ] EndSpin :=
  bilin (fun q y =>
    (q 0 / 2) • y - (1/4 : ℝ) • Spin.act (k (tail q)) y) (by poly_fam)

lemma C_apply (q y) :
    C q y = (q 0 / 2) • y - (1/4 : ℝ) • H (tail q) y := rfl

lemma C_symm (q y z) : g (C q y) z = g y (C q z) := by
  simp only [C_apply, map_sub, map_smul, sub_apply, smul_apply, H_symm]

variable {n : V 3}

lemma sandwich_C (hn : dot n n = 1) (q y) :
    P n (C q (P n y)) = (q ⬝ᵥ b n) • P n y := by
  have eq : q ⬝ᵥ b n = q 0 / 2 - dot n (tail q) / 2 := by
    rw [dotProduct, Fin.sum_univ_four]
    vring
  rw [C_apply, map_sub, map_smul, map_smul, P_P hn, sandwich_H hn, eq]
  module

/-- Lower with the Minkowski metric to get a row covector. -/
def flat (v : V 4) := tx (-v 0) (tail v)

lemma flat_dot (v w) : flat v ⬝ᵥ w = mdot w v := by
  rw [dotProduct, Fin.sum_univ_four]
  vring

lemma C_flat_b (n) : C (flat (b n)) = -A n :=
  ContinuousLinearMap.ext fun _ => by vring

lemma C_flat_l (n) : C (flat (l n)) = -S n :=
  ContinuousLinearMap.ext fun _ => by vring

lemma C_transverse (n i) : C (tx 0 (cross (e3 i) n)) = B i n := by
  rw [B]
  refine ContinuousLinearMap.ext fun y => ?_
  rw [C_apply, smul_apply, show tail (tx 0 _) = cross (e3 i) n by vring,
    show tx 0 _ 0 = (0 : ℝ) from rfl]
  module

/-- The evolution equation in frame indices follows from Bianchi. -/
lemma C_good (d : Fin 4 → Spin) (h : Spin.Good d) : ∑ i, C (e4 i) (d i) = 0 := by
  rw [Fin.sum_univ_four]
  vring_mod [h]

/-- Contract coordinate derivatives given a frame matrix (columns: coordinate
components of frame vectors). -/
def contract : Mat 4 4 →L[ℝ] Frm Spin →L[ℝ] Spin :=
  bilin (fun F d => ∑ i, C (F i) (d i)) (by poly_fam)

lemma contract_def (F d) : contract F d = ∑ i, C (F i) (d i) := rfl

lemma contract_rank (F) (q : V 4) (y) :
    contract F (fun i => q i • y) = C (q ᵥ* F) y := by
  simp only [contract_def, Matrix.vecMul_eq_sum, map_sum, sum_apply, map_smul, smul_apply]

lemma contract_zero (F) (d : Frm Spin)
    (h : Spin.Good (fun j => ∑ i, F i j • d i)) : contract F d = 0 := by
  rw [contract_def, ← C_good _ h]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : F i = ∑ j, F i j • e4 j := by
    funext k
    simp [e4, Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_sum, sum_apply, map_smul, smul_apply]

/-- Connection coefficient action in the Bianchi system. -/
def pot : Conn →L[ℝ] Spin →L[ℝ] Frm Spin :=
  bilin (fun a y i => Spin.act (a i).γ y - (3 * (a i).lam) • y) (by poly_fam)

lemma pot_apply (a y i) : pot a y i = ρ (a i).γ y - (3 * (a i).lam) • y := rfl

lemma pot_deep (hn : dot n n = 1) (a y) :
    pot (deep n a) (P n y) = pot a (P n y) := by
  funext i
  rw [pot_apply, pot_apply]
  change ρ ((a i).γ - up n _) _ - _ = _
  rw [map_sub, sub_apply, (high_up hn _).annihilates hn, sub_zero]
  rfl

def cov (a : Conn) (y : V 4 → Spin) (z : V 4) : Frm Spin :=
  (fun i => pd i y z) + pot a (y z)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend
