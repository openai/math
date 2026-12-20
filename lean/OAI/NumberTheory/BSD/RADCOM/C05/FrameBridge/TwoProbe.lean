module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIOpt
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.EIContinuity

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

@[expose] public section

structure SharpCalc {B : Energy.Blocks} (v : Dims B) (L : Type u)
    [RankLat L] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : Deg L (Form v)
  e : Euler v
  hd : d.EIGood e
  i : B
  g : E →ₗ[ℝ] (v i → ℝ)

namespace SharpCalc

variable {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : SharpCalc v L E)

def k := B.κ s.i
def p := (2 * s.k)⁻¹
def a := s.p + s.k / 2
def X (x : E) := Form.sq v s.i (s.g x)
def P (x : E) := (s.d.test (s.X x)).opt
def m (x : E) := size (s.P x) ^ 2
def dxy (z : E × E) := (s.X z.2).dot (s.d.fd (s.P z.1))

theorem k_pos : 0 < s.k := B.pos _
theorem p_pos : 0 < s.p := inv_pos.mpr (mul_pos (by norm_num) s.k_pos)
theorem a_pos : 0 < s.a := add_pos s.p_pos (half_pos s.k_pos)

theorem X_nn (x) : 0 ≤ s.X x := Form.sq_nonneg _ _

theorem adm_P (x) : s.d.Adm (s.P x) := s.hd.adm_opt_test (s.X_nn x)

theorem P_cost (x) : (s.X x).dot (s.d.fd (s.P x)) = s.m x := by
  rw [← (s.adm_P x).fd_test, m, P]
  have hh := s.hd.test (s.X_nn x)
  rw [hh.size_sq_opt]
  exact (hh.isOpt_opt_iff.mp (s.hd.isOpt_test (s.X_nn x))).2

theorem support (x) {u} (hu : s.d.Adm u) :
    (s.X x).dot (s.d.fd u) ≤ size (s.P x) * size u := by
  rw [← hu.fd_test]
  exact ((s.hd.test (s.X_nn x)).support (hu.test _)).trans (pair_le ..)

/-! Joint optimizer for fixed pair of charges. -/

def left (x : E) : Side v Bool := (s.X x, fun _ ↦ s.a / 2)
def Q (x : E) (f : Bool → F L) := (s.d.side f (s.left x)).opt

theorem left_nn (x) : 0 ≤ s.left x := ⟨s.X_nn x, fun _ ↦ (half_pos s.a_pos).le⟩

theorem adm_Q (x) {f} (hf : ∀ i, s.d.Adm (f i)) :
    s.d.Adm (s.Q x f) := s.hd.adm_opt hf (s.left_nn x)

/-- Midpoint norm. -/
def M (f : Bool → F L) : ℝ := size (cadd (f true) (f false)) / 2

theorem M_le (f : Bool → F L) :
    M f ≤ (size (f true) + size (f false)) / 2 :=
  div_le_div_of_nonneg_right (size_cadd_le ..) (by norm_num)

theorem M_nn (f : Bool → F L) : 0 ≤ M f :=
  div_nonneg (size_nonneg _) (by norm_num)

theorem pair_half_le (f : Bool → F L) (u : F L) :
    (pair (f true) u + pair (f false) u) / 2 ≤ M f * size u := by
  unfold M
  linear_combination ((pair_cadd (f true) (f false) u).trans (pair_le ..)) / 2

theorem size_Q_le (x) {f} (hf : ∀ i, s.d.Adm (f i)) :
    size (s.Q x f) ≤ size (s.P x) + s.a * M f := by
  set q := s.Q x f
  rcases (size_nonneg q).eq_or_lt with h|h
  · rw [← h]
    exact add_nonneg (size_nonneg _) (mul_nonneg s.a_pos.le (M_nn _))
  apply le_of_mul_le_mul_right _ h
  rw [← sq]
  have eq : (s.d.side f (s.left x)).fd q = size q ^ 2 :=
    (s.hd.fd_opt hf (s.left_nn x)).trans (s.hd.side f (s.left_nn x)).size_sq_opt.symm
  have ha : s.d.Adm q := s.adm_Q x hf
  rw [← eq, ha.fd_side, Fintype.sum_bool]
  simp only [left]
  linear_combination s.support x ha +
    (mul_le_mul_of_nonneg_left (pair_half_le f q) s.a_pos.le)

theorem pair_Q_le (x) {f} (hf : ∀ i, s.d.Adm (f i)) :
    (pair (f true) (s.Q x f) + pair (f false) (s.Q x f)) / 2 ≤
      s.a * M f ^ 2 + (M f ^ 2 + s.m x)/2 := by
  refine (pair_half_le ..).trans ((mul_le_mul_of_nonneg_left (s.size_Q_le x hf) (M_nn f)).trans ?_)
  unfold m
  linear_combination (sq_nonneg (M f - size (s.P x))) / 2

theorem Q_base (x) :
    s.Q x (fun _ ↦ s.P x) = dil (1 + s.a) (s.P x) := by
  let f := fun _ : Bool ↦ s.P x
  have hp : (1 + s.a) * size (s.P x) ^ 2 ≤ pair (s.Q x f) (s.P x) := by
    apply le_trans _ ((s.hd.side f (s.left_nn x)).support ((s.adm_P x).side ..))
    rw [(s.adm_P x).fd_side, Fintype.sum_bool]
    simp only [left, f, pair_self, P_cost, m]
    exact le_of_eq (by ring)
  have hs : size (s.Q x f) ≤ (1 + s.a) * size (s.P x) := by
    refine (s.size_Q_le x (fun _ ↦ s.adm_P x)).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((M_le f).trans ?_) s.a_pos.le)
    dsimp [f]
    exact le_of_eq (by ring)
  have h0 := add_nonneg zero_le_one s.a_pos.le
  have ht := mul_le_mul_of_nonneg_left hp h0
  rw [← pair_dil_right h0, pair, size_dil h0] at ht
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  linear_combination 2 * ht + (sq_le_sq₀ (size_nonneg _) (mul_nonneg h0 (size_nonneg _))).mpr hs

/-! Euler bound for two charges. -/

def polar (x y : E) := Form.xy v s.i (s.g x) (s.g y)

def bill (x y : E) (b j : ℝ) (u : F L) :=
  s.a * (s.X y).dot (s.d.fd u) + b * (s.X x).dot (s.d.fd u) +
    2 * s.k * j * (s.polar x y).dot (s.d.fd u)

def right (y : E) (b : ℝ) : Side v Bool := (s.X y, fun _ ↦ b / 2)
def off (x y : E) (j : ℝ) : Side v Bool :=
  (s.polar x y, fun i ↦ if i then -j/2 else j/2)

def n (f : Bool → F L) : ℝ := (size (f true) ^ 2 + size (f false) ^ 2) / 2

theorem m_sq_le (f : Bool → F L) : M f ^ 2 ≤ n f := by
  rw [n, M, div_pow, size_sq_cadd, pair]
  linear_combination (sq_nonneg (dist (f true) (f false))) / 4

theorem adjust_eq (x y b j) (f : Bool → F L) :
    s.d.adjust s.e f (s.left x) (s.right y b) (s.off x y j) s.k =
      s.e (s.X x) (s.X y) + (s.bill x y b j (f true) + s.bill x y b (-j) (f false)) / 2
        + s.a * b * M f ^ 2 - s.k * j ^ 2 * (n f - M f ^ 2) := by
  simp only [Deg.adjust, Deg.cross, payment_apply, Fintype.sum_bool, pair_self,
    pair_comm (f false) (f true), bill, left, right, off, ite_true, Bool.false_eq_true, ite_false,
    show (0 : Euler v) (s.polar x y) (s.polar x y) = 0 from rfl, M, div_pow, size_sq_cadd, n]
  ring

theorem compatible (x y : E) {b j} (hb : 0 ≤ b) (hj : j ^ 2 ≤ s.a * b) :
    Compatible (s.left x) (s.right y b) (s.off x y j) s.k := by
  have hc : Coeff (fun _ : Bool ↦ s.a / 2) (fun _ ↦ b / 2)
      (fun i ↦ if i then -j/2 else j/2) := by
    refine ⟨fun _ ↦ (half_pos s.a_pos).le, fun _ ↦ div_nonneg hb (by norm_num), fun i ↦ ?_⟩
    split <;> linear_combination hj / 4
  simpa [left, right, off, X, polar, k] using
    (Compatible.mixed (v := v) ⟨s.i, s.g x⟩ ⟨s.i, s.g y⟩ hc)

theorem charge (x y : E) {b j}
    (hb : 0 ≤ b) (hj : j ^ 2 ≤ s.a * b) (hfew : s.k * j ^ 2 ≤ b/2)
    {f} (hf : ∀ i, s.d.Adm (f i)) :
    s.e (s.X x) (s.X y) + (s.bill x y b j (f true) + s.bill x y b (-j) (f false)) / 2
        - b * (n f + s.m x) / 2 ≤
      (s.X y).dot (s.d.fd (s.Q x f)) := by
  have h := s.hd.adjust_le hf (s.compatible x y hb hj)
  rw [adjust_eq, ← Q, (s.adm_Q x hf).fd_side, Fintype.sum_bool] at h
  simp only [right] at h
  linear_combination h + b * s.pair_Q_le x hf +
    (mul_le_mul_of_nonneg_right hfew (sub_nonneg.mpr (m_sq_le f)))

/-! Orthogonal rotations -/

def rot (c h : ℝ) (z : E × E) : E × E :=
  (c • z.1 + h • z.2, (-h) • z.1 + c • z.2)

def j (c h : ℝ) := c / (2 * h)
def b (c h : ℝ) := s.p + 2 * s.k * j c h ^ 2

theorem b_nn (c h) : 0 ≤ s.b c h := by
  have := s.p_pos
  have := s.k_pos
  unfold b; positivity

theorem few (c h) : s.k * j c h ^ 2 ≤ s.b c h / 2 := by
  unfold b
  linear_combination s.p_pos.le / 2

theorem j_sq_le (c h) : j c h ^ 2 ≤ s.a * s.b c h := by
  rw [a]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (half_pos s.k_pos).le) (s.b_nn c h))
  rw [p, ← div_eq_inv_mul, le_div_iff₀ (mul_pos (by norm_num) s.k_pos)]
  linear_combination 2 * s.few c h

theorem mix (r t : ℝ) (x y : E) (D : Form v) :
    (s.X (r • x + t • y)).dot D =
      r ^ 2 * (s.X x).dot D + t ^ 2 * (s.X y).dot D +
        2 * r * t * (s.polar x y).dot D := by
  simp only [X, polar, Form.sq_dot, Form.xy_dot, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [D.ev_comm _ (s.g y) (s.g x)]
  ring

variable {c h : ℝ}

private theorem bill_aux {α β γ k p : ℝ} (hh : h ≠ 0) (hc : c^2 + h^2 = 1) :
    let b := p + 2 * k * j c h ^ 2
    (p + k/2) * β + b * α + 2 * k * j c h * γ =
      (b + k/2) * (c^2 * α + h^2 * β + 2 * c * h * γ) +
      p * ((-h)^2 * α + c^2 * β + 2 * -h * c * γ) := by
  dsimp [j]
  field_simp
  grind

theorem bill_eq (z : E × E) (hh : h ≠ 0) (hc : c^2 + h^2 = 1) :
    s.bill z.1 z.2 (s.b c h) (j c h) (s.P (rot c h z).1) =
      (s.b c h + s.k / 2) * s.m (rot c h z).1 + s.p * s.dxy (rot c h z) := by
  rw [← P_cost, dxy]
  simp only [rot, mix]
  exact bill_aux hh hc

def charges (c h : ℝ) (z : E × E) (i : Bool) :=
  s.P (rot c (if i then h else -h) z).1

theorem adm_charges (c h : ℝ) (z : E × E) (i : Bool) :
    s.d.Adm (s.charges c h z i) := s.adm_P _

/-- Rotated expression evaluated at ±. -/
def side (b : ℝ) (z : E × E) :=
  (b / 2 + s.k / 2) * s.m z.1 + s.p * s.dxy z

/-- Lower expression, exact expectation. -/
def R (c h : ℝ) (z : E × E) :=
  s.e (s.X z.1) (s.X z.2) - s.b c h / 2 * s.m z.1 +
    (s.side (s.b c h) (rot c h z) + s.side (s.b c h) (rot c (-h) z)) / 2

/-- Pair estimate in the form used for Gaussian averaging. -/
theorem bound (hh : h ≠ 0) (hc : c^2 + h^2 = 1) (z : E × E) :
    s.R c h z ≤ (s.X z.2).dot (s.d.fd (s.Q z.1 (s.charges c h z))) := by
  refine le_trans (le_of_eq ?_) (s.charge z.1 z.2 (s.b_nn c h) (s.j_sq_le c h) (s.few c h)
    (s.adm_charges c h z))
  have hneg := s.bill_eq (c := c) z (neg_ne_zero.mpr hh) (by rwa [neg_sq])
  have jneg : j c (-h) = - j c h := by rw [j, j, mul_neg, div_neg]
  rw [show s.b c (-h) = s.b c h by rw [b, jneg, neg_sq, ← b], jneg] at hneg
  simp only [R, side, n, charges, ite_true, Bool.false_eq_true, ite_false]
  rw [s.bill_eq z hh hc, hneg]
  unfold m
  ring

/-- Regular upper bound. -/
def H (c h : ℝ) (z : E × E) :=
  size (s.P z.2) * (size (s.P z.1) +
    s.a * ((size (s.P (rot c h z).1) + size (s.P (rot c (-h) z).1))/2))

theorem le_H (hh : h ≠ 0) (hc : c^2 + h^2 = 1) (z : E × E) :
    s.R c h z ≤ s.H c h z := by
  have ha := s.adm_charges c h z
  refine (s.bound hh hc z).trans ((s.support _ (s.adm_Q z.1 ha)).trans ?_)
  refine mul_le_mul_of_nonneg_left ((s.size_Q_le z.1 ha).trans ?_) (size_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (M_le _) s.a_pos.le)

/-! Pointwise limit -/

open Filter Topology

variable [FiniteDimensional ℝ E]

theorem continuous_P : Continuous s.P :=
  (s.hd.continuous_opt_sq s.i).comp s.g.continuous_of_finiteDimensional

theorem eventually_R {J : Type} {l : Filter J} {c h : J → ℝ}
    (hc : Tendsto c l (𝓝 1)) (hh : Tendsto h l (𝓝 0))
    (he : ∀ᶠ j in l, h j ≠ 0 ∧ c j ^ 2 + h j ^ 2 = 1)
    (z : E × E) {r} (hr : (1 + s.a) * s.dxy z < r) :
    ∀ᶠ j in l, s.R (c j) (h j) z < r := by
  have ht : Tendsto (fun j ↦ s.Q z.1 (s.charges (c j) (h j) z)) l
      (𝓝 (dil (1+s.a) (s.P z.1))) := by
    rw [← s.Q_base]
    apply s.hd.tendsto_opt_side (fun _ ↦ s.adm_P z.1) (s.left_nn z.1)
      (.of_forall fun _ ↦ s.left_nn z.1) _ tendsto_const_nhds
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hh' : Tendsto (fun j ↦ if i then h j else -h j) l (𝓝 0) := by
      cases i
      · simpa using hh.neg
      · exact hh
    refine (s.continuous_P.tendsto _).comp ?_
    simpa [rot] using (hc.smul_const z.1).add (hh'.smul_const z.2)
  have hu := ht.eventually (s.hd.eventually_dot_lt (s.X_nn z.2)
    (s.hd.adm_dil (s.adm_P z.1) (1+s.a)) (r := r) (by
      rw [s.hd.fd_dil (add_nonneg zero_le_one s.a_pos.le), map_smul]
      exact hr))
  filter_upwards [hu, he] with j hj hj'
  exact (s.bound hj'.1 hj'.2 z).trans_lt (hj (s.adm_Q _ (s.adm_charges _ _ z)))

end SharpCalc
end
end OAI.NumberTheory.BSD.RADCOM.FrameBridge
