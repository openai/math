module

public import OAI.NumberTheory.BSD.C11.F.Cross
public import OAI.NumberTheory.BSD.C11.F.Rank.Polar
import OAI.NumberTheory.BSD.C11.F.Opt.Biquad
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.Tariff
open Frame2 (std)
open scoped Quaternion

local notation "Words" ι:max => Double (ι × Fin 2)

variable {ι : Type} (v : Score ι) (z : ι → ℍ)

/-- Score at a column. -/
def s (r : Fin 2 → ℝ) : Words ι →+ ℝ :=
  AddMonoidHom.mk' (fun L => Score.mixed z r L v)
    fun L K => by rw [map_add, LinearMap.add_apply]

abbrev x := s v z std.x
abbrev y := s v z std.y

/-- Score between columns (half cross term). -/
def b : Words ι →+ ℝ :=
  (1/2:ℝ) • (s v z (std.x + std.y) - x v z - y v z)

def xy (L : Words ι) : ℝ := x v z L * y v z L

def cost (β : ℝ) (L : Words ι) : ℝ := xy v z L - β * (b v z L)^2

lemma cost_zero (β : ℝ) : cost v z β 0 = 0 := by simp [cost, xy]

lemma b_apply (L : Words ι) :
    b v z L = (s v z (std.x + std.y) L - x v z L - y v z L) / 2 := by
  simp [b, div_eq_inv_mul]

lemma xy_plus (L H : Words ι) :
    xy v z (L+H) + xy v z (L-H) = 2 * xy v z L + 2 * xy v z H := by
  simp only [xy, map_add, map_sub]
  ring

/-- Double-channel mass (doubled, to match the letters). -/
def g (u : ι → ZI) := 2 * v z (fun i => u i)

lemma g_zero : g v z 0 = 0 := by
  change 2 * v z 0 = 0
  rw [QuadraticMap.map_zero, mul_zero]

lemma x_pair (u w) : x v z (std.pair u w) = g v z u :=
  (congrArg (· v) (std.mixed_pair_x u w z)).trans (Score.test_of_apply ..)

lemma y_pair (u w) : y v z (std.pair u w) = g v z w :=
  (congrArg (· v) (std.mixed_pair_y u w z)).trans (Score.test_of_apply ..)

lemma x_cross (u w) : x v z (std.cross u w) = 0 :=
  congrArg (· v) (std.mixed_cross_x u w z)

lemma y_cross (u w) : y v z (std.cross u w) = 0 :=
  congrArg (· v) (std.mixed_cross_y u w z)

section Q
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : QuadraticMap ℝ E ℝ)

lemma doubled_cross (u w : E) :
    IsQuad.cross (fun u => 2 * Q u) u w = 4 * Q.associated u w := by
  have e : 2 * Q.associated u w = Q (u+w) - Q u - Q w := by
    rw [two_mul]
    have h := Q.two_nsmul_associated ℝ
    rw [two_smul] at h
    exact congrArg (fun B => B u w) h
  unfold IsQuad.cross
  linear_combination -2 * e

lemma doubled_isQuad : IsQuad (fun u => 2 * Q u) where
  neg u := by rw [QuadraticMap.map_neg]
  cube u w t := by
    have e : IsQuad.cross (fun u => 2 * Q u) u (w+t) =
        IsQuad.cross (fun u => 2 * Q u) u w + IsQuad.cross (fun u => 2 * Q u) u t := by
      rw [doubled_cross, doubled_cross, doubled_cross, map_add, mul_add]
    unfold IsQuad.cross at e
    rw [← add_assoc] at e
    linear_combination e

end Q

def inc : (ι → ZI) →+ (ι → ℂ) :=
  AddMonoidHom.mk' (fun u i => u i) (fun _ _ => rfl)

lemma g_quad : IsQuad (g v z) := (doubled_isQuad (v z)).precomp inc

lemma b_diag (u) : b v z (std.cross u u) = g v z u := by
  have hs (u w) : s v z (std.x + std.y) (std.pair u w) = g v z (u + w) := by
    change Score.mixed z (std.x + std.y) (std.pair u w) v = _
    have e : std.x + std.y = (fun i => (((std.i + std.j) i : ℤ) : ℝ)) := by
      funext i; simp only [Frame2.x, Frame2.y, Pi.add_apply, Int.cast_add]
    rw [e, Frame2.mixed_pair, dotProduct_add, dotProduct_add, std.ai, std.aj,
      std.bi, std.bj, add_zero, zero_add, one_smul, one_smul, Score.test_of_apply, g]
  rw [b_apply, x_cross, y_cross, std.cross_pair, map_sub, map_add, hs, hs, hs,
    add_zero, zero_add, IsQuad.apply_add (g v z), (g_quad v z).cross_self, two_smul]
  ring

def J : (ι → ZI) →+ (ι → ZI) :=
  AddMonoidHom.mk' (ZI.I • ·) (smul_add _)

lemma J_sq (u : ι → ZI) : J (J u) = -u := by
  change ZI.I • ZI.I • u = -u
  rw [smul_smul, ZI.I_mul_I, neg_one_smul]

lemma inc_J (u : ι → ZI) : inc (J u) = Complex.I • inc u := rfl

lemma g_rot (hv : IsScore v) (u) : g v z (J u) = g v z u := by
  change 2 * v z (inc (J u)) = _
  rw [inc_J, hv.rot]
  rfl

/-- Convex price along a direction of zero product must be affine. -/
lemma affine (q : Words ι → ℝ) (hu : ∀ L, q L ≤ xy v z L) (H : Words ι)
    (hz : xy v z H = 0)
    (hp : ∀ L, 2 * q L ≤ q (L+H) + q (L-H)) (L : Words ι) :
    2 * q L = q (L+H) + q (L-H) := by
  have hc (L : Words ι) :
      (xy v z (L+H) - q (L+H)) + (xy v z (L-H) - q (L-H)) ≤ 2 * (xy v z L - q L) := by
    rw [sub_add_sub_comm, xy_plus, hz, mul_zero, add_zero, mul_sub]
    exact sub_le_sub_left (hp L) _
  have hm := Second.constant (fun L => sub_nonneg.mpr (hu L)) hc
  have hn := (hm (L-H)).symm
  rw [sub_add_cancel] at hn
  linear_combination hm L + hn - xy_plus v z L H - 2 * hz

variable (q : Words ι → ℝ)

/-- Quadratic remainder. -/
def T (L : Words ι) := xy v z L - (q L + q (-L))/2

variable [Fintype ι]

structure Sound (β : ℝ) : Prop where
  nonneg : 0 ≤ β
  zero : q 0 = 0
  bound (L) : q L ≤ cost v z β L
  pic (L K : Words ι) : L.pic = K.pic → q L = q K
  pencil (L u) : 2 * q L = q (L + .of u) + q (L - .of u)

omit [Fintype ι] in
lemma T_neg (L : Words ι) : T v z q (-L) = T v z q L := by
  unfold T xy
  rw [map_neg, map_neg, neg_mul_neg, neg_neg, add_comm]

namespace Sound

variable {v z q} {β : ℝ} (h : Sound v z q β)
include h

lemma square (L : Words ι) : β * (b v z L)^2 ≤ T v z q L := by
  have hp := h.bound L
  have hn := h.bound (-L)
  unfold T xy
  unfold cost xy at hp hn
  rw [map_neg, map_neg, map_neg, neg_mul_neg, neg_sq] at hn
  linear_combination (hp + hn) / 2

lemma T_nonneg (L) : 0 ≤ T v z q L :=
  (mul_nonneg h.nonneg (sq_nonneg _)).trans (h.square L)

lemma T_zero : T v z q 0 = 0 := by simp [T, xy, h.zero]

lemma T_diff (L : Words ι) (u) :
    T v z q (L + .of u) + T v z q (L - .of u) =
    2 * T v z q L + 2 * xy v z (.of u) := by
  unfold T
  rw [sub_add_sub_comm, xy_plus, neg_add, neg_sub', ← add_div,
    add_add_add_comm (q _) _ _ _, ← h.pencil]
  rw [← sub_eq_add_neg, add_comm (q (-L - _)), sub_neg_eq_add, ← h.pencil]
  ring

lemma quad : IsQuad (T v z q) := by
  refine Second.isQuad h.T_nonneg h.T_zero (T_neg v z q) fun P hgood hneg hadd L => ?_
  induction L using FreeAbelianGroup.induction_on with
  | zero => exact hgood _ Second.good_zero
  | of u =>
      have hd (a : Words ι) :
          Second.dd (.of u) (T v z q) a = 2 * xy v z (.of u) := by
        rw [← add_sub_cancel_right a (.of u), Second.dd_sub, h.T_diff,
          add_sub_cancel_left]
      exact hgood _ fun A B => (hd A).trans (hd B).symm
  | neg _ ih => exact hneg _ ih
  | add _ _ ih jh => exact hadd _ _ ih jh

lemma T_cross (u w) : T v z q (std.cross u w) = g v z u * g v z w := by
  have md (L) (a b) :
      T v z q (L + std.pair a b) + T v z q (L - std.pair a b) =
        2 * T v z q L + 2 * (g v z a * g v z b) := by
    rw [← x_pair v z a b, ← y_pair v z a b]
    exact h.T_diff ..
  have left := Second.constant h.T_nonneg
    (fun L => (md L u 0).trans_le (by rw [g_zero, mul_zero, mul_zero, add_zero]))
  have right := Second.constant h.T_nonneg
    (fun L => (md L 0 w).trans_le (by rw [g_zero, zero_mul, mul_zero, add_zero]))
  rw [← left, ← right, std.cross_pair, add_assoc, sub_add_cancel]
  have eq := md 0 u w
  rw [zero_add, zero_sub, T_neg, h.T_zero] at eq
  linear_combination eq / 2

lemma T_rel {L K : Words ι} (hx : x v z L = x v z K)
    (hy : y v z L = y v z K) (hp : L.pic = K.pic) :
    T v z q L = T v z q K := by
  unfold T xy
  rw [hx, hy, h.pic _ _ hp, h.pic (-L) (-K) (by rw [map_neg, map_neg, hp])]

lemma cross_rel {L K : Words ι} (S : Words ι) (hx : x v z L = x v z K)
    (hy : y v z L = y v z K) (hp : L.pic = K.pic) :
    IsQuad.cross (T v z q) L S = IsQuad.cross (T v z q) K S := by
  rw [IsQuad.cross, IsQuad.cross, h.T_rel hx hy hp,
    h.T_rel (L := L+S) (K := K+S) (by rw [map_add, map_add, hx])
      (by rw [map_add, map_add, hy]) (by rw [map_add, map_add, hp])]

end Sound

open AG

variable [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI]
  {v z q} {β : ℝ}

lemma Sound.rect (h : Sound v z q β) (hv : IsScore v) :
    Rectangle (fun a b c d =>
      IsQuad.cross (T v z q) (std.cross a b) (std.cross c d)) (g v z) J where
  symm _ _ _ _ := IsQuad.cross_comm ..
  add₁ _ _ _ _ _ := by
    rw [← h.quad.cross_add_left]
    exact h.cross_rel _ (by simp [x_cross]) (by simp [y_cross])
      (by rw [map_add, Frame2.pic_cross_add_left])
  add₂ _ _ _ _ _ := by
    rw [← h.quad.cross_add_left]
    exact h.cross_rel _ (by simp [x_cross]) (by simp [y_cross])
      (by rw [map_add, Frame2.pic_cross_add_right])
  diag _ _ := by rw [h.quad.cross_self, h.T_cross, mul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
  rot _ _ _ _ := h.cross_rel _ (by simp [x_cross]) (by simp [y_cross])
    (Frame2.pic_cross_rot ..)
  JJ := J_sq
  turn := g_rot v z hv
  quad := g_quad v z

end OAI.NumberTheory.BSD.C11.Tariff

namespace OAI.NumberTheory.BSD.C11

variable {κ : Type} [Fintype κ]

section Bessel

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (Q : QuadraticMap ℝ E ℝ)
  (j : E →ₗ[ℝ] E)

/-- The trace bound obtained from testing the diagonal sum.
Defined for a list of arbitrary vectors. -/
def TraceBound (β : ℝ) (u : κ → E) : Prop :=
  β * (∑ i, Q (u i))^2 ≤
    2 * ∑ i, ∑ k, ((Q.associated (u i) (u k))^2 +
      (Q.associated (j (u i)) (u k))^2)

lemma traceBound_of_cross (β : ℝ) (u : κ → E)
    (h : 2 * (β * (∑ i, 2 * Q (u i))^2) ≤
      ∑ i, ∑ k, ((IsQuad.cross (fun x => 2 * Q x) (u i) (u k))^2 +
        (IsQuad.cross (fun x => 2 * Q x) (j (u i)) (u k))^2)) :
    TraceBound Q j β u := by
  simp only [Tariff.doubled_cross, mul_pow, ← mul_add, ← Finset.mul_sum] at h
  unfold TraceBound
  linear_combination h / 8

lemma TraceBound.smul {β : ℝ} {u : κ → E}
    (h : TraceBound Q j β u) (c : ℝ) : TraceBound Q j β (c • u) := by
  have hs x y :
      (Q.associated (c • x) (c • y))^2 = (c^2)^2 * (Q.associated x y)^2 := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, mul_pow, ← sq]
  simp only [TraceBound, Pi.smul_apply, map_smul j, hs, ← mul_add, Q.map_smul, smul_eq_mul,
    ← Finset.mul_sum]
  rw [← sq, mul_pow, mul_left_comm β, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma quad_bessel [DecidableEq κ] (hn : ∀ x, 0 ≤ Q x)
    (u : κ → E)
    (ho : ∀ i k, Q.associated (u i) (u k) = if i = k then 1 else 0)
    (x : E) :
    ∑ i, (Q.associated x (u i))^2 ≤ Q x := by
  let B := Q.associated
  let v := x - ∑ i, B x (u i) • u i
  have hv (i) : B v (u i) = 0 := by
    unfold v
    rw [QuadraticMap.associated_isSymm, map_sub, map_sum]
    simp only [B, map_smul, ho, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [QuadraticMap.associated_isSymm, sub_self]
  have hB y : B y v = B y x - ∑ i, B x (u i) * B y (u i) := by
    unfold v
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have h : 0 ≤ B v v := (hn v).trans_eq (Q.associated_eq_self_apply ℝ v).symm
  rw [hB, QuadraticMap.associated_isSymm, hB] at h
  simpa only [hv, mul_zero, Finset.sum_const_zero, sub_zero, B,
    QuadraticMap.associated_eq_self_apply, ← sq, sub_nonneg] using h

lemma TraceBound.orthogonal [DecidableEq κ] {β : ℝ} {u : κ → E}
    (h : TraceBound Q j β u)
    (hn : ∀ x, 0 ≤ Q x) (hj : ∀ x, Q (j x) = Q x)
    (ho : ∀ i k, Q.associated (u i) (u k) = if i = k then 1 else 0) :
    β * (Fintype.card κ : ℝ)^2 ≤ 4 * Fintype.card κ := by
  have hd (i) : Q (u i) = 1 := by
    rw [← Q.associated_eq_self_apply ℝ, ho, ite_eq_left rfl]
  unfold TraceBound at h
  simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [show (4:ℝ) * Fintype.card κ = 2 * (∑ _ : κ, (1 + 1:ℝ)) by simp; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  rw [Finset.sum_add_distrib]
  exact (add_le_add (quad_bessel Q hn u ho _) (quad_bessel Q hn u ho _)).trans_eq
    (by rw [hj, hd])

end Bessel

lemma traceBound_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : QuadraticMap ℝ E ℝ) (j : E →ₗ[ℝ] E) (β : ℝ) :
    IsClosed {u : κ → E | TraceBound Q j β u} := by
  unfold TraceBound
  apply isClosed_le
  · exact continuous_const.mul ((continuous_finsetSum _ (fun i _ =>
      continuous_const.quad_app (continuous_apply i))).pow 2)
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun k _ =>
        ((continuous_const.quad_assoc (continuous_apply i) (continuous_apply k)).pow 2).add
        ((continuous_const.quad_assoc
          (j.continuous_of_finiteDimensional.comp (continuous_apply i))
          (continuous_apply k)).pow 2))

namespace Tariff
open Frame2 (std)
open AG
open scoped Quaternion

variable {ι : Type} [Fintype ι]

def turn : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := Complex.I • LinearMap.id

lemma traceBound_gauss (Q : QuadraticMap ℝ (ι → ℂ) ℝ) (β : ℝ)
    (h : ∀ u : κ → ι → ZI, TraceBound Q turn β (fun i => inc (u i)))
    (u : κ → ι → ℂ) : TraceBound Q turn β u := by
  refine gaussInduction (p := fun u => TraceBound Q turn β
    (fun i k => u (i,k))) (fun p : κ × ι => u p.1 p.2) ?_ ?_ ?_
  · exact (traceBound_closed Q turn β).preimage
      (continuous_pi fun i => continuous_pi fun k => continuous_apply (i,k))
  · exact fun y => h (fun i k => y (i,k))
  · exact fun c _ x hx => TraceBound.smul Q turn hx c

variable [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI]
  {v : Score ι} {z : ι → ℍ} {β : ℝ} {q : Double (ι × Fin 2) → ℝ}

lemma Sound.traceBound (h : Sound v z q β) (hv : IsScore v)
    (u : κ → ι → ℂ) : TraceBound (v z) turn β u := by
  refine traceBound_gauss (v z) β (fun w => traceBound_of_cross _ _ _ _ ?_) u
  have h' := diagonal_test h.quad h.T_nonneg h.square (b_diag v z) (h.rect hv) w
  exact h'

/-- Rank bound from tariffs at all probes. -/
theorem rank_of_tariffs (a : ℕ) (ha : 0 < a) (hv : IsScore v)
    (h : ∀ z, ∃ q, Sound v z q (a : ℝ)⁻¹) :
    Score.BoundedRank a v := by
  intro z n u ho
  obtain ⟨q,hq⟩ := h z
  have hb := TraceBound.orthogonal _ _ (hq.traceBound hv u) (hv.nonneg z) (hv.rot z) ho
  rw [Fintype.card_fin, inv_mul_le_iff₀ (by positivity), sq, ← mul_assoc,
    mul_comm (a:ℝ) 4] at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact_mod_cast (le_of_mul_le_mul_right hb (by positivity))

end Tariff
end OAI.NumberTheory.BSD.C11
