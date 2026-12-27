module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Legendre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic

/-!
# Separation by Legendre parameters

Two points have the same s iff their lattices, marked with
O and ±R, agree up to homothety.
In matrix terms they are in the same orbit under the subgroup of
SL(2,ℤ) with b divisible by 4 and c even.

Proof using recognition of lattice via Weierstrass coefficients
and recognition of marked points via ℘.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P6.CAL.X

open Modular.GF Ell UpperHalfPlane
open scoped MatrixGroups

/-- Rows of the lattice map scaling by k. -/
structure Rows (τ τ' : ℍ) (k : ℂ) (a b c d : ℤ) : Prop where
  top : k * (τ : ℂ) = a * (τ' : ℂ) + b
  bot : k = c * (τ' : ℂ) + d

structure Move (τ τ' : ℍ) (k : ℂ) (a b c d : ℤ) : Prop
    extends Rows τ τ' k a b c d where
  det : a*d - b*c = 1

variable {τ τ' : ℍ} {k : ℂ} {a b c d : ℤ}

namespace Rows

lemma old (h : Rows τ τ' k a b c d) :
    cl τ' (k*O) = cl τ' O ↔ 2 ∣ c ∧ ¬2 ∣ d := by
  rw [cl_eq_frac τ' 2 c (d-1) _ _ (by rw [O,h.bot]; push_cast; ring)]
  omega

lemma fresh (h : Rows τ τ' k a b c d) :
    cl τ' (k*N τ) = cl τ' (N τ') ↔ ¬2 ∣ a ∧ 2 ∣ b := by
  rw [cl_eq_frac τ' 2 (a-1) b _ _ (by unfold N; rw [← mul_div_assoc,h.top]; push_cast; ring)]
  omega

lemma half (h : Rows τ τ' k a b c d) :
    cl τ' (k*R τ) = cl τ' (R τ') ∨ cl τ' (k*R τ) = -cl τ' (R τ') ↔
      ¬2 ∣ a ∧ 4 ∣ b := by
  rw [← map_neg,
    cl_eq_frac τ' 4 (a-1) b _ _ (by unfold R; rw [← mul_div_assoc,h.top]; push_cast; ring),
    cl_eq_frac τ' 4 (a+1) b _ _ (by unfold R; rw [← mul_div_assoc,h.top]; push_cast; ring)]
  omega

lemma sends (h : Rows τ τ' k a b c d) (ha : ¬2 ∣ a) (hb : 4 ∣ b)
    (hc : 2 ∣ c) (hd : ¬2 ∣ d) : Sends τ τ' k :=
  ⟨h.old.mpr ⟨hc,hd⟩, h.half.mpr ⟨ha,hb⟩⟩

end Rows

lemma move_of_sl (γ : SL(2,ℤ)) (τ' : ℍ) :
    Move (γ • τ') τ' (den γ τ') (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) where
  top := by
    rw [coe_specialLinearGroup_apply]
    simp
    rw [← den_apply,mul_div_cancel₀ _ (den_nz _ _)]
  bot := den_apply ..
  det := by simpa only [Matrix.det_fin_two] using γ.property

namespace Move

def sl (h : Move τ τ' k a b c d) : SL(2,ℤ) :=
  ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using h.det⟩

lemma denom (h : Move τ τ' k a b c d) : den h.sl τ' = k :=
  (den_apply ..).trans h.bot.symm

lemma ne (h : Move τ τ' k a b c d) : k ≠ 0 :=
  h.denom ▸ den_nz _ _

lemma smul (h : Move τ τ' k a b c d) : h.sl • τ' = τ := by
  apply UpperHalfPlane.ext
  apply mul_left_cancel₀ h.ne
  nth_rw 1 [← h.denom]
  exact (move_of_sl h.sl τ').top.trans h.top.symm

lemma zero_iff (h : Move τ τ' k a b c d) (z : ℂ) :
    cl τ' (k*z) = 0 ↔ cl τ z = 0 := by
  have e := lat_div (z := k*z) (τ := τ') h.sl
  rwa [h.denom, mul_div_cancel_left₀ _ h.ne, h.smul, ← cl_zero, ← cl_zero, iff_comm] at e

lemma slash (h : Move τ τ' k a b c d) (z : ℂ) :
    x τ z = k^2 * x τ' (k*z) := by
  have e := x_slash h.sl τ' (k*z)
  rwa [h.denom,h.smul,mul_div_cancel_left₀ _ h.ne] at e

lemma odd (h : Move τ τ' k a b c d) (hc : 2 ∣ c) : (¬ 2 ∣ a) ∧ ¬ 2 ∣ d := by
  have g : ¬ 2 ∣ a*d := fun e =>
    (by decide : ¬ (2:ℤ) ∣ 1) (h.det ▸ dvd_sub e (dvd_mul_of_dvd_right hc b))
  exact ⟨fun ha => g (dvd_mul_of_dvd_left ha d), fun hd => g (dvd_mul_of_dvd_right hd a)⟩

lemma carries (h : Move τ τ' k a b c d) (hb : 4 ∣ b) (hc : 2 ∣ c) : Sends τ τ' k :=
  h.sends (h.odd hc).1 hb hc (h.odd hc).2

lemma s_eq_iff (h : Move τ τ' k a b c d) (hb : 2 ∣ b) (hc : 2 ∣ c) :
    s τ = s τ' ↔ 4 ∣ b := by
  obtain ⟨ha,hd⟩ := h.odd hc
  have hR (τ : ℍ) := (quarter_away τ (dbl_R τ) (half_O τ)).regular
  have top (z) : diff τ (N τ) z = k^2 * diff τ' (N τ') (k*z) := by
    rw [diff,h.slash,h.slash,x_congr (h.fresh.mpr ⟨ha,hb⟩),diff,mul_sub]
  rw [s,s,u,u,top,top,mul_div_mul_left _ _ (pow_ne_zero _ h.ne),
    show diff τ' (N τ') (k*O) = diff τ' (N τ') O by
      rw [diff,diff,x_congr (h.old.mpr ⟨hc,hd⟩)],
    neg_inj, div_left_inj' (den_ne τ'), diff,diff,sub_left_inj,
    x_eq_iff ((h.zero_iff _).not.mpr (hR τ)) (hR τ'), h.half,
    and_iff_right ha]

lemma s_eq (h : Move τ τ' k a b c d) (hb : 4 ∣ b) (hc : 2 ∣ c) :
    s τ = s τ' :=
  (h.s_eq_iff (by omega) hc).mpr hb

end Move

variable (τ)

lemma ne_xNO : x τ (N τ) ≠ x τ O :=
  Ne.symm (sub_ne_zero.mp (den_ne τ))

lemma coef_A {D} (h : Half τ D) (e : cl τ D ≠ cl τ (N τ)) :
    A τ = -(x τ (N τ) ^ 2 + x τ (N τ) * x τ D + x τ D ^ 2) := by
  apply mul_left_cancel₀ ((half_N τ).diff_ne ⟨h.ne,e⟩)
  unfold diff
  linear_combination h.cubic - (half_N τ).cubic

lemma sum_zero : x τ (N τ) + x τ O + x τ (T τ) = 0 := by
  apply mul_left_cancel₀ ((half_O τ).diff_ne ⟨(half_T τ).ne,ne_TO τ⟩)
  unfold diff
  linear_combination coef_A τ (half_T τ) (ne_TN τ) - coef_A τ (half_O τ) (ne_NO τ).symm

lemma factor (v : ℂ) :
    v^3 + A τ * v + B τ = (v - x τ (N τ)) * (v - x τ O) * (v - x τ (T τ)) := by
  linear_combination
    (half_N τ).cubic +
    (v - x τ (N τ)) * coef_A τ (half_O τ) (ne_NO τ).symm +
    (v - x τ (N τ)) * (v - x τ O) * sum_zero τ

variable {τ}

lemma scaled (e : lam τ = lam τ') :
    ∃ k : ℂ,
      A τ = k^4 * A τ' ∧ B τ = k^6 * B τ' ∧
      x τ O = k^2 * x τ' O ∧ x τ (N τ) = k^2 * x τ' (N τ') := by
  obtain ⟨k,hk⟩ : ∃ k : ℂ, k^2 = diff τ (N τ) O / diff τ' (N τ') O := by
    refine ⟨(diff τ (N τ) O / diff τ' (N τ') O) ^ (2 : ℂ)⁻¹, ?_⟩
    rw [← Complex.cpow_nat_mul]; norm_num
  have ho := ((eq_div_iff (den_ne τ')).mp hk).symm
  have ht : diff τ (N τ) (T τ) = k^2 * diff τ' (N τ') (T τ') := by
    have id (τ) : diff τ (N τ) (T τ) = lam τ * diff τ (N τ) O :=
      (div_mul_cancel₀ _ (den_ne τ)).symm
    rw [id,id,ho,e,mul_left_comm]
  unfold diff at ho ht
  have hn : x τ (N τ) = k^2 * x τ' (N τ') := by
    linear_combination (sum_zero τ - k^2 * sum_zero τ' - ho - ht) / 3
  have ho' : x τ O = k^2 * x τ' O := by linear_combination ho+hn
  have ha : A τ = k^4 * A τ' := by
    rw [coef_A τ (half_O τ) (ne_NO τ).symm, coef_A τ' (half_O τ') (ne_NO τ').symm,
      ho',hn]
    ring
  refine ⟨k,ha,?_,ho',hn⟩
  have h := (half_O τ).cubic
  rw [ho',ha] at h
  linear_combination h - k^6 * (half_O τ').cubic

lemma separates (e : s τ = s τ') :
    ∃ k a b c d, Move τ τ' k a b c d ∧ 4 ∣ b ∧ 2 ∣ c := by
  obtain ⟨k,ha,hb,ho,hn⟩ := scaled (τ := τ) (τ' := τ') (by rw [← s_sq,← s_sq,e])
  obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, Move τ τ' k a b c d := by
    obtain ⟨γ,rfl,rfl⟩ := Ell.separate ha hb
    exact ⟨_,_,_,_,move_of_sl _ _⟩
  have flag {D D'} (d : Half τ D) (d' : Half τ' D')
      (e : x τ D = k^2 * x τ' D') : cl τ' (k*D) = cl τ' D' := by
    rwa [h.slash,mul_right_inj' (pow_ne_zero _ h.ne),
      x_eq_iff ((h.zero_iff _).not.mpr d.ne) d'.ne,d'.neg_eq,or_self] at e
  have hc := (h.old.mp (flag (half_O τ) (half_O τ') ho)).1
  have hb' := (h.fresh.mp (flag (half_N τ) (half_N τ') hn)).2
  exact ⟨_,_,_,_,_,h,(h.s_eq_iff hb' hc).mp e,hc⟩

end BSD.P6.CAL.X
end

/-!
# A short chain into the cubic

Let z_j = 2^j 4z, t_j = s(z_j)(1+s(z_{j+1}))/2. Then
t_j² = s(z_{j+1}) and t₀² = 2t₁/(1+t₁²).
This explicitly maps ℍ to y²=x³+4x.

Equality of images is exactly Γ₀(32)-equivalence:
s separates lattices with their marks; pass from j=2
backwards through the chain at j=1,0.

At the CM point we find the image explicitly.
-/

@[expose] public noncomputable section

namespace BSD.P6.CAL.X

open UpperHalfPlane Lift

def rung (j : ℕ) (z : ℍ) : ℍ :=
  ⟨2^j * (4*(z : ℂ)), by
    have : (2 : ℂ)^j * (4*(z : ℂ)) = (((2:ℝ)^j*4 : ℝ) : ℂ) * z := by push_cast; ring
    rw [this,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_pos (by positivity) z.im_pos⟩

lemma rung_val (j : ℕ) (z : ℍ) : (rung j z : ℂ) = 2^j * (4*z) := rfl

def t (j : ℕ) (z : ℍ) : ℂ :=
  s (rung j z) * (1 + s (rung (j+1) z)) / 2

def xx (z : ℍ) := 2 / t 1 z
def yy (z : ℍ) := 4 / (t 1 z * t 0 z)

lemma t_sq (j : ℕ) (z : ℍ) : t j z ^ 2 = s (rung (j+1) z) := by
  have h := lower_lambda (rung (j+1) z) (rung j z) (by rw [rung_val,rung_val]; ring)
  rw [t,div_pow,mul_pow,s_sq,h,div_mul_cancel₀ _ (pow_ne_zero _ (one_plus_s _))]
  ring

lemma t_ne (j : ℕ) (z : ℍ) : t j z ≠ 0 :=
  div_ne_zero (mul_ne_zero (s_ne_zero _) (one_plus_s _)) (by norm_num)

variable (z : ℍ)

lemma link : t 0 z ^ 2 * (1 + t 1 z ^ 2) = 2 * t 1 z := by
  rw [t_sq,t_sq,t]
  ring

lemma cubic : yy z ^ 2 = xx z ^ 3 + 4*xx z := by
  rw [yy,xx]
  field_simp [t_ne]
  linear_combination -8 * link z

lemma yy_ne : yy z ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (t_ne _ _) (t_ne _ _))

lemma xx_ne : xx z ^ 2 ≠ 4 := by
  rw [xx, div_pow, Ne, div_eq_iff (pow_ne_zero _ (t_ne 1 z)), t_sq]
  intro e
  exact s_sub_one _ (by linear_combination -e/4)

variable {z} {w : ℍ}

lemma xy_iff : xx z = xx w ∧ yy z = yy w ↔
    s (rung 0 z) = s (rung 0 w) ∧ s (rung 1 z) = s (rung 1 w) ∧
      s (rung 2 z) = s (rung 2 w) := by
  have inj {a b c : ℂ} (h : a ≠ 0) : a / b = a / c ↔ b = c := by
    rw [div_eq_mul_inv,div_eq_mul_inv, mul_right_inj' h, inv_inj]
  rw [xx,xx,yy,yy,inj (by norm_num), inj (by norm_num)]
  constructor
  · rintro ⟨h1,e⟩
    rw [h1,mul_right_inj' (t_ne 1 w)] at e
    have h1' := (t_sq 0 z).symm.trans ((congrArg (·^2) e).trans (t_sq 0 w))
    refine ⟨?_, h1', (t_sq 1 z).symm.trans ((congrArg (·^2) h1).trans (t_sq 1 w))⟩
    rwa [t,t,h1',div_left_inj' (by norm_num), mul_left_inj' (one_plus_s _)] at e
  · rintro ⟨h0,h1,h2⟩
    simp [t,h0,h1,h2]

/-! ## Separation

Moving between scales just conjugates the integer matrix,
when the off-diagonal entries have suitable divisibility.
-/

lemma rung_succ (j : ℕ) (z : ℍ) : (rung (j+1) z : ℂ) = 2 * rung j z := by
  rw [rung_val,rung_val]; ring

lemma rung_zero (z : ℍ) : (rung 0 z : ℂ) = 4 * z := by rw [rung_val]; ring

lemma move_scale {n a b c d : ℤ} (hn : n ≠ 0) {z' w' : ℍ}
    (hz : (z' : ℂ) = n*z) (hw : (w' : ℂ) = n*w) {k : ℂ} :
    Move z' w' k a (n*b) c d ↔ Move z w k a b (n*c) d := by
  constructor
  · intro h
    have ht := h.top
    rw [hz,hw,Int.cast_mul] at ht
    exact
      { top := by
          apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hn)
          linear_combination ht
        bot := by rw [h.bot,hw,Int.cast_mul]; ring
        det := by linear_combination h.det }
  · intro h
    exact
      { top := by rw [hz,hw,Int.cast_mul]; linear_combination (n:ℂ) * h.top
        bot := by rw [h.bot,hw,Int.cast_mul]; ring
        det := by linear_combination h.det }

section
variable {a b c d : ℤ} {k : ℂ}

lemma step (j : ℕ) :
    Move (rung (j+1) z) (rung (j+1) w) k a (2*b) c d ↔
    Move (rung j z) (rung j w) k a b (2*c) d :=
  move_scale (by decide) (by rw [rung_succ]; norm_num) (by rw [rung_succ]; norm_num)

lemma initial :
    Move (rung 0 z) (rung 0 w) k a (4*b) c d ↔
    Move z w k a b (4*c) d :=
  move_scale (by decide) (by rw [rung_zero]; norm_num) (by rw [rung_zero]; norm_num)
end

lemma lands_iff : Lands w z ↔ ∃ k a b c d, Move z w k a b c d ∧ 32 ∣ c := by
  constructor
  · rintro ⟨γ, hg, rfl⟩
    exact ⟨_,_,_,_,_, move_of_sl γ w, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (CongruenceSubgroup.Gamma0_mem.mp hg)⟩
  · rintro ⟨k,a,b,c,d,h,hc⟩
    exact ⟨h.sl, CongruenceSubgroup.Gamma0_mem.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc), h.smul⟩

lemma xy_lands : xx z = xx w ∧ yy z = yy w ↔ Lands z w := by
  rw [xy_iff, show Lands z w ↔ Lands w z from ⟨Lands.symm,Lands.symm⟩, lands_iff]
  constructor
  · rintro ⟨e0,e1,e2⟩
    obtain ⟨k,a,b₂,c,d,h2,hb2,hc⟩ := separates e2
    obtain ⟨b₁,rfl⟩ : 2 ∣ b₂ := by omega
    have h1 := (step 1).mp h2
    have hb1 := (h1.s_eq_iff (by omega) (by omega)).mp e1
    obtain ⟨b₀,rfl⟩ : 2 ∣ b₁ := by omega
    have h0 := (step 0).mp h1
    obtain ⟨b,rfl⟩ := (h0.s_eq_iff (by omega) (by omega)).mp e0
    exact ⟨_,_,_,_,_,initial.mp h0, by omega⟩
  · rintro ⟨k,a,b,c',d,h,hc⟩
    obtain ⟨c,e⟩ := hc
    rw [show c' = 4*(2*(2*(2*c))) by omega] at h
    have h0 := initial.mpr h
    have h1 := (step 0).mpr h0
    have h2 := (step 1).mpr h1
    refine ⟨h0.s_eq ?_ ?_, h1.s_eq ?_ ?_, h2.s_eq ?_ ?_⟩ <;> omega

/-! ## The CM point

Multiplication by the quadratic integer root identifies each
two consecutive marked lattices of our chain. Accordingly s
coincides along the chain. We don't need to resolve which conjugate
CM value occurs on the curve.
-/

lemma cm_top (j : ℕ) :
    root * rung j cm = -3 * rung (j+1) cm - 2^j * (4:ℂ) := by
  have h : root * (cm:ℂ) = -6 * cm - 1 := by
    have t : (-6-root)*(cm:ℂ) = 1 := mul_inv_cancel₀ Lift.eta_ne_zero
    linear_combination -t
  rw [rung_val,rung_val,pow_succ]
  linear_combination ((2:ℂ)^j * 4) * h

lemma cm_bot : root = 32 * (cm:ℂ) + 5 := by
  rw [← sub_eq_iff_eq_add, coe_cm, ← div_eq_mul_inv, eq_div_iff Lift.eta_ne_zero, Lift.eta]
  linear_combination -root_sq

lemma cm_zero :
    Move (rung 0 cm) (rung 1 cm) root (-3) (-4) 4 5 where
  top := by simpa [sub_eq_add_neg] using cm_top 0
  bot := by rw [cm_bot,rung_val]; push_cast; ring
  det := rfl

lemma cm_one :
    Move (rung 1 cm) (rung 2 cm) root (-3) (-8) 2 5 where
  top := by push_cast; rw [cm_top]; ring
  bot := by rw [cm_bot,rung_val]; push_cast; ring
  det := rfl

lemma s_eq_cm : s (rung 0 cm) = s (rung 1 cm) :=
  cm_zero.s_eq (by decide) (by decide)

lemma t_eq_cm : t 0 cm = t 1 cm := by
  rw [t,t,s_eq_cm,cm_one.s_eq (by decide) (by decide)]

lemma t_cm_sq : t 0 cm ^ 2 + t 0 cm + 2 = 0 := by
  have h := link cm
  rw [← t_eq_cm] at h
  have ne : t 0 cm ≠ 1 := fun e =>
    s_sub_one _ (by rw [← t_sq 0 cm,e];ring)
  apply mul_left_cancel₀ (mul_ne_zero (t_ne 0 cm) (sub_ne_zero.mpr ne))
  linear_combination h

lemma xy_cm : xx cm ^ 2 + xx cm + 2 = 0 ∧ yy cm = xx cm ^ 2 := by
  rw [xx,yy,← t_eq_cm]
  constructor
  · field_simp [t_ne]
    linear_combination 2*t_cm_sq
  rw [div_pow, ← sq]; norm_num

end BSD.P6.CAL.X

end
end OAI.NumberTheory.BirchSwinnertonDyer
