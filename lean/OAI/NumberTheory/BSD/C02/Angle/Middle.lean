module
public import OAI.NumberTheory.BSD.C02.Angle.Stamp

import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open scoped RealInnerProductSpace
open RankCircuits Momentum MeasureTheory

/-- Parameters for the middle pattern on a single box. -/
structure Midbox where
  /-- Far site. -/
  far : Plane
  /-- Near site. -/
  near : Plane
  /-- Test at zero. -/
  u : Plane → ℝ

namespace Midbox
variable (m : Midbox)

def mail : Mail :=
  .join (.join (.hold m.far) (.hold m.near)) (.mark 0 m.u)

def low (q : Plane) : ℝ :=
  max ⟪m.far,q⟫ ⟪m.near,q⟫

lemma mail_low (q) : m.mail.low q = max (m.low q) 0 := by
  simp [mail, Mail.low, low]

lemma mail_high (q) : m.mail.high q = max (m.low q) (m.u q)⁺ := by
  simp [mail, Mail.high, low]

@[simps]
def dil (ρ : ℝ) : Midbox where
  far := ρ • m.far
  near := ρ • m.near
  u := fun q => ρ * m.u q

lemma low_dil {ρ} (hρ : 0 ≤ ρ) (q) : (m.dil ρ).low q = ρ * m.low q := by
  rw [low, dil_far, dil_near, real_inner_smul_left, real_inner_smul_left, ← mul_max_of_nonneg _ _ hρ]
  rfl

end Midbox

lemma origin_inner (R : Turn) (J d : ℝ) (q) :
    ⟪origin R J d, q⟫ = eps J * (d * (R.symm q).snd) := by
  rw [origin, LinearIsometryEquiv.inner_map_eq_flip,
    WithLp.prod_inner_apply]
  simp
  ring

lemma site_inner (R : Turn) (J d k : ℝ) (q) :
    ⟪site R J d k, q⟫ = (eps J - k) * (d * (R.symm q).snd) := by
  rw [site, inner_add_left, origin_inner,
    LinearIsometryEquiv.inner_map_eq_flip,
    WithLp.prod_inner_apply]
  simp
  ring

private lemma loSandwich {e k : ℝ} (hk : 0 ≤ k) (hke : k ≤ e) (he : e ≤ 1) (z : ℝ) :
    let a := e * z
    let f := (e - 1) * z
    let t := (e - k) * z
    let m := max f t
    0 ≤ m ∧ m ∈ Set.uIcc a f ∧ t ∈ Set.uIcc a m ∧ max m a = max f a := by
  simp only [Set.mem_uIcc]
  rcases le_total 0 z with hz|hz
  · exact ⟨by cash, Or.inr ⟨by cash, by cash⟩, Or.inr ⟨by cash, by cash⟩, by cash⟩
  · exact ⟨by cash, Or.inl ⟨by cash, by cash⟩, Or.inl ⟨by cash, by cash⟩, by cash⟩

private lemma hiSandwich {e k : ℝ} (hk : 0 ≤ k) (hke : k ≤ e) (he : e ≤ 1) (z u : ℝ) :
    let a := e * z
    let f := (e - 1) * z + u⁺
    let t := (e - k) * z + (k * u)⁺
    let m := max (max ((e-1)*z) ((e-k)*z)) (e * u)⁺
    m ∈ Set.uIcc a f ∧ t ∈ Set.uIcc a m := by
  simp only [Set.mem_uIcc, show ∀ x : ℝ, x⁺ = max x 0 from fun _ => rfl]
  rcases le_total z (max u 0) with hz|hz
  · have h1 : k * (max u 0 - z) ≤ e * (max u 0 - z) := by cash
    exact ⟨Or.inl ⟨by cash, by cash⟩, Or.inl ⟨by cash, by cash⟩⟩
  · have h1 : e * (max u 0 - z) ≤ k * (max u 0 - z) := by cash
    exact ⟨Or.inr ⟨by cash, by cash⟩, Or.inr ⟨by cash, by cash⟩⟩

variable {J : ℝ}

lemma eps_le (h : 2 ≤ J) : eps J ≤ 1/16 := by cash unfold [eps]

lemma kappa_le (h : 2 ≤ J) : kappa J ≤ eps J :=
  by cash only [eps_pos (show 0 < J by cash), eps_le h] unfold [kappa]

lemma D_rescale (g : Grid) (s : Scale) (n : ℕ+) (J L lam' : ℝ)
    {lam} (hlam : 0 < lam) :
    D g s n J L lam' = (lam/lam') * D g s n J L lam := by
  unfold D
  field_simp

lemma site_scale (R : Turn) (J d k ρ : ℝ) :
    site R J (ρ*d) k = ρ • site R J d k := by
  simp only [site, origin, smul_add, ← map_smul, smul_eq_mul]
  ring_nf

lemma origin_scale (R : Turn) (J d ρ : ℝ) :
    origin R J (ρ*d) = ρ • origin R J d := by
  simp only [origin, ← map_smul, smul_eq_mul]
  ring_nf

namespace Stamp
variable {K : NF} {s : Scale} (P : Stamp K s)
variable {g : Grid} {n : ℕ+} (i : P.Occ g n)
variable (R : Turn) (L lam : ℝ)

@[simps] def midbox (R : Turn) (J L lam : ℝ) : Midbox where
  far := site R J (D g s n J L lam) 1
  near := site R J (D g s n J L lam) (kappa J)
  u := P.profile i R (eps J * P.T n L lam)

lemma midbox_on (p) : (P.midbox i R J L lam).mail.On (P.shellSet i R p) :=
  ⟨⟨trivial, trivial⟩, fun _ h => (P.profile_zero _ _ _ _ h).le, (P.profile_integrable ..).pos_part⟩

lemma T_rescale (lam' : ℝ) {lam} (h : 0 < lam) :
    P.T n L lam' = (lam/lam') * P.T n L lam := by
  unfold T; field_simp

lemma midbox_rescale (lam' : ℝ) {lam} (h : 0 < lam) :
    P.midbox i R J L lam' = (P.midbox i R J L lam).dil (lam/lam') := by
  unfold midbox Midbox.dil
  rw [D_rescale _ _ _ _ _ _ h, site_scale, site_scale, T_rescale _ _ _ h]
  simp only [Midbox.mk.injEq, true_and]
  funext q
  unfold profile
  ring

lemma between_midbox (h : 2 ≤ J) (S) :
    (P.midbox i R J L lam).mail.Between
      (origin R J (D g s n J L lam)) (P.mark i R J L lam 1) S ∧
    (P.mark i R J L lam (kappa J)).Between
      (origin R J (D g s n J L lam)) (P.midbox i R J L lam).mail S := by
  have hk := (kappa_pos (show 0 < J by cash)).le
  have he := (eps_le h).trans (show (1:ℝ)/16 ≤ 1 by norm_num)
  constructor <;> intro q _
  all_goals
    obtain ⟨h0,h1,h2,_⟩ := loSandwich hk (kappa_le h) he
      (D g s n J L lam * (R.symm q).snd)
    simp only [origin_inner, Midbox.mail_low, Midbox.mail_high, Midbox.low,
      midbox_far, midbox_near, midbox_u, mark, Mail.low, Mail.high, profile, one_mul, site_inner,
      max_eq_left h0, mul_assoc]
  · exact ⟨h1, (hiSandwich hk (kappa_le h) he _ _).1⟩
  · exact ⟨h2, (hiSandwich hk (kappa_le h) he _ _).2⟩

private lemma mid_low_origin (h : 2 ≤ J) (q) :
    let m := P.midbox i R J L lam
    let o := ⟪origin R J (D g s n J L lam), q⟫
    0 ≤ m.low q ∧ max (m.low q) o = max ⟪m.far, q⟫ o := by
  simp only [Midbox.low, midbox_far, midbox_near, site_inner, origin_inner]
  obtain ⟨h0,_,_,h1⟩ := loSandwich (kappa_pos (by cash)).le (kappa_le h)
    ((eps_le h).trans (by norm_num)) (D g s n J L lam * (R.symm q).snd)
  exact ⟨h0,h1⟩

def midFee (R : Turn) (J L lam : ℝ) (p : Nat.Primes) : ℝ :=
  (P.midbox i R J L lam).mail.billAt (origin R J (D g s n J L lam))
    (P.shellSet i R p)
    (boxWeight p P.t.F.deg (P.N.val n) (P.order n))
    (P.order n)

lemma midFee_dil {lam lam'} (h : 0 < lam) (h' : 0 < lam') (p) :
    P.midFee i R J L lam' p = (lam/lam') * P.midFee i R J L lam p := by
  have r := (div_pos h h').le
  unfold midFee
  rw [P.midbox_rescale _ _ _ _ h, D_rescale _ _ _ _ _ _ h, origin_scale]
  unfold Mail.billAt Mail.bill
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [Mail.low, Mail.high, Midbox.mail_low, Midbox.mail_high,
    Midbox.low_dil _ r, real_inner_smul_left, Midbox.dil_u,
    show ∀ x : ℝ, x⁺ = max x 0 from fun _ => rfl]
  conv_lhs => rw [← mul_zero (lam/lam')]
  simp only [← mul_max_of_nonneg _ _ r]
  ring

/-- Independence of p for the middle bill. -/
lemma midFee_eq (h : 2 ≤ J)
    (hD : 0 < D g s n J L lam)
    (moment : ∀ (p : Nat.Primes) {S}, Shell p S → ∀ x y : Plane,
      ∫ q in S, max ⟪x, q⟫ ⟪y, q⟫ ∂Λ Plane = dist x y * Real.log p.val)
    (p p') : P.midFee i R J L lam p = P.midFee i R J L lam p' := by
  let m := P.midbox i R J L lam
  let o := origin R J (D g s n J L lam)
  let b (q : Plane) := max ⟪m.far, q⟫ ⟪o, q⟫
  have blo q : 0 ≤ m.low q ∧ max (m.low q) ⟪o,q⟫ = b q :=
    P.mid_low_origin i R L lam h q
  have bp q : 0 ≤ b q := by rw [← (blo q).2]; exact (blo q).1.trans (le_max_left _ _)
  have dst : 0 < dist m.far o := by
    unfold m o
    rw [midbox_far, site, dist_eq_norm, add_sub_cancel_left,
      LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, one_mul, Real.norm_of_nonneg hD.le]
    exact hD
  let c := P.t.F.deg * Real.log (P.N.val n)
  let z (q : Plane) := (m.u q - b q)⁺
  suffices ∀ p, P.midFee i R J L lam p =
      c * dist m.far o + P.order n * ∫ q, z q ∂Λ Plane
    from (this p).trans (this p').symm
  intro p
  let S := P.shellSet i R p

  have lp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have ib : ∫ q in S, b q ∂Λ Plane = dist m.far o * Real.log p.val :=
    moment p (P.shellSet_shell ..) _ _
  have bi : Integrable b ((Λ Plane).restrict S) := by
    by_contra hn
    rw [integral_undef hn] at ib
    exact (mul_pos dst lp).ne ib
  have zi : Integrable z ((Λ Plane).restrict S) :=
    ((show Integrable m.u _ from (P.profile_integrable ..).integrableOn).sub bi).pos_part
  have zout : ∀ q ∉ S, z q = 0 := by
    intro q hq
    have : m.u q = 0 := P.profile_zero _ _ _ _ hq
    exact posPart_eq_zero.mpr (by rw [this]; exact sub_nonpos.mpr (bp q))
  calc
    _ = ∫ q in S, c / Real.log p.val * b q + P.order n * z q ∂Λ Plane := by
      unfold midFee Mail.billAt Mail.bill
      congr 1
      funext q
      have hi : max (m.mail.high q) ⟪o,q⟫ = z q + b q := by
        rw [Midbox.mail_high, max_right_comm, (blo q).2]
        change max _ (max _ 0) = max (_ - b q) 0 + b q
        cash -zeta only [bp q]
      simp only [Mail.low, Mail.high, Midbox.mail_low]
      rw [hi, max_eq_left (blo q).1, (blo q).2]
      unfold boxWeight c
      ring
    _ = _ := by
      rw [integral_add (bi.const_mul _) (zi.const_mul _),
        integral_const_mul, integral_const_mul, ib,
        setIntegral_eq_integral_of_forall_compl_eq_zero zout]
      field_simp

end Stamp
end OAI.NumberTheory.BSD.C02.Angle
