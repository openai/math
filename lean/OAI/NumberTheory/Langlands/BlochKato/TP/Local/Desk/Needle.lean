module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Spray
import Mathlib.Tactic.Module

/-! # Monic polynomials and their real powers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- A needle is the polynomial X^n-z, where z does not involve X. -/
structure Needle where
  x : Q
  n : ℕ
  pos : 0 < n
  z : Film
  free : width z x.2 = 0
  good : Integral z

namespace Needle

variable (p : Needle)

abbrev i := p.x.1
def f : Film := X p.x.2 ^ p.n - p.z

theorem int : Integral p.f := ((integral_X _).pow _).sub p.good
theorem np : (0 : ℝ) < p.n := Nat.cast_pos.mpr p.pos

/-- Charge numerator. -/
def k : ℝ := max (rate p.f) (rate p.z)
theorem kn : 0 ≤ p.k := (rate_nonneg _).trans (le_max_left ..)

end Needle

variable (D : Desk) (p : Needle)

/-- Real power in x-degree units. Used for nonnegative t. -/
def mon (t : ℝ) := D.T p.i p.f (t/p.n)

def dust := (p.n : ℝ)⁻¹ • (D.dress p.i p.z + p.k • D.H p.i)

def rod := D.top p.x + D.dust p

/-- Fee for Taylor division. -/
def waste := D.dust p + ((p.k+1) / p.n) • D.H p.i

theorem dust_nonneg : 0 ≤ D.dust p :=
  smul_nonneg (inv_pos.mpr p.np).le
    (add_nonneg (D.dress_nonneg ..) (smul_nonneg p.kn (D.H_nonneg _)))

theorem rod_nonneg : 0 ≤ D.rod p := add_nonneg (D.top_nonneg _) (D.dust_nonneg p)

theorem dust_le : D.dust p ≤ D.waste p := le_add_of_nonneg_right
  (smul_nonneg (div_nonneg (add_nonneg p.kn zero_le_one) p.np.le) (D.H_nonneg _))

theorem waste_nonneg : 0 ≤ D.waste p := (D.dust_nonneg p).trans (D.dust_le p)

@[simp] theorem hi_dust : D.hi p.x (D.dust p) = 0 := by simp [dust,p.free]
@[simp] theorem hi_rod : D.hi p.x (D.rod p) = 1 := by simp [rod]
@[simp] theorem hi_waste : D.hi p.x (D.waste p) = 0 := by simp [waste]

@[simp] theorem lo_dust (x) : D.lo x (D.dust p) = 0 := by simp [dust]
@[simp] theorem lo_rod (x) : D.lo x (D.rod p) = 0 := by simp [rod]
@[simp] theorem lo_waste (x) : D.lo x (D.waste p) = 0 := by simp [waste]

theorem dress_both : D.dress p.i p.f ⊔ D.dress p.i p.z ≤
    (p.n : ℝ) • D.top p.x + D.dress p.i p.z := by
  have hz : D.dress p.i p.z ≤ (p.n : ℝ) • D.top p.x + D.dress p.i p.z :=
    le_add_of_nonneg_left (smul_nonneg p.np.le (D.top_nonneg _))
  refine sup_le ?_ hz
  rw [Needle.f,sub_eq_add_neg]
  apply (D.dress_add ..).trans
  rw [D.dress_neg]
  refine sup_le ((D.dress_pow ..).trans ?_) hz
  rw [D.dress_X]
  exact le_add_of_nonneg_right (D.dress_nonneg ..)

theorem n_dust :
    (p.n : ℝ) • D.dust p = D.dress p.i p.z + p.k • D.H p.i :=
  smul_inv_smul₀ p.np.ne' _

theorem bill_z : D.bill p.i p.z ≤ (p.n : ℝ) • D.dust p := by
  rw [D.bill_eq,D.n_dust]
  exact add_le_add le_rfl
    (smul_le_smul_of_nonneg_right (le_max_right ..) (D.H_nonneg _))

theorem bill_rod : D.bill p.i p.f ≤ (p.n : ℝ) • D.rod p := by
  rw [D.bill_eq,rod,smul_add,D.n_dust,← add_assoc]
  exact add_le_add (le_sup_left.trans (D.dress_both p))
    (smul_le_smul_of_nonneg_right (le_max_left ..) (D.H_nonneg _))

theorem both_rod : D.dress p.i p.f ⊔ D.dress p.i p.z ≤ (p.n : ℝ) • D.rod p := by
  apply (D.dress_both p).trans
  rw [rod,smul_add,D.n_dust,← add_assoc]
  exact le_add_of_nonneg_right (smul_nonneg p.kn (D.H_nonneg _))

variable {s t : ℝ}

@[simp] theorem mon_zero : D.mon p 0 = 1 := by simp [mon,D.T_zero p.i p.int]

theorem mon_ok (ht : 0 ≤ t) : D.Ok (D.mon p t) (t • D.rod p) := by
  have hp : 0 ≤ t / p.n := div_nonneg ht p.np.le
  refine (D.T_ok p.i p.int hp).mono ?_
  apply (smul_le_smul_of_nonneg_left (D.bill_rod p) hp).trans
  rw [smul_smul,div_mul_cancel₀ _ p.np.ne']

theorem mon_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.Twin (D.mon p (s+t)) (D.mon p s * D.mon p t) := by
  rw [mon,add_div]
  exact D.T_add p.i p.int (div_nonneg hs p.np.le) (div_nonneg ht p.np.le)

theorem mon_peel (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ w, D.Ok w ((t-s) • D.rod p) ∧ D.mon p t = D.mon p s * w := by
  obtain ⟨w,hw,e⟩ := D.mon_add p hs (sub_nonneg.mpr hst)
  rw [add_sub_cancel,mul_assoc] at e
  exact ⟨_,by simpa using (D.mon_ok p (sub_nonneg.mpr hst)).mul hw.ok, e⟩

theorem plus_paid (hs : 0 ≤ s) :
    D.Paid (D.T p.i (p.f+p.z) (s/p.n)) (s • D.sh p.x) := by
  rw [Needle.f, sub_add_cancel]
  apply (D.T_pow p.i (integral_X _) (div_nonneg hs p.np.le) p.n).paid
  rw [div_mul_cancel₀ _ p.np.ne']
  exact D.T_X p.i p.x.2 hs

/-- Charge on whole spray piece with graph factor amount r, gap δ. -/
def fleck (s r δ : ℝ) : D.U :=
  s • D.waste p + (r-s+δ) • D.top p.x + s • D.bot p.x

@[simp] theorem hi_fleck (s r δ) : D.hi p.x (D.fleck p s r δ) = r-s+δ := by simp [fleck]
@[simp] theorem lo_fleck (s r δ) : D.lo p.x (D.fleck p s r δ) = s := by simp [fleck]

private theorem charge_id (a b c : ℝ) (he : a+b+c = s/p.n) :
    (b • ((p.n : ℝ) • D.dust p) +
      (c • ((p.n : ℝ) • D.rod p) + (s / p.n * drip p.f p.z) • D.H p.i)) +
      -(s • D.sh p.x)
    = D.fleck p s (a*p.n) (c*p.n) - (a*p.n) • D.rod p := by
  change (b • ((p.n : ℝ) • D.dust p) +
      (c • ((p.n : ℝ) • D.rod p) + (s / p.n * (p.k+1)) • D.H p.i)) +
      -(s • D.sh p.x) = _
  rw [fleck,waste,smul_add,smul_smul s,show s * ((p.k+1)/p.n) = s/p.n * (p.k+1) by ring]
  generalize s/(p.n : ℝ) * (p.k+1) = K'
  have es : (a+b+c)*p.n = s := by rw [he, div_mul_cancel₀ _ p.np.ne']
  rw [rod,D.sh_eq,← es]
  module

/-- Arbitrarily fine expansion of unity: X^s X^(-s) = (f+z)^(s/n) X^(-s).
Terms with small graph factor have low x-degree. -/
theorem spray_needle (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (L : AddSubgroup D.R)
    (step : ∀ r δ, 0 ≤ r → 0 ≤ δ → r+δ ≤ s → δ ≤ ε →
      ∀ w, D.Ok w (D.fleck p s r δ - r • D.rod p) → D.mon p r * w ∈ L) :
    1 ∈ L := by
  obtain ⟨y,ey,hy⟩ := (D.plus_paid p hs).2
  rw [← ey]
  apply D.spray_mul p.i p.int p.good (div_nonneg hs p.np.le) (div_pos hε p.np)
  intro a b c ha hb hc he hce w hw
  have hac : a * p.n + c * p.n ≤ s := by
    rw [← add_mul]
    exact (le_div_iff₀ p.np).mp (by linarith only [he,hb])
  have ht : D.mon p (a*p.n) = D.T p.i p.f a := by
    rw [mon,mul_div_cancel_right₀ _ p.np.ne']
  rw [← ht, mul_assoc (D.mon ..), mul_assoc]
  refine step _ _ (mul_nonneg ha p.np.le) (mul_nonneg hc p.np.le) hac
    ((le_div_iff₀ p.np).mp hce) _ ?_
  rw [← charge_id D p a b c he]
  exact ((D.T_ok p.i p.good hb).mono
    (smul_le_smul_of_nonneg_left (D.bill_z p) hb)).mul
      (hw.mono (add_le_add (smul_le_smul_of_nonneg_left (D.both_rod p) hc) le_rfl))
    |>.mul hy

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
