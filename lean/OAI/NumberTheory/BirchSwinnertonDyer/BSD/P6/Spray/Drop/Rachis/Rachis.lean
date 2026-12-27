module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Zinc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Xi
import Mathlib.RingTheory.WittVector.Domain

/-!
# Rachis: the first graded piece on the Laurent overfield
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

namespace Rachis
open H Font

instance : WNice (Sea p) where
  power_norm := norm_pow

lemma norm_p : ‖(p : Sea p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Sea p)) _, norm_algebraMap', Padic.norm_p]

lemma norm_p_lt : ‖(p : Sea p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)

instance : WPrime p (Sea p) where
  norm_mul_p _ := by rw [norm_mul, norm_p]
  isUnit_p := isUnit_iff_ne_zero.mpr (NeZero.ne _)

abbrev A (p : Nat.Primes) := Font p (Sea p)

abbrev θ : A p →+* Sea p := ghost 0

instance : IsDomain (A p) :=
  Function.Injective.isDomain witt witt.injective

private lemma tilt_surj {x : Sea p} (hx : ‖x‖ ≤ 1) :
    ∃ y : Tilt p (Sea p), Tilt.sharp y = x := by
  obtain ⟨y,hy⟩ := Tilt.sharp_surj (fun n => bud n x) (fun n => bud_succ n x) (by
    intro n; by_contra! h
    rw [← bud_pow n x, norm_pow] at hx
    exact (one_lt_pow₀ h (NeZero.ne _)).not_ge hx)
  exact ⟨y, by simpa [bud_zero] using hy 0⟩

lemma theta_surj {x : Sea p} (hx : ‖x‖ ≤ 1) : ∃ y, θ y = x := by
  obtain ⟨y,rfl⟩ := tilt_surj hx
  exact ⟨teich y, by simp [θ,ghost_teich]⟩

/-!
The usual primitive kernel argument via the tilt, following
`H.Ink.algebraMap_xi_dvd` but for the cyclotomic generator. Primitivity
can be seen from the *next* ghost, on which the generator maps to p.
-/

private lemma lead_bound {x : A p} (hx : θ x = 0) : ‖lead x‖ ≤ ‖(p : Sea p)‖ := by
  have h := norm_sub_ghost_le x 0
  rwa [hx, Tilt.phi_zero, zero_sub, norm_neg, Tilt.norm_sharp, ← norm_p] at h

private lemma primi₀ {y : A p} (hy : θ y = 0) (h : ‖(p : Sea p)‖ ≤ ‖lead y‖)
    (x : A p) : y ∣ x ↔ θ x = 0 := by
  refine Ink.ker_dvd_of_adic (p : A p) θ ?_ y hy ?_ x
  · rw [map_natCast]
    exact WPrime.isUnit_p.isRegular.1
  · intro x hx
    obtain ⟨z,hz⟩ := (Tilt.dvd_iff ..).mpr ((lead_bound hx).trans h)
    exact ⟨teich z, by rw [← lead_zero,map_sub,map_mul, lead_teich,hz,sub_self]⟩

private lemma second_le (x : A p) : ‖ghost 1 x‖ ≤ max ‖(p : Sea p)‖ ‖lead x‖ := by
  let b := Tilt.sharp (Tilt.phi 1 (lead x))
  rw [← sub_add_cancel (ghost 1 x) b]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max ?_ ?_)
  · rw [norm_p]
    exact norm_sub_ghost_le ..
  · unfold b
    rw [Tilt.norm_sharp, Tilt.phi_one, norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (Tilt.norm_le_one _) p.2.ne_zero

private lemma primi {y : A p} (hy : θ y = 0) (h : ghost 1 y = p)
    (x : A p) : y ∣ x ↔ θ x = 0 := by
  obtain ⟨z,hz⟩ := tilt_surj (norm_p_lt (p := p)).le
  let b : A p := teich z - p
  have hb : θ b = 0 := by simp [b, θ,ghost_teich,hz]
  have hn : ‖(p : Sea p)‖ = ‖lead b‖ := by
    rw [show lead b = z by rw [map_sub, lead_teich, (lead_zero _).mpr dvd_rfl, sub_zero],
      ← Tilt.norm_sharp, hz]
  apply primi₀ hy
  obtain ⟨w,rfl⟩ := (primi₀ hb hn.le y).mpr hy
  have h₁ : 1 ≤ ‖ghost 1 w‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (NeZero.ne (p : Sea p)))
    rw [mul_one]
    nth_rw 1 [← h]
    rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((second_le b).trans (max_le le_rfl hn.ge)) (norm_nonneg _)

  rw [map_mul, norm_mul, hn]
  exact le_mul_of_one_le_right (norm_nonneg _) <|
    (le_max_iff.mp (h₁.trans (second_le w))).resolve_left norm_p_lt.not_ge

variable (Φ : Sea p ≃+* ℂ)

private lemma teeth : ∃ x : Tilt p (Sea p),
    ∀ n : ℕ, Tilt.sharp (Tilt.phi (-n) x) = tooth Φ (1 : ZMod (p.val ^ n)) := by
  apply Tilt.sharp_surj
  · intro n
    have h := tooth_cast Φ (pow_dvd_pow p.val n.le_succ) (1 : ZMod (p.val ^ (n+1)))
    rw [map_one, show p.val ^ (n+1) / p.val ^ n = p.val by
      rw [pow_succ,Nat.mul_div_cancel_left _ (NeZero.pos _)]] at h
    exact h.symm
  · intro n
    by_contra! h
    have hh := one_lt_pow₀ h (NeZero.ne (p.val ^ n))
    rwa [← norm_pow, tooth_pow, norm_one, lt_self_iff_false] at hh

/-- Teichmüller lifts of the tower, `f 0` the epsilon element. -/
@[no_expose]
def f (n : ℕ) : A p := teich (Tilt.phi (-n) (teeth Φ).choose)

lemma theta_f (n : ℕ) : θ (f Φ n) = tooth Φ (1 : ZMod (p.val ^ n)) := by
  rw [f, θ, ghost_teich, Tilt.phi_zero]
  exact (teeth Φ).choose_spec n

lemma f_pow (n : ℕ) : f Φ n ^ (p.val ^ n) = f Φ 0 := by
  rw [f, f, ← map_pow, Tilt.pow_phi_neg, Nat.cast_zero, neg_zero, Tilt.phi_zero]

lemma theta_f0 : θ (f Φ 0) = 1 := by
  rw [theta_f]
  simpa only [pow_zero, pow_one] using tooth_pow Φ (1 : ZMod (p.val ^ 0))

lemma theta_f1 : θ (f Φ 1 - 1) = thorn Φ := by
  rw [map_sub, map_one, theta_f]
  have e (a b : ℕ) [NeZero a] [NeZero b] (h : a = b) :
      tooth Φ (1 : ZMod a) = tooth Φ (1 : ZMod b) := by subst b; rfl
  rw [e _ _ (pow_one _)]; rfl

/-- Cyclotomic generator. -/
def xi : A p := ∑ i ∈ Finset.range p.val, f Φ 1 ^ i

lemma xi_mul : xi Φ * (f Φ 1 - 1) = f Φ 0 - 1 := by
  rw [xi, geom_sum_mul]
  congr 1
  simpa using f_pow Φ 1

lemma theta_xi : θ (xi Φ) = 0 := by
  have h := congrArg θ (xi_mul Φ)
  rw [map_mul, theta_f1, map_sub, theta_f0, map_one, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (thorn_ne Φ)

lemma xi_second : ghost 1 (xi Φ) = p := by
  have h : ghost 1 (f Φ 1) = θ (f Φ 0) := by
    simp [θ,f, ghost_teich, ← Tilt.phi_add]
  simp [xi,h,theta_f0]

lemma xi_ne : xi Φ ≠ 0 := by
  intro h
  exact NeZero.ne (p : Sea p) (by rw [← xi_second Φ,h,map_zero])

lemma xi_dvd (x : A p) : xi Φ ∣ x ↔ θ x = 0 :=
  primi (theta_xi Φ) (xi_second Φ) x

section

/-- Action on A₋inf (we won't need the action laws). -/
@[no_expose]
def move (g : Zephyr p) : A p →+* A p :=
  ((Font.exists_maps (p := p) (MulSemiringAction.toRingHom _ (Sea p) g)
    (fun x hx => (Zephyr.norm_smul g x).trans_le hx)).choose_spec).choose

lemma theta_move (g : Zephyr p) (x : A p) : θ (move g x) = g • θ x :=
  ((Font.exists_maps (p := p) (MulSemiringAction.toRingHom _ (Sea p) g)
    (fun x hx => (Zephyr.norm_smul g x).trans_le hx)).choose_spec).choose_spec.2.1 x 0

end

/-! ## Extracting the infinitesimal coefficient -/

variable (n : ℕ)

def θn : A p →+* Zinc p n :=
  (Zinc.quotient n).comp (ghostPlus 0)

lemma θn_eq (x : A p) : θn n x = snip n (θ x) := by
  rw [snip_eq _ _ (norm_ghost_le ..)]; rfl

lemma θn_move (g : Zephyr p) (x : A p) : θn n (move g x) = g • θn n x := by
  rw [θn_eq,theta_move,θn_eq,smul_snip]

/-- The grade-one coordinate modulo p^n, used on ker(θ). -/
@[no_expose]
def rho (x : A p) : Zinc p n := θn n (Function.invFun (xi Φ * ·) x)

lemma rho_spec (x : A p) : rho Φ n (xi Φ * x) = θn n x := by
  rw [rho, Function.leftInverse_invFun (mul_right_injective₀ (xi_ne Φ))]

lemma reduce_rho {m : ℕ} (h : m ≤ n) (x : A p) :
    Zinc.reduce h (rho Φ n x) = rho Φ m x := by
  rw [rho, θn_eq, Zinc.reduce_snip, rho, θn_eq]

variable {x y : A p}

lemma rho_add (hx : θ x = 0) (hy : θ y = 0) :
    rho Φ n (x+y) = rho Φ n x + rho Φ n y := by
  obtain ⟨x,rfl⟩ := (xi_dvd Φ x).mpr hx
  obtain ⟨y,rfl⟩ := (xi_dvd Φ y).mpr hy
  rw [← mul_add, rho_spec, map_add, rho_spec, rho_spec]

lemma rho_sub (hx : θ x = 0) (hy : θ y = 0) :
    rho Φ n (x-y) = rho Φ n x - rho Φ n y := by
  obtain ⟨x,rfl⟩ := (xi_dvd Φ x).mpr hx
  obtain ⟨y,rfl⟩ := (xi_dvd Φ y).mpr hy
  rw [← mul_sub, rho_spec, map_sub, rho_spec, rho_spec]

lemma rho_mul (hx : θ x = 0) (y : A p) :
    rho Φ n (x*y) = rho Φ n x * θn n y := by
  obtain ⟨x,rfl⟩ := (xi_dvd Φ x).mpr hx
  rw [mul_assoc, rho_spec, map_mul, rho_spec]

lemma rho_pow (h : θ x = θ y) (k : ℕ) :
    rho Φ n (x^k-y^k) = rho Φ n (x-y) * (k * θn n y ^ (k-1)) := by
  rw [← geom_sum₂_mul, mul_comm, rho_mul _ _ (by rw [map_sub, h, sub_self]), map_sum]
  simp only [map_mul,map_pow,θn_eq,h,geom_sum₂_self]

lemma f_pow_twist (k : ℕ) : rho Φ n (f Φ 0 ^ k - 1) = snip n (thorn Φ) * k := by
  have h := rho_pow Φ n (x := f Φ 0) (y := 1) (by rw [theta_f0, map_one]) k
  rw [one_pow,map_one,one_pow,mul_one, ← xi_mul, rho_spec, θn_eq, theta_f1] at h
  exact h

lemma rho_kummer (a : ZMod (p.val^n)) (h : θ x = tooth Φ a * θ y) :
    rho Φ n (x^(p.val^n)-y^(p.val^n)) =
      snip n (thorn Φ) * Zinc.cast a * θn n (y^(p.val^n)) := by
  let z := f Φ n ^ a.val * y
  have hz : θ x = θ z := by
    unfold z
    rw [h,map_mul,map_pow,theta_f,← tooth_mul, mul_one]
  have hp : z ^ (p.val^n) = f Φ 0 ^ a.val * y^(p.val^n) := by
    rw [show z = _ from rfl, mul_pow, pow_right_comm, f_pow]
  have hd : θ (f Φ 0 ^ a.val - 1) = 0 := by simp [theta_f0]
  rw [← sub_add_sub_cancel _ (z^(p.val^n)),
    show z^(p.val^n) - y^(p.val^n) = (f Φ 0 ^ a.val-1)*y^(p.val^n) by rw [hp,sub_mul,one_mul],
    rho_add _ _ (by rw [map_sub, map_pow, map_pow, hz, sub_self]) (by rw [map_mul,hd,zero_mul]),
    rho_pow _ _ hz, Zinc.natCast_eq_zero, zero_mul, mul_zero, zero_add,
    rho_mul _ _ hd, f_pow_twist, ← map_natCast Zinc.cast, ZMod.natCast_zmod_val]

lemma cov_aux (g : Zephyr p) (hg : g • thorn Φ = thorn Φ) :
    snip n (thorn Φ) * (rho Φ n (move g (xi Φ)) - Zinc.chi n g) = 0 := by
  have h := rho_kummer Φ n (x := move g (f Φ n)) (y := 1) (chi n g) (by
    rw [theta_move,theta_f,smul_tooth,mul_one,map_one,mul_one])
  rw [← map_pow, f_pow, one_pow,map_one,mul_one] at h
  have ht : move g (f Φ 0) - 1 = move g (xi Φ) * move g (f Φ 1 - 1) := by
    rw [← map_mul,xi_mul,map_sub,map_one]
  rw [ht, rho_mul _ _ (by rw [theta_move,theta_xi,smul_zero]), θn_eq,theta_move,
    theta_f1,hg] at h
  rw [mul_sub, mul_comm, h]; exact sub_self _

lemma cov_xi (g : Zephyr p) (hg : g • thorn Φ = thorn Φ) :
    rho Φ n (move g (xi Φ)) = Zinc.chi n g := by
  -- Gain precision to cancel the thorn (also for p=2).
  have ht := norm_pos_iff.mpr (thorn_ne Φ)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ht (norm_p_lt (p := p))
  have hm := n.le_add_right k
  obtain ⟨x,hx,e⟩ := Zinc.lift_snip (rho Φ (n+k) (move g (xi Φ)) - Zinc.chi _ g)
  have b := cov_aux Φ (n+k) g hg
  rw [← e, ← snip_mul (thorn_le _) hx, snip_eq_zero
    ((localSubring (Sea p)).mul_mem _ _ (thorn_le Φ) hx), norm_mul,norm_pow,pow_add] at b
  apply sub_eq_zero.mp
  rw [← reduce_rho _ _ hm, ← Zinc.chi_reduce hm g, ← map_sub, ← e,
    Zinc.reduce_snip, snip_eq_zero hx,norm_pow]
  refine le_of_mul_le_mul_left (b.trans ?_) ht
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hk.le (by positivity)

lemma cov (g : Zephyr p) (hg : g • thorn Φ = thorn Φ) (hx : θ x = 0) :
    rho Φ n (move g x) = Zinc.chi n g * (g • rho Φ n x) := by
  obtain ⟨x,rfl⟩ := (xi_dvd Φ x).mpr hx
  rw [map_mul,rho_mul _ _ (by rw [theta_move,theta_xi,smul_zero]), cov_xi _ _ _ hg,
    θn_move,rho_spec]

end Rachis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
