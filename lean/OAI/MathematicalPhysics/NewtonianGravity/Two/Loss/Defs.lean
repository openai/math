module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

/-! ## Melnikov integrals in eccentric anomaly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP

/-- The four inputs of each quadrupole work calculation at unit
(twice-)binding: apoapsis angle, scaled inner spin, delay and scaled total
spin. The last variable gives the spin of X in the limiting outer motion;
the two spins have different scales. -/
abbrev Param := (ℝ × ℝ) × (ℝ × ℝ)

def dot (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

def rot (t : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * a.1 - Real.sin t * a.2, Real.sin t * a.1 + Real.cos t * a.2)

/-- Quadrupole work integrand:
`D_Y [3 (X·Y)² / |X|⁵ - |Y|² / |X|³] · dY`, for inner motion of unit binding
and outer free motion of unit speed, sampled at inner eccentric anomaly `v`. -/
def work (v : ℝ) (p : Param) : ℝ :=
  let θ := p.1.1
  let l := p.1.2
  let e := Real.sqrt (1 - l ^ 2)
  let X := (v - e * Real.sin v - p.2.1, -p.2.2)
  let Y := rot θ (e - Real.cos v, -l * Real.sin v)
  let dY := rot θ (Real.sin v, -l * Real.cos v)
  let r := Real.sqrt (dot X X)
  6 * dot X Y * dot X dY / r ^ 5 - 2 * dot Y dY / r ^ 3

def eθ : Param := ((1, 0), (0, 0))
def el : Param := ((0, 1), (0, 0))
def eτ : Param := ((0, 0), (1, 0))
def ej : Param := ((0, 0), (0, 1))

/-- The six derivatives of interest. -/
inductive Test
  | θθ | θl | ll | τ | θj | lj

def Test.deg : Test → ℕ
  | θθ => 5
  | θl => 6
  | ll => 7
  | τ => 8
  | θj => 8
  | lj => 9

/-- The indicated partial derivative at zero. -/
def Test.diff (t : Test) (g : Param → ℝ) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ g) 0
  match t with
  | θθ => H eθ eθ
  | θl => H eθ el
  | ll => H el el
  | τ => fderiv ℝ g 0 eτ
  | θj => H ej eθ
  | lj => H ej el

/-- Integral from anomaly `u` to infinity. -/
def Test.cutoff (t : Test) (u : ℝ) : ℝ :=
  ∫ v in Set.Ioi u, t.diff (work v)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-- Degree-`d` contribution from the integral of the quadrupole work,
modulo a common nonzero multiplier (coming from the masses), C^6
terms and C^6 multiples of log. Scale `e`, with binding `e^2 * b`. -/
def leading (t : FP.Test) (b : ℝ) : ℝ :=
  (Real.sqrt b) ^ t.deg * t.cutoff (Real.sqrt b)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-! ## The critical scale -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP

open Filter Topology Real
open scoped FastNormed

local notation "𝓝+" => 𝓝[>] (0 : ℝ)

def critScale (d : ℕ) (u : ℝ) := u ^ d * if Odd d then 1 else log u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Calculate the leading term (or vanishing) at critical scale d. -/
def Lead (d : ℕ) (g : ℝ → E) (c : E) : Prop :=
  Tendsto (fun u => (critScale d u)⁻¹ • g (u ^ 2)) 𝓝+ (𝓝 c)

/-- A leading term modulo smooth functions (here finite smoothness suffices). -/
def Singular (d : ℕ) (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ h, ContDiffAt ℝ 5 h 0 ∧ Lead d (g - h) c

variable {d k : ℕ}

/-! ## Scale limits -/
lemma tendstoEnd {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α} {x y : β}
    (h : Tendsto f l (𝓝 x)) (e : x = y) : Tendsto f l (𝓝 y) := e ▸ h

lemma near_zero : Tendsto (fun x => x) 𝓝+ (𝓝 0) := nhdsWithin_le_nhds

lemma near_pos : ∀ᶠ u in 𝓝+, 0 < u := self_mem_nhdsWithin

private lemma log_ne : ∀ᶠ u in 𝓝+, log u ≠ 0 :=
  (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)).mono fun _ h => h.ne

private lemma critScale_ne (d) : ∀ᶠ u in 𝓝+, critScale d u ≠ 0 :=
  (near_pos.and log_ne).mono fun _ h => mul_ne_zero (pow_ne_zero d h.1.ne')
    (by split; exact one_ne_zero; exact h.2)

private lemma power_tendsto (h : 0 < k) : Tendsto (fun u => u ^ k) 𝓝+ (𝓝 0) :=
  tendstoEnd ((tendsto_id'.mpr nhdsWithin_le_nhds).pow k) (zero_pow h.ne')

private lemma sq_tendsto : Tendsto (fun u => u ^ 2) 𝓝+ 𝓝+ :=
  tendsto_nhdsWithin_iff.mpr ⟨power_tendsto (by decide), near_pos.mono fun _ h => pow_pos h _⟩

private lemma critScale_div_power (h : k < d) :
    Tendsto (fun u => critScale d u / u ^ k) 𝓝+ (𝓝 0) := by
  have h' := Nat.sub_pos_of_lt h
  by_cases hd : Odd d
  · exact (power_tendsto h').congr' (near_pos.mono fun u hu => by
      dsimp only
      rw [pow_sub₀ u hu.ne' h.le, critScale, ite_eq_left hd, mul_one, div_eq_mul_inv])
  · refine (tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr h')).congr' ?_
    exact near_pos.mono fun u hu => by
      dsimp only
      rw [rpow_natCast, pow_sub₀ u hu.ne' h.le, critScale, ite_eq_right hd,
        ← mul_assoc, mul_comm (log u), div_eq_mul_inv]

private lemma critScale_tendsto (h : 0 < d) : Tendsto (critScale d) 𝓝+ (𝓝 0) := by
  simpa only [pow_zero, div_one] using critScale_div_power h

private lemma tendsto_div_critScale {g : ℝ → ℝ}
    (h : Tendsto (fun u => g u / u ^ d) 𝓝+ (𝓝 0)) :
    Tendsto (fun u => g u / critScale d u) 𝓝+ (𝓝 0) := by
  by_cases hd : Odd d
  · simpa only [critScale, ite_eq_left hd, mul_one]
  · simpa only [critScale, ite_eq_right hd, div_mul_eq_div_div] using h.div_atBot tendsto_log_nhdsGT_zero

private lemma power_div_critScale (h : d ≤ 2 * k) :
    Tendsto (fun u => u ^ (2 * k) / critScale d u) 𝓝+ (𝓝 0) := by
  rcases h.eq_or_lt with rfl | hl
  · have h : ¬Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul _)
    refine ((tendsto_const_nhds (x := 1)).div_atBot tendsto_log_nhdsGT_zero).congr' ?_
    exact near_pos.mono fun u hu => by
      dsimp only
      rw [critScale, ite_eq_right h, div_mul_eq_div_div, div_self (pow_ne_zero _ hu.ne')]
  · refine tendsto_div_critScale ((power_tendsto (Nat.sub_pos_of_lt hl)).congr' ?_)
    exact near_pos.mono fun u hu => by dsimp only; rw [pow_sub₀ u hu.ne' h, div_eq_mul_inv]

lemma critScale_add_two (d) (u : ℝ) : critScale (d + 2) u = critScale d u * u ^ 2 := by
  simp only [critScale, pow_add, Nat.odd_add, even_two, iff_true]
  exact mul_right_comm ..

private lemma shrink {g : ℝ → E} {x : E} {r s : ℝ → ℝ}
    (h : Tendsto (fun u => (r u)⁻¹ • g u) 𝓝+ (𝓝 x))
    (hr : ∀ᶠ u in 𝓝+, r u ≠ 0)
    (hs : Tendsto (fun u => r u / s u) 𝓝+ (𝓝 0)) :
    Tendsto (fun u => (s u)⁻¹ • g u) 𝓝+ (𝓝 0) :=
  (tendstoEnd (hs.smul h) (zero_smul ..)).congr' (hr.mono fun u hu => by
    dsimp only
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hu, one_div])

/-! ## Operations on leading terms -/

namespace Lead

variable {a b : E} {f g : ℝ → E}

lemma limit (h : Lead d f a) :
    Tendsto (fun u => (critScale d u)⁻¹ • f (u ^ 2)) 𝓝+ (𝓝 a) := h

lemma congr (h : Lead d f a) (he : f =ᶠ[𝓝+] g) : Lead d g a :=
  h.limit.congr' ((sq_tendsto.eventually he).mono fun _ hx => congrArg (_ • ·) hx)

lemma cast (h : Lead d f a) (e : a = b) : Lead d f b := e ▸ h

lemma lower (h : Lead d f a) {m} (hm : m < d) : Lead m f 0 :=
  shrink h.limit (critScale_ne d) (tendsto_div_critScale (critScale_div_power hm))

lemma tends_zero (h : Lead d f a) (hd : 0 < d) : Tendsto f 𝓝+ (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt 𝓝+ 𝓝+ := tendsto_nhdsWithin_iff.mpr
    ⟨tendstoEnd (continuous_sqrt.continuousAt.mono_left nhdsWithin_le_nhds) sqrt_zero,
      near_pos.mono fun _ hx => sqrt_pos_of_pos hx⟩
  have hu : Tendsto (fun u => f (u ^ 2)) 𝓝+ (𝓝 0) :=
    (tendstoEnd ((critScale_tendsto hd).smul h.limit) (zero_smul ..)).congr'
      ((critScale_ne d).mono fun _ hx => smul_inv_smul₀ hx _)
  exact (hu.comp hsqrt).congr' (near_pos.mono fun _ hx => congrArg f (sq_sqrt hx.le))

lemma add (h : Lead d f a) (k : Lead d g b) : Lead d (fun u => f u + g u) (a + b) :=
  (h.limit.add k.limit).congr fun _ => (smul_add ..).symm

lemma sub (h : Lead d f a) (k : Lead d g b) : Lead d (fun u => f u - g u) (a - b) :=
  (h.limit.sub k.limit).congr fun _ => (smul_sub ..).symm

lemma map (h : Lead d f a) (L : E →L[ℝ] F) : Lead d (fun u => L (f u)) (L a) :=
  ((L.continuous.tendsto _).comp h.limit).congr fun _ => L.map_smul ..

lemma raise (h : Lead d f a) : Lead (d + 2) (fun u => u • f u) a :=
  h.limit.congr' (near_pos.mono fun u hu => by
    dsimp only
    rw [smul_smul, critScale_add_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hu.ne'), mul_one])

lemma smul {x : ℝ} {c : ℝ → ℝ} (h : Lead d c x) (hf : Tendsto f 𝓝+ (𝓝 a)) :
    Lead d (fun u => c u • f u) (x • a) :=
  (h.limit.smul (hf.comp sq_tendsto)).congr fun _ => smul_assoc ..

lemma smul_const {x : ℝ} {c : ℝ → ℝ} (h : Lead d c x) (a : E) :
    Lead d (fun u => c u • a) (x • a) := h.smul tendsto_const_nhds

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {p q : ℝ → A} {x y : A}

lemma mul (h : Lead d p x) (hq : Tendsto q 𝓝+ (𝓝 y)) :
    Lead d (fun u => p u * q u) (x * y) :=
  (h.limit.mul (hq.comp sq_tendsto)).congr fun _ => smul_mul_assoc ..

lemma mul_left (h : Lead d q y) (hp : Tendsto p 𝓝+ (𝓝 x)) :
    Lead d (fun u => p u * q u) (x * y) :=
  ((hp.comp sq_tendsto).mul h.limit).congr fun _ => mul_smul_comm ..

lemma mul_slope (h : Lead d p x) (hq : Tendsto (fun u => u⁻¹ • q u) 𝓝+ (𝓝 y)) :
    Lead (d + 2) (fun u => p u * q u) (x * y) :=
  (h.raise.mul hq).congr (near_pos.mono fun u hu => by
    dsimp only
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hu.ne', one_smul])

lemma slope_mul (h : Lead d q y) (hp : Tendsto (fun u => u⁻¹ • p u) 𝓝+ (𝓝 x)) :
    Lead (d + 2) (fun u => p u * q u) (x * y) :=
  (h.raise.mul_left hp).congr (near_pos.mono fun u hu => by
    dsimp only
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hu.ne', one_smul])
end
end Lead

lemma right_slope {g : ℝ → E} {c} (hg : HasDerivAt g c 0) (g0 : g 0 = 0) :
    Tendsto (fun u => u⁻¹ • g u) 𝓝+ (𝓝 c) := by
  simpa only [g0, zero_add, sub_zero] using hg.tendsto_slope_zero_right

variable {g : ℝ → ℝ}

private lemma up_pow {c} (hg : ContDiffAt ℝ 1 g 0) (g0 : g 0 = 0)
    (h : Tendsto (fun u => deriv g u / u ^ k) 𝓝+ (𝓝 c)) :
    Tendsto (fun u => g u / u ^ (k + 1)) 𝓝+ (𝓝 (c / (k + 1 : ℕ))) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := deriv g) (g' := fun u => ((k + 1 : ℕ) : ℝ) * u ^ k)
    (((hg.eventually (by decide)).filter_mono nhdsWithin_le_nhds).mono
      (fun _ hu => (hu.differentiableAt (by decide)).hasDerivAt))
    (Eventually.of_forall (hasDerivAt_pow (k + 1)))
    (near_pos.mono fun _ hu => mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (pow_ne_zero _ hu.ne'))
    (tendstoEnd (hg.continuousAt.mono_left nhdsWithin_le_nhds) g0)
    (power_tendsto (Nat.succ_pos _))
    ?_
  exact (h.div_const _).congr fun u => by rw [mul_comm _ (u ^ k), div_mul_eq_div_div]

private lemma lower_deriv {n : WithTop ℕ∞} (hg : ContDiffAt ℝ (n + 1) g 0) :
    ContDiffAt ℝ n (deriv g) 0 :=
  (hg.fderiv_right le_rfl).clm_apply contDiffAt_const

/-- Order gain when a smooth factor and its derivative vanish. -/
lemma Lead.mul_flat {p : ℝ → ℝ} {x : ℝ} (h : Lead d p x)
    (hg : ContDiffAt ℝ 2 g 0) (g0 : g 0 = 0) (g' : deriv g 0 = 0)
    (hk : k < d + 4) : Lead k (fun u => p u * g u) 0 := by
  have hderiv : Tendsto (fun u => deriv g u / u ^ 1) 𝓝+ (𝓝 (deriv (deriv g) 0)) := by
    have h1 : ContDiffAt ℝ 1 (deriv g) 0 := lower_deriv hg
    simpa only [pow_one, div_eq_inv_mul, smul_eq_mul] using
      right_slope (h1.differentiableAt (by decide)).hasDerivAt g'
  refine ((h.raise.raise.mul (up_pow (hg.of_le (by decide)) g0 hderiv)).lower hk).congr ?_
  refine near_pos.mono fun u hu => ?_
  change u * (u * p u) * (g u / u ^ 2) = _
  rw [← mul_assoc, ← pow_two, mul_comm (u ^ 2), mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ hu.ne')]

/-! ## Rigidity for smooth functions -/

/-- Up to finite smoothness, a germ has some order of vanishing. -/
private lemma smooth_order (n : ℕ) (hg : ContDiffAt ℝ n g 0) :
    ∃ k ≤ n, ∃ a : ℝ, Tendsto (fun u => g u / u ^ k) 𝓝+ (𝓝 a) ∧ (a ≠ 0 ∨ k = n) := by
  have degree_zero {f : ℝ → ℝ} (c : ContinuousAt f 0) :
      Tendsto (fun u => f u / u ^ 0) 𝓝+ (𝓝 (f 0)) := by
    simpa only [pow_zero, div_one] using (c.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  induction n generalizing g with
  | zero => exact ⟨0, le_rfl, _, degree_zero hg.continuousAt, Or.inr rfl⟩
  | succ n ih =>
    rcases eq_or_ne (g 0) 0 with h | h
    · rw [Nat.cast_succ] at hg
      obtain ⟨k, hk, a, ha, he⟩ := ih (lower_deriv hg)
      exact ⟨k + 1, Nat.succ_le_succ hk, _, up_pow (hg.of_le le_add_self) h ha,
        he.imp (fun h => div_ne_zero h (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
          (congrArg (· + 1))⟩
    · exact ⟨0, Nat.zero_le _, _, degree_zero hg.continuousAt, Or.inl h⟩

lemma Lead.rigid (hd : d ≤ 10) {c : ℝ} (hg : Lead d g c) (gs : ContDiffAt ℝ 5 g 0) : c = 0 := by
  obtain ⟨k, -, a, ha, he⟩ := smooth_order 5 gs
  have ha' : Tendsto (fun u => (u ^ (2 * k))⁻¹ • g (u ^ 2)) 𝓝+ (𝓝 a) :=
    (ha.comp sq_tendsto).congr fun u => by rw [pow_mul, Function.comp_apply, div_eq_inv_mul]; rfl
  rcases lt_or_ge (2 * k) d with hk | hk
  · have hne : a ≠ 0 := he.resolve_right (fun he => hk.not_ge (he ▸ hd))
    exact (hne (tendsto_nhds_unique ha'
      (shrink hg.limit (critScale_ne _) (critScale_div_power hk)))).elim
  · exact tendsto_nhds_unique hg.limit (shrink ha' (near_pos.mono fun _ hu => pow_ne_zero _ hu.ne')
      (power_div_critScale hk))

/-- Extract a leading term modulo a vector subspace. -/
lemma Lead.mem [FiniteDimensional ℝ E] {D : Submodule ℝ E} {f g : ℝ → E}
    (hd : d ≤ 10) {x} (h : Lead d f x) (hg : ContDiffAt ℝ 5 g 0)
    (hmem : ∀ᶠ u in 𝓝+, g u + f u ∈ D) : x ∈ D := by
  by_contra hn
  obtain ⟨L, hx, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let T : E →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  apply hx
  refine ((h.map T).congr (g := fun u => -(T (g u))) ?_).rigid hd
    (((T.contDiff.contDiffAt).comp 0 hg).neg)
  refine hmem.mono fun u hu => ?_
  have ha : L (g u + f u) ∈ D.map L := ⟨_, hu, rfl⟩
  rw [hL, map_add, Submodule.mem_bot] at ha
  exact eq_neg_of_add_eq_zero_right ha

/-! ## Matching two scales -/

lemma Lead.iff {c} :
    Lead d g c ↔ Tendsto (fun u => g (u ^ 2) / critScale d u) 𝓝+ (𝓝 c) := by
  simp only [Lead, div_eq_inv_mul, smul_eq_mul]

lemma Singular.unique (hd : d ≤ 10) {a c} (h : Singular d g c) (ha : Lead d g a) : c = a := by
  obtain ⟨S, hs, h⟩ := h
  exact (sub_eq_zero.mp <| ((ha.sub h).congr
    (Eventually.of_forall fun u => sub_sub_cancel _ (S u))).rigid hd hs).symm

private def LogFit (f : ℝ → ℝ) (p q : ℝ) : Prop :=
  Tendsto (fun u => f u - p * log u) 𝓝+ (𝓝 q)

private lemma LogFit.coeff {f p q} (h : LogFit f p q) :
    Tendsto (fun u => f u / log u) 𝓝+ (𝓝 p) := by
  unfold LogFit at h
  refine (tendstoEnd ((h.div_atBot tendsto_log_nhdsGT_zero).add_const p)
    (zero_add _)).congr' ?_
  exact log_ne.mono fun u hu => by
    dsimp only
    rw [sub_div, mul_div_cancel_right₀ _ hu, sub_add_cancel]

private lemma LogFit.unique {f p q r s} (h : LogFit f p q) (k : LogFit f r s) :
    p = r ∧ q = s := by
  obtain rfl := tendsto_nhds_unique h.coeff k.coeff
  exact ⟨rfl, tendsto_nhds_unique h k⟩

private lemma LogFit.modcritical {p q} (h : LogFit (fun u => g (u ^ 2) / u ^ d) p q)
    (hp : Odd d → p = 0) : Lead d g (if Odd d then q else p) := by
  rw [Lead.iff]
  by_cases hd : Odd d
  · obtain rfl := hp hd
    simpa only [LogFit, zero_mul, sub_zero, critScale, ite_eq_left hd, mul_one] using h
  · simpa only [critScale, ite_eq_right hd, div_mul_eq_div_div] using h.coeff

private lemma normalize {s a c} (hs : 0 < s)
    (h : Tendsto (fun e => g (e ^ 2 * s ^ 2) / e ^ d - a * log e) 𝓝+ (𝓝 c)) :
    LogFit (fun u => g (u ^ 2) / u ^ d) (a / s ^ d) (c / s ^ d - a / s ^ d * log s) := by
  have ht : Tendsto (fun u => u / s) 𝓝+ 𝓝+ := tendsto_nhdsWithin_iff.mpr
    ⟨tendstoEnd ((tendsto_id'.mpr nhdsWithin_le_nhds).div_const s) (zero_div _),
      near_pos.mono fun _ hu => div_pos hu hs⟩
  refine (((h.comp ht).div_const (s ^ d)).sub_const _).congr' ?_
  exact near_pos.mono fun u hu => by
    dsimp only [Function.comp_apply]
    rw [← mul_pow, div_mul_cancel₀ _ hs.ne', log_div hu.ne' hs.ne',
      sub_div, ← div_mul_eq_mul_div, mul_sub,
      sub_sub_eq_add_sub, div_pow]
    rw [← div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne'),
      sub_right_comm, add_sub_cancel_right]

/-- Read off a leading singularity by testing at each positive `b` near 0.
The variable f is positive near 0, `f = e² b`.

After rescaling by `e^{-d}`, the observable is
`A(b) log e + C(b) + o(1)` for each fixed b. Consistency under changing b
and smoothness force `A = 0` (d odd), and the critical term is read from
the singularity of C at 0. -/
lemma matching (hd : d ≤ 10) {A C : ℝ → ℝ} (ha : ContDiffAt ℝ 5 A 0)
    {c} (hc : Singular d C c)
    (h : ∀ᶠ b in 𝓝+, Tendsto (fun e => g (e ^ 2 * b) / e ^ d - A b * log e) 𝓝+ (𝓝 (C b))) :
    Lead d g c := by
  have nh := (near_pos.and (sq_tendsto.eventually h)).mono fun _ hs => normalize hs.1 hs.2
  obtain ⟨_, hs⟩ := nh.exists
  obtain ⟨p, q, hpq⟩ : ∃ p q, LogFit (fun u => g (u ^ 2) / u ^ d) p q := ⟨_, _, hs⟩
  have hp (ho : Odd d) : p = 0 := by
    refine Lead.rigid hd (Lead.iff.mpr ?_) ha
    exact tendsto_const_nhds.congr' (nh.mono fun u hu => by
      dsimp only
      rw [critScale, ite_eq_left ho, mul_one]
      exact (hpq.unique hu).1)
  have hc' : LogFit (fun u => C (u ^ 2) / u ^ d) p q :=
    tendsto_const_nhds.congr' (nh.mono fun u hu => by
      rw [(hpq.unique hu).1]
      exact (hpq.unique hu).2)
  exact (hpq.modcritical hp).cast (hc.unique hd (hc'.modcritical hp)).symm

lemma Singular.affine {c} (hc : Singular d g c) {p : ℝ → ℝ} (hp : ContDiffAt ℝ 5 p 0) (a : ℝ) :
    Singular d (fun u => p u + a * g u) (a * c) := by
  obtain ⟨q, hq, hc⟩ := hc
  refine ⟨(fun x => p x + a * q x), hp.add (contDiffAt_const.mul hq),
    (hc.mul_left (tendsto_const_nhds (x := a))).congr ?_⟩
  refine Eventually.of_forall fun u => ?_
  exact (mul_sub ..).trans (add_sub_add_left_eq_sub ..).symm

/-! ## The required finite part results -/

/-- Algebraic conditions on the vector of critical constants. -/
structure Critical (c : Test → ℝ) : Prop where
  θθ : c .θθ ≠ 0
  θl : c .θl ≠ 0
  ll : c .ll ≠ 0
  clash (x : ℝ) : -c .θj - c .θl * x - 2 * c .τ * x = 0 → c .lj + c .ll * x ≠ 0

/-- The six critical constants from the quadrupole work satisfy the obstructions. -/
def Spec : Prop :=
  ∃ c, Critical c ∧ ∀ t : Test, Singular t.deg (Mel.leading t) (c t)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP
