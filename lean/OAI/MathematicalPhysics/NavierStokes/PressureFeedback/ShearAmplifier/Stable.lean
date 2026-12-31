module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Energy

/-!
# Around the resonances

We prove the upper bound of the two-edge center system, except
the core of fundamental grazing (`Central`). Use the energy of
`Energy`:

* On stable portions use tilt `off / (1 − k)`, which symmetrizes
  the main part. Away from the focus, its variation and the vorticity
  price are tiny per unit time (`far`); nearer to focus we control
  the same costs in total on each stable ray.
* In the margins of fundamental grazing, and through transverse
  crossings on other harmonics, use zero tilt (Euclidean estimate).
  Thus only the coupling costs; it is paid by shortness or fog.

See Paper III §§RK, RH.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open Grazing Energy
open scoped FastCol Estimates

variable [Scale] [p : Params]

/-! ## Elliptic energy -/

/-- Enlarged edge of instability window. -/
def pad : 𝓡 := 1 + 4 * lip

lemma pad_pos : 0 < pad := add_pos one_pos (mul_pos (by norm_num) lip_pos)

lemma norm_pad : ‖pad‖ ≤ 1 := by unfold pad; trop []

lemma pad_width : pad - cut = 5 * lip := by unfold pad cut; ring

def tilt (k : 𝓡) := off k / (1 - k)

def tiltD (k : 𝓡) := off k * k / (1 - k) ^ 2

def Safe (k : 𝓡) := pad * Δ ≤ |1 - k|

lemma tiltD_nonneg {k} (hk : 0 ≤ k) : 0 ≤ tiltD k :=
  div_nonneg (mul_nonneg (off_nonneg _) hk) (sq_nonneg _)

namespace Safe
variable {k : 𝓡}

lemma nonzero (h : Safe k) : (1 - k) ≠ 0 :=
  abs_pos.mp ((mul_pos pad_pos Δ_pos).trans_le h)

lemma cancel (h : Safe k) : tilt k * (1 - k) = off k :=
  div_mul_cancel₀ _ h.nonzero

lemma deriv (h : Safe k) (hk : 0 ≤ k) : HasDerivAt tilt (tiltD k) k := by
  rw [tiltD, show off k * k = -off k * (1 - k) - off k * (-1) by ring]
  exact (hasDerivAt_off hk).div ((hasDerivAt_id' k).const_sub 1) h.nonzero

variable [Separated p]

/-- Stay out of the window: tilt is allowed. -/
lemma bound (h : Safe k) (hk : 0 ≤ k) : |tilt k| ≤ cut := by
  have e : off k - Δ < lip * |1 - k| :=
    have l : ‖off k - Δ‖ ≤ ‖Δ‖ * ‖1 - k‖ := by
      simpa [off_one, norm_sub_rev] using off_lip hk zero_le_one
    col_lt (mul_nonneg lip_pos.le (abs_nonneg _))
      (by trop [l, norm_pos_iff.mpr h.nonzero])
  rw [tilt, abs_div, abs_of_nonneg (off_nonneg _), div_le_iff₀ (abs_pos.mpr h.nonzero)]
  have l : Δ ≤ (1 - 2 * lip) * |1 - k| := by
    have p : 4 * lip < 1 := by tiny_linarith [lip_small]
    have b : 1 ≤ (1 - 2 * lip) * pad := by
      unfold pad
      have := lip_pos
      linear_combination 2 * lip * p.le
    exact (le_mul_of_one_le_left Δ_pos.le b).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by tiny_linarith))
  unfold cut
  linear_combination e.le + l

lemma bound_k (h : Safe k) (hk : 0 ≤ k) : |tilt k * k| ≤ 2 := by
  have l : off k < 1 := col_lt zero_le_one (by trop [norm_off hk])
  have e := h.cancel
  rw [mul_sub, mul_one] at e
  obtain ⟨_, _⟩ := abs_le.mp ((h.bound hk).trans cut_lt_one.le)
  rw [abs_le]; constructor <;> tiny_linarith [off_nonneg k]

lemma far (hk : ‖k‖ ≤ ‖sp (-0.34)‖) : Safe k :=
  (col_lt (abs_nonneg _) (by trop [hk, norm_pad])).le

end Safe

variable [Separated p]


namespace Tone

omit [Separated p] in
lemma cheap (d : Tone) (x y) {G} (h : G * lip ≤ 1000000) :
    ExpOK G ∧ ‖cexp G‖ ≤ d.cost x y ^ 2 :=
  ⟨(subcost h).1, (subcost h).2.trans (one_le_pow₀ (d.cost_one x y))⟩

namespace Path

variable {d : Tone} {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b : 𝓡}
variable (h : Path d s fog z a b)
include h

lemma k_nonneg {t} (ht : t ∈ Icc a b) : 0 ≤ d.k (s t) :=
  (h.ok.k_pos (h.profile.late t ht).pos).le

lemma ni_tilt (safe : ∀ t ∈ Icc a b, Safe (d.k (s t))) :
    NearlyInternalOn (fun t => tilt (d.k (s t))) (Icc a b) :=
  (ni_off h.ni_k (fun _ ht => h.k_nonneg ht)).div ((NearlyInternalOn.const _).sub h.ni_k)
    (fun _ ht => (safe _ ht).nonzero)

-- The derivative of tilt is tiltD * k'.
lemma stable {g : 𝓡 → 𝓡} (safe : ∀ t ∈ Icc a b, Safe (d.k (s t)))
    (ng : NearlyInternalOn g (Icc a b)) (hg : ∀ t ∈ Icc a b, |g t| ≤ 100000)
    (pay : ∀ t ∈ Icc a b, ∀ k' Y, d.Info s (Icc a b) t k' Y → ∃ g',
      HasDerivWithinAt g g' (Icc a b) t ∧
      |tiltD (d.k (s t)) * k'| + |tilt (d.k (s t)) * d.k (s t) * Y| ≤ g') :
    d.Step fog z a b := by
  have cap t ht := (safe t ht).bound (h.k_nonneg ht)
  refine h.energy (h.ni_tilt safe) (ng.div (.const lip) (fun _ _ => lip_pos.ne')) cap ?_ ?_
  · intro x hx y hy _
    apply cheap
    rw [← sub_div, div_mul_cancel₀ _ lip_pos.ne']
    tiny_linarith [(abs_le.mp (hg x hx)).1, (abs_le.mp (hg y hy)).2]
  intro t ht k' Y i
  obtain ⟨g', dg, hc⟩ := pay t ht _ _ i
  have dr := ((safe t ht).deriv (h.k_nonneg ht)).comp_hasDerivWithinAt t i.slope
  refine ⟨_, _, dr, dg.div_const _, Priced.coarse (cap t ht) ?_⟩
  have cancel : d.couple (s t) - tilt (d.k (s t)) * d.detune (s t) Y =
      tilt (d.k (s t)) * d.k (s t) * Y := by
    rw [couple, detune, ← (safe t ht).cancel]; ring
  rw [cancel]
  have hp := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hc
  exact hc.trans ((div_mul_cancel₀ g' lip_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg zero_le_two (h.foggy.nonneg _))) (room (cap t ht))
      (div_nonneg hp lip_pos.le) (lip_pos.le.trans (room (cap t ht)))))

lemma far (out : ∀ t ∈ Icc a b, sp 0.9 ≤ |u d.f.time t|) : d.Step fog z a b := by
  have safe t (ht : t ∈ Icc a b) : Safe (d.k (s t)) := by
    obtain ⟨_, _, i⟩ := h.rates ht
    exact .far (i.far (out _ ht)).1
  refine h.stable safe (NearlyInternalOn.id.sub (.const a)) ?_ ?_
  · rintro t ⟨_, _⟩
    change |t - a| ≤ _
    rw [abs_le]; constructor <;> tiny_linarith [h.short]
  intro t ht _ _ i
  refine ⟨_,
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt, ?_⟩
  unfold tiltD tilt
  exact (col_lt zero_le_one (by trop [norm_off (h.k_nonneg ht), i.far (out _ ht)])).le

end Path
end Tone

/-- Either near ray away from the innermost core. -/
structure Ray (σ x : 𝓡) : Prop where
  sign : σ = 1 ∨ σ = -1
  lower : sp (-0.5) ≤ σ * x
  upper : |x| ≤ sp 0.9

namespace Ray

variable {σ x : 𝓡} (h : Ray σ x)
include h
section
omit [Separated p]

lemma pos : 0 < σ * x := (sp_pos _).trans_le h.lower

lemma abs_eq : |x| = σ * x := by
  have l := h.pos
  rcases h.sign with rfl | rfl
  · rw [one_mul] at *
    exact abs_of_pos l
  · rw [neg_one_mul] at *
    exact abs_of_neg (neg_pos.mp l)

lemma den : 0 < 1 + σ * x := add_pos zero_lt_one h.pos

lemma opp {y} (hy : x * y ≤ 0) : |y| = -(σ * y) := by
  have l := h.pos
  rcases h.sign with rfl | rfl
  · rw [one_mul] at *
    exact abs_of_nonpos (nonpos_of_mul_nonpos_right hy l)
  · rw [neg_one_mul] at *
    rw [neg_neg]
    exact abs_of_nonneg (nonneg_of_mul_nonneg_right (by rw [neg_mul, neg_nonneg]; exact hy) l)

lemma den_sq : (1 + σ * x) ^ 2 ≤ 2 * (1 + x ^ 2) := by
  rw [← h.abs_eq, ← sq_abs x]
  exact sub_nonneg.mp
    (by rw [show 2 * (1 + |x| ^ 2) - (1 + |x|) ^ 2 = (1 - |x|) ^ 2 by ring]; positivity)

def cost (σ x : 𝓡) := 400 * (x / (1 + σ * x)) + (2 * sp 0.05 / S) * x

def costD (σ x : 𝓡) := 400 / (1 + σ * x) ^ 2 + 2 * sp 0.05 / S

lemma d_cost : HasDerivAt (cost σ) (costD σ x) x := by
  have i := hasDerivAt_id' x
  have d := ((i.div ((i.const_mul σ).const_add 1) h.den.ne').const_mul 400).add
    (i.const_mul (2 * sp 0.05 / S))
  simp only [one_mul, mul_one, mul_comm x σ, add_sub_cancel_right, ← mul_div_assoc] at d
  exact d

lemma costD_ge :
    2 * (100 * S / (1 + x ^ 2) + sp 0.05) ≤ costD σ x * S := by
  rw [costD, add_mul, div_mul_cancel₀ _ S_pos.ne', mul_add,
    show 2 * (100 * S / (1 + x ^ 2)) = 400 / (2 * (1 + x ^ 2)) * S by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos h.den _) h.den_sq) S_pos.le) le_rfl

end
lemma bound : |cost σ x| ≤ 401 := by
  unfold cost
  refine (abs_add_le ..).trans ((add_le_add ?_ ?_).trans_eq (show (400 + 1 : 𝓡) = 401 by norm_num))
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : 𝓡) < 400)]
    refine mul_le_of_le_one_right (by norm_num) ?_
    rw [abs_div, abs_of_pos h.den, div_le_one h.den, h.abs_eq]
    exact le_add_of_nonneg_left zero_le_one
  · exact (col_abs_lt zero_le_one (by trop [norm_le_of_abs_le h.upper])).le

end Ray

omit [Separated p] in
lemma d_u (f t) : HasDerivAt (u f) S t := by
  simpa using! (((hasDerivAt_id' t).sub_const f).const_mul S)

namespace Tone.Path
variable {d : Tone} {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b σ : 𝓡}

lemma ray (h : Path d s fog z a b)
    (safe : ∀ t ∈ Icc a b, Safe (d.k (s t)))
    (ray : ∀ t ∈ Icc a b, Ray σ (u d.f.time t)) :
    d.Step fog z a b := by
  refine h.stable (g := fun t => Ray.cost σ (u d.f.time t) - σ * tilt (d.k (s t))) safe ?_ ?_ ?_
  · have n : NearlyInternalOn (u d.f.time) (Icc a b) :=
      NearlyInternalOn.mul (.const _) (.sub .id (.const _))
    have q := n.div ((NearlyInternalOn.const 1).add ((NearlyInternalOn.const σ).mul n))
      (fun t ht => (ray t ht).den.ne')
    exact (((NearlyInternalOn.const _).mul q).add ((NearlyInternalOn.const _).mul n)).sub
      ((NearlyInternalOn.const _).mul (h.ni_tilt safe))
  · intro t ht
    refine (abs_sub ..).trans ?_
    have one : |σ| = 1 := by rcases (ray t ht).sign with rfl | rfl <;> simp
    rw [abs_mul, one, one_mul]
    exact (add_le_add (ray t ht).bound
      (((safe t ht).bound (h.k_nonneg ht)).trans cut_lt_one.le)).trans (by norm_num)
  intro t ht k' Y i
  have r := ray t ht
  have hk := h.k_nonneg ht
  have dr := ((safe t ht).deriv hk).comp_hasDerivWithinAt t i.slope
  have dc := r.d_cost.comp t (d_u _ _)
  refine ⟨_, dc.hasDerivWithinAt.sub (dr.const_mul σ), ?_⟩
  have sg : u d.f.time t * (tiltD (d.k (s t)) * k') ≤ 0 := by
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (tiltD_nonneg hk)
      ((i.near r.upper).sign (r.lower.trans_eq r.abs_eq.symm))
  rw [r.opp sg, add_comm, sub_eq_add_neg]
  refine add_le_add (le_trans ?_ r.costD_ge) le_rfl
  rw [abs_mul]
  exact mul_le_mul ((safe t ht).bound_k hk) (i.near r.upper).rate (abs_nonneg _) zero_le_two

end Tone.Path

/-! ## Resonant windows -/

namespace Grazes

variable {m x k : 𝓡}

/-- Fundamental: the quadratic residual is smaller than Δ,
as long as position or detuning puts us within grazing scale. -/
lemma quadratic (h : Grazes 1 x k) (hx : ‖x ^ 2‖ ≤ ‖Δ‖ ∨ ‖1 - k‖ ≤ ‖Δ‖) :
    ‖1 - k - x ^ 2‖ < ‖Δ‖ := by
  have e : ‖x ^ 2‖ = ‖(1 + x ^ 2) * (1 - k) + ((1 + x ^ 2) * k - 1)‖ := by congr 1; ring
  rw [show 1 - k - x ^ 2 = -((1 + x ^ 2) * k - 1) - x ^ 2 * (1 - k) by ring]
  unfold Grazes at h
  rcases hx with b | b <;> trop [e, b, h, base_norm x]

lemma in_pad (h : Grazes 1 x k) (hx : |x| ≤ pad * csqrt Δ) : ‖1 - k‖ ≤ ‖Δ‖ :=
  have l : ‖x ^ 2‖ ≤ ‖Δ‖ := by trop [norm_le_of_abs_le hx, norm_pad]
  by trop [l, h.quadratic (.inl l)]

lemma out_pad (h : Grazes 1 x k) (hx : pad * csqrt Δ ≤ |x|) : Safe k := by
  by_contra hs
  unfold Safe at hs
  push Not at hs
  have l := norm_le_of_abs_le hs.le
  have e : ‖1 - k‖ ≤ ‖Δ‖ := by trop [l, norm_pad]
  have r : |1 - k - x ^ 2| < lip * Δ :=
    col_abs_lt (mul_nonneg lip_pos.le Δ_pos.le) (by trop [h.quadratic (.inr e)])
  have b := pow_le_pow_left₀ (mul_nonneg pad_pos.le sqrtΔ_pos.le) hx 2
  rw [mul_pow, sq_csqrt Δ_pos.le, sq_abs] at b
  have slack : (pad + lip) * Δ ≤ x ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Δ_pos.le) b
    unfold pad
    linear_combination 16 * sq_nonneg lip + 3 * lip_pos.le
  rw [add_mul] at slack
  tiny_linarith (α := 𝓡) [(abs_lt.mp r).1, (abs_lt.mp hs).2]

lemma out_safe (h : Grazes m x k) (hi : 2 ≤ m) (hx : rim m ≤ |(|x|) - loc m|) : Safe k := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ Δ_pos.le) (h.out hi hx)
  unfold pad
  tiny_linarith [lip_small]

end Grazes

namespace Tone

variable {d : Tone} {s : State} {x k' Y : 𝓡}

lemma Close.grazes (h : d.Close s x k' Y) (ok : d.OK) :
    Grazes d.m x (d.k s) :=
  by unfold Grazes; trop [h.tune, ok.norm_freq]

lemma Close.amp (h : d.Close s x k' Y) (ok : d.OK) :
    ‖2 * d.amp s * Δ - d.χ * power‖ < ‖speed‖ := by
  rw [show 2 * d.amp s * Δ = d.χ * power * (s.D / d.f.D) by
    rw [Tone.amp, J, mul_div_cancel₀ _ two_ne_zero, mul_assoc,
      div_mul_eq_mul_div, burst, div_mul_cancel₀ _ Δ_pos.ne']
    ring,
    ← mul_sub_one]
  trop [h.shape, ok.norm_χ]

lemma Close.couple (h : d.Close s x k' Y) (ok : d.OK) (hk : 0 ≤ d.k s)
    (hit : ‖1 - d.k s‖ ≤ ‖Δ‖) :
    ‖d.couple s - d.χ * power‖ < ‖speed‖ := by
  rw [Tone.couple, show ∀ a b c, 2 * (a * b) - c =
    (2 * a * Δ - c) - (2 * a) * (Δ - b) by intros; ring]
  have l := off_lip zero_le_one hk
  rw [off_one] at l
  trop [h.amp ok, l, hit, ok.norm_χ]

lemma Close.rate_cap (h : d.Close s x k' Y) (ok : d.OK) (hk : 0 ≤ d.k s)
    (hit : ‖1 - d.k s‖ ≤ ‖Δ‖) :
    d.couple s ≤ 2 * ShearAmplifier.rate := by
  have p : d.couple s - d.χ * power < (Λ * speed) / 1000 :=
    col_lt (div_nonneg (mul_nonneg Λ_pos.le speed_pos.le) (by norm_num))
      (by trop [h.couple ok hk hit])
  have r : ShearAmplifier.rate = 6 / 10 * (Λ * speed) := by unfold ShearAmplifier.rate speed; ring
  have le : power ≤ 1195 / 1000 * (Λ * speed) := by
    have e : 2 / area ≤ 1195 / 1000 := (div_le_iff₀ area_pos).mpr (by tiny_linarith [area_lower])
    rw [show power = 2 / area * (Λ * speed) by unfold power; ring]
    exact mul_le_mul_of_nonneg_right e (mul_nonneg Λ_pos.le speed_pos.le)
  rw [r]
  tiny_linarith [mul_le_of_le_one_left power_pos.le ok.taper.2, power_pos]

namespace Path
variable {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b : 𝓡}
variable (h : Path d s fog z a b)
include h

/-- Euclidean estimate. Rescale width in u units. -/
lemma euclid {C} (hc : 0 ≤ C)
    (short : C * ((u d.f.time b - u d.f.time a) / S) * lip ≤ 1000000)
    (pay : ∀ t ∈ Icc a b, d.couple (s t) ≤ C + 2 * fog t) :
    d.Step fog z a b := by
  have cut : |(0 : 𝓡)| ≤ cut := by simpa using cut_pos.le
  refine h.energy (NearlyInternalOn.const 0)
    ((NearlyInternalOn.const C).mul .id) (fun _ _ => cut) ?_ ?_
  · intro x hx y hy _
    apply cheap
    unfold u at short
    rw [← mul_sub, sub_sub_sub_cancel_right, mul_div_cancel_left₀ _ S_pos.ne'] at short
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub hy.2 hx.1) hc)
      lip_pos.le).trans short
  intro t ht _ _ _
  have lo : 0 ≤ d.couple (s t) :=
    mul_nonneg zero_le_two (mul_nonneg (h.ok.amp_nonneg (h.profile.late t ht).pos) (off_nonneg _))
  refine ⟨0, C, (hasDerivAt_const _ _).hasDerivWithinAt, ?_, Priced.coarse cut ?_⟩
  · simpa using! ((hasDerivAt_id' t).const_mul C).hasDerivWithinAt (s := Icc a b)
  · simpa [abs_of_nonneg lo] using pay t ht

lemma core (hx : ∀ t ∈ Icc a b, |u d.f.time t| ≤ sp (-0.5)) :
    d.Step fog z a b := by
  refine h.euclid (sp_pos 1.1).le ?_ ?_
  · exact (col_lt (by norm_num) (by
      trop [norm_le_of_abs_le (hx a ⟨le_rfl, h.le⟩),
        norm_le_of_abs_le (hx b ⟨h.le, le_rfl⟩)])).le
  intro t ht
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg zero_le_two (h.foggy.nonneg t)))
  unfold couple
  exact (col_lt (sp_pos _).le (by
    trop [h.ok.amp_le (h.profile.late t ht), norm_off (h.k_nonneg ht)])).le

lemma window {σ l r}
    (ray : ∀ t ∈ Icc a b, Ray σ (u d.f.time t))
    (hit : ∀ t ∈ Icc a b, |u d.f.time t| ∈ Icc l r ∧ ‖1 - d.k (s t)‖ ≤ ‖Δ‖)
    (alt : r - l ≤ (pad - cut) * csqrt Δ ∨ ∀ t ∈ Icc a b, rate ≤ fog t) :
    d.Step fog z a b := by
  have bnd t (ht : t ∈ Icc a b) : d.couple (s t) ≤ 2 * rate :=
    let ⟨_, _, i⟩ := h.rates ht
    (i.near (ray t ht).upper).rate_cap h.ok (h.k_nonneg ht) (hit t ht).2
  rcases alt with short | paid
  · have pos := mul_nonneg zero_le_two rate_pos.le
    refine h.euclid pos ?_ (fun t ht => (bnd t ht).trans (le_add_of_nonneg_right
      (mul_nonneg zero_le_two (h.foggy.nonneg t))))
    have width : u d.f.time b - u d.f.time a ≤ r - l := by
      have ha := left_mem_Icc.mpr h.le
      have hb := right_mem_Icc.mpr h.le
      have x := (hit a ha).1
      have y := (hit b hb).1
      rw [(ray _ ha).abs_eq] at x
      rw [(ray _ hb).abs_eq] at y
      rcases (ray _ ha).sign with rfl | rfl <;> tiny_linarith [x.1, x.2, y.1, y.2]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (width.trans short) S_pos.le) pos) lip_pos.le) ?_
    rw [pad_width, show 2 * rate * (5 * lip * csqrt Δ / S) * lip = 6 * (lip ^ 2 * Λ) by
      unfold rate; field_simp [S_pos.ne', sqrtΔ_pos.ne']; ring, square]
    norm_num
  · refine h.euclid (le_refl (0 : 𝓡)) (by norm_num) ?_
    intro t ht
    rw [zero_add]
    exact (bnd t ht).trans (mul_le_mul_of_nonneg_left (paid t ht) zero_le_two)

/-! ## Partition -/

omit [Separated p] in
lemma split_abs (x)
    (inside : ∀ i j, Path d s fog z i j → Icc i j ⊆ Icc a b →
      (∀ t ∈ Icc i j, |u d.f.time t| ≤ x) → d.Step fog z i j)
    (out : ∀ i j, Path d s fog z i j → Icc i j ⊆ Icc a b →
      (∀ t ∈ Icc i j, x ≤ |u d.f.time t|) → d.Step fog z i j) :
    d.Step fog z a b := by
  refine h.split (-x) (fun i j g sub l =>
    out i j g sub (fun t ht => le_trans (by tiny_linarith [l t ht]) (neg_le_abs _))) ?_
  intro i j g sub r
  exact g.split x
    (fun i j g sub' l => inside i j g (sub'.trans sub)
      (fun t ht => abs_le.mpr ⟨r t (sub' ht), l t ht⟩))
    (fun i j g sub' r => out i j g (sub'.trans sub)
      (fun t ht => (r t ht).trans (le_abs_self _)))

lemma grazes {t} (ht : t ∈ Icc a b) (k : |u d.f.time t| ≤ sp 0.9) :
    Grazes d.m (u d.f.time t) (d.k (s t)) :=
  let ⟨_, _, i⟩ := h.rates ht
  (i.near k).grazes h.ok

lemma crossing {σ} (hi : 2 ≤ d.m)
    (ray : ∀ t ∈ Icc a b, Ray σ (u d.f.time t))
    (cross : ∀ t ∈ Icc a b, |(|u d.f.time t|) - loc d.m| ≤ rim d.m) :
    d.Step fog z a b := by
  refine h.window (l := loc d.m - rim d.m) (r := loc d.m + rim d.m) ray
    (fun t ht => ⟨?_, (h.grazes ht (ray t ht).upper).hit hi (cross t ht)⟩) ?_
  · obtain ⟨_, _⟩ := abs_le.mp (cross t ht)
    constructor <;> tiny_linarith
  cases h.foggy with
  | high => exact .inr fun t ht => damp_hit hi (cross t ht)
  | clear bound =>
    left
    rw [show loc d.m + rim d.m - (loc d.m - rim d.m) = 2 * rim d.m by ring, pad_width]
    have := lip_pos
    have := sqrtΔ_pos
    exact (col_lt (by positivity) (by trop [norm_loc hi, norm_rim hi, bound])).le

lemma ray_high {σ} (hi : 2 ≤ d.m)
    (r : ∀ t ∈ Icc a b, Ray σ (u d.f.time t)) :
    d.Step fog z a b := by
  have out i j (g : Path d s fog z i j) (sub : Icc i j ⊆ Icc a b)
      (o : ∀ t ∈ Icc i j, rim d.m ≤ |(|u d.f.time t|) - loc d.m|) : d.Step fog z i j :=
    g.ray (fun t ht => (g.grazes ht (r t (sub ht)).upper).out_safe hi (o t ht))
      (fun t ht => r t (sub ht))
  refine h.split_abs (loc d.m - rim d.m) (fun i j g sub l =>
    out i j g sub (fun t ht => le_trans (by tiny_linarith [l t ht]) (neg_le_abs _))) ?_
  intro i j g sub lo
  refine g.split_abs (loc d.m + rim d.m) ?_ (fun i j g s h =>
    out i j g (s.trans sub) (fun t ht => le_trans (by tiny_linarith [h t ht]) (le_abs_self _)))
  intro i j g s hi'
  refine g.crossing hi (fun t ht => r t (sub (s ht))) (fun t ht => abs_le.mpr ?_)
  constructor <;> tiny_linarith [lo t (s ht), hi' t ht]

lemma partition (w) (hw : sp (-0.5) ≤ w)
    (inside : ∀ i j, Path d s fog z i j → (∀ t ∈ Icc i j, |u d.f.time t| ≤ w) →
      d.Step fog z i j)
    (ray : ∀ i j, Path d s fog z i j → (∀ t ∈ Icc i j, w ≤ |u d.f.time t|) →
      ∀ σ, (∀ t ∈ Icc i j, Ray σ (u d.f.time t)) → d.Step fog z i j) :
    d.Step fog z a b := by
  refine h.split_abs (sp 0.9) ?_ (fun _ _ g _ => g.far)
  intro i j g _ hi
  refine g.split_abs w (fun i j g _ => inside i j g) ?_
  intro i j g sub lo
  refine g.split 0 ?_ ?_
  · intro i j g s x
    refine ray i j g (fun t ht => lo t (s ht)) (-1)
      (fun t ht => ⟨.inr rfl, ?_, hi t (sub (s ht))⟩)
    rw [neg_one_mul, ← abs_of_nonpos (x t ht)]
    exact hw.trans (lo t (s ht))
  · intro i j g s x
    refine ray i j g (fun t ht => lo t (s ht)) 1
      (fun t ht => ⟨.inl rfl, ?_, hi t (sub (s ht))⟩)
    rw [one_mul, ← abs_of_nonneg (x t ht)]
    exact hw.trans (lo t (s ht))

lemma high (hi : 2 ≤ d.m) : d.Step fog z a b :=
  h.partition _ le_rfl (fun _ _ g => g.core) (fun _ _ g _ _ => g.ray_high hi)

lemma low (lo : d.m = 1)
    (center : ∀ i j, Path d s fog z i j →
      (∀ t ∈ Icc i j, |v d.f.time t| ≤ cut) → d.Step fog z i j) :
    d.Step fog z a b := by
  refine h.partition (cut * csqrt Δ) (col_lt (mul_nonneg cut_pos.le sqrtΔ_pos.le)
    (by trop [])).le ?_ ?_
  · intro i j g inner
    refine center i j g fun t ht => ?_
    rw [v_eq, abs_div, abs_of_pos sqrtΔ_pos]
    exact (div_le_iff₀ sqrtΔ_pos).mpr (inner t ht)
  intro i j g l σ ray
  have k t (ht : t ∈ Icc i j) : Grazes 1 (u d.f.time t) (d.k (s t)) :=
    lo ▸ g.grazes ht (ray t ht).upper
  refine g.split_abs (pad * csqrt Δ) ?_ ?_
  · intro i j g sub hi
    exact g.window (fun t ht => ray t (sub ht)) (fun t ht =>
      ⟨⟨l t (sub ht), hi t ht⟩, (k t (sub ht)).in_pad (hi t ht)⟩)
      (.inl (sub_mul ..).ge)
  · intro i j g sub out
    exact g.ray (fun t ht => (k t (sub ht)).out_pad (out t ht))
      (fun t ht => ray t (sub ht))

end Path
end Tone
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
