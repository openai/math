module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusPulse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Route matrix

Splitting the feedback program into scalar coefficients on the routes.
Also membership facts for the plan.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open Ep (K B)
open Finset

variable [Epoch]

section
variable [Cur]

@[simp] theorem target_mem (i : Ep.FIndex) : .inl i ∈ targets :=
  inl_mem_disjSum.mpr (mem_univ _)

@[simp] theorem target_drive (s : Spout) : .inr s ∈ targets ↔ s ∈ Ep.drives :=
  inr_mem_disjSum

@[simp] theorem mem_delays (d : ℤ) : d ∈ delays ↔ Lag d := by
  rw [delays, Finset.mem_Icc, Lag]
  omega

theorem lag_B : Lag B := by
  have := Ep.B_pos
  rw [Lag]
  omega

theorem mem_routes (r : Route) : r ∈ routes ↔ r.dst ∈ targets ∧ Lag r.lag := by
  rcases r with ⟨i, o, d, b⟩
  simp [routes]

variable {i : In} {o : Out} {r : Route}

theorem mem_from : r ∈ fromIn i ↔ r ∈ routes ∧ r.src = i :=
  mem_filter

theorem mem_to : r ∈ toOut o ↔ r ∈ routes ∧ r.dst = o :=
  mem_filter

theorem from_nonempty (i : In) : (fromIn i).Nonempty :=
  ⟨⟨i, .inl default, B, false⟩, mem_from.mpr ⟨(mem_routes _).mpr ⟨target_mem _, lag_B⟩, rfl⟩⟩

theorem to_nonempty (h : o ∈ targets) : (toOut o).Nonempty :=
  ⟨⟨default, o, B, false⟩, mem_to.mpr ⟨(mem_routes _).mpr ⟨h, lag_B⟩, rfl⟩⟩

@[simp] theorem stream_head (i : In) : .head i ∈ streams := by
  simp [streams]

@[simp] theorem stream_tail : .tail o ∈ streams ↔ o ∈ targets := by
  simp [streams]

@[simp] theorem mem_detect (p : Probe) : .detect p ∈ calcs := by
  simp [calcs]

@[simp] theorem mem_one (s : Stream) (n : ℕ) :
    .one s n ∈ calcs ↔ s ∈ streams ∧ n ∈ s.steps := by
  simp [calcs]

@[simp] theorem mem_fan (i : In) : .fan i ∈ calcs := by
  simp [calcs]

@[simp] theorem mem_collect : .collect o ∈ calcs ↔ o ∈ targets := by
  simp [calcs]

@[simp] theorem mem_branch : .branch r ∈ cables ↔ r ∈ routes := by
  simp [cables]

@[simp] theorem mem_restore : .restore o ∈ cables ↔ o ∈ targets := by
  simp [cables]

@[simp] theorem mem_calc {c : Calc} : .inl c ∈ nodes ↔ c ∈ calcs :=
  inl_mem_disjSum

@[simp] theorem mem_cable {k : Cable} : .inr k ∈ nodes ↔ k ∈ cables :=
  inr_mem_disjSum

theorem sum_toOut {A : Type*} [AddCommMonoid A] (h : o ∈ targets) (f : Route → A) :
    ∑ r ∈ toOut o, f r = ∑ d ∈ delays, ∑ i, ∑ b, f ⟨i, o, d, b⟩ := by
  have he : toOut o = image (fun (d, i, b) => ⟨i, o, d, b⟩)
      (delays ×ˢ univ ×ˢ univ) := by
    ext ⟨i, o', d, b⟩
    by_cases e : o' = o
    · subst o'; simp [mem_to, mem_routes, h]
    · simp [mem_to, e, Ne.symm e]
  rw [he, sum_image, sum_product]
  · simp only [sum_product]
  · rintro ⟨d, i, b⟩ - ⟨d', i', b'⟩ - e
    obtain ⟨rfl, -, rfl, rfl⟩ := Route.mk.inj e
    rfl

end

/-! ## Matrix entries -/

def Route.act (r : Route) (z : ℂ) : ℂ := if r.flip then star z else z

def impulse (t : ℤ) (i : In) (z : ℂ) : ℤ → In → ℂ :=
  fun j p => if j = t ∧ p = i then z else 0

open Complex (I)

/-- Real-linear response split into the coefficients for identity and
conjugation. Time index is at the output. -/
def Route.entry (r : Route) (R : Reply) (j : ℤ) : ℂ :=
  let v := R (impulse (j-r.lag) r.src 1) j r.dst
  let w := R (impulse (j-r.lag) r.src I) j r.dst
  (2 : ℂ)⁻¹ * (v - r.act I * w)

omit [Epoch] in
private theorem scalar_split (v w z : ℂ) :
    (2 : ℂ)⁻¹ * (v - star I * w) * star z + (2 : ℂ)⁻¹ * (v - I * w) * z =
    z.re • v + z.im • w := by
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.inv_re, Complex.inv_im] <;> ring

private theorem split [Cur] {R : Reply} (h : Proper R)
    (i : In) (o : Out) (d j : ℤ) (z : ℂ) :
    R (impulse (j-d) i z) j o =
      ∑ b, let r : Route := ⟨i, o, d, b⟩; r.entry R j * r.act z := by
  have e : impulse (j-d) i z =
      z.re • impulse (j-d) i 1 + z.im • impulse (j-d) i I := by
    funext n k
    simp only [impulse, Pi.add_apply, Pi.smul_apply]
    split
    · rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    · rw [smul_zero, smul_zero, add_zero]
  rw [e, h.linear.map_add, h.linear.map_smul, h.linear.map_smul, Fintype.sum_bool]
  exact (scalar_split (R (impulse (j-d) i 1) j o) (R (impulse (j-d) i I) j o) z).symm

theorem Proper.expand [Cur] {R : Reply} (h : Proper R)
    (f : ℤ → In → ℂ) (j : ℤ) (o : Out) (ho : o ∈ targets) :
    R f j o = ∑ r ∈ toOut o,
      r.entry R j * r.act (f (j-r.lag) r.src) := by
  have e : R f j = R (∑ d ∈ delays, ∑ i : In, impulse (j-d) i (f (j-d) i)) j := by
    refine h.delay _ _ _ (fun k hk => ?_)
    funext i
    simp only [Finset.sum_apply, impulse]
    rw [sum_eq_single_of_mem (j-k) ((mem_delays _).mpr hk)]
    · rw [show j-(j-k) = k by omega]
      simp
    · intro d _ hd
      have : k ≠ j-d := by omega
      simp [this]
  rw [e, sum_toOut ho]
  change (IsLinearMap.mk' R h.linear) _ j o = _
  simp only [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => split h i o d j (f _ _)

theorem Proper.entry_period [Cur] {R : Reply} (h : Proper R) (r : Route) (j : ℤ) :
    r.entry R (j+B) = r.entry R j := by
  have e (z : ℂ) :
      R (impulse (j+B-r.lag) r.src z) (j+B) = R (impulse (j-r.lag) r.src z) j := by
    rw [h.period]
    have f : (fun i => impulse (j+B-r.lag) r.src z (i+B)) = impulse (j-r.lag) r.src z := by
      funext i k
      simp only [impulse, show i+B = j+B-r.lag ↔ i = j-r.lag by omega]
    rw [f]
  simp only [Route.entry, e]

theorem Valid.entry_bound {R : ℋ Reply} (h : Valid R) (r : ℋ Route) (j : ℋ ℤ) :
    K.Bd (10^6) (r.entry R j) := by
  have v (z : ℂ) :
      K.Bd (10^6) (R (impulse (j-r.lag) r.src z) j r.dst) := by
    apply h.bound
    intro i p c hc
    evt [K.const_bd z c hc, K.const_bd (0 : ℂ) c hc] with hv h0
    rw [impulse]
    split
    · exact hv
    · exact h0
  have a : K.Bd 0 (r.act I) := by
    intro c hc
    evt [K.const_bd I c hc, K.const_bd (star I) c hc] with hv hw
    rw [Route.act]
    split
    · exact hw
    · exact hv
  have b := (v 1).sub ((a.mul (v I)).mono (zero_add _).le)
  exact ((K.const_bd (2 : ℂ)⁻¹).mul b).mono (zero_add _).le

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
