import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.Geometry.LittleDisks

/-!
Smooth cutoff functions interpolate between the constant ends of an interval. Sweeping the cutoff
gives a family of regular profiles for cups and caps.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

open Set Filter _root_.Topology
open LittleDisks (Homothety)
open scoped ContDiff

/-- Scalar flow, submersion on active values `A` (typically (-1,1)). All collars here are
uniform in x. -/
structure Flow (b : ℝ × ℝ → ℝ) (A : Set ℝ := Ioo (-1) 1) : Prop where
  smooth : ContDiff ℝ ∞ b
  mem (z) : b z ∈ Icc (-1) 1
  sub (z) : b z ∈ A → fderiv ℝ b z ≠ 0
  mono (x : ℝ) : Monotone (fun t => b (x, t))
  collar : ∃ d : ℝ, d < 1 ∧ ∀ x t, (t ≤ -d → b (x, t) = b (x, -1)) ∧
    (d ≤ t → b (x, t) = b (x, 1))

structure RegularProfile (u : ℝ → ℝ) (A : Set ℝ := Ioo (-1) 1) : Prop where
  smooth : ContDiff ℝ ∞ u
  mem (x) : u x ∈ Icc (-1) 1
  sub (x) : u x ∈ A → deriv u x ≠ 0

structure SmoothCutoff where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  neg (x : ℝ) : f (-x) = -f x
  mem (x) : f x ∈ Icc (-1) 1
  mono : Monotone f
  pos (x) : f x ∈ Ioo (-1) 1 → 0 < deriv f x
  tail : ∃ d : ℝ, d < 1 ∧ ∀ x : ℝ, d ≤ x → f x = 1

namespace SmoothCutoff

instance : CoeFun SmoothCutoff (fun _ => ℝ → ℝ) := ⟨f⟩

variable (s : SmoothCutoff)

def Fix (d : ℝ) := ∀ x : ℝ, x ∈ Icc (-d) d → s x = x

def interval (g : Homothety ℝ) (x : ℝ) := s (g⁻¹.f x)

def doubleProfile (g h : Homothety ℝ) (x : ℝ) :=
  s.interval g x - s.interval h x - 1

def step (t : ℝ) := (1 + s t) / 2

def sweep (a b : ℝ → ℝ) (z : ℝ × ℝ) := a z.1 + (b z.1 - a z.1) * s.step z.2

def cup (g h : Homothety ℝ) := s.sweep (fun _ => -1) (s.doubleProfile g h)

def cap (g h : Homothety ℝ) := s.sweep (fun x => -s.doubleProfile g h x) (fun _ => 1)

lemma west {x : ℝ} (hx : x ≤ -1) : s x = -1 := by
  obtain ⟨d, hd, h⟩ := s.tail
  simpa only [s.neg x, neg_neg] using congrArg Neg.neg (h (-x) (by linarith))

lemma east {x : ℝ} (hx : 1 ≤ x) : s x = 1 := by
  obtain ⟨d, hd, h⟩ := s.tail
  exact h x (hd.le.trans hx)

lemma zero : s 0 = 0 := by
  have := s.neg 0
  rw [neg_zero] at this
  linarith

theorem available {d : ℝ} (hd : d < 1) : ∃ s : SmoothCutoff, s.Fix d := by
  obtain ⟨a, hd', ha⟩ := exists_between (max_lt hd zero_lt_one)
  obtain ⟨b, ab, hb⟩ := exists_between ha
  have da := (le_max_left _ _).trans_lt hd'
  have az := (le_max_right _ _).trans_lt hd'
  let k (x : ℝ) := Real.smoothTransition ((x - a) / (b - a))
  have kp : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have km : Monotone k := fun _ _ e => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right e _) (sub_nonneg.mpr ab.le))

  have kl (x) (hx : x ≤ a) : k x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      ((div_le_iff₀ (by linarith : 0 < b - a)).mpr (by linarith))
  have ku (x) (hx : b ≤ x) : k x = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by linarith : 0 < b - a)).mpr (by linarith))
  let s (x : ℝ) := x + k x * (1 - x) - k (-x) * (1 - -x)
  have sp : ContDiff ℝ ∞ s :=
    (contDiff_id.add (kp.mul (contDiff_const.sub contDiff_id))).sub
      ((kp.comp contDiff_id.neg).mul (contDiff_const.sub contDiff_id.neg))
  have sn (x) : s (-x) = -s x := by dsimp [s]; rw [neg_neg]; ring
  have sf : ∀ x ∈ Icc (-d) d, s x = x := by
    rintro x ⟨hx, hx'⟩
    dsimp [s]
    rw [kl x (by linarith), kl (-x) (by linarith)]
    ring
  have sl (x) (hx : -a ≤ x) : s x = x + k x * (1 - x) := by
    dsimp [s]; rw [kl (-x) (by linarith), zero_mul, sub_zero]
  have su (x) (hx : b ≤ x) : s x = 1 := by
    rw [sl _ (by linarith), ku _ hx]; ring

  have D (x) (hx : 0 ≤ x) : 0 ≤ deriv s x ∧ (s x ≠ 1 → 0 < deriv s x) := by
    by_cases big : 1 ≤ x

    · have e : s =ᶠ[𝓝 x] fun _ => 1 :=
        (eventually_ge_nhds (hb.trans_le big)).mono fun _ => su _
      rw [e.deriv_eq, deriv_const]
      exact ⟨le_rfl, fun h => absurd e.self_of_nhds h⟩
    have e : s =ᶠ[𝓝 x] fun y => y + k y * (1 - y) :=
      (eventually_ge_nhds (by linarith : -a < x)).mono fun _ => sl _
    have eq := ((hasDerivAt_id' x).add
      (((kp.differentiable (by simp) x).hasDerivAt).mul
        ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))))
    have eq' : deriv s x = 1 + (deriv k x * (1 - x) + k x * (0 - 1)) :=
      e.deriv_eq.trans eq.deriv
    have p := mul_nonneg (km.deriv_nonneg (x := x)) (by linarith : 0 ≤ 1 - x)
    have kx : k x ≤ 1 := Real.smoothTransition.le_one _
    constructor
    · linarith
    · intro h
      have : k x ≠ 1 := by
        intro hh
        apply h
        rw [sl x (by linarith), hh]
        ring
      linarith [lt_of_le_of_ne kx this]
  have sym (x) : deriv s x = deriv s (-x) := by
    have h₁ := ((sp.differentiable (by simp) (-x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).neg)).deriv
    have h₂ := ((sp.differentiable (by simp) x).hasDerivAt.neg).deriv

    change deriv (fun z => s (-z)) x = deriv s (-x) * -1 at h₁
    rw [show (fun z => s (-z)) = -s from funext sn, h₂] at h₁
    linarith
  have sm : Monotone s := monotone_of_deriv_nonneg (sp.differentiable (by simp)) <| by
    intro x
    rcases le_total 0 x with h | h
    · exact (D x h).1
    · rw [sym]
      exact (D _ (by linarith)).1
  have le (x) : s x ≤ 1 := (sm (le_max_left x b)).trans_eq (su _ (le_max_right ..))
  refine ⟨⟨s, sp, sn, fun x => ⟨?_, le x⟩, sm, ?_, b, hb, su⟩, sf⟩
  · linarith [le (-x), sn x]
  · rintro x ⟨h, h'⟩
    rcases le_total 0 x with g | g
    · exact (D x g).2 h'.ne
    · rw [sym]
      apply (D _ (by linarith)).2
      rw [sn]; linarith

lemma interval_mono (g : Homothety ℝ) : Monotone (s.interval g) := s.mono.comp g⁻¹.mono.monotone

lemma interval_low {g : Homothety ℝ} {x} (hx : x ≤ g.lo) : s.interval g x = -1 :=
  s.west ((g.low _).mpr hx)

lemma interval_high {g : Homothety ℝ} {x} (hx : g.hi ≤ x) : s.interval g x = 1 :=
  s.east ((g.high _).mpr hx)

lemma interval_mul (g h : Homothety ℝ) (x) : s.interval (g*h) x = s.interval h (g⁻¹.f x) := by
  simp only [interval, mul_inv_rev, Homothety.mul_f]

lemma scale_deriv (g : Homothety ℝ) (x) : HasDerivAt g.f g.r x := by
  have h := ((hasDerivAt_id' x).const_mul g.r).const_add g.c
  rw [mul_one] at h
  exact h

lemma interval_deriv {g : Homothety ℝ} {x} (hx : s.interval g x ∈ Ioo (-1) 1) :
    0 < deriv (s.interval g) x := by
  rw [show deriv (s.interval g) x = _ from
    ((s.smooth.differentiable (by simp) _).hasDerivAt.comp x (scale_deriv g⁻¹ x)).deriv]
  exact mul_pos (s.pos _ hx) g⁻¹.pos

lemma interval_regularProfile (g : Homothety ℝ) : RegularProfile (s.interval g) where
  smooth := s.smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  mem _ := s.mem _
  sub _ hx := (s.interval_deriv hx).ne'

lemma doubleProfile_left {g h : Homothety ℝ} {x} (hx : x ≤ h.lo) :
    s.doubleProfile g h x = s.interval g x := by
  rw [doubleProfile, s.interval_low hx]; ring

lemma doubleProfile_right {g h : Homothety ℝ} {x} (hx : g.hi ≤ x) :
    s.doubleProfile g h x = -s.interval h x := by
  rw [doubleProfile, s.interval_high hx]; ring

lemma doubleProfile_regularProfile {g h : Homothety ℝ} (le : g.hi ≤ h.lo) :
    RegularProfile (s.doubleProfile g h) where
  smooth := ((s.interval_regularProfile g).smooth.sub (s.interval_regularProfile h).smooth).sub contDiff_const
  mem x := by
    rcases le_total x h.lo with hx | hx
    · rw [s.doubleProfile_left hx]
      exact s.mem _
    · rw [s.doubleProfile_right (le.trans hx)]
      obtain ⟨a, b⟩ := (s.interval_regularProfile h).mem x
      constructor <;> linarith
  sub x hx := by
    by_cases left : x < h.lo
    · rw [s.doubleProfile_left left.le] at hx
      have e : s.doubleProfile g h =ᶠ[𝓝 x] s.interval g :=
        (eventually_le_nhds left).mono fun _ hy => s.doubleProfile_left hy
      rw [e.deriv_eq]
      exact (s.interval_regularProfile g).sub _ hx
    by_cases right : g.hi < x
    · rw [s.doubleProfile_right right.le] at hx
      have e : s.doubleProfile g h =ᶠ[𝓝 x] -(s.interval h) :=
        (eventually_ge_nhds right).mono fun _ hy => s.doubleProfile_right hy
      rw [e.deriv_eq, ((s.interval_regularProfile h).smooth.differentiable
            (by simp) x).hasDerivAt.neg.deriv]
      apply neg_ne_zero.mpr
      apply (s.interval_regularProfile h).sub
      obtain ⟨_, _⟩ := hx
      constructor <;> linarith

    rw [s.doubleProfile_left ((le_of_not_gt right).trans le), s.interval_high
        (le.trans (le_of_not_gt left))] at hx
    exact (lt_irrefl _ hx.2).elim

lemma step_smooth : ContDiff ℝ ∞ s.step :=
  (contDiff_const.add s.smooth).div_const _

lemma step_mem (x) : s.step x ∈ Icc 0 1 := by
  obtain ⟨_, _⟩ := s.mem x
  rw [step]; constructor <;> linarith

lemma step_low {x} (hx : x ≤ -1) : s.step x = 0 := by
  rw [step, s.west hx]; ring

lemma step_high {x} (hx : 1 ≤ x) : s.step x = 1 := by
  rw [step, s.east hx]; ring

lemma step_neg (x) : s.step (-x) = 1 - s.step x := by
  rw [step, s.neg, step]; ring

lemma step_pos {x} (hx : s.step x ∈ Ioo 0 1) : 0 < deriv s.step x := by
  rw [step] at hx
  obtain ⟨_, _⟩ := hx
  have h : HasDerivAt s.step ((deriv s.f x)/2) x :=
    ((s.smooth.differentiable (by simp) x).hasDerivAt.const_add _).div_const _
  rw [h.deriv]
  exact half_pos (s.pos x (by constructor <;> linarith))

lemma step_tail : ∃ d : ℝ, d < 1 ∧ ∀ t, (t ≤ -d → s.step t = 0) ∧ (d ≤ t → s.step t = 1) := by
  obtain ⟨d, hd, h⟩ := s.tail
  refine ⟨d, hd, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [← neg_neg t, s.step_neg, step, h (-t) (by linarith)]; ring

  · rw [step, h t ht]; ring

lemma sweep_step0 {t} (e : s.step t = 0) (a b : ℝ → ℝ) (x) : s.sweep a b (x, t) = a x := by
  simp only [sweep, e, mul_zero, add_zero]

lemma sweep_step1 {t} (e : s.step t = 1) (a b : ℝ → ℝ) (x) : s.sweep a b (x, t) = b x := by
  simp only [sweep, e]; ring

lemma sweep_bot (a b : ℝ → ℝ) (x) : s.sweep a b (x, -1) = a x :=
  s.sweep_step0 (s.step_low le_rfl) a b x

lemma sweep_top (a b : ℝ → ℝ) (x) : s.sweep a b (x, 1) = b x :=
  s.sweep_step1 (s.step_high le_rfl) a b x

end SmoothCutoff

end

end OAI.Geometry.Skein.CupCap
