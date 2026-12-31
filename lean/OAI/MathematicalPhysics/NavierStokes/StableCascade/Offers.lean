module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Lapse
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Watch
import OAI.Analysis.IncompressibleFlow.Cubature.Stopped


open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.IncompressibleFlow.Cubature OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Calendar Lens Analysis.IncompressibleFlow.Cubature
open scoped FastVector

variable [Scale] [P : Params] {i a b c j : ℕ}

/-! ## Low charges -/

abbrev lateral (i : ℕ) := Real.exp (vpow 0.01 i)
abbrev tilt (i : ℕ) := scalePower Expo.visc i

/-- Fee covering the step dust, stop traces, and any field correction.
Fits even in the deep prices. -/
public abbrev stampFee (i : ℕ) := chilly 0.0045 i

lemma toll_nonneg : 0 ≤ toll i := (Real.exp_pos _).le

/-! ## Walks -/

variable [Calendar] [Almanac] [Markers] [Cinema]
variable {d : Plan} {p : GeoBudget} {f : Film} {u y : ℕ → Flow} {x : R3}

namespace Play

/-- Price operator, knot j to target. -/
public def ticket (_ : Play d i p a f c u y) (x : R3) (j : ℕ) : Flow →ₗ[ℝ] R3 :=
  net p.ν (noiseStop i) (fun k => (f a k).duration) u c x j

variable (h : Play d i p a f c u y)

abbrev duration (f : Film) (a b c : ℕ) :=
  ∑ j ∈ Finset.Ico b c, (f a j).duration

include h

lemma armed [Snapshots i] (hj : j ≤ c) : Armed i a j (f a j) :=
  Snapshots.armed (h.roll.seen (hj.trans h.knot))

section Basics
variable [sep : Separated P] [Funded i] [Snapshots i]

public lemma dt (hj : j < c) : (f a j).duration ∈ Icc 0 (2 * delta i a j) :=
  clock_bound (h.armed hj.le).duration_price

lemma dt_zero (hj : j < c) (np : ¬ Positive i j) : (f a j).duration = 0 :=
  (not_lt.mp ((h.armed hj.le).duration_pos.not.mpr np)).antisymm (h.dt hj).1

lemma noise_le (hj : j < c) (d : Dir) :
    ‖noise p.ν (f a j).duration d‖ ≤ noiseStop i := by
  rw [norm_noise, h.cost.ν]
  have hd := h.dt hj
  bank [hd.1, hd.2, tiny_step (i := i) (a := a) (j := j)]

lemma duration_le (hb : b ≤ c) :
    duration f a b c ≤ 4 := by
  have hd := Finset.sum_le_sum (s := Finset.Ico b c)
    (fun j hj => (h.dt (Finset.mem_Ico.mp hj).2).2)
  rw [← Finset.mul_sum] at hd
  simp only [delta, Finset.sum_Ico_sub _ hb] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left span_two zero_le_two).trans (by norm_num))

lemma tail_small (hb : b ≤ c) :
    lateral i * tail p.ν (noiseStop i) (tilt i) (duration f a b c) ≤ stampFee i / 4 := by
  have len := h.duration_le hb
  rw [tail, h.cost.ν]
  have tiltNeg :
      3 * tilt i ^ 2 * (scalePower Expo.visc i ^ 2)⁻¹ * duration f a b c -
        tilt i * noiseStop i / 2 ≤ -vpow 0.4 i := by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    bank [len]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr tiltNeg) (by norm_num)) (Real.exp_pos _).le).trans
      (by bank [])

omit [Snapshots i] [Funded i] in
lemma velocity (hj : j < c) (hx : x ∈ arena i a j) :
    JetBoundAt 1 1 1 (u j) x (high 950.1 i) :=
  (((h.observe hj).bound x hx).order (by rw [h.cost.k]; decide)).weaken
    h.cost.payroll

variable [Stamped i]

/-- In late years the entire change across a year is negligible;
no walks or chamber tests needed. -/
public lemma late (hb : b ≤ c) (ha : active < a) (hx : x ∈ bay i a c 0.06) :
    ‖y c x - y b x‖ ≤ (high 962 i)⁻¹ := by
  obtain ⟨z, k⟩ := h.correction
  have step j (hj : j < c) : ‖z (j + 1) x - z j x‖ ≤ delta i a j * high 1003 i := by
    have home := (bay_near (time_near hj.le (span_late ha)) self_near).bay hx
    have here := bay_arena (bay_mono (by norm_num) home)
    have mv := k.move hj
    have nn := delta_nonneg i a j
    by_cases hp : Positive i j
    · obtain ⟨g, hg, step⟩ := mv.positive hp
      have r := norm_rate_le p.ν (h.velocity hj here) ((mv.jet x here).order (by decide))
      have e := step x here
      rw [defect, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, sub_sub,
        dustFee, ite_eq_right ha.not_ge] at e
      apply (norm_le_norm_add_norm_sub' ..).trans
      refine (add_le_add le_rfl e).trans ?_
      bank [r, (hg.ready.jet x here).norm_le, (h.dt hj).1, (h.dt hj).2, nn, h.cost.ν]
    · rw [mv.paused hp _ here (by intro he; omega), sub_self, norm_zero]
      exact mul_nonneg nn (scalePower_pos ..).le
  have through := norm_sum_le_of_le (Finset.Ico b c) (fun j hj => step j (Finset.mem_Ico.mp hj).2)
  rw [← Finset.sum_mul, Finset.sum_Ico_sub (fun j => z j x) hb] at through
  simp only [delta, Finset.sum_Ico_sub _ hb] at through
  have out := k.change le_rfl x
  rw [norm_sub_rev] at out
  apply (norm_sub_le_norm_sub_add_norm_sub ..).trans
  refine (add_le_add out ((norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add through (k.change hb x)))).trans ?_
  rw [corrFee, ite_eq_right ha.not_ge]
  have late : span i a b c ≤ _ := span_late ha
  bank [late]

/-- For active years pass to the cubature scheme. -/
lemma convert (ha : a ≤ active) (hj : j < c) (hx : x ∈ bay i a j 0.04)
    {z z' : Flow} (jet : JetBoundOn 3 1 1 z (arena i a j) (stow i)) {v : R3}
    (good : ‖defect p.ν (f a j).duration (u j) z z' x - v‖ ≤ (f a j).duration * dustFee i a) :
    ‖z' x - step p.ν (f a j).duration (u j) z x - v‖ ≤
      (f a j).duration * (2 * dustFee i a) := by
  have hd := h.dt hj
  have tiny : (f a j).duration ≤ chilly 1 i := by bank [hd.2, delta_le i a j]
  have ball : Metric.closedBall x (1 / stow i) ⊆ arena i a j :=
    (Metric.closedBall_subset_closedBall (by bank [])).trans (bay_buffer hx)
  have visc : p.ν ∈ Icc 0 (stow i) := by rw [h.cost.ν]; constructor <;> bank []
  have cube := consistent (by bank []) visc hd.1 (by bank [tiny])
    ((h.velocity hj (bay_arena hx)).weaken (by bank [])) (jet.subset ball)
  rw [defect, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, sub_right_comm,
    sub_right_comm (z' x), sub_sub] at good
  rw [sub_right_comm, two_mul, mul_add]
  rw [norm_sub_rev] at cube
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add good
    (cube.trans (by rw [dustFee, ite_eq_left ha]; bank [hd.1, tiny])))

end Basics

variable [Propellant]

def reaches (_ : Play d i p a f c u y) (x : R3) (j : ℕ) (s : Visit) : Prop :=
  ∃ Y Z R, (Route.mk u (fun k => (f a k).duration) Y Z R).Trip i a j c x ∧
    Y j = s.x ∧ Z j = s.z ∧ R j = s.M

lemma reach_start : h.reaches x c ⟨x, 0, 1⟩ := by
  refine ⟨fun _ => x, 0, 1, ?_, rfl, rfl, rfl⟩
  have no {k} (hk : k ∈ Ico c c) := hk.2.not_ge hk.1
  exact {
    order := le_rfl
    timing hk := (no hk).elim
    step hk := (no hk).elim
    noise hk := by
      show ‖(0 : R3)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg zero_le_two (inv_nonneg.mpr (scalePower_pos ..).le)
    control hk := (no hk).elim
    target := rfl
    one := rfl
  }

lemma trip {s} (r : h.reaches x j s) :
    ∃ g : Route, g.Trip i a j c x ∧ g.y j = s.x ∧ g.m j = s.M := by
  obtain ⟨_, _, _, t, hx, _, hM⟩ := r
  exact ⟨_, t, hx, hM⟩

variable [Snapshots i] [sep : Separated P] [Funded i] [Weather i]

variable (ha : a ≤ active)
include ha

open Function in
lemma trial :
    Trial p.ν (noiseStop i) (fun k => (f a k).duration) u c x (h.reaches x) := by
  refine ⟨p.ν_pos.le, inv_pos.mpr (scalePower_pos ..), fun hk => (h.dt hk).1, h.reach_start, ?_⟩
  rintro j ⟨v, z, M⟩ hj r hz choice
  obtain ⟨Y, Z, R, t, hx, hz', hM⟩ := r
  dsimp only at hz hx hz' hM
  subst v z M
  refine ⟨update Y j _, update Z j _, update R j _, ?_,
    update_self .., update_self .., update_self ..⟩
  refine {
    order := hj.le
    timing hk := (h.armed hk.2.le).duration_price
    step := ?_
    noise := ?_
    control hk := Weather.reaches ha h.cost h.roll (h.observe hk.2)
    target := (update_of_ne hj.ne' ..).trans t.target
    one := (update_of_ne hj.ne' ..).trans t.one
  }
  · intro k hk
    simp only [Visit.prev, Route.pos, update_of_ne (show k + 1 ≠ j from (Nat.lt_succ_of_le hk.1).ne')]
    rcases hk.1.eq_or_lt with e | hlt
    · subst k
      rw [update_self, update_self, update_self, back]
      exact ⟨by abel, rfl⟩
    · rw [update_of_ne hlt.ne', update_of_ne hlt.ne', update_of_ne hlt.ne']
      exact t.step ⟨hlt, hk.2⟩
  · intro k hk
    dsimp only
    rcases hk.1.eq_or_lt with e | hlt
    · subst k
      rw [update_self, two_mul]
      exact norm_add_le_of_le hz.le (h.noise_le hj choice)
    · rw [update_of_ne hlt.ne']
      exact t.noise ⟨hlt, hk.2⟩

variable {B : ℝ}

public lemma local_price (hj : j ≤ c) (hB : 0 ≤ B) {w : Flow}
    (price : ∀ ⦃g : Route⦄, g.Trip i a j c x → ‖g.m j‖ * ‖w (g.y j)‖ ≤ B) :
    ‖h.ticket x j w‖ ≤ B := by
  refine (h.trial ha).locality hj hB fun s r => ?_
  obtain ⟨g, t, hx, hM⟩ := h.trip r
  rw [← hx, ← hM]
  exact ((g.m j).le_opNorm _).trans (price t)

/-! ## Walk accounting -/

variable [Stamped i]

public lemma rough (watch : Watch i a b c x) (hj : j ∈ Icc b c) (hB : 0 ≤ B) {w : Flow}
    (size : ∀ ⦃g : Route⦄, g.Trip i a j c x → ‖w (g.y j)‖ ≤ B) :
    ‖h.ticket x j w‖ ≤ toll i * B :=
  h.local_price ha hj.2 (mul_nonneg toll_nonneg hB)
    (fun _ t => mul_le_mul (watch.cost hj.1 t) (size t) (norm_nonneg _) toll_nonneg)

variable {T : ℕ → Flow}

public lemma carry (le : b ≤ c) (watch : Watch i a b c x) (hB : 0 ≤ B)
    (jet : ∀ j ∈ Ico b c, JetBoundOn 3 1 1 (T j) (arena i a j) (stow i))
    (steps : ∀ j ∈ Ico b c, ∃ w, ‖h.ticket x (j + 1) w‖ ≤ B ∧
      ∀ ⦃g : Route⦄, g.Trip i a (j + 1) c x → g.y (j + 1) ∈ arena i a j →
        ‖defect p.ν (f a j).duration (u j) (T j) (T (j + 1)) (g.y (j + 1)) -
          (f a j).duration • w (g.y (j + 1))‖ ≤ (f a j).duration * dustFee i a) :
    ‖T c x - h.ticket x b (T b)‖ ≤ 4 * B + stampFee i / 2 := by
  have nn : 0 ≤ 2 * dustFee i a := by rw [dustFee, ite_eq_left ha]; bank []
  refine ((h.trial ha).stopped (r := tilt i) (lat := lateral i)
    (fee := B + toll i * (2 * dustFee i a)) le (scalePower_pos ..).le (Real.exp_pos _).le ?_ ?_).trans ?_
  · intro j hj s r _
    obtain ⟨g, t, hx, hM⟩ := h.trip r
    rw [← hx, ← hM]
    have hb := (jet j hj _ (bay_arena (bay_mono (by norm_num) (watch hj.1 t)))).norm_le
    exact ((g.m j).le_opNorm _).trans
      ((mul_le_mul (watch.cost hj.1 t) hb (norm_nonneg _) toll_nonneg).trans (by bank []))
  · intro j hj
    obtain ⟨w, bw, approx⟩ := steps j hj
    have hs : b ≤ j + 1 := Nat.le_succ_of_le hj.1
    have hn := (h.dt hj.2).1
    change ‖h.ticket x (j + 1) _‖ ≤ _
    refine (norm_le_norm_add_norm_sub' _ (h.ticket x (j + 1) ((f a j).duration • w))).trans ?_
    rw [mul_add, mul_left_comm _ (toll ..)]
    refine add_le_add ?_ ?_
    · rw [map_smul, norm_smul_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left bw hn
    · rw [← map_sub]
      apply h.rough ha watch ⟨hs, hj.2⟩ (mul_nonneg hn nn)
      intro g t
      have here := bay_before (watch hs t)
      exact h.convert ha hj.2 here (jet _ hj) (approx t (bay_arena here))
  · refine (add_le_add (mul_le_mul_of_nonneg_right (h.duration_le le)
      (add_nonneg hB (mul_nonneg toll_nonneg nn))) (h.tail_small le)).trans ?_
    rw [mul_add, add_assoc, dustFee, ite_eq_left ha]
    exact add_le_add le_rfl (by bank [])

/-! ## Paying on a stretch -/

/-- Repeats encountered in the initial year can be charged low at assignment. -/
@[expose] public def Free (i a b c : ℕ) (x : R3) : Prop :=
  a = 0 → ∀ ⦃j⦄, j ∈ Ico b c → ¬ Positive i j →
    ∀ ⦃g : Route⦄, g.Trip i a (j + 1) c x →
      j = assign i ∧ Almanac.D i 0.18 (g.y (j + 1)) < 0.5

public lemma redeem (le : b ≤ c) (watch : Watch i a b c x) (free : Free i a b c x)
    (hB : 0 ≤ B)
    (price : d = .secant → ∀ ⦃j⦄, j ∈ Ico b c →
      ∀ ⦃w⦄, Source d i a j w → ‖h.ticket x (j + 1) w‖ ≤ B) :
    ‖y c x - h.ticket x b (y b)‖ ≤ 4 * B + stampFee i := by
  obtain ⟨z, z_ok⟩ := h.correction
  have kept : ‖z c x - h.ticket x b (z b)‖ ≤ 4 * B + stampFee i / 2 := by
    refine h.carry ha le watch hB ?_ ?_
    · exact fun _ hj => (z_ok.move hj.2).jet.weaken (by bank [])
    · intro j hj
      have m := z_ok.move hj.2
      by_cases pos : Positive i j
      · obtain ⟨w, sw, step⟩ := m.positive pos
        refine ⟨w, ?_, fun _ _ => step _⟩
        cases d
        · rw [sw.muted rfl, map_zero, norm_zero]; exact hB
        · exact price rfl hj sw
      · refine ⟨0, by simpa using hB, fun _ t hx => ?_⟩
        rw [h.dt_zero hj.2 pos, defect_short, Pi.sub_apply,
          m.paused pos _ hx (fun a => free a hj pos t),
          sub_self, zero_smul, sub_self, norm_zero, zero_mul]
  have out := z_ok.change le_rfl x
  rw [norm_sub_rev] at out
  have inp : ‖h.ticket x b (z b) - h.ticket x b (y b)‖ ≤ toll i * corrFee i a := by
    rw [← map_sub]
    exact h.rough ha watch ⟨le_rfl, le⟩ ((norm_nonneg _).trans out) (fun _ _ => z_ok.change le _)
  apply (norm_sub_le_norm_sub_add_norm_sub ..).trans
  refine (add_le_add out ((norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add kept inp))).trans ?_
  have small : corrFee i a + toll i * corrFee i a ≤ stampFee i / 2 := by
    rw [corrFee, ite_eq_left ha]
    bank []
  linarith only [small]

end Play
end StableCascade.PhysicalCascade.Score

end

end OAI.MathematicalPhysics.NavierStokes
