module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Line
public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.Langlands.CAT0Line

/-!
# Rewind a cold line from infinity

For sr-translation §29. Given hot end `h` and a prospective cold trajectory `s t`,
we rewind from cold infinity along `h`. A geometric unit-step error yields uniform tail error.
This supplies hot lines with the chosen cold asymptote and precise accuracy.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

/-- Telescoping geometric errors. -/
lemma tail_four (D : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (tri : ∀ a c b, a ≤ b → b ≤ c → D a c ≤ D a b + D b c)
    {r : ℝ} (nonneg : ∀ x, r ≤ x → 0 ≤ w x)
    (decay : ∀ x, r ≤ x → 4 * w (x+1) ≤ 3 * w x)
    (step : ∀ x y, r ≤ x → x ≤ y → y ≤ x+1 → D x y ≤ w x)
    {x y : ℝ} (hx : r ≤ x) (h : x ≤ y) :
    D x y ≤ 4 * w x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y-x)
  induction n generalizing x with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases he : y ≤ x+1
    · linarith [step x y hx h he, nonneg x hx]
    push Not at he
    rw [Nat.cast_succ] at hn
    refine (tri x y (x+1) (by linarith) he.le).trans ?_
    have hh := ih (x := x+1) (by linarith) he.le (by linarith)
    linarith [decay x hx, step x (x+1) hx (by linarith) le_rfl]

variable {X : Type*} [MetricSpace X]

def rewind (h : Tits X) (s : ℝ → X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨s 0⟩
  limUnder atTop fun u => h.ray (s u) (u - t)

def drift (h : Tits X) (s : ℝ → X) (t u : ℝ) :=
  dist (s t) (h.ray (s u) (u - t))

def Windy (h : Tits X) (s : ℝ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ u, t ≤ u → drift h s t u ≤ ε

lemma windy_of_approx {h : Tits X} {s : ℝ → X}
    (hyp : ∀ ε : ℝ, 0 < ε → ∃ s', Windy h s' ∧ ∀ t, dist (s t) (s' t) ≤ ε) :
    Windy h s := by
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨p, hp, hp'⟩ := hyp _ he'
  filter_upwards [hp _ he'] with t ht
  intro u hu
  calc
    _ ≤ dist (s t) (p t) + drift h p t u +
        dist (h.ray (p u) (u-t)) (h.ray (s u) (u-t)) :=
      (dist_triangle ..).trans (add_le_add_left (dist_triangle ..) _)
    _ ≤ _ := by
      have := h.ray_dist_le (p u) (s u) (u-t)
      rw [dist_comm (p u)] at this
      linarith [hp' t, hp' u, ht u hu]

variable [CAT0 X]

lemma backflow (h : Tits X) (x : X) {v u t : ℝ}
    (ht : t ≤ u) (hu : u ≤ v) :
    h.ray (h.ray x (v-u)) (u-t) = h.ray x (v-t) := by
  rw [h.ray_ray x (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]
  congr 1; ring

lemma back_le (h : Tits X) (s : ℝ → X) {t u v} (ht : t ≤ u) (hu : u ≤ v) :
    dist (h.ray (s u) (u-t)) (h.ray (s v) (v-t)) ≤ drift h s u v := by
  rw [← backflow h (s v) ht hu]
  exact h.ray_dist_le ..

lemma drift_triangle (h : Tits X) (s : ℝ → X) (t v u) (ht : t ≤ u) (hu : u ≤ v) :
    drift h s t v ≤ drift h s t u + drift h s u v :=
  (dist_triangle ..).trans (add_le_add le_rfl (back_le h s ht hu))

namespace Windy

variable [CompleteSpace X] {h : Tits X} {s : ℝ → X}

lemma tends (H : Windy h s) (t : ℝ) :
    Tendsto (fun u => h.ray (s u) (u-t)) atTop (𝓝 (rewind h s t)) := by
  let : Nonempty X := ⟨s 0⟩
  unfold rewind
  apply tendsto_nhds_limUnder
  apply CompleteSpace.complete
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  intro ε he
  obtain ⟨r, hr⟩ := eventually_atTop.1 (H _ (half_pos he))
  refine ⟨(fun u => h.ray (s u) (u-t)) '' Set.Ici (max t r),
    image_mem_map (mem_atTop _), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [Set.mem_Ici, max_le_iff] at hu hv
  rcases le_total u v with he' | he'
  · exact (back_le h s hu.1 he').trans_lt ((hr u hu.2 v he').trans_lt (half_lt_self he))
  · rw [dist_comm]
    exact (back_le h s hv.1 he').trans_lt ((hr v hv.2 u he').trans_lt (half_lt_self he))

lemma bound (H : Windy h s) {t c} (he : ∀ u, t ≤ u → drift h s t u ≤ c) :
    dist (s t) (rewind h s t) ≤ c :=
  le_of_tendsto (tendsto_const_nhds.dist (H.tends t))
    ((eventually_ge_atTop t).mono he)

lemma chills (H : Windy h s) : Chills (rewind h s) s := by
  apply Chills.symm
  apply tendsto_order.2
  constructor
  · exact fun _ he => Eventually.of_forall fun _ => he.trans_le dist_nonneg
  · exact fun _ he => (H _ (half_pos he)).mono fun _ ht => (H.bound ht).trans_lt (half_lt_self he)

lemma faces (H : Windy h s) : Faces (rewind h s) h := by
  intro t u he
  have hc : Continuous fun x => h.ray x (u-t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using fun x y => h.ray_dist_le x y (u-t))).continuous
  apply tendsto_nhds_unique _ (H.tends t)
  exact ((hc.tendsto _).comp (H.tends u)).congr'
    ((eventually_ge_atTop u).mono fun v hv => backflow h (s v) he hv)

end Windy

lemma ray_evi (h : Tits X) (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    dist y (h.ray x t) ^ 2 ≤
      dist y x ^ 2 + 2*t*h.busemann x y + t^2 * dist h 0 ^ 2 := by
  rw [dist_comm y,dist_comm y]
  exact h.dist_ray_sq_le x y ht

/-- Exponential end criterion. -/
lemma wind_of_deficit [CompleteSpace X] {h : Tits X} {s : ℝ → X} {c r b}
    (l : Ruler s (dist h 0 ^ 2)) (hc : 0 ≤ c) (hr : 3/4 ≤ r)
    (he : ∀ t, b ≤ t → ∀ u, t ≤ u → u ≤ t+1 →
      (u-t) * dist h 0 ^ 2 + h.busemann (s u) (s t) ≤ c * Real.exp (-r * (t-b))) :
    Windy h s ∧ ∀ t, b ≤ t →
      dist (rewind h s t) (s t) ≤ 4 * ((c+1) * Real.exp (-(r/2) * (t-b))) := by
  let e (t : ℝ) := Real.exp (-(r/2) * (t-b))
  have ee (t) : Real.exp (-r*(t-b)) = e t ^ 2 := by
    rw [sq]; unfold e; rw [←Real.exp_add]; congr 1; ring
  have step (t u : ℝ) (ht : b ≤ t) (hu : t ≤ u) (hu' : u ≤ t+1) :
      drift h s t u ≤ (c+1)*e t := by
    apply le_of_sq_le_sq _ (by unfold e; positivity)
    have hu₀ : 0 ≤ u-t := by linarith
    calc
      _ ≤ 2*(u-t)*((u-t)*dist h 0 ^ 2 + h.busemann (s u) (s t)) := by
        apply (ray_evi h (s u) (s t) hu₀).trans
        rw [l]; exact le_of_eq (by ring)
      _ ≤ 2*(u-t)*(c * Real.exp (-r*(t-b))) :=
          mul_le_mul_of_nonneg_left (he t ht u hu hu') (by positivity)
      _ ≤ _ := by
        rw [ee, ←mul_assoc, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith
  let w t := (c+1)*e t
  have decay (t : ℝ) (_ : b ≤ t) : 4*w (t+1) ≤ 3*w t := by
    have eq : Real.exp (r/2) * w (t+1) = w t := by
      unfold w e
      rw [mul_left_comm, ←Real.exp_add]; congr 2; ring
    rw [←eq, ←mul_assoc (3 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r/2)])
      (by unfold w e; positivity)
  have tail {x y} (hx : b ≤ x) (hxy : x ≤ y) := tail_four _ w (drift_triangle h s)
    (by intro t _; show 0 ≤ w t; unfold w e; positivity) decay step hx hxy
  have wi : Windy h s := by
    have we : Tendsto (fun t => 4*w t) atTop (𝓝 0) := by
      have ee' : Tendsto e atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right _ (-b) tendsto_id)
            |>.const_mul_atTop_of_neg (by linarith))
      simpa only [mul_zero] using (ee'.const_mul (c+1)).const_mul 4
    intro ε hε
    filter_upwards [eventually_ge_atTop b, we.eventually_le_const hε] with t ht he'
    exact fun u hu => (tail ht hu).trans he'
  refine ⟨wi, fun t ht => ?_⟩
  rw [dist_comm]
  exact wi.bound (fun u hu => tail ht hu)

/-! ### Parallel lines -/


omit [CAT0 X] in
lemma b_inf (h : Tits X) (o x : X) :
    Tendsto (fun t => (dist x (h.ray o t)^2 - t^2*dist h 0^2)/(2*t))
      atTop (𝓝 (h.busemann o x)) := h.tendsto_Q ..

lemma b_lip (h : Tits X) (x y : X) :
    |h.busemann x y| ≤ dist h 0 * dist x y := (h.abs_busemann x y).trans_eq (mul_comm ..)

lemma b_mid (h : Tits X) (o x y : X) :
    2*h.busemann o (interp x y (1/2)) ≤ h.busemann o x + h.busemann o y := by
  linarith [h.busemann_interp_le o x y (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)]

lemma ray_eq {h : Tits X} {x y : X} {t : ℝ} (ht : 0 ≤ t)
    (d : dist x y ^ 2 ≤ t^2 * dist h 0 ^ 2)
    (b : h.busemann x y ≤ -t * dist h 0 ^ 2) :
    h.ray x t = y := by
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((ray_evi h x y ht).trans ?_) le_rfl
  rw [dist_comm]
  nlinarith

variable {l u : ℝ → X} {q : ℝ} {h : Tits X}

lemma Faces.b (L : Faces l h) (s t) :
    h.busemann (l s) (l t) = (t-s)*dist h 0 ^ 2 := by
  wlog hs : t ≤ s generalizing s t
  · have := this t s (le_of_not_ge hs)
    linarith [Tits.busemann_add h (l t) (l s) (l t), Tits.busemann_self h (l t)]
  rw [←L hs, Tits.busemann_ray _ _ (sub_nonneg.mpr hs)]; ring

private lemma slope_zero (a b : ℝ) (h : ∀ t : ℝ, t*a ≤ b) : a = 0 := by
  by_contra hn
  have := h ((b+1)/a)
  rw [div_mul_cancel₀ _ hn] at this
  linarith

omit [CAT0 X] in
/-- Equality at full speed all along a line determines an increment exactly
by the cross term in the quadratic upper bound for distance squared. -/
lemma full_speed {f : X → ℝ} {v : ℝ}
    (lip : ∀ x y, |f x-f y| ≤ v * dist x y)
    (full : ∀ t : ℝ, f (l t) = f (l 0) + t*v^2)
    {z : X} {R r : ℝ} (cross : ∀ t, dist z (l t)^2 ≤ R + (t-r)^2 * v^2) :
    f z = f (l 0) + r*v^2 := by
  by_cases hv : v = 0
  · subst v; simpa [sub_eq_zero] using lip z (l 0)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (a := 2*v^2) (by positivity)
  rw [mul_zero]
  apply slope_zero _ (v^2 * (R+r^2*v^2))
  intro t
  have e := pow_le_pow_left₀ (abs_nonneg _) (lip z (l (-t))) 2
  rw [sq_abs,mul_pow,full] at e
  have d := e.trans (mul_le_mul_of_nonneg_left (cross (-t)) (sq_nonneg _))
  linarith only [d, sq_nonneg (f z - f (l 0))]

lemma Faces.cross (L : Faces l h)
    (lip : ∀ s t, dist (u s) (u t) ^ 2 ≤ (s-t)^2 * dist h 0 ^ 2)
    {R} (cross : ∀ s t, dist (u s) (l t) ^ 2 ≤ R + (t-s)^2 * dist h 0 ^ 2) :
    Faces u h := by
  have b (s) := full_speed (l := l) (f := h.busemann (l 0)) (by
    intro x y; rw [←Tits.busemann_add h _ y x, add_sub_cancel_left, dist_comm x]; exact b_lip ..)
    (by simp only [L.b, sub_self, zero_mul, zero_add, sub_zero]; exact fun _ => trivial) (cross s)
  intro s t hs
  apply ray_eq (sub_nonneg.mpr hs) (lip _ _)
  linarith [Tits.busemann_add h (l 0) (u t) (u s), b t, b s]

omit [CAT0 X] in
lemma Ruler.isLine (L : Ruler l q) : IsGeoLine l := by
  intro s t
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp ?_
  rw [mul_pow,L,L,sq_abs]; ring

lemma Faces.parallel (L : Faces l h) (U : Ruler u (dist h 0 ^ 2))
    {R} (p : ∀ s, dist (u s) (l s) ≤ R) :
    Faces u h := by
  intro s t hs
  have e : ∀ᶠ v in atTop, dist (u (t + -v)) (h.ray (l t) v) ≤ R := by
    filter_upwards [eventually_ge_atTop 0] with v hv
    have := L (show t + -v ≤ t by linarith)
    rw [show t - (t + -v) = v by ring] at this
    rw [this]; exact p _
  simpa using (((U.isLine.shift t).rev.ray).asymptotic_bounded h _ _ e (sub_nonneg.mpr hs)).symm

variable [CompleteSpace X]

lemma Ruler.hot (L : Ruler l q) : Faces l (titsBack l) := by
  intro s t hs
  rw [L.isLine.back_ray t (sub_nonneg.mpr hs),sub_sub_cancel]

lemma Ruler.speed (L : Ruler l q) : dist (titsBack l) 0 ^ 2 = q := by
  rw [L.isLine.back_speed,L]; ring

end OAI.NumberTheory.Langlands.BlochKato.SR
