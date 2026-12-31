module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Centered angle representatives in K

`wrapAngle x` is the representative in `[-π,π)`. Basic API, in particular
for periodizing an angular cutoff. Not globally liftable, but the ambiguity
only occurs exactly at the cut locus (in K).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

variable [Zoom] {x y : K}

/-- The angle in `[-π,π)`. -/
def wrapAngle (x : K) : K := x - 2*K.pi*(x/(2*K.pi)+1/2).floor

theorem K.two_pi_pos : 0 < 2*pi := mul_pos zero_lt_two pi_pos

theorem wrapAngle_mem (x : K) : wrapAngle x ∈ Set.Ico (-K.pi) K.pi := by
  let y := x/(2*K.pi)+1/2
  have : wrapAngle x = 2*K.pi*(y-y.floor)-K.pi := by
    have e : 2*K.pi*y = x+K.pi := by
      dsimp only [y]
      rw [mul_add, mul_div_cancel₀ _ K.two_pi_pos.ne']
      ring
    rw [mul_sub, e, add_sub_right_comm, add_sub_cancel_right]
    rfl
  rw [this]
  constructor
  · exact le_sub_iff_add_le.mpr ((neg_add_cancel _).le.trans
      (mul_nonneg K.two_pi_pos.le (sub_nonneg.mpr y.floor_le)))
  · rw [sub_lt_iff_lt_add, ← two_mul]
    exact mul_lt_of_lt_one_right K.two_pi_pos (sub_lt_iff_lt_add'.mpr y.lt_floor_add_one)

theorem abs_wrapAngle_le_pi (x : K) : |wrapAngle x| ≤ K.pi :=
  abs_le.mpr ⟨(wrapAngle_mem x).1,(wrapAngle_mem x).2.le⟩

theorem PeriodicAngle.wrapAngle_eq {A : Type} {f : K → A}
    (hf : PeriodicAngle f) (x : K) : f (wrapAngle x) = f x :=
  hf.sub_period x (.floor _)

@[simp] theorem phase_wrapAngle (x : K) : KC.phase (wrapAngle x) = KC.phase x :=
  PeriodicAngle.phase.wrapAngle_eq x

@[simp] theorem cos_wrapAngle (x : K) : K.cos (wrapAngle x) = K.cos x :=
  PeriodicAngle.cos.wrapAngle_eq x

@[simp] theorem sin_wrapAngle (x : K) : K.sin (wrapAngle x) = K.sin x :=
  PeriodicAngle.sin.wrapAngle_eq x

theorem KC.wave_div_two_pi (x : K) : wave (x/(2*K.pi)) = phase x := by
  rw [wave, mul_div_cancel₀ _ K.two_pi_pos.ne']

theorem KC.phase_eq_phase_iff : phase x = phase y ↔ IntK ((x-y)/(2*K.pi)) := by
  rw [← wave_eq_one_iff, wave_div_two_pi, phase_sub, div_eq_one_iff_eq (phase_ne_zero _)]

theorem KC.exists_turn (h : phase x = phase y) : ∃ k, IntK k ∧ x = y + 2*K.pi*k :=
  ⟨_, phase_eq_phase_iff.mp h, by rw [mul_div_cancel₀ _ K.two_pi_pos.ne', add_sub_cancel]⟩

theorem KC.two_pi_le_of_phase (h : phase x = phase y) (hxy : y < x) :
    2*K.pi ≤ x-y := by
  have i := IntK.zero.add_one_le (phase_eq_phase_iff.mp h)
    (div_pos (sub_pos.mpr hxy) K.two_pi_pos)
  rwa [le_div_iff₀ K.two_pi_pos, zero_add, one_mul] at i

theorem KC.eq_of_phase (h : phase x = phase y) (hxy : |x-y| < 2*K.pi) :
    x = y := by
  rcases lt_trichotomy x y with hlt|he|hlt
  · rw [abs_sub_comm] at hxy
    exact (not_le_of_gt (lt_of_abs_lt hxy) (two_pi_le_of_phase h.symm hlt)).elim
  · exact he
  · exact (not_le_of_gt (lt_of_abs_lt hxy) (two_pi_le_of_phase h hlt)).elim

theorem wrapAngle_eq_of_phase (h : KC.phase x = KC.phase y)
    (hy : y ∈ Set.Ico (-K.pi) K.pi) : wrapAngle x = y :=
  KC.eq_of_phase ((phase_wrapAngle x).trans h)
    (abs_lt.mpr ⟨by linarith only [(wrapAngle_mem x).1, hy.2],
                  by linarith only [(wrapAngle_mem x).2, hy.1]⟩)

theorem wrapAngle_eq_self (h : x ∈ Set.Ico (-K.pi) K.pi) : wrapAngle x = x :=
  wrapAngle_eq_of_phase rfl h

@[simp] theorem wrapAngle_idem (x : K) : wrapAngle (wrapAngle x) = wrapAngle x :=
  wrapAngle_eq_self (wrapAngle_mem _)

theorem wrapAngle_eq_wrapAngle_iff :
    wrapAngle x = wrapAngle y ↔ KC.phase x = KC.phase y :=
  ⟨fun e => by rw [← phase_wrapAngle x, ← phase_wrapAngle y, e],
   fun h => wrapAngle_eq_of_phase (h.trans (phase_wrapAngle y).symm) (wrapAngle_mem _)⟩

theorem wrapAngle_eq_of_abs_lt (h : |x| < K.pi) : wrapAngle x = x :=
  wrapAngle_eq_self ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

@[simp] theorem wrapAngle_zero : wrapAngle 0 = 0 :=
  wrapAngle_eq_of_abs_lt (by rw [abs_zero]; exact K.pi_pos)

@[simp] theorem wrapAngle_neg_pi : wrapAngle (-K.pi) = -K.pi :=
  wrapAngle_eq_self ⟨le_rfl, neg_lt_self K.pi_pos⟩

@[simp] theorem wrapAngle_pi : wrapAngle K.pi = -K.pi :=
  wrapAngle_eq_of_phase (by rw [KC.phase_neg, KC.phase_pi, inv_neg, inv_one])
    ⟨le_rfl, neg_lt_self K.pi_pos⟩

theorem abs_wrapAngle_le (x : K) : |wrapAngle x| ≤ |x| := by
  rcases lt_or_ge |x| K.pi with h | h
  · rw [wrapAngle_eq_of_abs_lt h]
  · exact (abs_wrapAngle_le_pi _).trans h

theorem abs_wrapAngle_eq (h : |x| ≤ K.pi) : |wrapAngle x| = |x| := by
  rcases lt_or_eq_of_le (abs_le.mp h).2 with hy | rfl
  · rw [wrapAngle_eq_self ⟨(abs_le.mp h).1,hy⟩]
  · rw [wrapAngle_pi, abs_neg]

@[simp] theorem abs_wrapAngle_neg (x : K) : |wrapAngle (-x)| = |wrapAngle x| := by
  rw [wrapAngle_eq_wrapAngle_iff.mpr (show KC.phase (-x) = KC.phase (-wrapAngle x)
      by rw [KC.phase_neg, KC.phase_neg, phase_wrapAngle]),
    abs_wrapAngle_eq (by rw [abs_neg]; exact abs_wrapAngle_le_pi x), abs_neg]

theorem abs_wrapAngle_sub_comm (x y : K) :
    |wrapAngle (x-y)| = |wrapAngle (y-x)| := by rw [← abs_wrapAngle_neg, neg_sub]

theorem periodicAngle_wrapAngle : PeriodicAngle wrapAngle :=
  fun x _ hk => wrapAngle_eq_wrapAngle_iff.mpr (PeriodicAngle.phase x hk)

theorem wrapAngle_add (x y : K) :
    wrapAngle (x+y) = wrapAngle (wrapAngle x + wrapAngle y) :=
  wrapAngle_eq_wrapAngle_iff.mpr (by rw [KC.phase_add, KC.phase_add,
    phase_wrapAngle, phase_wrapAngle])

theorem wrapAngle_sub (x y : K) :
    wrapAngle (x-y) = wrapAngle (wrapAngle x - wrapAngle y) :=
  wrapAngle_eq_wrapAngle_iff.mpr (by rw [KC.phase_sub, KC.phase_sub,
    phase_wrapAngle, phase_wrapAngle])

theorem abs_wrapAngle_add_le (x y : K) :
    |wrapAngle (x+y)| ≤ |wrapAngle x| + |wrapAngle y| := by
  rw [wrapAngle_add]
  exact (abs_wrapAngle_le _).trans (abs_add_le ..)

/-! ## Prices -/

variable {p : ℝ}

theorem price_wrapAngle (x : K) : Price 0 (wrapAngle x) :=
  Price.pi_const.of_abs_le ((abs_wrapAngle_le_pi _).trans (le_abs_self _))

theorem Price.wrap_angle (h : Price p x) : Price p (wrapAngle x) :=
  h.of_abs_le (abs_wrapAngle_le _)

theorem High.wrap_angle (h : High p x) : High p (wrapAngle x) :=
  h.of_abs_le (abs_wrapAngle_le _)

theorem price_wrapAngle_iff :
    Price p (wrapAngle x) ↔ Price p (KC.phase x - 1) := by
  constructor
  · intro h
    rw [← KC.phase_zero, ← phase_wrapAngle]
    exact Price.phase_sub (by rw [sub_zero]; exact h)
  · intro h
    have h' : Price p (wrapAngle x / (2*K.pi)) := by
      apply h.norm.of_abs_le
      refine le_trans ?_ (le_abs_self _)
      rw [← phase_wrapAngle, ← KC.wave_div_two_pi]
      apply KC.wave_lower
      rw [abs_div, abs_of_pos K.two_pi_pos, div_le_iff₀ K.two_pi_pos]
      exact (abs_wrapAngle_le_pi x).trans (le_of_eq (by ring))
    have := h'.mul ((Price.ofNat 2).mul Price.pi_const)
    rwa [div_mul_cancel₀ _ K.two_pi_pos.ne', zero_add, add_zero] at this

theorem price_wrapAngle_sub_iff :
    Price p (wrapAngle (x-y)) ↔ Price p (KC.phase x - KC.phase y) := by
  rw [price_wrapAngle_iff, KC.phase_sub, div_sub_one (KC.phase_ne_zero _),
    ← price_norm_iff, KC.abs_div, KC.abs_phase, div_one, price_norm_iff]

theorem high_wrapAngle_iff :
    High p (wrapAngle x) ↔ High p (KC.phase x - 1) := by
  simp only [High, price_wrapAngle_iff]

theorem high_wrapAngle_sub_iff :
    High p (wrapAngle (x-y)) ↔ High p (KC.phase x - KC.phase y) := by
  simp only [High, price_wrapAngle_sub_iff]

theorem Price.wrapAngle_add (hx : Price p (wrapAngle x)) (hy : Price p (wrapAngle y)) :
    Price p (wrapAngle (x+y)) := by
  rw [ZoomCalc.wrapAngle_add]
  exact (hx.add hy).wrap_angle

theorem High.wrapAngle_add (hx : High p (wrapAngle x)) (hy : High p (wrapAngle y)) :
    High p (wrapAngle (x+y)) := by
  rw [ZoomCalc.wrapAngle_add]
  exact (hx.add hy).wrap_angle

theorem Price.wrapAngle_sub (hx : Price p (wrapAngle x)) (hy : Price p (wrapAngle y)) :
    Price p (wrapAngle (x-y)) := by
  rw [ZoomCalc.wrapAngle_sub]
  exact (hx.sub hy).wrap_angle

theorem High.wrapAngle_sub (hx : High p (wrapAngle x)) (hy : High p (wrapAngle y)) :
    High p (wrapAngle (x-y)) := by
  rw [ZoomCalc.wrapAngle_sub]
  exact (hx.sub hy).wrap_angle

theorem High.abs_lt_pi (h : High 0 x) : |x| < K.pi := by
  simpa only [abs_of_pos K.pi_pos] using h.abs_lt ExactPrice.pi_const.low

theorem High.wrap_angle_eq (h : High 0 x) : wrapAngle x = x :=
  wrapAngle_eq_of_abs_lt h.abs_lt_pi

theorem wrapAngle_add_of_high (hx : High 0 (wrapAngle x)) (hy : High 0 y) :
    wrapAngle (x+y) = wrapAngle x + y := by
  rw [wrapAngle_add, hy.wrap_angle_eq, (hx.add hy).wrap_angle_eq]

theorem wrapAngle_inc (hx : High 0 (wrapAngle x)) (hy : High 0 (y-x)) :
    wrapAngle y - wrapAngle x = y-x := by
  have h := wrapAngle_add_of_high hx hy
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

theorem Arc.wrap_angle {f : K → K} (hf : Arc f)
    (hd : ∀ t ∈ delta, High 0 (f t - f 0))
    {u : K} (hu : u ∈ delta) (h : High 0 (wrapAngle (f u))) :
    Arc (fun t => wrapAngle (f t)) := by
  refine ((hf.sub (.const (f u))).add (.const (wrapAngle (f u)))).congr
    fun t ht => (sub_eq_iff_eq_add.mp (wrapAngle_inc h ?_)).symm
  simpa only [sub_sub_sub_cancel_right] using (hd t ht).sub (hd u hu)

/-! ## Lifting -/

open Ultra

theorem Reads.arg_exists {z : KC} {u : Hy ℂ} (hz : Reads z u) :
    ∃ x : K, Reads x (Complex.arg u) ∧ |x| ≤ K.pi ∧ KC.ofK z.abs * KC.phase x = z := by
  have hm : Moderate (Complex.arg u) :=
    (Moderate.const Real.pi).of_bound (.of_abs_le (.of_forall
      ((Complex.abs_arg_le_pi _).trans (le_abs_self _))))
  obtain ⟨x,hx⟩ := hm.exists_value
  refine ⟨x,hx,hx.abs.le .pi_const (.of_forall (Complex.abs_arg_le_pi _)),?_⟩
  exact ((hz.norm.ofK.mul hx.phase).congr (.of_forall
    (Complex.norm_mul_exp_arg_mul_I _))).uniq hz

theorem KC.exists_phase_Ico (z : KC) :
    ∃ x ∈ Set.Ico (-K.pi) K.pi, ofK z.abs * phase x = z := by
  obtain ⟨u,hu⟩ := exists_reads z
  obtain ⟨x,_,_,he⟩ := hu.arg_exists
  exact ⟨_,wrapAngle_mem x,by rwa [phase_wrapAngle]⟩

theorem Reads.wrap_angle_exists {t : Hy ℝ} (h : Reads x t) :
    ∃ y : K, Reads y (Complex.exp (t * Complex.I)).arg ∧
      (wrapAngle x = y ∨ wrapAngle x = -K.pi ∧ y = K.pi) := by
  obtain ⟨y,hy,hm,he⟩ := h.phase.arg_exists
  refine ⟨y,hy,?_⟩
  rw [KC.abs_phase, KC.ofK_one, one_mul] at he
  rcases lt_or_eq_of_le (abs_le.mp hm).2 with h | rfl
  · exact .inl (wrapAngle_eq_of_phase he.symm ⟨(abs_le.mp hm).1,h⟩)
  · exact .inr ⟨(wrapAngle_eq_wrapAngle_iff.mpr he.symm).trans wrapAngle_pi, rfl⟩

variable {A R B S : Type} [Reps A R] [Reps B S] {U : Set A} {f : A → K}

theorem LiftsOn.wrap_angle (hf : LiftsOn f U)
    (h : ∀ a ∈ U, wrapAngle (f a) ≠ -K.pi) :
    LiftsOn (fun a => wrapAngle (f a)) U := by
  refine ⟨fun x => (Complex.exp (hf.model x * Complex.I)).arg, fun a ha x hx => ?_⟩
  dsimp only
  obtain ⟨y,hy,e⟩ := (hf.models ha hx).wrap_angle_exists
  rwa [e.resolve_right (fun g => h a ha g.1)]

theorem LiftsOn.post_wrap_angle (hf : LiftsOn f U) {g : A → K → B}
    (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.Icc (-K.pi) K.pi))
    (h : ∀ a ∈ U, wrapAngle (f a) = -K.pi → g a (-K.pi) = g a K.pi) :
    LiftsOn (fun a => g a (wrapAngle (f a))) U := by
  refine ⟨fun x => hg.model (x, (Complex.exp (hf.model x * Complex.I)).arg),
    fun a ha x hx => ?_⟩
  dsimp only
  obtain ⟨y,hy,(rfl|⟨e,rfl⟩)⟩ := (hf.models ha hx).wrap_angle_exists
  · exact hg.models ⟨ha, abs_le.mp (abs_wrapAngle_le_pi _)⟩ (hx.pair hy)
  · rw [e, h a ha e]
    exact hg.models ⟨ha, (neg_lt_self K.pi_pos).le, le_rfl⟩ (hx.pair hy)

theorem LiftsOn.comp_wrap_angle {g : K → B}
    (hg : LiftsOn g (Set.Icc (-K.pi) K.pi)) (h : g (-K.pi) = g K.pi)
    (hf : LiftsOn f U) :
    LiftsOn (fun a => g (wrapAngle (f a))) U :=
  hf.post_wrap_angle (hg.comp LiftsOn.id.snd (fun _ h => h.2)) (fun _ _ _ => h)

theorem lifts_comp_wrapAngle {g : K → B}
    (hg : LiftsOn g (Set.Icc (-K.pi) K.pi)) (h : g (-K.pi) = g K.pi) :
    Lifts (fun x => g (wrapAngle x)) := hg.comp_wrap_angle h .id

theorem lifts_abs_wrapAngle : Lifts (fun x => |wrapAngle x|) :=
  lifts_comp_wrapAngle LiftsOn.id.abs (abs_neg _)

/-! ## Periodized integration -/

omit [Reps B S] in
private theorem cut_eq [Zero B] {g : K → B} {ℓ : K} (h : ∀ x, g x ≠ 0 → |x| < K.pi/ℓ) :
    g (-K.pi/ℓ) = g (K.pi/ℓ) := by
  have h' x (hx : K.pi/ℓ ≤ |x|) : g x = 0 := not_ne_iff.mp (mt (h x) (not_lt.mpr hx))
  rw [neg_div, h' _ (by rw [abs_neg]; exact le_abs_self _), h' _ (le_abs_self _)]

/-- The periodization `x ↦ g(wrapAngle x / ℓ)`. -/
theorem lifts_wrapAngle_div [Zero B] {g : K → B} {ℓ : K} (hℓ : 0 < ℓ)
    (hg : Lifts g) (h : ∀ x, g x ≠ 0 → |x| < K.pi/ℓ) :
    Lifts (fun x => g (wrapAngle x / ℓ)) := by
  apply lifts_comp_wrapAngle ((LiftsOn.id.div (.const ℓ) (fun _ _ => hℓ.ne')).post hg)
  exact cut_eq h

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] [IntegrationTheory]
  {g : K → B}

theorem circleZ_wrapAngle (hg : LiftsOn g (Set.Icc (-K.pi) K.pi)) (h : g (-K.pi) = g K.pi) :
    (2*K.pi) • (∫ᶻ x, g (wrapAngle x) ∂circleZ) = integralZ (boxZ (-K.pi) K.pi) g := by
  rw [← boxZ_turn (-K.pi) (periodicAngle_wrapAngle.post _) (lifts_comp_wrapAngle hg h),
    show -K.pi+2*K.pi = K.pi by ring]
  refine integralZ_congr (fun x hx => ?_)
  rw [boxZ_set_k, Set.uIcc_of_le (neg_lt_self K.pi_pos).le] at hx
  rcases lt_or_eq_of_le hx.2 with i|rfl
  · rw [wrapAngle_eq_self ⟨hx.1,i⟩]
  · rwa [wrapAngle_pi]

theorem circleZ_wrapAngle_div {ℓ : K} (hℓ : 0 < ℓ)
    (hg : Lifts g) (h : ∀ x, g x ≠ 0 → |x| < K.pi/ℓ) :
    (2*K.pi/ℓ) • (∫ᶻ x, g (wrapAngle x / ℓ) ∂circleZ) = integralZ volumeZ g := by
  rw [div_eq_inv_mul, mul_smul, circleZ_wrapAngle
      ((LiftsOn.id.div (.const ℓ) (fun _ _ => hℓ.ne')).post hg) (cut_eq h)]
  have hc := boxZ_scale (a := -K.pi) (b := K.pi) (c := ℓ⁻¹) (hg.restrict _)
  have hc' : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simp only [hc', pow_one, smul_eq_mul, ← div_eq_inv_mul, neg_div] at hc
  rw [hc]
  have hp := (neg_lt_self (div_pos K.pi_pos hℓ)).le
  refine (volumeZ_eq_boxZ (a := -(K.pi/ℓ)) (b := K.pi/ℓ)
    hg (fun _ => hp) (fun x hx => ?_)).symm
  rw [boxZ_set_k, Set.uIcc_of_le hp]
  exact abs_le.mp (h x hx).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
