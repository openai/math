module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.VariationEstimateUpToCapture
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Captured
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Spatial
public import OAI.Analysis.AsymptoticField.Comparison
public import OAI.Analysis.AsymptoticField.Flow.Peano
public import OAI.Analysis.AsymptoticField.Trajectory.Basic


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture
open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

section
variable [Scale]

variable {a b c s t : 𝓡}

lemma hit (ab : a ≤ b) {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ r ∈ Icc a t, f r ≤ c := by
  rw [← uIcc_of_le ab] at hf ⊢
  obtain ⟨t, h, e, w⟩ := hf.hit ha hb
  exact ⟨t, h, e, fun _ g => w _ (Icc_subset_uIcc g)⟩

lemma last (ab : a ≤ b) {f : 𝓡 → 𝓡}
    (hf : NearlyInternalOn f (Icc a b)) (ha : c ≤ f a) (hb : f b ≤ c) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ r ∈ Icc t b, f r ≤ c := by
  rw [← uIcc_of_le ab, uIcc_comm] at hf ⊢
  obtain ⟨t, h, e, w⟩ := hf.hit hb ha
  rw [uIcc_comm] at w
  exact ⟨t, h, e, fun _ g => w _ (Icc_subset_uIcc g)⟩

/-- Current part; prefer Disk at join, but both parts will apply there. -/
def head (t : 𝓡) : Part := if t ≤ ChargingGeometry.join then .disk else .neck

lemma playing (t : 𝓡) : t ∈ (head t).Plays := by
  unfold head
  split
  · assumption
  · next h => exact le_of_not_ge h

lemma solo_or_seam {p : Part} (w : t ∈ p.Plays) :
    head t = p ∨ t = ChargingGeometry.join := by
  unfold head
  cases p
  · exact .inl (ite_eq_left w)
  · split
    · next h => exact .inr (h.antisymm w)
    · exact .inl rfl

/-! ## Trajectories and readings -/

variable (x : CCurve AsymptoticVector3) {p : Part} [Tempo]

/-- Program time and meridian position. -/
def state (t) := watch t (x t)

/-- Derivative of state in slot time. -/
def stepAt (t) := dotWatch t (x t) (x.d t)

def height (t) := rad (state x t).2

lemma state_join : (state x ChargingGeometry.join) = (0, (state x ChargingGeometry.join).2) :=
  Prod.ext play_join rfl

variable [Score]

section
variable [Session]

/-- Softened meridian position (fast strain removed). -/
def sky (t) := (head t).softY (state x t)

lemma sky_valid (t) : 0 ≤ (sky x t).1 :=
  (head t).soft_valid (cyl_valid _)

lemma sky_eq (w : t ∈ p.Plays) : sky x t = p.softY (state x t) := by
  rcases solo_or_seam w with rfl | rfl
  · rfl
  · rw [sky, state_join, Part.soft_zero, Part.soft_zero]

variable [Params] [Sea]

/-- Corrected negative stream. -/
def weight (t) := (head t).weight (state x t)

lemma weight_eq (w : t ∈ p.Plays) : weight x t = p.weight (state x t) := by
  rcases solo_or_seam w with rfl | rfl
  · rfl
  · rw [weight, Part.weight, Part.weight, state_join, (head ChargingGeometry.join).stream_join p]

end

variable [Params] [Sea]

lemma small_height (h : ‖height x t‖ ≤ ‖wall‖) : Aboard (state x t) :=
  aboard ⟨cyl_valid _, h⟩ _

/-- Within brink. -/
def Early (a b) := ∀ t ∈ Icc a b, Near (state x t)

/-- After capture. -/
def Late [Session] (a b) :=
  ∀ t ∈ Icc a b, ∀ p : Part, t ∈ p.Plays → p.Caught (state x t)

variable {x}

lemma Early.sub (h : Early x a b) (l : a ≤ s) (r : t ≤ b) : Early x s t :=
  fun _ ht => h _ (Icc_subset_Icc l r ht)

variable [Track]

abbrev Traces (x : CCurve AsymptoticVector3) (a b) :=
  x.Tracks (Icc a b) (error Sea.degree) (model Sea.cap)

lemma Traces.state_ni (h : Traces x a b) : NearlyInternalOn (state x) (Icc a b) :=
  watch_regular.ni.after (.prod .id h.ni)

lemma Traces.height_ni (h : Traces x a b) : NearlyInternalOn (height x) (Icc a b) :=
  rad_ni.after h.state_ni.snd

/-- Forward (perturbed) trajectory staying within provisional range. -/
structure Trip (x : CCurve AsymptoticVector3) (a b : 𝓡) : Prop where
  le : a ≤ b
  length : ‖b - a‖ ≤ 1
  track : Traces x a b
  onBoard : ∀ ⦃t⦄, t ∈ Icc a b → Aboard (state x t)

namespace Trip
variable (k : Trip x a b)
include k

lemma left : a ∈ Icc a b := left_mem_Icc.mpr k.le
lemma right : b ∈ Icc a b := right_mem_Icc.mpr k.le

lemma sub (l : a ≤ s) (m : s ≤ t) (r : t ≤ b) : Trip x s t :=
  ⟨m, (norm_mono (sub_nonneg.mpr m) (sub_le_sub r l)).trans k.length,
    k.track.mono (Icc_subset_Icc l r), fun _ h => k.onBoard (Icc_subset_Icc l r h)⟩

lemma pre (h : t ∈ Icc a b) : Trip x a t := k.sub le_rfl h.1 h.2
lemma post (h : t ∈ Icc a b) : Trip x t b := k.sub h.1 h.2 le_rfl

/-- Prove an interval property by splitting (at most once) into parts. -/
lemma paste (P : 𝓡 → 𝓡 → Prop)
    (combine : ∀ c, P a c → P c b → P a b)
    (one : ∀ p : Part, ∀ s t, Trip x s t → Icc s t ⊆ Icc a b → Icc s t ⊆ p.Plays → P s t) :
    P a b := by
  rcases le_total b ChargingGeometry.join with h | h
  · exact one .disk _ _ k Subset.rfl fun _ z => z.2.trans h
  rcases le_total ChargingGeometry.join a with g | g
  · exact one .neck _ _ k Subset.rfl fun _ z => g.trans z.1
  exact combine ChargingGeometry.join
    (one .disk _ _ (k.pre ⟨g, h⟩) (Icc_subset_Icc le_rfl h) fun _ z => z.2)
    (one .neck _ _ (k.post ⟨g, h⟩) (Icc_subset_Icc g le_rfl) fun _ z => z.1)

lemma state_deriv (h : t ∈ Ioo a b) : HasDerivAt (state x) (stepAt x t) t :=
  ((watch_cd ..).onPath (p := x) (k.track.deriv t (Ioo_subset_Icc_self h))).hasDerivAt
    (Icc_mem_nhds h.1 h.2)

lemma duration : ζ * (play b - play a) ≺ₐ 1 ∧ ζ * (b - a) ≺ₐ 1 := by
  constructor <;> ctrop (mode := fine) [ζ_small, (jet_play a).norm, (jet_play b).norm, k.length]

variable [Session]

lemma sky_ni : NearlyInternalOn (sky x) (Icc a b) :=
  k.paste (fun s t => NearlyInternalOn (sky x) (Icc s t))
    (fun _ => NearlyInternalOn.Icc_union)
    (fun p _ _ kk _ w =>
      (p.soft_regular.ni.after kk.track.state_ni).congr fun _ h => sky_eq x (w h))

variable [Playback] [HarmTheory] [HarmCol]

lemma ride (h : t ∈ Icc a b) (w : t ∈ p.Plays) :
    p.Ride (state x t) (stepAt x t) :=
  Part.watch_ride w (k.onBoard h) (k.track.err _ h)

/-- Mean value with a rate per unit program time plus a rate per unit slot
time. Use the appropriate function within each part of the program. -/
lemma pay (sign B C : 𝓡)
    (f : 𝓡 → 𝓡) (field : Part → Event → 𝓡) (S : Part → Set Event)
    (h : ∀ p t, t ∈ Icc a b → t ∈ p.Plays →
      f t = field p (state x t) ∧ state x t ∈ S p)
    (ni : ∀ p, NearlyInternalOn (field p) (S p))
    (rate : ∀ p t, t ∈ Icc a b → t ∈ p.Plays →
      p.Ride (state x t) (stepAt x t) →
      RegularAt (field p) (state x t) ∧
        sign * dirDerivWithin univ (stepAt x t) (field p) (state x t) ≤ (stepAt x t).1 * B + C) :
    sign * (f b - f a) ≤ (play b - play a) * B + (b - a) * C := by
  let φ t := sign * f t - (play t * B + t * C)
  suffices φ b ≤ φ a by
    unfold φ at this
    linear_combination this
  refine k.paste (fun s t => φ t ≤ φ s) (fun _ l r => r.trans l)
    (fun p s t kk sub w => ?_)
  have h₁ := h p s (sub kk.left) (w kk.left)
  have h₂ := h p t (sub kk.right) (w kk.right)
  unfold φ
  rw [h₁.1, h₂.1]
  have g := (ni p).comp kk.track.state_ni (fun u hu => (h p u (sub hu) (w hu)).2)
  refine (((NearlyInternalOn.const sign).mul g).sub
    ((kk.track.state_ni.fst.mul (.const B)).add
      (NearlyInternalOn.id.mul (.const C)))).le_of_deriv_nonpos kk.le ?_
  intro u hu
  have v := Ioo_subset_Icc_self hu
  obtain ⟨reg, de⟩ := rate p u (sub v) (w v)
    (kk.ride v (w v))
  have d := kk.state_deriv hu
  refine ⟨_, (((reg.cdat _).comp_hasDerivAt d).const_mul sign).sub
    (((HasRegularDerivAlongAt.id.fst.comp_hasDerivAt d).mul_const B).add
      ((hasDerivAt_id' u).mul_const C)), ?_⟩
  rw [one_mul]
  exact sub_nonpos.mpr de

lemma weight_rate (sign B : 𝓡) (one : |sign| = 1)
    (h : ∀ (p : Part) (e : Event), Aboard e → sign * p.gain e ≤ B) :
    sign * (weight x b - weight x a) ≤ (play b - play a) * B + (b - a) * fee⁻¹ ^ 500 := by
  apply k.pay sign B _ (weight x) Part.weight (fun _ => {e | Aboard e})
    (fun _ t ht w => ⟨weight_eq x w, k.onBoard ht⟩) Part.weight_ni
  intro p t ht w g
  refine ⟨p.weight_at (k.onBoard ht), ?_⟩
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (h p _ (k.onBoard ht)) g.forward) _)
  rw [mul_left_comm _ sign, ← sub_le_iff_le_add', ← mul_sub]
  ctrop [p.weight_err g, one, costs]

/-- Total loss cheap on the capture threshold scale. -/
lemma weight_low : weight x a - weight x b ≤ cut := by
  rw [← neg_sub (weight x b), ← neg_one_mul]
  refine le_trans (k.weight_rate (-1) (wall ^ 2) (by simp) ?_) ?_
  · intro p e he; rw [neg_one_mul, neg_le]; exact p.gain_floor he
  · unfold cut; ctrop [k.duration, costs]

/-! ## Cone protection until crossing -/

/-- Obstruction to a final approach to a touch-point, starting
a threshold expense away from it. -/
lemma no_arrival (n : Early x a b)
    (inside : fence (sky x a) ≤ 0) {y} (finish : sky x b = y)
    (all : ∀ t ∈ Icc a b, Close y (sky x t))
    (expense₀ : expense y (sky x a) = threshold y) : False := by
  let f t := (head t).barrier y (state x t)
  have ar {p t} (h : t ∈ Icc a b) (w : t ∈ Part.Plays p) : p.Around y (state x t) :=
    ⟨n t h, sky_eq x w ▸ all t h⟩
  -- The barrier is part-dependent, but both formulas work at join.
  have same {p t} (h : t ∈ Icc a b) (w : t ∈ Part.Plays p) :
      f t = p.barrier y (state x t) := by
    rcases solo_or_seam w with rfl | rfl
    · rfl
    have i := ar h (playing _)
    have j := ar h w
    unfold f
    rw [state_join] at i j ⊢
    rw [i.barrier_zero, j.barrier_zero]
  have bound := k.pay 1 0 ζ f (fun p => p.barrier y)
    (fun p => {e | p.Around y e}) (fun _ _ h w => ⟨same h w, ar h w⟩)
    (fun p => p.barrier_ni y) (fun _ _ h w g =>
      by simpa using (ar h w).ceiling g)
  rw [one_mul, mul_zero, zero_add] at bound
  have shift (t) (h : t ∈ Icc a b) :
      f t - (limitCone (sky x t) - expense y (sky x t)) ≼ₐ ticks⁻¹ :=
    (ar h (playing t)).barrier_shift
  have start := shift a k.left
  have end_ := shift b k.right
  have touch := (all a k.left).toTouch
  rw [finish, touch.data.1, expense_self, sub_zero, sub_zero] at end_
  rw [expense₀] at start
  have cheap : (b - a) * ζ ≺ₐ ticks⁻¹ := by
    have v : ‖ticks‖ ≤ 1 := (VScale.le.norm (v := .poly) ticks_poly).trans norm_one.le
    ctrop (mode := fine) [v, ticks_big, ζ_small, k.length]
  -- Now the entire penalty at start would have to fit within
  -- the two corrector errors and accumulated rate cost.
  have loss : threshold y ≤ f a - (limitCone (sky x a) - threshold y) -
      f b + (b - a) * ζ := by linear_combination bound + (all a k.left).nonpos inside
  unfold threshold at loss start
  ctrop [loss, start, end_, cheap, gap_size, rad_one touch.valid]

/-- No cone contact during an initial segment within brink. -/
lemma ends_low (n : Early x a b) (seed : Seed (state x a)) :
    fence (sky x b) < 0 := by
  by_contra! h
  have low : Low (sky x a) := seed.margin _
  obtain ⟨s, hs, eq, z⟩ := hit k.le (fence_ni.after k.sky_ni) low.fence_le h
  have touch : Touch (sky x s) := ⟨sky_valid .., eq⟩
  obtain ⟨t, ht, start, cost⟩ := last hs.1
    ((expense_regular _).ni.after (k.pre hs).sky_ni) (touch.low_far (sky_valid ..) low).le
    (by rw [expense_self]; exact touch.threshold_pos.le)
  exact (k.sub ht.1 ht.2 hs.2).no_arrival (n.sub ht.1 hs.2) (z t ht) rfl
    (fun _ h => ⟨touch, sky_valid .., cost _ h⟩) start

/-! ## The crossing and capture -/

/-- Past half brink, still within brink: radial growth forces weight increase
(up to a cheap cost), given the cone protection. -/
lemma final_leg (n : Early x a b)
    (high : ∀ t ∈ Icc a b, brink / 2 ≤ height x t)
    (below : ∀ t ∈ Icc a b, fence (sky x t) ≤ 0) :
    ζ ^ 17 * height x b ^ 3 - weight x b - (ζ ^ 17 * height x a ^ 3 - weight x a) ≤ b - a := by
  let f t := ζ ^ 17 * height x t ^ 3 - weight x t
  have same {p t} (w : t ∈ Part.Plays p) : f t = p.award (state x t) := by
    rw [Part.award, ← weight_eq x w]
    rfl
  suffices 1 * (f b - f a) ≤ (play b - play a) * 0 + (b - a) * 1 by simpa [f] using this
  apply k.pay 1 0 1 f Part.award (fun _ => {e | Aboard e})
    (fun _ _ h w => ⟨same w, k.onBoard h⟩) Part.award_ni
  intro p t h w g
  refine ⟨p.award_at (k.onBoard h), ?_⟩
  have thin : ‖wall‖ ≤ ‖height x t‖ := by
    ctrop (mode := fine) [brink_pos, brink_norm, high t h]
  rw [one_mul, mul_zero, zero_add]
  exact g.award_le (n _ h) thin (p.far_sign (n _ h) (sky_eq x w ▸ below t h) thin)

/-- On reaching brink for the first time (or again while still early): weight well over threshold. -/
lemma crossing (n : Early x a b) (seed : Seed (state x a))
    (arrive : height x b = brink) :
    2 * cut ≤ weight x b := by
  obtain ⟨s, hs, hs', cost⟩ := last k.le k.track.height_ni.neg (neg_le_neg seed.tiny.le)
    (neg_le_neg ((half_le_self brink_pos.le).trans arrive.ge))
  have tail := (k.post hs).final_leg (n.sub hs.1 le_rfl)
    (fun _ h => neg_le_neg_iff.mp (cost _ h)) (fun t h =>
      ((k.pre ⟨hs.1.trans h.1, h.2⟩).ends_low (n.sub le_rfl h.2) seed).le)
  rw [arrive, neg_injective hs'] at tail
  -- Net gain: on the final approach we gain (up to errors)
  -- at least the increase of the radial liability;
  -- total loss before that is cheap; negligible initial value.
  have first := (k.pre hs).weight_low
  have weak : weight x a ≺ₐ cut := by
    unfold weight
    ctrop [cut_big, seed.weight (head a)]
  have small : cut ≺ₐ ζ ^ 17 * brink ^ 3 := by
    unfold cut; ctrop (mode := fine) [ζ_small, brink_norm, brink_pos, costs]
  suffices 3 * cut - weight x a + (b - s) ≤ ζ ^ 17 * brink ^ 3 * (7 / 8) by
    linear_combination tail + first + this
  ctrop [small, weak, (k.post hs).duration, cut_big, costs, brink_pos]

/-- Capture, given the persistent threshold:
use also the upper rate estimate. -/
lemma caught (seed : Seed (state x a))
    (won : cut ≤ weight x b) (w : b ∈ p.Plays) : p.Caught (state x b) := by
  have h := k.weight_rate 1 (ζ ^ 13 * fee) (by simp)
    (fun p _ he => (one_mul _).le.trans (p.gain_upper he))
  rw [one_mul, sub_le_iff_le_add] at h
  have init : weight x a ≺ₐ wall ^ 2 := seed.weight _
  rw [weight_eq x w] at h won
  have i := k.onBoard k.right
  exact ⟨i, won, by
    ctrop [won, h, init, k.duration, costs, cut_pos, p.weight_shift i, i.within]⟩

/-- Entirely early, or cut into early and late phases
(perhaps the two conditions hold simultaneously). -/
lemma phases (seed : Seed (state x a)) :
    Early x a b ∨ ∃ s ∈ Icc a b, Early x a s ∧ Late x s b := by
  by_cases lo : ∀ t ∈ Icc a b, height x t ≤ brink
  · exact .inl (fun _ h => ⟨k.onBoard h, lo _ h⟩)
  push Not at lo
  obtain ⟨u, hu, high⟩ := lo
  obtain ⟨s, hs, e, y⟩ := hit hu.1 (k.pre hu).track.height_ni seed.low high.le
  have st := hs.2.trans hu.2
  have n : Early x a s := fun _ h => ⟨k.onBoard ⟨h.1, h.2.trans st⟩, y _ h⟩
  have start := (k.pre ⟨hs.1, st⟩).crossing n seed e
  refine .inr ⟨s, ⟨hs.1, st⟩, n, fun t ht p w => ?_⟩
  have h : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have low := (k.sub hs.1 ht.1 ht.2).weight_low
  exact (k.pre h).caught seed (by linear_combination start + low) w

lemma stable (seed : Seed (state x a)) : height x b ≼ₐ wall := by
  rcases k.phases seed with n | ⟨s, hs, _, late⟩
  · have end_ := n b k.right
    unfold height
    ctrop [end_.positive, end_.low, brink_small]
  exact (late b ⟨hs.2, le_rfl⟩ _ (playing b)).safe

omit k in
/-- Close the bootstrap using intermediate values at log times the target radius. -/
lemma stays (le : a ≤ b) (len : ‖b - a‖ ≤ 1) (tr : Traces x a b)
    (seed : Seed (state x a)) : Trip x a b := by
  refine ⟨le, len, tr, ?_⟩
  let d := wall * clogN
  have rich : 0 < d ∧ wall ≺ₐ d ∧ ‖d‖ = ‖wall‖ :=
    ⟨mul_pos wall_pos clogN_pos, by unfold d; ctrop [wall_pos],
      by unfold d; rw [norm_mul, norm_clogN, mul_one]⟩
  have ok (s : 𝓡) (h : height x s ≤ d) : Aboard (state x s) := by
    have r : 0 < height x s := rad_pos (cyl_valid _)
    apply small_height
    ctrop (mode := fine) [h, r, rich]
  intro t ht
  apply ok
  by_contra! hi
  obtain ⟨s, hs, e, safe⟩ := hit ht.1 (tr.height_ni.mono (Icc_subset_Icc le_rfl ht.2))
    (seed.low.trans (by ctrop [brink_small, rich])) hi.le
  have st := hs.2.trans ht.2
  have pre : Trip x a s :=
    ⟨hs.1, (norm_mono (sub_nonneg.mpr hs.1) (sub_le_sub st le_rfl)).trans len,
      tr.mono (Icc_subset_Icc le_rfl st), fun _ h => ok _ (safe _ h)⟩
  ctrop [e, pre.stable seed, rich]

lemma confined (seed : Seed (state x a)) (t) (ht : t ∈ Icc a b) :
    cmag (x t) ≼ₐ wall :=
  Arch.trans (cyl_bill _).1 ((k.pre ht).stable seed)

end Trip

end

/-!
## Tame variation
-/

section

/-- Reserve budget coefficient large enough for either phase;
`K` the coefficient from the Near argument. -/
def quota (K : ℝ) : ℝ :=
  max (3 * (1e102 + 2)) (nearFactor K)

variable (K : ℝ)

lemma quota_pos : 0 < quota K :=
  lt_of_lt_of_le (by positivity : 0 < (3 : ℝ) * (1e102 + 2)) (le_max_left ..)

/-- Exponent paid per phase per part, independent of later parameters. -/
def charge (K : ℝ) : ℝ := quota K + quota K + 300

lemma charge_large : 300 ≤ charge K :=
  le_add_of_nonneg_left (add_nonneg (quota_pos K).le (quota_pos K).le)

lemma charge_one : 1 ≤ Real.exp (charge K) :=
  Real.one_le_exp (le_trans (by norm_num) (charge_large K))

variable [Scale] [Score] [Session] [HarmTheory] [HarmCol]
  [Params] [Sea] [Tempo] [Track] [Playback]
variable {a b : 𝓡} {x m : CCurve AsymptoticVector3}

/-- A perturbed variation on a given interval. -/
abbrev Variation (x m : CCurve AsymptoticVector3) (a b : 𝓡) :=
  m.Linearizes (Icc a b) (error Sea.degree) (clin (model Sea.cap) x)

/-- Calm with respect to such variations:
growth bound on arbitrary subintervals, either direction. -/
abbrev Calm (x : CCurve AsymptoticVector3) (I : Set 𝓡) :=
  x.Calm I (error Sea.degree) (model Sea.cap)

namespace Trip

variable (k : Trip x a b) {p : Part} {R : Event → Prop} {M : ℝ}
include k

/-- From a rate control (`Paid`) on a phase of one part
to actual growth estimates. -/
lemma bounded
    (seg : Icc a b ⊆ p.Plays)
    (region : ∀ t ∈ Icc a b, R (state x t))
    (h : Paid p R M) (bound : M ≤ quota K)
    (lin : Variation x m a b) :
    ‖m b‖ ≤ Real.exp (charge K) * ‖m a‖ ∧ ‖m a‖ ≤ Real.exp (charge K) * ‖m b‖ := by
  obtain ⟨fuel, reserve, fi, ri, paid⟩ := h
  -- Frame path from the Cartesian variation. Differentials are covered.
  let path t := pack t (x t) (m t)
  let d t := dotPack t (x t) (m t) (x.d t) (m.d t)
  have funded {t} (ht : t ∈ Icc a b) : Funded M fuel reserve (path t) (d t) :=
    paid _ _ (region _ ht)
      (Part.pack_brake (seg ht) (k.onBoard ht) (k.track.err t ht)
        (clin_eq_dirDerivWithin _ x t _ ▸ lin.err t ht))
  -- Scalar paths: energy density; reserve plus slot-time allowance,
  -- which together pay for energy rates.
  let f t := fuel (path t)
  let g t := reserve (path t) + t * (3 * ζ)
  have re {t} (ht : t ∈ Icc a b) :
      |reserve (path t)| ≤ fixed (quota K) * clogN :=
    ((funded ht).bounded (bound_play t)).trans
      (mul_le_mul_of_nonneg_right (fixed_le.mpr bound) clogN_pos.le)
  let q := cpowN (charge K)
  -- First check that increases of this augmented reserve are affordable,
  -- in particular that their exponentials are defined.
  have rise {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (st : s ≤ t) :
      g t - g s ≤ clog q := by
    have small : (t - s) * (3 * ζ) ≤ 300 * clogN := by
      ctrop [(k.sub hs.1 st ht.2).duration]
    unfold g q charge
    rw [av_clog_cpowN, fixed_add, fixed_add, fixed_ofNat]
    linear_combination (abs_le.mp (re ht)).2 + (abs_le.mp (re hs)).1 + small
  have ce : cexp (g b - g a) ≤ q :=
    (cexp_le_cexp (expOK_clog _) (rise k.left k.right k.le)).trans
      (cexp_clog (cpowN_pos _)).le
  -- Exponential comparison along the path.
  have pair : f b ≤ cexp (g b - g a) * f a ∧ f a ≤ cexp (g b - g a) * f b := by
    have n : NearlyInternalOn path (Icc a b) :=
      read_regular.ni.after (.prod .id (k.track.ni.prod lin.ni))
    have r : MapsTo path (Icc a b) {b | R b.1} := fun _ h => region _ h
    refine NearlyInternalOn.exp_compare_both k.le (fi.comp n r)
      ((ri.comp n r).add (.mul .id (.const _)))
      (fun _ hs _ ht st => (expOK_clog _).mono (rise hs ht st)) ?_
    intro t ht
    have y := Ioo_subset_Icc_self ht
    have u := Icc_mem_nhds ht.1 ht.2
    have pd : HasDerivAt path (d t) t :=
      ((read_cd ..).onPath (p := fun s => (x s, m s))
        ((k.track.deriv t y).prodMk (lin.deriv t y))).hasDerivAt u
    refine ⟨_, _, ((funded y).fuel_reg.cdat _).comp_hasDerivAt pd,
      (((funded y).reserve_reg.cdat _).comp_hasDerivAt pd).add
        ((hasDerivAt_id' t).mul_const _), ?_⟩
    rw [one_mul]
    exact (funded y).rate
  -- Endpoint costs are paid too: we'll bound the squared variation
  -- with two factors `q`, one for rate costs, one to get in/out.
  have pay {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (h : f t ≤ cexp (g b - g a) * f s) : ‖m t‖ ≤ Real.exp (charge K) * ‖m s‖ := by
    suffices cmag (m t) ≼ₐ cpowN (charge K) * cmag (m s) by
      simpa only [norm_mul, norm_cpowN, norm_cmag] using Arch.norm_le this
    have h' : fuel (path t) ≤ q * fuel (path s) :=
      h.trans (mul_le_mul_of_nonneg_right ce (funded hs).nn)
    have u : (path s).crude ≼ₐ fee ^ 2 * cmag (m s) ^ 2 :=
      Part.pack_upper (k.onBoard hs) _
    have l : cmag (m t) ^ 2 ≼ₐ fee ^ 100 * (path t).crude := (pack_price ..).2.1
    have i : emissionTimescale ^ 300 ≤ q := by
      rw [emissionTimescale, pow_n]
      apply cpowN_le.mpr
      simpa [Ex.T] using charge_large K
    change cmag (m t) ≼ₐ q * _
    ctrop [h', i, (funded ht).nn, (funded ht).coercive.1, (funded hs).coercive.2,
      u, l, fee_upper, costs]
  exact ⟨pay k.left k.right pair.1, pay k.right k.left pair.2⟩

lemma half
    (region : ∀ t ∈ Icc a b, t ∈ p.Plays → R (state x t))
    (h : Paid p R M) (bound : M ≤ quota K) :
    Calm x (Icc a b ∩ p.Plays) (Real.exp (charge K)) := by
  intro s hs t ht y lin
  have connected : OrdConnected p.Plays := by
    cases p <;> unfold Part.Plays <;> dsimp <;> infer_instance
  have both {c d} (hc : c ∈ Icc a b ∩ p.Plays) (hd : d ∈ Icc a b ∩ p.Plays)
      (o : c ≤ d) (v : Variation x y c d) :=
    (k.sub hc.1.1 o hd.1.2).bounded K
      (connected.out hc.2 hd.2)
      (fun _ ht => region _ (Icc_subset_Icc hc.1.1 hd.1.2 ht) (connected.out hc.2 hd.2 ht))
      h bound v
  rcases le_total s t with o | o
  · rw [uIcc_of_le o] at lin
    exact (both hs ht o lin).1
  · rw [uIcc_comm, uIcc_of_le o] at lin
    exact (both ht hs o lin).2

/-- Calm on a phase by pasting at join. -/
lemma phase (ready : NearReady K) (r : Early x a b ∨ Late x a b) :
    Calm x (Icc a b) (Real.exp (charge K) * Real.exp (charge K)) := by
  have side (part : Part) : Calm x (Icc a b ∩ part.Plays) (Real.exp (charge K)) := by
    rcases r with n | l
    · exact k.half K (fun t ht _ => n t ht) (part.near_paid ready) (le_max_right ..)
    · exact k.half K (fun t ht => l t ht part) part.caught_paid (le_max_left ..)
  exact (side .disk).split (side .neck) (charge_one K) (charge_one K)

/-- Overall calm by pasting phases. -/
lemma calm (ready : NearReady K) (seed : Seed (state x a)) :
    Calm x (Icc a b) (Real.exp (4 * charge K)) := by
  rw [show 4 * charge K = (charge K + charge K) + (charge K + charge K) by ring,
      Real.exp_add, Real.exp_add]
  have one := one_le_mul_of_one_le_of_one_le (charge_one K) (charge_one K)
  rcases k.phases seed with n | ⟨s, hs, n, l⟩
  · exact (k.phase K ready (.inl n)).weaken le_rfl
      (le_mul_of_one_le_right (zero_le_one.trans one) one)
  rw [← uIcc_of_le k.le]
  have h := (k.pre hs).phase K ready (.inl n)
  have j := (k.post hs).phase K ready (.inr l)
  rw [← uIcc_of_le hs.1] at h
  rw [← uIcc_of_le hs.2] at j
  exact h.append j one one

end Trip
end

/-! ## Closing the budgets -/

lemma active_of [Scale] [Score] [Session] [HarmTheory] [HarmCol]
    [p : Params] (rc : (voice + 2 : ℝ) * Ex.N ≤ p.B 220)
    {K : ℝ} (ready : NearReady K)
    (cost : 4 * charge K ≤ p.B 5) : Active where
  capture S high sub major a b le len x start track := by
    have pos : 0 < Ex.Rc := mul_pos (by norm_num [Ex.N]) (p.S_pos _)
    let : Sea := {
      degree := _
      cap := S
      high := high
      pos := by linarith
      sub := sub
      major := major
      cheap := (mul_le_mul_of_nonneg_left sub.le (by positivity)).trans (by
        rw [Ex.Rc, ← mul_assoc, Ex.ap, Params.S, ← div_eq_mul_inv, div_le_one (p.B_pos _)]
        exact rc)
    }
    have seed := seeded (x := x a) start a
    have k := Trip.stays le len track seed
    exact ⟨k.confined seed, (k.calm K ready seed).weaken le_rfl (Real.exp_le_exp.mpr cost)⟩

theorem theory [HarmTheory] [HarmCol] : Theory where
  choose b := by
    obtain ⟨ε, pos, tol⟩ := tolerance b
    refine ⟨ε, pos, ?_⟩
    intro _ hvoice K
    subst b
    by_cases fit : Even voice ∧ 1 ≤ K
    swap
    · filter_upwards with p
      intro a ses small price
      exact (fit ⟨Session.even, price.one⟩).elim
    obtain ⟨k, ok⟩ := forecast fit.2 (tol fit.1)
    have big (q : ℚ) (r : ℝ) : ∀ᶠ p in separated, r < p.B q :=
      Earlier.eventually_lt_B (f := fun _ => r) fun _ _ _ => rfl
    filter_upwards [big 220 ((voice + 2 : ℝ) * Ex.N), big 5 (4 * charge k)] with p h c
    intro _ _ small price
    have ready : NearReady k := fun part t => ok _ (part.gauge_box price small t)
    exact active_of h.le ready c.le

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
