module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIDispersionBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Incidence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Fragment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsSessions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph

/-!
# Front packet crossings

We test a set of labels ever visiting a short tube; the energy
bound must apply throughout the patch, even at a time when
the labels aren't visiting that tube. At an active snapshot,
packet energy is (up to errors) concentrated on the offset
front. Use the ray dynamics and incidence estimate to cover
the crossing front labels by a transported test of small
angular area. Compare ADS, with different
wave construction and norms.

* `covers`: following front labels during the patch.
* `saved`: energy saving for the packets crossing a test tube.
* `active`: package the windowed packet dynamics inputs,
  including energy, a crude graph bound, and two forms of saving.
* `Gentle`: freeze the potential in the safe regime.
* `fallback`: crude L¹ cost in the other regime.
* `Active.test`, `Active.phase`, `Active.soft`: pay for the potential
  in the weak equation.
* `outcome`: upgrade energy to path savings and regularize.
* `dispersalAPI`: conclusion for the combined wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Dispersion

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Tropic Ultra.Auction

section

open Ultra RM Micro Years Lamp Null Fragment

/-- When potential pieces on this patch can afford the packet-freezing
error. Otherwise the relevant patch even misses the front. -/
def Safe [Request] [Design] [Moment] (s : LocalScale) : Prop :=
  s.R ≤ Optic.nu ^ 2 * Optic.A ∨ 0.004 * s.R ≤ |Real.sin s.c.1|

/-! ## Crossing labels at an active snapshot -/

section

open Optic WGeo

variable [Request] [Design] [Scene]

/-- The offset in time to the snapshot's line-time representative. -/
def gap [UIdx] (t : ℝ) : ℝ := foldTime t - t

variable [UIdx]

lemma periodic_gap {α : Type} {f : ℝ → α} (h : Function.Periodic f Yperiod) (t u : ℝ) :
    f (u + gap t) = f u := by
  unfold gap foldTime
  rw [toIcoMod, sub_right_comm, sub_self, zero_sub, ← neg_smul]
  exact h.zsmul _ u

lemma sin_gap (t u : ℝ) : Real.sin (u + gap t) = Real.sin u := by
  refine periodic_gap ?_ _ _
  rw [Yperiod, Yradius, mul_comm, ← nsmul_eq_mul]
  exact Real.sin_periodic.nsmul _

variable [Yard]

/-- Ray trajectories, using snapshot line time. -/
def Traces (r : Rake) (t : ℝ) : Prop :=
  ∀ j, r.pulse t j ≠ 0 → ∀ u,
    Ray.flow Yard.dome .pos (foldTime t) (u + gap t) (r.center t j, r.pulse t j) =
      (r.center u j, r.pulse u j)

variable {s : LocalScale} {r : Rake} {t δ : ℝ}

lemma traces [Ray.FlowTheory] (g : Ray.Good Yard.dome) (hy : Yard.Setup)
    {p R tc : ℝ} (h : r.Structured p R tc)
    (hr : ∀ u w a k, Ray.flow Yard.dome a u w (r.pos u a k, r.freq u a k) =
      (r.pos w a k, r.freq w a k)) :
    Traces r t := by
  intro j hj u
  have e : ∀ v, (r.center v j, r.pulse v j) = (r.pos v .pos j.1, r.freq v .pos j.1) := by
    intro v
    unfold Rake.pulse Rake.center Rake.mom
    cases r.side j
    · rw [Sense.val, one_smul]
    · change (r.pos v (-Sense.pos) j.1, (-1:ℝ) • r.freq v (-Sense.pos) j.1) = _
      rw [h.pos_neg, h.freq_neg, neg_one_smul, neg_neg]
  rw [show foldTime t = t + gap t from (add_sub_cancel _ _).symm,
      ← g.flow_shift g _ t _ _ hj, e, e, hr]
  intro x _ q
  exact (periodic_gap (f := fun z => Yard.dome (z, q)) (fun _ => hy.dome_periodic _ _) t x).symm

def shift (s : LocalScale) (t : ℝ) : ESU := (s.c.1 + gap t, s.c.2)
def back (q : ℝ → S3) (t : ℝ) (w : ℝ) : S3 := q (w - gap t)

omit [Yard] in
lemma shift_slot {u : ℝ} :
    u + gap t ∈ slot (shift s t) s.R ↔ u ∈ s.time := by
  change |_ - (s.c.1 + gap t)| ≤ _ ↔ _
  rw [add_sub_add_right_eq_sub]
  rfl

variable [Pace] {q : ℝ → S3}

lemma tracked [Ray.FlowTheory] (g : Ray.Good Yard.dome) (o : Outlook)
    (tr : Traces r t) {a : Bool} {j : r.Label}
    (hi : inTube a (foldTime t) (r.center t j) (r.pulse t j))
    {u : ℝ} (hd : Day (u + gap t)) :
    let n := aim (foldTime t) (r.center t j) (r.pulse t j)
    dist (off a n (u + gap t)).1 (r.center u j) ≤
      nu * rad (z a (foldTime t) (r.center t j) (r.pulse t j)) := by
  have he : seed (u + gap t) (r.center u j) (r.pulse u j) =
      seed (foldTime t) (r.center t j) (r.pulse t j) := by
    rw [seed, ← tr j hi.1, g.flow_comp _ _ _ _ hi.1]
    rfl
  have hi' : inTube a (u + gap t) (r.center u j) (r.pulse u j) := by
    refine ⟨?_, ?_⟩
    · change (r.center u j, r.pulse u j).2 ≠ _
      rw [← tr j hi.1]
      exact g.flow_ne _ _ _ hi.1
    · rw [radius, he]
      exact hi.2

  dsimp only
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
  have hb := o.tube_pos hd hi'
  unfold z aim at hb
  rw [he] at hb
  exact (norm_le_rad _).trans hb

lemma gives_safe (o : Outlook) (h : Ward (shift s t) s.R δ (back q t)) (hn : 1000 ≤ nu)
    {a : Bool} {n : V 3} (hu : rad n = 1)
    (hr : ∃ w ∈ slot (shift s t) s.R, dist (off a n w).1 s.c.2 ≤ 0.01 * s.R) :
    Safe s := by
  by_cases hR : s.R ≤ nu ^ 2 * A
  · exact Or.inl hR
  refine Or.inr ?_
  replace hR := not_le.mp hR
  have g := h.ground.resolve_left (by exact not_le.mpr (by tropic [hR, hn, A_pos]))
  change _ ≤ |Real.sin (s.c.1 + gap t)| + ‖S3.xyz s.c.2‖ at g
  rw [sin_gap] at g
  obtain ⟨w, hw, hw'⟩ := hr
  have hs : |Real.sin w| ≤ |Real.sin s.c.1| + 0.001 * s.R := by
    rw [← sin_gap t s.c.1]
    exact (norm_le_insert' (Real.sin w) (Real.sin (s.c.1 + gap t))).trans (add_le_add le_rfl
      ((Real.abs_sin_sub_sin_le ..).trans hw))
  have hy := (norm_le_rad _).trans (o.off_xyz a hu (h.day w hw))
  have hz : ‖S3.xyz s.c.2‖ ≤ ‖S3.xyz (off a n w).1‖ + 0.01 * s.R := by
    refine (norm_le_insert' ..).trans (add_le_add le_rfl (le_trans ?_ hw'))
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm (s.c.2.val - (off a n w).1.val) i.castSucc
  have : nu * A ≤ 0.01 * s.R := by tropic [hn, hR, A_pos]
  linarith only [hz, g, hs, hy, this, h.radius.1]

/-- A relevant front label implies a safe scale; if crossing, the
label is covered by the incidence test. -/
lemma covers [Ray.FlowTheory] (g : Ray.Good Yard.dome) (o : Outlook)
    (tr : Traces r t) (h : Ward (shift s t) s.R δ (back q t))
    (f : Bool → V 3 → ℝ)
    (hf : ∀ a n, Hit (shift s t) s.R δ (back q t) a n → f a n = 1)
    {e : ℝ} (he : 1000 ≤ nu ∧ nu * e ≤ N ^ (-δ) ∧ N ^ (-δ) ≤ 0.001)
    {hot : Bool} {j : r.Label} (hj : j ∈ s.relevant r)
    (ha : j ∈ r.onFront hot s.R e (foldTime t) t) :
    Safe s ∧ (j ∈ s.crossings r q δ →
      1 / 2 ≤ J hot f (foldTime t) (r.center t j) (r.pulse t j)) := by
  obtain ⟨a, hb, hz⟩ := ha
  have eb : e ≤ 1 / 2 := by tropic [he]
  have b : 1 / 2 ≤ base hot a (foldTime t) (r.center t j) (r.pulse t j) := by
    linarith only [(abs_le.mp hb).1, eb]
  have hi := base_tube (ne_of_gt (lt_of_lt_of_le (by norm_num) b))
  let n := aim (foldTime t) (r.center t j) (r.pulse t j)
  have hn : rad n = 1 := o.aim_unit _ _ hi.1
  have hh (u : ℝ) (hu : u ∈ s.time) :
      dist (off a n (u + gap t)).1 (r.center u j) ≤ s.R * N ^ (-δ) :=
    (tracked g o tr hi (h.day _ (shift_slot.mpr hu))).trans (by
      apply le_trans (mul_le_mul_of_nonneg_left hz nu_pos.le)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left he.2.1 h.radius.1.le)
  have hr : ∃ w ∈ slot (shift s t) s.R, dist (off a n w).1 s.c.2 ≤ 0.01 * s.R := by
    obtain ⟨u, hu, hd⟩ := hj
    refine ⟨_, shift_slot.mpr hu, (dist_triangle ..).trans ((add_le_add (hh u hu) hd).trans ?_)⟩
    linarith only [mul_le_mul_of_nonneg_left he.2.2 h.radius.1.le, h.radius.1]
  refine ⟨gives_safe o h he.1 hn hr, ?_⟩
  intro hc
  obtain ⟨u, hu, hd⟩ := hc.2
  have hit : Hit (shift s t) s.R δ (back q t) a n := by
    refine ⟨hn, hr, _, shift_slot.mpr hu, ?_⟩
    rw [back, add_sub_cancel_right, two_mul]
    exact (dist_triangle ..).trans (add_le_add (hh u hu) hd)
  rw [J, Fintype.sum_eq_single a, hf a n hit, mul_one]
  · exact b
  · intro d hd
    apply mul_eq_zero_of_left
    by_contra he
    exact hd (o.unique (base_tube he) hi)

end

namespace Meter

attribute [scoped price_def] dFlat cross₁ cross₂

variable [Request] [Design] [Scene]
lemma budgets : faint ≤ coarse := Budget.subpow_le_poly ..
lemma gross [Sparse] : m⁻¹ ≐[coarse] 1 := Para.huge.same_poly
attribute [scoped price_rule coarse] budgets gross

end Meter

open scoped Real Para.Tariff Years.TimePrice Meter
section

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Span] [GoodSpan]
  {i : HPane} {s : Hy LocalScale} {p : Hy ℝ}

/-! ## Local scales -/

lemma floor_bound (h : Visit i s) : Ev (Optic.A ≤ Optic.nu * s.R) := by
  price [Timing.P_upper (mark i), h.low, h.radius]

lemma scale (h : Session i s p) : RakeScale p s.R where
  p_pos := by
    filter_upwards [h.p_low, h.radius] with i hp hr
    exact pos_of_mul_pos_left (lt_of_lt_of_le (Real.rpow_pos_of_pos N_pos _) hp) hr.1.le
  R_pos := h.radius.mono fun h => h.1
  R_le := h.radius.mono fun h => h.2
  high := by price [h.p_low]
  p_poly := by price [h.p_high, Timing.P_upper (mark i)]

lemma active_ground (h : Session i s p) (full : Ev (tT = fullT)) {t : Hy ℝ}
    (ht : Ev (foldTime t ∈ hours)) (hw : Ev (t ∈ s.time)) :
    Ev (s.R ≤ Optic.nu * Optic.A ∨ 0.08 * s.R ≤ Leak.width s.c) := by
  rcases h.base with hr|hr
  swap
  · exact hr.mono fun h => .inr h
  have hc : Ev (arc s.c.1 (mark i) ≤ d ^ (-4 : ℝ)) := by
    have e : Ev (arc (mark i) s.c.1 ≤ d ^ (-4 : ℝ)) := by price [h.halo]
    exact e.mono fun h => le_trans (arc_comm _ _).le h
  have b : Ev (m⁻¹ * N ^ (-4 * chi) ≤ 2 * P (mark i)) := by
    filter_upwards [Timing.drift s.c.1 (mark i) hc, ht, hw, Para.dawn full,
      Para.noon_long 1, h.radius] with j hd ht hw ha hn hr
    apply le_trans _ hd.1
    rw [← periodic_gap P_periodic t]
    have hb := abs_le.mp (show |t - s.c.1| ≤ 0.001 * s.R from hw)
    apply ha
    rw [gap]
    constructor <;> linarith only [ht.1, ht.2, hb.1, hb.2, hn, hr.2]
  have e : Ev (s.R ≤ Optic.nu * Optic.A) := by price [b, hr, h.radius]
  exact e.mono fun h => .inl h

variable {t : Hy ℝ} {δ : ℝ} {q : Hy (ℝ → S3)}

open Optic in
lemma active_ward (h : Session i s p) (full : Ev (tT = fullT))
    (ht : Ev (foldTime t ∈ hours)) (hon : Ev (rho ≤ foldTime t))
    (hw : Ev (t ∈ s.time)) (hq : Ev (s.Speed q δ)) :
    Ev (Ward (shift s t) s.R δ (back q t)) := by
  filter_upwards [h.radius, floor_bound h.toVisit, h.place, active_ground h full ht hw,
    ht, hon, hw, hq, Para.noon_long 1, Para.sigma_small]
    with j hr hf hp hg ht ho hw hq hn hs
  change |t - s.c.1| ≤ 0.001 * s.R at hw
  have hb := abs_le.mp hw
  refine ⟨hr, hf, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [shift, sin_gap, Leak.width] using hp
  · simpa only [shift, sin_gap, Leak.width] using hg
  · intro u hu
    change |u - (s.c.1 + (foldTime t - t))| ≤ 0.001 * s.R at hu
    refine ⟨by linarith only [(abs_le.mp hu).1, hb.2, hr.2, ht.1], ?_⟩
    have e : u ≤ 4 * noon := by
      linarith only [(abs_le.mp hu).2, hb.1, ht.2, hn, hr.2]
    rw [noon, ← mul_div_assoc, ← mul_assoc, le_div_iff₀ hs.1] at e
    rw [mul_comm]
    exact e
  · change _ ≤ s.c.1 + (foldTime t - t) + _
    linarith only [hb.2, hr.1, ho]
  · intro u hu v hv
    have e := hq (u - gap t) (shift_slot.mp (by rw [sub_add_cancel]; exact hu))
      (v - gap t) (shift_slot.mp (by rw [sub_add_cancel]; exact hv))
    rwa [sub_sub_sub_cancel_right] at e

end

/-! ## Energy savings -/

section

variable [Request] [Design]

lemma aperture {δ : ℝ} (h : δ = cross₁ ∨ δ = cross₂) :
    10 ^ 9 * Optic.tau ≤ δ ∧ δ ≤ 0.01 ∧ 4 * δ ≤ angleRate := by
  rcases h with rfl|rfl <;> price []

variable [Moment]

/-- Two forms of energy saving on packet arrays. -/
structure Saved (s : LocalScale) (r : Rake) (q : ℝ → S3) (δ : ℝ) (x : Arr r.Label)
    (B C : ℝ) : Prop where
  crossing : Ball 1 ((s.crossings r q δ).indicator x) B
  unsafe_patch : ¬ Safe s → Ball 1 ((s.relevant r).indicator x) C

variable {s : LocalScale} {r : Rake} {q : ℝ → S3} {δ : ℝ}
  {x y : Arr r.Label} {A B C : ℝ}

lemma trivial_save (hb : 0 ≤ B) (hc : 0 ≤ C) :
    Saved s r q δ 0 B C where
  crossing := by rw [Set.indicator_zero']; exact Ball.zero.mono hb
  unsafe_patch _ := by rw [Set.indicator_zero']; exact Ball.zero.mono hc

lemma Saved.near (h : Saved s r q δ x B C) {d : ℝ} (hd : |d| ≤ 1)
    (hy : Ball 1 (y - d • x) A) :
    Saved s r q δ y (A + B) (A + C) := by
  have g (L : Set r.Label) {b} (hx : Ball 1 (L.indicator x) b) :
      Ball 1 (L.indicator y) (A + b) := by
    rw [← sub_add_cancel y (d • x), Set.indicator_add']
    refine (hy.of_le ?_).add (hx.of_le ?_) <;> intro j
    · rw [Set.indicator]
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · rw [Set.indicator, Set.indicator]
      split
      · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hd
      · exact le_rfl
  exact ⟨g _ h.crossing, fun he => g _ (h.unsafe_patch he)⟩

lemma Saved.mono (h : Saved s r q δ x B C) {B' C'} (hb : B ≤ B') (hc : C ≤ C') :
    Saved s r q δ x B' C' :=
  ⟨h.crossing.mono hb, fun he => (h.unsafe_patch he).mono hc⟩

lemma test_savings (good : Set r.Label) {t : ℝ} {J : S3 → V 3 → ℝ}
    (bad : Ball 1 (goodᶜ.indicator x) C)
    (angle : Ball 1 (r.shadow t J x) B)
    (cover : ∀ j, j ∈ s.relevant r → j ∈ good → Safe s ∧
      (j ∈ s.crossings r q δ → 1 / 2 ≤ J (r.center t j) (r.pulse t j))) :
    Saved s r q δ x (C + 2 * B) C := by
  constructor
  · rw [← abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
    refine Fragment.union bad (angle.rsmul 2) fun j => ?_
    by_cases hc : j ∈ s.crossings r q δ
    · rw [Set.indicator_of_mem hc]
      by_cases hg : j ∈ good
      · right
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
          Rake.shadow, MatOp.diag_ap, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        linarith only [((cover j hc.1 hg).2 hc).trans (le_abs_self _)]
      · left
        rw [Set.indicator_of_mem (Set.mem_compl hg)]
    · left; rw [Set.indicator_of_notMem hc, norm_zero]; exact norm_nonneg _
  · refine fun h => bad.of_le fun j => ?_
    rw [Set.indicator]
    split
    · rename_i hj
      rw [Set.indicator_of_mem (Set.mem_compl fun e => h (cover j hj e).1)]
    · rw [norm_zero]; exact norm_nonneg _

end

section

variable [Request] [Design] [Scene] [Sparse] {δ : ℝ}

lemma widen_spice {f : Hy (Bool → V 3 → ℝ)} (h : Optic.Spice (4 * δ) f)
    (hd : 4 * δ ≤ angleRate) : Optic.Spice angleRate f where
  smooth := h.smooth
  jet k := by
    have b : Ev (1 ≤ N) := by price []
    filter_upwards [b, h.jet k] with i hi j a x
    exact (j a x).trans (Real.rpow_le_rpow_of_exponent_le hi
      (mul_le_mul_of_nonneg_right hd (by positivity)))

lemma pays (hd : δ = cross₁ ∨ δ = cross₂) (hot : Bool)
    {f : Hy (Bool → V 3 → ℝ)}
    (hf : Ev (∀ a, (roundArea 3).real (Function.support (f a)) ≤ N ^ (-δ / 1000))) :
    Ev (1 / shard hot ^ 11 + 2 *
      (N ^ (10 ^ 13 * Optic.tau) * √(area f) + 1 / shard hot ^ 19) ≤
        N ^ (-δ / 3000)) := by
  have ha : Ev (0 ≤ area f ∧ area f ≤ 2 * N ^ (-δ / 1000)) := by
    filter_upwards [hf] with i h
    rw [area, Fintype.sum_bool, two_mul]
    exact ⟨add_nonneg (by positivity) (by positivity), add_le_add (h _) (h _)⟩
  rcases hd with rfl|rfl <;> cases hot <;> simp only [shard] <;> price [ha]

lemma resolution (hd : δ = cross₁ ∨ δ = cross₂) (hot : Bool) :
    Ev (1000 ≤ Optic.nu ∧ Optic.nu * (1 / shard hot ^ 2) ≤ N ^ (-δ) ∧ N ^ (-δ) ≤ 0.001) := by
  rcases hd with rfl|rfl <;> cases hot <;> simp only [shard] <;> price []

variable [Pace] [Timing] [Span] [GoodSpan]
  {i : HPane} {s : Hy LocalScale} {p t : Hy ℝ} {hot : Bool} {q : Hy (ℝ → S3)}

lemma patch_bound (hot : Bool) (h : Visit i s) (hw : Ev (t ∈ s.time)) :
    Ev (Optic.A ≤ shard hot * s.R ∧ |Real.sin (foldTime t)| ≤ shard hot * s.R) := by
  have hg : Ev (|Real.sin (foldTime t)| ≤ 9 * s.R) := by
    filter_upwards [hw, h.place, h.radius] with i hw hp hr
    have e := (Real.abs_sin_sub_sin_le t s.c.1).trans (show |t - s.c.1| ≤ 0.001 * s.R from hw)
    rw [show foldTime t = t + gap t from (add_sub_cancel _ _).symm, sin_gap]
    have f : |Real.sin t| ≤ |Real.sin s.c.1| + |Real.sin t - Real.sin s.c.1| :=
      norm_le_insert' (Real.sin t) (Real.sin s.c.1)
    rw [Leak.width] at hp
    linarith only [f, hp, e, hr.1, norm_nonneg (S3.xyz s.c.2)]
  price [floor_bound h, hg, h.radius, fine hot]

section

open Optic WGeo

variable [Yard] [Lamp] [Cups] [Action.Kit] [RakeData]
  {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}
  [YardOK] [YardOptics] [Ray.FlowTheory]
  [PaceOK] [RakeBasic] [RakeDynamics] [Geometry] [Incidence] [FreezeAPI]
  [CupsAPI] [SnapAPI] [KernelAPI] [BaseAPI]

lemma active_saved (h : Session i s p) (full : Ev (tT = fullT))
    (strong : Ev (shard hot ^ 60 ≤ p * s.R)) (g : Flicker hot v φ)
    (hd : δ = cross₁ ∨ δ = cross₂) (hq : Ev (s.Speed q δ)) (hw : Ev (t ∈ s.time))
    (ht : Ev (foldTime t ∈ hours)) (hon : Ev (rho ≤ foldTime t)) :
    Ev (Saved s (s.frame p) q δ ((s.frame p).matrix t (raw hot v φ (foldTime t)))
      (N ^ (-δ / 3000)) (1 / shard hot ^ 11)) := by
  have ward := active_ward h full ht hon hw hq
  obtain ⟨lo, hi, wide⟩ := aperture hd
  obtain ⟨f, hf, b, one, a⟩ := Incidence.cutoff δ lo hi _ _ _ ward
  have fl : Flash hot p s.R s.c.1 (foldTime t) t :=
    ⟨scale h, strong, ht, (hw.and h.radius).mono (fun e =>
      le_trans e.1 (mul_le_mul_of_nonneg_right (by norm_num) e.2.1.le))⟩
  filter_upwards [ward, one, fl.flake g (patch_bound hot h.toVisit hw),
    fl.angle g (widen_spice hf wide) b, Geometry.bounds, YardOptics.circ.close.good, YardOK.setup,
    RakeBasic.structured fl.scale s.c.1, RakeDynamics.rays fl.scale s.c.1,
    pays hd hot a, resolution hd hot]
    with j hw ho bad angle o gm hy hr rays pay res
  dsimp only at bad angle
  exact (test_savings _ bad angle (fun _ => covers gm o (traces gm hy hr rays)
    hw f ho res)).mono pay le_rfl

end

end

section

/-! ## When is the packet frequency large enough? -/

lemma find_column {I J : Type} {A : MatOp I J} {x : Arr I} (h : A x ≠ 0) :
    ∃ j i, A.get j i ≠ 0 ∧ x i ≠ 0 := by
  by_contra! hz
  apply h
  funext j
  rw [MatOp.ap_eq, pair, Pi.zero_apply]
  refine Eq.trans (congrArg hsum (show _ = (0 : Arr I) from funext fun i => ?_)) (map_zero _)
  change starRingEnd ℂ (A†.get i j) * x i = 0
  rw [MatOp.dag_get, starRingEnd_self_apply]
  by_cases e : A.get j i = 0
  · rw [e, zero_mul]
  · rw [hz j i e, mul_zero]

lemma find_time [Period] {x : Wave} {t : ℝ} {k} (h : atTime x t k ≠ 0) :
    ∃ n, x ((n, k.1), k.2) ≠ 0 := by
  by_contra! hz
  exact h (by
    rw [atTime_apply, show (fun n => fiber n x k) = 0 from funext hz, map_zero]
    rfl)

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Span] [GoodSpan]
  {i : HPane} {s : Hy LocalScale} {p : Hy ℝ} {hot : Bool}

lemma strength [RakeData] [RakeBasic] (h : Session i s p) {x : Hy Wave}
    (hx : Ev (Condition hot x)) :
    Ev (shard hot ^ 60 ≤ p * s.R) ∨ Ev ((s.frame p).coeff x = 0) := by
  cases hot
  · left; simp only [shard]; price [h.p_low]
  · refine or_iff_not_imp_right.mpr fun he => ?_
    have e : Ev (m⁻¹ * N ^ (-0.2 : ℝ) ≤ 2 ^ 22 * p) := by
      filter_upwards [hx, ev_not.mpr he, RakeBasic.structured (scale h) s.c.1]
        with j hx he hr
      obtain ⟨t, ht⟩ := Function.ne_iff.mp he
      rw [Rake.coeff_apply] at ht
      obtain ⟨l, k, hk, hw⟩ := find_column (show (s.frame p).matrix t (atTime x t) ≠ 0 from
        fun e => ht (by rw [e]; rfl))
      obtain ⟨n, hn⟩ := find_time hw
      have hb : slam k.1 ∈ band true := hx.spectrum _ hn
      exact hb.1.trans (hr.toTight.matrix_support t l k hk).2
    simp only [shard]
    price [e, floor_bound h.toVisit, h.radius]

/-! ## The projected wave -/

variable [Lamp] [Press]
  {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}

omit [Sparse] [Pace] [Timing] [Span] [GoodSpan] in
lemma output_finite [LampSimple] [BaseAPI] :
    Ev (FinSupp (output hot v φ)) := by
  filter_upwards [LampSimple.good] with i g
  refine (finite_full_le (m⁻¹ ^ 2)).subset fun k hk => ?_
  exact not_lt.mp fun h => hk (g.finite _ _ _ _ h)

omit [Pace] [Timing] [Span] [GoodSpan] [Lamp] [Press] in
lemma error_gain (hot : Bool) {δ : ℝ} (hd : δ = cross₁ ∨ δ = cross₂) :
    Ev (error hot + N ^ (-δ / 3000) ≤ N ^ (-δ / 4000) ∧
      error hot + 1 / shard hot ^ 11 ≤ 1 / shard hot ^ 10 ∧ 0 ≤ 1 / shard hot ^ 11) := by
  cases hot <;> simp only [error, Bool.false_eq_true, ↓reduceIte, shard] <;>
    rcases hd with rfl|rfl <;> price []

open Optic WGeo

variable [Yard] [Cups] [Action.Kit] [RakeData]
  [YardOK] [YardOptics] [Ray.FlowTheory] [PaceOK]
  [RakeBasic] [RakeDynamics] [Geometry] [Incidence] [FreezeAPI]
  [CupsAPI] [SnapAPI] [KernelAPI] [BaseAPI] [TimeAPI] [LampSimple] [FlameAPI]

lemma saved (h : Session i s p) (g : Fire hot v φ load)
    (strong : Ev (shard hot ^ 60 ≤ p * s.R))
    {q : Hy (ℝ → S3)} {δ : ℝ} (hd : δ = cross₁ ∨ δ = cross₂) (hq : Ev (s.Speed q δ)) :
    Ev (∀ t ∈ s.time, Saved s (s.frame p) q δ ((s.frame p).coeff (output hot v φ) t).ofLp
      (N ^ (-δ / 4000)) (1 / shard hot ^ 10)) := by
  have f := FlameAPI.flicker g
  refine ev_forall.mpr fun t => ev_imp.mpr fun hw => ?_
  have act : Ev (foldTime t ∈ hours → rho ≤ foldTime t →
      Saved s (s.frame p) q δ ((s.frame p).matrix t (raw hot v φ (foldTime t)))
        (N ^ (-δ / 3000)) (1 / shard hot ^ 11)) :=
    ev_imp.mpr fun ht => ev_imp.mpr fun ho => active_saved h g.full strong f hd hq hw ht ho
  filter_upwards [act, f.starts, f.close, Fragment.finite f (foldTime t),
    output_finite (hot := hot) (v := v) (φ := φ), Para.wrap, error_gain hot hd,
    RakeBasic.structured (scale h) s.c.1]
    with j act starts close hf hy wr e hr
  apply Saved.mono _ e.1 e.2.1
  rw [Rake.coeff_apply]
  have b : Ball 1 ((s.frame p).matrix t
      (atTime (output hot v φ) t - taper (foldTime t) • raw hot v φ (foldTime t))) (error hot) := by
    rw [← one_mul (error hot)]
    exact (hr.toTight.matrix_mbd t).ap (((fits_atTime_one (hy.fits _) t).sub
      ((hf.fits _).rsmul _)).self.mono (close t))
  by_cases ha : taper (foldTime t) • raw hot v φ (foldTime t) = 0
  · rw [ha, sub_zero] at b
    exact (trivial_save (Real.rpow_nonneg N_pos.le _) e.2.2).near (Para.taper_le (foldTime t))
      (by rw [smul_zero, sub_zero]; exact b)
  have lo : rho ≤ foldTime t := by
    by_contra! h
    have e : N ^ (-Optic.tau) = rho := Real.rpow_neg N_pos.le _
    exact ha (by rw [starts _ (e.symm ▸ h.le), smul_zero])
  have hi : foldTime t ≤ 2 * noon := by
    by_contra! h
    exact ha (by rw [(wr.endgame h.le).1, zero_smul])
  apply (act ⟨rho_pos.le.trans lo, hi⟩ lo).near (Para.taper_le (foldTime t))
  rw [map_sub, LinearMap.map_smul_of_tower] at b
  exact b

end

open MeasureTheory Action

section

/-! ## Paying the graph floor -/

variable [Request] [Design] [Scene] [Sparse] [Kit]

lemma coarse_graph [GraphAPI] {x : Hy Wave} (hf : Ev (FinSupp x))
    (hx : X opPath x ≲[coarse] 1)
    (hc : Ev (∀ i, m⁻¹ ^ 2 < lam i.1 → x i = 0)) :
    Xgraph opPath 1 x ≲[coarse] 1 := by
  have a : OBall coarse 1 x 1 :=
    RBall.iff.mpr ⟨hf.mono (fun h => h.fits _), Para.sway hx
      (hf.mono fun h => ⟨wnorm_nonneg .., wnorm_le_Xr _ _ (h.fits _)⟩)⟩
  have b : OBall coarse (full 1) x 1 := by
    refine a.dom fun i => ?_
    have e : Ev (0 ≤ lam i.1 * ‖x i‖ ∧ lam i.1 * ‖x i‖ ≤ m⁻¹ ^ 2 * ‖x i‖) := by
      filter_upwards [hc] with j hj
      refine ⟨mul_nonneg (lam_pos _).le (norm_nonneg _), ?_⟩
      rcases le_or_gt (lam i.1) (m⁻¹ ^ 2) with g|g
      · exact mul_le_mul_of_nonneg_right g (norm_nonneg _)
      · rw [hj i g, norm_zero, mul_zero, mul_zero]
    simp only [full_apply, Real.rpow_one, Wt.one_apply, one_mul]
    price [e]
  have t : OMB coarse (full 1) 1 opPath 1 := by
    simpa [Lane.wt] using (shift_path.bound 0).mono (Budget.base_le coarse)
  simp only [Xgraph, pathMass_one, one_mul]
  exact Para.stack a.norm (t.ap₁ b).norm

end

section

/-! ## The local tested wave -/

variable [Request] [Design]

def cut [Moment] (i : Pane) (s : LocalScale) (t : ℝ) : ℂ :=
  ((s.cutoff t * WideFn i t : ℝ) : ℂ)

/-- Packet path after multiplying the analyzed wave by the window cutoff. -/
def streak [Moment] (i : Pane) (s : LocalScale) (r : Rake) (x : Wave) : ℝ → r.Fiber :=
  cut i s • r.coeff x

section

variable [Moment] (i : Pane) {s : LocalScale}

lemma cut_time (hs : 0 < s.R) {t : ℝ} (ht : cut i s t ≠ 0) : t ∈ s.time :=
  s.cutoff_supp hs t (fun h => ht (by rw [cut, h, zero_mul, Complex.ofReal_zero]))

lemma cut_supp (hs : 0 < s.R) : PathSupp s.c.1 (0.002 * s.R) (cut i s) :=
  fun _ ht => le_trans (cut_time i hs ht) (mul_le_mul_of_nonneg_right (by norm_num) hs.le)

lemma streak_supp (hs : 0 < s.R) {r : Rake} {x : Wave} :
    PathSupp s.c.1 (0.002 * s.R) (streak i s r x) :=
  fun t ht => cut_supp i hs t (fun h => ht (by rw [streak, Pi.smul_apply', h, zero_smul]))

variable [GalaxyAPI]

lemma cut_size (s : LocalScale) (t : ℝ) : ‖cut i s t‖ ≤ 1 := by
  rw [cut, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.cutoff_nonneg t)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (s.cutoff_le_one t)).trans ((Wide_narrow i).bound t)

lemma streak_packet [TimeAPI] (s : LocalScale) (r : Rake) {x : Wave} (hx : FinSupp x)
    (L : Set r.Label) :
    s.packet r (Wide i x) L = fun t => keep L (streak i s r x t) := by
  rw [LocalScale.packet_eq]
  funext t
  congr 1
  rw [Pi.smul_apply', streak, Pi.smul_apply', Rake.coeff_apply, Rake.coeff_apply, Wide,
    atTime_scalarOp_time (a := fun u => ↑(WideFn i u)) _ _ _ _, map_smul, cut,
    Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  · rfl
  · exact (Wide_narrow i).periodic.comp Complex.ofReal
  · exact Complex.ofRealCLM.differentiable.comp ((Wide_narrow i).smooth.differentiable (by simp))
  · exact sliceable_of_one (hx.fits _)

open Null.LocalScale

lemma cut_short_of {C : ℝ} (hc : 0 ≤ C) (h : ∀ t, |deriv (WideFn i) t| ≤ C)
    (hr : s.R ∈ Set.Ioc 0 1) :
    ShortPath s.c.1 s.R (cutoffFee + C) (cut i s) := by
  refine ShortPath.ofReal ⟨hr, (s.cutoff_smooth.mul (Wide_narrow i).smooth).of_le (by simp),
    fun t ht => (s.cutoff_short hr).supp t (left_ne_zero_of_mul ht),
    fun t => ?_, fun t => ?_⟩

  · rw [← Complex.norm_real]
    exact (cut_size i s t).trans (one_le_cutoffFee.trans (le_add_of_nonneg_right hc))
  · rw [deriv_fun_mul (s.cutoff_smooth.differentiable (by simp) t)
      ((Wide_narrow i).smooth.differentiable (by simp) t), add_div]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_) <;>
      rw [Real.norm_eq_abs, abs_mul]
    · exact (mul_le_of_le_one_right (abs_nonneg _) ((Wide_narrow i).bound _)).trans
        (s.cutoff_deriv hr.1 t)
    · rw [abs_of_nonneg (s.cutoff_nonneg t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (s.cutoff_le_one _)).trans
        ((h t).trans (le_div_self hc hr.1 hr.2))

end

variable [Scene] [Pace] [Span] {i : HPane} {s : Hy LocalScale} {p : Hy ℝ}

lemma cut_short [GalaxyAPI] (h : Visit i s) :
    ∃ A : ℝ, Ev (ShortPath s.c.1 s.R A (cut i s)) := by
  obtain ⟨C, hc⟩ := WideFn_est 1
  simp only [iteratedDeriv_one] at hc
  exact ⟨_, h.radius.mono fun hr =>
    cut_short_of i (abs_nonneg C) (fun t => (hc i t).trans (le_abs_self _)) hr⟩

lemma cut_probe [GalaxyAPI] (h : Visit i s) : ProbeCut (cut i s) s.c.1 s.R := by
  obtain ⟨A, hA⟩ := cut_short h
  refine ⟨hA.mono ShortPath.path, h.radius.mono (fun hr => cut_supp _ hr.1), ?_, ?_⟩
  · intro t
    exact Para.sway (.refl _) (.of_forall ⟨norm_nonneg _, cut_size _ _ _⟩)
  · intro t
    exact Para.sway (.const A) (hA.mono fun ha =>
      ⟨mul_nonneg ha.radius.1.le (norm_nonneg _),
        (le_div_iff₀' ha.radius.1).mp (ha.deriv_bound t)⟩)

end

/-! ## Package for dynamics -/

section

variable [Request] [Design] [Scene] [Pace] [Span]

/-- The crossing test parameters. -/
structure Test where
  i : HPane
  s : Hy LocalScale
  p : Hy ℝ
  session : Session i s p
  q : Hy (ℝ → S3)
  δ : ℝ
  aperture : δ = cross₁ ∨ δ = cross₂
  target : Ev (s.Speed q δ)

namespace Test

variable (u : Test)

abbrev R [UIdx] := u.s.R
abbrev tc [UIdx] := u.s.c.1

variable [RakeData]
abbrev r [UIdx] := u.s.frame u.p
def a [UIdx] (x : Wave) : ℝ → u.r.Fiber := streak u.i u.s u.r x
abbrev rel [UIdx] := u.s.relevant u.r
abbrev cross [UIdx] := u.s.crossings u.r u.q u.δ
abbrev χ [UIdx] := cut u.i u.s

omit [RakeData] in
lemma cut [GalaxyAPI] : ProbeCut u.χ u.tc u.R := cut_probe u.session.toVisit

lemma supp (x : Hy Wave) : Ev (PathSupp u.tc (0.002 * u.R) (u.a x)) :=
  u.session.radius.mono fun hr => streak_supp _ hr.1

end Test

/--
Data for the dynamical step from energy gain to path estimates.
The phase here is the potential to be used in the equation; taken
empty in the medium case.
-/
structure Active [RakeData] [Kit] [WGeo.Yard] [Press]
    (u : Test) (hot : Bool) (x : Hy Wave) (v : Hy Veil) : Prop where
  strong : Ev (shard hot ^ 60 ≤ u.p * u.R)
  regular : Ev (Fits (full 2) x)
  energy : Ev (∀ t, Ball 1 (atTime x t) load)
  path : Ev (Tpath (u.a x))
  norm : T u.R (u.a x) ≲[faint] load ^ 4
  deriv : lpNorm (deriv (u.a x)) 2 volume ≲[coarse] 1
  crossing : Ev (∀ t, ‖keep u.cross (u.a x t)‖ ≤ N ^ (-u.δ / 4000))
  relevant : Ev (¬ Safe u.s → ∀ t, ‖keep u.rel (u.a x t)‖ ≤ 1 / shard hot ^ 10)
  basic : Veil.Basic v
  scalar : Veil.Scalar v
  placed : Veil.Placed v
  light : Veil.LightOn v (WGeo.Ray.flow WGeo.Yard.dome) load
  medium : hot = false → Ev (v = [])
  drive : ∃ g : Hy Wave, Ev (Fits 1 g) ∧ wnorm 1 g ≲[faint] 1 ∧
    SmallDual hot (opPath x + v.op x - g)

end

variable [Request] [Design]

lemma carry [Moment] [GalaxyAPI] {s : LocalScale} (hr : 0 < s.R) (i : Pane)
    {r : Rake} {L : Set r.Label} {x : Wave} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t ∈ s.time, Ball 1 (L.indicator (r.coeff x t).ofLp) B) (t : ℝ) :
    ‖keep L (streak i s r x t)‖ ≤ B := by
  rw [streak, Pi.smul_apply']
  by_cases e : cut i s t = 0
  · rwa [e, zero_smul, map_zero, norm_zero]
  have h0 : ‖keep L (r.coeff x t)‖ ≤ B := by
    rw [← Rake.wnorm_ofLp, keep_eq]
    exact (h t (cut_time i hr e)).wnorm_le
  rw [cut, Complex.coe_smul, map_smul, norm_smul]
  apply le_trans _ h0
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.norm_real]
  exact cut_size i s t

namespace Meter
attribute [scoped price_def] load Test.R
end Meter

open scoped Meter
open WGeo

variable [Scene] [Sparse] [Pace] [Timing] [Span] [GoodSpan]

lemma Test.coarse_R (u : Test) : u.R ≐[coarse] 1 := by
  price [floor_bound u.session.toVisit, u.session.radius]

variable [Lamp] [Press] [Cups] [Kit] [Yard] [RakeData]
  {hot : Bool} {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)}

variable
  [LampSimple] [BaseAPI] [TimeAPI] [GalaxyAPI] [FlameAPI] [FlamePlusAPI]
  [YardOK] [YardOptics] [Ray.FlowTheory] [PaceOK] [CupsAPI]
  [RakeBasic] [RakeDynamics] [Optic.Geometry] [Optic.Incidence] [FreezeAPI]
  [SnapAPI] [KernelAPI] [GraphAPI] [RakeTransfer]

lemma active (u : Test) (g : Fire hot v φ load) :
    Ev (u.a (output hot v φ) = 0) ∨ ∃ w, Active u hot (output hot v φ) w := by
  let x : Hy Wave := output hot v φ
  have f := FlameAPI.flame g
  rcases strength u.session f.condition with st | z
  swap
  · exact .inl (z.mono fun e => by rw [Test.a, streak, Test.r, e, smul_zero])
  have hf : Ev (FinSupp x) := output_finite
  have ht := hf.mono (fun h => h.fits (full 2))
  have hx : X opPath x ≲[faint] load ^ 4 := by
    apply f.path.trans
    cases hot <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> price []
  obtain ⟨_, hs⟩ := cut_short u.session.toVisit
  obtain ⟨hp, hn, hd⟩ := short_est_complex (scale u.session) ht hs
  have ha := saved u.session g st u.aperture u.target
  right
  refine ⟨(if hot then v else []), st, ht, ?_, hp, hn.trans hx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ev_forall.mpr fun t => ?_
    have h : Ev (wnorm 1 (atTime (output hot v φ) t) ≤ load) := by
      have b : wnorm 1 (atTime (output hot v φ) t) ≲[faint] 1 := f.energy t
      price [b]
    exact (h.and hf).mono fun a => (fits_atTime_one (a.2.fits _) t).self.mono a.1
  · have graph := coarse_graph hf (by price [hx]) (LampSimple.good.mono fun s => s.finite hot v φ)
    exact (hd.mono Meter.budgets).trans (by price [hx, graph, u.coarse_R])
  · filter_upwards [u.session.radius, ha] with i hr ha
    exact carry hr.1 _ (Real.rpow_nonneg N_pos.le _) (fun t h => (ha t h).crossing)
  · filter_upwards [u.session.radius, ha] with i hr ha h
    exact carry hr.1 _ (by positivity) (fun t ht => (ha t ht).unsafe_patch h)
  · cases hot
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨.const _, Veil.Every.nil _⟩
    · exact g.basic
  · cases hot
    · exact Veil.Every.nil _
    · exact g.scalar
  · cases hot
    · exact Veil.Every.nil _
    · exact g.placed
  · cases hot
    · exact Veil.Every.nil _
    · exact g.light
  · rintro rfl
    exact .of_forall rfl
  · cases hot
    · simpa only [Bool.false_eq_true, ↓reduceIte, Veil.op_nil, MatOp.zero_ap, add_zero]
        using FlamePlusAPI.base_drive g
    · exact f.drive

end

/-! ## Packet response -/

section
open Ultra RM Micro Years Lamp Null Fragment Action
open scoped Real Para.Tariff Years.TimePrice Meter

open MeasureTheory

/-- Local freezing at the packet scale, and a cheap bound on rate.
We need the latter on a slightly wider interval. -/
structure Gentle [Request] [Design] [Scene] [Pace] [Span] [Press] [RakeData]
    (u : Test) (v : Hy Veil) : Prop where
  freeze : Ev (∀ t ∈ probeSlot u.tc u.R, MBd 1 1 (v.mismatch v u.r t) (load / u.R))
  rate : Ev (∀ t, |t - u.tc| ≤ 0.0021 * u.R →
    ∀ j, ‖v.rate u.r t j‖ ≤ (u.p * u.R) ^ (0.02 : ℝ) / u.R)

section

variable [Request] [Design] [Scene] [Pace] [Span]
  {u : Test} {w : Hy PartVeil} {t : Hy ℝ}

lemma no_rate (hp : PartVeil.Placed w) (h : ¬ |Real.sin t| ≲[faint] w.R)
    (r : Hy Rake) : Ev (w.rate r t = 0) := by
  have e : Ev (∀ s x ξ, w.sym s t x ξ = 0) :=
    ev_forall.mpr fun s => ev_forall.mpr fun x => ev_forall.mpr fun ξ =>
      by
        by_contra g
        exact h (Para.sway (hp.mark s t x ξ (ev_not.mpr g)) (.of_forall
          ⟨abs_nonneg _, le_add_of_nonneg_right (norm_nonneg _)⟩))
  filter_upwards [e] with i e
  funext j
  rw [PartVeil.rate, PartVeil.val, e, smul_zero, Pi.zero_apply]

variable [Sparse] [Timing] [GoodSpan]

/-- In the safe regime any non-negligible piece has radius
not much smaller than the patch scale. -/
lemma radius_safe (g : Ev (Safe u.s)) (hw : PartVeil.Basic w) (hp : PartVeil.Placed w)
    (ht : Ev (|t - u.tc| ≤ 0.003 * u.R)) (hs : |Real.sin t| ≲[faint] w.R) :
    Ev (u.R ≤ Optic.nu ^ 4 * w.R) := by
  rcases ev_or.mp g with h|h
  · have low : N ≲[faint] P w.tc * w.R := hp.R_low
    price [h, low, Timing.P_upper w.tc, hw.R_pos]
  · have e : Ev (0.001 * u.R ≤ |Real.sin t|) := by
      filter_upwards [ht, h] with i ht h
      have sin := (Real.abs_sin_sub_sin_le t u.tc).trans ht
      change 0.004 * u.R ≤ |Real.sin u.tc| at h
      linarith only [h, sin, neg_le_abs (|Real.sin t| - |Real.sin u.tc|),
        abs_abs_sub_abs_le_abs_sub (Real.sin t) (Real.sin u.tc)]
    price [hs, e, hw.R_pos]

lemma rate_part (g : Ev (Safe u.s)) (hw : PartVeil.Basic w) (hp : PartVeil.Placed w)
    (ht : Ev (|t - u.tc| ≤ 0.0021 * u.R)) (r : Hy Rake) :
    Ev (∀ j, ‖w.rate r t j‖ ≤ N ^ (0.001 : ℝ) / u.R) := by
  by_cases hs : |Real.sin t| ≲[faint] w.R
  · have ht' : Ev (|t - u.tc| ≤ 0.003 * u.R) := by
      filter_upwards [ht, u.session.radius] with i ht hr
      exact ht.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.1.le)
    have e : Ev (w.R⁻¹ * N ^ (0.0001 : ℝ) ≤ N ^ (0.001 : ℝ) / u.R) := by
      price [radius_safe g hw hp ht' hs, u.session.radius, hw.R_pos]
    filter_upwards [e, hw.bound, hw.R_pos] with i e hb hr j
    rw [PartVeil.rate, PartVeil.val, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (hb ..) (inv_pos.mpr hr).le).trans e
  · filter_upwards [no_rate hp hs r, u.session.radius] with i e hr j
    rw [e, Pi.zero_apply, norm_zero]
    exact div_nonneg (Real.rpow_nonneg N_pos.le _) hr.1.le

variable [Press] [PressAPI] [RakeData] [RakeBasic] [PocketAPI]

lemma miss (g : Ev (Safe u.s)) (strong : Ev (shard true ^ 60 ≤ u.p * u.R))
    (hw : PartVeil.Basic w) (hp : PartVeil.Placed w) (ht : Ev (t ∈ probeSlot u.tc u.R)) :
    OMB faint 1 1 (Path.miss w u.r t) u.R⁻¹ := by
  have sc := scale u.session
  have hr : Ev (u.r.Structured u.p u.R u.tc) := RakeBasic.structured sc u.tc
  by_cases hs : |Real.sin t| ≲[faint] w.R
  swap
  · apply RMB.of_mbd
    filter_upwards [no_rate hp hs u.r, hr, (PressAPI.placed_tail hw hp hs).half,
      u.session.radius] with i e hr m hR
    rw [Path.miss_rate_zero e]
    exact ((hr.matrix_mbd t).mul m).mono
      (le_trans (by norm_num) ((one_le_inv₀ hR.1).mpr hR.2))
  by_cases hc : Ev (Path.Coupled u.p w.p)
  swap
  · have hn := ev_not.mpr hc
    apply RMB.zero.congr
    filter_upwards [Path.freq_off hr ht hw hn, hr, hn, PressAPI.rules] with i e hr hc rules
    rw [Path.miss_rate_zero e, Path.matrix_zero_piece hr.toTight hc rules]
  have ht' : Ev (|t - u.tc| ≤ 0.003 * u.R) := by
    filter_upwards [ht, u.session.radius] with i ht hr
    exact (Path.slot_iff.mp ht).trans (mul_le_mul_of_nonneg_right (by norm_num) hr.1.le)
  have rr := radius_safe g hw hp ht' hs
  simp only [shard] at strong
  unfold Path.Coupled at hc
  refine (PocketAPI.packet sc ht' hw ?_ ?_).trans ?_
  · unfold rakeWidth
    price [rr, strong, hw.R_pos, sc.p_pos, sc.R_pos]
  · unfold rakeWidth
    price [hc, strong, hw.p_pos, sc.p_pos, sc.R_pos]
  · price [rr, hw.R_pos, sc.R_pos]

end

lemma rate_sum {v : Veil} {r : Rake} {t A : ℝ} {j : r.Label}
    (h : ∀ w ∈ v, ‖w.rate r t j‖ ≤ A) :
    ‖v.rate r t j‖ ≤ v.length * A := by
  induction v with
  | nil => simp [Path.rate_nil]
  | cons w v ih =>
    rw [Path.rate_cons, Pi.add_apply, Pi.add_apply, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm _ 1, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add (h w (by simp))
      (ih (fun w m => h w (List.mem_cons_of_mem _ m))))

section

variable [Request] [Design] [Scene] [Pace] [Span] [Press] [RakeData]
  {u : Test} {v : Hy Veil}

lemma gentle_nil (he : Ev (v = [])) : Gentle u v := by
  have p : Ev (0 ≤ u.p * u.R) := u.session.p_low.mono fun h => (Real.rpow_nonneg N_pos.le _).trans h
  constructor
  · filter_upwards [he, u.session.radius] with i e hr t ht
    rw [e, Path.mismatch_nil]
    exact MBd.zero.mono (div_nonneg (Real.rpow_nonneg N_pos.le _) hr.1.le)
  · filter_upwards [he, p, u.session.radius] with i e hp hr t ht j
    rw [e, Path.rate_nil, Pi.zero_apply, Pi.zero_apply, norm_zero]
    exact div_nonneg (Real.rpow_nonneg hp _) hr.1.le

lemma gentle_safe [Sparse] [Timing] [GoodSpan] [PressAPI] [RakeBasic] [PocketAPI]
    (g : Ev (Safe u.s)) (strong : Ev (shard true ^ 60 ≤ u.p * u.R))
    (hv : Veil.Basic v) (hp : Veil.Placed v) : Gentle u v := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, _, hm⟩ := Path.matches_of_parts hv (scale u.session).R_pos
      (fun w hw _ ht => miss g strong (hv.pieces w hw) (hp w hw) ht)
    have e : Ev (C ≤ load) := by price [hC]
    filter_upwards [hm, e, u.session.radius] with i hm e hr t ht
    exact (hm t ht).mono (div_le_div_of_nonneg_right e hr.1.le)
  · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have each : Ev (∀ w ∈ v, ∀ j, ‖w.rate u.r t j‖ ≤ N ^ (0.001 : ℝ) / u.R) :=
      ev_forall.mpr fun w => ev_imp.mpr fun hw =>
        rate_part g (hv.pieces w hw) (hp w hw) ht _
    have e : Ev (v.length * (N ^ (0.001 : ℝ) / u.R) ≤ (u.p * u.R) ^ (0.02 : ℝ) / u.R) := by
      simp only [shard] at strong
      have l : ↑v.length ≲[faint] 1 := hv.length
      price [l, strong, u.session.radius, (scale u.session).p_pos]
    filter_upwards [each, e] with i h e j
    exact (rate_sum (fun w m => h w m _)).trans e

end

/-! ## A crude L¹ bound for unsafe patches

No freezing: directly use the short time support. -/

lemma patch_size {c R : ℝ} (h : 0 ≤ R) :
    volume.real (probeSlot c R) ≤ R := by
  rw [probeSlot, Real.volume_real_Icc_of_le (by linarith)]
  linarith

scoped instance {c R : ℝ} : IsFiniteMeasure (volume.restrict (probeSlot c R)) := by
  unfold probeSlot
  infer_instance

lemma arc_patch [Period] (wide : 2 ≤ Period.len) (c : ℝ) {R : ℝ} (hR : R ≤ 1)
    (a d : ℝ) :
    ∃ u : ℝ, ∀ t ∈ probeSlot c R, arc t a < d → t ∈ Set.Icc (u - 2 * d) (u + 2 * d) := by
  by_cases h : ∃ u ∈ probeSlot c R, arc u a < d
  swap
  · exact ⟨0, fun t ht g => (h ⟨t, ht, g⟩).elim⟩
  obtain ⟨u, hu, g⟩ := h
  refine ⟨u, fun t ht e => ?_⟩
  have diff : |t - u| < Period.len / 2 :=
    abs_lt.mpr (by constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2, wide, hR])
  have tr := arc_triangle t a u
  rw [arc_comm a u, arc, fold_self diff] at tr
  constructor <;> linarith only [g, e, (abs_le.mp tr).1, (abs_le.mp tr).2]

section

variable {I J : Type} {c R : ℝ} {T : ℝ → MatOp I J}

def Charge (c R : ℝ) (T : ℝ → MatOp I J) (B : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, IntegrableOn f (probeSlot c R) ∧
    (∫ t in probeSlot c R, f t) ≤ B ∧ ∀ t ∈ probeSlot c R, MBd 1 1 (T t) (f t)

lemma charge_patch [Period] (wide : 2 ≤ Period.len) (hR : R ∈ Set.Ioc 0 1)
    {a d B : ℝ} (hd : 0 < d) (hb : 0 ≤ B)
    (g : ∀ t, MBd 1 1 (T t) (B / d))
    (tail : ∀ t, 2 * d ≤ arc t a → MBd 1 1 (T t) (1 / 2)) :
    Charge c R T (1 + 8 * B) := by
  obtain ⟨u, hu⟩ := arc_patch wide c hR.2 a (2 * d)
  let f := (Set.Icc (u - 2 * (2 * d)) (u + 2 * (2 * d))).indicator (fun _ => B / d)
  have hf : Integrable f :=
    (integrableOn_const (C := B / d) isCompact_Icc.measure_ne_top).integrable_indicator
      measurableSet_Icc
  have hn (t) : 0 ≤ f t :=
    Set.indicator_nonneg (fun _ _ => div_nonneg hb hd.le) _
  refine ⟨fun t => 1 + f t, (integrable_const _).add hf.integrableOn, ?_, ?_⟩
  · rw [integral_add (integrable_const _) hf.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one]
    refine add_le_add ((patch_size hR.1.le).trans hR.2)
      ((integral_mono_measure Measure.restrict_le_self (.of_forall hn) hf).trans ?_)
    unfold f
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith only [hd]), smul_eq_mul,
      ← mul_div_assoc, div_le_iff₀ hd]
    exact le_of_eq (by ring)
  · intro t ht
    rcases le_or_gt (2 * d) (arc t a) with e|e
    · exact (tail t e).mono (by linarith only [hn t])
    · apply (g t).mono
      change _ ≤ 1 + f t
      rw [show f t = B / d from Set.indicator_of_mem (hu t ht e) _]
      exact le_add_of_nonneg_left zero_le_one

end

lemma charge_sum [Press] [UIdx] {v : Veil} {c R B : ℝ}
    (h : ∀ w ∈ v, Charge c R w.space B) :
    Charge c R v.space (v.length * B) := by
  induction v with
  | nil =>
    rw [Veil.space_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨fun _ => 0, integrable_zero .., (integral_zero ..).le, fun _ _ => MBd.zero⟩
  | cons w v ih =>
    obtain ⟨f, hf, b, m⟩ := h w (by simp)
    obtain ⟨g, hg, b', m'⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [Veil.space_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1,
      add_mul, one_mul]
    refine ⟨fun t => f t + g t, hf.add hg, ?_, fun t ht => (m t ht).add (m' t ht)⟩
    rw [integral_add hf hg]
    exact add_le_add b b'

section

variable [Request] [Design] [Scene] [Press] [PressAPI]
  {c R : Hy ℝ}

lemma piece_charge {w : Hy PartVeil} (hw : PartVeil.Basic w)
    (hr : Ev (0 < R ∧ R ≤ 1)) :
    Ev (Charge c R w.space (1 + 8 * N ^ (0.01 : ℝ))) := by
  have tail : Ev (∀ t, 2 * w.R ≤ arc t w.tc → MBd 1 1 (w.space t) (1 / 2)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (PressAPI.far hw ht).half
  filter_upwards [PressAPI.bound_space hw, tail, hr, hw.R_pos] with i b t r h
  exact charge_patch (by unfold Period.len; tropic [Period.valid, Real.two_le_pi]) r h
    (Real.rpow_nonneg N_pos.le _) b t

variable [Sparse] [Pace] [Span] [Timing] [GoodSpan] [RakeData] [RakeBasic]

lemma fallback (u : Test) {v : Hy Veil} (h : Veil.Basic v) :
    Ev (Charge u.tc u.R (v.mismatch [] u.r) (N ^ (0.02 : ℝ))) := by
  have all : Ev (∀ w ∈ v, Charge u.tc u.R w.space (1 + 8 * N ^ (0.01 : ℝ))) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      piece_charge (h.pieces w hw) u.session.radius
  have b : Ev (v.length * (1 + 8 * N ^ (0.01 : ℝ)) ≤ N ^ (0.02 : ℝ)) := by
    have l : ↑v.length ≲[faint] 1 := h.length
    price [l]
  filter_upwards [all, b, RakeBasic.structured (scale u.session) u.tc] with i a b r
  obtain ⟨f, g, c, m⟩ := charge_sum a
  refine ⟨f, g, c.trans b, fun t ht => ?_⟩
  simp only [Veil.mismatch, Path.rate_nil, Pi.zero_apply, map_zero, MatOp.zero_mul, sub_zero]
  rw [← one_mul (f t)]
  exact (r.matrix_mbd t).mul (m t ht)

end

/-! ## Two ways to use the local error envelope -/

section

variable {E I J : Type} [NormedAddCommGroup E] {f : ℝ → E} {c R : ℝ}

def localLp (c R : ℝ) (f : ℝ → E) := lpNorm f 2 (volume.restrict (probeSlot c R))

lemma local_le (hf : MemLp f 2 volume) : localLp c R f ≤ lpNorm f 2 volume := by
  rw [localLp, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f Measure.restrict_le_self)

lemma local_const (hr : 0 ≤ R) {B : ℝ} (hb : 0 ≤ B) :
    localLp c R (fun _ => B) ≤ √R * B := by
  rw [localLp, Tcook.lp_const, Measure.real, Measure.restrict_apply_univ,
    abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (patch_size hr)) hb

lemma local_sup (hr : 0 ≤ R) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B) :
    localLp c R f ≤ √R * B :=
  le_trans (Tcook.lp_mono (memLp_const B) (fun t => (hb t).trans (Real.le_norm_self _)))
    (local_const hr ((norm_nonneg _).trans (hb 0)))

def fee (c R : ℝ) (T : ℝ → MatOp I J) (x : ℝ → Arr I) (f : ℝ → E) : ℝ :=
  ∫ t in probeSlot c R, ‖f t‖ * (wnorm 1 (T t (x t)) + wnorm 1 (x t) / R)

variable {T : ℝ → MatOp I J} {x : ℝ → Arr I} {A B : ℝ}

lemma term (hr : 0 ≤ R) {t : ℝ} (hx : Ball 1 (x t) A) (h : MBd 1 1 (T t) B) :
    ‖‖f t‖ * (wnorm 1 (T t (x t)) + wnorm 1 (x t) / R)‖ ≤ ‖f t‖ * (B * A + A / R) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg
    (wnorm_nonneg ..) (div_nonneg (wnorm_nonneg ..) hr)))]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.ap hx).wnorm_le
    (div_le_div_of_nonneg_right hx.wnorm_le hr)) (norm_nonneg _)

lemma fee_fixed (hr : 0 ≤ R) (hx : ∀ t, Ball 1 (x t) A)
    (hb : 0 ≤ B) (h : ∀ t ∈ probeSlot c R, MBd 1 1 (T t) B)
    (hf : MemLp f 2 volume) :
    |fee c R T x f| ≤ localLp c R f * (√R * (B * A + A / R)) := by
  have g : MemLp (fun _ => B * A + A / R) 2 (volume.restrict (probeSlot c R)) := memLp_const _
  refine le_trans ?_ ((Tcook.lp_cs (hf.restrict _) g).trans (mul_le_mul_of_nonneg_left
    (local_const hr (add_nonneg (mul_nonneg hb (hx 0).nonneg)
      (div_nonneg (hx 0).nonneg hr))) lpNorm_nonneg))
  rw [fee, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hf.restrict _).norm.integrable_mul g.norm)
  exact (ae_restrict_mem measurableSet_Icc).mono fun t m =>
    (term hr (hx t) (h t m)).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (norm_nonneg _))

lemma fee_charge (hr : 0 ≤ R) (hx : ∀ t, Ball 1 (x t) A) (h : Charge c R T B)
    {L : ℝ} (hf : ∀ t, ‖f t‖ ≤ L) :
    |fee c R T x f| ≤ L * (B * A + R * (A / R)) := by
  obtain ⟨k, hk, b, m⟩ := h
  have ha := (hx 0).nonneg
  have g := hk.integrable.mul_const A
  rw [fee, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((g.add (integrable_const (A / R))).const_mul L) ?_).trans ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (term hr (hx t) (m t ht)).trans (mul_le_mul_of_nonneg_right (hf t)
        (add_nonneg (mul_nonneg (m t ht).nonneg ha) (div_nonneg ha hr)))
  · rw [integral_const_mul, integral_add' g (integrable_const _), integral_mul_const,
      setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right b ha)
      (mul_le_mul_of_nonneg_right (patch_size hr) (div_nonneg ha hr)))
      ((norm_nonneg _).trans (hf 0))

end

/-! ## Removing labels -/

section

variable {r : Rake} (L : Set r.Label)

def strip (f : ℝ → r.Fiber) := fun t => keep L (f t)

lemma keep_inner (x y : r.Fiber) : inner ℂ x (keep L y) = inner ℂ (keep L x) y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, keep_eq, keep_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : j ∈ L <;> simp [e]

lemma keep_smul (c : r.Label → ℂ) (x : r.Fiber) : keep L (c • x) = c • keep L x := by
  rw [keep_eq, keep_eq]
  ext j
  by_cases e : j ∈ L <;> simp [e, label_smul_apply]

variable {a : ℝ → r.Fiber}

def readout (v : Veil) (a f : ℝ → r.Fiber) : ℝ :=
  ‖∫ t, inner ℂ (f t) (v.equation r a t)‖

lemma shift_labels (v : Veil) (ha : Tpath a) (f) :
    readout v (strip L a) f = readout v a (strip L f) := by
  unfold readout strip Veil.equation
  rw [ha.deriv_map]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [← keep_smul L, ← keep_smul L, ← map_add, keep_inner]

lemma strip_path (ha : Tpath a) : Tpath (strip L a) := ha.map _

lemma strip_supp {c R : ℝ} (ha : PathSupp c R a) : PathSupp c R (strip L a) :=
  fun t ht => ha t (fun e => ht (by rw [strip, e, map_zero]))

lemma strip_deriv (ha : Tpath a) :
    lpNorm (deriv (strip L a)) 2 volume ≤ lpNorm (deriv a) 2 volume := by
  unfold strip
  rw [ha.deriv_map]
  exact Tcook.lp_mono ha.memLp_deriv (fun _ => keep_norm ..)

lemma strip_T (ha : Tpath a) (R) : T R (strip L a) ≤ T R a :=
  T_map_one _ ha _ (keep_norm L)

lemma strip_sup {B : ℝ} (h : ∀ t, ‖a t‖ ≤ B) : ∀ t, ‖strip L a t‖ ≤ B :=
  fun t => (keep_norm ..).trans (h t)

end

namespace Meter

attribute [scoped price_rule T] T_nonneg

@[scoped price_rule lpNorm]
lemma lp_nonneg {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (p : ENNReal) (μ : Measure α) : 0 ≤ lpNorm f p μ := lpNorm_nonneg

attribute [scoped price_def] localLp

@[scoped price_rule error]
lemma error_nonneg [Request] [Design] [Moment] (hot : Bool) : 0 ≤ error hot :=
  Real.rpow_nonneg N_pos.le _

end Meter

open scoped Meter
open WGeo

namespace Active

variable [Request] [Design] [Scene] [Pace] [Span] [RakeData] [Kit] [Press] [Yard]
  {u : Test} {hot : Bool} {x : Hy Wave} {v : Hy Veil}
  (a : Active u hot x v) (L : [UIdx] → Set u.r.Label)

include a

lemma path_strip : Ev (Tpath (strip L (u.a x))) := a.path.mono (strip_path L)

omit [Kit] [Press] [Yard] a in
lemma supp_strip : Ev (PathSupp u.tc (0.002 * u.R) (strip L (u.a x))) :=
  (u.supp x).mono (strip_supp L)

lemma lp_strip : Ev (lpNorm (strip L (u.a x)) 2 volume ≤ √u.R * T u.R (u.a x)) := by
  filter_upwards [a.path_strip L, a.path, u.session.radius, supp_strip (x := x) L] with i b p hr hs
  rw [← Path.lp_slot b.continuous hs]
  exact local_sup hr.1.le (strip_sup _ (eval_le_T _ p))

lemma deriv_strip : lpNorm (_root_.deriv (strip L (u.a x))) 2 volume ≲[coarse] 1 :=
  Para.sway a.deriv (a.path.mono fun h => ⟨lpNorm_nonneg, strip_deriv _ h⟩)

variable [Sparse] [Timing] [GoodSpan]

lemma graph_strip : Tgraph u.R (strip L (u.a x)) ≲[coarse] 1 := by
  unfold Tgraph pathMass
  price [a.deriv_strip L, a.lp_strip L, a.norm, u.session.radius, u.coarse_R]

variable [ProbeAPI] [GalaxyAPI]

lemma test {w : Hy Veil} (hw : Veil.Basic w)
    {f : [UIdx] → ℝ → u.r.Fiber} (hf : Ev (Tpath f)) :
    readout w (strip L (u.a x)) f ≲[faint]
      error hot * T u.R f + localLp u.tc u.R (strip L f) +
        |fee u.tc u.R (v.mismatch w u.r) (atTime x) (strip L f)| := by
  obtain ⟨g, hg, bg, err⟩ := a.drive
  let D : Hy ℝ := Xdual opPath (opPath x + v.op x - g)
  have e : Ev (0 ≤ D ∧ D ≤ error hot) :=
    err.mono fun h => ⟨XdualR_nonneg .., h.2⟩
  have b : readout w (u.a x) (strip L f) ≲[faint]
      T u.R (strip L f) * D + localLp u.tc u.R (strip L f) * wnorm 1 g +
        fee u.tc u.R (v.mismatch w u.r) (atTime x) (strip L f) :=
    ProbeAPI.test (scale u.session) u.cut a.basic hw a.regular hg (hf.mono (strip_path L))
  have id : Ev (readout w (strip L (u.a x)) f = readout w (u.a x) (strip L f)) :=
    a.path.mono fun h => shift_labels L w h _
  have m : Ev (T u.R (strip L f) ≤ T u.R f) := hf.mono fun h => strip_T L h _
  price [id, b, m, bg, e]

lemma phase (g : Gentle u v) :
    PhaseInput v u.r u.R u.tc (error hot) (load ^ 2) (strip L (u.a x)) := by
  refine ⟨a.path_strip L, supp_strip L, a.graph_strip L,
    .of_forall ⟨Meter.error_nonneg _, sq_nonneg _⟩, fun f hf => ?_⟩
  apply (a.test L a.basic hf).trans
  have m : Ev (localLp u.tc u.R (strip L f) ≤ lpNorm f 2 volume) :=
    hf.mono fun h => (local_le (strip_path L h).memLp).trans
      (Tcook.lp_mono h.memLp (fun _ => keep_norm ..))
  have b : Ev (|fee u.tc u.R (v.mismatch v u.r) (atTime x) (strip L f)| ≤
      localLp u.tc u.R (strip L f) * (√u.R * (load / u.R * load + load / u.R))) := by
    filter_upwards [a.energy, g.freeze, hf, u.session.radius] with i b h p r
    exact fee_fixed r.1.le b (div_nonneg (b 0).nonneg r.1.le) h (strip_path L p).memLp
  price [b, m, u.session.radius]

variable [PressAPI] [RakeBasic]

lemma soft {f : [UIdx] → ℝ → u.r.Fiber} (hf : Ev (Tpath f))
    {B : Hy ℝ} (hb : Ev (∀ t, ‖f t‖ ≤ B)) :
    readout [] (strip L (u.a x)) f ≲[faint] error hot * T u.R f + N ^ (0.03 : ℝ) * B := by
  have hw : Veil.Basic [] := ⟨.const _, Veil.Every.nil _⟩
  apply (a.test L hw hf).trans
  have m : Ev (localLp u.tc u.R (strip L f) ≤ √u.R * B) := by
    filter_upwards [hb, u.session.radius] with i h r
    exact local_sup r.1.le (strip_sup L h)
  have b : Ev (|fee u.tc u.R (v.mismatch [] u.r) (atTime x) (strip L f)| ≤
      B * (N ^ (0.02 : ℝ) * load + u.R * (load / u.R))) := by
    filter_upwards [a.energy, fallback u a.basic, hb, u.session.radius] with i b h p r
    exact fee_charge r.1.le b h (strip_sup L p)
  have n : Ev (0 ≤ B) := hb.mono fun h => (norm_nonneg _).trans (h 0)
  price [b, m, n, u.session.radius]

lemma rough (e : hot = true) (g : Ev (¬ Safe u.s)) :
    T u.R (strip u.rel (u.a x)) ≲[faint] N ^ (-0.01 : ℝ) := by
  subst hot
  have s : Ev (PathSupp u.tc u.R (strip u.rel (u.a x))) := by
    filter_upwards [supp_strip (x := x) u.rel, u.session.radius] with i h r
    exact h.mono (mul_le_of_le_one_left r.1.le (by norm_num))
  have b : Ev (∀ t, ‖strip u.rel (u.a x) t‖ ≤ 1 / shard true ^ 10) :=
    (a.relevant.and g).mono fun h => h.1 h.2
  apply (ProbeAPI.soft_bound u.session.radius (a.path_strip _) s (a.deriv_strip _) b
    (.of_forall ⟨Meter.error_nonneg _, Real.rpow_nonneg N_pos.le _⟩)
    (fun _ hf _ hb => a.soft _ hf hb) 1).trans
  simp only [shard, error, ↓reduceIte]
  price []

end Active

/-! ## Conclusions at one session -/

lemma der_est {r : Rake} {v : Veil} {b : ℝ → r.Fiber} {c R B : ℝ}
    (hb : Tpath b) (hs : PathSupp c R b)
    (hc : Continuous (v.rate r)) (hn : 0 ≤ B)
    (hr : ∀ t, |t - c| ≤ R → ∀ j, ‖v.rate r t j‖ ≤ B) :
    lpNorm (deriv b) 2 volume ≤ lpNorm (v.equation r b) 2 volume + B * lpNorm b 2 volume := by
  have mem : MemLp (v.equation r b) 2 volume :=
    (Path.equation_cont hc hb).memLp_of_hasCompactSupport (Path.equation_supp v hs).compact
  rw [← one_mul (lpNorm (v.equation r b) 2 volume)]
  apply Tcook.lp_mono_mul₂ zero_le_one hn mem hb.memLp
  intro t
  rw [one_mul, ← Path.norm_labels r.norm_iSign,
    show r.iSign • deriv b t = v.equation r b t - v.rate r t • b t by
      rw [Veil.equation, add_sub_cancel_right]]
  refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
  by_cases h : b t = 0
  · rw [h, smul_zero, norm_zero, mul_zero]
  exact Tcook.label_smul_norm hn (hr t (hs t h)) _

lemma nested {r : Rake} {l L : Set r.Label} (h : l ⊆ L) (a : ℝ → r.Fiber) :
    strip l (strip L a) = strip l a := by
  funext t
  rw [strip, strip, strip, keep_eq, keep_eq, keep_eq]
  ext j
  by_cases e : j ∈ l
  · simp [e, h e]
  · simp [e]

variable [Request] [Design] [Scene]

lemma error_save [Sparse] (b : Bool) : Ev (error b ≤ N ^ (-10 * cross₁)) := by
  cases b <;> simp only [error, Bool.false_eq_true, ↓reduceIte] <;> price []

variable [Pace] [Span] [RakeData]

structure Outcome (u : Test) (x : Hy Wave) : Prop where
  path : Ev (Tpath (u.a x))
  cross : T u.R (strip u.cross (u.a x)) ≲[faint] N ^ (-u.δ / 10 ^ 5)
  driver : ∃ b : [UIdx] → ℝ → u.r.Fiber, Ev (Tpath b) ∧
      (T u.R (strip u.rel (u.a x) - b) ≲[faint] N ^ (-cross₁ / 10 ^ 5)) ∧
      (√u.R * lpNorm (deriv b) 2 volume ≲[faint] (u.p * u.R) ^ (0.05 : ℝ))

variable [Sparse] {u : Test} {x : Hy Wave}

lemma tiny (h : Ev (Tpath (u.a x)))
    (b : T u.R (strip u.rel (u.a x)) ≲[faint] N ^ (-0.01 : ℝ)) :
    Outcome u x := by
  refine ⟨h, ?_, 0, .of_forall Tpath.zero, ?_, ?_⟩
  · have e : Ev (T u.R (strip u.cross (u.a x)) ≤ T u.R (strip u.rel (u.a x))) := by
      filter_upwards [h] with i h
      rw [← nested (show u.cross ⊆ u.rel from Set.inter_subset_left)]
      exact strip_T _ (strip_path _ h) _
    rcases u.aperture with d|d <;> rw [d] <;> price [e, b]
  · simp only [sub_zero]
    price [b]
  · simp
    price []

lemma idle (z : Ev (u.a x = 0)) : Outcome u x := by
  apply tiny (z.mono fun e => by rw [e]; exact Tpath.zero)
  have h : Ev (T u.R (strip u.rel (u.a x)) = 0) := by
    filter_upwards [z] with i e
    rw [e, show strip u.rel 0 = 0 from funext fun _ => map_zero _, T_zero]
  price [h]

section

variable [Timing] [GoodSpan] [Kit] [Press] [Yard] [GalaxyAPI] [ProbeAPI] [VeilPathAPI]
  {hot : Bool} {v : Hy Veil}
  (a : Active u hot x v)

include a

lemma gentle_crossings (g : Gentle u v) :
    T u.R (strip u.cross (u.a x)) ≲[faint] N ^ (-u.δ / 10 ^ 5) := by
  have y := a.phase u.cross g
  have b : Ev (lpNorm (strip u.cross (u.a x)) 2 volume ≤ √u.R * N ^ (-u.δ / 4000)) := by
    filter_upwards [y.path, y.supp, a.crossing, u.session.radius] with i p s h r
    rw [← Path.lp_slot p.continuous s]
    exact local_sup r.1.le h
  apply (VeilPathAPI.phase_bound (scale u.session) a.basic a.scalar (by price [])
    a.light y 1).trans
  rcases u.aperture with d|d <;> rw [d] at b ⊢ <;>
    price [b, error_save hot, u.session.radius]

variable [RakeBasic]

lemma gentle_outcome (g : Gentle u v) : Outcome u x := by
  have s := scale u.session
  have ht : Ev (N ^ (-cross₁) ∈ Set.Ioc (0 : ℝ) 0.01) :=
    ev_and.mpr ⟨by price [], by price []⟩
  obtain ⟨b, z⟩ := VeilPathAPI.phase_approx s a.basic a.scalar (by price [])
    a.light (a.phase u.rel g) ht
  refine ⟨a.path, gentle_crossings a g, b, z.path, ?_, ?_⟩
  · exact (z.error 1).trans (by price [error_save hot])
  have d : Ev (lpNorm (deriv b) 2 volume ≤ lpNorm (v.equation u.r b) 2 volume +
      (u.p * u.R) ^ (0.02 : ℝ) / u.R * lpNorm b 2 volume) := by
    have c := Path.cont_rate (RakeBasic.structured s u.tc) a.basic
    filter_upwards [z.path, z.supp, c, g.rate, s.p_pos, u.session.radius] with i p t c g hp hr
    exact der_est p t c
      (div_nonneg (Real.rpow_nonneg (mul_nonneg hp.le hr.1.le) _) hr.1.le) g
  price [d, z.norm, a.lp_strip u.rel, a.norm, z.residual, error_save hot,
    u.session.radius, u.session.p_low, s.p_pos]

lemma outcome [PressAPI] [PocketAPI] : Outcome u x := by
  cases hot
  · exact gentle_outcome a (gentle_nil (a.medium rfl))
  by_cases h : Ev (Safe u.s)
  · exact gentle_outcome a (gentle_safe h a.strong a.basic a.placed)
  exact tiny a.path (a.rough rfl (ev_not.mpr h))

end

/-! ## Combining -/

section

omit [Request] [Design] [Scene] [Pace] [Span] [RakeData] [Sparse] in
lemma sum_packet [Period] (s : LocalScale) (r : Rake) (x y : Wave)
    (c : ℝ) (L : Set r.Label) :
    s.packet r (c • (x + y)) L = c • (s.packet r x L + s.packet r y L) := by
  rw [LocalScale.packet_eq, LocalScale.packet_eq, LocalScale.packet_eq,
    ← Complex.coe_smul c (x + y), map_smul, Complex.coe_smul, map_add]
  funext t
  rw [Pi.smul_apply', Pi.smul_apply, Pi.add_apply, smul_comm _ c, map_smul,
    smul_add, map_add]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ → E}
omit [Request] [Design] [Scene] [Pace] [Span] [RakeData] [Sparse]

lemma sum_T (ha : Tpath a) (hb : Tpath b) (c R : ℝ) :
    T R (c • (a + b)) ≤ |c| * (T R a + T R b) := by
  rw [T_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (T_add_le R ha hb) (abs_nonneg _)

lemma sum_der (ha : Tpath a) (hb : Tpath b) (c : ℝ) :
    lpNorm (deriv (c • (a + b))) 2 volume ≤
      |c| * (lpNorm (deriv a) 2 volume + lpNorm (deriv b) 2 volume) := by
  rw [show deriv (c • (a + b)) = c • deriv (a + b) from
    funext fun t => deriv_const_smul c ((ha.add hb).differentiable t)]
  rw [lpNorm_const_smul, show deriv (a + b) = deriv a + deriv b from
    funext fun t => deriv_add (ha.differentiable t) (hb.differentiable t)]
  exact mul_le_mul_of_nonneg_left (lpNorm_add_le ha.memLp_deriv (by norm_num)) (abs_nonneg _)

end

structure Pass (u : Test) (z : Hy Wave) : Prop where
  cross : T u.R (u.s.packet u.r z u.cross) ≲[faint] N ^ (-u.δ / 10 ^ 8)
  driver : ∃ b : [UIdx] → ℝ → u.r.Fiber, Ev (Tpath b) ∧
      (T u.R (u.s.packet u.r z u.rel - b) ≲[faint] N ^ (-cross₁ / 10 ^ 8)) ∧
      (√u.R * lpNorm (deriv b) 2 volume ≲[faint] (u.p * u.R) ^ (0.1 : ℝ))

lemma combine {y z : Hy Wave} (p : Outcome u x) (q : Outcome u y)
    {w : Hy ℝ} (b : w ≲[faint] N ^ (10 ^ 6 * Years.eta))
    (h : Ev (∀ L, u.s.packet u.r z L = w • (strip L (u.a x) + strip L (u.a y)))) :
    Pass u z := by
  constructor
  · have s : Ev (T u.R (u.s.packet u.r z u.cross) ≤
        |w| * (T u.R (strip u.cross (u.a x)) + T u.R (strip u.cross (u.a y)))) := by
      filter_upwards [h, p.path, q.path] with i h hp hq
      rw [h]
      exact sum_T (strip_path _ hp) (strip_path _ hq) _ _
    have small : Ev (N ^ (10 ^ 6 * Years.eta) * N ^ (-u.δ / 10 ^ 5) ≤ N ^ (-u.δ / 10 ^ 8)) := by
      rcases u.aperture with d|d <;> rw [d] <;> price []
    price [p.cross, q.cross, s, small, b]
  · obtain ⟨j, pj, ej, dj⟩ := p.driver
    obtain ⟨k, pk, ek, dk⟩ := q.driver
    refine ⟨w • (j + k), (pj.and pk).mono (fun h => (h.1.add h.2).const_smul _), ?_, ?_⟩
    · have s : Ev (T u.R (u.s.packet u.r z u.rel - w • (j + k)) ≤
          |w| * (T u.R (strip u.rel (u.a x) - j) + T u.R (strip u.rel (u.a y) - k))) := by
        filter_upwards [h, p.path, q.path, pj, pk] with i h hp hq hj hk
        rw [h, ← smul_sub, add_sub_add_comm]
        exact sum_T ((strip_path _ hp).sub hj) ((strip_path _ hq).sub hk) _ _
      price [ej, ek, s, b]
    · have s : Ev (lpNorm (deriv (w • (j + k))) 2 volume ≤
          |w| * (lpNorm (deriv j) 2 volume + lpNorm (deriv k) 2 volume)) :=
        (pj.and pk).mono (fun h => sum_der h.1 h.2 _)
      price [dj, dk, s, b, u.session.radius, u.session.p_low]

omit [Sparse] [RakeData] in
lemma still {i : HPane} {s : Hy LocalScale} (h : Visit i s) :
    Ev (s.Speed (fun _ => s.c.2) cross₁) := by
  filter_upwards [h.radius] with i r t _ u _
  rw [sub_self, rad_zero]
  exact add_nonneg (mul_nonneg (by split <;> norm_num) (abs_nonneg _))
    (mul_nonneg r.1.le (Real.rpow_nonneg N_pos.le _))

variable [Kit] [Yard] [Lamp] [Press] [Cups] [Timing]
  [LampSimple] [BaseAPI] [TimeAPI] [GalaxyAPI] [FlameAPI] [FlamePlusAPI]
  [YardOK] [YardOptics] [Ray.FlowTheory] [PaceOK] [CupsAPI]
  [RakeBasic] [RakeDynamics] [Optic.Geometry] [Optic.Incidence] [FreezeAPI]
  [SnapAPI] [KernelAPI] [GraphAPI] [RakeTransfer]
  [ProbeAPI] [VeilPathAPI] [PressAPI] [PocketAPI]

lemma pass (u : Test) {v : Hy Veil} {φ : Hy (Bool → ℝ → SField WaveIx)}
    (h : Blaze v φ) {c : Hy ℝ} (b : c * m ≲[faint] N ^ (10 ^ 6 * Years.eta)) :
    Pass u (c • Wide u.i (glow v φ)) := by
  have : GoodSpan := Para.good (h true).full
  have a (d) : Outcome u (output d v (φ d)) := by
    rcases active u (h d) with e | ⟨_, e⟩
    · exact idle e
    · exact outcome e
  have f (d) : Ev (FinSupp (output d v (φ d))) := output_finite
  refine combine (a true) (a false) b ?_
  filter_upwards [f true, f false] with i h k L
  rw [glow, MatOp.ap_smul, MatOp.ap_add, ← mul_smul, sum_packet,
    streak_packet _ _ _ h, streak_packet _ _ _ k]
  rfl

omit [Span] in
theorem dispersalAPI : DispersalAPI := by
  constructor
  intro span v φ h i c b
  constructor
  · intro s p g q δ d k
    exact (pass ⟨i, s, p, g, q, δ, d, k⟩ h b).cross
  · intro s p g _
    exact (pass ⟨i, s, p, g, _, cross₁, .inl rfl, still g.toVisit⟩ h b).driver

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Dispersion.dispersalAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Dispersion
