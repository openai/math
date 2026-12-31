module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Register
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Through
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldGeom

/-!
# Depth geometry and planning (EBad.3)

Common drum and clock geometry for deep and mild; finer planning of the
erasures that take deep sources to mild.

* `Plan`: help for an erasure from a chip at p, scale q. On the
  chip (`pad p q`), inside the notched wedge we must be in the
  quiet zone `Z r`. Outside the notched wedge we're in a narrow
  region of operator agreement which passes into mild by time T.
* `choices`: for any nonquiet deep p, can do this for some q in
  a finite menu. Use its radial depth (`rad`: ρ in drum
  coordinates after applying chart inverse); schedule notch to
  sweep through exactly this depth at p, and use a chip just
  slightly smaller (q selected by `grid`). The chip then stays
  close to `Z r` in tandem with its scale, a fact which will
  facilitate estimates of localized coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price VDom

open Set
open Wedge
open Ep (K)

variable [Epoch]

abbrev W [Cur] := Ep.wedge 50
abbrev D [Cur] := Ep.play Ep.chart 50
abbrev Z [Cur] (r : ℝ) := quietZone Ep.chart r

/-- Allowed mismatch between chip exponent and true depth exponent. -/
@[price_unfold] def step := Ep.a ^ 2

/-- Factor of the error used in the deep operator. -/
def mask [Cur] (r : ℝ) :=
  fog (Z r) (K.val ^ (-(transition / 2)))

section

variable [Cur]

abbrev pose (t : ℝ) := (Ep.uframe t).1
abbrev dpth := depth D.b
abbrev dent (τ : ℝ) := D.morph Drum.notch τ

/-- Wedge with moving notch (part that *remains*). The missing part
travels toward larger depths ρ on the times of interest, while notch
depth `dpth τ t` is still small. -/
def notch (τ : ℝ) := Ep.chart '' dent τ

/-- The local drum geometry. We specialize to level 50. -/
abbrev Scene := Ep.WedgesAt

namespace Scene

variable {C : ℝ} (g : Scene C)
include g

lemma play50 : Ep.WellPlayed C pose 50 D :=
  g.play g.near _ (Ep.levN 50)

lemma fit : Ep.FitsRim C pose := g.fits g.near

lemma sound : D.Sound := g.play50.sturdy.toSound

lemma wedge (p : X 4) : p ∈ W ↔ Ep.chartInv p ∈ D.wedge :=
  (g.level _ (Ep.levN 50)).wedge_mem p

lemma mem (s : Set (X 4)) (p : X 4) :
    p ∈ Ep.chart '' s ↔ Ep.chartInv p ∈ s := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [g.left]
  · exact fun h => ⟨_, h, g.right p⟩

lemma image : W = Ep.chart '' D.wedge :=
  Set.ext fun p => (g.wedge p).trans (g.mem _ p).symm

lemma dent_sub (τ : ℝ) : dent τ ⊆ D.wedge :=
  g.sound.morph_subset_wedge Drum.dip_notch τ

lemma notch_sub (τ : ℝ) : notch τ ⊆ W := by
  rw [g.image]
  exact image_mono (g.dent_sub τ)

end Scene
end

/-! ## Plan for a deep solve -/

/-- Clock increment; notch depth ×1.1. -/
def tick := Real.log 1.1 / Ep.κ

lemma transition_pos : 0 < transition := mul_pos Ep.a_pos (Epoch.big_pos _)

lemma tick_pos : 0 < tick := div_pos (Real.log_pos (by norm_num)) Ep.κ_pos

section
variable [Cur]

/-- Transition depth. -/
abbrev cutoff := K.val ^ (-transition)
abbrev pad (p : X 4) (q : ℝ) := Metric.closedBall p (2 * K.val ^ (-q))

/-- Plan for erasing residual forcing concentrated at `p` at
scale `K^(-q)`. Until time `T`, notch barriers are active and
localize the solve to a narrow region of operator agreement.
One tick before time `T` this region has become mild. -/
structure Plan (r : ℝ) (p : X 4) (q ν τ T : ℝ) : Prop where
  room : p 0 + 2 * tick < T
  short : T ≤ p 0 + (3 * Ep.p / Ep.κ) * Real.log K.val
  depth : ∀ t ≤ T, dpth τ t ≤ D.tail
  outside : ∀ y ∈ W \ notch τ, y 0 ≤ T →
    dist y (Ep.poleAxis (y 0)) ≤ K.val ^ (-ν) ∧
    mask r y = 1 ∧ (T - tick ≤ y 0 → mild y)
  inside : ∀ y ∈ pad p q, |y 0 - p 0| ≤ tick ∧
    (y ∈ notch τ → y ∈ Z r)

end

/-- Suitable scale for the deep erasure. -/
structure Choice (r : ℋ ℝ) (p : ℋ (X 4)) (q : ℝ) : Prop where
  range : q ∈ Icc (transition / 2) (3 * Ep.p)
  plan : ∃ ν : ℝ, 0 < ν ∧ ∃ τ T : ℋ ℝ, Ev (Plan r p q ν τ T)
  near (y : ℋ (X 4)) : Ev (y ∈ pad p q) →
    ∃ z : ℋ (X 4), Ev (z ∈ Z r) ∧ K.Bd (-(q - step)) (y - z)

omit [Epoch] in
lemma pad_bd {p y : ℋ (X 4)} {q : ℝ} (hy : Ev (y ∈ pad p q)) :
    K.Bd (-q) (y-p) := by
  change Ev (dist y p ≤ 2 * K.val ^ (-q)) at hy
  vdom [hy]

/-! ## Depth geometry -/

section
variable [Cur]

abbrev rel (p : X 4) := D.rel (Ep.chartInv p)
abbrev rad (p : X 4) := D.ρ (Ep.chartInv p)

namespace Scene

variable {C : ℝ} (g : Scene C)
include g

lemma quiet_iff {p : X 4} {r : ℝ} (hp : p ∈ W) :
    p ∈ Z r ↔ ‖rel p‖ ≤ r ∧
    (D.v (Ep.chartInv p) ≤ D.lo (D.θ (Ep.chartInv p)) ∨
      rad p ≤ K.val ^ (-1.8 * Ep.p)) := by
  refine (g.mem _ p).trans ?_
  exact and_iff_right ((g.wedge p).mp hp)

lemma dist_axis (p : X 4) : dist p (Ep.poleAxis (p 0)) ≤ C * ‖rel p‖ := by
  have e : Ep.chartInv p - D.axis (p 0) = X.cons 0 (rel p) :=
    X.ext_tail (sub_self _) (by rw [X.tail_sub, Drum.axis, X.tail_cons, X.tail_cons]; rfl)
  have h : dist (Ep.chart (Ep.chartInv p)) (Ep.poleAxis (p 0)) ≤
      C * dist (Ep.chartInv p) (D.axis (p 0)) := g.fit.lip ..
  rwa [g.right, dist_eq_norm (Ep.chartInv p), e, X.norm_cons, norm_zero,
    max_eq_right (norm_nonneg _)] at h

lemma lower {x : X 4} {a : ℝ} (hx : x ∈ D.band a) :
    ∃ y ∈ D.band a, D.v y = D.lo (D.θ y) ∧
      dist x y ≤ (D.upper - D.lower) * D.ρ x := by
  let y := D.pt (x 0) (D.lo (D.θ x)) (D.θ x)
  have band : y ∈ D.band a := by
    simp only [Drum.band, y, mem_ofPred_eq, Drum.ρ_pt, Drum.v_pt, Drum.θ_pt]
    exact ⟨hx.1, le_rfl, g.sound.lo_le_hi _⟩
  refine ⟨y, band, by simp only [y, Drum.θ_pt, Drum.v_pt], ?_⟩
  rw [dist_eq_norm]
  conv_lhs => arg 1; lhs; rw [← D.pt_proj x]
  rw [Drum.pt, show y = X.cons _ _ from rfl,
    ← X.cons_sub, sub_self, add_sub_add_left_eq_sub, ← X.cons_sub,
    sub_self, X.norm_cons, norm_zero, max_eq_right (norm_nonneg _),
    X.norm_cons, norm_zero, max_eq_left (norm_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2.1)]
  calc
    _ ≤ D.hi (D.θ x) - D.lo (D.θ x) := sub_le_sub hx.2.2 le_rfl
    _ = _ := by unfold Drum.hi Drum.lo Wedge.barrier Drum.ρ; ring

lemma lip_rel (p q : X 4) : ‖rel p - rel q‖ ≤ C * dist p q := by
  rw [rel, rel, Drum.rel, Drum.rel, sub_sub_sub_cancel_right, ← X.tail_sub]
  exact (X.norm_tail_le _).trans (by rw [← dist_eq_norm]; exact g.fit.inv_lip ..)

end Scene
end

/-- Wedge geometry and scenes with fixed constant. -/
structure Stage (C : ℝ) : Prop where
  geo : Ep.Wedges
  scene : Ev (Scene C)

lemma stage (geo : Ep.Wedges) : ∃ C : ℝ, Stage C := by
  obtain ⟨C, cg⟩ := geo.geom
  exact ⟨C, geo, cg⟩

namespace Stage

variable {C : ℝ} (g : Stage C)
include g

lemma pos : 0 < C := by
  obtain ⟨_, h⟩ := g.scene.exists
  exact one_pos.trans_le h.one_le

lemma patch : Room D.patch := ⟨g.geo.patchPos, g.geo.patchMag.lo⟩
lemma tail : Room D.tail := ⟨g.geo.tailPos, g.geo.tailMag.lo⟩

lemma width : K.Bd 0 (D.upper - D.lower) := by
  change K.Bd 0 (0.01 * 50 * Ep.rimWidth - -0.05 * Ep.rimWidth)
  dominance only [g.geo.widthMag]

lemma weights : Weights Ep.rates := by
  obtain ⟨_, h⟩ := g.scene.exists
  exact h.sound.weights

lemma halo (p : ℋ (X 4)) : ¬ Ep.AxisClear p ↔ Tiny (rel p) :=
  (not_congr ((g.geo.off_iff p (Ep.levEv 55)).symm.trans (g.geo.off_actual p))).trans Tiny.iff.symm

variable {p y : ℋ (X 4)} {b : ℝ}

lemma rel_bd (d : K.Bd b (y - p)) : K.Bd b (rel y - rel p) := by
  have bound : Ev (‖rel y - rel p‖ ≤ C * ‖y - p‖) := by
    evt [g.scene] with h
    rw [← dist_eq_norm y]; exact h.lip_rel y p
  dominance only [g.pos, bound, d]

lemma rel_tiny (t : Tiny (rel p)) (d : Tiny (y - p)) : Tiny (rel y) := by
  obtain ⟨_, lt, bd⟩ := d
  exact ((Tiny.of_bd (g.rel_bd bd) lt).add t).congr (Ev.all (sub_add_cancel ..))

private lemma rho_bd {x y : ℋ (X 3)}
    (tx : Tiny x) (ty : Tiny y) (d : K.Bd b (x - y)) :
    K.Bd b (rho Ep.rates (X.tail x) - rho Ep.rates (X.tail y)) :=
  d.post_cv (f := fun x => rho Ep.rates (X.tail x))
    (g.weights.rho_reg.comp X.contDiff_tail).contDiffAt tx.cv ty.cv

lemma rad_bd (ty : Tiny (rel y)) (tp : Tiny (rel p)) (d : K.Bd b (y - p)) :
    K.Bd b (rad y - rad p) :=
  g.rho_bd ty tp (g.rel_bd d)

-- Near axis, rel small entails rad small to the same power.

lemma rad_size (d : K.Bd b (rel p)) (lt : b < 0) : K.Bd b (rad p) := by
  simpa only [X.tail_zero, rho_zero, sub_zero] using!
    g.rho_bd (Tiny.of_bd d lt) Tiny.zero (b := b) (by simpa only [sub_zero])

lemma rad_tiny (t : Tiny (rel p)) : Tiny (rad p) := by
  obtain ⟨_, lt, bd⟩ := t
  exact Tiny.of_bd (g.rad_size bd lt) lt

omit g in
private def minα := min (αs Ep.rates 0) (αs Ep.rates 1)

private lemma minα_pos : 0 < minα :=
  lt_min (g.weights 0).1 (g.weights 1).1

private lemma minα_lt : minα < 1 :=
  (min_le_left ..).trans_lt ((g.weights 0).2.trans (by norm_num))

/-- Positive power of depth controls transverse distance in a band. -/
private lemma narrow {x : ℋ (X 4)} {a : ℋ ℝ} (band : Ev (x ∈ D.band a))
    (lt : b < 0) (bd : K.Bd b a) :
    K.Bd (b * minα) (D.rel x) := by
  have nn : Ev (0 ≤ a) := by
    evt [band, g.scene] with b h
    exact (h.sound.ρ_nonneg x).trans b.1
  have one : Ev (a ≤ 1) := by dominance only [bd, lt]
  have bound : Ev (‖D.rel x‖ ≤ max ((D.upper - D.lower + 2) * a) (a ^ minα)) := by
    evt [g.scene, band, one] with h band one
    rw [D.norm_rel]
    apply max_le_max (h.sound.band_subset_cove one band).2
    have n := h.sound.ρ_nonneg x
    refine (norm_le_len _).trans ((g.weights.rho_compare (D.θ x)).2.trans ?_)
    apply le_trans _ (Real.rpow_le_rpow n band.1 g.minα_pos.le)
    have small {y : ℝ} := Real.rpow_le_rpow_of_exponent_ge' (y := y) n (band.1.trans one)
      g.minα_pos.le
    exact max_le (small (min_le_left ..)) (small (min_le_right ..))
  dominance only [bound, nn, bd, lt, g.width, g.minα_pos, g.minα_lt]

/-- In a tail band: near quiet zone at the cost of the depth exponent,
by returning to the lower barrier (`Scene.lower`). -/
private lemma near_band {a r : ℋ ℝ} (room : Room r)
    (band : Ev (Ep.chartInv p ∈ D.band a)) (lt : b < 0) (bd : K.Bd b a) :
    ∃ z : ℋ (X 4), Ev (z ∈ Z r) ∧ K.Bd b (p-z) := by
  have choose : Ev (∃ x ∈ D.band a, D.v x = D.lo (D.θ x) ∧
      ‖p - Ep.chart x‖ ≤ C * ((D.upper - D.lower) * a)) := by
    evt [band, g.scene] with hp h
    obtain ⟨x, hx, lo, d⟩ := h.lower hp
    refine ⟨x, hx, lo, ?_⟩
    rw [← dist_eq_norm]
    calc
      _ ≤ C * dist (Ep.chartInv p) x := by
        conv_lhs => rw [← h.right p]
        exact h.fit.lip ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (d.trans
        (mul_le_mul_of_nonneg_left hp.1 h.sound.width_pos.le)) g.pos.le
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp choose
  obtain ⟨band_x, hx'⟩ := Ev.and_iff.mp hx
  obtain ⟨lo, d⟩ := Ev.and_iff.mp hx'
  refine ⟨Ep.chart x, ?_, by dominance only [d, bd, g.width]⟩
  have t := Tiny.of_bd (g.narrow band_x lt bd) (mul_neg_of_neg_of_pos lt g.minα_pos)
  evt [t.lt room, (Tiny.of_bd bd lt).lt g.tail, band_x, lo, g.scene] with t small band lo h
  have atail : a ≤ 20 * D.tail := by price only [small]
  exact ⟨x, ⟨h.sound.band_subset_wedge atail band, t.le, .inl lo.le⟩, rfl⟩

/-- Narrow-band power for the thin bootstrap. -/
private def slim := transition * minα / 2

private lemma slim_pos : 0 < slim := by
  unfold slim
  exact half_pos (mul_pos transition_pos g.minα_pos)

/-- On all bands up to transition: operator agreement and narrow support. -/
private lemma narrow_mask {r : ℋ ℝ} (room : Room r) :
    Ev (∀ p, Ep.chartInv p ∈ D.band (800*cutoff) →
      dist p (Ep.poleAxis (p 0)) ≤ K.val ^ (-slim) ∧ mask r p = 1) := by
  refine Ev.forall_imp.mpr fun p band => ?_
  have bd : K.Bd (-transition) (800 * cutoff) := by unfold cutoff; dominance only
  have neg : -transition < 0 := neg_neg_of_pos transition_pos
  obtain ⟨z, quiet, d⟩ := g.near_band room band neg bd
  have slim_d : Ev (C * ‖rel p‖ ≤ K.val ^ (-slim)) := by
    unfold slim
    have narrow : K.Bd (-transition * minα) (rel p) := g.narrow band neg bd
    dominance only [narrow, neg, g.minα_pos]
  have near : Ev (‖p - z‖ ≤ K.val ^ (-(transition / 2))) := by dominance only [d, neg]
  evt [g.scene, slim_d, near, quiet] with h sd near quiet
  exact ⟨(h.dist_axis p).trans sd,
    fog_eq_one (Real.rpow_pos_of_pos K.pos _) quiet (by rwa [dist_eq_norm])⟩

end Stage

/-! ## Notch profile -/

namespace Scene
variable [Cur] {C : ℝ} (g : Scene C) {p : X 4} {τ : ℝ}
include g

lemma notch_iff (hp : p ∈ W) (sm : dpth τ (p 0) ≤ D.tail) :
    p ∈ notch τ ↔ (‖rel p‖ < D.patch →
      D.v (Ep.chartInv p) ≤ D.graph Drum.notch (dpth τ (p 0)) (D.θ (Ep.chartInv p))) := by
  unfold dpth
  rw [← g.sound.moving_eq sm]
  refine (g.mem (dent τ) p).trans ?_
  exact and_iff_right ((g.wedge p).mp hp).1

lemma low_of_notch (hp : p ∈ notch τ) (sm : dpth τ (p 0) ≤ D.tail)
    (patch : ‖rel p‖ < D.patch)
    (ratio : rad p / dpth τ (p 0) ∈ Icc (1/2) 2) :
    D.v (Ep.chartInv p) ≤ D.lo (D.θ (Ep.chartInv p)) := by
  have le := (g.notch_iff (g.notch_sub τ hp) sm).mp hp patch
  have e : Drum.notch (rho D.b (D.θ (Ep.chartInv p)) / dpth τ (p 0)) = 0 :=
    Drum.notch_zero ratio
  rw [Drum.graph, e, zero_mul, add_zero] at le
  exact le

lemma out_of_notch (hp : p ∈ W \ notch τ) (sm : dpth τ (p 0) ≤ D.tail) :
    Ep.chartInv p ∈ D.band (4 * dpth τ (p 0)) ∧
    (1/4) * dpth τ (p 0) ≤ rad p := by
  let θ := D.θ (Ep.chartInv p)
  obtain ⟨patch, no⟩ := Classical.not_imp.mp ((g.notch_iff hp.1 sm).not.mp hp.2)
  have hi := ((g.wedge p).mp hp.1).2 patch
  have lo := (g.sound.graph_mem Drum.dip_notch (dpth τ (p 0)) θ).1
  have ne : Drum.notch (rad p / dpth τ (p 0)) ≠ 1 := by
    intro e
    change Drum.notch (rho _ _ / _) = _ at e
    rw [Drum.graph, e, one_mul, add_sub_cancel] at no
    exact no hi
  have pos : 0 < dpth τ (p 0) := depth_pos ..
  have a := lt_of_not_ge (fun le => ne (Drum.notch_large le))
  have b := lt_of_not_ge (fun le => ne (Drum.notch_small le))
  exact ⟨⟨(div_le_iff₀ pos).mp a.le, lo.trans (lt_of_not_ge no).le, hi⟩,
    (le_div_iff₀ pos).mp b.le⟩

end Scene

/-! ## Deterministic planning step -/

section
variable [Cur]

lemma cutoff_pos : 0 < cutoff := Real.rpow_pos_of_pos K.pos _

section Speed

variable (speed : Ep.rates.κ = Ep.κ)
include speed

private lemma formula (τ t : ℝ) : dpth τ t = Real.exp (Ep.κ * (t - τ)) := by
  rw [← speed]; rfl

lemma mono (τ : ℝ) : StrictMono (dpth τ) := by
  intro s t h
  rw [formula speed, formula speed, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left (by price only [h]) Ep.κ_pos

lemma shift (τ t s : ℝ) :
    dpth τ (t+s) = dpth τ t * Real.exp (Ep.κ * s) := by
  rw [formula speed, formula speed, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

private lemma add_tick (τ t : ℝ) : dpth τ (t + tick) = dpth τ t * 1.1 := by
  rw [shift speed, tick, mul_div_cancel₀ _ Ep.κ_pos.ne', Real.exp_log (by norm_num)]

lemma clocks (t : ℝ) {d e : ℝ} (pos : 0 < d) (endPos : 0 < e) :
    ∃ τ T, dpth τ t = d ∧ dpth τ T = e := by
  let τ := t - Real.log d / Ep.κ
  refine ⟨τ, τ + Real.log e / Ep.κ, ?_, ?_⟩
  · rw [formula speed, show t - τ = _ from sub_sub_cancel _ _,
      mul_div_cancel₀ _ Ep.κ_pos.ne', Real.exp_log pos]
  · rw [formula speed, add_sub_cancel_left,
      mul_div_cancel₀ _ Ep.κ_pos.ne', Real.exp_log endPos]

/-- Paying for elapsed time by depth ratio. -/
lemma elapsed {τ t T b : ℝ} (start : K.val ^ (-b) ≤ dpth τ t) (finish : dpth τ T ≤ 1) :
    T ≤ t + (b / Ep.κ) * Real.log K.val := by
  apply (mono speed τ).le_iff_le.mp
  rw [shift speed, ← mul_assoc, mul_div_cancel₀ _ Ep.κ_pos.ne',
    mul_comm b, ← Real.rpow_def_of_pos K.pos]
  rw [Real.rpow_neg K.pos.le] at start
  exact finish.trans ((inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos K.pos _)).mp start)

end Speed

/-- Plan a deep solve entirely from depth inequalities. -/
private lemma schedule {r C q ν : ℝ} {p : X 4}
    (speed : Ep.rates.κ = Ep.κ) (g : Scene C)
    (lower : K.val ^ (-(3 * Ep.p)) ≤ rad p) (deep : rad p ≤ cutoff)
    (small : 200 * cutoff ≤ D.tail)
    (pad_ok : ∀ y ∈ pad p q,
      |y 0 - p 0| ≤ tick ∧ ‖rel y‖ < D.patch ∧ ‖rel y‖ ≤ r ∧
      |rad y - rad p| ≤ rad p / 10)
    (mask_ok : ∀ y, Ep.chartInv y ∈ D.band (800*cutoff) →
      dist y (Ep.poleAxis (y 0)) ≤ K.val ^ (-ν) ∧ mask r y = 1) :
    ∃ τ T, Plan r p q ν τ T := by
  have pos := (Real.rpow_pos_of_pos K.pos _).trans_le lower
  obtain ⟨τ, T, start, finish⟩ :=
    clocks speed (p 0) pos (mul_pos (by norm_num : (0:ℝ) < 200) cutoff_pos)
  have room : p 0 + 2*tick < T := by
    apply (mono speed τ).lt_iff_lt.mp
    rw [finish, two_mul, ← add_assoc, add_tick speed, add_tick speed, start]
    price only [pos, deep]
  have narrow (t : ℝ) (ht : t ≤ T) : dpth τ t ≤ 200 * cutoff :=
    finish ▸ (mono speed τ).monotone ht
  have sm (t : ℝ) (ht : t ≤ T) := (narrow t ht).trans small
  refine ⟨τ, T, room, ?_, sm, ?_, ?_⟩
  · exact elapsed speed (lower.trans start.ge) (finish.le.trans
      (small.trans (by price only [g.sound.tail_small])))
  · intro y hy t
    -- Outside notched domain: in a band, with ρ comparable to notch depth.
    obtain ⟨band, lo⟩ := g.out_of_notch hy (sm _ t)
    obtain ⟨near, eq⟩ := mask_ok y (D.band_mono (by price only [narrow _ t]) band)
    refine ⟨near, eq, fun late => ⟨band.2.1, ?_⟩⟩
    change cutoff ≤ rad y
    have h := (mono speed τ).monotone (sub_le_iff_le_add.mp late)
    rw [finish, add_tick speed] at h
    price only [h, lo, cutoff_pos]
  · intro y hy
    -- In the pad: these depths match much more precisely, so
    -- the notch reaches to the lower barrier.
    obtain ⟨time, patch, bound, d⟩ := pad_ok y hy
    refine ⟨time, fun ny =>
      (g.quiet_iff (g.notch_sub τ ny)).mpr ⟨bound, .inl ?_⟩⟩
    apply g.low_of_notch ny (sm _ (by price only [time, room])) patch
    have l := (mono speed τ).monotone (show p 0 ≤ y 0 + tick by price only [time])
    have u := (mono speed τ).monotone (show y 0 ≤ p 0 + tick by price only [time])
    rw [start, add_tick speed] at l
    rw [add_tick speed, start] at u
    have dp : 0 < dpth τ (y 0) := depth_pos ..
    exact ⟨(le_div_iff₀ dp).mpr (by price only [d, u]),
      (div_le_iff₀ dp).mpr (by price only [d, l])⟩

end

/-! ## Existence of deep plans -/

namespace Stage

variable {C : ℝ} {p : ℋ (X 4)} {r : ℋ ℝ} (g : Stage C)
include g

-- Chip stays around the same radial depth as p.

private lemma pad_ok {q b : ℝ} (room : Room r) (tp : Tiny (rel p))
    (mag : K.Mag b (rad p)) (pos : Ev (0 < rad p)) (lt : b < 0) (gap : -q < b) :
    Ev (∀ y ∈ pad p q,
      |y 0 - p 0| ≤ tick ∧ ‖rel y‖ < D.patch ∧ ‖rel y‖ ≤ r ∧
      |rad y - rad p| ≤ rad p / 10) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  have bd := pad_bd hy
  have ty := Tiny.of_bd bd (gap.trans lt)
  have rel_y := g.rel_tiny tp ty
  have d : Ev (|rad y - rad p| ≤ rad p / 10) := by
    dominance only [mag, pos, gap, g.rad_bd rel_y tp bd]
  evt [ty.lt (.const tick_pos), rel_y.lt g.patch, rel_y.lt room, d] with t patch le d
  exact ⟨(norm_le_pi_norm (y-p) 0).trans t.le, patch, le.le, d⟩

private lemma band_of_deep (room : Room r) (tp : Tiny (rel p)) (hp : deep p)
    (no : Ev (p ∉ Z r)) :
    Ev (K.val ^ (-1.8 * Ep.p) < rad p ∧ rad p ≤ cutoff ∧
      Ep.chartInv p ∈ D.band (rad p)) := by
  evt [tp.lt g.patch, tp.lt room, hp.1.1, hp.2, no, g.scene] with patch rp pw pm no h
  have hi := ((h.wedge p).mp pw).2 patch
  rw [h.quiet_iff pw, and_iff_right rp.le, not_or] at no
  have lo := (lt_of_not_ge no.1).le
  exact ⟨lt_of_not_ge no.2, le_of_not_ge (fun d => pm ⟨lo, d⟩), le_rfl, lo, hi⟩

end Stage

variable [Ladder]

private lemma grid :
    ∃ qs : Finset ℝ, (∀ q ∈ qs, q ∈ Icc 0 (3*Ep.p)) ∧
      ∀ b ∈ Icc (-1.8*Ep.p) (-transition), ∃ q ∈ qs, -q < b ∧ b < -(q - step) := by
  have cover : Icc (-1.8*Ep.p) (-transition) ⊆
      ⋃ q ∈ Icc 0 (3 * Ep.p), Ioo (-q) (-(q - step)) := by
    rintro b ⟨lo, hi⟩
    refine mem_iUnion₂.mpr ⟨-b + step/2, ?_, ?_⟩ <;> price only [lo, hi]
  obtain ⟨_, sub, fin, cover⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun _ _ => isOpen_Ioo) cover
  refine ⟨fin.toFinset, fun _ h => sub (fin.mem_toFinset.mp h), fun _ hb => ?_⟩
  obtain ⟨q, h, ok⟩ := mem_iUnion₂.mp (cover hb)
  exact ⟨q, fin.mem_toFinset.mpr h, ok⟩

/-- For every nonquiet deep target we can select one of finitely
many scales such that the deep solve is viable. -/
theorem choices (geo : Ep.Wedges) (speed : Ep.rates.κ = Ep.κ)
    {r : ℋ ℝ} (room : Room r) :
    ∃ qs : Finset ℝ, (∀ q ∈ qs, q ∈ Icc 0 (3*Ep.p)) ∧
    ∀ p : ℋ (X 4), deep p → Ev (p ∉ Z r) →
      ∃ q ∈ qs, Choice r p q := by
  obtain ⟨C, g⟩ := stage geo
  obtain ⟨qs, hs, grid'⟩ := grid
  refine ⟨qs, hs, fun p hp no => ?_⟩
  have tp := (g.halo p).mp hp.1.2
  obtain ⟨lo, h⟩ := Ev.and_iff.mp (g.band_of_deep room tp hp no)
  obtain ⟨hi, band⟩ := Ev.and_iff.mp h
  have pos : Ev (0 < rad p) := by
    evt [lo]
    exact (Real.rpow_pos_of_pos K.pos _).trans lo
  have lower : K.Lo (-1.8*Ep.p) (rad p) := by dominance only [lo]
  have upper : K.Bd (-transition) (rad p) := by
    unfold cutoff at hi
    dominance only [hi, pos]
  -- Identify power b of radial depth; choose chip exponent q.
  obtain ⟨b, mag⟩ := upper.modt.mag lower.not_negl
  obtain ⟨q, hq, gap, gap'⟩ := grid' b ⟨lower.le mag.bd, mag.lo.le upper⟩
  have lt : b < 0 := (mag.lo.le upper).trans_lt (by price only)
  have small : Ev (200 * cutoff ≤ D.tail) := by
    unfold cutoff
    dominance only [g.tail.1, g.tail.2]
  have lo' : Ev (K.val ^ (-(3 * Ep.p)) ≤ rad p) := by dominance only [lo]
  have plan : Ev (∃ τ T, Plan r p q Stage.slim τ T) := by
    evt [g.scene, lo', hi, small,
      g.pad_ok room tp mag pos lt gap, g.narrow_mask room] with h lower hi small pad mask
    exact schedule speed h lower hi small pad mask
  obtain ⟨τ, pl⟩ := Ev.exists_iff.mp plan
  obtain ⟨T, pl⟩ := Ev.exists_iff.mp pl
  obtain ⟨z, hz, d⟩ := g.near_band room band lt mag.bd
  have inRange : q ∈ Icc (transition / 2) (3 * Ep.p) :=
    ⟨by price only [gap, mag.lo.le upper], (hs q hq).2⟩
  refine ⟨q, hq, inRange, ⟨_, g.slim_pos, τ, T, pl⟩, fun y hy => ⟨z, hz, ?_⟩⟩
  vdom [gap, gap', d, pad_bd hy]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Depth
