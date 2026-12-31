module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Reverb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts

/-!
# A neck in the aligned chart

Geometric margins and coordinate estimates for EDrop.

1. Aligned neck. Regions with room in different senses:
   * `Neck q` for aligned q, `Near x` for Eulerian x. Leaves room
     for the lower regular extension and the radial membership.
   * `Below`: an aperture test that, with any slack, survives negligible motions.
     `Flat` is the separate case = axis modulo negligible.
   * `Lit` for macro coefficients; `Ice` to get agreement with a regular extension.
2. `Win`: short wide charts as used for mild sectors, but through
   even very deep sectors down to depth of order K^(-2p).
   `Win.At`, `Win.Sees` carry geometry of the aligned point modulo negligible.
3. High cap accounting: two tiers for chart changes (`Pulse`);
   derivatives of the wide charts; transition to comoving shells
   (`Win.shell`, row scale `Win.pitch`, `Win.Good.unbox` for transfer of symbols).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price VDom VPrice

open scoped Accelerate
set_option synthInstance.maxSize 512

open Ep (K H p cfg rates station chart chartInv drum wedge tuned rimWidth rimTail)
open Wedge
open Cyl (focus)
open Filter Topology

/-! ## Aligned neck -/

section

variable [Epoch]

/-- Background geometry of a good epoch. -/
class Ground : Prop where
  wedges : Ep.Wedges
  books : Ep.UncutBook tuned
  good : Source.Good cfg rates

/-! Use the nice (= smoothed) alignment, denoting aligned to Euler by φ, inverse by ψ.
`Ep.chart`, `Ep.chartInv` give the raw alignment. -/

abbrev φ [Cur] := Ep.chartNiceOn tuned
abbrev ψ [Cur] := Ep.chartInvNiceOn tuned

section Aligned

variable (q : X 4)

def rel : X 3 := X.tail q - focus
def v := rel q 0
def θ := X.tail (rel q)
def dep := rho rates (θ q)

/-- Depth with the rim width multiplier. The wedge barriers are well approximated
here by fixed multiples of this. -/
def bar [Cur] := rimWidth * dep q

omit [Epoch] in
lemma rel_norm : ‖rel q‖ = max |v q| ‖θ q‖ := by
  simpa [v, θ] using X.norm_cons (rel q 0) (X.tail (rel q))

end Aligned

/-- Through a small aligned neck, with room in the uncut tail. -/
def Neck (q : ℋ (X 4)) : Prop := ordinary.Dom (rel q) (rimTail ^ 2)
abbrev Near (x : ℋ (X 4)) := Neck (ψ x)

/-- Simple barrier test. The second condition means non-flat: this ensures
relative room, in the sense that replacing a by any larger aperture
coefficient gives inequality with a non-negligible gap. -/
def Below (a : ℝ) (q : ℋ (X 4)) : Prop :=
  Ev (v q ≤ a * bar q) ∧ ¬ K.Negl (bar q + |v q|)

section
variable [Ground]

theorem rims : Ep.Rims := Ground.wedges.toRims
theorem wts : Weights rates := Ground.good.weights

theorem dep_nn (q : X 4) : 0 ≤ dep q := wts.rho_nonneg _

theorem dep_nn' (q : ℋ (X 4)) : Ev (0 ≤ dep q) := by
  evt []
  exact dep_nn q

theorem width_pos : Ev (0 < rimWidth) :=
  rims.widthPos.mono fun h => one_pos.trans_le h

theorem bar_nn (q : ℋ (X 4)) : Ev (0 ≤ bar q) := by
  evt [width_pos] with h
  exact mul_nonneg h.le (dep_nn _)

abbrev Less (x y : ℋ ℝ) := ¬ ordinary.Dom y x

theorem small_tail : Less rimTail 1 := by
  dominance only [cv_zero_iff.mp rims.tailCv]

theorem width_tail : ordinary.Dom (rimWidth * rimTail) 1 := by
  dominance only [rims.patchSmall 1, rims.patchPos, rims.deltaSmall 1, rims.deltaPos,
    rims.tailSmall 1, rims.tailPos, width_pos]

theorem large : Less 1 rimWidth := by
  rintro ⟨c, hc⟩
  apply Ev.const_iff.mp
  evt [hc, rims.widthLarge (c+1)] with h w
  vprice

end

variable {q r : ℋ (X 4)}

omit [Epoch] in
theorem rel_eq (q : ℋ (X 4)) : Ev (‖rel q‖ = max |v q| ‖θ q‖) := by
  evt []
  exact rel_norm _

theorem Neck.iff :
    Neck q ↔ ordinary.Dom (v q) (rimTail^2) ∧ ordinary.Dom (θ q) (rimTail^2) := by
  unfold Neck
  constructor
  · intro h; constructor <;> dominance [rel_eq q]
  · rintro ⟨h, g⟩; dominance [rel_eq q]

section
omit [Epoch]

theorem rel_diff (q r : ℋ (X 4)) :
    ordinary.Dom (rel q - rel r) ‖q - r‖ := by
  refine ⟨1, ?_⟩
  evt []
  simpa [rel] using X.norm_tail_le (q - r)

theorem v_diff (q r : ℋ (X 4)) :
    ordinary.Dom (v q - v r) ‖q - r‖ := by
  have h : Ev (|v q - v r| ≤ ‖rel q - rel r‖) := by
    evt []
    exact norm_le_pi_norm (rel q - rel r) 0
  dominance [rel_diff q r]

theorem θ_diff (q r : ℋ (X 4)) :
    ordinary.Dom (θ q - θ r) ‖q - r‖ := by
  have h : Ev (‖θ q - θ r‖ ≤ ‖rel q - rel r‖) := by
    evt []
    exact X.norm_tail_le (rel q - rel r)
  dominance [rel_diff q r]

end

variable [Ground]

theorem rho_diff {u w : ℋ (X 2)} (hu : Cv u 0) (hw : Cv w 0) :
    ordinary.Dom (rho rates u - rho rates w) ‖u - w‖ := by
  obtain ⟨c, s, hs, g⟩ := wts.rho_reg.contDiffAt (x := 0) |>.exists_lipschitzOnWith
  refine ⟨c, ?_⟩
  evt [hu.ev (show ∀ᶠ z in 𝓝 _, z ∈ s from hs), hw.ev (show ∀ᶠ z in 𝓝 _, z ∈ s from hs)]
    with h₁ h₂
  simpa [dist_eq_norm] using g.dist_le_mul u h₁ w h₂

theorem Neck.cv (h : Neck q) : Cv (θ q) 0 := by
  apply cv_zero_iff.mpr
  dominance only [(iff.mp h).2, small_tail]

theorem Neck.diff (h : Neck q) (g : Neck r) :
    ordinary.Dom (dep q - dep r) ‖q - r‖ := by
  unfold dep
  dominance only [rho_diff h.cv g.cv, θ_diff q r]

omit [Epoch] [Ground] in
theorem component {n : ℕ} (u : ℋ (X n)) (i : Fin n) : Ev (|u i| ≤ ‖u‖) :=
  Ev.all (norm_le_pi_norm u i)

theorem small_rho {u : ℋ (X 2)} (h : ordinary.Dom u (rimTail^2)) :
    ordinary.Dom (rho rates u) (rimTail^100) := by
  apply (wts.rho_dom_coord _).mpr
  · intro i
    obtain ⟨hl, hr⟩ := wts i
    dominance only [component u i, h, hl, hr, small_tail, rims.tailPos]
  · evt [rims.tailPos] with g
    positivity

theorem Neck.small_dep (h : Neck q) : ordinary.Dom (dep q) (rimTail^100) :=
  small_rho (iff.mp h).2

theorem Neck.of_small (z : ¬ K.Lo 0 (rel q)) : Neck q := by
  unfold Neck
  dominance only [z, rims.tailMag]

theorem Neck.close (h : Neck q) (e : K.Negl (q - r)) : Neck r := by
  unfold Neck at *
  dominance only [h, rel_diff q r, rims.tailMag, e]

variable {a b : ℝ}

theorem Below.of_gap (h : Ev (v q ≤ a * bar q)) (z : ¬ K.Negl (a * bar q - v q)) :
    Below a q :=
  ⟨h, by dominance only [z, bar_nn q]⟩

theorem Below.close (ha : Below a q) (hq : Neck q) (e : K.Negl (q - r))
    (hab : a < b) : Below b r := by
  have sep : Ev ((b-a) * bar q ≤ b * bar q - v q) :=
    ha.1.mono fun h => by linarith only [h]
  have p := sub_pos.mpr hab
  generalize b-a = c at sep p
  have gap : ¬ K.Negl (b * bar q - v q) := by dominance only [sep, p, ha.2, bar_nn q]
  have pos : Ev (0 ≤ b * bar q - v q) := by
    evt [sep, bar_nn q] with sep nq
    exact (mul_nonneg p.le nq).trans sep
  have tiny : K.Negl ((b * bar q - v q) - (b * bar r - v r)) := by
    have h : K.Negl (b * (rimWidth * (dep q - dep r)) - (v q - v r)) := by
      dominance only [v_diff q r, hq.diff (hq.close e), e, rims.widthMag]
    exact h.congr (Ev.all (by intro; unfold bar; ring))
  apply of_gap
  · vdom -products [pos, gap, tiny]
  · dominance only [gap, tiny]

/-! ### Chart comparisons -/

variable {x y : ℋ (X 4)}

theorem raw_lip (x y : ℋ (X 4)) : ordinary.Dom (chartInv x - chartInv y) ‖x-y‖ := by
  apply Gauge.Dom.of_norm
  simpa only [dist_eq_norm] using! rims.unchart_dist_dom Ground.books.raw.maps.near x y

theorem ψ_lip (x y : ℋ (X 4)) : ordinary.Dom (ψ x - ψ y) ‖x-y‖ := by
  apply Gauge.Dom.of_norm
  simpa only [dist_eq_norm] using! rims.unchart_dist_dom Ground.books.nice.maps.near x y

theorem raw_close (x : ℋ (X 4)) : K.Negl (ψ x - chartInv x) :=
  (Ground.books.smooth.inv x).bound [] le_top

theorem left : Ev (Function.LeftInverse ψ φ) := Ground.books.nice.maps.left

theorem right : Ev (Function.RightInverse ψ φ) := Ground.books.nice.maps.right

theorem Near.move (h : Near x) (e : K.Negl (x-y)) : Near y :=
  h.close (by dominance only [e, ψ_lip x y])

theorem Near.raw (h : Near x) : Neck (chartInv x) := h.close (raw_close x)

theorem raw_close' (e : K.Negl (x-y)) : K.Negl (ψ x - chartInv y) := by
  exact (raw_close x).trans (by dominance only [raw_lip x y, e])

/-! ### Wedge tests -/

/-- Wedge levels used here. -/
def Level (a : ℝ) : Prop := a ∈ Set.Icc 1 100

omit [Epoch] [Ground] in
theorem Level.mem (h : Level a) : a ∈ Ep.levels := ⟨(by norm_num : (0.1 : ℝ) ≤ 1).trans h.1, h.2⟩

-- Neck is well within a cove; the predicate is independent of pose.

private theorem Neck.cove (h : Neck q) (ha : Level a) {u : ℋ ℝ} (hu : Ev (rimTail ≤ u)) :
    Ev (q ∈ (drum a).cove u) := by
  unfold Neck at h
  have t : Ev (‖rel q‖ ≤ rimTail) := by dominance only [h, rims.tailPos, small_tail]
  obtain ⟨_, g⟩ := rims.point
  evt [t, hu, g]
  have s := (g.play g.station_near _ ha.mem).sturdy.toSound
  have sm : rimTail < 0.01 := s.tail_small
  exact s.mem_cove ((t.trans sm.le).trans (by norm_num)) (t.trans hu)

private theorem Neck.cove20 (h : Neck q) (ha : Level a) :
    Ev (q ∈ (drum a).cove (20 * rimTail)) :=
  h.cove ha (rims.tailPos.mono fun t => by linarith only [t])

theorem Neck.barrier (h : Neck q) (hab : a < b) :
    Ev (a * bar q ≤ Wedge.barrier rates (b * rimWidth) (θ q)) := by
  have d : Ev (dep q ≤ 1) := by dominance only [h.small_dep, small_tail]
  evt [d, rims.widthLarge (1/(b-a))] with d p
  rw [bar, ← mul_assoc]
  exact wts.mul_le_barrier d (by linarith only [(div_le_iff₀ (sub_pos.mpr hab)).mp p])

theorem barrier_upper (q : ℋ (X 4)) (a : ℝ) :
    Ev (Wedge.barrier rates (a * rimWidth) (θ q) ≤ a * bar q) := by
  evt []
  rw [bar, ← mul_assoc]
  exact wts.barrier_le_mul _ le_rfl

theorem Neck.wedge_drum (h : Neck q) (hqa : Ev (v q ≤ a * bar q)) (hb : Level b)
    (hab : a < 0.01 * b) : Ev (q ∈ (Ep.drum b).wedge) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g, hqa, h.cove20 hb, h.barrier hab] with g hqa c u
  have s := (g.play g.station_near b hb.mem).sturdy.toSound
  exact (s.wedge_on_cove c).mpr (hqa.trans u)

private theorem raw_test (h : Neck (chartInv x)) (hb : Level b) :
    Ev (x ∈ wedge b ↔ v (chartInv x) ≤
      Wedge.barrier rates (0.01 * b * rimWidth) (θ (chartInv x))) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g, h.cove20 hb] with g c
  have s := (g.play g.near b hb.mem).sturdy.toSound
  exact ((g.level b hb.mem).wedge_mem x).trans (s.wedge_on_cove c)

/-- The test with room works directly in nice coordinates. -/
theorem Near.wedge (h : Near x) (hqa : Below a (ψ x)) (hb : Level b)
    (hab : a < 0.01 * b) : Ev (x ∈ Ep.wedge b) := by
  obtain ⟨_, h₁, h₂⟩ := exists_between hab
  have gap := hqa.close h (raw_close x) h₁
  evt [raw_test h.raw hb, gap.1, h.raw.barrier h₂] with t g u
  exact t.mpr (g.trans u)

theorem Near.upper_raw (h : Near x) (ha : Level a) (hxa : Ev (x ∈ Ep.wedge a)) :
    Ev (v (chartInv x) ≤ 0.01 * a * bar (chartInv x)) := by
  evt [raw_test h.raw ha, hxa, barrier_upper (chartInv x) (0.01*a)] with t hxa u
  exact (t.mp hxa).trans u

/-! ### Flat case (axis modulo negligible) -/

def Flat (q : ℋ (X 4)) : Prop := K.Negl (rel q)

theorem Flat.neck (h : Flat q) : Neck q := by
  unfold Flat at h
  unfold Neck
  dominance only [h, rims.tailMag]

omit [Ground] [Epoch] in
theorem Flat.close (h : Flat q) (e : K.Negl (q - r)) : Flat r := by
  unfold Flat at *
  dominance only [h, rel_diff q r, e]

omit [Ground] [Epoch] in
theorem Flat.tiny_v (h : Flat q) : K.Negl (v q) := by
  unfold Flat at h
  dominance only [h, rel_eq q]

theorem rho_lip_zero {u : ℋ (X 2)} (hu : Cv u 0) :
    ordinary.Dom (rho rates u) ‖u‖ := by simpa using rho_diff hu cv_const

theorem Flat.tiny_dep (h : Flat q) : K.Negl (dep q) := by
  have e := rho_lip_zero h.neck.cv
  unfold Flat at h
  unfold dep
  dominance only [h, rel_eq q, e]

theorem Flat.tiny_bar (h : Flat q) : K.Negl (bar q) := by
  unfold bar
  dominance only [h.tiny_dep, rims.widthMag]

theorem θ_coord (q : ℋ (X 4)) (i : Fin 2) : Ev (|θ q i| ≤ dep q ^ αs rates i) :=
  Ev.all (wts.coord_le _ _)

theorem tiny_θ (z : K.Negl (dep q)) : K.Negl (θ q) := by
  intro b
  apply Scale.Bd.of_dom
  apply Gauge.Dom.pi
  intro i
  dominance only [z, dep_nn' q, θ_coord q i, (wts i).1]

theorem flat_iff : Flat q ↔ K.Negl (bar q + |v q|) := by
  constructor
  · intro h
    dominance only [h.tiny_bar, h.tiny_v]
  · intro z
    have t : K.Negl (bar q) := by dominance only [z, bar_nn q]
    unfold bar at t
    have d : K.Negl (dep q) := by dominance only [t, rims.widthMag]
    unfold Flat
    dominance only [tiny_θ d, rel_eq q, z, bar_nn q]

theorem Below.of_not_flat (h : Ev (v q ≤ a * bar q)) (z : ¬ Flat q) : Below a q :=
  ⟨h, mt flat_iff.mpr z⟩

theorem Near.upper (h : Near x) (ha : Level a) (hxa : Ev (x ∈ Ep.wedge a))
    (z : ¬ Flat (ψ x)) (hab : 0.01 * a < b) : Below b (ψ x) := by
  have g := (raw_close x).symm
  exact (Below.of_not_flat (h.upper_raw ha hxa) (fun f => z (f.close g))).close h.raw g hab

/-- Negligible motion into a wider wedge; away from flat points there is
algebraic room by the rim pair margin. -/
theorem stencil (ha : Level a) (hb : Level b) (hab : a < b)
    (hw : Ev (x ∈ wedge a)) (z : ¬ Flat (ψ x)) (e : K.Negl (x-y)) :
    Ev (y ∈ wedge b) := by
  have nf : ¬ Flat (chartInv x) := fun f => z (f.close (raw_close x).symm)
  unfold Flat at nf
  have pos : Ev (0 < ‖rel (chartInv x)‖) := by dominance only [nf]
  obtain ⟨C, g⟩ := Ground.wedges.geom
  have cp : 0 < C := Ev.const_iff.mp (g.mono fun p => one_pos.trans_le p.one_le)
  have room : Ev (‖chartInv y - chartInv x‖ ≤
      (b-a) * Ep.rimDelta / C * ‖rel (chartInv x)‖ ^ (2 * cfg.N)) := by
    have dp := sub_pos.mpr hab
    generalize b-a = c at dp ⊢
    dominance only [nf, pos, cp, dp, rims.deltaMag, rims.deltaPos, raw_lip y x, e.symm]
  evt [g, hw, pos, room]
  have pair := g.pair g.near g.near a ha.mem b hb.mem hab (.inl rfl)
  exact ((g.level b hb.mem).wedge_mem y).mpr
    (pair.margin _ ⟨((g.level a ha.mem).wedge_mem x).mp hw,
      sub_ne_zero.mp (norm_pos_iff.mp pos)⟩
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact room))).1

end

/-! ### Macroscopic visibility -/

section

variable [Epoch]

/-- Cleared for macroscopic propagation (has an inverse-subpower margin). -/
def Lit (x : ℋ (X 4)) : Prop :=
  ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Region.interior.safeAt δ x)

namespace Lit

variable {x y : ℋ (X 4)}

lemma move (h : Lit x) (e : ¬ K.Lo 0 ‖x-y‖) : Lit y := by
  obtain ⟨δ, m, g⟩ := h
  refine ⟨(1/2)*δ, m.mul (by norm_num) (by norm_num), ?_⟩
  have d : Ev ((1/2)*δ + dist y x ≤ δ) := by vdom [e, m.pos, m.2]
  evt [d, g]; exact g.shift d

lemma close (h : Lit x) (e : K.Negl (x-y)) : Lit y := h.move (by dominance only [e])

variable [Ground]

omit [Epoch] [Ground] in
private lemma level : (58 : ℝ) ∈ Ep.levels := ⟨by norm_num, by norm_num⟩

lemma wedge (h : Lit x) : Ev (x ∈ Ep.wedge 58) := by
  obtain ⟨_, m, b⟩ := h
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [m.pos, b, g] with p b g
  exact (((g.level _ level).punct x).mp (b.mem p.le)).1

lemma off (h : Lit x) : Ep.OffAxis x := by
  obtain ⟨_, m, b⟩ := h
  exact Ground.wedges.off_of_ball (Ev.all level) m.pos m.2 b

lemma wide (h : Lit x) : K.Lo 0 ‖rel (chartInv x)‖ := by
  have a : K.Lo 0 (rel (chartInv x)) := (Ground.wedges.off_actual _).mp h.off
  dominance only [a]

lemma not_flat (h : Lit x) : ¬ Flat (ψ x) := by
  intro f
  have a : ¬ K.Negl (rel (chartInv x)) := by dominance only [h.wide]
  exact a (f.close (raw_close x))

lemma drum (h : Lit x) : Ev (chartInv x ∈ (Ep.drum 58).wedge) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  let y : ℋ (X 4) := station.orbit.phi (chartInv x)
  have e : ¬ K.Lo 0 ‖x-y‖ := by
    unfold y
    vdom [Ground.wedges.close (chartInv x), g.mono fun h => h.right x]
  evt [g, h.wedge, (h.move e).wedge] with g w a
  have l := g.level _ level
  have t := (l.wedge_mem x).mp w
  exact ⟨⟨t.1.1, sub_nonpos.mpr (l.subset a).2⟩, t.2⟩

end Lit

/-! ### The spool neck -/

open Ep (Spool)

variable [Ground] {q : ℋ (X 4)}

lemma Neck.zone (h : Neck q) : Ev (q ∈ Spool.plain.slow.zone) := by
  exact h.cove (a := 100) ⟨by norm_num, le_rfl⟩ (Ev.all le_rfl)

lemma Neck.under (h : Neck q) {a : ℝ} (ha : a < -0.05) (hq : Below a q) :
    Ev (q ∈ Spool.plain.slow.under) := by
  evt [h.zone, hq.1, h.barrier ha] with z v b
  exact ⟨z, v.trans b⟩

/-- Within the neck: where we can match clipped fields with a regular extension.
The second branch handles even the negligible-axis case. For the filled
metric one gets agreement up to negligible jets (within the work wedge). -/
def Ice (q : ℋ (X 4)) : Prop :=
  (∃ a : ℝ, a < -0.05 ∧ Below a q) ∨
    K.Bd (-1.2*p) (dep q) ∧ K.Bd (-1.2*p) (v q)

lemma Ice.close (h : Ice q) (n : Neck q) {r : ℋ (X 4)} (e : K.Negl (q - r)) : Ice r := by
  rcases h with ⟨a, t, b⟩ | ⟨d, s⟩
  · obtain ⟨_, u, z⟩ := exists_between t
    exact Or.inl ⟨_, z, b.close n e u⟩
  · right; constructor
    · dominance only [d, n.diff (n.close e), e]
    · dominance only [s, v_diff q r, e]

lemma Flat.ice (h : Flat q) : Ice q := .inr ⟨h.tiny_dep _, h.tiny_v _⟩

lemma Ice.of_le {a : ℝ} (ha : a < -0.05) (h : Ev (v q ≤ a * bar q)) : Ice q := by
  by_cases z : Flat q
  · exact z.ice
  · exact .inl ⟨_, ha, Below.of_not_flat h z⟩

lemma Ice.split [Ladder] (h : Ice q) (n : Neck q) :
    Ev (q ∈ Spool.plain.slow.under ∨ max (dep q) |v q| ≤ K.val ^ (-1.1*p)) := by
  rcases h with ⟨a, t, b⟩ | ⟨d, s⟩
  · exact (n.under t b).mono fun g => Or.inl g
  · have z : Ev (max (dep q) |v q| ≤ K.val ^ (-1.1*p)) := by
      dominance only [d, s, dep_nn' q]
    exact z.mono fun g => Or.inr g

lemma Ice.of_small {a : ℝ} (h : Ev (v q ≤ a * bar q)) (d : K.Bd (-1.2*p) (dep q)) :
    Ice q := by
  by_cases l : Ev (v q ≤ -1 * bar q)
  · exact Ice.of_le (by norm_num) l
  · apply Or.inr
    have b : K.Bd (-1.2*p) (bar q) := by
      unfold bar
      dominance only [d, rims.widthMag]
    exact ⟨d, by vdom [b, h, l]⟩

lemma Near.ice {a : ℝ} {x : ℋ (X 4)} (n : Near x)
    (ha : Level a) (hw : Ev (x ∈ Ep.wedge a)) (d : K.Bd (-1.2*p) (dep (ψ x))) :
    Ice (ψ x) := by
  by_cases z : Flat (ψ x)
  · exact z.ice
  · obtain ⟨_, g⟩ := exists_gt (0.01*a)
    exact Ice.of_small (n.upper ha hw z g).1 d

end

/-!
## Short wide coordinates

Wide y → point (comoving) → align (aligned q) → event (Eulerian x).

* Map to comoving: swap time and longitudinal, scale longitudinal by z and screen by √z,
  then shift to center. Here comoving uses reference time s of our box.
* We can also rebase to other comoving charts (`shell`).
* Comparison with `Opt.Mild.Center`: rebase so our screen center has depth one!
  Thus we realize **exactly** the same wide chart as used there,
  though for most of our estimates it is nicer to use `point` instead:
  scaling factors isotropic on the screen; comoving step at unit costs.
-/

section

open Opt

/-- Center of a short wide box, time and aligned transverse position. -/
structure Win where
  s : ℝ
  u : X 2
  deriving Inhabited

namespace Win

def tail2 (y : X 4) := X.tail (X.tail y)

lemma tail2_apply (y : X 4) (i : Fin 2) : tail2 y i = y (screen i) := by
  fin_cases i <;> rfl

section Coordinates

variable [Epoch] (w : Win)

def d := rho rates w.u

/-- Base time giving depth scale a at s. -/
def ref (a : ℝ) := w.s - Real.log a / rates.κ
def center : Mild.Center := ⟨w.ref w.d, adil rates w.d⁻¹ w.u⟩

def step (y : X 4) := Real.exp (rates.κ * y 1)

lemma depth_step (s : ℝ) (y : X 4) : depth rates s (s + y 1) = step y := by
  simp [depth, step]

lemma depth_shift (c s : ℝ) (y : X 4) :
    depth rates c (s + y 1) = depth rates c s * step y := by
  rw [← depth_step s, depth_mul]

variable [Cur]

def z : ℝ := rimWidth * w.d

def offset (y : X 4) : X 2 := w.u + Real.sqrt w.z • tail2 y

/-- Wide → comoving at reference `s`. Swaps longitudinal and time. -/
def point (y : X 4) := X.cons (w.s + y 1) (X.cons (w.z * y 0) (w.offset y))

def label (p : X 4) := X.cons (w.z⁻¹ * p 1)
  (X.cons (p 0 - w.s) ((Real.sqrt w.z)⁻¹ • (tail2 p - w.u)))

def align : X 4 → X 4 := com focus rates w.s ∘ w.point
def unalign : X 4 → X 4 := w.label ∘ uncom focus rates w.s
def event := φ ∘ w.align
def coord := w.unalign ∘ ψ

theorem point_label (h : 0 < w.z) (p : X 4) : w.point (w.label p) = p := by
  apply X.ext_tail
  · change w.s + (p 0 - w.s) = _
    abel
  apply X.ext_tail
  · change w.z * (w.z⁻¹ * p 1) = p 1
    rw [mul_inv_cancel_left₀ h.ne']
  · simp [point, label, offset, tail2, (Real.sqrt_pos.2 h).ne']

theorem label_point (h : 0 < w.z) (y : X 4) : w.label (w.point y) = y := by
  apply X.ext_tail
  · change w.z⁻¹ * (w.z * y 0) = _
    rw [inv_mul_cancel_left₀ h.ne']
  apply X.ext_tail
  · change (w.s + y 1) - w.s = y 1
    abel
  · simp [label, point, offset, tail2, (Real.sqrt_pos.2 h).ne']

theorem unalign_align (h : 0 < w.z) (y : X 4) : w.unalign (w.align y) = y := by
  simpa [align, unalign] using w.label_point h y

theorem align_unalign (h : 0 < w.z) (q : X 4) : w.align (w.unalign q) = q := by
  simp [align, unalign, w.point_label h]

lemma time_align (y : X 4) : w.align y 0 = w.s + y 1 := rfl

lemma rel_align (y : X 4) :
    rel (w.align y) = dil rates (step y) (X.cons (w.z * y 0) (w.offset y)) := by
  simp [align, point, rel, tail_com, depth_step]

lemma v_align (y : X 4) : v (w.align y) = step y * (w.z * y 0) := by
  simp [v, rel_align]

lemma θ_align (y : X 4) : θ (w.align y) = adil rates (step y) (w.offset y) := by
  simp [θ, rel_align]

omit [Cur] in
lemma depth_ref [Ground] {a : ℝ} (ha : 0 < a) :
    depth rates (w.ref a) w.s = a := by
  have p := Ground.good.pos
  rw [depth, ref, sub_sub_cancel, mul_div_cancel₀ _ p.ne', Real.exp_log ha]

/-- Wide → comoving after rebasing at scale a. -/
def shell (a : ℝ) (y : X 4) :=
  X.cons (w.s + y 1)
    (X.cons (a⁻¹ * (w.z * y 0)) (adil rates a⁻¹ (w.offset y)))

lemma shell_ref (c : ℝ) (y : X 4) :
    w.shell (depth rates c w.s) y = uncom focus rates c (w.align y) := by
  rw [align, Function.comp_apply, uncom_change]
  simp [shell, point, dil_cons, depth_inv]

lemma shell_eq [Ground] {a : ℝ} (ha : 0 < a) (y : X 4) :
    w.shell a y = uncom focus rates (w.ref a) (w.align y) := by
  rw [← shell_ref, w.depth_ref ha]

omit [Cur] in
lemma center_d [Ground] (hd : 0 < w.d) : w.center.d w.s = w.d := w.depth_ref hd

omit [Cur] in
lemma center_ok [Ground] (hd : 0 < w.d) : w.center.ok := by
  change rho rates (adil rates w.d⁻¹ w.u) = 1
  rw [wts.rho_adil (by positivity)]
  exact inv_mul_cancel₀ hd.ne'

lemma center_T [Ground] (hd : 0 < w.d) (hw : 0 < rimWidth) (i : Fin 2) :
    w.center.T w.s i = (w.d⁻¹) ^ αs rates i * Real.sqrt w.z := by
  rw [Mild.Center.T, w.center_d hd, z, Real.sqrt_mul hw.le,
    Real.rpow_sub hd, Real.inv_rpow hd.le, Real.sqrt_eq_rpow w.d]
  rw [show (0.5 : ℝ) = 1/2 by norm_num]
  ring

variable [Ground] (hd : 0 < w.d) (hw : 0 < rimWidth)
include hd hw

lemma center_point (y : X 4) :
    w.center.point w.s (w.center.T w.s) y = uncom focus rates w.center.time (w.align y) := by
  change _ = uncom _ _ (w.ref w.d) _
  rw [← w.shell_eq hd]
  unfold Mild.Center.point shell
  refine congrArg _ (congr (congrArg X.cons ?_) ?_)
  · unfold z
    field_simp
  · funext i
    rw [w.center_T hd hw]
    simp only [center, adil_apply, offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tail2_apply]
    ring

lemma center_event : w.center.event w.s = w.event := by
  funext y
  unfold Mild.Center.event
  simp only [Function.comp_apply, w.center_point hd hw, com_uncom]
  rfl

lemma center_coord : w.center.coord w.s = w.coord := by
  funext x
  have hz : 0 < w.z := mul_pos hw hd
  have hp (i) : 0 < w.center.T w.s i := by
    rw [w.center_T hd hw]
    positivity
  have e := (w.center.labels w.s _ hw.ne' hp).1 (w.unalign (ψ x))
  rw [w.center_point hd hw, w.align_unalign hz] at e
  exact e

end Coordinates

variable [Epoch]

/-! ### Geometry in bounded boxes -/

/-- Admissible wide box inside the neck. -/
structure Good (w : ℋ Win) : Prop where
  pos : Ev (0 < w.d)
  size : ordinary.Dom w.u (rimTail ^ 2)
  floor : K.Lo (-2 * p) w.d

def atQ (q : X 4) : Win := ⟨q 0, θ q⟩

theorem good_atQ [Ground] {q : ℋ (X 4)} (h : Neck q) (hf : K.Lo (-2*p) (dep q)) :
    Good (atQ q) := by
  refine ⟨?_, (Neck.iff.mp h).2, hf⟩
  change Ev (0 < dep q)
  dominance only [hf, dep_nn' q]

namespace Good

variable [Ground] {w : ℋ Win} (h : Good w)
include h

lemma zpos : Ev (0 < w.z) := by
  evt [width_pos, h.pos] with p d
  exact mul_pos p d

lemma thin : ordinary.Dom w.d (rimTail ^ 100) := by
  exact small_rho h.size

lemma zthin : ordinary.Dom w.z (rimTail^90) := by
  unfold z
  dominance only [h.thin, width_tail, rims.tailPos, small_tail]

/-- Screen slope to a shell at depth comparable to d (or larger).
After the square root gain and even with the rim width, this is very small. -/
lemma spread {a : ℋ ℝ} (p : Ev (0 < a)) (l : ordinary.Dom w.d a) (i : Fin 2) :
    ordinary.Dom (a⁻¹ ^ αs rates i * Real.sqrt w.z) (w.d ^ (0.4 : ℝ)) := by
  obtain ⟨lo, hi⟩ := wts i
  unfold z
  dominance only [h.pos, h.thin, width_pos, width_tail, rims.tailPos, small_tail, lo, hi, p, l]

lemma left : Ev (Function.LeftInverse w.coord w.event) := by
  evt [h.zpos, Drop.left] with p g
  intro y
  unfold event coord
  rw [Function.comp_apply, Function.comp_apply, g, w.unalign_align p]

lemma right : Ev (Function.RightInverse w.coord w.event) := by
  evt [h.zpos, Drop.right] with p g
  intro x
  unfold event coord
  rw [Function.comp_apply, Function.comp_apply, w.align_unalign p, g]

lemma center : Ev (w.center.ok ∧ w.center.d w.s = w.d ∧
    w.center.event w.s = w.event ∧ w.center.coord w.s = w.coord) := by
  evt [h.pos, width_pos] with p r
  exact ⟨w.center_ok p, w.center_d p, w.center_event p r, w.center_coord p r⟩

end Good

omit [Epoch] in
lemma tail2_norm (y : ℋ (X 4)) : Ev (‖tail2 y‖ ≤ ‖y‖) :=
  Ev.all ((X.norm_tail_le _).trans (X.norm_tail_le _))

variable {y : ℋ (X 4)}

lemma step_pos (y : ℋ (X 4)) : Ev (0 < step y) := Ev.all (Real.exp_pos _)

theorem step_dom (hy : ordinary.Dom y 1) :
    ordinary.Dom (step y) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (step y) := by
  obtain ⟨_, g⟩ := hy.exists_cv
  have h := g.post (f := step) ((continuous_const.mul (continuous_apply _)).rexp.continuousAt)
  exact ⟨h.dom, h.lower_dom (Real.exp_pos _).ne'⟩

namespace Good

variable [Ground] {w : ℋ Win} (h : Good w) (hy : ordinary.Dom y 1)
include h hy

lemma offset_dom : ordinary.Dom (w.offset y) (rimTail^2) := by
  unfold offset
  dominance only [h.size, h.zthin, h.zpos, tail2_norm y, hy, rims.tailPos, small_tail]

lemma neck : Neck (w.align y) := by
  obtain ⟨hi, _⟩ := step_dom hy
  apply Neck.iff.mpr
  constructor
  · simp only [v_align]
    dominance only [h.zthin, small_tail, rims.tailPos, hi, hy, component y 0]
  · simp only [θ_align]
    apply Gauge.Dom.pi
    intro i
    simp only [adil_apply]
    dominance only [hi, step_pos y, (wts i).1, h.offset_dom hy, component (w.offset y) i]

omit hy in
private lemma norm_center : ordinary.Dom (adil rates w.d⁻¹ w.u) 1 := by
  apply wts.rho_dom_one.mp
  have e : Ev (rho rates (adil rates w.d⁻¹ w.u) = 1) := by
    evt [h.pos] with p
    exact w.center_ok p
  dominance only [e]

private lemma error_cv :
    Cv (adil rates w.d⁻¹ (Real.sqrt w.z • tail2 y)) 0 := by
  suffices a : ordinary.Dom (adil rates w.d⁻¹ (Real.sqrt w.z • tail2 y)) rimTail from
    a.cv_zero rims.tailCv
  apply Gauge.Dom.pi
  intro i
  simp only [adil_apply, Pi.smul_apply, smul_eq_mul]
  dominance only [h.spread h.pos .refl i, h.pos, h.thin, rims.tailPos, small_tail,
    tail2_norm y, hy, component (tail2 y) i]

/-- Depth matches the comoving prediction, with infinitesimal relative error. -/
lemma dep_cv :
    Cv (dep (w.align y) / (step y * w.d)) 1 := by
  obtain ⟨t, g⟩ := h.norm_center.exists_cv
  have k := wts.rho_reg.continuous.continuousAt (x := t)
  have e : rho rates t = 1 := by
    refine tendsto_nhds_unique ((g.post k).congr_ev ?_) cv_const
    evt [h.pos] with p
    exact w.center_ok p
  have b : Cv (adil rates w.d⁻¹ (w.offset y)) t := by
    simp only [offset, adil_add]
    simpa using g.add (h.error_cv hy)
  rw [← e]
  refine (b.post k).congr_ev ?_
  evt [h.pos, step_pos y] with p s
  rw [dep, θ_align, wts.rho_adil s.le, wts.rho_adil (by positivity)]
  field_simp

end Good

/-- A wide point, with aligned position up to negligible. -/
structure At (w : ℋ Win) (y q : ℋ (X 4)) : Prop where
  good : Good w
  bounds : ordinary.Dom y 1
  point : K.Negl (w.align y - q)

/-- Nice aligned point in a wide chart. -/
abbrev Sees (w : ℋ Win) (y x : ℋ (X 4)) := At w y (ψ x)

variable {w : ℋ Win} {q x : ℋ (X 4)}

lemma At.close {r : ℋ (X 4)} (h : At w y q) (e : K.Negl (q-r)) : At w y r :=
  ⟨h.good, h.bounds, h.point.trans e⟩

lemma Good.aligned (h : Good w) (hy : ordinary.Dom y 1) : At w y (w.align y) :=
  ⟨h, hy, Scale.Negl.refl⟩

variable [Ground]

lemma aligned_event (w : ℋ Win) (y : ℋ (X 4)) :
    Ev (ψ (w.event y) = w.align y) :=
  left.mono fun a => a _

lemma Good.event (h : Good w) (hy : ordinary.Dom y 1) : Sees w y (w.event y) :=
  (h.aligned hy).close <| Scale.Negl.zero.congr <|
    (aligned_event w y).mono fun g => (sub_eq_zero.mpr g.symm).symm

lemma Sees.move (h : Sees w y x) {u : ℋ (X 4)} (e : K.Negl (x-u)) : Sees w y u :=
  h.close (by dominance only [e, ψ_lip x u])

lemma Sees.raw (h : Sees w y x) : At w y (chartInv x) :=
  h.close (raw_close x)

namespace At

variable (h : At w y q)
include h

lemma neck : Neck q := (h.good.neck h.bounds).close h.point

lemma dep_cv : Cv (dep q / (step y * w.d)) 1 := by
  apply Scale.cv_transfer (K := K) (h.good.dep_cv h.bounds)
  simp only [← sub_div]
  obtain ⟨_, s⟩ := step_dom h.bounds
  dominance only [h.point.symm, h.neck.diff (h.good.neck h.bounds), s, h.good.floor]

lemma bar_cv : Cv (bar q / (step y * w.z)) 1 := by
  refine h.dep_cv.congr_ev ?_
  evt [width_pos] with r
  rw [bar, z]
  field_simp

lemma dep_dom : ordinary.Dom (dep q) w.d ∧ ordinary.Dom w.d (dep q) := by
  obtain ⟨s, t⟩ := step_dom h.bounds
  constructor
  · dominance only [h.dep_cv.dom, s, t, h.good.pos]
  · dominance only [h.dep_cv.lower_dom one_ne_zero, t]

lemma bar_dom : ordinary.Dom (bar q) w.z ∧ ordinary.Dom w.z (bar q) := by
  unfold bar z
  obtain ⟨s, t⟩ := h.dep_dom
  constructor <;> dominance only [s, t]

lemma dep_pos : Ev (0 < dep q) := by
  dominance only [h.dep_dom.2, h.good.pos, dep_nn' q]

lemma bar_pos : Ev (0 < bar q) := by
  dominance only [h.bar_dom.2, h.good.zpos, bar_nn q]

lemma not_flat : ¬ Flat q := by
  intro f
  have : ¬ K.Negl (dep q) := by dominance only [h.dep_dom.2, h.good.floor]
  exact this f.tiny_dep

/-- The longitudinal coordinate reads out the barrier ratio up to an infinitesimal. -/
lemma ratio_cv : Cv (v q / bar q - y 0) 0 := by
  have cv : Cv ((step y * w.z) / bar q - 1) 0 := by
    simpa using (h.bar_cv.inv₀ one_ne_zero).sub (cv_const (a := (1 : ℝ)))
  have m : Cv (((step y * w.z) / bar q - 1) * y 0) 0 := by
    apply cv_zero_iff.mpr
    dominance only [cv_zero_iff.mp cv, h.bounds, component y 0]
  apply Scale.cv_transfer (K := K) m
  suffices t : K.Negl ((v q - v (w.align y)) / bar q) from t.congr <| by
    evt []
    rw [v_align]
    ring
  have zlo : K.Lo (-2*p) w.z := by
    unfold z
    dominance only [h.good.floor, rims.widthMag]
  dominance only [h.point.symm, v_diff q (w.align y), h.bar_dom.2, zlo]

lemma gap (a : ℝ) (ha : 0 < a) :
    Ev (|v q - y 0 * bar q| < a * bar q) := by
  have e := h.ratio_cv.ev (Metric.ball_mem_nhds _ ha)
  evt [e, h.bar_pos] with e p
  rw [← div_lt_iff₀ p, ← abs_of_pos p, ← abs_div,
    abs_of_pos p, sub_div, mul_div_cancel_right₀ _ p.ne']
  simpa [Metric.mem_ball] using e

variable {a b : ℝ}

lemma below (hy : Ev (y 0 ≤ a)) (hab : a < b) : Below b q := by
  refine Below.of_not_flat ?_ h.not_flat
  evt [hy, h.gap _ (sub_pos.mpr hab), h.bar_pos] with hy g p
  linarith only [(abs_lt.mp g).2, mul_le_mul_of_nonneg_right hy p.le]

lemma above (hy : Ev (b ≤ y 0)) (hab : a < b) : Ev (a * bar q < v q) := by
  evt [hy, h.gap _ (sub_pos.mpr hab), h.bar_pos] with hy g p
  linarith only [(abs_lt.mp g).1, mul_le_mul_of_nonneg_right hy p.le]

lemma of_below (hv : Ev (v q ≤ a * bar q)) (hab : a < b) : Ev (y 0 < b) := by
  evt [hv, h.gap _ (sub_pos.mpr hab), h.bar_pos] with hv g p
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [(abs_lt.mp g).1, hv]

lemma ice (d : K.Bd (-1.2*p) w.d) : Ice q := by
  obtain ⟨c, hc⟩ := h.bounds
  have le : Ev (y 0 ≤ c) := by vdom [hc]
  apply Ice.of_small (h.below le (lt_add_one c)).1
  dominance only [h.dep_dom.1, d]

end At

variable {a b : ℝ}

lemma Sees.near (h : Sees w y x) : Near x := h.neck

lemma Sees.wedge (h : Sees w y x) (ha : Level a) (hy : Ev (y 0 ≤ b))
    (hba : b < 0.01 * a) : Ev (x ∈ Ep.wedge a) := by
  obtain ⟨_, lo, hi⟩ := exists_between hba
  exact h.near.wedge (h.below hy lo) ha hi

lemma Sees.upper (h : Sees w y x) (ha : Level a) (hx : Ev (x ∈ Ep.wedge a))
    (hab : 0.01 * a < b) : Ev (y 0 < b) :=
  h.raw.of_below (h.near.upper_raw ha hx) hab

/-! ### Footprint of a mild box -/

open Opt.Mild

/-- On the mild side of the seam, depth reaches the threshold. -/
def MildSide (w : ℋ Win) : Prop := Ev (threshold ≤ w.d)

structure Foot (w : ℋ Win) (x : ℋ (X 4)) : Prop where
  mild : MildSide w
  seen : ∃ y : ℋ (X 4), Sees w y x ∧ Ev (|y 0| ≤ 0.51)

lemma Foot.move (h : Foot w x) {u : ℋ (X 4)} (e : K.Negl (x-u)) : Foot w u := by
  obtain ⟨y, g, r⟩ := h.seen
  exact ⟨h.mild, y, g.move e, r⟩

lemma Foot.wedge (h : Foot w x) : Ev (x ∈ Ep.wedge 57) := by
  obtain ⟨y, g, r⟩ := h.seen
  exact g.wedge (by constructor <;> norm_num) (r.mono fun p => (abs_le.mp p).2) (by norm_num)

/-- Two of the “front” inequalities used in Fourth.Opt.Profile. -/
lemma Foot.front [Ladder] (h : Foot w x) :
    Ev (H.val ^ (-Epoch.big 47_120_000) ≤ dep (chartInv x) ∧
      -0.6 * rimWidth * dep (chartInv x) ≤ v (chartInv x)) := by
  obtain ⟨y, g, r⟩ := h.seen
  apply Ev.and_iff.mpr
  constructor
  · have m := h.mild
    unfold MildSide threshold at m
    dominance only [m, g.raw.dep_dom.2, dep_nn' (chartInv x)]
  · have z := g.raw.above (r.mono fun i => (abs_le.mp i).1)
      (by norm_num : (-0.6 : ℝ) < -0.51)
    evt [z]
    rw [mul_assoc]
    exact z.le

omit [Epoch] [Ground] in
lemma close_size {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {u Y : X 4}
    (hx : u ∈ rect 0.5 1 shortTimes)
    (g : Mild.Close 0.1 d u Y) :
    ‖Y‖ ≤ 2 ∧ |Y 0| ≤ 0.51 ∧ |Y 0 - u 0| ≤ 0.0001 ∧ Y 1 = u 1 ∧
    ‖tail2 Y - tail2 u‖ ≤ d ^ (0.1 : ℝ) := by
  have e : ‖tail2 Y - tail2 u‖ ≤ d ^ (0.1 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simpa only [Pi.sub_apply, tail2_apply] using! g.2.2 i
  have z : |Y 0| ≤ 0.51 := by
    have t := abs_sub_abs_le_abs_sub (Y 0) (u 0)
    linarith only [g.1, hx.1, t]
  refine ⟨?_, z, g.1, g.2.1, e⟩
  have r : d ^ (0.1 : ℝ) ≤ 1 := Real.rpow_le_one hd.le hd' (by norm_num)
  have k : ‖tail2 u‖ < 1 := hx.2.2
  have k' : ‖tail2 Y‖ ≤ 2 := by vprice only [e, r, k]
  rw [← X.cons_tail Y, X.norm_cons, ← X.cons_tail (X.tail Y), X.norm_cons]
  change max |Y 0| (max |Y 1| ‖tail2 Y‖) ≤ _
  rw [g.2.1]
  exact max_le (z.trans (by norm_num)) (max_le ((abs_lt.mpr hx.2.1).le.trans (by norm_num)) k')

lemma Good.sees (h : Good w) (hx : ordinary.Dom (w.coord x) 1) :
    Sees w (w.coord x) x :=
  (h.event hx).move (Scale.Negl.zero.congr
    (h.right.mono fun g => (sub_eq_zero.mpr (g x)).symm))

lemma Good.close {b : ℋ Box} (h : Good w) (s : Ev (Size w.center w.s b)) :
    Ev (∀ X ∈ b.dom, let Y := w.coord (b.y X)
      ‖Y‖ ≤ 2 ∧ |Y 0| ≤ 0.51 ∧ |Y 0 - X 0| ≤ 0.0001 ∧ Y 1 = X 1 ∧
      ‖tail2 Y - tail2 X‖ ≤ w.d ^ (0.1 : ℝ)) := by
  have z : Ev (w.d ≤ 1) := by dominance only [h.thin, small_tail]
  evt [s, h.pos, z, h.center] with s p z c
  intro X hx
  have g := s.close X hx
  rw [c.2.1, c.2.2.2] at g
  exact close_size p z (s.dom ▸ hx) g

lemma Good.sized {b : ℋ Box} (h : Good w) (s : Ev (Size w.center w.s b))
    (hx : Ev (x ∈ b.dom)) :
    Sees w (w.coord (b.y x)) (b.y x) ∧ Ev (|w.coord (b.y x) 0| ≤ 0.51) := by
  constructor
  · apply h.sees
    refine ⟨2, ?_⟩
    evt [h.close s, hx] with g hx
    simpa using (g x hx).1
  · evt [h.close s, hx] with g hx
    exact (g x hx).2.1

lemma Good.foot {b : ℋ Box} (h : Good w) (m : MildSide w) (s : Ev (Size w.center w.s b))
    (hx : Ev (x ∈ b.dom)) : Foot w (b.y x) :=
  ⟨m, _, h.sized s hx⟩

end Win

end

/-! ## Wide-chart symbol calculus -/

open Ep (kHost RI)
open Gauge

variable [Epoch]

/-- Two-tier derivative bounds for alignment maps. -/
structure Pulse (f : ℋ (X 4 → X 4)) (x : ℋ (X 4)) : Prop where
  low : ordinary.Drift kHost f x (fun _ => 1) 1
  high : K.g.Drift ⊤ f x (fun _ => RI) 1

lemma kHost_big [Ladder] : 100 ≤ kHost := by
  have a : 1000 ≤ Ep.root := by price
  unfold kHost; omega

section

lemma ri_lo : K.g.Dom (1 : ℋ ℝ) RI := by
  unfold RI Ep.σI; dominance only [Epoch.tiny_pos 100_000_000]

variable {f : ℋ (X 4 → X 4)} {x : ℋ (X 4)}

lemma Pulse.mild (h : Pulse f x) : Reverb.Mild K f x :=
  Reverb.mild_drift h.high (by dominance) fun _ => by unfold RI; dominance

/-- We can fit at equal costs after the squared cap. -/
lemma Pulse.fit [Ladder] {b : ℋ ℝ} (h : Pulse f x) (hb : K.g.Dom (RI^2) b) :
    K.g.Drift ⊤ f x (fun _ => b) b⁻¹ := by
  refine Drift.of_pd_top h.high.uc fun i => ?_
  exact (Reserve.from_drift (l := 0) h.low h.high ri_lo hb [i] (by simp)
    (by simpa using (by decide : 2 ≤ 100).trans kHost_big)).high.mono
    (by dominance only [hb, ri_lo])

lemma Pulse.fits [Ladder] {b : ℋ ℝ} (h : Pulse f x) (hb : K.g.Dom (RI^2) b) :
    K.g.Fits ⊤ f x (fun _ => b) (fun _ => b) :=
  (h.fit hb).fits fun _ => by dominance

private lemma pulse
    (lo : ordinary.Sym kHost (f-id) x (fun _ => 1) 1)
    (hi : K.g.Sym ⊤ (f-id) x (fun _ => RI) 1) : Pulse f x := by
  constructor
  · simpa [Pi.sub_apply] using (lo.drift.add Drift.id)
  · simpa [Pi.sub_apply] using (hi.drift.add (Drift.id.cost (fun _ => ri_lo)))

variable [Ground]

lemma pulse_φ (q : ℋ (X 4)) : Pulse φ q :=
  pulse (Ground.books.nice.maps.low_chart _) (Ground.books.nice.maps.high_chart _)

lemma pulse_ψ (x : ℋ (X 4)) : Pulse ψ x :=
  pulse (Ground.books.nice.maps.low_inv _) (Ground.books.nice.maps.high_inv _)

lemma pulse_raw (q : ℋ (X 4)) : Pulse chart q :=
  pulse (Ground.books.raw.maps.low_chart _) (Ground.books.raw.maps.high_chart _)

lemma pulse_raw_inv (x : ℋ (X 4)) : Pulse chartInv x :=
  pulse (Ground.books.raw.maps.low_inv _) (Ground.books.raw.maps.high_inv _)

lemma reverb_raw (q : ℋ (X 4)) : Reverb K φ q chart q :=
  Reverb.glue (pulse_φ q).mild (pulse_raw _).high.uc
    fun w => (Ground.books.smooth.chart q).bound w le_top

end

/-! ### Wide chart derivatives -/

namespace Win

/-- Gains per column in passing to wide coordinates. -/
def col [Cur] (w : Win) : X 4 := X.cons w.z (X.cons 1 (fun _ => Real.sqrt w.z))

omit [Epoch] in
private lemma slope (i : Fin 4) {y : ℋ (X 4)} {a : ℋ ℝ} {c : ℋ (X 4)} {P : Gauge} {r : ℋ ℝ}
    (h : P.Dom a (r * c i)) :
    P.Drift ⊤ (fun y : X 4 => a * y i) y c r := by
  refine Drift.of_linear (a • Axes.coord i) fun j => ?_
  by_cases e : i = j
  · subst j; simpa using h
  · simpa [e] using Dom.zero

variable {y : ℋ (X 4)} {w : ℋ Win}

lemma drift_point (w : ℋ Win) (y : ℋ (X 4)) :
    ordinary.Drift ⊤ w.point y w.col 1 := by
  apply Drift.pi
  intro i
  induction i using Fin.cases with
  | zero =>
    exact (Drift.const w.s).add (Drift.coord_self 1 (by simp only [one_mul]; exact .refl))
  | succ i =>
    induction i using Fin.cases with
    | zero => exact slope 0 (by simp only [one_mul]; exact .refl)
    | succ i =>
      exact (Drift.const (w.u i)).add (slope i.succ.succ (by simp only [one_mul]; exact .refl))

namespace Good
open scoped EvRW

variable [Ground] (h : Good w)
include h

lemma zsmall : ordinary.Dom w.z 1 := by
  dominance only [h.zthin, small_tail]

lemma col_dom (i : Fin 4) : ordinary.Dom (w.col i) 1 := by
  induction i using Fin.cases with
  | zero => exact h.zsmall
  | succ i =>
    induction i using Fin.cases with
    | zero => exact .refl
    | succ _ =>
      change ordinary.Dom (Real.sqrt w.z) 1
      dominance only [h.zsmall, h.zpos]

lemma drift_label (q : ℋ (X 4)) :
    ordinary.Drift ⊤ w.label q (fun _ => 1) w.z⁻¹ := by
  apply Drift.pi
  intro i
  induction i using Fin.cases with
  | zero => exact slope 1 (by simp only [mul_one]; exact .refl)
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      exact (Drift.coord_self 0 (by dominance only [h.zsmall, h.zpos])).sub (Drift.const w.s)
    | succ i =>
      change ordinary.Drift ⊤
        (fun p : X 4 => (Real.sqrt w.z)⁻¹ * (p i.succ.succ - w.u i)) _ _ _
      simp only [mul_sub]
      exact (slope i.succ.succ (by dominance only [h.zsmall, h.zpos])).sub (Drift.const _)

lemma point_val (hy : ordinary.Dom y 1) (i : Fin 3) :
    ordinary.Dom (w.point y i.succ) 1 := by
  induction i using Fin.cases with
  | zero =>
    change ordinary.Dom (w.z * y 0) 1
    dominance only [h.zsmall, component y 0, hy]
  | succ i =>
    change ordinary.Dom (w.offset y i) 1
    dominance only [h.offset_dom hy, small_tail, component (w.offset y) i]

omit [Ground] h in
private lemma com_rate (w : ℋ Win) (hy : ordinary.Dom y 1) (i : Fin 4) :
    let d : ℋ (X 4) := X.cons 1 (fun j => depth rates w.s (w.s + y 1) ^ (-wt rates j))
    ordinary.Dom (d i) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (d i) := by
  induction i using Fin.cases with
  | zero => exact ⟨.refl, .refl⟩
  | succ i =>
    simp only [depth_step, X.cons_succ]
    constructor <;> dominance only [step_dom hy, step_pos y]

lemma com_point (hy : ordinary.Dom y 1) :
    ordinary.Drift ⊤ (com focus rates w.s) (w.point y) (fun _ => 1) 1 :=
  ((com_fits _ _ _ (h.point_val hy)).cost_right (fun i => (com_rate w hy i).2)).drift_one

lemma uncom_align (hy : ordinary.Dom y 1) :
    ordinary.Drift ⊤ (uncom focus rates w.s) (w.align y) (fun _ => 1) 1 := by
  exact (uncom_drift _ _ _ fun i => by simpa [align] using h.point_val hy i).cost
    (fun i => (com_rate w hy i).1)

lemma drift_align (hy : ordinary.Dom y 1) :
    ordinary.Drift ⊤ w.align y w.col 1 :=
  (h.com_point hy).comp (drift_point w y).fits_one

lemma drift_unalign (hy : ordinary.Dom y 1) :
    ordinary.Drift ⊤ w.unalign (w.align y) (fun _ => 1) w.z⁻¹ :=
  (h.drift_label _).comp (h.uncom_align hy).fits_one

lemma event_low (hy : ordinary.Dom y 1) :
    ordinary.Drift kHost (Win.event w) y w.col 1 :=
  (pulse_φ _).low.comp ((h.drift_align hy).fits_one.lower le_top)

lemma event_high [Ladder] (hy : ordinary.Dom y 1) {b : ℋ ℝ} (hb : K.g.Dom (RI^2) b) :
    K.g.Drift ⊤ (Win.event w) y (fun i => w.col i * b) b⁻¹ := by
  have t : K.g.Drift ⊤ w.align y (fun i => w.col i * b) b⁻¹ :=
    (h.drift_align hy).of_ordinary.reprice (fun i => by dominance only [ri_lo, hb])
      (fun i => by dominance only [ri_lo, hb])
  exact ((pulse_φ _).fit hb).comp (t.fits fun i => by dominance)

lemma event_fits_low (hy : ordinary.Dom y 1) :
    ordinary.Fits kHost (Win.event w) y (fun _ => 1) (fun _ => 1) :=
  ((h.event_low hy).cost h.col_dom).fits_one

lemma event_fits [Ladder] (hy : ordinary.Dom y 1) {b : ℋ ℝ} (hb : K.g.Dom (RI^2) b) :
    K.g.Fits ⊤ (Win.event w) y (fun _ => b) (fun _ => b) := by
  apply Drift.fits (s := (b⁻¹ : ℋ ℝ)) _ (fun i => by dominance)
  exact (h.event_high hy hb).cost fun i => by dominance only [h.col_dom i]

lemma cjac [Ladder] (hy : ordinary.Dom y 1) :
    Reserve 20 (RI^2) (jac w.coord) (w.event y) w.z⁻¹ := by
  have d : ordinary.Drift ⊤ w.unalign (ψ (w.event y)) (fun _ => 1) w.z⁻¹ := by
    evrw [aligned_event w y]; exact h.drift_unalign hy
  have p := pulse_ψ (w.event y)
  exact Reserve.jacobian
    ((d.lower le_top).comp p.low.fits_one)
    (d.of_ordinary.comp p.high.fits_one)
    ri_lo Dom.refl ((by decide : 20+2 ≤ 100).trans kHost_big)

end Good

section Smooth
open Extensions
variable [Cur] (w : Win)

lemma point_smooth (y : X 4) : CAt ⊤ w.point y := by
  unfold point offset tail2
  refine (ContDiff.xcons ?_ (ContDiff.xcons ?_ ?_)).contDiffAt
  · exact contDiff_const.add (contDiff_apply ..)
  · exact contDiff_const.mul (contDiff_apply ..)
  · exact contDiff_const.add (contDiff_const.fun_smul X.contDiff_tail.xtail)

lemma label_smooth (y : X 4) : CAt ⊤ w.label y := by
  unfold label tail2
  refine (ContDiff.xcons ?_ (ContDiff.xcons ?_ ?_)).contDiffAt
  · exact contDiff_const.mul (contDiff_apply ..)
  · exact (contDiff_apply ..).sub contDiff_const
  · exact contDiff_const.fun_smul (X.contDiff_tail.xtail.sub contDiff_const)

lemma align_smooth (y : X 4) : CAt ⊤ w.align y :=
  (com_reg _ _ _ _).chain (w.point_smooth _)

lemma unalign_smooth (q : X 4) : CAt ⊤ w.unalign q :=
  (w.label_smooth _).chain (uncom_reg _ _ _ _)

end Smooth

variable [Ground]

lemma event_smooth (w : ℋ Win) : Ev (∀ y, CAt ⊤ w.event y) := by
  evt [Ground.books.smooth_chart] with s
  intro y
  exact (s _ (Set.mem_univ _)).chain (w.align_smooth _)

lemma coord_smooth (w : ℋ Win) : Ev (∀ x, CAt ⊤ w.coord x) := by
  evt [Ground.books.smooth_chartInv] with s
  intro x
  exact (w.unalign_smooth _).chain (s _ (Set.mem_univ _))

/-! ### Passing through a comoving shell -/

def swap : Equiv.Perm (Fin 4) := Equiv.swap 0 1

omit [Epoch] [Ground] in
lemma swap_screen (i : Fin 2) : swap i.succ.succ = i.succ.succ := by
  fin_cases i <;> rfl

section
omit [Ground]

variable [Cur] (w : Win) (a : ℝ)

/-- Row factor for the differential of `shell`. -/
def pitch : X 4 :=
  X.cons 1 (X.cons (a⁻¹ * w.z) (fun i => a⁻¹ ^ αs rates i * Real.sqrt w.z))

lemma affine (j : Fin 4) (y : X 4) :
    w.shell a y j = w.shell a 0 j + w.pitch a j * y (swap j) := by
  induction j using Fin.cases with
  | zero =>
    change _ = _ + _ * y 1
    simp [shell, pitch]
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      change a⁻¹ * (w.z * y 0) = a⁻¹ * (w.z * 0) + (a⁻¹ * w.z) * y 0
      ring
    | succ j =>
      rw [swap_screen]
      let r := a⁻¹ ^ αs rates j
      change r * (w.u j + Real.sqrt w.z * y j.succ.succ) =
        r * (w.u j + Real.sqrt w.z * 0) + r * Real.sqrt w.z * _
      ring

def shellLin : X 4 →L[ℝ] X 4 :=
  ContinuousLinearMap.pi fun j => w.pitch a j • Axes.coord (swap j)

lemma shell_eq_add :
    w.shell a = fun y => w.shell a 0 + w.shellLin a y := by
  funext y j
  exact w.affine a j y

lemma shell_smooth (y : X 4) : CAt ⊤ (w.shell a) y := by
  rw [w.shell_eq_add]
  exact (contDiff_const.add (w.shellLin a).contDiff).contDiffAt

lemma shell_jac (y : X 4) (j i : Fin 4) :
    jac (w.shell a) y j i = if i = swap j then w.pitch a j else 0 := by
  rw [w.shell_eq_add]
  unfold jac
  rw [((w.shellLin a).hasFDerivAt.const_add _).fderiv]
  change w.pitch a j * (Pi.single i 1 : X 4) (swap j) = _
  by_cases g : i = swap j
  · simp [g]
  · simp [g, Ne.symm g]

end

omit [Ground] in
lemma shell_fits {P : Gauge} {a : ℋ ℝ} {c d : ℋ (X 4)}
    (h : ∀ j, P.Dom (d j * w.pitch a j) (c (swap j))) :
    P.Fits ⊤ (w.shell a) y c d := by
  refine Fits.of_scaled (.of_ev (Ev.all (w.shell_smooth _ _))) fun j => ?_
  have l : P.Drift ⊤ (fun r : X 4 => (d j * w.pitch a j) * r (swap j)) y c 1 :=
    slope _ (by simpa using h j)
  refine ((Drift.const (d j * w.shell a 0 j)).add l).congr (Ev.all ?_)
  intro
  filter_upwards with r
  change d j * w.shell a r j = _
  rw [affine, mul_add, mul_assoc]

/-- At z-depth the comoving position stays bounded. -/
lemma Good.shell_z_pos (h : Good w) (hy : ordinary.Dom y 1) :
    ordinary.Dom (X.tail (w.shell w.z y)) 1 := by
  apply Dom.pi
  intro i
  induction i using Fin.cases with
  | zero =>
    change ordinary.Dom (w.z⁻¹ * (w.z * y 0)) 1
    dominance only [component y 0, hy]
  | succ i =>
    change ordinary.Dom (w.z⁻¹ ^ αs rates i * (w.u i + Real.sqrt w.z * y i.succ.succ)) 1
    have a : Ev (|w.u i| ≤ w.d ^ αs rates i) := Ev.all (wts.coord_le ..)
    have r : ordinary.Dom w.d w.z := by unfold z; dominance only [large]
    obtain ⟨lo, hi⟩ := wts i
    dominance only [a, r, h.zpos, h.zsmall, h.pos, lo, hi, component y i.succ.succ, hy]

lemma Good.pitch_z (h : Good w) (i : Fin 4) : ordinary.Dom (w.pitch w.z i) 1 := by
  induction i using Fin.cases with
  | zero => exact .refl
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      change ordinary.Dom (w.z⁻¹ * w.z) 1
      dominance
    | succ i =>
      change ordinary.Dom (w.z⁻¹ ^ αs rates i * Real.sqrt w.z) 1
      obtain ⟨lo, hi⟩ := wts i
      dominance only [lo, hi, h.zpos, h.zsmall]

lemma Good.shell_z_fits (h : Good w) (P : Gauge) (a : ℋ ℝ) (y : ℋ (X 4)) :
    P.Fits ⊤ (w.shell w.z) y (fun _ => a) (fun _ => a) :=
  shell_fits fun i => by dominance only [h.pitch_z i]

section Box

/-- Depth parameter to connect with the comoving box based on a point:
depth there, transported back to s (`box_eq`). -/
def boxD [Cur] (w : Win) (y : X 4) (L : ℝ) :=
  depth rates ((drum L).offset (w.align y)) w.s

omit [Ground] in
lemma boxPt [Cur] (w : Win) (y : X 4) (L : ℝ) :
    (drum L).boxPt (w.align y) = w.shell (w.boxD y L) y :=
  (w.shell_ref _ _).symm

omit [Ground] in
lemma boxMap [Cur] (w : Win) (y y' : X 4) (L : ℝ) :
    (drum L).boxMap (w.align y) (w.shell (w.boxD y L) y') = w.align y' := by
  rw [boxD, shell_ref]
  exact com_uncom ..

variable (L : ℝ) (h : Good w) (hy : ordinary.Dom y 1)
include h hy

lemma Good.box_eq : Ev (w.boxD y L * step y = dep (w.align y)) := by
  evt [(h.aligned hy).dep_pos] with p
  rw [boxD, ← depth_shift]
  exact (atQ (w.align y)).depth_ref p

lemma Good.box_lo : ordinary.Dom w.d (w.boxD y L) := by
  dominance only [h.box_eq L hy, (step_dom hy).1, (h.aligned hy).dep_dom.2]

lemma Good.box_fits {c a : ℋ ℝ} (r : K.g.Dom (a * w.d ^ (0.4 : ℝ)) c) :
    K.g.Fits ⊤ (w.shell (w.boxD y L)) y
      (X.cons a (fun _ => c)) (X.cons c (fun _ => a)) := by
  apply shell_fits
  intro i
  induction i using Fin.cases with
  | zero =>
    change K.g.Dom (c * 1) c
    dominance
  | succ i =>
    have p : Ev (0 < w.boxD y L) := Ev.all (depth_pos ..)
    have t : K.g.Dom w.z w.d := by
      unfold z
      dominance only [rims.widthMag]
    induction i using Fin.cases with
    | zero =>
      change K.g.Dom (a * ((w.boxD y L)⁻¹ * w.z)) a
      dominance only [t, h.box_lo L hy]
    | succ i =>
      simp only [swap_screen]
      change K.g.Dom (a * ((w.boxD y L)⁻¹ ^ αs rates i * Real.sqrt w.z)) c
      dominance only [h.spread p (h.box_lo L hy) i, r]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull a symbol estimate through that box. The screen slope of `shell`
converts the fast cost a to the soft cost c, leaving a only in the new
longitudinal direction. -/
lemma Good.unbox {f : ℋ (X 4 → E)} {c a s : ℋ ℝ}
    (raw : K.g.Sym ⊤ (f ∘ (drum L).boxMap (w.align y))
      ((drum L).boxPt (w.align y)) (X.cons c (fun _ => a)) s)
    (r : K.g.Dom (a * w.d ^ (0.4 : ℝ)) c) :
    K.g.Sym ⊤ (f ∘ w.align) y (X.cons a (fun _ => c)) s := by
  simp only [boxPt] at raw
  simpa only [Function.comp_def, boxMap] using raw.comp (h.box_fits L hy r)

end Box

/-! ### Depth symbol -/

namespace Good

variable (h : Good w) (hy : ordinary.Dom y 1)
include h hy

omit h hy in
private lemma offset_depth [Cur] (w : Win) (y : X 4) :
    dep (w.align y) = step y * rho rates (w.offset y) := by
  rw [dep, θ_align, wts.rho_adil (show 0 ≤ step y from (Real.exp_pos _).le)]

omit h [Ground] in
lemma step_sym : ordinary.Sym ⊤ step y (fun _ => 1) 1 :=
  Drift.exp (slope 1 (by dominance)) (step_dom hy).1

omit [Ground] h in
lemma v_sym (w : ℋ Win) :
    ordinary.Sym ⊤ (v ∘ w.align) y (fun _ => 1) w.z := by
  simp only [Function.comp_def, v_align]
  have z : ordinary.Sym ⊤ (fun y => w.z * y 0) y (fun _ => 1) w.z :=
    (slope 0 (by dominance)).sym (by dominance only [component y 0, hy])
  exact ((step_sym hy).mul z).mono (by dominance)

lemma dep_sym :
    ordinary.Sym ⊤ (dep ∘ w.align) y (fun _ => 1) w.d := by
  have d : ordinary.Dom w.d 1 := by dominance only [h.thin, small_tail]
  have eq : Ev (dep (w.align y) = step y * rho rates (w.offset y)) :=
    Ev.all (offset_depth ..)
  obtain ⟨a, b⟩ := (h.aligned hy).dep_dom
  obtain ⟨c, e⟩ := step_dom hy
  have u : ordinary.Dom (rho rates (w.offset y)) w.d := by dominance only [eq, a, e]
  have l : ordinary.Dom w.d (rho rates (w.offset y)) := by dominance only [eq, b, c]
  have p : Ev (0 < rho rates (w.offset y)) := by
    have hn : Ev (0 ≤ rho rates (w.offset y)) := Ev.all (wts.rho_nonneg _)
    dominance only [hn, l, h.pos]
  have r := wts.sym_rho ordinary 1 (p.mono fun t => wts.rho_pos.mp t)
  simp only [Real.rpow_one] at r
  have g : ordinary.Sym ⊤ (rho rates ∘ w.offset) y (fun _ => 1) w.d := by
    refine (r.comp (Fits.of_coord fun i => ⟨Real.sqrt w.z, ?_, ?_⟩)).mono u
    · exact (Drift.const (w.u i)).add (slope i.succ.succ (by dominance))
    · dominance only [h.spread p l i, p, h.pos, d]
  simp only [Function.comp_def, offset_depth]
  exact ((step_sym hy).mul g).mono (by dominance)

end Good

end Win

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
