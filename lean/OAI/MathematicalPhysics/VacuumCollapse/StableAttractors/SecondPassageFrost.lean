module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLag
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Finite-window comparisons for Passage

Foundation for the Passage arguments. `World` is our abbreviation for
the bi-attractor condition on a pair of metrics with horizons. `Gen`
keeps track of an individual phase on a generator of either horizon.

`Frost` packages the base ray comparisons to a limiting world as seen
around a drifting anchor in time (one "freeze"), with no derivative
comparison for the flow. We collect common corollaries of the Sixth
APIs: gap inequalities (avoiding the radius-zero discontinuity);
transfer of segment and exit tests; trajectories through chart change.

Also conveniences for nonstandard calculus:
* chainable operations on `Cv` (here with suffix C);
* `time_before`, `time_after`: finite limit versus infinite separation;
* `cv_projective`: establish a limit by homogeneity;
* `CvD` at the end: compare derivatives over drifting basepoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set

open Cyl Ray Filter Topology

namespace Cv

section Core
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  {x y : ℋ E} {x₀ y₀ : E} {z : ℋ F} {z₀ : F} {p : ℋ (E × F)} {p₀ : E × F}

lemma pairC (h : Cv x x₀) (k : Cv z z₀) : Cv (x, z) (x₀, z₀) := h.prodMk_nhds k

lemma fstC (h : Cv p p₀) : Cv p.1 p₀.1 := h.post continuous_fst.continuousAt

lemma sndC (h : Cv p p₀) : Cv p.2 p₀.2 := h.post continuous_snd.continuousAt

lemma neC [T1Space E] (h : Cv x x₀) {a : E} (ha : x₀ ≠ a) : Ev (x ≠ a) :=
  h.ev (eventually_ne_nhds ha)

lemma eqC [T2Space E] (h : Cv x x₀) (k : Cv y y₀) (he : Ev (x = y)) : x₀ = y₀ :=
  tendsto_nhds_unique (h.congr_ev he) k

lemma eq_constC [T2Space E] (h : Cv x x₀) (he : Ev (x = y₀)) : x₀ = y₀ :=
  h.eqC cv_const he

lemma constC (x : E) : Cv x x := cv_const

end Core

section Real
variable {x y : ℋ ℝ} {x₀ y₀ : ℝ}

lemma ltC (h : Cv x x₀) (k : Cv y y₀) (hl : x₀ < y₀) : Ev (x < y) :=
  h.eventually_lt k hl

lemma leC (h : Cv x x₀) (k : Cv y y₀) (he : Ev (x ≤ y)) : x₀ ≤ y₀ :=
  le_of_tendsto_of_tendsto h k he

lemma gt_constC (h : Cv x x₀) (hl : y₀ < x₀) : Ev (y₀ < x) := ltC cv_const h hl

lemma lt_constC (h : Cv x x₀) (hl : x₀ < y₀) : Ev (x < y₀) := h.ltC cv_const hl

lemma posC (h : Cv x x₀) (hl : 0 < x₀) : Ev (0 < x) := h.gt_constC hl

lemma mulC (h : Cv x x₀) (k : Cv y y₀) : Cv (x * y) (x₀ * y₀) := h.mul k

lemma divC (h : Cv x x₀) (k : Cv y y₀) (hn : y₀ ≠ 0) : Cv (x / y) (x₀ / y₀) := h.div k hn

lemma invC (h : Cv x x₀) (hn : x₀ ≠ 0) : Cv (x⁻¹) (x₀⁻¹) := h.inv₀ hn

lemma absC (h : Cv x x₀) : Cv |x| |x₀| := h.abs

end Real

section Normed
variable {E : Type*} [NormedAddCommGroup E] {x y : ℋ E} {x₀ y₀ : E}

lemma normC (h : Cv x x₀) : Cv ‖x‖ ‖x₀‖ := h.norm

lemma distC (h : Cv x x₀) (k : Cv y y₀) : Cv (dist x y) (dist x₀ y₀) := h.dist k

lemma addC (h : Cv x x₀) (k : Cv y y₀) : Cv (x + y) (x₀ + y₀) := h.add k

lemma subC (h : Cv x x₀) (k : Cv y y₀) : Cv (x - y) (x₀ - y₀) := h.sub k

lemma negC (h : Cv x x₀) : Cv (-x) (-x₀) := h.neg

lemma smulC [NormedSpace ℝ E] {s : ℋ ℝ} {s₀ : ℝ}
    (h : Cv s s₀) (k : Cv x x₀) : Cv (s • x) (s₀ • x₀) := h.smul k

lemma nearC (h : Cv x x₀) (he : Cv (y - x) 0) : Cv y x₀ := by
  simpa only [sub_add_cancel, zero_add] using he.addC h

lemma dist_zeroC (h : Cv x x₀) (k : Cv (dist y x) 0) : Cv y x₀ :=
  h.congr_dist (k.congr_ev (Ev.all (dist_comm ..)))

lemma sub_centerC {B : ℋ E} (h : Cv (x - B) x₀) (k : Cv (y - B) y₀) :
    Cv (x - y) (x₀ - y₀) := by
  simpa only [sub_sub_sub_cancel_right] using h.subC k

end Normed

section Time
variable {t u v B : ℋ ℝ} {t₀ u₀ : ℝ}

lemma zero_centerC (x : ℝ) : Cv (x - 0) x := by simpa only [sub_zero] using Cv.constC x

lemma elapsedC {B t u : ℋ ℝ} {r s : ℝ} (hu : Cv (u - B) r) (ht : Cv (t - u) s) :
    Cv (t - B) (s + r) :=
  (ht.addC hu).congr_ev (Ev.all (sub_add_sub_cancel ..))

lemma lt_centerC (h : Cv (t - B) t₀) (k : Cv (u - B) u₀) (hl : t₀ < u₀) : Ev (t < u) := by
  simpa only [sub_lt_sub_iff_right] using h.ltC k hl

lemma le_centerC (h : Cv (t - B) t₀) (k : Cv (u - B) u₀) (he : Ev (t ≤ u)) : t₀ ≤ u₀ :=
  h.leC k (by simpa only [sub_le_sub_iff_right] using he)

lemma betweenC (h : Cv (t - B) t₀) (k : Cv (u - B) u₀) (he : Ev (v ∈ Icc t u)) :
    ∃ v₀ ∈ Icc t₀ u₀, Cv (v - B) v₀ := by
  have hb : Ev (v - B ∈ Icc (t₀ - 1) (u₀ + 1)) := by
    evt [he, h.gt_constC (sub_one_lt _), k.lt_constC (lt_add_one _)] with hv h₁ h₂
    exact ⟨h₁.le.trans (sub_le_sub_right hv.1 _), (sub_le_sub_right hv.2 _).trans h₂.le⟩
  obtain ⟨v₀, -, hv⟩ := exists_cv_mem isCompact_Icc hb
  exact ⟨_, ⟨h.le_centerC hv (he.mono fun e => e.1), hv.le_centerC k (he.mono fun e => e.2)⟩, hv⟩

lemma uIccC (h : Cv (t - B) t₀) (k : Cv (u - B) u₀) (he : Ev (v ∈ uIcc t u)) :
    ∃ v₀ ∈ uIcc t₀ u₀, Cv (v - B) v₀ := by
  simp only [uIcc_eq_union, mem_union] at he ⊢
  rcases Ev.or_iff.mp he with e | e
  · obtain ⟨v₀, m, hv⟩ := h.betweenC k e
    exact ⟨_, .inl m, hv⟩
  · obtain ⟨v₀, m, hv⟩ := k.betweenC h e
    exact ⟨_, .inr m, hv⟩

end Time

section Ray
variable {n : ℕ} {x y : ℋ (X n)} {x₀ y₀ : X n}
  {t : ℋ ℝ} {t₀ : ℝ} {p : ℋ (Phase n)} {p₀ : Phase n}

lemma lenC (h : Cv x x₀) : Cv (len x) (len x₀) := h.post continuous_len.continuousAt

lemma angC (h : Cv x x₀) (hn : x₀ ≠ 0) : Cv (ang x) (ang x₀) := h.post (continuousAt_ang hn)

lemma dotC (h : Cv x x₀) (k : Cv y y₀) : Cv (x ⬝ᵥ y) (x₀ ⬝ᵥ y₀) :=
  ((h.pairC k).post (continuous_fst.dotProduct continuous_snd).continuousAt :)

lemma coordC (h : Cv x x₀) (i : Fin n) : Cv (x i) (x₀ i) :=
  h.post (continuous_apply i).continuousAt

lemma consC (h : Cv t t₀) (k : Cv x x₀) : Cv (X.cons t x) (X.cons t₀ x₀) :=
  ((h.pairC k).post X.continuous_cons.continuousAt :)

lemma tailC {w : ℋ (X (n + 1))} {w₀ : X (n + 1)} (h : Cv w w₀) :
    Cv (X.tail w) (X.tail w₀) := h.post X.continuous_tail.continuousAt

lemma freqC (h : Cv p p₀) : Cv (freq p) (freq p₀) := h.sndC.lenC

lemma dirC (h : Cv p p₀) (hn : p₀.2 ≠ 0) : Cv (dir p) (dir p₀) :=
  h.fstC.pairC (h.sndC.angC hn)

lemma dilC (h : Cv t t₀) (k : Cv p p₀) : Cv (dil t p) (dil t₀ p₀) :=
  k.fstC.pairC (h.smulC k.sndC)

end Ray
end Cv

namespace Passage
open scoped Price

/-! ### Projective compactness -/

lemma exists_cv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {x : ℋ E} (hn : Ev (x ≠ 0)) :
    ∃ v : E, v ≠ 0 ∧ Cv (‖x‖⁻¹ • x) v := by
  have h : Ev (‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1) := by
    evt [hn] with hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨v, hv, cv⟩ := exists_cv_mem (isCompact_sphere _ _) h
  refine ⟨v, ?_, cv⟩
  rintro rfl
  simp at hv

/-- Identify a limit through testing against bounded rescalings. -/
lemma cv_projective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {x : ℋ E} {a : E}
    (h : ∀ {r : ℋ ℝ} {b : ℝ} {z : E}, Cv r b → Cv (r • x) z → z = b • a) :
    Cv x a := by
  let y : ℋ (E × ℝ) := (x, 1)
  let r : ℋ ℝ := ‖y‖⁻¹
  have hn : Ev (y ≠ 0) := .all (fun e => one_ne_zero (congrArg Prod.snd e))
  obtain ⟨⟨z, b⟩, ne, c⟩ := exists_cv_norm hn
  have cb : Cv r b := c.sndC.congr_ev (.all (mul_one _))
  have cx : Cv (r • x) z := c.fstC
  obtain rfl := h cb cx
  have nb : b ≠ 0 := by
    rintro rfl
    exact ne (Prod.ext (zero_smul ..) rfl)
  have lim := (cb.invC nb).smulC cx
  rw [inv_smul_smul₀ nb] at lim
  exact lim.congr_ev ((cb.neC nb).mono fun nr => inv_smul_smul₀ nr _)

/-! ### Time trichotomy -/

lemma time_cases (t u : ℋ ℝ) :
    (∃ r, Cv (t - u) r) ∨ Follows (t - u) atBot ∨ Follows (u - t) atBot := by
  by_cases h : ∀ a, Ev (t - u ≤ a)
  · exact .inr (.inl (tendsto_atBot.2 h))
  by_cases h' : ∀ b, Ev (u - t ≤ b)
  · exact .inr (.inr (tendsto_atBot.2 h'))
  obtain ⟨a, ha⟩ := not_forall.mp h
  obtain ⟨b, hb⟩ := not_forall.mp h'
  have k : Ev (t - u ∈ Icc a (-b)) := by
    evt [Ev.not_iff.mpr ha, Ev.not_iff.mpr hb] with ha hb
    price only [ha, hb]
  obtain ⟨r, _, hr⟩ := exists_cv_mem isCompact_Icc k
  exact .inl ⟨_, hr⟩

section
variable {B t u v : ℋ ℝ} {r : ℝ}

lemma bot_lt (h : Follows (t - u) atBot) : Ev (t < u) := by
  simpa only [sub_neg] using h.ev (eventually_lt_atBot 0)

lemma bot_left (h : Follows (u - v) atBot) (k : Cv (u - t) r) :
    Follows (t - v) atBot := by
  simpa only [← sub_eq_add_neg, sub_sub_sub_cancel_left] using h.atBot_add k.negC

lemma bot_right (h : Follows (t - u) atBot) (k : Cv (v - u) r) :
    Follows (t - v) atBot := by
  simpa only [← sub_eq_add_neg, sub_sub_sub_cancel_right] using h.atBot_add k.negC

lemma bot_right' (h : Follows (t - u) atBot) (k : Cv (u - v) r) :
    Follows (t - v) atBot :=
  bot_right h (k.negC.congr_ev (Ev.all (neg_sub _ _)))

lemma time_before (hu : Cv (u - B) r) (he : Ev (t ≤ u)) :
    (∃ s, Cv (t - B) s) ∨ Follows (t - B) atBot := by
  rcases time_cases t B with h | h | h
  · exact .inl h
  · exact .inr h
  · have k := bot_lt (bot_left h ((hu.negC).congr_ev (Ev.all (neg_sub _ _))))
    exact (Ev.not_iff.mp (k.mono fun h => not_le_of_gt h) he).elim

lemma time_after (hu : Cv (u - B) r) (he : Ev (u ≤ t)) :
    (∃ s, Cv (t - B) s) ∨ Follows (t - B) atTop := by
  rcases time_cases t B with h | h | h
  · exact .inl h
  · have k := bot_lt (bot_right h hu)
    exact (Ev.not_iff.mp (k.mono fun h => not_le_of_gt h) he).elim
  · right
    exact tendsto_neg_atBot_iff.mp (by simpa only [neg_sub] using h)

end

/-! ### Bi-attractor conveniences -/

/-- A pair of metrics and horizons forming two attractors. -/
abbrev World := BiAttractor

namespace World
variable {g : Pair} {h : Side → Horizon} (w : World g h)
include w

lemma good3 : Cyl.Good 3 g := w.good.of_le (by decide)

lemma side (s : Side) : GoodSide 10 s (g s) := (w.attractor s).good

lemma side3 (s : Side) : GoodSide 3 s (g s) := (w.side s).of_le (by decide)

lemma side2 (s : Side) : GoodSide 2 s (g s) := (w.side s).of_le (by decide)

lemma hor (s : Side) : IsHorizon 10 s (g s) univ (h s) := (w.attractor s).horizon

lemma hor2 (s : Side) : IsHorizon 2 s (g s) univ (h s) := (w.hor s).of_le (by decide)

variable {u t : ℝ} {z : Phase 3}

lemma backward (hx : len z.1 ≤ 1) (hn : z.2 ≠ 0) (ht : t ≤ u) :
    Segment (g .inner) u t z (tube 1) := by
  apply (w.side .inner).segment (by decide) hn hx
  simpa only [Side.sign, neg_one_mul, neg_nonneg, sub_nonpos] using ht

lemma same (s : Side) (hx : len z.1 ≤ 1) (hn : z.2 ≠ 0) :
    Segment (g s) u u z (tube 1) :=
  (w.side s).segment (by decide) hn hx (by rw [sub_self, mul_zero])

lemma barrier (ht : u ≤ t)
    (seg : Segment (g .inner) u t z (tube 1)) (ha : 0 ≤ gap (h .inner) (event u z)) :
    0 ≤ gap (h .inner) (event t (flow (g .inner) 0 u t z)) := by
  have hg : GoodSide 1 _ _ := (w.side .inner).of_le (by decide)
  have k := ((w.hor .inner).of_le (by decide)).barrier_le hg
    (le_segment hg.regular ht seg)
  simp only [Side.sign, neg_one_mul, neg_nonpos] at k
  exact k ha

end World

/-- Phase on a generator, with arbitrary positive frequency. -/
structure Gen (g : Pair) (h : Side → Horizon) (s : Side) (u : ℝ) (z : Phase 3) : Prop where
  world : World g h
  on : (u, dir z) ∈ horSet s (h s)

namespace Gen
variable {g : Pair} {h : Side → Horizon} {s : Side} {u : ℝ} {z : Phase 3}
  (a : Gen g h s u z)
include a

lemma lift : horLift s (h s) u z.1 = dir z :=
  (a.world.hor s).lift_eq (mem_univ _) a.on

lemma zero : gap (h s) (event u z) = 0 := by
  obtain ⟨θ, hθ, e⟩ := a.on
  change dir z = _ at e
  change gap (h s) (event u (dir z)) = 0
  rw [e]
  exact (a.world.hor s).gap_lift (mem_univ _) (ne_zero_of_mem_shell hθ)

lemma range : len z.1 ∈ Ioo 0.24 0.26 :=
  (a.world.hor s).rad_mem (x := event u z) (mem_univ _) a.zero

lemma lt : len z.1 < 1 := a.range.2.trans (by norm_num)

lemma pos : 0 < len z.1 := lt_trans (by norm_num) a.range.1

lemma fst : z.1 ≠ 0 := len_pos.mp a.pos

lemma snd : z.2 ≠ 0 := by
  have e := (a.world.hor s).freq_lift (by decide) (mem_univ u) a.fst
  rw [a.lift] at e
  intro hz
  have hn : (dir z).2 ≠ 0 := freq_pos.mp (e.symm ▸ zero_lt_one)
  apply hn
  change _ • z.2 = 0
  rw [hz, smul_zero]

lemma freqPos : 0 < freq z := freq_pos.mpr a.snd

lemma to_dil {b : ℝ} (hb : 0 < b) : Gen g h s u (dil b z) :=
  ⟨a.world, by rw [dir_dil hb]; exact a.on⟩

lemma to_dir : Gen g h s u (dir z) := a.to_dil (inv_pos.mpr a.freqPos)

lemma seg (t : ℝ) : Segment (g s) u t z (tube 1) := by
  have m := (a.world.hor2 s).segment_lift (a.world.side2 s) u t a.fst
  rw [a.lift] at m
  simpa only [dil_dir] using m.to_dil a.freqPos

lemma along (t : ℝ) : Gen g h s t (flow (g s) 0 u t z) := by
  have e := (a.world.hor2 s).dflow_mem (a.world.side2 s) a.on t
  rw [(a.seg t).flows.dflow_dir] at e
  exact ⟨a.world, e⟩

lemma proj : Projects 2 (fastPlane s (g s) (h s) u z) :=
  (a.world.attractor s).nonfocal_fast a.snd a.on

lemma lag : IsLag z (fastPlane s (g s) (h s) u z) :=
  (a.world.attractor s).isLag_fast u a.lt.le a.snd

lemma vert {t : ℝ} (hne : t ≠ u) : Projects 2 (prop (g s) u t z vertPlane) := by
  apply a.lag.disconjugate (a.seg t).flows hne.symm
  intro b _
  rw [(a.world.attractor s).prop_fast (a.seg b)]
  exact (a.along b).proj

lemma nonfocal : Nonfocal z (fastPlane s (g s) (h s) u z) :=
  (a.lag.nonfocal_iff a.snd).mpr a.proj

lemma ang_normal : ang (X.tail (normal s (h s) (event u z))) = ang z.2 := by
  have hx : horPos (h s) u z.1 = z.1 := congrArg Prod.fst a.lift
  have hp := congrArg Prod.snd a.lift
  simp only [horLift, hx] at hp
  exact hp

lemma prop_normal :
    ∃ b : ℝ, 0 < b ∧ X.tail (normal s (h s) (event u z)) = b • z.2 := by
  let n := X.tail (normal s (h s) (event u z))
  have hn : n ≠ 0 := (a.world.hor s).normal_ne (by decide) (mem_univ _) a.pos
  refine ⟨len n * (freq z)⁻¹, mul_pos (len_pos.mpr hn) (inv_pos.mpr a.freqPos), ?_⟩
  rw [mul_smul]
  change n = _ • ang z.2
  rw [← a.ang_normal]
  exact (len_smul_ang n).symm

end Gen

/-! ### Frost comparisons -/

/-- Anchor on outer side is the negative of the one on inner side. -/
abbrev center (s : Side) (B : ℝ) : ℝ := if s = .inner then B else -B

/-- Pair of finite-window comparisons with common anchor. -/
structure Frost (g₀ : Pair) (h₀ : Side → Horizon) (g : ℋ Pair)
    (h : ℋ (Side → Horizon)) (B : ℋ ℝ) : Prop where
  base : World g₀ h₀
  worlds : Ev (World g h)
  ray (s) : RayCmp (g s) (center s B) (g₀ s)

namespace Frost
variable {g₀ : Pair} {h₀ : Side → Horizon} {g : ℋ Pair}
  {h : ℋ (Side → Horizon)} {B : ℋ ℝ} (f : Frost g₀ h₀ g h B)
include f

lemma good3 : Ev (Cyl.Good 3 g) := f.worlds.mono fun w => w.good3

variable (s : Side)

lemma side2 : Ev (GoodSide 2 s (g s)) := f.worlds.mono fun w => w.side2 s

lemma hor2 : Ev (IsHorizon 2 s (g s) univ (h s)) := f.worlds.mono fun w => w.hor2 s

variable {t u : ℋ ℝ} {t₀ u₀ : ℝ} {x : ℋ (X 3)} {x₀ : X 3}

section Height
variable (ht : Cv (t - center s B) t₀) (hx : Cv x x₀)
include ht hx

lemma cv_lift (hn : x₀ ≠ 0) :
    Cv (horLift s (h s) t x) (horLift s (h₀ s) t₀ x₀) :=
  (f.ray s).cv_lift (f.base.hor2 s) (f.base.attractor s).attracts
    (f.side2 s) (f.hor2 s) ht hx hn

lemma cv_height (hn : x₀ ≠ 0) :
    Cv (h s (X.cons t x)) (h₀ s (X.cons t₀ x₀)) := by
  rw [← (f.base.hor s).len_pos_eq (mem_univ _) hn]
  apply (f.cv_lift s ht hx hn).fstC.lenC.congr_ev
  evt [f.worlds, hx.neC hn] with w ne
  exact (w.hor s).len_pos_eq (mem_univ _) ne

lemma cv_gap (hn : x₀ ≠ 0) :
    Cv (gap (h s) (X.cons t x)) (gap (h₀ s) (X.cons t₀ x₀)) :=
  hx.lenC.subC (f.cv_height s ht hx hn)

lemma gap_nonpos {ε : ℋ ℝ} (he : Cv ε 0)
    (hg : Ev (gap (h s) (X.cons t x) ≤ ε)) : gap (h₀ s) (X.cons t₀ x₀) ≤ 0 := by
  by_cases hn : x₀ = 0
  · subst x₀
    change len (0 : X 3) - _ ≤ 0
    rw [len_zero, (f.base.hor s).axis]
    norm_num
  exact (f.cv_gap s ht hx hn).leC he hg

lemma gap_neg {ε : ℋ ℝ} (he : Cv ε 0) (hg : gap (h₀ s) (X.cons t₀ x₀) < 0) :
    Ev (gap (h s) (X.cons t x) < ε) := by
  by_cases hn : x₀ = 0
  · subst x₀
    evt [f.worlds, hx.lenC.lt_constC (y₀ := 0.1) (by rw [len_zero]; norm_num),
      he.gt_constC (y₀ := -0.1) (by norm_num)] with w ha hb
    change len x - _ < ε
    have r := (w.hor s).range (X.cons t x) (mem_univ _)
    price only [r, ha, hb]
  exact (f.cv_gap s ht hx hn).ltC he hg

lemma gap_nonneg {ε : ℋ ℝ} (he : Cv ε 0)
    (hg : Ev (ε ≤ gap (h s) (X.cons t x))) : 0 ≤ gap (h₀ s) (X.cons t₀ x₀) := by
  by_contra! hn
  apply Ev.const_iff.mp
  evt [hg, f.gap_neg s ht hx he hn] with hg hlt
  exact not_lt_of_ge hg hlt

end Height

variable {z : ℋ (Phase 3)} {z₀ : Phase 3}

section Through
variable (hu : Cv (u - B) u₀) (hz : Cv z z₀) (he : Exits g₀ u₀ z₀)
include hu hz he

lemma exits : Ev (Exits g u z) :=
  he.ev f.good3 f.base.good3 hu hz (f.ray .inner)

lemma cv_endTime :
    Cv (endTime g u z - B) (endTime g₀ u₀ z₀) :=
  he.cv_rim f.good3 f.base.good3 hu hz (f.ray .inner) (by constructor <;> norm_num)

lemma cv_birth :
    Cv (birth g u z - center .outer B) (birth g₀ u₀ z₀) := by
  apply (he.cv_birth f.good3 f.base.good3 hu hz (f.ray .inner)).congr_ev
  evt []
  exact (sub_neg_eq_add _ _).symm

lemma cv_through (ht : Cv (t - center s B) t₀) (hw : Ev (Window g s u t z)) :
    Window g₀ s u₀ t₀ z₀ ∧ Cv (through g s u t z) (through g₀ s u₀ t₀ z₀) :=
  he.cv_through f.good3 f.base.good3 hu hz (f.ray .inner) (f.ray .outer) ht hw

end Through

section Segment
variable (hu : Cv (u - center s B) u₀) (hz : Cv z z₀) (ht : Cv (t - center s B) t₀)
include hu hz ht

lemma segment (hn : z₀.2 ≠ 0) (hs : Ev (Segment (g s) u t z (tube 1))) :
    Segment (g₀ s) u₀ t₀ z₀ (tube 1) :=
  ((f.ray s).segment_full hu ht hz hn hs).1

lemma cv_flow (hn : z₀.2 ≠ 0) (hs : Ev (Segment (g s) u t z (tube 1))) :
    Cv (flow (g s) 0 u t z) (flow (g₀ s) 0 u₀ t₀ z₀) :=
  ((f.ray s).segment_full hu ht hz hn hs).2.1

omit f hu hz ht in
lemma inside {g : GField} (hg : GoodSide 2 s g) {a b v : ℝ} {z : Phase 3}
    (hs : Segment g a b z (tube 1)) (ha : len z.1 < 1) (hb : len (flow g 0 a b z).1 < 1)
    (hv : v ∈ uIcc a b) : len (flow g 0 a v z).1 < 1 := by
  by_cases hva : v = a
  · simpa only [hva, flow_self] using ha
  by_cases hvb : v = b
  · simpa only [hvb] using hb
  by_cases h : 0 < s.sign * (v - a)
  · exact hg.ends_inside h (hs.mono hv)
  rw [← hs.flows.flow_change (hs.mono hv).flows]
  refine hg.ends_inside ?_ (hs.change (hs.mono hv))
  rcases mem_uIcc.mp hv with k | k <;> cases s <;>
    simp only [Side.sign] at h ⊢ <;> price only [h, k, hva, hvb]

/-- Transfer of segments between interior points (strict endpoints). -/
lemma segment_ev (hs : Segment (g₀ s) u₀ t₀ z₀ (tube 1))
    (ha : len z₀.1 < 1) (hb : len (flow (g₀ s) 0 u₀ t₀ z₀).1 < 1) :
    Ev (Segment (g s) u t z (tube 1)) := by
  have hn : z₀.2 ≠ 0 := freq_pos.mp hs.flows.freq_start
  by_contra hf
  have rim : Ev (∃ v ∈ uIcc u t, Segment (g s) u v z (tube 1) ∧
      len (flow (g s) 0 u v z).1 = 1) := by
    evt [Ev.not_iff.mpr hf, f.side2 s, hz.fstC.lenC.lt_constC ha, hz.sndC.neC hn]
      with hf hg hx hp
    exact hg.failure_rim hx.le hp hf
  obtain ⟨v, he⟩ := Ev.exists_iff.mp rim
  simp only [Ev.and_iff] at he
  obtain ⟨v₀, hmem, hv⟩ := hu.uIccC ht he.1
  have eq := (f.cv_flow s hu hz hv hn he.2.1).fstC.lenC.eq_constC he.2.2
  exact (inside s (f.base.side2 s) hs ha hb hmem).ne eq

lemma small_ev (he : t₀ = u₀) (ha : len z₀.1 < 1) (hn : z₀.2 ≠ 0) :
    Ev (Segment (g s) u t z (tube 1)) := by
  subst t₀
  exact f.segment_ev s hu hz ht (f.base.same s ha.le hn) ha (by rwa [flow_self])

end Segment
end Frost

/-! ### First-order moving-base calculus

`CvJet` already works at moving base points in source (e.g., after an
unlimited time shift). `CvD` lets **values** drift too: keep just
convergence of the derivative. This allows composing with no shifting,
including simple reindexing by projection.
-/

section CvD
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- C¹ convergence at a point, ignoring translations in source and target. -/
structure CvD (f : ℋ (E → F)) (x : ℋ E) (f₀ : E → F) (x₀ : E) : Prop where
  reg : Ev (CAt 1 f x)
  reg₀ : CAt 1 f₀ x₀
  cv : Cv (fderiv ℝ f x) (fderiv ℝ f₀ x₀)

namespace CvD
variable {x : ℋ E} {x₀ : E} {f : ℋ (E → F)} {f₀ : E → F}

lemma diff (h : CvD f x f₀ x₀) : Ev (DifferentiableAt ℝ f x) :=
  h.reg.mono fun m => m.differentiableAt (by decide)

lemma diff₀ (h : CvD f x f₀ x₀) : DifferentiableAt ℝ f₀ x₀ :=
  h.reg₀.differentiableAt (by decide)

lemma apply (h : CvD f x f₀ x₀) {v : ℋ E} {v₀} (hv : Cv v v₀) :
    Cv (fderiv ℝ f x v) (fderiv ℝ f₀ x₀ v₀) :=
  h.cv.clm_apply hv

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet.toCvD {ι : Type} [Axes E ι] [Fintype ι] (h : CvJet 1 f x f₀ x₀) :
    CvD f x f₀ x₀ := ⟨h.uc 1 (by simp), h.reg, h.fderiv_cv le_rfl⟩

lemma jet {ι : Type} [Axes E ι] (h : CvD f x f₀ x₀) (hv : Cv (f x) (f₀ x₀)) :
    CvJet 1 f x f₀ x₀ := by
  refine ⟨?_, h.reg₀, ?_⟩
  · intro n hn
    exact h.reg.mono fun m => m.of_le (WithTop.coe_le_coe.mpr hn)
  intro w hw
  match w with
  | [] => exact hv
  | [i] => exact h.apply cv_const
  | i::j::w =>
    exfalso
    have hw' : (i::j::w).length ≤ 1 := by exact_mod_cast hw
    simp only [List.length_cons] at hw'
    omega

lemma post {g : ℋ (F → G)} {g₀ : F → G}
    (h : CvD f x f₀ x₀) (k : CvD g (f x) g₀ (f₀ x₀)) :
    CvD (fun y => g (f y)) x (fun y => g₀ (f₀ y)) x₀ := by
  refine ⟨?_, k.reg₀.comp _ h.reg₀, ?_⟩
  · evt [k.reg, h.reg] with k h
    exact k.comp _ h
  rw [fderiv_fun_comp _ k.diff₀ h.diff₀]
  have c := (k.cv.pairC h.cv).post (continuous_fst.clm_comp continuous_snd).continuousAt
  apply Cv.congr_ev c
  evt [k.diff, h.diff] with k h
  exact (fderiv_fun_comp _ k h).symm

lemma clm (L : E →L[ℝ] F) : CvD L x L x₀ := by
  refine ⟨Ev.all L.contDiff.contDiffAt, L.contDiff.contDiffAt, ?_⟩
  simp only [L.fderiv]
  exact cv_const

lemma map (h : CvD f x f₀ x₀) (L : F →L[ℝ] G) :
    CvD (fun y => L (f y)) x (fun y => L (f₀ y)) x₀ := h.post (clm L)

lemma id (x : ℋ E) (x₀ : E) :
    CvD (fun y => y) x (fun y => y) x₀ :=
  clm (ContinuousLinearMap.id ℝ E)

lemma const (a : ℋ F) (a₀ : F) : CvD (fun _ => a) x (fun _ => a₀) x₀ := by
  refine ⟨Ev.all contDiffAt_const, contDiffAt_const, ?_⟩
  simp only [fderiv_fun_const]
  exact cv_const

lemma pair {g : ℋ (E → G)} {g₀ : E → G}
    (h : CvD f x f₀ x₀) (k : CvD g x g₀ x₀) :
    CvD (fun y => (f y, g y)) x (fun y => (f₀ y, g₀ y)) x₀ := by
  refine ⟨?_, h.reg₀.prodMk k.reg₀, ?_⟩
  · evt [h.reg, k.reg] with h k
    exact h.prodMk k
  rw [h.diff₀.fderiv_prodMk k.diff₀]
  have c := (h.cv.pairC k.cv).post (ContinuousLinearMap.prodL ℝ).continuous.continuousAt
  apply Cv.congr_ev c
  evt [h.diff, k.diff] with h k
  exact (h.fderiv_prodMk k).symm

section
variable {g : ℋ (E → F × G)} {g₀ : E → F × G}

lemma fst (h : CvD g x g₀ x₀) :
    CvD (fun y => (g y).1) x (fun y => (g₀ y).1) x₀ :=
  h.map (ContinuousLinearMap.fst ℝ F G)

lemma snd (h : CvD g x g₀ x₀) :
    CvD (fun y => (g y).2) x (fun y => (g₀ y).2) x₀ :=
  h.map (ContinuousLinearMap.snd ℝ F G)

end

lemma right {a : ℋ G} {a₀ : G} {g : ℋ (G × E → F)} {g₀ : G × E → F}
    (h : CvD g (a, x) g₀ (a₀, x₀)) :
    CvD (fun y => g (a, y)) x (fun y => g₀ (a₀, y)) x₀ :=
  ((const a a₀).pair (id x x₀)).post h

lemma left {a : ℋ G} {a₀ : G} {g : ℋ (E × G → F)} {g₀ : E × G → F}
    (h : CvD g (x, a) g₀ (x₀, a₀)) :
    CvD (fun y => g (y, a)) x (fun y => g₀ (y, a₀)) x₀ :=
  ((id x x₀).pair (const a a₀)).post h

lemma secant {y : ℋ E} (h : ∀ z : ℋ E, Cv z x₀ → CvD f z f₀ x₀)
    (hx : Cv x x₀) (hy : Cv y x₀) {c : ℋ ℝ} {v : E} (hv : Cv (c • (y - x)) v) :
    Cv (c • (f y - f x)) (fderiv ℝ f₀ x₀ v) :=
  cv_secant (fun z hz => ⟨(h z hz).diff, (h z hz).cv⟩) hx hy hv

end CvD
end CvD

end Passage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
