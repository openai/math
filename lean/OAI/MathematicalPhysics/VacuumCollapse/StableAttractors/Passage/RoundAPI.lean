module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Round
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.RoundCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spherical geometry checks (V C5.5)

First `Spark` (center ray) passes all `RayPass` tests. For projection ranks,
use infinitesimal rotations; for the vertical test we have to vary off the
center, and match across the center (via the angular intercept). This uses
the Hamilton equations and trapping analysis of `Hamilton`, and facts
about attraction and switching from `RoundCone`.

Separately, show the causal reach condition, for sufficiently weak core horizon
rate: from any point of that horizon we can send signals to a whole cut of
the other horizon. Use the regularized winding integral of `RoundCone`.

See the bottom of this file for outputs, consequences of `Round` (the hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

noncomputable section

open Set

open Cyl

-- begin internal

section
open scoped Price

open Filter Topology Ray Model
open scoped Matrix Accelerate FastAdditive

/-! ## Center rays -/

lemma gap_center (u : ℝ) : gap sphereH (X.cons u 0) < 0 := by
  change len (0 : X 3) - 0.25 < 0
  rw [len_zero]
  price

/-- A ray launched at the center on the core side of a round model. -/
structure Spark where
  a : Profile
  g : Pair
  h : Round a g
  u : ℝ
  p : X 3
  hp : p ≠ 0

namespace Spark

variable (S : Spark)

abbrev I := S.h.core

abbrev O := S.h.cap

abbrev z : Phase 3 := (0, S.p)

abbrev endt := endTime S.g S.u S.z

abbrev start := birth S.g S.u S.z

abbrev cap := newborn S.g S.u S.z

abbrev q (t : ℝ) := S.I.ray S.u t S.z

abbrev r (t : ℝ) := len (S.q t).1

abbrev y (t : ℝ) := S.I.Y (S.r t)

abbrev outer (t : ℝ) := S.O.ray S.start t S.cap

lemma exits : Exits S.g S.u S.z := S.h.both.exits (gap_center _) S.hp

lemma lt : S.u < S.endt := S.exits.lt

lemma ball : len S.z.1 ≤ 1 := by price [S.exits.start]

lemma zero_J : J S.z = 0 := center_J rfl

lemma energy : S.I.e S.z = len S.p := (S.I.center (z := S.z) rfl S.hp).2

lemma self : S.q S.u = S.z := S.I.self _ _

lemma self_radius : S.r S.u = 0 := by unfold r; rw [S.self]; exact len_zero

lemma energy_pos : 0 < S.I.e S.z := S.energy.symm ▸ len_pos.mpr S.hp

variable {t : ℝ}

lemma seg (ht : t ≤ S.endt) : S.I.Seg S.u t S.z := S.h.core_seg S.exits ht

lemma radial (ht : t ≤ S.endt) {s} (hs : |s| = 1) (hl : 0 < s * (t - S.u)) :
    S.I.Radial (len S.p) s (S.q t) := (S.seg ht).radial rfl hs hl

lemma inner_ne (ht : t ≤ S.endt) (hl : t ≠ S.u) : (S.q t).1 ≠ 0 := by
  rcases hl.lt_or_gt with h | h
  · exact len_pos.mp (S.radial ht (s := -1) (by price) (by price)).pos
  · exact len_pos.mp (S.radial ht (s := 1) (by price) (by price)).pos

lemma cap_seg (ht : S.start ≤ t) : S.O.Seg S.start t S.cap :=
  S.h.cap_seg S.exits ht

lemma outer_ne (ht : S.start ≤ t) : (S.outer t).1 ≠ 0 := by
  intro hz
  have h := S.cap_seg ht
  have e : len (S.outer t).2 = -S.I.e S.z :=
    ((S.O.center hz h.ne).2.symm.trans h.energy).trans (S.h.birth_energy S.exits)
  price [len_nonneg (S.outer t).2, S.energy_pos]

/-! ### Projection ranks by rotations -/

lemma twist {p w : X 3} (hp : p ≠ 0) (hw : p ⬝ᵥ w = 0) :
    ∃ b, b ⨯₃ p = w :=
  ⟨(p ⬝ᵥ p)⁻¹ • (p ⨯₃ w), by
    rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul, dotProduct_comm w, hw,
      zero_smul, sub_zero, inv_smul_smul₀]
    simpa using hp⟩

lemma spin_rank {f : X 3 → X 3} {x : X 3} (hx : x ≠ 0)
    (hf : ∀ b, fderiv ℝ f S.p (b ⨯₃ S.p) = 0 → b ⨯₃ x = 0) :
    SkyRank f S.p := by
  have hp := hf S.p (by rw [cross_self, map_zero])
  intro w hw he
  obtain ⟨b, rfl⟩ := twist S.hp hw
  exact cross_same hx (hf b he) hp

lemma input (b) : Moves (fun p => (0, p)) S.p (b ⨯₃ S.p) S.z (spin b S.z) :=
  ((Moves.const _ _ 0).pair (Moves.id _ _)).change rfl (by simp only [spin, map_zero])

lemma output {s : Side} (ht : Window S.g s S.u t S.z) (b) :
    Moves (fun p => through S.g s S.u t (0, p)) S.p (b ⨯₃ S.p)
      (through S.g s S.u t S.z) (spin b (through S.g s S.u t S.z)) :=
  (S.input b).trans ((Noether.push S.h.g3 S.exits ht _).change rfl
    (S.h.through_spin S.exits ht b))

lemma label_rank (M : Model) {f : X 3 → X 3} {g : X 3 → Phase 3} {q}
    (hx : len q.1 ≤ 1) (hp : q.2 ≠ 0)
    (hg : ∀ b, Moves g S.p (b ⨯₃ S.p) q (spin b q))
    (hf : f =ᶠ[𝓝 S.p] fun v => M.label t (g v)) :
    SkyRank f S.p := by
  refine S.spin_rank (ne_zero_of_mem_shell (M.label_mem t hx hp)) fun b he => ?_
  have hd := ((M.attractor 0).label_fixed_reg t hx hp).differentiableAt (by decide)
  exact (M.spin_kernel_iff t hx hp b).mp ((((hg b).along hd).congr hf).velocity.symm.trans he)

lemma rank_past : PastRank S.g roundHs S.u S.z :=
  S.label_rank S.I (t := S.u) S.ball S.hp S.input .rfl

lemma exits_near : ∀ᶠ z in 𝓝 S.z, Exits S.g S.u z :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (S.exits.eventually S.h.g3)

lemma rank_future : SkyRank (fun p => futureLabel S.g roundHs S.u (0, p)) S.p := by
  obtain ⟨t, ht⟩ := exists_gt S.start
  have h := S.cap_seg ht.le
  refine S.label_rank S.O (t := t) h.ball h.ne (S.output (t := t) (s := .outer) ht.le) ?_
  have hr := (S.exits.reg_birth S.h.g3).right.continuousAt.eventually (gt_mem_nhds ht)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (S.exits_near.and hr)] with p hp
  exact ((S.O.attractor 0).label_flow (S.h.cap_seg hp.1 (le_of_lt hp.2))).symm

lemma rank (l : Leg) (ht : t ∈ l.times S.g S.u S.z) (hl : l.Away S.u t) :
    SkyRank (fun p => (through S.g l.side S.u t (0, p)).1) S.p := by
  obtain ⟨hw, hn⟩ : Window S.g l.side S.u t S.z ∧ (through S.g l.side S.u t S.z).1 ≠ 0 := by
    cases l with
    | past =>
      have hi := le_trans ht S.lt.le
      exact ⟨hi, S.inner_ne hi (hl.resolve_left (by decide))⟩
    | future => exact ⟨ht.2, S.inner_ne ht.2 (hl.resolve_left (by decide))⟩
    | outer => exact ⟨ht, S.outer_ne ht⟩
  exact S.spin_rank hn fun b he => (S.output hw b).fst.velocity.symm.trans he

/-! ### Vertical variation test -/

variable (w : Phase 3)

abbrev δx (t : ℝ) := (fderiv ℝ (S.I.ray S.u t) S.z w).1

abbrev δJ := fderiv ℝ J S.z w

def n (t z) := ang (S.I.ray S.u t z).1

/-- Angular rotation variation `n × δn`, off center. -/
def rot (t) := S.n t S.z ⨯₃ fderiv ℝ (S.n t) S.z w

/-- Near a segment ending away from center, the angular velocity is given by
`n × ∂t n = J/B`. -/
lemma rot_rate (ht : t < S.endt) (hn : (S.q t).1 ≠ 0) :
    (fun z => S.n t z ⨯₃ deriv (fun v => S.n v z) t) =ᶠ[𝓝 S.z]
      fun z => (S.I.B (S.I.ray S.u t z))⁻¹ • J z := by
  have h := (S.exits.reg_rim S.h.g3 (R := 1) (by price)).right.continuousAt
  filter_upwards [S.exits_near, h.eventually (lt_mem_nhds ht),
    (S.seg ht.le).smooth.continuousAt.fst.eventually (eventually_ne_nhds hn)] with z he ht hn
  have hs := S.h.core_seg he (le_of_lt ht)
  have hx : len (S.I.ray S.u t z).1 ∈ Ioc 0 1 := ⟨len_pos.mpr hn, hs.ball⟩
  unfold n
  rw [(hs.tangent.fst.ang hn).to_deriv.deriv, ← hs.angular, (S.I.basic hx hs.ne).ang,
    inv_smul_smul₀ (S.I.B_pos hx hs.ne).ne']
  rfl

/-- Vary the angular velocity identity, using `∂t n = 0` on this ray. -/
lemma rot_deriv (ht : t < S.endt) (hr : 0 < S.r t) :
    HasDerivAt (S.rot w) ((S.I.B (S.q t))⁻¹ • S.δJ w) t := by
  have hn := len_pos.mp hr
  have hs := S.seg ht.le
  have hx : S.r t ∈ Ioc 0 1 := ⟨hr, hs.ball⟩
  have hd : HasDerivAt (fun t => S.n t S.z) 0 t := by
    simpa only [S.zero_J, map_zero, LinearMap.zero_apply, smul_zero] using! hs.angle_der hr
  have h : CAt 2 (fun q => S.n q.1 q.2) (t, S.z) :=
    ContDiffAt.comp (f := fun q : ℝ × Phase 3 => (S.I.ray S.u q.1 q.2).1)
      (t, S.z) (contDiffAt_ang hn) hs.reg.right.fst
  have h₁ : DifferentiableAt ℝ (fun z => deriv (fun v => S.n v z) t) S.z :=
    (h.fderiv_fst le_rfl).right.diff1.clm_apply (differentiableAt_const (1 : ℝ))
  have h₂ : DifferentiableAt ℝ (fun t => fderiv ℝ (S.n t) S.z w) t :=
    (h.fderiv_snd le_rfl).left.diff1.clm_apply (differentiableAt_const w)
  have b := ((hs.push w).along ((S.I.reg_B hx hs.ne).differentiableAt (by decide))).inv
    (S.I.B_pos hx hs.ne).ne'
  -- Vary `n × ∂t n = J/B` to obtain `n × δ ∂t n = δJ/B`.
  have eq := ((Moves.of_diff (h.right.diff (by decide))).cross (.of_diff h₁)).eq
    (b.smul (.of_diff ((regJ _).differentiableAt (by decide)))) (S.rot_rate ht hn)
  rw [hd.deriv, S.zero_J, map_zero, add_zero, smul_zero, add_zero] at eq
  -- This is `∂t rot` since `∂t δn = δ ∂t n`.
  have d := (Moves.of_deriv hd).cross
    ((Moves.of_diff h₂).change rfl (fderiv_interchange S.n h 1 w))
  rw [map_zero, LinearMap.zero_apply, add_zero] at d
  exact (d.change rfl eq).to_deriv

abbrev E := len S.p

abbrev ξ (t) := axial (S.q t)

/-- Intercept of rot (scaled by E), extrapolated to y=−1. -/
def intercept (s t : ℝ) := S.E • S.rot w t - (s * (S.y t + 1)) • S.δJ w

/-- Smooth numerator: equals `ξ • intercept` near center on either leg. -/
def numerator (t) := S.E • (ang (S.q t).2 ⨯₃ S.δx w t) + S.δJ w

lemma ξ_der : HasDerivAt S.ξ 1 S.u := by
  have h := (S.seg S.lt.le).axial_der S.zero_J
  rwa [S.I.self, S.energy, div_self (len_ne_zero.mpr S.hp)] at h

lemma numerator_diff : DifferentiableAt ℝ (S.numerator w) S.u := by
  have hs := S.seg S.lt.le
  have d := (hs.reg.right.fderiv_snd (l := 1) le_rfl).left.diff1.clm_apply
    (differentiableAt_const w)
  exact ((Moves.const _ _ S.E).smul
    ((hs.tangent.snd.ang hs.ne).cross (.of_diff d.fst))).diff.add_const _

variable {s : ℝ} (hs : |s| = 1)
include hs

omit hs in
lemma rot_eq (ht : t ≤ S.endt) (hr : 0 < S.r t) :
    S.rot w t = (S.r t)⁻¹ • (ang (S.q t).1 ⨯₃ S.δx w t) := by
  have hn := len_pos.mp hr
  unfold rot n
  rw [((S.seg ht).push w).fst.ang hn |>.velocity,
    fderiv_ang hn, tanPart, map_smul, map_sub, map_smul, cross_self,
    smul_zero, sub_zero]

lemma ξ_rot (ht : t ≤ S.endt) (hl : 0 < s * (t - S.u)) :
    S.ξ t • S.rot w t = ang (S.q t).2 ⨯₃ S.δx w t := by
  have hr := S.radial ht hs hl
  rw [S.rot_eq w ht hr.pos, hr.angle, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
  have e : S.ξ t * (S.r t)⁻¹ * s = 1 := by
    unfold ξ r
    price only [hs, hr.pos, hr.signed]
  rw [e, one_smul]

lemma intercept_der (ht : t < S.endt) (hl : 0 < s * (t - S.u)) :
    HasDerivAt (S.intercept w s) 0 t := by
  have hr := S.radial ht.le hs hl
  have y := (S.seg ht.le).y_der hr.pos
  rw [hr.velocity] at y
  have d := ((S.rot_deriv w ht hr.pos).const_smul S.E).sub
    (((y.add_const 1).const_mul s).smul_const (S.δJ w))
  rw [smul_smul, ← sub_smul] at d
  have e (x : ℝ) : S.E * x⁻¹ - s * (s * S.E / x) = 0 := by price only [hs]
  rw [show _ - s * _ = 0 from e _, zero_smul] at d
  exact d

lemma intercept_eq (ht : t < S.endt) (hl : 0 < s * (t - S.u))
    {v} (hv : v < S.endt) (hv' : 0 < s * (v - S.u)) :
    S.intercept w s v = S.intercept w s t := by
  apply const_end
  intro r hr
  rw [mem_uIcc] at hr
  apply S.intercept_der w hs <;> rcases hr with h | h <;> price

/-- Multiply the intercept identity by ξ to match through center. -/
lemma match_leg (ht : t < S.endt) (hl : 0 < s * (t - S.u)) :
    deriv (S.numerator w) S.u = S.intercept w s t := by
  apply sub_eq_zero.mp
  have d := (S.numerator_diff w).hasDerivAt.sub (S.ξ_der.smul_const (S.intercept w s t))
  rw [one_smul] at d
  rw [← d.deriv]
  -- It suffices to show `numerator = ξ • intercept` frequently near (not at) center.
  refine deriv_zero_of_frequently_const (c := 0) (frequently_nhdsWithin_iff.mpr ?_)
  obtain ⟨a, ha, ε, hε, hY, _⟩ := S.h.center .inner
  obtain rfl := ha rfl
  have fr : ∃ᶠ v in 𝓝 S.u, 0 < s * (v - S.u) := by
    rcases le_total 0 s with h | h
    · exact (frequently_gt_nhds S.u).mono fun v hv => by price
    · exact (frequently_lt_nhds S.u).mono fun v hv => by price
  have hc : ContinuousAt S.r S.u :=
    continuous_len.continuousAt.comp (S.seg S.lt.le).der.continuousAt.fst
  refine (fr.and_eventually ((gt_mem_nhds S.lt).and
    (hc.eventually (gt_mem_nhds (S.self_radius.trans_lt hε))))).mono ?_
  rintro v ⟨hv, ht', hr⟩
  refine ⟨sub_eq_zero.mpr ?_, show v ≠ S.u by price⟩
  have h := S.radial ht'.le hs hv
  have y : S.y v = -1 - 1 / S.r v := hY _ ⟨h.pos, hr⟩
  -- Here `y+1 = −1/r`, absorbing exactly the δJ term of the smooth numerator.
  have eq : S.ξ v * (s * (S.y v + 1)) = -1 := by
    rw [ξ, h.signed, y, r]
    price only [h.pos, hs]
  dsimp only
  rw [← S.intercept_eq w hs ht hl ht' hv, intercept, smul_sub,
    smul_comm _ S.E, S.ξ_rot w hs ht'.le hv, smul_smul, eq, neg_one_smul, sub_neg_eq_add]
  rfl

omit hs

variable {w}

/-- From past infinity, the intercept is `(c+1) δJ`. -/
lemma past_intercept (hk : w ∈ S.I.kernel S.u S.z) :
    deriv (S.numerator w) S.u = (S.I.c + 1) • S.δJ w := by
  have tr : Tendsto S.r atBot (𝓝 0.25) := S.I.tends_len S.u S.ball S.hp
  have ty : Tendsto S.y atBot (𝓝 S.I.c) := by
    rw [← S.I.Y_zero]
    exact (S.I.derY hrad).continuousAt.tendsto.comp tr
  have tx : Tendsto (S.δx w) atBot (𝓝 0) := S.I.tends_fast_pos S.u S.ball S.hp hk
  have tn := S.I.tends_ang S.u S.ball S.hp
  have h := (tr.inv₀ (by price)).smul
    ((crossCLM.continuous₂.tendsto _).comp (tn.prodMk_nhds tx))
  rw [Function.uncurry_apply_pair, map_zero, smul_zero] at h
  have k := (h.const_smul S.E).add ((ty.add_const 1).smul (tendsto_const_nhds (x := S.δJ w)))
  rw [smul_zero, zero_add] at k
  refine tendsto_nhds_unique tendsto_const_nhds (k.congr' ?_)
  filter_upwards [eventually_lt_atBot S.u] with t ht
  have hr : 0 < S.r t := len_pos.mpr (S.inner_ne (ht.trans S.lt).le ht.ne)
  rw [S.match_leg w (s := -1) (by price) (ht.trans S.lt) (by price), intercept,
    S.rot_eq w (ht.trans S.lt).le hr, neg_one_mul, neg_smul, sub_neg_eq_add]
  rfl

/-- At y=c again (outgoing), vanishing position variation instead
would give intercept `−(c+1) δJ`. Thus `δJ=0`. -/
lemma kernel_cross (hk : w ∈ S.I.kernel S.u S.z) (ht : t < S.endt) (hl : S.u < t)
    (hr : S.r t = 0.25) (hx : S.δx w t = 0) :
    S.δJ w = 0 := by
  have hy : S.y t = S.I.c := by rw [y, hr, S.I.Y_zero]
  have h := S.past_intercept hk
  rw [S.match_leg w (s := 1) (by price) ht (by price), intercept, one_mul, hy,
    S.rot_eq w ht.le (by price), hx, map_zero, smul_zero, smul_zero, zero_sub] at h
  have ha : S.I.c ≠ -1 := S.h.away
  exact (smul_eq_zero.mp (neg_eq_self.mp h)).resolve_left (by price)

lemma fast_cross (ht : t < S.endt) (hl : S.u < t) (hr : S.r t = 0.25)
    (p : X 3) (hp : (S.q t).2 ⬝ᵥ p = 0) (hk : (0, p) ∈ S.I.kernel t (S.q t)) :
    p = 0 := by
  have h := S.seg ht.le
  have ht' : Window S.g .inner S.u t S.z := ht.le
  obtain ⟨w, hw⟩ := (S.exits.bijective S.h.g3 ht').2 (0, p)
  have hk' : w ∈ S.I.kernel S.u S.z :=
    ((S.I.attractor 0).fast_flow h w).mp (hw.symm ▸ hk)
  have hx := S.kernel_cross hk' ht hl hr (congrArg Prod.fst hw)
  have hj := (S.h.through_dJ S.exits ht' w).trans hx
  rw [hw, dJ] at hj
  have hq : (S.q t).1 ⨯₃ p = 0 := by
    simpa only [map_zero, LinearMap.zero_apply, add_zero] using! hj
  have he : (S.q t).2 ⨯₃ p = 0 :=
    cross_same (S.inner_ne ht.le hl.ne') (cross_swap (h.angular.trans S.zero_J)) (cross_swap hq)
  rw [angular_basis h.ne he, ang, smul_dotProduct, hp, smul_zero, zero_smul]

lemma vertical (ht : t ∈ Icc S.u S.endt) (hr : S.r t = 0.25) :
    PastRank S.g roundHs t (S.q t) := by
  have he := (S.exits.len_lt_iff S.h.g3 (R := 1) (by price) ht.2).mp
    (show S.r t < 1 by price)
  have hl := ht.1.lt_of_ne (fun h => by rw [← h, S.self_radius] at hr; price)
  have hs := S.seg ht.2
  have hd : DifferentiableAt ℝ (S.I.label t) (S.q t) :=
    ((S.I.attractor 0).label_fixed_reg t hs.ball hs.ne).differentiableAt (by decide)
  intro p hp hk
  have i := (((Moves.const _ _ (S.q t).1).pair (Moves.id (S.q t).2 p)).along hd).velocity
  exact S.fast_cross he hl hr p hp (i.symm.trans hk)

lemma ray_pass : RayPass S.g roundHs S.u S.z where
  exits := S.exits
  inner _ ht hl := S.inner_ne ht hl
  outer _ ht := S.outer_ne ht
  rank l _ ht hl := S.rank l ht hl
  past := S.rank_past
  future := S.rank_future
  vertical _ ht hg := S.vertical ht (sub_eq_zero.mp hg)

end Spark

lemma Round.center_pass {a g} (h : Round a g) : CenterCones g roundHs := fun u =>
  ⟨gap_center _, h.core.center_time _, fun p hp => Spark.ray_pass ⟨a, g, h, u, p, hp⟩⟩

/-! ## Signals -/

/-- Oriented great circle. -/
structure Great where
  x : X 3
  v : X 3
  point : x ∈ shell 3
  speed : v ∈ shell 3
  orth : x ⬝ᵥ v = 0

namespace Great

variable (c : Great)

def atAngle (t) := Real.cos t • c.x + Real.sin t • c.v

def tangent (t) := -Real.sin t • c.x + Real.cos t • c.v

lemma norm_combo (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : a • c.x + b • c.v ∈ shell 3 := by
  rw [mem_shell_iff_dot]
  have ho : c.v ⬝ᵥ c.x = 0 := (dotProduct_comm ..).trans c.orth
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, c.orth,
    ho, dot_of_mem_shell c.point, dot_of_mem_shell c.speed]
  price

lemma at_shell (t) : c.atAngle t ∈ shell 3 :=
  c.norm_combo _ _ (by price [Real.sin_sq_add_cos_sq t])

lemma tangent_shell (t) : c.tangent t ∈ shell 3 :=
  c.norm_combo _ _ (by price [Real.sin_sq_add_cos_sq t])

lemma start : c.atAngle 0 = c.x := by simp [atAngle]

lemma deriv_at (t) : HasDerivAt c.atAngle (c.tangent t) t :=
  ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

lemma choose_tangent (x w : X 3) (hw : x ⬝ᵥ w = 0) :
    ∃ v ∈ shell 3, x ⬝ᵥ v = 0 ∧ len w • v = w := by
  suffices ∃ v ≠ 0, x ⬝ᵥ v = 0 ∧ len w • ang v = w by
    obtain ⟨v, hn, ho, he⟩ := this
    exact ⟨_, ang_mem hn, by rw [ang, dotProduct_smul, ho, smul_zero], he⟩
  by_cases h : w = 0
  · obtain ⟨v, ho, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := dotProductBilin ℝ ℝ x) (by simp))
    exact ⟨v, hn, ho, by rw [h, len_zero, zero_smul]⟩
  · exact ⟨w, h, hw, len_smul_ang _⟩

lemma join {x y} (hx : x ∈ shell 3) (hy : y ∈ shell 3) :
    ∃ c : Great, c.x = x ∧ ∃ t ∈ Icc 0 Real.pi, c.atAngle t = y := by
  set d := x ⬝ᵥ y
  set w := y - d • x
  have hw : x ⬝ᵥ w = 0 := dot_tanPart hx y
  obtain ⟨v, hv, ho, he⟩ := choose_tangent x w hw
  have hl : len w ^ 2 = 1 - d ^ 2 := by
    rw [len_sq_dot]
    calc
      _ = y ⬝ᵥ w := by rw [show w = y - d • x from rfl, sub_dotProduct,
        smul_dotProduct, hw, smul_zero, sub_zero]
      _ = _ := by
        rw [show w = y - d • x from rfl, dotProduct_sub, dotProduct_smul,
          dot_of_mem_shell hy, dotProduct_comm y, smul_eq_mul, sq]
  refine ⟨⟨x, v, hx, hv, ho⟩, rfl, _, ⟨Real.arccos_nonneg d, Real.arccos_le_pi _⟩, ?_⟩
  rw [atAngle, Real.cos_arccos (by price) (by price), Real.sin_arccos, ← hl,
    Real.sqrt_sq (len_nonneg _), he]
  exact add_sub_cancel _ _

end Great

/-- Angular path of speed strictly below 1. -/
structure Signal where
  path : ℝ → X 3
  mem : ∀ t, path t ∈ shell 3
  diff : ∀ t, ∃ v, HasDerivAt path v t ∧ len v < 1

def Signal.fixed {x} (hx : x ∈ shell 3) : Signal :=
  ⟨fun _ => x, fun _ => hx, fun _ => ⟨_, hasDerivAt_const _ _, by rw [len_zero]; price⟩⟩

lemma connect {a b} (hab : Real.pi < b - a) {x y} (hx : x ∈ shell 3)
    (hy : y ∈ shell 3) :
    ∃ s : Signal, s.path a = x ∧ s.path b = y := by
  obtain ⟨c, rfl, t, ht, rfl⟩ := Great.join hx hy
  let k := t / (b - a)
  let f (u) := (u - a) * k
  have hk : |k| < 1 := by unfold k; price
  have ha : f a = 0 := by unfold f; price
  have hb : f b = t := by unfold f k; price
  refine ⟨⟨fun u => c.atAngle (f u), fun u => c.at_shell _, fun u => ?_⟩, ?_, ?_⟩
  · have d : HasDerivAt f k u := by
      simpa only [one_mul] using! (((hasDerivAt_id' u).sub_const a).mul_const k)
    exact ⟨_, (c.deriv_at _).scomp u d,
      by rw [len_smul, len_of_mem_shell (c.tangent_shell _), mul_one]; exact hk⟩
  · exact (congrArg c.atAngle ha).trans c.start
  · exact congrArg c.atAngle hb

namespace Model

variable (M : Model) (s : Signal)

/-- Global y across both cylinders. -/
def level (r) := M.d * M.Y r

abbrev σ (r) := M.a.speed (M.level r)

/-- Angle budget across cylinders. -/
def dial (r) := M.a.arc (M.level r)

def clock (r) := M.d * M.F r + M.a.delay (M.level r)

def spot (r) := r • s.path (M.dial r)

/-- Signal line, future timelike in direction d. -/
def line (c r) := X.cons (c + M.clock r) (M.spot s r)

variable {r : ℝ}

lemma spot_len (hr : 0 < r) : len (M.spot s r) = r := by
  rw [spot, len_smul, len_of_mem_shell (s.mem _), mul_one, abs_of_pos hr]

lemma spot_ang (hr : 0 < r) : ang (M.spot s r) = s.path (M.dial r) := by
  rw [spot, ang_smul hr, ang_of_mem (s.mem _)]

variable (hr : r ∈ Ioc 0 1)
include hr

lemma level_der : Moves M.level r M.d (M.level r) (M.Y' r) :=
  ((Moves.const _ _ M.d).mul ((Moves.id r M.d).deriv_real (M.derY hr))).change rfl
    (by price only [M.d_cases])

lemma dial_der : Moves M.dial r M.d (M.dial r) ((M.σ r)⁻¹ * M.Y' r) :=
  (M.level_der hr).deriv_real (M.h.arc_der _)

lemma clock_der :
    Moves M.clock r M.d (M.clock r) ((M.f r + (M.σ r)⁻¹ ^ 2) * M.Y' r) :=
  (((Moves.const _ _ M.d).mul ((Moves.id r M.d).deriv_real (M.derF hr))).add
    ((M.level_der hr).deriv_real (M.h.delay_der _))).change rfl (by price! only [M.d_cases])

lemma signal_cone {x : X 3} (hx : len x = r)
    (t : ℝ) (v : X 4)
    (ht : v 0 = (M.f r + (M.σ r)⁻¹ ^ 2) * M.Y' r)
    (hd : ang x ⬝ᵥ X.tail v = M.d)
    (hn : len (N x v) < (M.σ r)⁻¹ * M.Y' r) :
    Timelike (M.G (X.cons t x)) dtCov v := by
  obtain ⟨l, h⟩ := M.scale (hx.symm ▸ hr) t
  have hT : M.T x v = M.Y' r := by rw [T, hx, hd]; price only [M.d_cases]
  have hU : M.U x v = (M.σ r)⁻¹ ^ 2 * M.Y' r := by rw [U, hT, hx, ht]; price only
  have hp : 0 < M.σ r := M.h.speed_pos _
  have hw : -M.W r ≤ M.σ r ^ 2 := by rw [Profile.speed_sq]; exact le_max_right _ _
  constructor
  · rw [h.quad, hT, hU, hx]
    apply mul_neg_of_pos_of_neg h.pos
    have h₁ := pow_lt_pow_left₀ hn (len_nonneg _) (show 2 ≠ 0 by decide)
    have h₂ := mul_le_mul_of_nonneg_right hw (sq_nonneg ((M.σ r)⁻¹ ^ 2 * M.Y' r))
    rw [← mul_pow, ← mul_assoc, show M.σ r * (M.σ r)⁻¹ ^ 2 = (M.σ r)⁻¹ by price only [hp]] at h₂
    price only [hp, h₁, h₂]
  · rw [dtCov, single_dotProduct, one_mul, ht]
    price only [M.f_pos hr, M.Y_pos hr]

lemma line_der (c) :
    ∃ v, Moves (M.line s c) r M.d (M.line s c r) v ∧
      Timelike (M.G (M.line s c r)) dtCov v := by
  obtain ⟨a, ha, hl⟩ := s.diff (M.dial r)
  have i := Moves.id r M.d
  have clock := ((Moves.const _ _ c).add (M.clock_der hr)).change rfl (zero_add _)
  have dir := (M.dial_der hr).deriv ha
  have loc := i.smul dir
  have hx : M.spot s r ≠ 0 := len_pos.mp ((M.spot_len s hr.1).symm ▸ hr.1)
  refine ⟨_, clock.cons loc, M.signal_cone hr (M.spot_len s hr.1) _ _ rfl ?_ ?_⟩
  · exact (loc.len_ang hx).eq i ((lt_mem_nhds hr.1).mono fun t ht => M.spot_len s ht)
  · have eq := (loc.ang hx).eq dir ((lt_mem_nhds hr.1).mono fun t ht => M.spot_ang s ht)
    rw [N, X.tail_cons, spot, eq, len_smul]
    have hp : 0 < M.σ r := M.h.speed_pos _
    price only [hp, M.Y_pos hr, hl]

lemma chat (c) {u} (hu : u ∈ Ioc 0 1) (hru : M.d * r < M.d * u) :
    Ch M.G (M.line s c r) (M.line s c u) := by
  let p t := M.d * t
  let f t := M.line s c (p t)
  have hm (t) (ht : t ∈ Icc (M.d * r) (M.d * u)) : p t ∈ Ioc 0 1 := by
    unfold p
    price [M.d_cases]
  have hv (t) (ht : t ∈ Icc (M.d * r) (M.d * u)) :
      HasDerivAt f (deriv f t) t ∧ Timelike (M.G (f t)) dtCov (deriv f t) := by
    obtain ⟨v, h, htt⟩ := M.line_der s (hm t ht) c
    have hp : HasDerivAt p M.d t := by
      simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul M.d)
    have hd : HasDerivAt f v t := ((Moves.of_deriv hp).trans h).to_deriv
    rw [hd.deriv]
    exact ⟨hd, htt⟩
  have hc := Ch.of_curve (x := f) (M.side.of_le (by decide)).regular hru
    (fun t ht => show len (M.spot s (p t)) ≤ 1 from
      (M.spot_len s (hm t ht).1).trans_le (hm t ht).2)
    (fun t ht => (hv t ht).1.hasDerivWithinAt)
    (fun t ht => (hv t ht).2)
  have he (x) : p (M.d * x) = x := by unfold p; price only [M.d_cases]
  unfold f at hc
  rwa [he, he] at hc

end Model

namespace Round

variable {a g} (h : Round a g)

def offset (x : X 4) := x 0 - h.core.clock (rad x)

def switchOffset (x : X 4) :=
  1 - (h.offset x + h.core.clock 1) - h.cap.clock 0.5

lemma core_forward : h.core.d = 1 := neg_neg _

lemma cap_forward : h.cap.d = -1 := rfl

lemma switch_level : h.core.level 1 = h.cap.level 0.5 := by
  rw [level, level, h.core_forward, h.cap_forward, h.core.Y_one, one_mul, neg_one_mul]
  rfl

lemma base_level : h.core.level 0.25 = a.base := by
  rw [level, h.core_forward, h.core.Y_zero, one_mul]

lemma far_level : h.cap.level 0.25 = a.far := by
  rw [level, h.cap_forward, h.cap.Y_zero, neg_one_mul]

lemma line_switch (s : Signal) (x : X 4) :
    cross .inner (h.core.line s (h.offset x) 1) = h.cap.line s (h.switchOffset x) 0.5 := by
  have hr : rad (h.core.line s (h.offset x) 1) = 1 := h.core.spot_len s (by price)
  rw [cross, Cyl.r, hr]
  unfold line switchOffset
  rw [X.tail_cons, spot, spot, dial, dial, h.switch_level, one_smul,
    show (1.5 - 1 : ℝ) / 1 = 0.5 by price, sub_add_cancel]
  rfl

lemma send_line {x} (hr : rad x ∈ Ioc 0 1)
    (s : Signal) (hs : s.path (h.core.dial (rad x)) = ang (X.tail x)) :
    Send g x (h.cap.line s (h.switchOffset x) 0.25) := by
  have hx : h.core.line s (h.offset x) (rad x) = x := by
    rw [line, spot, hs, offset, sub_add_cancel, rad, len_smul_ang, X.cons_tail]
  refine ⟨h.core.line s (h.offset x) 1, ?_, ?_, ?_⟩
  · change len (h.core.spot s 1) ∈ Icc 0.5 1
    rw [h.core.spot_len s (by price)]
    price
  · rcases hr.2.lt_or_eq with hr' | hr'
    · left
      have h' := h.core.chat s hr (h.offset x) (u := 1) (by price)
        (by price [h.core_forward])
      rw [hx] at h'
      exact h'
    · rw [hr'] at hx
      exact Or.inr ⟨hx.symm, by price⟩
  · rw [h.line_switch]
    exact h.cap.chat s (by price) _ (by price) (by price [h.cap_forward])

include h

lemma send_cut (small : a.κ < Real.exp (-100)) (x : X 4) (hx : gap sphereH x = 0) :
    ∃ t, ∀ y : X 4, y 0 = t → gap sphereH y = 0 → Send g x y := by
  refine ⟨h.switchOffset x + h.cap.clock 0.25, ?_⟩
  intro y ht hy
  have hx : rad x = 0.25 := sub_eq_zero.mp hx
  have hy : rad y = 0.25 := sub_eq_zero.mp hy
  have hf (z : X 4) (hz : rad z = 0.25) : ang (X.tail z) ∈ shell 3 :=
    ang_mem (len_pos.mp (show 0 < rad z by price))
  obtain ⟨s, hs, he⟩ := connect (h.span_arc small) (hf x hx) (hf y hy)
  have hs' : s.path (h.core.dial (rad x)) = ang (X.tail x) := by
    rw [hx, dial, h.base_level]; exact hs
  have he' : s.path (h.cap.dial 0.25) = ang (X.tail y) := by
    rw [dial, h.far_level]; exact he
  have eq : h.cap.line s (h.switchOffset x) 0.25 = y := by
    rw [line, spot, he', ← ht, ← hy, rad, len_smul_ang, X.cons_tail]
  rw [← eq]
  exact h.send_line (by price) s hs'

lemma reaches_pos {x} (hr : rad x ∈ Ioc 0 1) :
    ∃ y, gap sphereH y = 0 ∧ Send g x y := by
  refine ⟨_, ?_, h.send_line hr (Signal.fixed (ang_mem (len_pos.mp hr.1))) rfl⟩
  exact sub_eq_zero.mpr (h.cap.spot_len _ (by price))

lemma center_move (u : ℝ) :
    ∃ y, rad y = 0.5 ∧ (spacetime (g .inner)).Le (X.cons u 0) y := by
  obtain ⟨p, hp⟩ := exists_ne (0 : X 3)
  let s : Spark := ⟨a, g, h, u, p, hp⟩
  have j := Noether.switch h.g3 s.exits
  refine ⟨_, ?_, le_segment (h.core.side.of_le (by decide)).regular j.after.le j.seg⟩
  exact j.half

lemma reaches (small : a.κ < Real.exp (-100)) : Reach g sphereH sphereH where
  cut := h.send_cut small
  some x hx := by
    by_cases he : X.tail x = 0
    · obtain ⟨w, hr, hc⟩ := h.center_move (x 0)
      rw [← he, X.cons_tail] at hc
      obtain ⟨y, hy, z, hz⟩ := h.reaches_pos (x := w) (by price)
      have ch := hz.first.resolve_right (fun h => hr.not_gt h.2)
      exact ⟨_, hy, _, hz.via, Or.inl (le_trans_ch h.core.side (by decide) hc ch), hz.second⟩
    · exact h.reaches_pos ⟨len_pos.mpr he, hx⟩

end Round

end

-- end internal

/-! ## Round model results -/

namespace Round

variable {a : Profile} {g : Pair} (h : Round a g)
include h

public theorem rate_pos (s) : 0 < a.rate s := /-impl-/
  (h.on s).rate_pos

public theorem isHorizon (s) (k) : IsHorizon k s (g s) univ sphereH := /-impl-/
  (h.on s).horizon k

public theorem cert (s) (k) : ∃ c, Cert k s (g s) univ sphereH (simpleCert sphereH) c := /-impl-/ by
  obtain ⟨c, hc, hvel⟩ := (h.on s).cert_speed
  exact ⟨c, simple_of_round rfl hc.1 hc.2 (fun x hx _ => hvel x hx)⟩

public theorem ray (s) (t u : ℝ) {θ} (hθ : θ ≠ 0) :
    Ray.flow (g s) 0 t u (horLift s sphereH t θ) =
      Ray.dil (Real.exp (s.sign * a.rate s * (u - t))) (horLift s sphereH u θ) := /-impl-/
  (h.on s).hor_ray t u hθ

public theorem flow (s) (t u : ℝ) {θ} (hθ : θ ≠ 0) :
    horFlow s (g s) sphereH t u θ = ang θ := /-impl-/
  (h.on s).hor_flow t u hθ

public theorem factor (s) (t u : ℝ) {θ} (hθ : θ ≠ 0) :
    Ray.factor (g s) t u (horLift s sphereH t θ) =
      Real.exp (s.sign * a.rate s * (u - t)) := /-impl-/
  (h.on s).hor_factor t u hθ

public theorem growth (s) {μ} (hμ : 0 < μ) :
    HorGrowth s (g s) sphereH μ := /-impl-/
  (h.on s).growth hμ

public theorem gain (s) {r} (hr : r < a.rate s) :
    HorGain s (g s) sphereH r := /-impl-/
  (h.on s).gain hr

public theorem attractor (s) (k) : IsAttractor k s (g s) sphereH := /-impl-/
  (h.on s).attractor k

public theorem bi : BiAttractor g (fun _ => sphereH) := /-impl-/
  h.both

public theorem centerCones : CenterCones g (fun _ => sphereH) := /-impl-/
  h.center_pass

public theorem reach (small : a.rate .inner < Real.exp (-100)) :
    Reach g sphereH sphereH := /-impl-/
  h.reaches small

end Round

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
