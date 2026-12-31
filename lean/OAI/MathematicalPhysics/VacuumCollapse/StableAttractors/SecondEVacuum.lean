module

import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPrelude
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Constraint propagation through the backgrounds

We use wave death in the interior. In the exterior we propagate from
the overlap, up to levels of the radial certificate. This works also
when the certificate is still referenced to the unperturbed model.

See V E3. `Good.inside` (interior cylinder),
`Good.pre` (both cylinders up to and including the outer horizon).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Cyl Set Filter Topology

namespace ER

/-! ## Standard cylinder with no scale feedback -/

theorem grad4_zero_within {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {D : Set (X 4)} {x : X 4} (hd : UniqueDiffWithinAt ℝ D x) (hx : x ∈ D)
    (hf : f =ᶠ[𝓝[D] x] 0) : grad4 f x = 0 := /-impl-/ by
  have hz : fderiv ℝ f x = 0 := by
    by_cases h : DifferentiableAt ℝ f x
    · refine hd.eq h.hasFDerivAt.hasFDerivWithinAt ?_
      exact (hasFDerivAt_const (0 : E) x).hasFDerivWithinAt.congr_of_eventuallyEq hf
        (hf.eq_of_nhdsWithin hx)
    exact fderiv_zero_of_not_differentiableAt h
  funext i
  simp [grad4, pd, hz]

theorem grad4_zero_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {x : X 4} (hx : x ∈ tube 1)
    (hf : f =ᶠ[𝓝[tube 1] x] 0) : grad4 f x = 0 := /-impl-/
  grad4_zero_within (tube_uniqueDiffOn zero_lt_one x hx) hx hf

theorem Frozen.div_zero_tube {h : TenF} {x : X 4} (s : Frozen) (g : TenF)
    (hx : x ∈ tube 1) (hz : h =ᶠ[𝓝[tube 1] x] 0) : s.div g h x = 0 := /-impl-/ by
  unfold div
  rw [hz.eq_of_nhdsWithin hx, grad4_zero_tube hx hz]
  funext j
  simp [Raw.div, unpack]

/-- Low-regularity standard cylinder setting with no scale feedback.
No equation, horizon, or rim condition; single side. W is a channel window. -/
structure Studio (k : ℕ∞) (s : Side) (p : Settings) (W : Set (X 4)) (L : ℝ) (g : TenF) :
    Prop where
  field : COn k g (tube 1)
  temporal : ∀ x ∈ tube 1, Temporal (unpack (g x))
  periodic_g : Periodic g L
  base : p.RegBase k (tube 1)
  periodic : p.Periodic L
  ell : p.ell = Cyl.ell s
  scale : p.scale = []
  window : W ⊆ tube 1
  seamed : ∃ d > 0, p.Seamed ⊤ W d 0 L

namespace Studio
variable {k l : ℕ∞} {s : Side} {p : Settings} {W : Set (X 4)} {L : ℝ} {g : TenF}
    (h : Studio k s p W L g)
include h

local notation "S" => p.repeated 0 L
local notation "φ" => Cyl.ell s

theorem lower (hl : l ≤ k) : Studio l s p W L g := /-impl-/
  { h with field := h.field.lower hl, base := h.base.lower hl }

theorem pos : 0 < L := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed; exact hm.pos

theorem per_C : Periodic ((S).C g) L := /-impl-/
  congrFun ((h.periodic.rep_link 0 h.pos).C (.of_eq (funext h.periodic_g))).shift_eq

theorem z : Raw.z ∘ ((S).freeze g).a = grad4 φ := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  funext x
  rw [Function.comp_apply, hm.channels.rep_a h.scale, h.ell]
  rfl

theorem reg_a : COn k ((S).freeze g).a (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed; exact hm.a_reg h.base g

theorem lam (x : X 4) : ((S).freeze g).lam x = 0 * Real.exp (2 * φ x) := /-impl-/
  (congrFun (h.periodic.rep_lam g) x).trans (zero_mul _).symm

theorem rep_subset : repeatSet L W ⊆ tube 1 := /-impl-/ by
  rintro _ ⟨m, x, hx, rfl⟩
  exact (echo_tube (s := .inner)).mpr (h.window hx)

theorem ic_zero {c : VecF} (hz : EqOn c 0 (tube 1)) : (S).ic c = 0 := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  exact (hm.constraint.congr (hz.mono h.rep_subset)).trans (responseRep_zero ..)

theorem reg_C (hl : l + 1 ≤ k) : COn l ((S).C g) (tube 1) := /-impl-/
  fun x hx => Frozen.C_cAt (h.field.lower hl x hx) (h.temporal x hx)
    (h.reg_a.lower (le_self_add.trans hl) x hx)

/-- The constraint satisfies its homogeneous wave equation where there
is no cap stress (the latter vanishing even locally on the tube).
Bianchi, using the reduced equation. -/
theorem propagate (hk : 3 ≤ k) (hf : EqOn ((S).F g) 0 (tube 1))
    {x : X 4} (hx : x ∈ tube 1)
    (hz : ((S).pre g).f =ᶠ[𝓝[tube 1] x] 0) :
    (S).cF g ((S).C g) x = 0 := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  rw [Law.bianchi (h.field.lower hk x hx) (h.reg_a.lower (le_trans (by decide) hk) x hx)
    (ell_cAt _ _) (EventuallyEq.of_eq h.z) (Eventually.of_forall h.lam)
    (h.temporal x hx).lorentz.det (hm.ic_reg _ _), divPhys,
    Frozen.div_zero_tube _ _ hx, smul_zero]
  filter_upwards [hz, self_mem_nhdsWithin] with y he hy
  rw [Pi.add_apply, (Law.F_zero_iff _ (h.temporal y hy)).mp (hf hy), zero_add, he]

theorem vacuum_iff (hk : 2 ≤ k) {x : X 4} (hx : x ∈ tube 1)
    (hp : ((S).pre g).f x = 0) (hi : (S).ic ((S).C g) x = 0)
    (hc : (S).C g x = 0) (hd : grad4 ((S).C g) x = 0) :
    (S).F g x = 0 ↔ ric (tensor (physical φ g)) x = 0 := /-impl-/ by
  have hf : ((S).freeze g).f x = 0 := sub_eq_zero.mpr (hp.trans hi.symm)
  exact (Frozen.vacuum_iff (h.field.lower hk x hx) (h.temporal x hx)
    (h.reg_a.lower (le_trans (by decide) hk) x hx) (ell_cAt _ _) (EventuallyEq.of_eq h.z)
    (h.lam _) hf hc hd).trans (by rw [zero_smul])

end Studio
end ER

open ER

/-! ## Interior propagation -/

theorem Cyl.tube_shift {x : X 4} {R : ℝ} (hx : x ∈ tube R) (T : ℝ) :
    x + X.cons T 0 ∈ tube R := /-impl-/
  (echo_tube (s := .inner) (L := T)).mpr hx

/-- How to shift x into the block. -/
theorem Cyl.slip {L : ℝ} (hL : 0 < L) {x : X 4} (hx : x ∈ tube 1) :
    ∃ m : ℤ, x + X.cons (m*L) 0 ∈ Wave.cyl (ball 1) 0 L := /-impl-/ by
  obtain ⟨m, hm⟩ := (PeriodCompact.tube hL 1).slip hx
  exact ⟨m, hm.2, hm.1⟩

section Echo
variable {E : Type} {L : ℝ}

theorem ER.seam_shift (u : X 4 → E) (L T : ℝ) (y : X 3) :
    shift T u (X.cons L y) = shift (T+L) u (X.cons 0 y) := /-impl-/ by
  apply congrArg u
  funext i
  cases i using Fin.cases <;> simp [add_comm]

-- Viewed from y = x + (m*L, 0) in the block, n periods after x is n−m periods after y.

theorem ER.shift_after_slip (u : X 4 → E) (x : X 4) (m : ℤ) (n : ℕ) :
    shift (((n-m : ℤ) : ℝ)*L) u (x + X.cons (m*L) 0) = shift (n*L) u x := /-impl-/ by
  have t : (m : ℝ)*L + ((n-m : ℤ) : ℝ)*L = n*L := by push_cast; ring
  exact t ▸ congrFun (shift_shift u (m*L) (((n-m : ℤ) : ℝ)*L)) x

theorem ER.seam_after_slip (u : X 4 → E) (y : X 3) (m : ℤ) (n : ℕ) :
    shift (((n-m : ℤ) : ℝ)*L) u (X.cons L y) =
    shift (((↑(n+1)-m : ℤ) : ℝ)*L) u (X.cons 0 y) := /-impl-/ by
  have t : ((↑(n+1)-m : ℤ) : ℝ)*L = ((n-m : ℤ) : ℝ)*L + L := by push_cast; ring
  rw [seam_shift, t]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ER.shift_reg {k : ℕ∞} {u : X 4 → E} (hu : COn k u (tube 1)) (T : ℝ) :
    COn k (shift T u) (tube 1) := /-impl-/
  fun _ hx => (shift_cAt_iff ..).mpr (hu _ (tube_shift hx T))

/-- Whole-tube solution of a stable echoed equation: tends pointwise to zero
along echoes, starting anywhere. -/
theorem Wave.Dies.echo {k : ℕ∞} {F : (X 4 → E) → X 4 → E} {u : X 4 → E}
    (hd : Dies F k .out (ball 1) 0 L) (hL : 0 < L)
    (hu : COn k u (Cyl.tube 1)) (hs : EqOn (F u) 0 (Cyl.tube 1))
    (hc : ∀ m : ℤ, F (shift (m*L) u) = shift (m*L) (F u))
    {x : X 4} (hx : x ∈ Cyl.tube 1) :
    Tendsto (fun n : ℕ => shift (n*L) u x) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨m, hm⟩ := slip hL hx
  let t (n : ℕ) := ((↑n - m : ℤ) : ℝ)*L
  refine (hd (fun n => shift (t n) u) ?_ _ hm).congr (shift_after_slip u x m)
  refine ⟨fun n => ⟨fun _ hy => shift_reg hu _ _ hy.2, nofun, ?_⟩,
    fun n y _ => seam_after_slip .., fun n y _ => ?_⟩
  · rw [hc]
    exact fun _ hy => hs (tube_shift hy.2 _)
  · rw [pd_shift, pd_shift]
    exact seam_after_slip ..

end Echo

namespace ER

theorem field_of {k : ℕ∞} {g : TenF}
    (hg : ∀ x ∈ tube 1, GoodAt k (tensor g) x) :
    COn k g (tube 1) := /-impl-/
  fun x hx => cAt_tensor_iff.mp (hg x hx).smooth

variable {k j : ℕ∞} {p : Settings} {L : ℝ} {H : Horizon} {g : TenF} {γ : GField}

local notation "S" => p.repeated 0 L

namespace Settings

theorem Inner.studio (hp : p.Inner 0 L H) (hL : 0 < L)
    (he : p.ell = Cyl.ell .inner) (hh : IsHorizon j .inner γ univ H)
    (hr : p.RegBase k (tube 1))
    (hg : ∀ x ∈ tube 1, GoodAt k (tensor g) x) (hpg : Cyl.Periodic g L) :
    Studio k .inner p (room 0 L H) L g := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hp.channels
  exact ⟨field_of hg, fun x hx => (hg x hx).eventually_temporal.self_of_nhds, hpg,
    hr, hp.periodic, he, hp.scale,
    fun _ hx => (interior_subset (tailRoom_subset hh rfl (room_subset_tailRoom hx))).2,
    d, hd, hL, fun _ hx => hx.1, hc, by simp [ScaleEnds, hp.scale]⟩

theorem Inner.pre_zero (hp : p.Inner 0 L H) (g : TenF) :
    ((S).pre g).f = 0 := /-impl-/ by
  change p.f + responseRep 0 L p.cap g = 0
  rw [hp.f, hp.cap, zero_add]
  funext x
  simp [responseRep, shift, response_nil]

theorem Cap.studio (hp : p.Cap 0 L H) (hL : 0 < L)
    (he : p.ell = Cyl.ell .outer) (hh : IsHorizon j .outer γ univ H)
    (hr : p.RegBase k (tube 1))
    (hg : ∀ x ∈ tube 1, GoodAt k (tensor g) x) (hpg : Cyl.Periodic g L) :
    Studio k .outer p (tailRoom 0 L H) L g := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hp.channels
  exact ⟨field_of hg, fun x hx => (hg x hx).eventually_temporal.self_of_nhds, hpg,
    hr, hp.periodic, he, hp.scale, fun _ hx => (interior_subset (tailRoom_subset hh rfl hx)).2,
    d, hd, hL, fun _ hx => hx.1, hc, by simp [ScaleEnds, hp.scale]⟩

theorem Cap.ic_zero (hp : p.Cap 0 L H) : (S).ic = 0 := /-impl-/ by
  change responseRep 0 L p.constraint = 0
  funext c x
  simp [hp.constraint, responseRep, shift, response_nil]

end Settings

namespace Studio

theorem c_echo (h : Studio k .inner p (room 0 L H) L g)
    (hd : Wave.Dies ((S).cF g) 30 .out (ball 1) 0 L)
    {c : VecF} (hc : COn 30 c (tube 1)) (hs : EqOn ((S).cF g c) 0 (tube 1))
    {x : X 4} (hx : x ∈ tube 1) :
    Tendsto (fun n : ℕ => shift (n*L) c x) atTop (𝓝 0) := /-impl-/
  hd.echo h.pos hc hs (fun m => ((h.periodic.move 0 h.pos m).cF
    (.of_eq (shift_periods (funext h.periodic_g) m)) (.shifted c)).shift_eq.symm) hx

/-- Interior mechanism. No cap stress at all, so constraint is periodic,
propagates homogeneously and dies. Thus it vanishes identically; its
gradient and the C-feedback output vanish too. Vacuum follows. -/
theorem inner_vacuum (h : Studio k .inner p (room 0 L H) L g)
    (hp : p.Inner 0 L H) (hk : 31 ≤ k)
    (hf : EqOn ((S).F g) 0 (tube 1))
    (hd : Wave.Dies ((S).cF g) 30 .out (ball 1) 0 L) :
    ∀ x ∈ tube 1, (S).C g x = 0 ∧ ric (tensor (physical (Cyl.ell .inner) g)) x = 0 := /-impl-/ by
  have hz : EqOn ((S).C g) 0 (tube 1) := by
    intro x hx
    have ht := h.c_echo hd (h.reg_C hk) (fun _ hy =>
      h.propagate (le_trans (by decide) hk) hf hy (.of_eq (hp.pre_zero g))) hx
    refine tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n => ?_)
    simpa only [Int.cast_natCast, Law.C] using congrFun (shift_periods (funext h.per_C) n) x
  intro x hx
  refine ⟨hz hx, (h.vacuum_iff (le_trans (by decide) hk) hx
    (congrFun (hp.pre_zero g) x) (congrFun (h.ic_zero hz) x) (hz hx)
    (grad4_zero_tube hx ?_)).mp (hf hx)⟩
  exact mem_of_superset self_mem_nhdsWithin hz

end Studio
end ER

/-! ## Exterior propagation -/

namespace Cyl

-- begin internal

/-- Periodic height maximum argument. On D above height d, −height is
a clock; `Descends` precludes a height maximum there. -/
private theorem period_barrier {D : Set (X 4)} {L d : ℝ} {f : X 4 → ℝ} {g : GField}
    (hs : PeriodCompact L D)
    (hf : ContinuousOn f D) (hfp : Periodic f L)
    (hd : ∀ x ∈ D, d < f x → Wave.ClockAt (g x) (-f) x ∧ Wave.Descends (g x) D x) :
    ∀ x ∈ D, f x ≤ d := by
  intro x hx
  obtain ⟨z, hz, hm⟩ := hs.exists_isMaxOn ⟨x, hx⟩ hfp hf
  refine (hm hx).trans (le_of_not_gt fun hfz => ?_)
  obtain ⟨ht, he⟩ := hd z hz hfz
  apply he {-f} (by simpa using ht)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact fun he => (he.2 (-f) (by simp)).not_ge (neg_le_neg (hm hw))

-- end internal

theorem clock_neg {A : Mat 4} {f : X 4 → ℝ} {x : X 4}
    (ht : Temporal A) (hr : CAt 1 f x)
    (hd : ∀ v, v 0 = 1 → Future A dtCov v → fderiv ℝ f x v < 0) :
    Wave.ClockAt A (-f) x := /-impl-/ by
  refine (Wave.clock_deriv ht (show CAt 1 (-f) x from hr.neg)).mpr fun v hv hne => ?_
  have hp := ht.dot_pos hv hne
  rw [dtCov_dot] at hp
  have he := hd _ (by simp [hp.ne']) (hv.smul (inv_pos.mpr hp).le)
  rw [map_smul, smul_eq_mul] at he
  rw [fderiv_neg, neg_apply, neg_pos]
  exact neg_of_mul_neg_right he (inv_pos.mpr hp).le

end Cyl

namespace ER

variable {k : ℕ∞} {p : Settings} {L : ℝ} {H : Horizon} {g : TenF}

local notation "S" => p.repeated 0 L

theorem Settings.Cap.pre_zero (hp : p.Cap 0 L H) (hh : Cyl.Periodic H L) {x : X 4}
    (hx : 0 ≤ gap H x) :
    ((S).pre g).f x = 0 := /-impl-/ by
  change p.f x + responseRep _ _ _ _ _ = _
  have hf : p.f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx.not_gt (hp.supported h))
  rw [hf, zero_add]
  obtain ⟨_, _, hc⟩ := hp.channels
  apply responseRep_out hc.cap
  intro m hy
  exact hy.2.not_ge (((gap_periodic hh).int_mul m x).symm ▸ hx)

namespace Studio

variable (h : Studio k .outer p (tailRoom 0 L H) L g)
    (hp : p.Cap 0 L H) (hh : Periodic H L) (hk : 3 ≤ k)
    (hs : EqOn ((p.repeated 0 L).F g) 0 (tube 1))
include h hp hh hk hs

local notation "c" => Law.C S g

theorem outer_hom {D : Set (X 4)} (hd : D ⊆ tube 1)
    (hg : ∀ x ∈ D, ∀ᶠ y in 𝓝[tube 1] x, 0 ≤ gap H y) :
    HomOn g c D := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  have hk' : 2 ≤ k := le_trans (by decide) hk
  have hr : ((S).freeze g).RegOn g D := {
    temporal := fun _ hx => h.temporal _ (hd hx)
    field := fun _ hx => h.field.lower hk' _ (hd hx)
    aux := fun _ hx => h.reg_a.lower hk' _ (hd hx)
    lam := by rw [h.periodic.rep_lam]; exact fun _ _ => contDiffAt_const
    f := fun _ hx => (hm.f_reg h.base g).lower (le_trans (by decide) hk) _ (hd hx)
  }
  refine hr.c_hom (fun _ hx => h.reg_C hk _ (hd hx)) fun x hx => ?_
  have hv := h.propagate hk hs (hd hx) ((hg x hx).mono fun _ => hp.pre_zero hh)
  rwa [Law.cF, hp.ic_zero, Pi.zero_apply,
    Frozen.div_zero_tube _ _ (hd hx) (.refl ..), smul_zero, sub_zero] at hv

/-- Exterior mechanism. Where f > d, no cap stress, so constraint propagates
locally (no memory terms). It has bad set (support) with the descent property;
here we need that constraint vanishes already on the overlap, so no trouble
at the rim. Conclude by the periodic barrier. -/
theorem outer_height (ho : EqOn c 0 over) {f : X 4 → ℝ} {d : ℝ}
    (hf : COn 1 f (tube 1)) (hfp : Periodic f L)
    (hg : ∀ x ∈ tube 1, d < f x → 0 ≤ gap H x)
    (ht : ∀ x ∈ tube 1, d < f x → Wave.ClockAt (tensor g x) (-f) x) :
    ∀ x ∈ tube 1, d < f x → c x = 0 := /-impl-/ by
  have hc : ContinuousOn f (tube 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  let D := {x ∈ tube 1 | d < f x}
  have hn x (hx : x ∈ D) : D ∈ 𝓝[tube 1] x :=
    inter_mem self_mem_nhdsWithin ((hc x hx.1) (lt_mem_nhds hx.2))
  have hom : HomOn g c D :=
    h.outer_hom hp hh hk hs (fun _ => And.left) (fun x hx =>
      mem_of_superset (hn x hx) fun y hy => hg y hy.1 hy.2)
  have sub : bad c (tube 1) ⊆ tube 1 := bad_subset (tube_closed _)
  have barrier : ∀ x ∈ bad c (tube 1), f x ≤ d := by
    have htube := PeriodCompact.tube h.pos 1
    have hs : PeriodCompact L (bad c (tube 1)) := by
      refine htube.subset sub bad_closed (Periodic.closure_mem fun x => ?_)
      exact congrArg₂ And (htube.periodic x) (congrArg (· ≠ 0) (h.per_C x))
    refine period_barrier (g := tensor g) hs (hc.mono sub) hfp fun x hx hd => ?_
    refine ⟨ht x (sub hx) hd, hom.descends_local (sub hx) hx (hn x ⟨sub hx, hd⟩) ?_⟩
    have hr : rad x < 1 := by
      by_contra! hn
      apply not_bad.mpr _ hx
      have height : 0.5 < rad x := lt_of_lt_of_le (by norm_num) hn
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_rad.continuousAt (lt_mem_nhds height))]
      exact fun y hy hz => ho ⟨le_of_lt hz, hy⟩
    refine ⟨∅, by simp, ?_⟩
    have hn' : tube 1 ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (by rwa [tube_interior])
    filter_upwards [hn'] with y hy
    simp [hy]
  exact fun x hx hfx => zero_not_bad hx fun hb => hfx.not_ge (barrier x hb)

/-- Close up to the boundary for vacuum. -/
theorem outer_vacuum (ho : EqOn c 0 over) {f : X 4 → ℝ} {d : ℝ}
    (hf : COn 1 f (tube 1)) (hfp : Periodic f L)
    (hg : ∀ x ∈ tube 1, d < f x → 0 ≤ gap H x)
    (ht : ∀ x ∈ tube 1, d < f x → ∀ v : X 4, v 0 = 1 →
      Future (tensor g x) dtCov v → fderiv ℝ f x v < 0)
    {x : X 4} (hx : x ∈ tube 1) (hxg : 0 ≤ gap H x)
    (hcl : x ∈ closure {y ∈ tube 1 | d < f y}) :
    c x = 0 ∧ ric (tensor (physical (Cyl.ell .outer) g)) x = 0 := /-impl-/ by
  have hc := h.outer_height hp hh hk hs ho hf hfp hg fun y hy hd =>
    clock_neg (h.temporal y hy) (hf y hy) (ht y hy hd)
  have hz (y : X 4) (hy : y ∈ tube 1) (hd : d < f y) : grad4 c y = 0 := by
    refine grad4_zero_tube hy ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hf y hy).continuousAt (lt_mem_nhds hd))]
    exact hc
  have reg : CAt 1 c x := h.reg_C (le_trans (by decide) hk) x hx
  have fr := mem_closure_iff_frequently.mp hcl
  have cv : c x = 0 :=
    tendsto_nhds_unique_of_frequently_eq reg.continuousAt tendsto_const_nhds
      (fr.mono fun y hy => hc y hy.1 hy.2)
  have dz : grad4 c x = 0 :=
    tendsto_nhds_unique_of_frequently_eq
      (grad4_cAt (k := 0) reg).continuousAt tendsto_const_nhds
      (fr.mono fun y hy => hz y hy.1 hy.2)
  exact ⟨cv, (h.vacuum_iff (le_trans (by decide) hk) hx (hp.pre_zero hh hxg)
    (by rw [hp.ic_zero]; rfl) cv dz).mp (hs hx)⟩

end Studio
end ER

/-! ## Assembly -/

namespace CoreModel

variable {k : ℕ∞} {m : CoreModel}

theorem pull (hg : Good k m.G) (s : Side) :
    EqOn (m.g s) (pullTen (cross s) (m.g s.other)) over := /-impl-/
  fun _ hx => (pack_unpack _).symm.trans (congrArg pack (hg.agree_side s hx))

theorem per_field {s : Side} {L : ℝ} (hp : Periodic (m.G s) L) :
    Periodic (m.g s) L := /-impl-/
  fun x => (pack_unpack _).symm.trans ((congrArg pack (hp x)).trans (pack_unpack _))

end CoreModel

namespace Background

/-- The constraint zero transfers across the overlap by compatibility. -/
theorem constraint_over {b : Background} {H : Side → Horizon}
    (hs : Setup b.L H b.par) (hL : 0 < b.L) (hh : ∀ s x, H s x < 0.5)
    (hr : b.RegPar 2) (hg : Cyl.Good 2 b.G)
    (hi : EqOn ((b.law .inner).C (b.g .inner)) 0 (tube 1)) :
    EqOn ((b.law .outer).C (b.g .outer)) 0 over := /-impl-/ by
  have reg (s) : COn 2 (b.g s) over :=
    fun _ hx => field_of (hg.good s) _ hx.2
  have ht (s) : ∀ x ∈ over, Temporal (b.G s x) :=
    fun _ hx => (hg.good s _ hx.2).eventually_temporal.self_of_nhds
  have he := hs.corresponds_over hL hh (fun s => (hr s).mono (fun _ => And.right))
    (by decide) (reg .inner) (ht _) (reg .outer) (ht _) (CoreModel.pull hg _)
  intro x hx
  refine (he.C hx).trans ?_
  change (jac _ _).tp.mv ((b.law .inner).C _ _) = 0
  rw [hi (he.maps hx).2]
  ext
  simp [Mat.mv]

namespace Good

variable {b : Background} {c : Source.Config} [c.EReady]

private theorem size50 : (50 : ℕ∞) ≤ 4*c.M :=
  le_trans (by decide) size_200

variable (h : b.Good c)
include h

theorem studio_i {g : TenF} (hg : Periodic g b.L)
    (hgood : ∀ x ∈ tube 1, GoodAt 50 (tensor g) x) :
    Studio 50 .inner (b.par .inner) (room 0 b.L (b.H .inner)) b.L g := /-impl-/
  h.setup.inner.studio h.geometry.geo.pos (h.setup.ell _) (h.geometry.geo.horizon _)
    ((h.reg _).lower size50) hgood hg

theorem inside :
    ∀ x ∈ tube 1, (b.law .inner).C (b.g .inner) x = 0 ∧ ric (phys ell b.G .inner) x = 0 := /-impl-/
  (h.studio_i (h.geometry.periodic .inner) ((h.geometry.geo.good.of_le size50).good _))
    |>.inner_vacuum h.setup.inner (by decide) (fun _ => h.solved _ _) h.inner

/-- Propagate zero constraint at given settings. Use a certificate of b,
assuming it has the clock property above the cutoff d even at b'.
Conclusion either strictly above that cutoff or (for d = 0) anywhere
through the horizon of b. -/
theorem farther {k : ℕ∞} {f : X 4 → ℝ} {μ : ℝ}
    (hc : Cert k .outer (b.G .outer) univ (b.H .outer) f μ)
    (hk : 1 ≤ k) (hf : Periodic f b.L) {d : ℝ} (hd : 0 ≤ d)
    {b' : Background} (hl : b'.L = b.L) (hp : b'.par = b.par)
    (hg : Cyl.Good 50 b'.G) (hper : ∀ s, Periodic (b'.G s) b'.L)
    (hsol : b'.Solved)
    (hi : ∀ x ∈ tube 1, (b'.law .inner).C (b'.g .inner) x = 0)
    (ht : ∀ x ∈ tube 1, d < f x - 0.25 → ∀ v : X 4, v 0 = 1 →
      Future (b'.G .outer x) dtCov v → fderiv ℝ f x v < 0)
    (x : X 4) (hx : x ∈ tube 1)
    (he : d < f x - 0.25 ∨ d = 0 ∧ 0 ≤ gap (b.H .outer) x) :
    (b'.law .outer).C (b'.g .outer) x = 0 ∧ ric (phys ell b'.G .outer) x = 0 := /-impl-/ by
  have hs : Setup b'.L b.H b'.par := by rw [hl, hp]; exact h.setup
  have hL : 0 < b'.L := hl.symm ▸ h.geometry.geo.pos
  have hr : b'.RegPar 50 := fun s => by rw [hp]; exact (h.reg s).lower size50
  have hor := h.geometry.geo.horizon
  have ho := constraint_over hs hL (fun s => (hor s).lt_half_univ)
    (fun s => (hr s).lower (by decide)) (hg.of_le (by decide)) (fun _ => hi _)
  have studio := hs.cap.studio hL (hs.ell _) (hor _) (hr _) (hg.good .outer)
    (CoreModel.per_field (hper _))
  have pos y (hy : y ∈ tube 1) (he : d+0.25 < f y) : 0 ≤ gap (b.H .outer) y :=
    not_lt.mp fun hz =>
      (lt_of_le_of_lt (le_add_of_nonneg_left hd) he).not_gt ((hc.lt y trivial hy).mpr hz)
  have reg : COn 1 f (tube 1) := fun y hy => (hc.reg y trivial hy).lower hk
  have hx' := he.elim (fun h => pos x hx (lt_sub_iff_add_lt.mp h)) And.right
  refine studio.outer_vacuum hs.cap (by rw [hl]; exact h.geometry.geo.horPeriodic _)
    (by decide) (fun _ => hsol _ _) ho reg (hl.symm ▸ hf)
    pos (fun y hy he => ht y hy (lt_sub_iff_add_lt.mpr he)) hx hx' ?_
  -- For d = 0, show that x is in the closure even if on the horizon.
  rcases he with he|⟨rfl, _⟩
  · exact subset_closure ⟨hx, lt_sub_iff_add_lt.mp he⟩
  rw [zero_add]
  have hv : 0.25 ≤ f x := not_lt.mp fun h => hx'.not_gt ((hc.lt x trivial hx).mp h)
  rcases hv.lt_or_eq with hv|hv
  · exact subset_closure ⟨hx, hv⟩
  have hz := (hor _).rad_mem trivial ((hc.eq x trivial hx).mp hv.symm)
  have hn : tube 1 ∈ 𝓝 x := by
    rw [← mem_interior_iff_mem_nhds, tube_interior]
    exact hz.2.trans (by norm_num)
  -- The certificate slopes strictly there, so no local maximum.
  rw [mem_closure_iff_frequently]
  intro hh
  have hm : IsLocalMax f x := by
    filter_upwards [hh, hn] with y hy hmem
    exact not_lt.mp fun h => hy ⟨hmem, hv.trans_lt h⟩
  have hm' := hc.pos.trans_le (hc.slope x trivial hx hx')
  rw [hm.fderiv_eq_zero] at hm'
  exact lt_irrefl _ hm'

theorem pre (s : Side) {x : X 4} (hx : x ∈ tube 1)
    (hpre : s = .outer → 0 ≤ gap (b.H .outer) x) :
    (b.law s).C (b.g s) x = 0 ∧ ric (phys ell b.G s) x = 0 := /-impl-/ by
  cases s
  · exact h.inside x hx
  obtain ⟨f, μ, hc, hf⟩ := h.geometry.geo.cert .outer
  have hk : 1 ≤ c.M-10 := by have := Source.Config.EReady.large (c := c); omega
  refine h.farther hc (by exact_mod_cast hk) hf le_rfl rfl rfl
    (h.geometry.geo.good.of_le size50) h.geometry.geo.periodic h.solved
    (fun _ hy => (h.inside _ hy).1) ?_ x hx (.inr ⟨rfl, hpre rfl⟩)
  intro y hy he v hv hv'
  have hz : 0 ≤ gap (b.H .outer) y :=
    not_lt.mp fun h => (sub_pos.mp he).not_gt ((hc.lt y trivial hy).mpr h)
  have hneg := (mul_pos hc.pos he).trans_le (hc.speed y trivial hy hz v hv hv')
  simpa [Side.sign] using hneg

end Good
end Background

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
