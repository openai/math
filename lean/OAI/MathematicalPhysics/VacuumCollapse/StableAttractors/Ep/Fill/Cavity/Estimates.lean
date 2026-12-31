module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthEngineRegForms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthInteriorPrefix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Reference

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Filled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-! # EFill estimates

Shared tools for the filling argument: estimate the metric-dependent
expressions, prepare and apply the high-frequency solver, propagate
supported fields.

* Regular jet expressions respect the metric profiles at the working
  scale K. (`Profile` bundles the estimates and lets us work directly
  with the expression of interest.) `Budget` for later estimates when
  derivatives of g itself have small losses.
* At the rim scale the coefficient losses on templates are sufficiently
  small compared to cavity width, for thinness hypotheses.
* `Solver`: linear templates for a wave, prepared for the support theorem.
  `Chamber`: regular template metric; supplies solvers via reference
  stability and these estimates.
* `Solver.solve_periodic`, `Solver.propagate`: tools respectively for
  supported correction and propagation of smallness from wedge.
* `Solver.lift`: lift a wedge solve in powers through the cavity,
  for actual coefficients sufficiently close to templates there.
* Lastly, Bianchi estimates, for the constraint step.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity

set_option autoImplicit false

open scoped Price Tactic.Generic

open scoped Accelerate
open Cyl ER Set Filter Topology ER.Inp Fourth.Twin

variable {D W : ℋ Zone} {E : Type} [NormedAddCommGroup E]
  {S : Scale} {v : View S (X 4)} {n : ℕ} {x b c : ℝ}

/-! ## Adding and splitting bounds -/

section
variable {f g h : ℋ (X 4 → E)}

lemma bd_trans (hf : v.Bd b (f - g)) (hh : v.Bd b (g - h)) :
    v.Bd b (f - h) := fun z hz => by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using (hf z hz).add (hh z hz)

variable [NormedSpace ℝ E]

lemma low_split (hw : (V W).Low n b f) (hd : (V (D \ W)).Low n b f) :
    (V D).Low n b f := by
  intro z hz
  by_cases h : Ev (z ∈ W)
  · exact hw z h
  · exact hd z (hz.and (Ev.not_iff.mpr h))

lemma band_split (hw : (V W).Band n x b f) (hd : (V (D \ W)).Band n x b f) :
    (V D).Band n x b f := fun m => low_split (hw m) (hd m)

/-- Null from agreement as germs (regularity of neither side needed). -/
lemma null_germs (he : ∀ z : ℋ (X 4), v.has z → Ev (f =ᶠ[𝓝 z] g)) :
    v.Null (f - g) :=
  View.Null.zero.germ fun z hz => (he z hz).mono fun h => h.mono fun _ hx =>
    (sub_eq_zero.mpr hx).symm

lemma null_refl (f : ℋ (X 4 → E)) : v.Null (f - f) :=
  null_germs fun _ _ => .all .rfl

end

/-! ## Fixed settings and input jets -/
variable {g g' w : ℋ TenF} [NormedSpace ℝ E] {s t : ℋ Frozen}
  {f : Inp ℝ → E}

/-- Difference estimate for input jets. -/
lemma input_diff (hg : v.Low (n+2) b g)
    (hd : v.Low (n+2) c (g' - g))
    (hs : v.Low n c (t.data - s.data)) :
    v.Low n c (t.input g' - s.input g) :=
  (hd.withData hs).germ fun y hy => by
    evt [hg.uc y hy 2 (by exact_mod_cast Nat.le_add_left ..),
      hd.uc y hy 2 (by exact_mod_cast Nat.le_add_left ..)] with hg hd
    exact withData_sub (by simpa only [Pi.sub_apply, add_sub_cancel] using! hg.add hd) hg _ _

lemma data_diff (ha : Soft D s.a)
    (h : (V D).Null (t.a - s.a)) (hl : (V D).Null (t.lam - s.lam))
    (hf : (V D).Null (t.f - s.f)) :
    (V D).Null (t.data - s.data) := by
  have ha' : Soft D t.a := by
    simpa only [sub_add_cancel] using Soft.add h.uc ha
  refine (View.Null.data (s := ⟨t.a - s.a, t.lam - s.lam, t.f - s.f⟩) h hl hf).germ ?_
  intro y hy
  evt [ha' y hy 1 le_top, ha y hy 1 le_top] with ht hs
  exact Frozen.data_sub ht hs

section
variable [Epoch] [Ladder] [Env]

lemma active_data :
    (V (tube 1)).Null (active.data - bg.data) :=
  data_diff (soft_of bg_smooth) (null_refl _)
    (View.Null.zero.congr (Env.setPoint.lam.mono fun he => by
      change _ = active.lam - 0
      rw [he, sub_zero]
      rfl))
    (by simpa only [bg, sub_zero] using Env.setPoint.f.restrict View.of_sub_all)

lemma data_low (hd : Ev (D ⊆ tube 1)) :
    (View.of S D).Low n 0 bg.data := by
  refine .data (View.low_of.mpr fun y hy => ?_) .zero .zero
  simp only [Real.rpow_zero]
  exact (bg_sym ((hd.and hy).mono fun h => h.1 h.2)).of_ordinary.lower le_top

lemma data_band (hd : Ev (D ⊆ tube 1)) :
    (V D).Band n x 0 bg.data := fun _ =>
  (data_low hd).grow (by rw [zero_add]; positivity)

lemma input_per (h : Ev (Periodic g Δ)) : Ev (Periodic (bg.input g) Δ) := by
  evt [h, bg_per] with hg ha
  have link : FrozenLink univ Δ bg bg :=
    ⟨Match.of_eq (funext ha), Match.zero, Match.zero⟩
  exact congrFun (link.input (Match.of_eq (funext hg))).shift_eq

end

lemma F_as (s : Frozen) (g : TenF) : s.F g = fun y => localF (s.input g y) := rfl

lemma C_as (s : Frozen) (g : TenF) : s.C g = fun y => localC (s.input g y) := rfl

lemma F_per [Epoch] [Ladder] [Env] (h : Ev (Periodic g Δ)) : Ev (Periodic (bg.F g) Δ) := by
  simp only [F_as]
  exact (input_per h).mono fun hp z => congrArg localF (hp z)

/-! ## Tame bounds

`Profile D n x b g` describes a metric with sufficient control
at order n+2 for jet expression estimates through n, and beyond
that with cap x. Constants b in use are zero on regular templates
and tiny positive (`scuff`) on the actual nominal metric. The cost
`Pay b c f` allows the overhead c for expression f; regular
expressions have cost zero at b=0, and typically cost `fee`
(still tiny) at b=scuff.
-/

/-- Overhead c suffices when input jets may already cost b. -/
def Pay (b c : ℝ) (f : Inp ℝ → E) : Prop :=
  ∃ N : ℕ, TaylorCost (X 4) f N ∧ N*b + b ≤ c

@[price_unfold] def scuff [Epoch] := a * Epoch.big 47_065_000
@[price_unfold] def fee [Epoch] := a * Epoch.big 47_067_000

/-- The absolute threshold: transfer at zero loss for regular-bounded metrics.
We require a Taylor witness, so these inputs can also be used any time
the loss does not matter (e.g., transferring negligibility). -/
theorem Pay.zero [FiniteDimensional ℝ E] (hf : VReg f) : Pay 0 0 f := by
  obtain ⟨N, h⟩ := hf.taylor (X 4)
  exact ⟨N, h, by simp⟩

theorem pay_F : Pay 0 0 localF := .zero vreg_localF

theorem pay_eCoeff : Pay 0 0 eCoeff := .zero vreg_eCoeff

theorem pay_cCoeff : Pay 0 0 cCoeff := .zero vreg_cCoeff

theorem pay (hf : Pay 0 0 f) : Usually (Pay scuff fee f) := by
  obtain ⟨N, h, _⟩ := hf
  generic e =>
    refine ⟨N, h, ?_⟩
    have : Ladder := demand% ladder
    have hn := demand% (Early.const 10 (N : ℝ)).lt_big
    calc
      _ ≤ Epoch.big 10 * scuff + scuff :=
        add_le_add_left (mul_le_mul_of_nonneg_right hn.le (by price only)) _
      _ ≤ fee := by price only

variable [Epoch]

omit [Epoch] in
theorem Firm.cv (h : Firm D g) (s : ℋ Frozen) (z : ℋ (X 4)) (hz : Ev (z ∈ D)) :
    ∃ a, Cv (s.input g z).g a ∧ Temporal (unpack a) := by
  obtain ⟨a, ht, ha⟩ := h z hz
  exact ⟨a, ha, ht⟩

structure Profile (D : ℋ Zone) (n : ℕ) (x b : ℝ) (g : ℋ TenF) : Prop where
  zone : District D
  firm : Firm D g
  ok : 0 ≤ b
  band : (V D).Band (n+2) x b g

namespace Profile

variable (h : Profile D n x b g)
include h

theorem lower {m : ℕ} (hm : m ≤ n) : Profile D m x b g :=
  ⟨h.zone, h.firm, h.ok, h.band.lower (by omega)⟩

theorem restrict (hw : District W) (hd : Ev (W ⊆ D)) :
    Profile W n x b g :=
  ⟨hw, h.firm.mono hd, h.ok, h.band.restrict (View.of_sub hd)⟩

variable [Ladder] [Env]

theorem input : (V D).Band n x b (bg.input g) :=
  h.band.input ((data_band h.zone.sub).grow h.ok)

theorem expr (hf : Pay b c f) : (V D).Band n x c (fun z => f (bg.input g z)) := by
  obtain ⟨_, hn, hc⟩ := hf
  exact (hn.band h.zone.reg h.input h.ok (h.firm.cv bg)).grow hc

theorem cap (hf : Pay 0 0 f) :
    (V D).Cap x (fun z => f (bg.input g z)) := by
  obtain ⟨N, hn, _⟩ := hf
  exact (h.expr ⟨N, hn, le_rfl⟩).cap

theorem diff (hf : Pay b c f)
    {d : ℝ} (hg : (V D).Low (n+2) d (g' - g)) (hd : d < 0) :
    (V D).Low n (d + c) (fun z => f (bg.input g' z) - f (bg.input g z)) := by
  obtain ⟨N, hn, hc⟩ := hf
  have hh : (V D).Low n d (bg.input g' - bg.input g) :=
    input_diff h.band.low hg (null_refl _ _ _)
  apply (hn.low_diff h.zone.reg h.input.low h.input.bd h.ok h.ok (h.firm.cv bg)
    (hh.grow (le_add_of_nonneg_right h.ok)) hh.bd hd).grow
  rwa [add_assoc, add_le_add_iff_left]

theorem null (hf : Pay 0 0 f)
    (hg : (V D).Null (g' - g)) (ht : (V D).Null (t.data - bg.data)) :
    (V D).Null ((fun z => f (t.input g' z)) - fun z => f (bg.input g z)) := by
  obtain ⟨N, hn, _⟩ := hf
  have hh : (V D).Null (t.input g' - bg.input g) := fun m c =>
    input_diff (h.band _) (hg _ c) (ht _ _)

  refine (View.null_iff_band n x).mpr fun c => ?_
  obtain ⟨d, hd⟩ := exists_lt (min 0 (c - b - N*b))
  obtain ⟨hd, hc⟩ := lt_min_iff.mp hd
  exact (hn.band_diff h.zone.reg h.input h.ok (h.firm.cv bg) hh.band hd).grow
    (by rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]; exact hc.le)

theorem F_null (hg : (V D).Null (g' - g)) (ht : (V D).Null (t.data - bg.data)) :
    (V D).Null (t.F g' - bg.F g) := by
  simp only [F_as]
  exact h.null pay_F hg ht

end Profile

namespace Profile

variable [Ladder] [Env]
variable (h : Profile D n x 0 g)
include h

theorem F : (V D).Band n x 0 (bg.F g) := by
  simp only [F_as]
  exact h.expr pay_F

theorem F_diff (hg : (V D).Low (n+2) c (g' - g)) (hc : c < 0) :
    (V D).Low n c (bg.F g' - bg.F g) := by
  simp only [F_as]
  exact (h.diff pay_F hg hc).grow (by simp)

omit [Epoch] [Ladder] [Env] h in
private theorem derivative {g w : TenF} {z : X 4} (hg : CAt 2 g z)
    (ht : Temporal (tensor g z)) (hw : CAt 2 w z) (s : Frozen) :
    ∀ᶠ y in 𝓝 z, fderiv ℝ localF (s.input g y) (s.input (g+w) y - s.input g y)
      = single (s.eWave g) w y := by
  filter_upwards [hg.eventually (by decide), hw.eventually (by decide),
    hg.continuousAt.eventually (temporal_eventually ht)] with y hg hw ht
  rw [Frozen.input_add s hg hw, add_sub_cancel_left,
    fderiv_localF (j := s.input g y) (good_of_temporal ht)]
  exact s.linF_eq_acc ht hw

theorem F_quad (hw : (V D).Low (n+2) c w) (hc : c < 0) :
    (V D).Low n (2*c) (bg.F (g+w) - bg.F g - single (red g) w) := by
  simp only [F_as]
  obtain ⟨N, hn, _⟩ := pay_F
  have hd : (V D).Low n c (bg.input (g+w) - bg.input g) :=
    input_diff h.band.low (by simpa using hw) (null_refl _ _ _)
  apply ((hn.low_quad h.zone.reg h.input.low h.input.bd le_rfl le_rfl (h.firm.cv bg)
    (hd.grow (by rw [add_zero])) hd.bd hc).grow (by simp)).germ
  intro z hz
  evt [h.band.uc z hz 2 le_top, h.firm.temporal,
    hz, hw.uc z hz 2 (by exact_mod_cast Nat.le_add_left ..)] with hg ht hz hw
  filter_upwards [derivative hg (ht z hz) hw bg] with y he
  exact congrArg (_ - ·) he

end Profile

omit [Epoch] in
lemma input_germ {s t : Frozen} {g h : TenF} {z : X 4}
    (hg : g =ᶠ[𝓝 z] h) (hs : s.data =ᶠ[𝓝 z] t.data) :
    s.input g =ᶠ[𝓝 z] t.input h := withData_congr hg hs

omit [Epoch] in
lemma F_germ {s t : Frozen} {g h : TenF} {z : X 4}
    (hg : g =ᶠ[𝓝 z] h) (hs : s.data =ᶠ[𝓝 z] t.data) :
    s.F g =ᶠ[𝓝 z] t.F h := by
  simp only [F_as]
  exact (input_germ hg hs).mono fun _ he => congrArg localF he

variable [Ladder] [Env]

lemma Firm.F_smooth (h : Firm D g) (hd : Ev (D ⊆ tube 1)) (hg : Ev (COn ⊤ g D)) :
    Ev (COn ⊤ (bg.F g) D) := by
  evt [h.temporal, hd, hg, bg_data] with ht hd hg hs
  intro z hz
  exact Frozen.F_cAt (hg z hz) (ht z hz) (hs z (hd hz))

lemma Firm.C_smooth (h : Firm D g) (hd : Ev (D ⊆ tube 1)) (hg : Ev (COn ⊤ g D)) :
    Ev (COn ⊤ (bg.C g) D) := by
  evt [h.temporal, hd, hg, bg_smooth] with ht hd hg hs
  intro z hz
  exact Frozen.C_cAt (hg z hz) (ht z hz) (hs z (hd hz))

/-! ## Thinness -/

/-- Expression bounds at the intermediate scale: growth through high
orders does not compound, since value bounds are uniform. -/
lemma Scene.high_expr (h : Scene D g) (hf : Pay 0 0 f) :
    (Z D).Low through (0.09 * α) (fun z => f (bg.input g z)) := by
  obtain ⟨N, hn, _⟩ := hf
  have hα : 0 ≤ 0.09 * α := by price only
  have hlo : (Z D).Low (0+2) 0 g := by
    refine View.low_of.mpr fun y hy => ?_
    simp only [Real.rpow_zero]
    exact (h.sym hy).of_ordinary.lower (by decide)
  apply (hn.low h.district.reg
    (h.high.input ((data_low h.district.sub).grow hα))
    (hlo.input (data_low h.district.sub)).bd le_rfl hα (h.firm.cv bg)).grow
  simp

/-- Available cavity radius. -/
def radius : ℋ ℝ := rimDelta ^ (0.6 * α)

variable {r γ : ℋ ℝ} {ι : Type} [Fintype ι] {A : ℋ (Wave.LinearEq ι)}

lemma Level.slice (hr : Level r) :
    Ev (∀ t, ∃ p : X 3, ∀ z ∈ CavityZone r, z 0 = t → dist z.tail p ≤ radius) := by
  evt [hr.level] with h
  intro t
  refine ⟨(station.orbit.ray t).tail, ?_⟩
  rintro z hz rfl
  apply le_trans _ (h.cavity z hz.1 hz.2)
  rw [dist_eq_norm, dist_eq_norm, ← X.tail_sub]
  exact X.norm_tail_le _

lemma red_per (hp : Ev (Periodic g Δ)) : Ev (Periodic (red g) Δ) :=
  (input_per hp).mono fun h z => congrArg eCoeff (h z)

/-! ## Propagation setup

`Solver` is the package of estimates needed for HFMax with cavity
support at the current order/cap/growth, independent of the shape of
wave. We will use it three ways:

* solve in powers with cavity support;
* periodic variant used in Newton steps;
* direct estimates, including the constraint propagation estimate.

For a template `Chamber` we get all these inputs for both wave
shapes of interest.
-/

structure Solver [DecidableEq ι] (r : ℋ ℝ) (n : ℕ) (x : ℝ) (γ : ℋ ℝ)
    (A : ℋ (Wave.LinearEq ι)) : Prop where
  level : Level r
  stable (k : ℕ) (hk : n ≤ k) : HFMax.Stable (work r) A k γ
  regular : Ev (HFMax.Regular (wedge r) A)
  thin : HFMax.Thin (work r) A n radius
  band : (V (work r)).Band n x 0 A

structure Chamber (r : ℋ ℝ) (n : ℕ) (x : ℝ) (g : ℋ TenF) : Prop where
  level : Level r
  D : Scene (work r) g
  W : Scene (wedge r) g
  band : (V (work r)).Band (n+2) x 0 g
  lo : 10 ≤ n
  hi : n ≤ through

namespace Chamber
open scoped Dominance

variable (h : Chamber r n x g)
include h

lemma profile : Profile (work r) n x 0 g :=
  ⟨h.level.D, h.D.firm, le_rfl, h.band⟩

lemma thin {f : Inp ℝ → Wave.Coeff ι} (hf : Pay 0 0 f) :
    HFMax.Thin (work r) (fun z => f (bg.input g z)) n radius := by
  have hp : Ev (0 < radius) := .all (Real.rpow_pos_of_pos rimDelta_pos _)
  have hd : ζ.Bd (-0.6 * α) radius := by
    unfold radius
    dominance only [δscale, rimDeltaJump.pos]
  exact .of_low h.D.district.sub hp hd
    ((h.D.high_expr hf).lower ((Nat.sub_le ..).trans h.hi)) (by price! only)

lemma solve_red (hc : Cv γ c) (hc' : (root+1 ≤ n ∧ 0 ≤ c) ∨ 1 ≤ c) :
    Solver r n x γ (red g) where
  level := h.level
  stable _ hk := h.D.stable_red (h.lo.trans hk) hc (by
    rcases hc' with ⟨hn, hc⟩ | hc
    · exact .inl ⟨hn.trans hk, hc⟩
    · exact .inr (.inl hc))
  regular := h.W.regular_red
  thin := h.thin pay_eCoeff
  band := h.profile.expr pay_eCoeff

lemma solve_c (hc : Cv γ c) (hc' : 0 ≤ c) :
    Solver r n x γ (consOp g) where
  level := h.level
  stable _ hk := h.D.stable_c (h.lo.trans hk) hc hc'
  regular := h.W.regular_c
  thin := h.thin pay_cCoeff
  band := h.profile.expr pay_cCoeff

end Chamber

section
variable {u : ℋ (X 4 → E)}

/-- Smooth field with cavity support. -/
structure Caged (r : ℋ ℝ) (u : ℋ (X 4 → E)) : Prop where
  smooth : Ev (COn ⊤ u (work r))
  zero : Ev (EqOn u 0 (wedge r))

variable [CompleteSpace E]

/-- Remove an extension, to have cavity support. -/
def cage [Cur] (r : ℝ) (u : X 4 → E) := u - spread (wedge r) u

lemma Level.cage_caged (h : Level r) (hs : Ev (COn ⊤ u (work r))) :
    Caged r (cage r u) where
  smooth := by
    have h' : Ev (COn ⊤ u (wedge r)) := by
      evt [hs, h.sub] with hu hd
      intro z hz
      exact hu z (hd hz)
    evt [hs, h.W.spread_smooth h'] with hu hs
    intro z hz
    exact (hu z hz).sub (hs z trivial)
  zero := h.W.spread_eq.mono fun he _ hz => sub_eq_zero.mpr (he hz).symm

lemma Level.cage_per (h : Level r) (hp : Ev (Periodic u Δ)) :
    Ev (Periodic (cage r u) Δ) := by
  evt [hp, h.W.spread_periodic hp] with hp hp'
  exact fun z => congrArg₂ (· - ·) (hp z) (hp' z)

end

/-- Growth-weighted view (unqualified, K). -/
abbrev G (D : ℋ Zone) (γ : ℋ ℝ) := HFMax.view K D γ

omit [Epoch] [Ladder] [Env] in
lemma g_sub (h : Ev (W ⊆ D)) : (G W γ).Sub (G D γ) :=
  fun _ hz => ⟨(h.and hz).mono fun he => he.1 he.2, .refl⟩

omit [Epoch] [Ladder] [Env] in
lemma g_zero : G D 0 = V D := by
  simp [G, HFMax.view, View.growth, View.weigh, V, View.of]

namespace Solver

variable [DecidableEq ι] {u f : ℋ (HFMax.Field ι)}
  (h : Solver r n x γ A)

include h

omit [Ladder] [Env] in
lemma reg : Ev (HFMax.Regular (work r) A) :=
  (h.stable n le_rfl).reg

private lemma support (hf : Caged r f) :
    Ev (HFMax.InCavity (work r) (wedge r) A radius f) := by
  evt [h.level.sub, h.regular, h.level.slice, hf.smooth, hf.zero]
    with hd hr hs hm hz
  exact ⟨hd, hr, hs, hm, hz⟩

lemma solve (hc : Caged r f)
    (hf : (G (work r) γ).Band (n-1) x b f) :
    ∃ w : ℋ (HFMax.Field ι),
      Caged r w ∧ (G (work r) γ).Band (n-2) x b w ∧
      (G (work r) γ).Null (f - single A w) ∧
      (Ev (Periodic A Δ) → Ev (Periodic f Δ) → Ev (Periodic w Δ)) := by
  let w : ℋ (HFMax.Field ι) := HFMax.filled K.val (work r) A f Δ
  have hs := h.support hc
  have hw : Ev (HFMax.InCavity (work r) (wedge r) A radius w) := by
    evt [hs, h.reg] with hs hr
    exact hs.filled hr ..
  obtain ⟨hb, he⟩ := HFMax.fill h.stable h.thin hs (h.band.lower (Nat.sub_le ..)) hf Δ
  refine ⟨w, ⟨hw.mono fun hh => hh.smooth, hw.mono fun hh => hh.zero⟩, hb, he,
    fun hp hf => ?_⟩
  evt [h.level.D.echo, hp, hf] with hd hp hf
  exact HFMax.filled_periodic _ period_pos (fun z => (hd z).to_iff)
    (fun z _ => hp z) (fun z _ => hf z)

lemma past_low (hu : Caged r u) {T : ℋ ℝ}
    (ha : (G (work r) γ).Low n c u)
    (hf : (G (HFMax.past (work r) T) γ).Low (n-1) b (single A u)) :
    (G (HFMax.past (work r) T) γ).Low (n-2) b u := by
  have hd : Ev (HFMax.past (work r) T ⊆ work r) := .all fun hz => hz.1
  refine h.thin.low (h.stable _ le_rfl) ?_ ?_
    ((h.band.low.lower (Nat.sub_le ..)).restrict (View.of_sub hd)) hf (ha.restrict (g_sub hd))
  · evt [hu.smooth, h.reg] with hu hr
    exact ⟨fun z hz => hu z hz.1,
      fun z hz => (hr.smooth z hz.1).single (hu z hz.1), fun _ _ => rfl⟩
  · exact (h.support hu).mono fun hs t _ => hs.small_at t

end Solver

namespace Solver

variable [DecidableEq ι] {u f : ℋ (HFMax.Field ι)}
  (h : Solver r n x 0 A)

include h

lemma low (hu : Caged r u) (ha : (V (work r)).Low n c u)
    (hf : (V (work r)).Low (n-1) b (single A u)) :
    (V (work r)).Low (n-2) b u := by
  rw [← g_zero] at ha hf ⊢
  intro z hz
  exact h.past_low hu ha (T := z 0) (hf.restrict (g_sub (.all fun hy => hy.1)))
    z (hz.and (.all le_rfl))

/-- Solve for a forcing even before cutting off an extension of its
wedge part, paying that part's size as an error. -/
lemma solve_periodic (hp : Ev (Periodic A Δ))
    (hs : Ev (COn ⊤ f (work r))) (hper : Ev (Periodic f Δ))
    (hf : (V (work r)).Band n x b f)
    (hw : (V (wedge r)).Low n c f) :
    ∃ w : ℋ (HFMax.Field ι),
      Caged r w ∧ Ev (Periodic w Δ) ∧
      (V (work r)).Band (n-2) x b w ∧
      (V (work r)).Low n c (f - single A w) := by
  have hb : (G (work r) 0).Band n x b (cage r f) := by
    rw [g_zero]
    exact hf.sub ((h.level.W.spread_band (hf.restrict (View.of_sub h.level.sub))).restrict
      View.of_sub_all)
  obtain ⟨w, hc, hb, he, hp'⟩ :=
    h.solve (h.level.cage_caged hs) (hb.lower (Nat.sub_le ..))
  rw [g_zero] at hb he
  refine ⟨w, hc, hp' hp (h.level.cage_per hper), hb, ?_⟩
  refine View.Low.sub_trans ?_ (he n c)
  simpa only [cage, sub_sub_cancel] using (h.level.W.spread_low hw).restrict View.of_sub_all

end Solver

omit [Epoch] [Ladder] [Env] in
lemma change_op {u : ℋ (HFMax.Field ι)} {A' : ℋ (Wave.LinearEq ι)}
    (h : v.bare.Null (A' - A)) (hu : v.Cap x u) :
    v.Null (single A u - single A' u) := by
  intro m c
  obtain ⟨b, hb⟩ : ∃ b, v.Low (m+2) b u := by
    obtain ⟨_, hu⟩ := hu
    exact ⟨_, hu _⟩
  refine ((hb.acc (h m (c-b))).grow (by simp)).congr (.all ?_)
  intro
  funext z
  simp only [Pi.sub_apply, Wave.Coeff.sub_acc, single, sub_sub_sub_cancel_left]

/-- Propagate smallness from the wedge, with the template equation
needed to have small forcing only in the cavity. -/
lemma Solver.propagate [DecidableEq ι] {u : ℋ (HFMax.Field ι)}
    (h : Solver r n x 0 A)
    (hs : Ev (COn ⊤ u (work r))) (ha : (V (work r)).Low n c u)
    (hw : (V (wedge r)).Low (n+2) b u)
    (hf : (V (CavityZone r)).Low n b (single A u)) :
    (V (work r)).Low (n-2) b u := by
  have hex := (h.level.W.spread_low hw).restrict (View.of_sub_all (s := work r))
  have hb := h.band.low
  have hn : n ≤ n+2 := by omega
  apply View.Low.of_sub (hex.lower (by omega))
  refine h.low (h.level.cage_caged hs) (ha.sub_max (hex.lower hn)) ?_

  have hf' : (V (work r)).Low n b (single A u) :=
    low_split ((hw.single (hb.restrict (View.of_sub h.level.sub))).grow (by simp)) hf
  refine ((hf'.sub ((hex.single hb).grow (by simp))).lower (Nat.sub_le ..)).germ fun z hz => ?_
  evt [hs, hz, hex.uc z hz 2 (by exact_mod_cast Nat.le_add_left ..)]
    with hs hz he
  have hu : CAt 2 u z := (hs z hz).lower le_top
  filter_upwards [hu.eventually (by decide), he.eventually (by decide)] with y hu he
  exact (single_sub A hu he).symm

/-! ## Lifting solves with past control

We prove an abstract cavity lift before specializing it to interior
jobs at the end of EFill. Here the weights may grow. Throughout
this section we test all prefixes through T; thus the negligible
equation errors on the full domain need not be analyzed separately
on each prefix. We will apply support solving to a residual that
is negligible (not zero) on the wedge.
-/

variable {T : ℋ ℝ}

omit [Epoch] [Ladder] [Env] in
private lemma prior_sub : ((G D γ).through T).Sub (G D γ) := View.restrict_sub

omit [Ladder] [Env] in
/-- Setup for past-respecting extension in weighted views, in which
the extension is precisely `spread`. We use here the same machinery
as for interior inversion. -/
private def District.weighted (h : District D) (hγ : Ev (0 ≤ γ)) :
    Fourth.I.Domain γ (G D γ) :=
  ⟨hγ, Harbor.bestPast D, h.safe, .all rfl, rfl⟩

namespace Solver

variable [DecidableEq ι] {u f : ℋ (HFMax.Field ι)}
  (h : Solver r n x γ A) (hγ : Ev (0 ≤ γ))

include h hγ

lemma prior_null (hu : Caged r u) (ha : (G (work r) γ).Cap x u)
    (hf : ((G (work r) γ).through T).Null (single A u)) :
    ((G (work r) γ).through T).Null u := by
  refine ((h.level.D.weighted hγ).through T).reg.null (ha.restrict prior_sub) (fun c => ?_)
  obtain ⟨_, ha⟩ := ha
  have eq : (G (work r) γ).through T = G (HFMax.past (work r) T) γ := Fourth.I.through_of _ _ _
  rw [eq] at hf ⊢
  exact (h.past_low hu (ha n) (hf _ c)).bd

private lemma cage_approx {m : ℕ} (hf : (G (work r) γ).Band m x b f)
    (hw : (G (wedge r) γ).Null f) :
    ∃ v : ℋ (HFMax.Field ι), Caged r v ∧ (G (work r) γ).Null (f - v) := by
  let d := h.level.D.weighted hγ
  obtain ⟨_, lt⟩ := exists_gt (max x 0)
  obtain ⟨v, _, hs, he, _⟩ := d.smooth_extend hf False (t := 0) False.elim lt
  have hv : (G (wedge r) γ).Null v := by
    simpa only [Pi.sub_apply, sub_add_cancel] using (he.restrict (g_sub h.level.sub)).add hw
  refine ⟨cage r v, h.level.cage_caged (hs.mono fun h _ _ => h.contDiffAt), he.symm.trans ?_⟩
  simp only [cage, sub_sub_cancel]
  exact ((h.level.W.weighted hγ).null hv).restrict d.sub

/-- Solve in powers when the forcing is supported there. To give the
solver a literally smooth input with actual support, first smooth,
then remove the wedge part. Prefix preservation follows from `prior_null`;
no need for literal causality. -/
lemma solve_null (hf : (G (work r) γ).Band (n-1) x b f) (hw : (G (wedge r) γ).Null f) :
    ∃ w : ℋ (HFMax.Field ι),
      (G (work r) γ).Band (n-2) x b w ∧
      (G (wedge r) γ).Null w ∧ (G (work r) γ).Null (f - single A w) ∧
      (∀ T, ((G (work r) γ).through T).Null f → ((G (work r) γ).through T).Null w) := by
  obtain ⟨v, hc, he⟩ := h.cage_approx hγ hf hw
  obtain ⟨w, hw, hb, he', _⟩ := h.solve hc (hf.of_null he)
  have hdiff := he.trans he'
  refine ⟨w, hb, ?_, hdiff, fun T hv => ?_⟩
  · refine (h.level.W.weighted hγ).reg.null_of_eq
      (hb.cap.restrict (g_sub h.level.sub)) ?_
    intro z hz
    exact (hw.zero.and hz).mono fun he => he.1 he.2
  · apply h.prior_null hγ hw hb.cap
    simpa only [Pi.sub_apply, sub_add_cancel] using
      (hdiff.symm.restrict prior_sub).add hv

variable {B : ℋ (Wave.LinearEq ι)}

omit hγ in
/-- For fields supported in powers, we can use the actual coefficients
if they agree with the template just in the cavity. -/
lemma change_supported (hB : (V (work r)).Cap x B)
    (hd : (V (CavityZone r)).Null (B - A))
    (hu : (G (work r) γ).Cap x u)
    (hw : (G (wedge r) γ).Null u) :
    (G (work r) γ).Null (single A u - single B u) := by
  have hs := View.of_sub (K := K) h.level.sub
  have hwn := (hw.single (h.band.cap.restrict hs)).sub (hw.single (hB.restrict hs))
  have hc : Ev (CavityZone r ⊆ work r) := .all fun hz => hz.1
  have hcn := change_op (v := G (CavityZone r) γ) hd (hu.restrict (g_sub hc))
  intro m c z hz
  by_cases hh : Ev (z ∈ wedge r)
  · exact hwn m c z hh
  · exact hcn m c z (hz.and (Ev.not_iff.mpr hh))

end Solver

omit [Epoch] [Ladder] [Env] in
lemma change_field {u u' : ℋ (HFMax.Field ι)} (hu : v.Cap x u)
    (hd : v.Null (u - u')) (ha : v.bare.Cap x A) :
    v.Null (single A u - single A u') :=
  (hd.single ha).germ fun z hz => by
    evt [hu.uc z hz 2 le_top, (hu.of_null hd).uc z hz 2 le_top] with h h'
    filter_upwards [h.eventually (by decide), h'.eventually (by decide)] with y h h'
    exact single_sub A h h'

/-- Abstract lift through the cavity. The cost is the coefficient loss
and a fixed number of derivatives. -/
lemma Solver.lift [DecidableEq ι] (h : Solver r n x γ A)
    (hγ : Ev (0 ≤ γ)) {B : ℋ (Wave.LinearEq ι)} {u f : ℋ (HFMax.Field ι)}
    (hB : (V (work r)).Band n x b B)
    (hd : (V (CavityZone r)).Null (B - A))
    (hu : (G (wedge r) γ).Band (n+2) x c u) (hf : (G (work r) γ).Band n x c f)
    (he : (G (wedge r) γ).Null (single B u - f)) :
    ∃ v : ℋ (HFMax.Field ι),
      (G (work r) γ).Band (n-2) x (c + max b 0) v ∧
      (G (wedge r) γ).Null (v - u) ∧
      (G (work r) γ).Null (single B v - f) ∧
      (∀ T, ((G (wedge r) γ).through T).Null u → ((G (work r) γ).through T).Null f →
        ((G (work r) γ).through T).Null v) := by
  -- Extend the wedge field and estimate its residual.
  let d := h.level.D.weighted hγ
  let e := h.level.W.weighted hγ
  let v : ℋ (HFMax.Field ι) := e.extend u
  have hv : (G (work r) γ).Band (n+2) x c v := (e.band hu).restrict d.sub
  have hvu : (G (wedge r) γ).Null (v - u) := e.error hu.cap
  have hc := le_add_of_nonneg_right (a := c) (le_max_right b 0)
  have hr : (G (work r) γ).Band n x (c + max b 0) (f - single B v) :=
    (hf.grow hc).sub (hv.single' hB)
  have hd' := change_field hu.cap hvu.symm (hB.cap.restrict (View.of_sub h.level.sub))
  -- Correct that residual using the template solver.
  obtain ⟨w, hw, hwu, hwf, hp⟩ :=
    h.solve_null hγ (hr.lower (Nat.sub_le ..)) (he.symm.trans hd')
  refine ⟨v+w, (hv.mono (by omega) le_rfl hc).add hw, ?_, ?_, ?_⟩
  · refine View.Null.trans ?_ hvu
    simpa only [add_sub_cancel_left] using hwu
  · have hc := h.change_supported hB.cap hd hw.cap hwu
    refine (hwf.trans hc).symm.germ fun z hz => ?_
    evt [hv.uc z hz 2 le_top, hw.uc z hz 2 le_top] with hv hw
    filter_upwards [hv.eventually (by decide), hw.eventually (by decide)] with y hv hw
    simp only [Pi.sub_apply, single_add B hv hw, sub_sub_eq_add_sub]
    rw [add_comm]
  · intro T hu hf
    have hv : ((G (work r) γ).through T).Null v :=
      (e.null_past hu).restrict (Fourth.I.through_sub d.sub)
    exact hv.add (hp T (hf.sub (hv.single (hB.cap.restrict prior_sub.bare))))

/-! ## Bianchi estimates

From a profile and tiny acceleration, estimate the stress and
constraint wave forcing. For the latter we only ask for the estimate
inside the cavity: it is here we use the local differential identity
to propagate smallness of the constraint.
-/

section
omit [Epoch] [Ladder] [Env]

private theorem ein_at {s : Frozen} {g : TenF} {z : X 4}
    (hg : CAt 2 g z) (ht : Temporal (tensor g z))
    (ha : CAt 1 s.a z) (hl : s.lam = 0) (hf : s.f = 0) :
    s.stress g z - bForm (s.input g z) (s.C g z, grad4 (s.C g) z) = s.ein g z := by
  rw [Frozen.stress_eq hg ht.1.det ha, hl, hf, Pi.zero_apply,
    Pi.zero_apply, sub_zero, zero_smul, add_zero, bForm_apply]
  exact add_sub_cancel_right _ _

private theorem forcing_at {s : Frozen} {g : TenF} {z : X 4}
    (hg : CAt 3 g z) (ht : Temporal (tensor g z))
    (ha : CAt 2 s.a z) (hl : s.lam = 0) (hf : s.f = 0)
    (hz : ER.Raw.z ∘ s.a =ᶠ[𝓝 z] grad4 (ell .inner)) :
    -divForm (s.input g z) (s.stress g z, grad4 (s.stress g) z) =
    single (s.cWave g) (s.C g) z := by
  have hw : s.cF g (s.C g) z = single (s.cWave g) (s.C g) z :=
    s.cF_eq_acc ht (Frozen.C_cAt hg ht ha)
  rw [← hw, Frozen.bianchi hg ha ht.1.det (ell_cAt _ _) hz (Λ := 0),
    hf, add_zero, divForm_apply, neg_mul, neg_smul]
  · rfl
  · simp [hl]

private lemma low_pair {u : ℋ (X 4 → E)} (hu : v.Low (n+1) c u) :
    v.Low n c (fun z => (u z, grad4 u z)) :=
  (hu.lower (Nat.le_succ _)).prod (.pi (hu.pd ·))

end

/-- The finite list for which we need the explicit fee. -/
class Budget [Epoch] : Prop where
  unacc : Pay scuff fee unaccelForm
  div : Pay scuff fee divForm
  B : Pay scuff fee bForm
  C : Pay scuff fee localC
  red : Pay scuff fee eCoeff
  cons : Pay scuff fee cCoeff

omit [Epoch] [Ladder] [Env] in
theorem budget : Usually Budget := by
  generic e =>
    exact ⟨demand% pay (.zero vreg_unaccelForm), demand% pay (.zero vreg_divForm),
      demand% pay (.zero vreg_bForm), demand% pay (.zero vreg_localC),
      demand% pay pay_eCoeff, demand% pay pay_cCoeff⟩

abbrev bare [Cur] := (station.law .inner).base

/-- Outside the patch the local equation uses the bare settings exactly,
and hence the log-scale jet condition for Bianchi is direct there. -/
lemma off_patch_a :
    Ev (∀ z ∉ readPatch, bg.a =ᶠ[𝓝 z] bare.a) := by
  evt [Env.fir.off] with hoff
  intro z hz
  filter_upwards [Env.fir.patch.isOpen_compl.mem_nhds hz] with y hy
  exact add_eq_left.mpr ((hoff y hy).1 _)

lemma off_patch_data :
    Ev (∀ z ∉ readPatch, bg.data =ᶠ[𝓝 z] bare.data) := by
  evt [off_patch_a, Env.fir.lam, Env.fir.f] with ha hl hf
  intro z hz
  exact Frozen.data_congr (ha z hz) (EventuallyEq.of_eq hl.symm) (EventuallyEq.of_eq hf.symm)

lemma off_patch_z :
    Ev (∀ z ∉ readPatch, ER.Raw.z ∘ bg.a =ᶠ[𝓝 z] grad4 (ell .inner)) := by
  evt [off_patch_a, Env.gd] with ha hg
  intro z hz
  rw [← hg.bg.setup.ell]
  filter_upwards [ha z hz] with y hy
  rw [Function.comp_apply, hy]
  rfl

namespace Profile

variable [Budget]

omit [Budget] in
private lemma localize (h : Profile D n x b g) (z : ℋ (X 4)) (hz : Ev (z ∈ D)) :
    Ev (∀ᶠ y in 𝓝 z, CAt 3 g y ∧ Temporal (tensor g y) ∧ CAt 2 bg.a y) := by
  evt [h.band.uc z hz 3 le_top, hz, h.firm.temporal, h.zone.sub, bg_smooth]
    with hg hz ht hd ha
  have ha' : CAt 2 bg.a z := (ha z (hd hz)).lower le_top
  exact (hg.eventually (by decide)).and
    ((hg.continuousAt.eventually (temporal_eventually (ht z hz))).and
      (ha'.eventually (by decide)))

private lemma stress (h : Profile D n x scuff g)
    (hf : (V D).Low n c (bg.F g)) :
    (V D).Low n (fee+c) (bg.stress g) :=
  (hf.apply (h.expr Budget.unacc).low).germ fun z hz => (h.localize z hz).mono fun hy =>
    hy.mono fun _ hh => Frozen.unaccelForm_F bg hh.2.1

lemma ein (h : Profile D n x scuff g)
    (hf : (V D).Low n c (bg.F g))
    (hc : (V D).Low (n+1) c (bg.C g)) :
    (V D).Low n (fee+c) (bg.ein g) :=
  ((h.stress hf).sub ((low_pair hc).apply (h.expr Budget.B).low)).germ fun z hz =>
    (h.localize z hz).mono fun hy => hy.mono fun _ ⟨hg, ht, ha⟩ =>
      ein_at (hg.lower (by decide)) ht (ha.lower (by decide)) rfl rfl

lemma forcing (hr : Level r) (h : Profile (work r) (n+1) x scuff g)
    (hf : (V (work r)).Low (n+1) c (bg.F g)) :
    (V (CavityZone r)).Low n (fee+(fee+c)) (single (consOp g) (bg.C g)) := by
  have hd := (h.expr Budget.div).low.lower (Nat.le_succ _)
  refine (((low_pair (h.stress hf)).apply hd).neg.restrict
    (View.of_sub (.all fun hz => hz.1))).germ fun z hz => ?_
  evt [hz, hr.patch, h.localize z (hz.mono fun h => h.1), off_patch_z]
    with hz hp hy ho
  filter_upwards [hy, (ho z (fun hh => hz.2 (hp hh))).eventuallyEq_nhds] with y hh he
  exact forcing_at hh.1 hh.2.1 hh.2.2 rfl rfl he

end Profile

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity
