module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorShuttle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowEscape -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

-- internal

/-!
# First continuation (Launchpad, EXClose)

Input from Outer. Output to Course. Analytic equations, damping and
comparison with the installed approximate continuation (to which the
ray estimates apply). Geometry: temporal cylinders, comparison with
station in values, not requiring high-order comparison with station.

Main result: `continueX` (end of file).

Proof map:
* Local settings on torus: `recent`.
* One-side extension via `Shuttle`: `sew`.
* Inner, then outer; glue using covariance: `matched`.
* Preserve whole working solution by uniqueness: `work_agree`.
* Complete passage to Stow data: `continued`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

section
open ER Cyl Cyl.Stow

@[expose] public section
noncomputable section

variable [Epoch]

/-- Requested end of solution in exterior chart (layer beyond station horizon). -/
def endX [Cur] : Set (X 4) :=
  {x | postX .outer x ≤ widthX^5}

/-- First continuation, fixed index information. -/
structure ContinueFacts [Cur] (p : PadX) (c : Candidate) : Prop where
  pass : c.Pass preM J (work 20) endX
  good : Good (100 * preM) c.metric
  L : c.L = T
  rate : c.c = p.rate
  log : c.scl = p.log
  work : Set.EqOn (c.g .inner) p.g (work 20)
  /-- Witness to transience beyond the working rim. -/
  passage : ∃ f : X 4 → ℝ, Periodic f c.L ∧
    ∀ x ∈ tube 1, x ∉ interior (Ep.work 20) → Wave.ClockAt (c.metric .inner x) f x
  exit : ∃ f : X 4 → ℝ, Periodic f c.L ∧ Continuous f ∧
    ∀ x ∈ tube 1, (f x ≤ 0 → x ∈ Ep.work 3) ∧
      (0 ≤ f x → Wave.ClockAt (c.metric .inner x) f x)
  compare (s : Side) (x : X 4) : x ∈ tube 1 →
    dist (c.metric s x) (station.G s x) ≤ H.val ^ (-0.01 : ℝ)

/-- First continuation in powers; comparisons are through order `keepX`. -/
structure ContinuedX (p : ℋ PadX) (c : ℋ Candidate) : Prop where
  facts : Ev (ContinueFacts p c)
  outer : (View.of H (tube 1)).Low keepX (-(keepX : ℝ)) (c.g .outer - gX .outer)
  annulus : (View.of H {x | x ∈ tube 1 ∧ 0.5 ≤ startX .inner x}).Low keepX
    (-(keepX : ℝ)) (c.g .inner - gX .inner)
  core : (View.of H (work 20)).Low keepX (-(keepX : ℝ)) (c.g .inner - gStar)

end
end

end

-- begin internal

noncomputable section

namespace EX
open scoped Dominance Price
open ER Cyl Cyl.Stow Filter Set EX.Kit SmoothStep
open scoped Topology Accelerate FastAdditive

/-! ## The local reduction -/

variable [Epoch]

/-- Channel-free local operator using the new log scale. -/
def localX [Cur] (p : PadX) (s : Side) := (p.par s).base

theorem per_T [Cur] {E : Type} {f : X 4 → E} (h : PerX Δ f) :
    PerX T f :=
  h.int_mul B

theorem local_lam [Cur] (p : PadX) (s : Side) : (localX p s).lam = 0 := by
  funext x
  exact zero_mul _

section

variable [Cur] {pad : PadX} (f : PadFacts pad)

include f

theorem good_log : GoodScale ⊤ T pad.rate pad.log := by
  refine ⟨f.rate_pos, fun s x _ => ?_, fun s x => ?_, fun x hx => ?_⟩
  · exact (f.sharp_reg _ trivial).comp x (ell_cAt s x).neg
  · simp only [PadX.log, (ell_good ⊤ T).shift, one_mul, sub_eq_add_neg, neg_add_rev,
      neg_neg]
    rw [add_comm T, f.sharp_shift]; rfl
  · rw [PadX.log, (ell_good ⊤ T).agree x hx]
    rfl

theorem par_reg (hs : station.Good) (s : Side) :
    (pad.par s).RegBase ⊤ (tube 1) :=
  let h := hs.smooth s
  ⟨(good_log f).reg s, h.conn, h.T, h.b, fun _ _ => contDiffAt_const⟩

theorem local_respect (hs : station.Good) : Respect (localX pad) := by
  have l := good_log f
  refine Respect.bare (l := pad.log) (Λ := 0) hs.bg.setup.compatible ?_ ?_
    (fun s _ hx => l.agree_side s hx)
  · exact fun s => ⟨fun _ hx => (l.reg s _ (over_subset hx)).lower le_top,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact fun s _ hx => ((par_reg f hs s).cOn_a _ (over_subset hx)).lower le_top

end

theorem shift_t [Cur] {E : Type} {f : X 4 → E}
    (h : shift Δ f = f) : shift T f = f :=
  let hp : Periodic f Δ := congrFun h
  funext (hp.int_mul B)

theorem ext_per [Cur] {d : PadX} (f : PadFacts d) (hs : station.Good)
    (e : station.L = Δ) : (d.par .outer).Periodic T := by
  have h := hs.bg.setup.cap.periodic
  rw [e] at h
  refine ⟨rfl, ⟨d.rate*T, fun x => ?_⟩, shift_t h.conn, shift_t h.T, shift_t h.b, rfl⟩
  have hh := (good_log f).shift .outer (echo .outer (-T) x)
  rw [←echo_add, add_neg_cancel] at hh
  simp only [echo, neg_neg, neg_zero, X.cons_zero_zero, add_zero] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm

variable {p : ℋ PadX}

section
/-! ### Updated auxiliary field for the local settings

Use the stable positive weight for an extension of the time
argument of the new scale. -/

open Fourth Gauge

def tick [Cur] (s : Side) (x : X 4) :=
  Shape.red.rate s.region * x 0 - Real.log (s.region.rho x)

def tailRate [Cur] (p : PadX) (t : ℝ) := deriv p.sharp t + 1

def swing [Cur] (p : PadX) (s : Side) := tailRate p ∘ tick s

def zpart : Aux ℝ →L[ℝ] Aux ℝ :=
  ContinuousLinearMap.pi (fun
    | .z i => ContinuousLinearMap.proj (.z i)
    | _ => 0)

/-- Toroidal settings: splice in the new log gradient. Old gradient
times `1 - swing`, where swing is the log derivative perturbation
evaluated at the negative old log. -/
def recent [Cur] (p : PadX) (s : Side) : Frozen :=
  ⟨fun x => s.region.aux x - swing p s x • zpart (s.region.aux x), 0, 0⟩

variable [Kit] (hp : ReadyX p) (s : Side)
include hp

theorem swing_per : Ev (PerX T (swing p s)) := by
  evt [(weather.temper s.region).rho.periodic, hp.facts] with per hf
  have st : Function.Periodic (tailRate p) T := by
    intro t
    unfold tailRate
    rw [←deriv_comp_add_const, funext hf.sharp_shift, deriv_sub_const]
  constructor
  · intro x k
    simp only [swing, Function.comp_apply, tick, per.space x k, Pi.add_apply, X.cons_zero, add_zero]
  · intro x
    have e : tick s (x+X.cons T 0) = tick s x + Shape.red.rate s.region * T := by
      rw [tick, (per_T per).time x, tick, Pi.add_apply, X.cons_zero]
      ring
    simp only [swing, Function.comp_apply, e]
    cases s
    · change tailRate _ (_ + 1*T) = _
      rw [one_mul, st]
    · change tailRate _ (_ + -1*T) = _
      rw [neg_one_mul, st.neg]

theorem swing_low :
    (View.all H _).Low lowX (-(lowX : ℝ)) (swing p s) := by
  have h := weather.temper s.region
  apply View.low_all.mpr
  intro x
  have t : H.g.Drift ⊤ (tick s) x (fun _ => 1) 1 := by
    refine (Drift.id.clm (Shape.red.rate s.region •
      (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ))).sub ?_
    have hr := h.rho.low x
    obtain ⟨δ, hδ, hlo⟩ := h.rho_pos
    obtain ⟨b, hb⟩ := hr.val.exists_cv
    have pos : 0 < b := hδ.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hb
      (hlo.mono fun h => h x))
    exact ((CvJet.fixed (Real.contDiffAt_log.mpr pos.ne') hb).sym.comp
      hr.drift.fits_one).drift.of_ordinary
  exact (View.low_all.mp hp.slow _).comp ((t.lower le_top).fits_one)

theorem recent_low :
    (View.all H _).Low lowX (-(lowX : ℝ)) ((recent p s).a - s.region.aux) := by
  have l : (View.all H _).Low lowX 0 s.region.aux :=
    ((level (weather.temper s.region).aux.low).trade lowX).low.grow (by simp)
  refine ((((l.map zpart).smul_left (swing_low hp s)).grow (by simp)).neg).congr
    (Ev.all (funext fun x => ?_))
  simp only [Pi.sub_apply, recent]
  abel

theorem recent_eq :
    Ev (EqOn (recent p s).a (localX p s).a (tube 1)) := by
  have h := weather.temper s.region
  evt [hp.facts, weather.aux_x s, h.z, h.weight] with f ha hz hw
  intro x hx
  funext k
  rw [recent]
  change s.region.aux x k - swing p s x * zpart (s.region.aux x) k = _
  cases k with
  | z i =>
    specialize hz x hx
    rw [side_eq] at hz
    have e : tick s x = -ell s x := by
      rw [tick, hw x hx, side_eq, Real.log_exp]
      ring
    change Raw.z (s.region.aux x) i - (deriv p.sharp (tick s x)+1) * Raw.z (s.region.aux x) i =
      pd i (fun y => p.sharp (-ell s y)) x
    rw [hz, e, grad4, pd_comp (f := fun y => -ell s y) _
      ((f.sharp_reg _ trivial).diff le_top) (((ell_cAt (k := ⊤) s x).diff le_top).neg)]
    simp only [pd_neg, Finset.univ_unique, Finset.sum_singleton]
    change _ = -pd i (ell s) x * deriv p.sharp (-ell s x)
    ring
  | _ =>
    change _ - _ * 0 = _
    rw [mul_zero, sub_zero, ha hx]
    rfl

theorem recent_data [Ladder] :
    (View.all H _).Low (rangeX s) (-10*quota s)
      ((recent p s).data - s.region.frozen.data) := by
  have l := recent_low hp s
  refine (View.Low.data (s := ⟨(recent p s).a - s.region.aux, 0 - 0, 0 - 0⟩)
    (l.mono ?_ ?_) (View.Low.zero.sub .zero) (View.Low.zero.sub .zero)).congr ?_
  · cases s <;> unfold rangeX <;> simp only [nX] <;> price only
  · cases s <;> simp only [quota] <;> price only
  · have hs := low_regular
      ((l.lower (by price only : 1 ≤ lowX)).restrict (View.of_sub_all (s := univ)))
    evt [hs, (weather.temper s.region).aux.smooth] with hs h
    funext x
    have a : CAt 1 s.region.frozen.a x := (h x trivial).lower le_top
    have b : CAt 1 (recent p s).a x := by
      change CAt 1 s.region.aux x at a
      simpa only [Pi.sub_apply, sub_add_cancel, Nat.cast_one] using (hs x trivial).add a
    exact (Frozen.data_sub b a).eq_of_nhds

theorem recent_zone :
    Ev (PerX T (recent p s).data ∧
        EqOn (recent p s).data (localX p s).data (solveZoneX s)) := by
  have w : Cv (widthX^5) 0 := by simpa using width_cv.pow 5
  obtain ⟨_, _, mk⟩ := markers.point
  evt [mk, w.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01)),
    (weather.temper s.region).aux.periodic, swing_per hp s, recent_eq hp s]
    with mk hw h hs he
  refine ⟨per_data ((per_T h).sub (hs.smul ((per_T h).map zpart))) (.zero _) (.zero _), ?_⟩
  intro x hx
  exact Frozen.data_congr_at
    (he.eventuallyEq_of_mem (zone_inside mk (by norm_num) hw hx))
    (by rw [local_lam]; rfl) rfl

end

/-! ## One-side continuation -/

/-- Comparison to `gX` is required here: the cylinder, omitting the
center start < .5 in the inner case. -/
def hall [Cur] (s : Side) := s.region.chamber

/-- Local equation is wanted even before the solve-zone starting level.
In the inner case only ask for it from level 2. -/
def active [Cur] (s : Side) (x : X 4) :=
  s = .inner → 2 ≤ startX s x

/-- Incoming solution through level 10. -/
structure Feed (p : ℋ PadX) (s : Side) (g : ℋ TenF) : Prop where
  periodic : Ev (Periodic g T)
  solves : Ev (∀ x ∈ tube 1, active s x → startX s x ≤ 10 → (localX p s).F g x = 0)
  tracks : (View.of H {x ∈ hall s | startX s x ≤ 10}).Low (rangeX s) (-10*quota s)
    (g - gX s)

/-- Outgoing solution through post level `widthX^5`, with comparison
on the whole hall. -/
structure Stitch (p : ℋ PadX) (s : Side) (base g : ℋ TenF) : Prop where
  periodic : Ev (Periodic g T)
  solves : Ev (∀ x ∈ tube 1, active s x → postX s x ≤ widthX^5 → (localX p s).F g x = 0)
  agrees : Ev (∀ x, startX s x < 3 → g =ᶠ[𝓝 x] base)
  tracks : (View.of H (hall s)).Low (reach s) (-quota s) (g - gX s)

variable {s : Side} {g : ℋ TenF}

theorem hall_sit [Cur] : hall s ⊆ tube 1 := by
  cases s
  · exact fun _ h => h.1
  · exact fun _ h => h

theorem hall_above [Cur] {x : X 4} (hx : x ∈ tube 1)
    (ha : 0.5 ≤ startX s x) : x ∈ hall s := by
  cases s
  · exact ⟨hx, ha⟩
  · exact hx

section
variable [Kit]

theorem gate_low (s : Side) (n : ℕ) {a b : ℝ} (h : a < b) :
    (View.all H _).Low n 0 (step a b ∘ startX s) :=
  ((start_gate s h).1.trade n).low.grow (by simp)

/-- Perturbation for cylinder background: interpolate back to `gX` between levels 5 and 6. -/
theorem patch (inb : Feed p s g) :
    ∃ δ : ℋ TenF,
      Ev (Periodic δ T ∧
          (∀ x, startX s x ≤ 4 → δ + gX s =ᶠ[𝓝 x] g) ∧
          ∀ x, 6 ≤ startX s x → δ x = 0) ∧
      (View.of H (hall s)).Low (rangeX s) (-10*quota s) δ := by
  obtain ⟨_, _, mk⟩ := markers.point
  have h : (5 : ℝ) < 6 := by norm_num
  let δ : ℋ TenF := fun x => (1 - step 5 6 (startX s x)) • (g - gX s) x
  have off : Ev (∀ x, 6 ≤ startX s x → δ x = 0) :=
    Ev.all fun x hx => by simp [δ, step_one h hx]
  refine ⟨δ, ?_, ?_⟩
  · evt [mk, inb.periodic, (actual_smooth s).periodic, off] with mk i r off
    refine ⟨fun x => ?_, fun x hx => ?_, off⟩
    · simp only [δ, Pi.sub_apply, i x, (per_T r).time x, (per_T (mk.start s)).time x]
    · have hh : startX s x < 5 := by price only [hx]
      filter_upwards [(mk.start_reg s x trivial).continuousAt.eventually (ge_mem_nhds hh)]
        with y hy
      simp [δ, step_zero h hy]
  · have chip : (View.all H _).Low (rangeX s) 0 (fun x => 1 - step 5 6 (startX s x)) :=
      (View.Low.const (by dominance only)).sub (gate_low s _ h)
    have l := inb.tracks.smul_left (chip.restrict View.of_sub_all)
    rw [zero_add] at l
    refine View.low_of.mpr fun x hx => ?_
    by_cases hp : Ev (startX s x ≤ 10)
    · exact View.low_of.mp l x (by evt [hx, hp]; exact ⟨hx, hp⟩)
    · apply Gauge.Sym.zero.congr
      evt [Ev.not_iff.mpr hp, mk, off] with hp mk off
      have hh : 6 < startX s x := by price only [hp]
      filter_upwards [(mk.start_reg s x trivial).continuousAt.eventually (le_mem_nhds hh)]
        with y hy
      exact off y hy

/-- Perturbation on torus: retain cylinder perturbation from
level 2 in cylinder. Cut to zero below 1. Thus we have room
to periodize; and `globalize` applies. -/
theorem periodize {n : ℕ} {a : ℝ} (δ : ℋ TenF)
    (l : (View.of H (hall s)).Low n a δ)
    (hδ : Ev (Periodic δ T ∧ ∀ x, 6 ≤ startX s x → δ x = 0)) :
    ∃ d : ℋ TenF, (View.all H _).Low n a d ∧
      Ev (PerX T d ∧ ∀ x ∈ tube 1, 3 ≤ startX s x → d =ᶠ[𝓝 x] δ) := by
  obtain ⟨_, _, mk⟩ := markers.point
  have h : (1 : ℝ) < 2 := by norm_num
  let d : ℋ TenF := fun x => step 1 2 (startX s x) • δ (foldX x)
  have per : Ev (PerX T d) := by
    evt [mk, hδ]
    exact ((per_T (mk.start s)).map (step 1 2)).smul (perX_fold hδ.1)
  refine ⟨d, globalize (T := T) (s := s) (a := 1) (b := 0)
    (by norm_num) (Ev.all (by norm_num)) ?_ ?_, ?_⟩
  · evt [mk, per, hδ]
    refine ⟨per, fun x hx => by simp [d, step_zero h hx.le], fun x hx => ?_⟩
    dsimp only [d]
    rw [hδ.2, smul_zero]
    rw [(mk.start s).fold]
    by_contra! lo
    price only [mk.apart s x (by price only [lo]), hx]
  · have ld := l.smul_left ((gate_low s n h).restrict View.of_sub_all)
    rw [zero_add] at ld
    refine View.low_of.mpr fun x hx => (View.low_of.mp ld x ?_).congr ?_
    · evt [hx]
      exact hall_above hx.1 (by price only [hx.2.1])
    · evt [hx]
      exact (fold_near hx.1).mono fun y hy => by simp [d, hy]
  · evt [per, mk]
    refine ⟨per, fun x hx ha => ?_⟩
    have e : 2 < startX s x := by price only [ha]
    filter_upwards [fold_near hx,
      (mk.start_reg s x trivial).continuousAt.eventually (le_mem_nhds e)] with y hf hy
    simp [d, step_one h hy, hf]

/-- Solve with the torus background. Add the same correction to
the cylinder background: on the solution zone the two answers
agree (locally); before, there is no correction. -/
theorem sew [Ladder] (hp : ReadyX p) (sh : Shuttle) (inb : Feed p s g) :
    ∃ u : ℋ TenF, Stitch p s g u := by
  obtain ⟨δ, hδ, lδ⟩ := patch inb
  obtain ⟨d, ld, hd⟩ := periodize δ lδ (hδ.mono fun h => ⟨h.1, h.2.2⟩)
  have rp := (actual_smooth s).periodic
  have r := recent_zone hp s
  obtain ⟨w, hw, lw⟩ := sh s (recent p s) (d + gX s)
    (by evt [r, hd, rp]; exact ⟨r.1, hd.1.add (per_T rp)⟩)
    (recent_data hp s) (by simpa only [add_sub_cancel_right]) (by
      evt [r, hd, hδ, inb.solves] with r hd hδ e
      intro x hx hs
      have agree := ((hd.2 x hx.1 hx.2.1).add .rfl).trans (hδ.2.1 x hs)
      rw [Frozen.F_congr_at agree (r.2 hx)]
      exact e x hx.1 (by rintro rfl; price only [hx.2.1]) (by price only [hs]))
  let u : ℋ TenF := δ + gX s + w
  have agree : Ev (∀ x, startX s x < 3 → u =ᶠ[𝓝 x] g) := by
    obtain ⟨_, _, mk⟩ := markers.point
    evt [mk, hδ, hw]
    intro x hx
    simpa only [add_zero] using (hδ.2.1 x (by price only [hx])).add (quiet_start mk hw.2.1 hx)
  refine ⟨u, ?_, ?_, agree, ?_⟩
  · evt [hδ, rp, hw]
    exact (hδ.1.add (per_T rp).time).add hw.1.time
  · evt [hw, hd, r, agree, inb.solves] with hw hd r agree e
    intro x hx ha he
    rcases lt_or_ge (startX s x) 3 with hs|hs
    · rw [Frozen.F_congr_at (agree x hs) rfl]
      exact e x hx ha (by price only [hs])
    · have hz : x ∈ solveZoneX s := ⟨hx, hs, he⟩
      exact (Frozen.F_congr_at (((hd.2 x hx hs).symm.add .rfl).add .rfl) (r.2 hz).symm).trans
        (hw.2.2 hz)
  · simp only [u, add_sub_right_comm, sub_add_cancel]
    exact (lδ.mono (by unfold reach rangeX; omega)
      (by price only [quota_large s])).add (lw.restrict View.of_sub_all)

end

/-! ### Geometry from comparisons -/

/-- Pointwise geometry needed to transfer solutions and close the seed. -/
structure Sound [Cur] (s : Side) (g : TenF) (x : X 4) : Prop where
  reg : CAt keepX g x
  temporal : Temporal (tensor g x)
  compare : dist (tensor g x) (station.G s x) ≤ H.val ^ (-0.01 : ℝ)
  both : s = .inner → 0.45 ≤ rad x → SwitchTime (tensor g) .inner x
  clock : s = .inner → 2 ≤ startX .inner x →
    Wave.ClockAt (tensor g x) (startX .inner) x

theorem Sound.twice [Ladder] [Cur] {g : TenF} {x : X 4} (h : Sound s g x) :
    CAt 2 g x :=
  h.reg.lower (by exact_mod_cast (show 2 ≤ keepX by price only))

variable {x : ℋ (X 4)}

theorem both [Kit] (hx : Ev (x ∈ tube 1)) (hr : Ev (0.45 ≤ rad x))
    (cv : Cv (g x - station.g .inner x) 0) :
    Ev (SwitchTime (tensor g) .inner x) := by
  obtain ⟨n, ht, y, hy, hz⟩ := (PeriodCompact.tube atlas.pos 1).slip_cv hx
  have hb : 0.45 ≤ rad y := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hz.post continuous_rad.continuousAt)
    (show Ev (0.45 ≤ rad (x + X.cons (n*Δ) 0)) by simpa only [rad_time] using hr)
  have cv : Cv (g x) (flatStation.g .inner y) := by
    have h : Cv (station.g .inner x) (flatStation.g .inner y) := by
      have hj := station_jets atlas .inner le_rfl _ (ht.mono fun h => h.1) y hy.1 hz
      exact (CvJet.of_slip (station_per atlas .inner) hj).val
    simpa using cv.add h
  have cj : Cv (jac (cross .inner) x 0) (jac (cross .inner) y 0) := by
    have h := jac_reg (k := 0) (cross_cAt (s := .inner) (x := y) (by price only [hb]))
    refine ((hz.post h.continuousAt).post (continuous_apply 0).continuousAt).congr' ?_
    evt []
    rw [jac_echo (cross_tick _ _)]
  have := atlas.ready
  have h := atlas.flat.bg.geometry.geo.good.both y hy.1 hb
  rw [SwitchTime] at h
  exact ((cv.post unpackCLM.continuous.continuousAt).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds cj)).eventually h.eventually

section
variable [Kit] [Ladder]

theorem sound (R : Region) {D : ℋ (Set (X 4))}
    (sub : Ev (D ⊆ R.chamber))
    (l : (View.of H D).Low keepX (-(keepX : ℝ)) (g - R.actual)) :
    Ev (∀ x ∈ D, Sound R.rulingSide g x) := by
  let s := R.rulingSide
  have r := weather.temper R
  refine Ev.forall_imp.mpr fun x hx => ?_
  have y : Ev (x ∈ R.chamber) := by evt [hx, sub]; exact sub hx
  have u : Ev (x ∈ tube 1) := by
    evt [y]
    cases R
    · exact y.1
    · exact y.1
    · exact y
  have b : H.Bd (-0.03) (g x - station.g s x) := by
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using
      ((l.bd.of_val x hx).mono (by price only)).add (r.match_actual.of_val x y)
  have cv := b.cv_of_neg (by norm_num)
  have t := ((station_health atlas s u).advance cv).temporal
  have d := station_close b
  have two : Ev (s = .inner → 0.45 ≤ rad x → SwitchTime (tensor g) .inner x) := by
    refine Ev.imp_iff.mpr fun e => Ev.imp_iff.mpr fun hr => both u hr (cv.congr' ?_)
    evt [e]
    rw [e]
  obtain ⟨_, hC, mk⟩ := markers.point
  evt [t, d, u, hx, two, mk, low_regular l, r.actual.smooth] with t d u hx two mk lr reg
  refine ⟨?_, t, d, two, fun e h => ?_⟩
  · simpa only [Pi.sub_apply, sub_add_cancel] using
      (lr x hx).add ((reg x trivial).lower le_top)
  · change s = .inner at e
    rw [e] at d
    apply clock_of_speed t ((mk.start_reg .inner x trivial).lower le_top)
    intro v eq f
    have le := (mk.speed .inner x _ v u (d.trans width_lo) t eq f).annulus rfl (by price only [h])
    exact lt_of_lt_of_le (by price only [h, hC]) le

theorem hall_sound
    (l : (View.of H (hall s)).Low keepX (-(keepX : ℝ)) (g - gX s)) :
    Ev (∀ x ∈ hall s, Sound s g x) := by
  have h := sound s.region (D := hall s) (Ev.all fun x => x) (g := g)
  simp only [side_eq, actual_eq] at h
  exact h l

variable {base : ℋ TenF}

omit [Kit] in
theorem Stitch.low (st : Stitch p s base g) :
    (View.of H (hall s)).Low keepX (-(keepX : ℝ)) (g - gX s) := by
  refine st.tracks.mono (Nat.le_sub_of_add_le ?_) ?_
  · cases s <;> simp only [nX] <;> price only
  · cases s <;> simp only [quota] <;> price only

theorem Stitch.sound (st : Stitch p s base g) :
    Ev (∀ x ∈ hall s, Sound s g x) :=
  hall_sound st.low

end

/-! ## Two sides

### Inner, then outer -/

theorem mem_work [Cur] {C : ℝ} (mk : MarkerPointX C) (x : X 4) (a : ℝ) :
    x ∈ work a ↔ x ∈ tube 1 ∧ startX .inner x ≤ a := by
  rw [mk.start_annulus, div_le_iff₀ mk.delta_pos]
  rfl

theorem inner_feed [Ladder] [Kit] (hp : ReadyX p) :
    Feed p .inner p.g := by
  obtain ⟨_, _, mk⟩ := markers.point
  refine ⟨hp.facts.mono (fun h => h.per), ?_, ?_⟩
  · evt [hp.facts, mk] with f mk
    intro x hx a e
    exact f.collar x ((mem_work mk x 20).mpr ⟨hx, by price only [e]⟩) (a rfl)
  · refine (View.low_of.mpr ?_).mono
      (show rangeX .inner ≤ lowX by simp only [rangeX, nX]; price only)
      (show -(lowX : ℝ) ≤ -10*quota .inner by simp only [quota]; price only)
    intro x hx
    have l := View.low_of.mp hp.agree x (by
      evt [hx, mk]
      exact (mem_work mk x 20).mpr ⟨hx.1.1, by price only [hx.2]⟩)
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using!
      l.sub (View.low_of.mp (agreement.1.mono (by price only) (by price only)) x (by
        evt [hx]
        exact ⟨hx.1.1, hx.1.2, by price only [hx.2]⟩))

omit [Epoch] in
theorem cross_periodic {u : TenF} {t : ℝ} (hu : Periodic u t) (s : Side) :
    Periodic (pullTen (cross s) u) t := by
  intro x
  rw [pullTen_eq, jac_echo (cross_tick s t), cross_tick, hu.neg, pullTen_eq]

/-- Comparison transfers at no cost (crossing tame, mismatch negligible). -/
theorem track_cross [Kit] (s : Side) (hx : Ev (x ∈ over))
    {g : ℋ TenF} {D : ℋ (Set (X 4))} {n : ℕ} {b : ℝ}
    (hy : Ev (cross s x ∈ D)) (h : (View.of H D).Low n b (g - gX s.other)) :
    H.g.Sym n (pullTen (cross s) g - gX s) x (fun _ => 1) (H.val ^ b) := by
  obtain ⟨d, j⟩ := cross_sym s hx n
  have v := (View.low_of.mp h _ hy).comp d.of_ordinary.fits_one
  have p := ((v.clm unpackCLM).pull j.of_ordinary).clm packCLM
  simp only [mul_one, one_mul] at p
  change H.g.Sym n (pullTen (cross s) (g - gX s.other)) _ _ _ at p
  simpa only [pullTen_sub, Pi.sub_apply, sub_sub_sub_cancel_right] using!
    p.sub (View.low_of.mp (weather.overlap s n b) _ hx)

theorem Respect.F [Ladder] [Cur] {S : Side → Frozen} (h : Respect S) (s : Side)
    {g : TenF} {x : X 4} (hx : x ∈ over)
    (hg : Sound s.other g (cross s x))
    (he : (S s.other).F g (cross s x) = 0) :
    (S s).F (pullTen (cross s) g) x = 0 := by
  rw [Frozen.F_eq_reduce, smul_eq_zero] at he
  rw [Frozen.F_eq_reduce, h.reduce s hx hg.twice hg.temporal, pullTen_eq _ ((S _).reduce _),
    he.resolve_left (normalizer_ne_zero hg.temporal), map_zero, smul_zero]

/-- Pull back annular solution into the cuff of the outer cylinder.
Uses the higher inner precision and regularity. -/
theorem outer_feed [Kit] [Ladder] (hp : ReadyX p) (st : Stitch p .inner p.g g) :
    Feed p .outer (pullTen (cross .outer) g) := by
  refine ⟨st.periodic.mono (fun h => cross_periodic h _), ?_, ?_⟩
  · evt [hp.facts, atlas.moving, st.solves, st.sound, outer_transfer] with f hs e q tr
    intro x hx _ he
    obtain ⟨o, y, a, b⟩ := tr x hx he
    exact (local_respect f hs).F _ o (q _ ⟨y, by price only [a]⟩)
      (e _ y (fun _ => by price only [a]) (by price only [b, width_pos]))
  · refine View.low_of.mpr fun x hx => track_cross .outer ?_ ?_ (st.tracks.mono
      (Nat.le_sub_of_add_le (by simp only [rangeX, nX]; price only))
      (by simp only [quota]; price only))
    · evt [hx, outer_transfer] with hx tr
      exact (tr x hx.1 hx.2).1
    · evt [hx, outer_transfer] with hx tr
      obtain ⟨_, y, a, _⟩ := tr x hx.1 hx.2
      exact ⟨y, by price only [a]⟩

/-! ### Glue the cylinders -/

/-- Initial assembly: both cylinders, overlap exact, solution of the
local equations through the required zone. -/
structure JointAt [Cur] (p : PadX) (j : Side → TenF) : Prop where
  periodic (s : Side) : Periodic (j s) T
  overlap : EqOn (j .inner) (pullTen (cross .inner) (j .outer)) over
  starts (x : X 4) : x ∈ tube 1 → startX .inner x < 3 → j .inner =ᶠ[𝓝 x] p.g
  inner (x : X 4) : x ∈ tube 1 → 2 ≤ startX .inner x →
    (localX p .inner).F (j .inner) x = 0
  outer (x : X 4) : x ∈ tube 1 → x ∈ endX → (localX p .outer).F (j .outer) x = 0

structure Joint (p : ℋ PadX) (j : ℋ (Side → TenF)) : Prop where
  facts : Ev (JointAt p j)
  tracks (s : Side) : (View.of H (hall s)).Low keepX (-(keepX : ℝ)) (j s - gX s)

/-- Replace entire overlap in inner cylinder. Around the seam
(`rad = 0.5`), either choice gives the same answer
on overlap (so no corner: `left`). -/
def splice (a b : TenF) : Side → TenF
  | .inner => fun x => if 0.5 ≤ rad x then pullTen (cross .inner) b x else a x
  | .outer => b

omit [Epoch] in
theorem right (a b : TenF) {x : X 4} (hx : 0.5 < rad x) :
    splice a b .inner =ᶠ[𝓝 x] pullTen (cross .inner) b :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds hx)).mono fun _ hy => ite_eq_left hy

theorem left [Cur] {C : ℝ} (mk : MarkerPointX C) {a b : TenF}
    (ag : ∀ y, startX .outer y < 3 → b =ᶠ[𝓝 y] pullTen (cross .outer) a)
    {x : X 4} (hx : rad x ≤ 0.5) :
    splice a b .inner =ᶠ[𝓝 x] a := by
  have h : rad x < 0.51 := by price only [hx]
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds h)] with y hy
  by_cases r : 0.5 ≤ rad y
  · simp only [splice, ite_eq_left r]
    have o : y ∈ over := ⟨r, by price only [hy]⟩
    have e := ag (cross .inner y) (by
      rw [mk.start_overlap _ (cross_over o), rad_cross (over_rad o)]
      price only [hy])
    exact (pullTen_congr .rfl e.eq_of_nhds).trans (pullTen_cross o _)
  · exact ite_eq_right r

omit [Epoch] in
theorem twenty : (20 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

section
variable [Ladder] [Kit]

theorem join (ri : Rims)
    (hp : ReadyX p)
    {a b : ℋ TenF} (ha : Stitch p .inner p.g a)
    (hb : Stitch p .outer (pullTen (cross .outer) a) b) :
    Joint p (splice a b) := by
  obtain ⟨_, rim⟩ := ri.point
  obtain ⟨_, _, mk⟩ := markers.point
  constructor
  · evt [rim, mk, hp.facts, atlas.moving, ha.periodic, hb.periodic,
      ha.solves, hb.solves, ha.agrees, hb.agrees, hb.sound]
      with rim mk f hs pa pb sa sb ea eb ht
    have act (x) : active .outer x := nofun
    refine ⟨?_, fun x hx => ite_eq_left hx.1, ?_, ?_, fun x hx => sb x hx (act x)⟩
    · rintro (_|_)
      · intro x
        simp only [splice, rad_time x T, pa x, cross_periodic pb .inner x]
      · exact pb
    · intro x hx h
      have hw := (mem_work mk x 20).mpr ⟨hx, by price only [h]⟩
      have hr := tube_mem.mp ((rim.work _ twenty).small hw)
      exact (left mk eb (by price only [hr])).trans (ea x h)
    · intro x hx h
      rcases le_or_gt (rad x) 0.5 with l|r
      · rw [Frozen.F_congr_at (left mk eb l) rfl]
        exact sa x hx (fun _ => h) (by price only [(mk.short x l).1, width_pos])
      · have o : x ∈ over := ⟨r.le, hx⟩
        have y := cross_over (s := .inner) o
        rw [Frozen.F_congr_at (right a b r) rfl]
        refine (local_respect f hs).F _ o (ht _ y.2) (sb _ y.2 (act _) ?_)
        price only [(mk.post_overlap _ y).2, y.1, width_pos]
  · rintro (_|_)
    · refine View.low_of.mpr fun x hx => ?_
      rcases Ev.or_iff.mp (Ev.all (le_or_gt (rad x) 0.5)) with l|r
      · refine (View.low_of.mp ha.low x hx).congr ?_
        evt [mk, hb.agrees, l] with mk eb l
        exact (left mk eb l).sub .rfl
      · have o : Ev (x ∈ over) := by evt [hx, r]; exact ⟨r.le, hx.1⟩
        refine (track_cross .inner o (o.mono fun h => (cross_over h).2) hb.low).congr ?_
        evt [r]
        exact (right a b r).sub .rfl
    · exact hb.low

theorem matched (ri : Rims) (sh : Shuttle) (hp : ReadyX p) :
    ∃ j : ℋ (Side → TenF), Joint p j := by
  obtain ⟨_, ha⟩ := sew hp sh (inner_feed hp)
  obtain ⟨_, hb⟩ := sew hp sh (outer_feed hp ha)
  exact ⟨_, join ri hp ha hb⟩

variable {j : ℋ (Side → TenF)}

theorem Joint.core (hj : Joint p j) (hp : ReadyX p) :
    (View.of H (work 20)).Low keepX (-(keepX : ℝ)) (j .inner - gStar) := by
  obtain ⟨_, _, mk⟩ := markers.point
  apply View.low_of.mpr
  intro x hx
  rcases Ev.or_iff.mp (Ev.all (le_total (startX .inner x) 0.5)) with h|h
  · refine (View.low_of.mp (hp.agree.mono (by price only) (by price only)) x hx).congr ?_
    evt [hj.facts, h, hx] with hj h hx
    exact (hj.starts x hx.1 (by price only [h])).sub .rfl
  · have hi : Ev (x ∈ inletX) := by
      evt [mk, h, hx]
      exact ⟨hx.1, h, by price only [((mem_work mk _ _).mp hx).2]⟩
    have l := View.low_of.mp (hj.tracks .inner) x (by evt [hx, h]; exact ⟨hx.1, h⟩)
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
      l.add (View.low_of.mp (agreement.1.mono (by price only) (by price only)) x hi)

omit [Ladder] in
theorem core_sub : Ev (work 20 ⊆ Region.interior.chamber) := by
  obtain ⟨_, _, mk⟩ := markers.point
  evt [mk]
  intro x hx
  exact (mem_work mk x 60).mpr ⟨hx.1, by price only [((mem_work mk x 20).mp hx).2]⟩

theorem pad_sound (hp : ReadyX p) :
    Ev (∀ x ∈ work 20, Sound .inner p.g x) :=
  sound .interior core_sub (hp.agree.mono (by price only) (by price only))

theorem Joint.sound (hj : Joint p j) (hp : ReadyX p) :
    Ev (∀ s x, x ∈ tube 1 → Sound s (j s) x) := by
  obtain ⟨_, _, mk⟩ := markers.point
  evt [mk, EX.sound .interior core_sub (hj.core hp),
    hall_sound (hj.tracks .inner), hall_sound (hj.tracks .outer)] with mk c i o
  rintro (_|_) x hx
  · rcases le_total (startX .inner x) 0.5 with h|h
    · exact c x ((mem_work mk x 20).mpr ⟨hx, by price only [h]⟩)
    · exact i x ⟨hx, h⟩
  · exact o x hx

end

/-! ## Complete the continuation

### Preserve the original working solution -/

omit [Epoch] in
theorem bad_periodic {D : Set (X 4)} {u : TenF} {t : ℝ}
    (hp : Periodic u t) (hd : Periodic (fun y => y ∈ D) t) :
    Periodic (fun y => y ∈ ER.bad u D) t := by
  let e := Homeomorph.addRight (X.cons t (0 : X 3))
  have he : e ⁻¹' (D ∩ {y | u y ≠ 0}) = D ∩ {y | u y ≠ 0} := by
    ext y
    exact and_congr (iff_of_eq (hd y)) (iff_of_eq (congrArg (· ≠ 0) (hp y)))
  have h : e ⁻¹' (bad u D) = bad u D := by
    rw [bad, e.preimage_closure, he]
  exact fun y => congrArg (fun S => y ∈ S) h

section
variable [Cur] {C A : ℝ} (mk : MarkerPointX C) (hw : WorkProps A 20)
include mk hw

theorem front {x : X 4} (hx : x ∈ work 20) :
    ∀ᶠ y in 𝓝 x, y ∈ work 20 ↔ startX .inner y ≤ 20 := by
  have hr : rad x < 1 := (tube_mem.mp (hw.small hx)).trans_lt (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hr)] with y hy
  rw [mem_work mk, and_iff_right (tube_mem.mpr hy)]

theorem early {x : X 4} (hx : x ∈ tube 1) (hs : startX .inner x < 20) :
    x ∈ interior (work 20) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [front mk hw ((mem_work mk x 20).mpr ⟨hx, hs.le⟩),
    (mk.start_reg .inner x trivial).continuousAt.eventually (ge_mem_nhds hs)] with y e he
  exact e.mpr he

variable {d : PadX} {a : Side → TenF} (q : ∀ s x, x ∈ tube 1 → Sound s (a s) x)
include q

theorem work_past (x : X 4) (hx : x ∈ work 20) :
    Wave.PastFace (tensor (a .inner) x) (work 20) x := by
  rcases lt_or_ge (startX .inner x) 20 with ht|ht
  · exact .of_mem (mem_interior_iff_mem_nhds.mp (early mk hw hx.1 ht))
  · exact past_single ((q _ x hx.1).clock rfl (by price only [ht])) 20 (front mk hw hx)

theorem work_set : WorkSet (work 20) T :=
  ⟨fun _ hx => (tube_mem.mp (hw.small hx)).trans_lt (by norm_num),
    hw.echo.int_mul B, fun x hx =>
    mem_of_mem_nhdsWithin hx ((work_past mk hw q x hx).local_thick (q _ x hx.1).temporal)⟩

theorem work_agree [Ladder] (hj : JointAt d a) (f : PadFacts d) (hs : station.Good)
    (pad : ∀ x ∈ work 20, Sound .inner d.g x) :
    EqOn (a .inner) d.g (work 20) := by
  -- Both metrics solve the same local equation in the transient annulus.
  let D := work 20
  let u := a .inner - d.g
  have hom : HomOn (a .inner) u D := by
    have hr : (localX d .inner).RegOn (a .inner) D :=
      ((par_reg f hs _).regOn le_top
        (fun x hx => (q _ x hx).twice) (fun x hx => (q _ x hx).temporal)).mono (fun _ hx => hx.1)
    refine hr.sub_hom (fun x hx => (pad x hx).twice) (fun x hx => (pad x hx).temporal) ?_
    intro x hx
    rcases lt_or_ge (startX .inner x) 2 with h|h
    · exact Frozen.F_congr_at (hj.starts x hx.1 (by price only [h])) rfl
    · exact (hj.inner x hx.1 h).trans (f.collar x hx h).symm
  -- Any disagreement propagates down the annulus, but is
  -- excluded near the entrance by the exact splice.
  have hu : Periodic u T := fun y => congrArg₂ (· - ·) (hj.periodic _ y) (f.per y)
  have hb : bad u D ⊆ D := bad_subset hw.closed
  intro x hx
  refine sub_eq_zero.mp (zero_not_bad (u := u) hx ?_)
  intro he
  have ct : Continuous (startX .inner) :=
    continuous_iff_continuousAt.mpr fun y => (mk.start_reg _ y trivial).continuousAt
  have pc := (PeriodCompact.tube T_pos 1).subset (fun _ h => (hb h).1) bad_closed
    (bad_periodic hu (hw.echo.int_mul B))
  obtain ⟨y, hy, hm⟩ := pc.exists_isMinOn ⟨x, he⟩ (per_T (mk.start _)).time ct.continuousOn
  have hd := hb hy
  have hi : 2 < startX .inner y := by
    by_contra! he
    refine not_bad.mpr ?_ hy
    filter_upwards [((hj.starts y hd.1 (by price only [he])).filter_mono
      nhdsWithin_le_nhds)] with z hz
    exact sub_eq_zero.mpr hz
  have de := hom.descends hd hy (work_past mk hw q y hd)
  have t := (q _ y hd.1).clock rfl hi.le
  exact de.noTop _ t.1 t.2 hm.isLocalMinOn

end

/-! ### Transfer damping from the installed fields -/

omit [Epoch] in
theorem damp_congr {f f' : Frozen} {g : TenF} {n} {x : X 4} (h : f.a x = f'.a x)
    (d : f'.Damped g n x) : f.Damped g n x := by
  rw [Frozen.Damped, h, C_congr h]
  exact d

section
variable [Kit]

theorem damp_transfer (R : Region) (hx : Ev (x ∈ R.chamber)) (f : ℋ Frozen)
    (g_close : Cv (g x - R.actual x) 0)
    (a_close : Cv (f.a x - R.aux x) 0)
    (c_close : Cv (f.C g x - R.frozen.C R.actual x) 0) :
    Ev (f.Damped g R.norms x) := by
  obtain ⟨ε, he, r⟩ := (weather.temper R).resilient
  have close {E : Type} [NormedAddCommGroup E] {y z : ℋ E} (h : Cv (y - z) 0) :
      Ev (dist y z ≤ ε) := by
    simp only [dist_eq_norm]
    exact (h.post continuous_norm.continuousAt).eventually (ge_mem_nhds (by simpa))
  evt [r, hx, close g_close, close a_close, close c_close] with r hx G A C
  exact (r x hx).2.robust _ _ _ G A C

variable [Ladder] {j : ℋ (Side → TenF)} (hj : Joint p j) (hp : ReadyX p)
include hj hp

/-- In each hall with local settings: perturbative, including the constraint. -/
theorem Joint.damped (s : Side) :
    Ev (∀ x ∈ hall s, (localX p s).Damped (j s) s.region.norms x) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  suffices Ev ((recent p s).Damped (j s) s.region.norms x) by
    evt [this, recent_eq hp s, hx] with h e hx
    exact damp_congr (e (hall_sit hx)).symm h
  refine damp_transfer s.region hx _ ?_ ?_ ?_
  · simp only [actual_eq]
    exact ((hj.tracks s).bd.of_val x hx).cv_of_neg (by price only)
  · exact ((recent_low hp s).bd.all_val x).cv_of_neg (by price only)
  · simp only [actual_eq]
    exact (c_gap s (by price only) ((hj.tracks s).lower (by price only))
      ((recent_data hp s).weaken View.of_sub_all (Nat.zero_le _)
        (by cases s <;> simp only [quota] <;> price only)) hx).cv_of_neg (by price only)

/-- In core: use conditionality on constraint vanishing, comparing
remaining entries just in value. -/
theorem Joint.damped_core :
    Ev (∀ x ∈ work 20, ∀ f : Frozen,
      ‖f.a x - Region.interior.aux x‖ ≤ H.val ^ (-(keepX : ℝ)) → f.C (j .inner) x = 0 →
      f.Damped (j .inner) Region.interior.norms x) := by
  refine Ev.forall_imp.mpr fun x hx =>
    Ev.forall_imp.mpr fun f hf => Ev.imp_iff.mpr fun hz => ?_
  have y : Ev (x ∈ Region.interior.chamber) := by
    evt [hx, core_sub] with hx sub
    exact sub hx
  refine damp_transfer .interior y _ ?_ ?_ ?_
  · exact ((hj.core hp).bd.of_val x hx).cv_of_neg (by price only)
  · rw [cv_zero_iff]
    dominance only [hf]
  · have c := (weather.temper .interior).tension.of_val x y
    refine (c.neg.congr ?_).cv_of_neg (by norm_num)
    evt [hz, atlas.moving, hx] with hz h hx
    have := atlas.ready
    simp only [hz, Pi.sub_apply, Region.rulingSide, neg_sub, h.bg.inner_C x hx.1]

end

/-! ### Close the seed -/

def candidate [Cur] (d : PadX) (a : Side → TenF) : Candidate :=
  ⟨T, d.rate, d.log, a, d.p, d.par .outer⟩

theorem norm_avail [Kit] (R : Region) :
    Ev (Periodic R.norms T ∧ COn 1 R.norms (tube 1)) := by
  have h := (weather.temper R).norms
  evt [h.periodic, h.smooth] with hp hr
  exact ⟨(per_T hp).time, fun x _ => (hr x trivial).lower le_top⟩

/-- Close using comparison for geometry, working agreement for feedback
terms (`PadFacts.extend`), local solution elsewhere. -/
theorem continued [Kit] [Ladder] {j : ℋ (Side → TenF)} (ri : Rims)
    (hp : ReadyX p) (long : Ev (2 ≤ T)) (hj : Joint p j) :
    ContinuedX p (candidate p j) := by
  refine ⟨?_, hj.tracks .outer, hj.tracks .inner, hj.core hp⟩
  obtain ⟨_, _, mk⟩ := markers.point
  obtain ⟨_, rim⟩ := ri.point
  have d := hj.damped hp
  evt [long, mk, rim, atlas.moving, atlas.moving_period, hp.facts, hj.facts, pad_sound hp,
    hj.sound hp, d .inner, d .outer, hj.damped_core hp, weather.norms,
    norm_avail .interior, norm_avail .exterior]
    with long mk rim hs e f hj pad q di do' dc nn ni no
  have hw := rim.work _ twenty
  have eqn := work_agree mk hw q hj f hs pad
  have reg : ∀ s, COn (100*preM) (j s) (tube 1) :=
    fun s x hx => (q s x hx).reg.lower (by exact_mod_cast (show 100*preM ≤ keepX by price only))
  have good : Good (100*preM) (tensor ∘ j) := by
    refine ⟨?_, ?_, fun x hx => (q _ x hx).both rfl⟩
    · exact fun s x hx => TemporalAt.of_symm
        (unpackCLM.contDiff.contDiffAt.comp x (reg s x hx)) (q s x hx).temporal
        (Eventually.of_forall (fun _ => unpack_symm _))
    · intro x hx
      rw [Function.comp_apply, tensor, hj.overlap hx]
      exact tensor_pullTen _ _ _
  refine ⟨?_, good, rfl, rfl, rfl, eqn, ?_, ?_, fun s x hx => (q s x hx).compare⟩
  · -- Analytic data
    obtain ⟨el, inside, outside, close⟩ := f.extend _ (hj.periodic _)
      (fun x hx => (q _ x hx).twice) eqn
    refine ⟨long, reg,
      hj.periodic, ⟨f.compat.conn, f.compat.T, f.compat.b⟩, good_log f, el, rfl, ?_, ?_⟩
    · refine ⟨f.periodic, f.cap, f.f, f.reg, f.channels, f.ends, f.time, work_set mk hw q,
        ⟨_, f.working, eqn⟩, fun x hx => ?_, fun hz => ⟨_, ni.1, ni.2, fun x hx => ?_⟩⟩
      · -- Solve interior
        rcases lt_or_ge (startX .inner x) 2 with hl|hl
        · exact inside x (early mk hw hx (by price only [hl]))
        · exact (outside x hx hl).1.trans (hj.inner x hx hl)
      · -- Damping, conditional on constraint vanishing
        rcases lt_or_ge (startX .inner x) 2 with hl|hl
        · have ht := early mk hw hx (by price only [hl])
          exact dc x (interior_subset ht) _ (close x ht) (hz x hx)
        · rw [←nn]
          exact damp_congr (outside x hx hl).2 (di x ⟨hx, by price only [hl]⟩)
    · exact ⟨ext_per f hs e, rfl, par_reg f hs .outer,
        fun x hx => hj.outer x hx.2 hx.1, ⟨_, no.1, no.2, do'⟩⟩
  · -- Passage
    exact ⟨_, (per_T (mk.start .inner)).time, fun x hx ho =>
      (q _ x hx).clock rfl (by
        by_contra! le
        exact ho (early mk hw hx (by price only [le])))⟩
  · -- Exit
    refine ⟨fun x => startX .inner x - 2, fun x =>
      congrArg (· - 2) ((per_T (mk.start .inner)).time x),
      (continuous_iff_continuousAt.mpr
        (fun x => (mk.start_reg .inner x trivial).continuousAt)).sub continuous_const,
      fun x hx => ⟨fun he => (mem_work mk x 3).mpr ⟨hx, by price only [he]⟩,
        fun he => clock_sub_const ((q _ x hx).clock rfl (sub_nonneg.mp he)) _⟩⟩

end EX

end

-- end internal

open scoped Tactic.Generic

/-- First continuation through the station horizon. Produces Stow data.
Comparison with installed fields included; for ray geometry see Course. -/
public theorem continueX : Usually (
    ∀ p : ℋ PadX, ReadyX p → ∃ c : ℋ Cyl.Stow.Candidate, ContinuedX p c) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : EX.Kit := demand% EX.Kit.usually
    have ri := demand% rims
    have sh := demand% EX.shuttle
    intro p hp
    obtain ⟨_, hj⟩ := EX.matched ri sh hp
    exact ⟨_, EX.continued ri hp EX.duration hj⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
