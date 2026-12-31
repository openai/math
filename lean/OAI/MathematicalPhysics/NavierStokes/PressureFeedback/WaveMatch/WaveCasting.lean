module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CadenceSchedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.StabilityForWindingMatches
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Resonance
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SeriesComparison
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Casting a pair of paths

Launch the same spool signal in each of two itineraries for a
common gate. Apply winding schedule correction on the spelling
"short; long⁻¹" and extrapolate the equality of gate states from
tiny to actual clocks.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField Asymptotic.Wind LaunchDepth Set Metric Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Launch data -/

def noForce : LaunchDepth.Force := ⟨0, 0, fun _ _ => 1⟩

/-- Cassette: no stress input; material impulse vertical. -/
def can (f : Bool → AsymptoticVector3 → 𝓡) : LaunchDepth.Cassette where
  w := fun b q => (0, f b q • asymptoticUnitVec 2)
  F := noForce
  badge := ⟨0, 0⟩

variable {c : LaunchDepth.Track} {f : Bool → AsymptoticVector3 → 𝓡} {e : LaunchDepth.EvalParams}
  {a : Address} {P : AsymptoticVector3 → 𝓡}

/-- One signal and evaluation parameters to play it. -/
structure Focus (c : LaunchDepth.Track) where
  f : Bool → AsymptoticVector3 → 𝓡
  e : LaunchDepth.EvalParams
  signal : Signal (cost c) f
  cost_eq : e.L = cost c
  ok : (can f).OK e 0

lemma noForce_ok (e : LaunchDepth.EvalParams) : noForce.OK e where
  ba _ := .zero (inv_pos.mpr e.R_pos) (pow_nonneg (inv_pos.mpr e.R_pos).le _)
  bW _ := .zero (inv_pos.mpr e.R_pos) zero_le_one
  bd _ := .const (inv_pos.mpr e.R_pos) norm_one.le
  thin _ _ := (norm_zero (E := 𝓡)).le.trans (pow_nonneg e.Linv_pos.le _)
  guard _ _ := by simp [noForce]
  supp _ _ h := False.elim (h rfl)

lemma Signal.focus (h : Signal (cost c) f) (l : 1 < cost c) :
    ∃ k : Focus c, k.f = f := by
  obtain ⟨r, M, band⟩ := h.band
  let e := EvalParams.ofBounds (cost c) (max r⁻¹ M)
  have wp := inv_pos.mpr e.R_pos
  have ri : e.R⁻¹ ≤ r :=
    (inv_le_comm₀ e.R_pos (band false).pos).mpr
      ((le_max_left ..).trans (le_max_right ..))
  have me : M ≤ e.R := (le_max_right ..).trans (le_max_right ..)
  have supp (b) : LaunchDepth.InTube ((can f).w b) (1 / 2) :=
    fun q n => h.inner b fun z => n (by change (0, f b q • _) = _; rw [z, zero_smul]; rfl)

  refine ⟨⟨f, e, h, EvalParams.ofBounds_L l, {
    state := {
      bx := fun _ => .zero wp (pow_nonneg e.Linv_pos.le _)
      bN := fun b => (((band b).shrink wp ri).smul
        (Band.const wp (norm_asymptoticUnitVec 2).le)).weaken
        ((mul_one _).le.trans me)
      dx := fun b q => by
        change ‖jacobianWithin univ (fun _ => (0 : AsymptoticVector3)) q‖ ≤ _
        rw [jacobianWithin_const_univ, norm_zero]
        exact pow_nonneg e.Linv_pos.le _
      supp := fun b => (supp b).trans (LaunchDepth.tube_mono (by norm_num)) }
    force := noForce_ok _
    badge := {
      bW := fun _ => .zero wp e.R_pos.le
      ba := fun _ => .zero wp e.R_pos.le
      supp_W := fun _ _ h => False.elim (h rfl)
      supp_a := fun _ _ h => False.elim (h rfl)
      safe := fun _ _ h => False.elim (h rfl)
      off := fun _ _ _ => rfl
      agrees := fun _ _ h => False.elim (h rfl) }
    supp_N := fun b _ n => supp b (fun z => n (congrArg Prod.snd z)) }⟩, rfl⟩

/-! ## Matching the launch curls -/

lemma Sent.unique {Y : Bool → AsymptoticVector3 → AsymptoticVector3}
    {v w} (h : Sent a Y P v) (k : Sent a Y P w) :
    v = w := by
  funext x
  by_contra ne
  have vw : v x ≠ 0 ∨ w x ≠ 0 :=
    or_iff_not_imp_left.mpr (fun n z => ne ((not_ne_iff.mp n).trans z.symm))
  obtain ⟨b, p, hp, n, rfl⟩ := vw.elim h.support k.support
  exact ne ((h.value b hp n).trans (k.value b hp n).symm)

variable {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

lemma motion_can : (can f).motion Y = Y := by
  funext b p
  change Y b (p + 0) = _
  rw [add_zero]

namespace Frame

variable (h : (can f).Photo e Y)
include h

lemma formula (b) {q} (hq : q ∈ LaunchDepth.tube (1 / 2)) :
    let D := jacobianWithin univ (Y b) q
    ((can f).read Y).ω (Y b q) = D.det⁻¹ • (D *ᵥ spin (f b) q) := by
  have v := h.value b (LaunchDepth.tube_mono (by norm_num) hq)
  rw [motion_can] at v
  exact congrArg Prod.fst v

lemma sent (echo : Echo a P f) : Sent a Y P ((can f).read Y).ω := by
  have chart : LaunchDepth.Chart Y := by simpa only [motion_can] using h.chart
  constructor
  · intro b p hp _
    obtain ⟨r, m, v⟩ := echo.value b hp
    dsimp only at v ⊢
    rw [jacobianWithin_comp ((chart.reg b).regAt Filter.univ_mem).diff r.diff, formula h b m,
      v, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
      Matrix.det_mul, mul_inv]
  · intro x n
    have hx := h.supp (show x ∈ support _ from fun z => n (congrArg Prod.fst z))
    rw [motion_can] at hx
    obtain ⟨b, q, hq, rfl⟩ := Chart.mem_image_iff.mp hx
    have n₁ : spin (f b) q ≠ 0 := fun z =>
      n (by rw [formula h b hq, z, Matrix.mulVec_zero, smul_zero])
    obtain ⟨p, hp, n₂, k, hk, rfl⟩ := echo.source b n₁
    exact ⟨b, p, hp, n₂, by rw [shift_asymptoticUnitVec]; exact (chart.periodic_int b hk _).symm⟩

end Frame

/-! ## Winding comparison on the spools -/

variable {W ε : ℝ} {i j : ℕ} {U : Excursion.Schedule Excursion.Spot}

lemma planarity : (can f).w.Planar :=
  ⟨fun _ _ => rfl, fun b p i n => by
    change (f b p • asymptoticUnitVec 2) i = 0
    simp [asymptoticUnitVec, n]⟩

variable {T : Bool → LaunchDepth.Thread}

lemma laced (hf : ∀ b, (T b).has (f b)) : (can f).w.Laced T where
  x b _ := (T b).shade.const 0
  N b i := (T b).shade.mono
    ((T b).shade.mul (hf b) ((T b).shade.const (asymptoticUnitVec 2 i)))
    (by simp)

lemma laced_noForce : noForce.Laced T where
  W b _ := (T b).shade.const 0
  a b := (T b).shade.const 0
  d b := (T b).shade.const 1

lemma guard_noForce : noForce.Guard T where
  horizontal _ _ := rfl
  den b _ _ _ := by
    simp only [noForce, Pi.zero_apply, Matrix.mulVec_zero]
    exact (T b).shade.const _

namespace Focus
variable (h : Focus c)

/-- Terminal cassette of the playback along schedule U targeting gate j. -/
def last (j : ℕ) (U : Excursion.Schedule Excursion.Spot) : LaunchDepth.Cassette :=
  (can h.f).run ((c.theater.reader (c.base j) 0).tape U) h.e c.β

lemma good : (can h.f).w.Good h.e true where
  ok := h.ok.state
  curl _ b x := by rw [h.cost_eq]; exact h.signal.curl b x

lemma rate : c.L.turns ^ 3 ≤ h.e.L :=
  h.cost_eq.ge.trans' (le_max_left ..)

/-- For any schedule with correction property, the spool input,
constant over the clock disc, returns precisely at the actual
clock by extrapolation. -/
lemma fix [NearlyInternal.ColKernelTheory] {r : LaunchDepth.Reader Excursion.Spot}
    (run : (r.tape U).Run h.e true noForce (can h.f).w c.β)
    (clock : ‖c.β‖ ≤ 1)
    (fix : r.Correction h.e U) :
    (r.tape U).finish h.e noForce (can h.f).w c.β = (can h.f).w := by
  choose T hT using h.signal.lace
  refine run.tape.finish_of_tiny (run.physical rfl) run.init run.force (fun x hx => ?_) clock
  have tiny := (fix _ _ run.init.ok.disk_const run.force.disk_const
    planarity rfl T guard_noForce (fun _ _ => laced hT) (fun _ _ => laced_noForce) x hx).2
  exact Reader.Test.eval_ext (fun j => tiny (.zero j) trivial)

end Focus

variable [Params]

namespace Stage

variable (g : Stage c W ε)
include g

/-- Equal gates: same input; the terminal cassettes agree. -/
lemma compare [NearlyInternal.ColKernelTheory] (h : Focus c) (hi : i < c.m) :
    h.last (i + 1) (c.L.long i) = h.last (i + 1) (c.L.short (i + 1)) := by
  have u := (g.laws.loom.short hi).1
  have v := g.fit_long hi
  have reads := g.theater.reads (g.laws.base_pos (i + 1)) (g.laws.base_norm _) h.rate
  have radius : ‖c.β‖ ≤ h.e.radius true :=
    g.setup.norm_β.trans (one_le_pow₀ h.e.one_lt.le)
  have pc := (reads.safe 0).play (noForce_ok h.e) h.good radius
  have fix := h.fix
    (pc.run (ScheduleFits.append u (ScheduleFits.back v))) g.setup.norm_β
    (g.painted.correction (g.laws.base_pos _) (g.laws.base_norm _) h.rate 0 hi)
  have back := pc.splice u v
  rw [fix] at back
  exact congrArg (fun w => { can h.f with w := w }) back

end Stage

/-! ## Running a focused shot along an itinerary -/

def Focus.cast (h : Focus c) (j : ℕ) (U : Excursion.Schedule Excursion.Spot) : LaunchDepth.Shot :=
  ⟨c.theater.playback (c.base j) 0 U, h.e, c.β, can h.f⟩

def aperture (c : LaunchDepth.Track) := c.L.tick * c.D.width

namespace Stage
variable (g : Stage c W ε)
include g

omit g [Params] in
lemma width : c.width = ‖c.β‖ * aperture c := mul_assoc ..

lemma width_rate (h : Focus c) : h.e.L⁻¹ ≤ aperture c :=
  calc
    _ ≤ c.width := (inv_le_comm₀ h.e.L_pos g.laws.width_pos).mpr
      (by rw [h.cost_eq]; exact le_max_right ..)
    _ ≤ _ := by
      have ap := pos_of_mul_pos_right (width ▸ g.laws.width_pos) (norm_nonneg _)
      exact width.le.trans (mul_le_of_le_one_left ap.le g.setup.norm_β)

end Stage

/-- Physical time to playback time. -/
def phase (c : LaunchDepth.Track) (i : ℕ) (t : 𝓡) := -c.start i / c.β + c.β⁻¹ * t

section
omit [Params]

lemma phase_regular (c : LaunchDepth.Track) (i : ℕ) : Regular (phase c i) :=
  (RegularOn.const _).add ((RegularOn.const _).mul .id)

lemma phase_deriv (c : LaunchDepth.Track) (i : ℕ) (t) : HasDerivAt (phase c i) c.β⁻¹ t :=
  (((hasDerivAt_id' t).const_mul c.β⁻¹).congr_deriv (mul_one _)).const_add _

lemma phase_dirDerivWithin (c : LaunchDepth.Track) (i : ℕ) (t) (f : 𝓡 → AsymptoticVector3) :
    dirDerivWithin univ 1 (f ∘ phase c i) t = c.β⁻¹ • dirDerivWithin univ 1 f (phase c i t) :=
  dirDerivWithin_on_affine f _ _ _ _

lemma phase_eq (t) : phase c i t = c.β⁻¹ * (t - c.start i) := by
  rw [phase, mul_sub, div_eq_mul_inv, mul_comm (-_), mul_neg, add_comm, sub_eq_add_neg]

lemma phase_start : phase c i (c.start i) = 0 := by simp [phase_eq]

end

def Focus.spoolω (h : Focus c) (i j : ℕ) (U : Excursion.Schedule Excursion.Spot) (t) :=
  ((h.cast j U).raw (phase c i t)).ω

namespace Itinerary

variable (d : Itinerary c W ε i j U Y) (h : Focus c)
include d

lemma phase_gate : phase c i (c.gate j) = U.time := by
  rw [phase_eq, d.duration, add_sub_cancel_left, inv_mul_cancel_left₀ d.setup.pos_β.ne']

lemma maps : MapsTo (phase c i) (band c i j) ((h.cast j U).showtime (aperture c)) := by
  change MapsTo _ _ (thicken _ U.runs.span)
  rw [d.performs.runs_span]
  intro t ht
  rw [phase_eq]
  exact affine_thicken d.duration d.setup.pos_β
    (d.wide.le.trans Stage.width.le) ht

lemma schedule :
    (h.cast j U).p.Schedule (h.cast j U).e W (aperture c) U.time Y (post c j) := by
  obtain ⟨_, can, rfl⟩ := d.trace
  have g := d.theater.schedule d.workspace (d.laws.base_pos j) can d.fit
    h.rate (d.width_rate h) le_rfl 0
  rw [d.nil] at g
  exact g

lemma ready : (h.cast j U).Ready W (aperture c) 0 where
  playback := (d.schedule h).toOK
  clock := d.setup.norm_β
  cassette := h.ok
  fuel := .inr (h.good.curl rfl)

variable [HarmCol]

lemma velocity {t} (ht : t ∈ band c i j) :
    wind c i (h.spoolω i j U) t = c.β⁻¹ • (h.cast j U).vel (phase c i t) := by
  rw [wind_eq, d.ambient_eq ht, Track.delay, Play.prog_inTime]
  have β : (h.cast j U).u = c.β := rfl
  funext x
  rw [Pi.smul_apply, Shot.vel, Raw.vel, β, smul_add, inv_smul_smul₀ d.setup.pos_β.ne']
  rfl

variable [NearlyInternal.ColKernelTheory]

lemma air : Air c i (band c i j) (h.spoolω i j U) where
  -- congr avoids expensive defeq through raw fields
  reg := ((d.ready h).picture.reg.fst.comp
    (((phase_regular _ _).comp RegularOn.id.fst (mapsTo_univ ..)).prod RegularOn.id.snd)
    (fun _ hp => ⟨d.maps h hp.1, hp.2⟩)).congr (fun _ _ => rfl)
  support _ ht _ n :=
    ((d.ready h).fine (d.maps h ht)).confinement (fun z => n (congrArg Prod.fst z))
  div _ ht := ((d.ready h).picture.window _ (d.maps h ht)).div
  vort t ht x := by
    have e := ((d.ready h).picture.eqn _ (d.maps h ht)).vort x
    simp only [mul_zero, zero_smul, add_zero] at e
    refine (phase_dirDerivWithin c i t (fun s' => ((h.cast j U).raw s').ω x)).trans ?_
    rw [e, ← ccurl_smul_post, ← wind, d.velocity h ht]
    apply congrArg (fun g => ccurl univ g x)
    funext y
    rw [Pi.smul_apply, map_smul, LinearMap.smul_apply]
    rfl

lemma trajectory (b) {x} (hx : x ∈ strip (5 / 8)) :
    CTraj (wind c i (h.spoolω i j U))
      (fun t => (h.cast j U).motion (phase c i t) b x) (band c i j) := by
  have t := (d.ready h).trajectory b hx
  refine ⟨t.ni.comp ((phase_regular c i).ni.mono (subset_univ _)) (d.maps h),
    fun u hu => ?_⟩
  rw [d.velocity h hu]
  exact (t.deriv _ (d.maps h hu)).scomp u (phase_deriv c i u).hasDerivWithinAt (d.maps h)

/-- Compare an arbitrary Euler evolution on the band with the spool playback,
given matching launch condition. -/
lemma result {ω} (e : Echo a P h.f)
    (hω : Air c i (band c i j) ω) (sent : Sent a Y P (ω (c.start i))) :
    Calm c (band c i j) ω ∧
    ω (c.gate j) = ((h.last j U).read (post c j)).ω ∧
    ∀ b x y, x ∈ strip (5 / 8) → CTraj (wind c i ω) y (band c i j) →
      y (c.start i) = Y b x →
      y (c.gate j) = (h.last j U).motion (post c j) b x ∧ ‖y (c.gate j)‖ ≤ 1 := by
  have r := d.ready h
  have m := d.maps h d.start
  have s := d.schedule h
  have launch : (h.cast j U).atTime (phase c i (c.start i)) = can h.f :=
    phase_start.symm ▸ (r.ends s).first
  have fin : (h.cast j U).atTime (phase c i (c.gate j)) = h.last j U :=
    d.phase_gate.symm ▸ (r.ends s).last

  -- Launch equality of vorticity, small at this frame.
  have eq : ω (c.start i) = h.spoolω i j U (c.start i) := by
    have photo := r.photo m
    rw [Focus.spoolω, Shot.raw]
    rw [launch, phase_start, s.first] at photo ⊢
    exact sent.unique (Frame.sent photo e)
  have init (x) : ‖h.spoolω i j U (c.start i) x‖ ≤ (cost c)⁻¹ ^ 8 := by
    have ce : (h.cast j U).e.L = cost c := h.cost_eq
    refine (r.strength m (K := (cost c)⁻¹ ^ 24) ?_ x).trans (by rw [ce]; trop [d.cost_gt])
    intro b p
    rw [Shot.n, launch]
    exact h.signal.curl b p

  have air := d.air h
  have calm := hω.calm d.cover d.start (by rwa [eq])
  obtain ⟨eqv, parcels⟩ := hω.same d.cover air calm (air.calm d.cover d.start init) d.start eq

  -- Specialize to the gate, reading from the terminal cassette.
  refine ⟨calm, ?_, fun b x y hx hy ey => ?_⟩
  · rw [eqv d.gate, Focus.spoolω, Shot.raw, fin, d.phase_gate, s.last]
  · have pos : y (c.start i) = (h.cast j U).motion (phase c i (c.start i)) b x := by
      rw [Shot.motion, launch, phase_start, s.first, motion_can, ey]
    rw [parcels y _ hy (d.trajectory h b hx) pos (by rw [pos]; exact (r.photo m).pos b x) d.gate]
    refine ⟨?_, (r.photo (d.maps h d.gate)).pos b x⟩
    dsimp only
    rw [Shot.motion, fin, d.phase_gate, s.last]

end Itinerary

variable [HarmCol]
  [NearlyInternal.ColKernelTheory]

/-! ## Match tracks -/

theorem concord (g : Stage c W ε) : Concord c where
  cost_gt := g.cost_gt
  same o ord l h k st eq init :=
    have d := g.cover l o ord
    h.same d k (h.calm d st init) (k.calm d st (by rwa [← eq])) st eq
  adjacent hi hω hη _ _ _ _ _ _ _ addr hH hg pitch small sω sη := by
    obtain ⟨_, hf, echo⟩ := resonance addr hH hg pitch g.cost_gt small
    obtain ⟨h, rfl⟩ := hf.focus g.cost_gt
    obtain ⟨l, eω, tω⟩ := (g.long hi).result h echo hω sω
    obtain ⟨m, eη, tη⟩ := (g.short hi).result h echo hη sη
    rw [g.compare h hi] at eω tω
    refine g.propagate hi hω hη (eω.trans eη.symm) l m ?_
    intro b x y z hx hy hz ey ez
    obtain ⟨eq, lo⟩ := tω b x y hx hy ey
    exact ⟨eq.trans (tη b x z hx hz ez).1.symm, lo⟩

open Cadence

theorem matched [HarmonicTransfer.FarApart] (h : Timed c W ε) (r : (Track.Routing c) W ε)
    (w : 1 < W) (g : c.theater.Painted) : Concord c := by
  have wide : Cadence.collar < c.width :=
    lt_trans (by unfold Cadence.collar; tfast) h.wide
  exact concord (W := W) (ε := ε) ⟨h.setup, h.theater, h.laws, r, wide, w, g⟩

omit [Scale] [Params]

public theorem match_tracks :
    WStep (HarmonicTransfer.FarApart GridOK Routes Paint₁ Paint₂) (: Both) := by
  filter_upwards with p
  intros
  exact ⟨matched GridOK.timed₁ Routes.routes₁
      (Real.one_lt_exp_iff.mpr (p.S_pos _)) Paint₁.one,
    matched GridOK.timed₂ Routes.routes₂
      (Real.one_lt_exp_iff.mpr (p.S_pos _)) Paint₂.two⟩

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
