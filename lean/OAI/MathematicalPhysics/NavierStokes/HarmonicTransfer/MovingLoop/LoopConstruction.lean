module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Scheduling
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.TransportingJetsOnFilm
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.Edit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.Terrain.Disk

/-!
# Building the loop

Paper II A3. At this point all ingredients are available to make
the meridian used by subsequent constructions.

* `tapes`: use the neck program to choose the short loop, then apply
  the disk program from that same loop. Schedule the outward times.
* `film`, `motion`: play both tapes accordingly, starting from the join.
* In this setting the results of `Motion` apply. We also have all
  single-frame geometry from `Reel`. This allows us to export
  timing and geometry bounds in the form needed downstream.
* `build`: the step putting these together for each slot.
  (For the interface to the earlier, uniform choices of the two programs, see `Session`.)
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Loom

theorem tapes
    [Scale] [Params] [FarApart] [ChargingGeometry.Selected] [ChargingGeometry.ReadySlot] [Capacity]
    [Score] [Session] [Base] [Pool] :
    ∃ _ : Script, Nonempty Tapes := by
  obtain ⟨_, long, neck_go⟩ := Pool.ok
  obtain ⟨T, s, y, h⟩ := neck_go centerA centerA_pos centerA_small
  obtain ⟨f, _, hf, u, h0⟩ := narrow h
  obtain ⟨_, g, e⟩ := long u
  obtain ⟨sc, c⟩ := script hf.span
  obtain ⟨_, hg, e0⟩ := Terrain.disk g s e
  exact ⟨sc, ⟨_, f, hg, c.symm ▸ hf, funext fun x => (e0 x).trans (h0 x).symm⟩⟩

namespace Loom

/-! ## Playing -/

open Set Filter Meridian
open scoped FastCol Topology

variable [Scale]

attribute [local instance 100000] instModelProd

open Meridian.Long (run)
open Tapes

section
variable {b} {p : Avg.Program b} {f : Tape} (hf : Reel p f)
  {q : 𝓡 → 𝓡} (hq : Regular q) (hm : ∀ t, q t ∈ run)
include hf hq hm

lemma Reel.play_regular : Regular (fun z : Plane => f (q z.1) z.2) :=
  hf.reg.comp ((hq.after RegularOn.id.fst).prod RegularOn.id.snd) (fun _ _ => ⟨hm _, mem_univ _⟩)

lemma Reel.play_move (t x) :
    HasRegularDerivAlongAt (t, x) (1, 0) (fun z => f (q z.1) z.2)
      (Chord.wind (tune p q t, f (q t) x)) := by
  have d : HasRegularDerivAlongAt (t, x) (1, 0) (fun z => (q z.1, z.2)) (rate q t, 0) :=
    (HasRegularDerivAlongAt.id.fst.after _ hq.atPoint).prod HasRegularDerivAlongAt.id.snd
  have k := hf.motion (hm t) x
  rw [tune, Chord.wind_smul]
  refine (d.after _ k.reg).of_eq ?_
  change dirDerivWithin univ _ _ (q t, x) = _
  rw [show (rate q t, (0 : 𝓡)) = rate q t • ((1, 0) : Plane) by simp,
    dirDerivWithin_smul_dir, k.eqn]

end

variable [Params] [Score] [Session] [Base] [ChargingGeometry.Selected] [Capacity] [Script] [Tapes]
attribute [local instance] track

/-- Both programs start at the short loop, and at most one has elapsed. -/
def picture (p : Plane) :=
  wheel (disk p.1) p.2 + needle (σ.neck p.1) p.2 - wheel 0 p.2

variable {t : 𝓡}

lemma left (ht : t ≤ ChargingGeometry.join) (x) : picture (t, x) = wheel (disk t) x := by
  simp [picture, neck_zero ht, ← same]

lemma right (ht : ChargingGeometry.join ≤ t) (x) : picture (t, x) = needle (σ.neck t) x := by
  simp [picture, disk_zero ht]

lemma wheel_regular : Regular (fun p : Plane => wheel (disk p.1) p.2) :=
  diskReel.play_regular disk_tame.reg disk_run

lemma needle_regular : Regular (fun p : Plane => needle (σ.neck p.1) p.2) :=
  neckReel.play_regular σ.neck_ok.reg neck_run

lemma base_regular : Regular (wheel 0) :=
  (diskReel.wheel ⟨show 0 ≼ₐ clogN by ctrop, le_rfl⟩).reg

local instance film : Film where
  path := picture
  regular := (wheel_regular.add needle_regular).sub (base_regular.after RegularOn.id.snd)
  slice t := by
    rcases le_total t ChargingGeometry.join with h | h
    · rw [funext (left h)]
      exact (diskReel.wheel (disk_run t)).toStatic
    · rw [funext (right h)]
      exact (neckReel.needle (neck_run t)).toStatic

lemma motion : Motion where
  timed := fine_track
  movePath := by
    rintro ⟨t, x⟩
    have a := diskReel.play_move disk_tame.reg disk_run t x
    have b := neckReel.play_move σ.neck_ok.reg neck_run t x
    have c := HasRegularDerivAlongAt.id.snd.after (x := (t, x))
      (v := (1, 0)) _ (base_regular.atPoint (x := x))
    simp only [dirDerivWithin_zero_dir] at c
    refine ((a.add b).sub c).eqn.trans ?_
    change _ = Chord.wind (tone t, picture (t, x))
    rw [tone_def, sub_zero]
    rcases le_total t ChargingGeometry.join with h | h
    · rw [left h, tune_zero _ (rate_pause (σ.neck_pause h)), Chord.wind_zero, add_zero, add_zero]
    · rw [right h, tune_zero _ (rate_pause (scaled_pause h)), Chord.wind_zero, zero_add, zero_add]

lemma frame_disk (ht : t ≤ ChargingGeometry.join) : frame t = wheel (disk t) := funext (left ht)
lemma frame_neck (ht : ChargingGeometry.join ≤ t) : frame t = needle (σ.neck t) := funext (right ht)

lemma view_disk (ht : t ≤ ChargingGeometry.join) : Wheel (disk t) (frame t) := by
  rw [frame_disk ht]
  exact diskReel.wheel (disk_run t)

lemma view_neck (ht : ChargingGeometry.join ≤ t) : Needle (σ.neck t) (frame t) := by
  rw [frame_neck ht]
  exact neckReel.needle (neck_run t)

lemma balanced (t) : Balanced (frame t) :=
  (le_total t ChargingGeometry.join).elim (fun h => (view_disk h).balanced)
    (fun h => (view_neck h).balanced)

lemma expand {s t} (h : Outward s t) (x) : speedo (s, x) ≼ₚ speedo (t, x) := by
  change speed (frame s) x ≼ₚ speed (frame t) x
  rcases h with ⟨a, b⟩ | ⟨b, a⟩
  · rw [frame_disk b, frame_disk (a.trans b)]
    exact diskReel.spread (disk_run s) (disk_run t) (disk_anti a) x
  · rw [frame_neck b, frame_neck (b.trans a)]
    exact neckReel.spread (neck_run s) (neck_run t) (σ.neck_mono a) x

/-! ## Timing estimates -/

lemma hold_frame {a b} (h : σ.Hold t a b) :
    frame =ᶠ[𝓝 t] fun _ => fun x => wheel (gain⁻¹ * a) x + needle b x - wheel 0 x := by
  filter_upwards [h.1, h.2] with u d n
  funext x
  change picture _ = _
  simp [picture, disk, d, n]

attribute [local instance] film motion shape rig

lemma pause {a b} (h : σ.Hold t a b) (x) : m (t, x) = 0 := by
  have f : frame =ᶠ[𝓝 t] fun _ => frame t := by
    rw [(hold_frame h).eq_of_nhds]
    exact hold_frame h
  have e : (fun u => g (u, x)) =ᶠ[𝓝 t] fun _ => g (t, x) :=
    f.mono fun _ e => congrArg (speed · x) e
  rw [m, ← (regular_g.atPoint (x := (t, x))).dirDerivWithin_left]
  simp [dirDerivWithin_univ, e.fderiv_eq]

lemma hold_rest {s a b} (ht : σ.Hold t a b) (hs : σ.Hold s a b) : RestAt t s :=
  rest ((hold_frame ht).eq_of_nhds.trans (hold_frame hs).eq_of_nhds.symm)
    ((tone_def t).trans (hold_zero ht))

lemma len_total (t) : len t = total (frame t) := rfl

lemma len_pair (t) :
    len t ≼ₚ cexp (σ.disk t) ∧ cexp (σ.disk t) ≼ₚ len t := by
  rw [← gain_disk t, len_total]
  rcases le_total t ChargingGeometry.join with h | h
  · exact ⟨(view_disk h).length, (view_disk h).length_lo⟩
  · rw [disk_zero h, mul_zero, cexp_zero]
    exact ⟨(view_neck h).short, (still t).wide_total⟩

lemma disk_bound (ht : t ≤ ChargingGeometry.join) (x) :
    ‖g (t, x)‖ ≤ scalePowerNorm 1e-5 * ‖len t‖ ∧ ‖g (t, x)‖ ≤ scalePowerNorm 1.2 :=
  (view_disk ht).budget (disk_run t) (disk_mem t).2 x

local instance timed : ChargingGeometry.Timed where
  schedule := σ
  len_le t := (len_pair t).1
  len_ge t := (len_pair t).2
  g_expand h a := expand (.inl ⟨h, a⟩)
  g_neck h a := expand (.inr ⟨a, h⟩)
  g_bound h x := (disk_bound h x).1
  pause := pause
  g_s := g_s
  m_bound := m_bound
  b_bound := b_bound
  m_s := m_s
  mu_bound := mu_bound
  mu_t := mu_t
  accel_bound p := (accel_bounds p (balanced _)).1
  accel_t p := (accel_bounds p (balanced _)).2.1
  accel_tt p := (accel_bounds p (balanced _)).2.2

lemma threaded : Nonempty Threaded := by
  obtain ⟨w, wind, place⟩ := diskReel.threaded
  refine ⟨w, wind, ?_⟩
  intro x
  change Chord.belt (frame ChargingGeometry.entry x) = _
  rw [frame_disk ChargingGeometry.entry_lt_join.le, disk_entry]
  exact place x

/-! ## Geometry estimates -/

attribute [local instance] shaft
variable {p : Plane}

lemma g_expand {s t} (h : Outward s t) (x) : ‖g (s, x)‖ ≤ ‖g (t, x)‖ :=
  VScale.le.norm (v := .poly) (expand h x)

lemma neck_area (h : ChargingGeometry.join ≤ p.1) : ‖g p‖ * ‖r p‖ ^ 2 = 1 :=
  (view_neck h).area p.2

lemma r_disk (h : p.1 ≤ ChargingGeometry.join) : ‖r p‖ = 1 :=
  (view_disk h).norm_rad p.2

lemma shrink_le (p) : ‖shrink p.1‖ ≤ ‖r p‖ := by
  rcases le_total p.1 ChargingGeometry.join with h | h
  · rw [r_disk h, Contraction.disk h]
  · have l : cexp (-(σ.neck p.1)) ≼ₚ r p ^ 2 := (view_neck h).lower p.2
    ctrop (mode := fine) [l, shrink_norm p.1]

lemma r_lower (p) : ‖Slot.rStar‖ ≤ ‖r p‖ :=
  (shrink_lower _).trans (shrink_le p)

lemma g_upper [FarApart] (p) : ‖g p‖ ≤ scalePowerNorm 2.1 := by
  rcases le_total p.1 ChargingGeometry.join with h | h
  · exact (disk_bound h p.2).2.trans (by trop)
  · trop [neck_area h, r_lower p]

lemma len_entry : ‖len ChargingGeometry.entry‖ = scalePowerNorm 1.1 := by
  rw [len_total, (view_disk ChargingGeometry.entry_lt_join.le).norm_total, disk_entry]
  exact rounds_reach

lemma up (p : Plane) (s : radius p ≺ₚ 1) : 0 < (tan p).2 := by
  rcases le_total p.1 ChargingGeometry.join with h | h
  · have e : 1 ≼ₚ radius p := (view_disk h).thick p.2
    ctrop (mode := polylog) [s, e]
  · exact (view_neck h).upward s

lemma frame_calm : frame ChargingGeometry.calm = needle σ.kn := by
  rw [frame_neck ChargingGeometry.join_lt_calm.le, neck_calm]

lemma room [HarmTheory] [HarmColAlgebra] [HarmCol] [FarApart] : Room where
  r_pos p := (still p.1).radius p.2
  r_lower := r_lower
  r_upper p := (still p.1).norm_radius p.2
  tangent_unit p := by rw [tangent_eq]; exact tan_unit p
  small_Y p := (still p.1).ball p.2
  jet_Y := Y_jet
  jet_r := r_jet
  expand := g_expand
  g_upper := g_upper
  r_disk := r_disk
  g_disk {p} h := (disk_bound h p.2).2
  len_entry := len_entry
  tangent_disk h x y := by rw [tangent_eq]; exact (view_disk h).twist x y
  center := by
    change frame _ _ = _
    rw [frame_calm]
    exact neckReel.center
  len_neck h := (view_neck h).norm_total
  neck_product := neck_area
  upward {p} h := by
    rw [tangent_eq]
    exact up _ (show r p ≺ₚ 1 by ctrop (mode := fine) [h])
  neck_iso h := (view_neck h).isolated
  pause_entry h := hold_rest (σ.hold_entry h) (σ.hold_entry_of_le le_rfl)
  pause_join h := hold_rest (σ.hold_join h) (σ.hold_join (by norm_num))
  pause_calm h := hold_rest (σ.hold_calm h) (σ.hold_calm_of_le le_rfl)
  move_Y := Motion.movePath
  regular_u := regular_air
  regular_potential := regular_music
  jet_u := jet_air
  jet_potential := jet_music
  grad_potential := grad_music
  lap_potential := lap_music
  div_u := div_air
  regular_nu := regular_spar
  period_nu := per_spar
  jet_nu := spar_jet
  det_nu p := by rw [tangent_eq]; exact spar_det p (up p)
  nu_disk {p} h := by rw [tangent_eq]; exact spar_disk ((view_disk h).thick p.2)
  nu_narrow := spar_narrow

lemma tested : Tested := by
  constructor
  change FreeFlightSignal.FullRank degree (total (frame ChargingGeometry.calm))
    (rewind (frame ChargingGeometry.calm))
  rw [frame_calm]
  exact neckReel.rank

end Loom

attribute [local instance] tempo Loom.track shaft film motion shape rig

public theorem build [HarmTheory] [HarmColAlgebra] [HarmCol] :
    WStep (Pool ChargingGeometry.ReadySlot Capacity FarApart)
      (MovingLoop Wind Track Tempo ChargingGeometry.Timed Room Threaded TrackMatches
        Playback Contraction Strain :
       Tested) := by
  filter_upwards
  intros
  obtain ⟨script, ⟨tape⟩⟩ := tapes
  obtain ⟨w⟩ := threaded
  let : ChargingGeometry.Timed := timed
  exact ⟨shape, rig, Loom.track, tempo, timed, room, w, track_setWind spar,
    playback, shaft, strained shrink_le, tested⟩

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
