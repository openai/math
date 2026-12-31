module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRenderSpaces
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Seam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionStability
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets

/-!
# Periodic wave solver and packet density in rendering

Still independent of Einstein. `Render`, mostly namespace `Band`.

* **Operator**. Given a drum and a smoothing correction N, consider the
  para wave operator with N, on periodic displacements ("reels"). It maps
  into projected force; thus equality of outputs can be tested on
  the interior domain. Algebra, `wave_smooth`, time bootstrap
  (`upgrade_con` including convergence).
* **Seam**. `Ready` for geometry and coefficient regularity. Evolution
  of pairs on the period slab; convert to/from a seam problem (especially
  `seam_jump`, `realize`). Useful notion of `Trace` regularity
  (on top of the baseline `Clear`, just test data at the initial time).
  Spatial upgrade (`Solves.lift`).
* **Solver**. Where the seam has a bounded reality-preserving section
  (`Split`), `solve` for displacement, `Split.lin` on various spaces.
  At high levels we have persistence with room (`High.con`).
* **Packets**. `Split.rich` for packet density at low regularity
  (needs seeds and their truncations, and adjoint regularity).
  `Full.clean` for strong approximation: how to use the packets,
  also with the coefficients varying.

Uses seam theory (`Drum`, `Seam`) and rooms (`Spaces`); in turn provides
linear wave ingredients for rendering in `Studio`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
open Torus Wave HScale

/-! ## Setting, projectors -/

/-- The band is set up: drum (geometry, para convention and period) with a correction
chosen for the entire performance. This file doesn't use how N was obtained. -/
structure Band (ι : Type) [Fintype ι] extends Drum where
  N : State ι → ℝ → State ι
  pos : 0 < L
  cover : c.Valid d
  corr : toDrum.Correction N

variable {ι : Type} [Fintype ι]

abbrev Track (ι : Type) := ℝ → X 3 → Coeff ι

/-- Coefficient path space, spatial order 5, temporal order k. -/
abbrev tones (L : ℝ) (k : ℕ) := fields (Coeff ι) L k 5

namespace Band

variable (B : Band ι)

/-- Simultaneous projector on states (domain and reality). -/
def pr (x : State ι) : State ι := B.proj ((Y ι).re x)

/-- Simultaneous projector on single strips. -/
def cap (f : Strip ι) : Strip ι := (B.pr (f, 0)).1

/-- Simultaneous projector on reels. -/
def cut (f : Reel ι) : Reel ι := fun t => B.cap (f t)

/-- The para acceleration part. -/
def osc (a : Track ι) (u : Reel ι) : Reel ι :=
  fun t => B.mode.acc (a t) ((Y ι).re (duo u t))

/-- Correction acceleration component (subtracted from the para acceleration),
using even the unprojected part of the seam data. -/
def kick (u : Reel ι) : Reel ι :=
  fun t => (B.N (duo u 0) t).2

/-- Convert a would-be acceleration f into the corresponding force for the
corrected para operator acting on u. The wave itself is this expression
at u's actual second derivative; also used with f given nonlinearly. -/
def load (a : Track ι) (u f : Reel ι) : Reel ι :=
  B.cut (f - B.osc a u + B.kick u)

/-- Corrected wave operator. Output is force (projected real). -/
def wave (a : Track ι) (u : Reel ι) : Reel ι :=
  B.load a u (dot (dot u))

/-- Slice formula for `cut ∘ osc`. -/
def noise (a : X 3 → Coeff ι) (y : State ι) : Strip ι :=
  B.cap (B.mode.acc a ((Y ι).re y))

/-- Correction sound from tapping a seam state (`cut ∘ kick` on periodic data). -/
def tap (x : State ι) (t : ℝ) := B.cap (B.N x t).2

/-- A small common space for algebra. -/
abbrev base := reel (ι := ι) B.L 2 4

variable {s r : ℝ} {k : ℕ} {x : State ι} {u : Reel ι}

theorem isProj : (Y ι).IsProj B.proj :=
  Boundary.isProj ι _ B.cover

theorem proj_lin (s : ℝ) : (Ybox (ι := ι) s).Lin (Ybox s) B.proj := by
  obtain ⟨_, h⟩ := B.isProj.bounded s
  exact ⟨h.clm.restrictScalars ℝ, fun _ => rfl⟩

theorem pr_lin (s : ℝ) : (Ybox s).Lin (Ybox s) B.pr :=
  (Room.box_re _ s).trans (B.proj_lin s)

theorem proj_pr (hx : (Y ι).Has s x) : B.proj (B.pr x) = B.pr x :=
  B.isProj.fixed hx.re.reg

theorem bar_pr (hx : (Y ι).Has s x) : (Y ι).bar (B.pr x) = B.pr x := by
  rw [pr, B.isProj.real hx.re.reg, bar_re]

theorem pr_self (hp : B.proj x = x) (hb : (Y ι).bar x = x) : B.pr x = x := by
  rw [pr, re_of_bar hb, hp]

theorem pr_pr (hx : (Y ι).Has s x) : B.pr (B.pr x) = B.pr x :=
  B.pr_self (B.proj_pr hx) (B.bar_pr hx)

theorem pr_eq (x : State ι) : B.pr x = (B.cap x.1, B.cap x.2) := rfl

theorem cap_lin (s : ℝ) : (Sbox s).Lin (Sbox s) B.cap :=
  ((((Sbox s).refl.pair ((Sbox s).lin_zero _)).trans (Ypair ι le_rfl)).trans (B.pr_lin s)).trans
    (Yfst _ _)

theorem cap_cap {f} (hf : (Wave.Acc ι).Has s f) : B.cap (B.cap f) = B.cap f := by
  have h := B.pr_pr (s := s) (x := (f, 0)) (Y.has_pair.mpr ⟨hf, HScale.has_zero _ _⟩)
  rw [B.pr_eq, B.pr_eq] at h
  exact (Prod.mk.inj h).1

theorem cut_lin (k : ℕ) (s : ℝ) : (reel B.L k s).Lin (reel B.L k s) B.cut :=
  (B.cap_lin s).arc B.L k

theorem cut_cut (hu : (reel B.L k s).Has u) : B.cut (B.cut u) = B.cut u :=
  funext fun _ => B.cap_cap (box_has.mp (hu.slice _))

theorem cut_dot (hu : (reel B.L (k+1) s).Has u) :
    dot (B.cut u) = B.cut (dot u) :=
  ((B.cap_lin s).dOn Set.ordConnected_univ hu.dOn hu.cont hu.dot.cont).dot

theorem cut_duo (hu : (reel B.L (k+1) s).Has u) (t) :
    duo (B.cut u) t = B.pr (duo u t) := by
  rw [duo, B.cut_dot hu, B.pr_eq]; rfl

/-! ## Algebra and mapping properties of the operator -/

theorem acc_bilin (s : ℝ) :
    (Fbox _ 5).Bilin (Ybox s) (Sbox (ι := ι) (s-2)) (fun a y => B.mode.acc a y) := by
  obtain ⟨_, _, _, h⟩ := Mode.clm_para ι s
  obtain ⟨A, _, he⟩ := h B.c B.b
  exact ⟨A, he⟩

theorem osc_lin (k : ℕ) (s : ℝ) :
    (tones B.L k).Bilin (reel B.L (k+1) s) (reel B.L k (s-2)) B.osc :=
  (((B.acc_bilin s).pre_right (Room.box_re _ _)).arc B.L k).pre_right (lin_duo ..)

theorem N_lin (k : ℕ) (hs : 1 ≤ s) (r : ℝ) :
    (Ybox s).Lin (traj B.L k r) B.N := by
  obtain ⟨A, hA, he⟩ := B.corr.smooth s r hs
  have hp : Function.Periodic A B.L :=
    fun t => ContinuousLinearMap.ext fun x => Space.ext (by rw [he, he, B.corr.period x.val t])
  -- Bundle as a periodic path of real operators and apply pointwise.
  let F := ContinuousLinearMap.restrictScalarsL ℂ ((Y ι).Space s) ((Y ι).Space r) ℝ ℝ
  obtain ⟨x, hx⟩ := PC.of_smooth B.pos k (hp.comp F)
    (F.contDiff.comp (hA.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ _))))
  refine ⟨(PC.app _ _ B.L k x).comp PC.const, fun y => funext fun t => ?_⟩
  change ((PC.app _ _ B.L k x (PC.const y)).path t).val = _
  rw [PC.app_path, PC.const_path, hx]
  exact he t y

private theorem N_vel (k : ℕ) (hs : 1 ≤ s) (r : ℝ) :
    (Ybox s).Lin (reel B.L k r) (fun x t => (B.N x t).2) :=
  ((B.N_lin k hs (r+1)).trans ((Ysnd _ _).arc B.L k)).trans
    ((Wave.Acc ι).cycle_lower _ le_rfl (by linarith only))

theorem noise_bilin (r : ℝ) : (Fbox _ 5).Bilin (Ybox r) (Sbox (r-2)) B.noise :=
  ((B.acc_bilin r).pre_right (Room.box_re _ _)).post (B.cap_lin _)

theorem tap_lin (hs : 1 ≤ s) (r : ℝ) : (Ybox s).Lin (reel B.L 0 r) B.tap :=
  (B.N_vel 0 hs r).trans (B.cut_lin 0 r)

theorem tap_fixed (hs : 1 ≤ s) (hx : (Ybox s).Has x) (t) :
    B.cap (B.tap x t) = B.tap x t :=
  B.cap_cap (box_has.mp (((B.N_vel 0 hs s).has hx).slice t))

theorem kick_lin (j k : ℕ) (hs : 1 ≤ s) (r : ℝ) :
    (reel B.L (j+1) s).Lin (reel B.L k r) B.kick :=
  let hp := (lin_duo _ B.L j s).trans ((Ybox s).time B.L j 0)
  hp.trans (B.N_vel k hs r)

variable {a : Track ι}

theorem ddy_lin (k : ℕ) (s : ℝ) :
    (reel B.L (k+2) s).Lin (reel (ι := ι) B.L k (s-2)) (fun u => dot (dot u)) :=
  (((Wave.Acc ι).cycle_dot _ _ _).trans ((Wave.Acc ι).cycle_dot _ _ _)).trans
    ((Wave.Acc ι).cycle_lower _ le_rfl (by linarith only))

private theorem osc_two (k : ℕ) (s : ℝ) :
    (tones B.L k).Bilin (reel B.L (k+2) s) (reel B.L k (s-2)) B.osc :=
  (B.osc_lin k s).pre_right ((Wave.Acc ι).cycle_lower _ (Nat.le_succ _) le_rfl)

private theorem uncut_lin (hs : 1 ≤ s) (ha : (tones B.L k).Has a) :
    (reel B.L (k+2) s).Lin (reel B.L k (s-2))
      (fun u => dot (dot u) - B.osc a u + B.kick u) :=
  ((B.ddy_lin k s).sub ((B.osc_two k s).right ha)).add (B.kick_lin (k+1) _ hs _)

/-- Joint smoothness in coefficient path and displacement; the variation from
the coefficients is the (negative) projected para acceleration with varying coefficient. -/
theorem wave_smooth (k : ℕ) (hs : 1 ≤ s) :
    ((tones B.L k).prod (reel B.L (k+2) s)).Smooth (reel B.L k (s-2))
      (fun z => B.wave z.1 z.2)
      (fun z v => B.wave z.1 v.2 - B.cut (B.osc v.1 z.2)) := by
  have hw := (tones (ι := ι) B.L k).snd (reel (ι := ι) B.L (k+2) s)
  have hd := (hw.trans (B.ddy_lin k s)).smooth
  have ho := B.osc_two k s
  have hk := (hw.trans (B.kick_lin (k+1) k hs (s-2))).smooth
  have hf := ((hd.sub ho.smooth).add hk).trans (B.cut_lin ..).smooth
  refine hf.congr (fun _ _ => rfl) fun z v hz hv => ?_
  change B.cut (dot (dot v.2) - (B.osc z.1 v.2 + B.osc v.1 z.2) + B.kick v.2) = _
  rw [wave, load, ← (B.cut_lin ..).map_sub
    ((B.uncut_lin hs hz.fst).has hv.snd) (ho.has hv.fst hz.snd)]
  congr 1
  abel

/-- Base coefficient regularity (enough for the algebra; in applications
we'll have much more). -/
abbrev Compatible (a : Track ι) := (tones B.L 0).Has a
abbrev forces := reel (ι := ι) B.L 0 (4-2)

/-- A clear signal: a displacement with both projections already applied,
of at least base regularity. -/
structure Clear (u : Reel ι) : Prop where
  has : B.base.Has u
  cut : B.cut u = u

variable {B} {v : Reel ι}

theorem Clear.duo (hu : B.Clear u) (t) : B.pr (duo u t) = duo u t := by
  rw [← B.cut_duo hu.has, hu.cut]

theorem Clear.add (hu : B.Clear u) (hv : B.Clear v) : B.Clear (u+v) :=
  ⟨hu.has.add hv.has, by rw [(B.cut_lin ..).map_add hu.has hv.has, hu.cut, hv.cut]⟩

theorem Clear.sub (hu : B.Clear u) (hv : B.Clear v) : B.Clear (u-v) :=
  ⟨hu.has.sub hv.has, by rw [(B.cut_lin ..).map_sub hu.has hv.has, hu.cut, hv.cut]⟩

theorem Clear.smul (hu : B.Clear u) (c : ℝ) : B.Clear (c • u) :=
  ⟨hu.has.smul c, by rw [(B.cut_lin ..).map_smul hu.has c, hu.cut]⟩

theorem base_duo (hu : B.base.Has u) :
    (traj B.L 1 4).Has (duo u) :=
  (lin_duo ..).has hu

variable (B) in
theorem ddy (hu : B.base.Has u) : B.forces.Has (dot (dot u)) :=
  (B.ddy_lin ..).has hu

private theorem kick_has (hu : B.base.Has u) : B.forces.Has (B.kick u) :=
  (B.kick_lin _ _ (by norm_num) _).has hu

theorem Clear.cut_ddy (hu : B.Clear u) : B.cut (dot (dot u)) = dot (dot u) := by
  rw [← B.cut_dot hu.has.dot, ← B.cut_dot hu.has, hu.cut]

namespace Compatible
variable (ha : B.Compatible a)
include ha

theorem osc (hu : B.base.Has u) : B.forces.Has (B.osc a u) :=
  (B.osc_two ..).has ha hu

theorem wave : B.base.Lin B.forces (B.wave a) :=
  (B.uncut_lin (by norm_num) ha).trans (B.cut_lin ..)

variable {f g : Reel ι}

theorem load_eq (hu : B.base.Has u) (hf : B.forces.Has f) :
    B.load a u f = B.cut f - B.cut (B.osc a u) + B.cut (B.kick u) := by
  rw [load, (B.cut_lin ..).map_add (hf.sub (ha.osc hu)) (kick_has hu),
    (B.cut_lin ..).map_sub hf (ha.osc hu)]

theorem load_sub (hu : B.base.Has u) (hf : B.forces.Has f) (hg : B.forces.Has g) :
    B.load a u f - B.load a u g = B.cut (f - g) := by
  rw [ha.load_eq hu hf, ha.load_eq hu hg, (B.cut_lin ..).map_sub hf hg]
  abel

theorem cut_load (hu : B.base.Has u) (hf : B.forces.Has f) : B.cut (B.load a u f) = B.load a u f :=
  B.cut_cut ((hf.sub (ha.osc hu)).add (kick_has hu))

theorem cut_wave (hu : B.base.Has u) : B.cut (B.wave a u) = B.wave a u :=
  ha.cut_load hu (B.ddy hu)

theorem accel (hu : B.Clear u) :
    dot (dot u) = B.wave a u + (B.cut (B.osc a u) - B.cut (B.kick u)) := by
  rw [Band.wave, ha.load_eq hu.has (B.ddy hu.has), hu.cut_ddy]
  abel

theorem playback (hu : B.Clear u) (t) :
    B.wave a u t = dot (dot u) t - B.noise (a t) (duo u t) + B.tap (duo u 0) t := by
  change _ = _ - B.cut (B.osc a u) t + B.cut (B.kick u) t
  rw [ha.accel hu, Pi.add_apply, Pi.sub_apply]
  abel

theorem wave_delta {b : Track ι} (hb : B.Compatible b) (hu : B.base.Has u) :
    B.wave a u - B.wave b u = B.cut (B.osc (b-a) u) := by
  unfold Band.wave
  rw [ha.load_eq hu (B.ddy hu), hb.load_eq hu (B.ddy hu),
    ((B.osc_two ..).left hu).map_sub hb ha, (B.cut_lin ..).map_sub (hb.osc hu) (ha.osc hu)]
  abel

end Compatible

/-! ## Time bootstrap -/

variable (B)

theorem tones_lower {j} (hj : j ≤ k) : (tones B.L k).Lin (tones (ι := ι) B.L j) (fun u => u) :=
  (Fbox _ _).shorter B.L _ hj

variable {w : ℋ (Reel ι)} {b : ℋ (Track ι)}

theorem climb_zero (hu : B.base.Has u) (hw : Ev (B.base.Has w))
    (hc : (traj B.L 0 s).Con (duo w) (duo u)) :
    (reel B.L 1 (s-1)).Con w u :=
  (((Yfst _ _).arc _ _).con hc |>.lower le_rfl (sub_le_self _ zero_le_one)).succ B.pos
    (by evt [hw]; exact hw.dOn) hu.dOn (((Ysnd _ _).arc _ _).con hc)

variable {B}

theorem climb (hu : B.Clear u) (hw : Ev (B.Clear w)) (hs : 1 ≤ s)
    (hc : (reel B.L (k+1) s).Con w u)
    (ha : (tones B.L k).Con b a)
    (hf : (reel B.L k (s-2)).Con (B.wave b w) (B.wave a u)) :
    (reel B.L (k+2) (s-2)).Con w u := by
  have hc1 := hc.lower (by omega : 1 ≤ k+1) (by linarith only : s-2 ≤ s)
  have hc0 := hc1.lower (Nat.zero_le _) le_rfl
  have hcv := ((Wave.Acc ι).cycle_dot _ _ _).con hc1
  refine hc0.succ B.pos (by evt [hw]; exact hw.has.dOn) hu.has.dOn
    (hcv.succ B.pos (by evt [hw]; exact hw.has.dot.dOn) hu.has.dot.dOn ?_)
  have q := B.cut_lin k (s-2)
  have e := hf.add ((q.con ((B.osc_lin ..).con ha hc)).sub
    (q.con ((B.kick_lin _ _ hs _).con hc)))
  refine e.congr ?_ (Compatible.accel ((B.tones_lower (Nat.zero_le _)).has ha.has) hu).symm
  evt [hw, ha.ev] with hw ha
  exact (Compatible.accel ((B.tones_lower (Nat.zero_le _)).has ha) hw).symm

/-- Time bootstrap with convergence. From level s convergence of the wave
pairs and convergence of the waves through k time orders. -/
theorem upgrade_con (hu : B.Clear u) (hw : Ev (B.Clear w)) (hr : 1 ≤ r)
    (hrs : r ≤ s - (2*k+3))
    (hc : (traj B.L 0 s).Con (duo w) (duo u))
    (ha : (tones B.L k).Con b a)
    (hf : (reel B.L k (s-1)).Con (B.wave b w) (B.wave a u)) :
    (reel B.L (k+2) r).Con w u := by
  -- The spatial budget after j steps is (s−1)−2j.
  have step (j : ℕ) (hj : j ≤ k+1) : (reel B.L (j+1) (s-1-2*j)).Con w u := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, mul_zero, sub_zero]
      exact B.climb_zero hu.has (by evt [hw]; exact hw.has) hc
    | succ j ih =>
      have hj : j ≤ k := Nat.le_of_succ_le_succ hj
      rw [Nat.cast_succ, mul_add, mul_one, ← sub_sub]
      exact climb hu hw (by linarith only [hrs, hr, Nat.cast_le (α := ℝ) |>.mpr hj]) (ih (by omega))
        ((B.tones_lower hj).con ha) (hf.lower hj (by linarith only [Nat.cast_nonneg (α := ℝ) j]))
  exact (step _ le_rfl).lower le_rfl (by push_cast; linarith only [hrs])

end Band
end

/-!
## The para wave seam: a displacement formulation

Convert the seam equation into a periodic solver for the corrected real
wave. An intermediate step, also useful in the packet density argument, is
the displacement equation *before* periodic gluing.
-/

section
open Wave Torus HScale Set Function

variable {ι : Type} [Fintype ι]

def vel (x : Strip ι) : State ι := (0, x)

variable (ι) in
theorem vel_lin (s : ℝ) : (Sbox (s-1)).Lin (Ybox (ι := ι) s) vel :=
  ((Room.lin_zero _ _).pair (Room.refl _)).trans (Ypair ι le_rfl)

namespace Band

variable (B : Band ι)

abbrev I := Icc 0 B.L
theorem i0 : 0 ∈ B.I := ⟨le_rfl, B.pos.le⟩
theorem iL : B.L ∈ B.I := ⟨B.pos.le, le_rfl⟩

/-- Now take the coefficients from a wave equation on spacetime. -/
abbrev W (a : LinearEq ι) := B.wave (slice a)
/-- Seam operator on all data (including exterior); identity minus the corrected
return map on *projected input*, with output projected as well. Complex-linear; commutes
with conjugation. -/
abbrev seam (a : LinearEq ι) (s : ℝ) := B.A a B.N s

/-- Geometry and regularity hypotheses on the wave. -/
structure Ready (a : LinearEq ι) : Prop where
  valid : B.Valid a
  comp : B.Compatible (slice a)

/-- Full torus forcing for the first-order system, including minus the correction
using seam data x. -/
def feed (x : State ι) (f : Reel ι) : ℝ → State ι :=
  fun t => vel (f t) - B.N x t

def start (a : LinearEq ι) (x : State ι) (f : Reel ι) :=
  a.run B.mode 0 x (B.feed x f)

/-- Solve forwards from x with force f and project. Here we don't re-project x on the
way in; if x is already projected, get the exact initial data. We also don't project
the force on the way in (contrast `solve` later). -/
def roll (a : LinearEq ι) (x : State ι) (f : Reel ι) (t : ℝ) : State ι :=
  B.proj (B.start a x f t)

/-- Forcing contribution to the seam. -/
def hit (a : LinearEq ι) (f : Reel ι) : State ι :=
  B.roll a 0 f B.L

/-- Right side of projected equation. -/
def rate (a : LinearEq ι) (t : ℝ) (x y : State ι) (q : Strip ι) : State ι :=
  (y.2, q + (B.noise (slice a t) y - B.tap x t))

theorem rate_snd (a : LinearEq ι) (t : ℝ) (x y : State ι) (v) :
    (B.rate a t x y (v - B.noise (slice a t) y + B.tap x t)).2 = v := by
  simp only [rate]; abel

def rates (a : LinearEq ι) (y : ℝ → State ι) (f : Reel ι) : ℝ → State ι :=
  fun t => B.rate a t (y 0) (y t) (f t)

/-- Pair evolution on the period slab. All projected, real.
Here `dOn` uses scalar derivatives component by component in the Hilbert scale. -/
structure Plays (a : LinearEq ι) (y : ℝ → State ι) (f : Reel ι) : Prop where
  cont : (Y ι).ContOn 4 y B.I
  contf : (Wave.Acc ι).ContOn (4-2) f B.I
  fixed t : t ∈ B.I → B.pr (y t) = y t
  cap t : t ∈ B.I → B.cap (f t) = f t
  dOn : (Y ι).DOn y (B.rates a y f) B.I

variable {s t : ℝ} {x z : State ι} {f g : Reel ι}

/-! ### Locality and projection -/

theorem pr_proj_bar (hx : (Y ι).Has s x) (hp : B.pr x = x) :
    B.proj x = x ∧ (Y ι).bar x = x := by
  rw [← hp]
  exact ⟨B.proj_pr hx, B.bar_pr hx⟩

theorem pr_vel (q : Strip ι) : B.pr (vel q) = vel (B.cap q) := by
  simp [pr_eq, vel, (B.cap_lin 0).zero]

theorem bar_N (hs : 1 ≤ s) (hx : (Y ι).Has s x)
    (hb : (Y ι).bar x = x) (t) :
    (Y ι).bar (B.N x t) = B.N x t := by
  rw [← B.corr.bar x (hx.lower hs) t, hb]

theorem N_has (hs : 1 ≤ s) (hx : (Y ι).Has s x) (r t : ℝ) : (Y ι).Has r (B.N x t) :=
  box_has.mp (((B.N_lin 0 hs r).has (box_has.mpr hx)).slice _)

theorem proj_eq_pr (hb : (Y ι).bar x = x) : B.proj x = B.pr x := by
  rw [pr, re_of_bar hb]

theorem bar_feed (hs : 1 ≤ s) (hx : (Y ι).Has s x) {r}
    (hf : (Wave.Acc ι).Has (r-1) (f t))
    (hb : (Y ι).bar x = x) (hc : B.cap (f t) = f t) :
    (Y ι).bar (B.feed x f t) = B.feed x f t := by
  have hp : B.pr (vel (f t)) = vel (f t) := by rw [B.pr_vel, hc]
  have hb' := (B.pr_proj_bar ((vel_lin _ _).hscale hf) hp).2
  rw [feed, bar_sub, B.bar_N hs hx hb, hb']

theorem gen_has {a : LinearEq ι} (ha : (Fbox _ 5).Has (slice a t))
    (hx : (Y ι).Has s x) :
    (Y ι).Has (s-1) (a.gen B.mode t x) :=
  Y.has_pair.mpr ⟨(Ysnd _ _).hscale hx,
    (box_has.mp ((B.acc_bilin _).has ha (box_has.mpr hx))).lower (by linarith only)⟩

/-- Feeding projected data into noise makes no difference (locality). -/
theorem noise_local {a : LinearEq ι} (ha : (Fbox _ 5).Has (slice a t))
    (hl : B.mode.Local B.d) (hx : (Y ι).Has s x) (hb : (Y ι).bar x = x) :
    B.noise (slice a t) (B.pr x) = B.cap (B.mode.acc (slice a t) x) := by
  have hy := (B.pr_lin s).hscale hx
  have e : B.pr (a.gen B.mode t (B.pr x)) = B.pr (a.gen B.mode t x) := by
    rw [← B.proj_eq_pr (by rw [LinearEq.bar_gen, B.bar_pr hx]),
      ← B.proj_eq_pr (x := a.gen _ _ x) (by rw [LinearEq.bar_gen, hb])]
    have h' := fbox_has.mp ha
    exact (Boundary.out_eq_iff B.cover (B.gen_has ha hy).reg (B.gen_has ha hx).reg).mpr
      (LinearEq.local_gen (by rintro ⟨⟩) h' h' (eqOn_refl _ _) hy hx
        (B.proj_eq_pr hb ▸ Boundary.eqIn_out B.cover hx.reg) hl)
  rw [pr_eq, pr_eq] at e
  rw [noise, re_of_bar (B.bar_pr hx)]
  exact (Prod.mk.inj e).2

theorem feed_cont (hs : 1 ≤ s) (hx : (Y ι).Has s x) (hf : (Wave.Acc ι).ContOn (s-1) f B.I) :
    (Y ι).ContOn s (B.feed x f) B.I :=
  ((vel_lin _ _).cont hf).sub
    (((B.N_lin 0 hs s).has (box_has.mpr hx)).cont.mono (subset_univ _))

namespace Ready
variable {B} {a : LinearEq ι} (h : B.Ready a)
include h

theorem plays {u : Reel ι} (hu : B.Clear u) : B.Plays a (duo u) (B.W a u) := by
  refine ⟨(base_duo hu.has).cont.mono (subset_univ _),
    (h.comp.wave.has hu.has).cont.mono (subset_univ _), fun t _ => hu.duo t,
    fun t _ => congrFun (h.comp.cut_wave hu.has) t, ?_⟩
  apply DOn.mono _ (subset_univ _)
  refine dOn_pair.mpr ⟨hu.has.dOn, ?_⟩
  have d : (Wave.Acc ι).DOn (dot u) (dot (dot u)) univ := hu.has.dot.dOn
  rw [h.comp.accel hu] at d
  exact d

theorem evl (s : ℝ) : a.Valid B.mode B.I s := h.valid.valid s

/-- The rate formula encodes the evolution on ordinary (not necessarily projected)
torus data: if z is such a real state, the rate on its projection is the projection
of the corresponding full-torus rate. -/
theorem rate_eq (hs : 1 ≤ s)
    (hx : (Y ι).Has s x) (hz : (Y ι).Has s z)
    (hf : (Wave.Acc ι).Has ((s-1)-1) (f t))
    (hb : (Y ι).bar x = x) (hz' : (Y ι).bar z = z) (hc : B.cap (f t) = f t) :
    B.rate a t x (B.pr z) (f t) = B.proj (a.gen B.mode t z + B.feed x f t) := by
  have e := B.bar_feed hs hx hf hb hc
  have hg := box_has.mpr (B.gen_has (h.comp.slice t) hz)
  have hv := box_has.mpr ((vel_lin _ _).hscale hf)
  have hn := box_has.mpr (B.N_has hs hx (s-1) t)
  rw [B.proj_eq_pr (by rw [bar_add, LinearEq.bar_gen, hz', e]),
    feed, (B.pr_lin _).map_add hg (hv.sub hn),
    (B.pr_lin _).map_sub hv hn, pr_vel, hc,
    rate, B.noise_local (h.comp.slice t) h.valid.sampling hz hz', pr_eq, pr_eq, pr_eq]
  apply Prod.ext
  · simp [LinearEq.gen, vel, B.corr.accel, (B.cap_lin 0).zero]
  · change f t + (_ - B.tap x t) = B.cap (B.mode.acc (slice a t) z) + (f t - B.tap x t)
    abel

/-! ### Propagation -/

open MeasureTheory in
/-- If it plays, it's given by forward evolution (uniqueness, including in
the presence of the nonlocal correction: it just uses initial data). -/
theorem eq_roll {y} (hy : B.Plays a y f) (ht : t ∈ B.I) :
    y t = B.roll a (y 0) f t := by
  have hc := hy.cont
  have hc' := hc.lower (show 4-1 ≤ (4:ℝ) by norm_num)
  have hp t (ht : t ∈ B.I) := B.pr_proj_bar (hc.has ht) (hy.fixed t ht)
  have hf := B.feed_cont (by norm_num) (hc'.has B.i0)
    (hy.contf.lower (by norm_num : (4:ℝ)-1-1 ≤ 4-2))
  let dy := fun t => a.gen B.mode t (y t)
  have hd : (Y ι).ContOn (4-1) dy B.I := (h.evl 4).cont_gen hc
  -- Split projected rate as dy + g. This auxiliary torus force g agrees with
  -- the prescribed feed after projection, which suffices for the interior by outflow.
  let g := fun t => B.proj (dy t + B.feed (y 0) f t) - dy t
  have hg : (Y ι).ContOn (4-1) g B.I :=
    ((B.proj_lin _).cont (hd.add hf)).sub hd
  have he : a.Solves B.mode B.I y g := by
    refine DOn.prim (hy.dOn.congr (eqOn_refl _ _) ?_) ordConnected_Icc (hd.add hg)
    intro t ht
    have eq := h.rate_eq (by norm_num) (hc.has B.i0) (hc.has ht)
      ((hy.contf.has ht).lower (by norm_num)) (hp 0 B.i0).2 (hp t ht).2 (hy.cap _ ht)
    rw [hy.fixed _ ht] at eq
    rw [rates, eq]
    exact add_sub_cancel _ _
  have hdum := (h.evl _).duhamel hc' he (hg.intble isCompact_Icc) B.i0 ht
  have eqIn : (y t).EqIn (B.start a (y 0) f t) B.d := by
    rw [hdum]
    refine (h.evl _).run_out h.valid.outflow (fun _ _ => h.valid.sampling)
      (fun _ _ => ⟨_, B.cover⟩) B.i0 ht ht.1 (hc'.has B.i0) (hc'.has B.i0)
      ((Boundary.out_eq_iff B.cover (hc'.has B.i0).reg (hc'.has B.i0).reg).mp rfl)
      (hg.intble isCompact_Icc) (hf.intble isCompact_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    refine (Boundary.out_eq_iff B.cover (hg.has hz).reg (hf.has hz).reg).mp ?_
    have hd' := box_has.mpr (hd.has hz)
    have hf' := box_has.mpr (hf.has hz)
    change B.proj (B.proj (_ + _) - _) = B.proj _
    rw [(B.proj_lin _).map_sub ((B.proj_lin _).has (hd'.add hf')) hd',
      B.isProj.fixed (hd.has hz |>.add (hf.has hz)).reg, (B.proj_lin _).map_add hd' hf',
      add_sub_cancel_left]
  have hs := (h.evl _).cont_run B.i0 (hc'.has B.i0) (hf.intble isCompact_Icc)
  exact (hp t ht).1.symm.trans ((Boundary.out_eq_iff B.cover
    (hc.has ht).reg (hs.has ht).reg).mpr eqIn)

section regular
variable (hs : 1 ≤ s) (hx : (Y ι).Has s x) (hf : (Wave.Acc ι).ContOn (s-1) f B.I)
include hs hx hf

theorem start_cont : (Y ι).ContOn s (B.start a x f) B.I :=
  (h.evl s).cont_run B.i0 hx ((B.feed_cont hs hx hf).intble isCompact_Icc)

theorem roll_cont : (Y ι).ContOn s (B.roll a x f) B.I :=
  (B.proj_lin s).cont (h.start_cont hs hx hf)

omit hs hf in
theorem roll₀ (f) : B.roll a x f 0 = B.proj x := by
  rw [roll, start, (h.evl s).run_initial B.i0 hx]

theorem proj_roll (ht : t ∈ B.I) :
    B.proj (B.roll a x f t) = B.roll a x f t :=
  B.isProj.fixed ((h.start_cont hs hx hf).has ht).reg

omit hf in
theorem bar_start (hf : (reel B.L 0 (s-1)).Has f)
    (hb : (Y ι).bar x = x) (hc : B.cut f = f) (ht : t ∈ B.I) :
    (Y ι).bar (B.start a x f t) = B.start a x f t := by
  have hg := B.feed_cont hs hx (hf.cont.mono (subset_univ _))
  rw [start, (h.evl s).bar_run B.i0 ht hx (hg.intble isCompact_Icc), hb,
    funext fun t => B.bar_feed hs hx (box_has.mp (hf.slice t)) hb (congrFun hc t)]

omit hf in
theorem bar_roll (hf : (reel B.L 0 (s-1)).Has f)
    (hb : (Y ι).bar x = x) (hc : B.cut f = f) (ht : t ∈ B.I) :
    (Y ι).bar (B.roll a x f t) = B.roll a x f t := by
  rw [roll, B.proj_eq_pr (h.bar_start hs hx hf hb hc ht)]
  exact B.bar_pr ((h.start_cont hs hx (hf.cont.mono (subset_univ _))).has ht)

theorem roll_dOn : (Y ι).DOn (B.roll a x f)
    (fun t => B.proj (a.gen B.mode t (B.start a x f t) + B.feed x f t)) B.I := by
  have hy := h.start_cont hs hx hf
  have hy' := hy.lower (sub_le_self _ zero_le_one)
  have hg := B.feed_cont hs hx hf
  have hg' := hg.lower (sub_le_self _ zero_le_one)
  have hd := ((h.evl s).cont_gen hy).add hg'
  have hd' : (Y ι).Prim (B.start a x f) _ B.I :=
    (h.evl s).solves_run B.i0 hx (hg.intble isCompact_Icc)
  exact (B.proj_lin _).dOn ordConnected_Icc (hd'.dOn ordConnected_Icc hy' hd) hy' hd

theorem roll_add (hz : (Y ι).Has s z) (hg : (Wave.Acc ι).ContOn (s-1) g B.I) (ht : t ∈ B.I) :
    B.roll a (x+z) (f+g) t = B.roll a x f t + B.roll a z g t := by
  have e : B.feed (x+z) (f+g) = B.feed x f + B.feed z g := by
    funext t
    have ev : vel (f t + g t) = vel (f t) + vel (g t) := Prod.ext (add_zero 0).symm rfl
    simp only [feed, (B.N_lin 0 hs s).map_add (box_has.mpr hx) (box_has.mpr hz), Pi.add_apply, ev]
    abel
  rw [roll, start, e, (h.evl s).run_add B.i0 ht hx hz ((B.feed_cont hs hx hf).intble isCompact_Icc)
    ((B.feed_cont hs hz hg).intble isCompact_Icc)]
  exact (B.proj_lin _).map_add (box_has.mpr ((h.start_cont hs hx hf).has ht))
    (box_has.mpr ((h.start_cont hs hz hg).has ht))

end regular

/-! ### Gluing -/

theorem seam_val (hs : 1 ≤ s) (x : (Y ι).Space s) :
    (B.seam a s x).val = x.val - B.roll a (B.proj x.val) 0 B.L := by
  have he y : B.feed y 0 = -B.N y := by
    funext t
    change 0 - _ = -_
    rw [zero_sub]
  rw [seam, h.valid.A_val B.corr hs, roll, start, he]

omit h in
theorem force_zero (B : Band ι) (s : ℝ) : (Wave.Acc ι).ContOn s (0 : Reel ι) B.I :=
  ((reel B.L 0 s).has_zero.cont.mono (subset_univ B.I))

theorem roll_zero (ht : t ∈ B.I) : B.roll a 0 0 t = 0 := by
  simpa only [add_zero, add_eq_left] using (h.roll_add (le_refl 1)
    (HScale.has_zero ..) (force_zero B _) (HScale.has_zero ..) (force_zero B _) ht).symm

section hit
variable (hs : 1 ≤ s) (hf : (Wave.Acc ι).ContOn (s-1) f B.I)
include hs hf

theorem hit_has : (Y ι).Has s (B.hit a f) :=
  (h.roll_cont hs (HScale.has_zero ..) hf).has B.iL

theorem hit_add (hg : (Wave.Acc ι).ContOn (s-1) g B.I) :
    B.hit a (f+g) = B.hit a f + B.hit a g := by
  simpa only [add_zero, hit] using
    h.roll_add hs (HScale.has_zero ..) hf (HScale.has_zero ..) hg B.iL

theorem hit_sub (hg : (Wave.Acc ι).ContOn (s-1) g B.I) :
    B.hit a (f-g) = B.hit a f - B.hit a g :=
  eq_sub_of_add_eq ((h.hit_add hs (f := f-g) (hf.sub hg) hg).symm.trans (by rw [sub_add_cancel]))

omit hf in
theorem hit_bar (hf : (reel B.L 0 (s-1)).Has f) (hc : B.cut f = f) :
    (Y ι).bar (B.hit a f) = B.hit a f :=
  h.bar_roll hs (HScale.has_zero ..) hf (by rw [bar_zero]) hc B.iL

theorem seam_eq (x : (Y ι).Space s) :
    (B.seam a s x).val = x.val - B.roll a (B.proj x.val) f B.L + B.hit a f := by
  have he := h.roll_add hs ((B.proj_lin s).hscale x.property)
    (force_zero B _) (HScale.has_zero ..) hf B.iL
  rw [zero_add, add_zero] at he
  rw [h.seam_val hs, he, hit]
  abel

/-- Before periodic gluing, the seam defect measures the endpoint jump. -/
theorem seam_jump {y} (hy : B.Plays a y f) (x : (Y ι).Space s) (hx : x.val = y 0) :
    (B.seam a s x).val = y 0 - y B.L + B.hit a f := by
  rw [h.seam_eq hs hf, hx, (B.pr_proj_bar (hy.cont.has B.i0) (hy.fixed _ B.i0)).1,
    ← h.eq_roll hy B.iL]

theorem seam_glue (x : (Y ι).Space s) (he : (B.seam a s x).val = B.hit a f) :
    B.proj x.val = x.val ∧ B.roll a x.val f B.L = x.val := by
  rw [h.seam_eq hs hf, add_eq_right, sub_eq_zero] at he
  have hp : B.proj x.val = x.val := by
    rw [he]
    exact h.proj_roll hs ((B.proj_lin s).hscale x.property) hf B.iL
  rw [hp] at he
  exact ⟨hp, he.symm⟩

end hit

/-- Periodic continuation with weak pair derivative. -/
theorem glued (hs : 1 ≤ s) (hf : (reel B.L 0 (s-1)).Has f) (hc : B.cut f = f)
    (x : (Y ι).Space s) (hb : (Y ι).bar x.val = x.val)
    (he : (B.seam a s x).val = B.hit a f) :
    ∃ y, (traj B.L 0 s).Has y ∧ y 0 = x.val ∧ (∀ t, B.pr (y t) = y t) ∧
      (Y ι).DOn y (B.rates a y f) univ := by
  have hf' := hf.cont.mono (subset_univ B.I)
  obtain ⟨hp, hL⟩ := h.seam_glue hs hf' x he
  have h0 := (h.roll₀ x.property f).trans hp
  obtain ⟨y, hy, eq⟩ := exists_periodic B.pos _ (hL.trans h0.symm)
  have hyc := (h.roll_cont hs x.property hf').congr eq
  have hy0 := (eq B.i0).trans h0
  have hyp t : B.pr (y t) = y t := by
    obtain ⟨_, ht, et⟩ := based B.pos hy t
    rw [← et, eq ht]
    exact B.pr_self (h.proj_roll hs x.property hf' ht)
      (h.bar_roll hs x.property hf hb hc ht)
  have hdy : Periodic (B.rates a y f) B.L := by
    intro t
    rw [rates, rates, rate, rate, hy t, hf.per t, h.comp.per t, tap, tap, B.corr.period _ t]
  refine ⟨y, has_cycle_Icc B.pos hy hyc, hy0, hyp, dOn_univ B.pos hy hdy ?_⟩
  refine (h.roll_dOn hs x.property hf').congr eq (fun t ht => ?_)
  have hz := (h.start_cont hs x.property hf').has ht
  have hz' := h.bar_start hs x.property hf hb hc ht
  rw [rates, hy0, eq ht, roll, B.proj_eq_pr hz', h.rate_eq hs x.property hz
    ((hf'.has ht).lower (sub_le_self _ zero_le_one)) hb hz' (congrFun hc t)]

end Ready

/-! ### Now work with periodic displacements again -/

abbrev edge (u : Reel ι) := duo u 0

theorem edge_lin : B.base.Lin (Ybox 4) edge :=
  (lin_duo ..).trans ((Ybox 4).time B.L 1 0)

theorem clear_zero : B.Clear 0 :=
  ⟨B.base.has_zero, (B.cut_lin 2 4).zero⟩

/-- Minimal hypothesis to work at level s: clear, with seam trace at s.
Then, if the force has the corresponding regularity, `Solves.lift` upgrades
the whole trajectory to level s. -/
structure Trace (s : ℝ) (u : Reel ι) : Prop extends B.Clear u where
  trace : (Ybox s).Has (edge u)

variable {B} {u v : Reel ι}

theorem Trace.lower (hu : B.Trace s u) {r} (hr : r ≤ s) : B.Trace r u :=
  ⟨hu.toClear, ((Y ι).box_lower hr).has hu.trace⟩

theorem Trace.add (hu : B.Trace s u) (hv : B.Trace s v) : B.Trace s (u+v) :=
  ⟨hu.toClear.add hv.toClear, by rw [B.edge_lin.map_add hu.has hv.has]; exact hu.trace.add hv.trace⟩

theorem Trace.sub (hu : B.Trace s u) (hv : B.Trace s v) : B.Trace s (u-v) :=
  ⟨hu.toClear.sub hv.toClear, by rw [B.edge_lin.map_sub hu.has hv.has]; exact hu.trace.sub hv.trace⟩

theorem Trace.smul (hu : B.Trace s u) (c : ℝ) : B.Trace s (c • u) :=
  ⟨hu.toClear.smul _, by rw [B.edge_lin.map_smul hu.has]; exact hu.trace.smul _⟩

theorem Clear.trace (hu : B.Clear u) (hc : (reel B.L 1 s).Has u) : B.Trace s u :=
  ⟨hu, ((lin_duo ..).has hc).slice _⟩

/-- Head of the recording: seam pair at level s (use with `Trace`). -/
def head (s : ℝ) (u : Reel ι) : (Y ι).Space s := (Ybox s).pack (edge u)

theorem Trace.head_val (hu : B.Trace s u) : (head s u).val = edge u :=
  hu.trace.val

theorem Trace.head_real (hu : B.Trace s u) :
    ((Y ι).reality s).conj (head s u) = head s u := by
  apply Space.ext
  rw [reality_conj, hu.head_val]
  exact (B.pr_proj_bar (box_has.mp hu.trace) (hu.toClear.duo 0)).2

theorem Trace.head_add (hu : B.Trace s u) (hv : B.Trace s v) :
    head s (u+v) = head s u + head s v := by
  rw [head, B.edge_lin.map_add hu.has hv.has]
  exact hu.trace.pack_add hv.trace

abbrev forcesAt (B : Band ι) (s : ℝ) := reel (ι := ι) B.L 0 (s-1)

variable (B) in
/-- `u` solves the periodic problem with RHS `f`. We require a seam trace at level
`s` (but don't specify the force regularity here); we include `Ready` so solution
arithmetic needs no further hypotheses. -/
structure Solves (a : LinearEq ι) (s : ℝ) (u f : Reel ι) : Prop extends B.Trace s u where
  wave : B.W a u = f
  ready : B.Ready a

namespace Solves
variable {a : LinearEq ι} (hu : B.Solves a s u f)
include hu

theorem lower {r} (hr : r ≤ s) : B.Solves a r u f :=
  ⟨hu.toTrace.lower hr, hu.wave, hu.ready⟩

theorem rhs (e : f = g) : B.Solves a s u g := e ▸ hu

theorem add (hv : B.Solves a s v g) : B.Solves a s (u+v) (f+g) :=
  ⟨hu.toTrace.add hv.toTrace, (hu.ready.comp.wave.map_add hu.has hv.has).trans
    (congrArg₂ _ hu.wave hv.wave), hu.ready⟩

theorem sub (hv : B.Solves a s v g) : B.Solves a s (u-v) (f-g) :=
  ⟨hu.toTrace.sub hv.toTrace, (hu.ready.comp.wave.map_sub hu.has hv.has).trans
    (congrArg₂ _ hu.wave hv.wave), hu.ready⟩

theorem smul (c : ℝ) : B.Solves a s (c • u) (c • f) :=
  ⟨hu.toTrace.smul _, (hu.ready.comp.wave.map_smul hu.has c).trans
    (congrArg _ hu.wave), hu.ready⟩

end Solves

namespace Ready
variable {a : LinearEq ι} (h : B.Ready a)
include h

/-- Recover a displacement with the prescribed wave. -/
theorem synth {y} (hs : 10 ≤ s) (hf : (reel B.L 0 (s-1)).Has f)
    (hy : (traj B.L 0 s).Has y) (hp : ∀ t, B.pr (y t) = y t)
    (hd : (Y ι).DOn y (B.rates a y f) univ) :
    ∃ u, B.Solves a s u f ∧ duo u = y := by
  let u := fun t => (y t).1
  have hdu : (Wave.Acc ι).DOn u (fun t => (y t).2) univ := (dOn_pair.mp hd).1
  have ey : duo u = y := funext fun t => Prod.ext rfl (congrFun hdu.dot t)
  have hu : (reel B.L 1 (s-1)).Has u :=
    ((((Yfst _ _).arc _ _).has hy).lower le_rfl (sub_le_self _ zero_le_one)).succ B.pos hdu
      (((Ysnd _ _).arc _ _).has hy)
  rw [← ey] at hd
  have hddy : (Wave.Acc ι).DOn (dot u)
      (f + (B.cut (B.osc (slice a) u) - B.cut (B.kick u))) univ := (dOn_pair.mp hd).2
  have q := B.cut_lin 0 (s-1-2)
  have hdd := (hf.lower le_rfl (by linarith only : s-1-2 ≤ s-1)).add
    ((q.has ((B.osc_lin ..).has h.comp hu)).sub
      (q.has ((B.kick_lin _ _ (by linarith only [hs]) _).has hu)))
  have hu4 := hu.lower le_rfl (by linarith only [hs] : 4 ≤ s-1)
  have hu' : B.Clear u :=
    ⟨(hu4.lower (by decide) le_rfl).succ B.pos hu4.dOn
      (hu4.dot.succ B.pos hddy (hdd.lower le_rfl (by linarith only [hs]))),
      funext fun t => show (B.pr (y t)).1 = _ from congrArg Prod.fst (hp t)⟩
  have ht : B.Trace s u := ⟨hu', (hy.congr ey.symm).slice _⟩
  refine ⟨u, ⟨ht, ?_, h⟩, ey⟩
  exact add_right_cancel ((h.comp.accel hu').symm.trans hddy.dot)

/-- Synthesize from a seam solution. -/
theorem realize (hs : 10 ≤ s) (hf : (reel B.L 0 (s-1)).Has f) (hc : B.cut f = f)
    (x : (Y ι).Space s) (hb : (Y ι).bar x.val = x.val)
    (he : (B.seam a s x).val = B.hit a f) :
    ∃ u, B.Solves a s u f ∧ duo u 0 = x.val := by
  obtain ⟨_, hy, h0, hp, hd⟩ := h.glued (by linarith only [hs]) hf hc x hb he
  obtain ⟨u, hu, hdu⟩ := h.synth hs hf hy hp hd
  exact ⟨_, hu, by rw [hdu, h0]⟩

theorem zero : B.Solves a s 0 0 :=
  ⟨⟨B.clear_zero, by rw [B.edge_lin.zero]; exact Room.has_zero _⟩, h.comp.wave.zero, h⟩

end Ready

namespace Solves
variable {a : LinearEq ι} (hu : B.Solves a s u f)
include hu

theorem plays : B.Plays a (duo u) f := hu.wave ▸ hu.ready.plays hu.toClear

theorem roll (ht : t ∈ B.I) : duo u t = B.roll a (edge u) f t :=
  hu.ready.eq_roll hu.plays ht

theorem ext (hv : B.Solves a s v f) (hp : edge u = edge v) : u = v := by
  funext t
  obtain ⟨z, hz, e⟩ := based (u := fun t => (u t, v t)) B.pos
    (fun t => Prod.ext (hu.has.per t) (hv.has.per t)) t
  have eq : duo u z = duo v z := by rw [hu.roll hz, hv.roll hz, hp]
  rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
  exact show (duo u z).1 = (duo v z).1 from congrArg Prod.fst eq

section
variable (hs : 1 ≤ s) (hf : (B.forcesAt s).Has f)
include hs hf

/-- Upgrade the solution's spatial regularity. -/
theorem lift : (traj B.L 0 s).Has (duo u) :=
  has_cycle_Icc B.pos (base_duo hu.has).per
    ((hu.ready.roll_cont hs (box_has.mp hu.trace) (hf.cont.mono (subset_univ _))).congr
      fun _ ht => hu.roll ht)

theorem seam : (B.seam a s (head s u)).val = B.hit a f := by
  have e := (base_duo hu.has).per 0
  rw [zero_add] at e
  rw [hu.ready.seam_jump hs (hf.cont.mono (subset_univ _)) hu.plays _ hu.head_val,
    e, sub_self, zero_add]
end

/-- Spatial + temporal upgrade. -/
theorem upgrade {r : ℝ} {k : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s - (2*k+3))
    (ha : (tones B.L k).Has (slice a))
    (hf : (reel B.L k (s-1)).Has f) :
    (reel B.L (k+2) r).Has u := by
  have hs : 1 ≤ s := by linarith only [hr, hrs, Nat.cast_nonneg (α := ℝ) k]
  have hc := hu.lift hs (hf.lower (Nat.zero_le _) le_rfl)
  exact (upgrade_con hu.toClear (Ev.all hu.toClear) hr hrs hc.const ha.const
    (hf.congr hu.wave.symm).const).has

omit hu in
/-- Periodic uniqueness at level s, given just trace regularity. -/
theorem zero (hu : B.Solves a s u 0) (hs : 1 ≤ s) (hi : Injective (B.seam a s)) :
    u = 0 := by
  have ker : B.seam a s (head s u) = 0 := Space.ext
    ((hu.seam hs (Room.has_zero _)).trans (hu.ready.roll_zero B.iL))
  apply hu.ext hu.ready.zero
  rw [← hu.head_val, hi (ker.trans (map_zero _).symm), Space.val_zero, B.edge_lin.zero]

end Band.Solves
end

/-!
## The periodic solver

Bounded linear solver using a section of the seam operator at a specified
level. Uniform and continuous dependence results.
-/

section
open Wave Torus HScale Set Function Filter

open MeasureTheory

/-! ### Uniform estimates -/

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {S : HScale E} {s L : ℝ} {I : Set ℝ} {f : ℋ (ℝ → E)}

/-- Wanes: tends uniformly to zero at the given level (on the given interval).
No periodicity required. -/
structure Wane (S : HScale E) (s : ℝ) (I : Set ℝ) (f : ℋ (ℝ → E)) : Prop where
  cont : Ev (S.ContOn s f I)
  null (t : ℋ ℝ) : Ev (t ∈ I) → (S.box s).Con (f t) 0

theorem Room.Con.wane {k} (hf : (S.cycle L k s).Con f 0) (hI : IsCompact I) :
    Wane S s I f :=
  ⟨by evt [hf.ev] with hf; exact hf.cont.mono (subset_univ _),
   fun t ht => let ⟨_, _, h⟩ := exists_cv_mem hI ht; hf.slice h⟩

theorem Wane.mass (hL : 0 ≤ L) (hf : Wane S s (Icc 0 L) f) :
    ∃ c : ℋ ℝ, Cv c 0 ∧ Ev (S.Mass s f (volume.restrict (Icc 0 L)) c) := by
  have h : Ev (∃ t ∈ Icc 0 L, IsMaxOn (fun t => S.norm s (f t)) (Icc 0 L) t) := by
    evt [hf.cont] with hf
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hf.norm
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp h
  have hc := ((Room.box_con_zero _).mp (hf.null t (Ev.and_iff.mp ht).1)).2.const_mul |L-0|
  rw [mul_zero] at hc
  refine ⟨_, hc, ?_⟩
  evt [hf.cont, ht] with hf ht
  rw [← uIcc_of_le hL] at hf ht ⊢
  exact (hf.mble measurableSet_uIcc).mass_const
    (by filter_upwards [ae_restrict_mem measurableSet_uIcc] with _ hz; exact ht.2 hz)

end

namespace Band

variable {ι : Type} [Fintype ι] {B : Band ι} {a : LinearEq ι}
  {b : ℋ (LinearEq ι)} {s r : ℝ}

/-- A family with uniform propagator bounds. -/
structure Steady (B : Band ι) (b : ℋ (LinearEq ι)) : Prop where
  ready : Ev (B.Ready b)
  bd (s : ℝ) : ∃ C, Ev (∀ t ∈ B.I, ∀ z ∈ B.I,
    (Y ι).Op s (Y ι) s (b.U B.mode t z) C)

theorem Ready.steady (h : B.Ready a) : B.Steady a :=
  ⟨Ev.all h, fun s => let ⟨_, hc⟩ := (h.evl s).op_U; ⟨_, Ev.all hc⟩⟩

theorem steady_of_jets (ha : B.Ready a) (hb : Ev (B.Ready b)) (hc : JetsCv 100 univ b a) :
    B.Steady b := by
  refine ⟨hb, fun s => ?_⟩
  obtain ⟨M, hM⟩ := ((hc.lower (by decide)).subset (subset_univ _)).uniform_low B.pos
    (hb.mono fun h => (h.evl s).low) (fun _ _ => ha.valid.good _)
  obtain ⟨C, _, hC⟩ := LinearEq.uniform_fixed ι B.mode s M 0 (B.L - 0)
  refine ⟨C, hM.mono fun h _ ht _ hz => ?_⟩
  exact hC ⟨ordConnected_Icc, isCompact_Icc, h, le_rfl, nofun, nofun⟩ ht hz
    (Real.dist_le_of_mem_Icc ht hz)

namespace Steady
variable {x : ℋ (State ι)} {f u : ℋ (Reel ι)}
  (h : B.Steady b) (hs : 1 ≤ s)
include h hs

omit h in
theorem feed (hx : (Ybox s).Con x 0) (hf : Wane (Wave.Acc ι) (s-1) B.I f) :
    Wane (Y ι) s B.I (B.feed x f) := by
  refine ⟨?_, fun t ht => ?_⟩
  · evt [hx.ev, hf.cont] with hx hf; exact B.feed_cont hs (box_has.mp hx) hf
  have hg := ((B.N_lin 0 hs s).null hx).wane (I := B.I) isCompact_Icc
  exact (((vel_lin _ _).null (hf.null t ht)).sub (hg.null t ht)).congr
    (Ev.all rfl) (sub_self _)

/-- If initial data and forces go to zero, so does the propagated solution.
It's important we can vary the equation, just assuming uniform evolution bounds. -/
theorem roll (hx : (Ybox s).Con x 0) (hf : Wane (Wave.Acc ι) (s-1) B.I f)
    {t : ℋ ℝ} (ht : Ev (t ∈ B.I)) :
    (Ybox s).Con (B.roll b x f t) 0 := by
  obtain ⟨c, hc, he⟩ := (feed hs hx hf).mass B.pos.le
  obtain ⟨C, hC⟩ := h.bd s
  have hx := (Room.box_con_zero _).mp hx
  have hn := (hx.2.add hc).const_mul C
  rw [add_zero, mul_zero] at hn
  have hb : Ev ((Y ι).Bd s (B.start b x f t) (C*((Y ι).norm s x+c))) := by
    evt [he, hC, hx.1, h.ready, ht] with he hC hx h ht
    have hsub := ordConnected_Icc.uIcc_subset B.i0 ht
    exact (h.evl s).bd_run B.i0 ht (fun _ hz => hC _ ht _ (hsub hz)) hx.bd (he.subset hsub)
  have hz : (Ybox s).Con (B.start b x f t) 0 :=
    (Room.box_con_zero _).mpr
      ⟨by evt [hb]; exact hb.has,
       squeeze_zero' (Eventually.of_forall fun _ => HScale.norm_nonneg ..)
         (by filter_upwards [hb] with _ hb; exact hb.norm_le) hn⟩
  exact (B.proj_lin _).null hz

theorem hit_wane (hf : Wane (Wave.Acc ι) (s-1) B.I f) :
    (Ybox s).Con (B.hit b f) 0 :=
  h.roll hs (Room.con_zero _) hf (Ev.all B.iL)

theorem hit (hf : (B.forcesAt s).Con f 0) :
    (Ybox s).Con (B.hit b f) 0 :=
  h.hit_wane hs (hf.wane isCompact_Icc)

/-- Convergence from convergence of initial pairs and waves. -/
theorem null (hu : Ev (B.Solves b s u f)) (hx : (Ybox s).Con (edge u) 0)
    (hf : (B.forcesAt s).Con f 0) :
    (traj B.L 0 s).Con (duo u) 0 := by
  refine con_cycle_Icc B.pos ?_ fun t ht => ?_
  · evt [hu, hf.ev] with hu hf; exact hu.lift hs hf
  refine ((Room.box_con_zero _).mp ((h.roll hs hx (hf.wane isCompact_Icc) ht).congr ?_ rfl)).2
  evt [hu, ht]; exact (hu.roll ht).symm

theorem null_plus {k : ℕ} (hu : Ev (B.Solves b s u f)) (hx : (Ybox s).Con (edge u) 0)
    (hr : 1 ≤ r) (hrs : r ≤ s - (2*k+3))
    (ha : (tones B.L k).Con (slice b) (slice a))
    (hf : (reel B.L k (s-1)).Con f 0) :
    (reel B.L (k+2) r).Con u 0 := by
  have ha' : B.Compatible (slice a) := (B.tones_lower (Nat.zero_le _)).has ha.has
  exact upgrade_con B.clear_zero (by evt [hu]; exact hu.toClear) hr hrs
    ((h.null hs hu hx (hf.lower (Nat.zero_le k) le_rfl)).congr (Ev.all rfl)
      (lin_duo ι B.L 0 s).zero.symm)
    ha (hf.congr (by evt [hu]; exact hu.wave.symm) ha'.wave.zero.symm)

end Steady

theorem Ready.hit_lin (h : B.Ready a) (hs : 1 ≤ s) :
    (B.forcesAt s).Lin (Ybox s) (B.hit a) :=
  Room.lin_of_null
    (fun _ _ hf hg => h.hit_add hs (hf.cont.mono (subset_univ _)) (hg.cont.mono (subset_univ _)))
    (fun _ hf => box_has.mpr (h.hit_has hs (hf.cont.mono (subset_univ _))))
    (fun _ hf => h.steady.hit hs hf)

/-! ### Solver -/

abbrev LiftOp (ι : Type) [Fintype ι] (s : ℝ) := (Y ι).Space s →L[ℂ] (Y ι).Space s

variable (B a s)
/-- The seam section respects reality. -/
def Lifts (j : LiftOp ι s) : Prop :=
  RightInverse j (B.seam a s) ∧ Function.Commute ((Y ι).reality s).conj j

/-- The basic splitting hypothesis at level s (`High` for bijectivity). -/
structure Split : Prop where
  ready : B.Ready a
  level : 10 ≤ s
  exists_lift : ∃ j, B.Lifts a s j

def lift : LiftOp ι s := Classical.epsilon (B.Lifts a s)

/-- Choose initial data to match the seam. -/
def init (f : Reel ι) : State ι :=
  (B.lift a s ((Ybox s).pack (B.hit a (B.cut f)))).val

/-- Periodic solver with a fixed choice of seam lift. Defined everywhere as usual;
the API uses `Split`. No compatibility between levels assumed. -/
def solve (f : Reel ι) : Reel ι :=
  Classical.epsilon fun u => B.Solves a s u (B.cut f) ∧ edge u = B.init a s f

/-- Above the critical band we'll have unique solvability. -/
structure High : Prop where
  ready : B.Ready a
  level : 10 ≤ s
  bij : Bijective (B.seam a s)

variable {B a s}

theorem High.split (h : B.High a s) : B.Split a s := by
  let e := ContinuousLinearEquiv.ofBijective (B.seam a s) (LinearMap.ker_eq_bot.mpr h.bij.1)
    (LinearMap.range_eq_top.mpr h.bij.2)
  refine ⟨h.ready, h.level, e.symm.toContinuousLinearMap, e.apply_symm_apply, fun x => h.bij.1 ?_⟩
  rw [← h.ready.valid.conj_A B.corr (by linarith only [h.level])]
  change ((Y ι).reality s).conj (e (e.symm x)) = e (e.symm _)
  rw [e.apply_symm_apply, e.apply_symm_apply]

namespace Split
variable (h : B.Split a s) {f g : Reel ι}
include h

theorem one : 1 ≤ s := by linarith only [h.level]

theorem lifts : B.Lifts a s (B.lift a s) := Classical.epsilon_spec h.exists_lift

theorem init_lin : (B.forcesAt s).Lin (Ybox s) (B.init a s) := by
  have h' := (B.cut_lin ..).trans (h.ready.hit_lin h.one)
  exact h'.trans (g := fun x => (B.lift a s ((Ybox s).pack x)).val)
    ⟨(B.lift a s).restrictScalars ℝ, fun _ => by beta_reduce; rw [Room.pack_val]; rfl⟩

section
variable (hf : (B.forcesAt s).Has f)
include hf

/-- The solver indeed produces periodic solutions at level s; for projected force,
it's a right inverse of `W`. -/
theorem spec :
    B.Solves a s (B.solve a s f) (B.cut f) ∧ edge (B.solve a s f) = B.init a s f := by
  apply Classical.epsilon_spec (p := fun u => B.Solves a s u _ ∧ edge u = _)
  have hc := (B.cut_lin ..).has hf
  have he := B.cut_cut hf
  have hy := (h.ready.hit_lin h.one).has hc
  let y := (Ybox s).pack (B.hit a (B.cut f))
  have hy' : ((Y ι).reality s).conj y = y := by
    apply (Ybox s).inj
    change (Y ι).bar ((Ybox s).val y) = _
    unfold y
    rw [hy.val]
    exact h.ready.hit_bar h.one hc he
  refine h.ready.realize h.level hc he (B.lift a s y) ?_ ?_
  · change (((Y ι).reality s).conj (B.lift a s y)).val = _
    rw [h.lifts.2 y, hy']
  · rw [h.lifts.1 y]
    exact hy.val

theorem solves : B.Solves a s (B.solve a s f) (B.cut f) := (h.spec hf).1
theorem initial : edge (B.solve a s f) = B.init a s f := (h.spec hf).2

theorem add (hg : (B.forcesAt s).Has g) :
    B.solve a s (f+g) = B.solve a s f + B.solve a s g := by
  have hu := h.solves hf
  have hv := h.solves hg
  apply (h.solves (hf.add hg)).ext ((hu.add hv).rhs ((B.cut_lin ..).map_add hf hg).symm)
  rw [B.edge_lin.map_add hu.has hv.has, h.initial hf, h.initial hg, h.initial (hf.add hg),
    h.init_lin.map_add hf hg]

end

/-- The periodic solver at level s is continuous linear on these scales:
gain two time derivatives (and lose some spatial regularity). -/
theorem lin {k : ℕ} (ha : (tones B.L k).Has (slice a))
    (hr : 1 ≤ r) (hrs : r ≤ s - (2*k+3)) :
    (reel B.L k (s-1)).Lin (reel B.L (k+2) r) (B.solve a s) := by
  have l := (Wave.Acc ι).cycle_lower B.L (Nat.zero_le k) (le_refl (s-1))
  refine Room.lin_of_null (fun _ _ hf hg => h.add (l.has hf) (l.has hg))
    (fun _ hf => ?_) (fun _ hf => ?_)
  · exact (h.solves (l.has hf)).upgrade hr hrs ha ((B.cut_lin ..).has hf)
  · have hf' := l.null hf
    exact h.ready.steady.null_plus h.one (by evt [hf'.ev] with hf; exact h.solves hf)
      ((h.init_lin.null hf').congr (by evt [hf'.ev] with hf; exact (h.initial hf).symm) rfl)
      hr hrs ha.const ((B.cut_lin ..).null hf)

theorem base_lin : (B.forcesAt s).Lin B.base (B.solve a s) :=
  h.lin h.ready.comp (by norm_num) (by push_cast; linarith only [h.level])

end Split

/-! ### High-level continuity -/

namespace High

variable [DecidableEq ι] (h : B.High a s)
include h

variable (hd : B.Decay a s) (hc : JetsCv 100 univ b a)
include hd hc

variable {u f : ℋ (Reel ι)}

/-- Now we only know the **force** goes to zero, with a solution at each stage
of trace regularity s. Use uniform bounds for the inverse to show the trace goes
to zero as well, then apply `Steady.null`. -/
theorem null (hu : Ev (B.Solves b s u f)) (hf : (B.forcesAt s).Con f 0) :
    (traj B.L 0 s).Con (duo u) 0 := by
  have hs := h.split.one
  have hb : Ev (B.Ready b) := by evt [hu]; exact hu.ready
  have he := steady_of_jets h.ready hb hc
  refine he.null hs hu ?_ hf
  refine ⟨Room.has_zero _, by evt [hu]; exact hu.trace, ?_⟩
  rw [Room.pack_zero]
  have hev : Ev (B.Valid b) := by evt [hb]; exact hb.valid
  obtain ⟨C, _, hC⟩ := h.ready.valid.high_uniform B.corr hs hev hc hd h.bij
  have hg := ((Room.box_con_zero _).mp (he.hit hs hf)).2.const_mul C
  rw [mul_zero] at hg
  have hz : Ev (‖head s u‖ ≤ C * (Y ι).norm s (B.hit b f)) := by
    evt [hC, hu, hf.ev] with hC hu hf
    rw [← hu.seam hs hf]
    exact hC.2 _
  exact squeeze_zero_norm' hz hg

variable (ha : (tones B.L 0).Con (slice b) (slice a))
include ha

omit [DecidableEq ι] hd hc h in
private theorem test {v} (hv : B.base.Has v)
    (hc : (reel B.L 1 (s+1)).Has v) (hf : (B.forcesAt s).Has (B.W a v)) :
    (B.forcesAt s).Con (B.W b v) (B.W a v) := by
  apply Room.Con.of_sub _ hf
  have hz := ((B.osc_lin ..).left hc).null
    ((ha.has.const.sub ha).congr (Ev.all rfl) (sub_self _))
  refine ((B.cut_lin ..).null (hz.lower le_rfl (by linarith only : s-1 ≤ s+1-2))).congr ?_ rfl
  evt [ha.ev] with hb
  exact (Compatible.wave_delta hb ha.has hv).symm

/-- Persistence in a slightly lower norm. If we have solutions at level r
(with convergence of the forces), then using the high seam hypotheses at
slightly lower s, we get convergence of the solutions there. -/
theorem con {v g} (hs : s+2 ≤ r) (hv : B.Solves a r v g)
    (hu : Ev (B.Solves b r u f)) (hf : (B.forcesAt r).Con f g) :
    (traj B.L 0 s).Con (duo u) (duo v) := by
  obtain rfl : B.W a v = g := hv.wave
  have le : s ≤ r := by linarith only [hs]
  have hp := hv.lift (h.split.one.trans le) hf.has
  have hvc := (B.climb_zero hv.has (Ev.all hv.has) hp.const).has.lower le_rfl
    (by linarith only [hs] : s+1 ≤ r-1)
  have hf : (B.forcesAt s).Con f (B.W a v) :=
    hf.lower le_rfl (by linarith only [hs])
  have hz := h.null hd hc (u := u-v)
    (by evt [hu]; exact (hu.sub ⟨hv.toTrace, rfl, hu.ready⟩).lower le)
    ((hf.sub (test ha hv.has hvc hf.has)).congr (Ev.all rfl) (sub_self _))
  exact .of_sub (hz.congr
    (by evt [hu]; exact (lin_duo ..).map_sub hu.has hv.has) rfl) (hp.lower le_rfl le)

end Band.High
end

/-!
## Approximation by packets

[V] G2. Manufacture packets by removing a high-regularity correction
from prescribed rough cusp signals; given the adjoint hypotheses and
good truncations prove a strong approximation result.
-/

open Wave Torus HScale Set Filter Function
open scoped Topology

/-- Real version of complex density. -/
theorem mem_closure_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : Reality E) (S : Submodule ℝ E) (h : ∀ x ∈ S, R.conj x = x)
    {x} (hr : R.conj x = x)
    (hx : x ∈ (Submodule.span ℂ (S : Set E)).topologicalClosure) :
    x ∈ S.topologicalClosure := by
  -- Apply twice-real-part to approximants.
  have hs : MapsTo (fun y => y + R.conj y) (Submodule.span ℂ (S : Set E)) S := by
    intro y hy
    change y + R.conj y ∈ S
    obtain ⟨f, t, ht, _, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hy
    rw [map_sum, ← Finset.sum_add_distrib]
    refine S.sum_mem fun i hi => ?_
    rw [map_smulₛₗ, h i (ht hi), ← add_smul, Complex.add_conj]
    simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_mul] using S.smul_mem (2*(f i).re) (ht hi)
  have hm : x + R.conj x ∈ S.topologicalClosure :=
    hs.closure (continuous_id.add R.conj.continuous) hx
  rw [hr, ← two_smul ℝ x] at hm
  exact (S.topologicalClosure.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp hm

variable {P E : Type} [AddCommGroup P] [Module ℝ P]
  [AddCommGroup E] [Module ℝ E]

/-- Linear dependence on a parameter: think of the map as a (block) column. -/
abbrev Column (f : P → E) := IsLinearMap ℝ f

abbrev Column.lm {f : P → E} (h : Column f) := IsLinearMap.mk' f h

theorem Column.post {F : Type} [AddCommGroup F] [Module ℝ F]
    {X : Room E} {Y : Room F} {f : P → E} {g : E → F}
    (h : Column f) (hf : ∀ p, X.Has (f p)) (hg : X.Lin Y g) :
    Column (fun p => g (f p)) :=
  ⟨fun p q => by rw [h.map_add, hg.map_add (hf p) (hf q)],
    fun c p => by rw [h.map_smul, hg.map_smul (hf p)]⟩

theorem Column.pack {X : Room E} {f : P → E} (h : Column f) (hf : ∀ p, X.Has (f p)) :
    Column (fun p => X.pack (f p)) :=
  ⟨fun p q => by rw [h.map_add, (hf p).pack_add (hf q)],
    fun c p => by rw [h.map_smul, (hf p).pack_smul]⟩

theorem Column.sub {f g : P → E} (h : Column f) (k : Column g) :
    Column (fun p => f p - g p) :=
  (h.lm-k.lm).isLinear

namespace Band

variable {ι : Type} [Fintype ι]
variable (B : Band ι) (a : LinearEq ι) (s : ℝ)

/-- A family of packets. -/
structure Packets (K : P → Reel ι) : Prop where
  toColumn : Column K
  solves p : B.Solves a s (K p) 0

/-- Heads span the homogeneous (real) seam kernel densely. -/
structure Rich (K : P → Reel ι) : Prop extends B.Packets a s K where
  dense (x) : ((Y ι).reality s).conj x = x → B.seam a s x = 0 →
    x ∈ closure (range fun p => head s (K p))

/-- A cusp packet ingredient. Only the wave is high. -/
structure Seed (u : Reel ι) : Prop extends B.Clear u where
  high : (B.forcesAt s).Has (B.W a u)

/-- Render a homogeneous solution from the seed, by subtracting a
more regular solution with the same wave. -/
def packet (u : Reel ι) : Reel ι := u - B.solve a s (B.W a u)

variable {B a s} {r : ℝ} {u v : Reel ι} {K : P → Reel ι}

theorem Packets.head_column (h : B.Packets a s K) :
    Column (fun p => head s (K p)) :=
  (h.toColumn.post (fun p => (h.solves p).has) B.edge_lin).pack (fun p => (h.solves p).trace)

namespace Split

variable (h : B.Split a s) (hu : B.Seed a s u)
include h hu

theorem denoise : B.Solves a s (B.solve a s (B.W a u)) (B.W a u) :=
  (h.solves hu.high).rhs (h.ready.comp.cut_wave hu.has)

theorem packet_solves (hrs : r ≤ s) (ht : B.Trace r u) :
    B.Solves a r (B.packet a s u) 0 :=
  (Solves.sub ⟨ht, rfl, h.ready⟩ ((h.denoise hu).lower hrs)).rhs (sub_self _)

omit hu in
theorem packets {S : P → Reel ι} (hrs : r ≤ s)
    (hl : Column S) (hS : ∀ p, B.Seed a s (S p)) (ht : ∀ p, B.Trace r (S p)) :
    B.Packets a r (fun p => B.packet a s (S p)) :=
  ⟨hl.sub ((hl.post (fun p => (hS p).has) h.ready.comp.wave).post
    (fun p => (hS p).high) h.base_lin),
   fun p => h.packet_solves (hS p) hrs (ht p)⟩

end Split

/-! ### Density by truncation -/

variable (B a) in
/-- A good truncation of a cusp signal. Smooth enough at level s; converges
at level r. The jump is the chosen flux test, exactly on the physical domain. -/
def Trunc (r s : ℝ) (u : Reel ι) (J : ℕ → (Y ι).Space s) : Prop :=
  ∃ (y : ℕ → ℝ → State ι) (f : ℕ → Reel ι), ∀ n : ℋ ℕ, Follows n atTop →
    Ev (B.Plays a (y n) (f n) ∧ (Ybox s).Has (y n 0) ∧
        y n 0 - y n B.L = B.proj (J n).val) ∧
      (Ybox r).Con (y n 0) (edge u) ∧
      Wane (Wave.Acc ι) (s-1) B.I (f n - B.W a u)

private theorem of_con {x : ℋ ((Y ι).Space s)} {y : (Y ι).Space s}
    {w : ℋ (State ι)} {z}
    (h : (Ybox s).Con w z) (e : Ev (x.val = w)) (e' : y.val = z) : Cv x y := by
  have hh := (h.congr (by evt [e]; exact e.symm) e'.symm).cv
  change Cv ((Ybox s).pack ((Ybox s).val x)) ((Ybox s).pack ((Ybox s).val y)) at hh
  rw [Room.pack_val] at hh
  exact hh.congr_ev (Ev.all (Room.pack_val ..))

variable {top : ℝ}

/-- Upgrade the truncation property from seeds to packets, in precisely the seam
form `Drum.Valid.density` needs: at level s we can realize the projected flux test J as
a seam image up to small error, by approximate preimages approaching the (merely r-level)
head of the packet in level r.

Indeed, from each initial state of the truncations subtract the head of v, the regular
solution for the wave of u. By `Ready.seam_jump` (including zero-jump case), applying
the seam operator to these differences gives the jump plus the hit of the difference
of forces, which tends to zero in level s since the forcing difference wanes. -/
private theorem Split.approx (h : B.Split a top) (hs : 1 ≤ s)
    (hst : s ≤ top) (hrs : r ≤ s)
    (hu : B.Seed a top u) (ht : B.Trace r u)
    {J} (hj : B.Trunc a r s u J) :
    ∃ x : ℕ → (Y ι).Space s,
      Tendsto (fun n => (Y ι).incl hrs (x n)) atTop (𝓝 (head r (B.packet a top u))) ∧
      Tendsto (fun n => B.seam a s (x n) - B.P ι s (J n)) atTop (𝓝 0) := by
  obtain ⟨y, f, hj⟩ := hj
  let v := B.solve a top (B.W a u)
  have hv : B.Solves a s v (B.W a u) := (h.denoise hu).lower hst
  have hc : (B.forcesAt s).Has (B.W a u) := hu.high.lower le_rfl (by linarith only [hst])
  have hvseam := hv.seam hs hc
  let z n : (Y ι).Space s := (Ybox s).pack (y n 0)
  have ez n (hy : (Ybox s).Has (y n 0)) : (z n).val = y n 0 := hy.val
  refine ⟨fun n => z n - head s v, tendsto_of_follows (fun n hn => ?_),
    tendsto_of_follows (fun n hn => ?_)⟩
  · obtain ⟨he, hy, _⟩ := hj n hn
    refine of_con (hy.sub (hv.lower hrs).trace.const) ?_ ?_
    · evt [he]; rw [incl_val, Space.val_sub, ez _ he.2.1, hv.head_val]
    · rw [(h.packet_solves hu (hrs.trans hst) ht).head_val]
      exact B.edge_lin.map_sub hu.has hv.has
  · obtain ⟨he, _, hf⟩ := hj n hn
    refine of_con (h.ready.steady.hit_wane hs hf) ?_ rfl
    evt [he, hf.cont] with he hf
    have hc := hc.cont.mono (subset_univ B.I)
    have hf' : (Wave.Acc ι).ContOn (s-1) (f n) B.I :=
      (hf.add hc).congr (fun _ _ => (sub_add_cancel ..).symm)
    rw [map_sub, Space.val_sub, Space.val_sub, Drum.Valid.P_val B.cover,
      h.ready.seam_jump hs hf' he.1 _ (ez _ he.2.1), hvseam, he.2.2,
      h.ready.hit_sub hs hf' hc]
    abel

/-- Rough packet density at level r below the critical band. Assume we have:
* seam splitting at top (where we subtract to make packets from seeds);
* seam bijectivity at s (just high enough to apply adjoint regularity);
* suitable truncations for the seeds;
* the adjoint regularity implication for their flux tests.

Then apply `Drum.Valid.density` (duality) with the approximate preimages just
constructed, and convert the result back to the reals. -/
theorem Split.rich (h : B.Split a top) (hi : B.High a s)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hst : s ≤ top)
    {S : P → Reel ι} (hl : Column S)
    (hS : ∀ p, B.Seed a top (S p)) (ht : ∀ p, B.Trace r (S p))
    {J} (hj : ∀ p, B.Trunc a r s (S p) (J p)) (hf : B.FluxReg a hrs J) :
    B.Rich a r (fun p => B.packet a top (S p)) := by
  have hp := h.packets (hrs.trans hst) hl hS ht
  refine ⟨hp, fun x hx h0 => mem_closure_real ((Y ι).reality r)
    hp.head_column.lm.range ?_ hx ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hp.solves p).head_real
  refine h.ready.valid.density B.corr hr hrs hi.bij J hf
    (fun p => head r (B.packet a top (S p))) (fun p => ?_)
    (fun p => h.approx hi.split.one hst hrs (hS p) (ht p) (hj p)) h0
  apply Space.ext
  rw [Drum.Valid.P_val B.cover, (hp.solves p).head_val]
  exact (B.pr_proj_bar (box_has.mp (hp.solves p).trace) ((hp.solves p).toClear.duo 0)).1

/-! ### Strong approximation -/

variable (B a s) in
def BoundLift (C : ℝ) : Prop :=
  ∃ j, ‖j‖ ≤ C ∧ B.Lifts a s j

/-- Choose the packet so that the new seam has small norm. -/
theorem Rich.adjust (h : B.Rich a s K) (ha : B.Ready a) (hs : 1 ≤ s)
    {C} (hc : B.BoundLift a s C)
    (hu : B.Trace s u) {ε : ℝ} (he : 0 < ε) :
    ∃ p, ‖head s (u + K p)‖ ≤ C * ‖B.seam a s (head s u)‖ + ε := by
  obtain ⟨j, hj, hri, hreal⟩ := hc
  let w := j (B.seam a s (head s u))
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (h.dense (w - head s u)
    (by
      unfold w
      rw [map_sub, hreal _, ha.valid.conj_A B.corr hs, hu.head_real])
    (by unfold w; rw [map_sub, hri _, sub_self])) ε he
  refine ⟨p, ?_⟩
  rw [← dist_zero_left]
  refine (dist_triangle 0 w _).trans (add_le_add ?_ ?_)
  · rw [dist_zero_left]; exact (j.le_opNorm _).trans (mul_le_mul_of_nonneg_right hj (by positivity))
  rw [hu.head_add (h.solves p).toTrace]
  simpa [dist_eq_norm, sub_add_eq_sub_sub] using hp.le

/-- Uniform rough solvability with richness. -/
structure Full (B : Band ι) (b : ℋ (LinearEq ι)) (s : ℝ) (K : ℋ (P → Reel ι)) : Prop where
  steady : B.Steady b
  level : 10 ≤ s
  rich : Ev (B.Rich b s K)
  lifts : ∃ C, Ev (B.BoundLift b s C)

namespace Full

variable {b : ℋ (LinearEq ι)} {packets : ℋ (P → Reel ι)}

variable (h : B.Full b s packets) {w f : ℋ (Reel ι)} (hw : Ev (B.Solves b s w f))
include h hw

/-- Correct a solution by adding a packet so that the corrected seam data
go to zero. Here C comes from the uniform lifting bound. -/
theorem adjust (hf : (B.forcesAt s).Con f 0) :
    ∃ p : ℋ P, (Ybox s).Con (edge (w + packets p)) 0 := by
  have hs : 1 ≤ s := by linarith only [h.level]
  obtain ⟨C, hc⟩ := h.lifts
  obtain ⟨ε, hε, hpos⟩ := exists_follows
    (show ∃ᶠ z in 𝓝 (0:ℝ), 0 < z from frequently_gt_nhds 0)
  have he : Ev (∃ p, ‖head s (w + packets p)‖ ≤
      C * (Y ι).norm s (B.hit b f) + ε) := by
    evt [h.rich, hc, hpos, hw, hf.ev] with hp hc hpos hw hf
    rw [← hw.seam hs hf]
    exact hp.adjust hw.ready hs hc hw.toTrace hpos
  obtain ⟨p, hp⟩ := Ev.exists_iff.mp he
  have hc := (((Room.box_con_zero _).mp (h.steady.hit hs hf)).2.const_mul C).add hε
  rw [mul_zero, add_zero] at hc
  refine ⟨p, Room.has_zero _, ?_, ?_⟩
  · evt [hw, h.rich] with hw h; exact (hw.add (h.solves p)).trace
  · rw [Room.pack_zero]
    exact squeeze_zero_norm' hp hc

/-- **Strong approximation**. Given a wave tending to zero and trace regularity,
one can add packets to the solution to make it tend to zero as well (with time
derivatives gained). No bound required on packet parameters. -/
theorem clean {k : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s - (2*k+3))
    (ha : (tones B.L k).Con (slice b) (slice a))
    (hf : (reel B.L k (s-1)).Con f 0) :
    ∃ p : ℋ P, (reel B.L (k+2) r).Con (w + packets p) 0 := by
  obtain ⟨p, hp⟩ := h.adjust hw (hf.lower (Nat.zero_le _) le_rfl)
  refine ⟨p, h.steady.null_plus (by linarith only [h.level]) ?_ hp hr hrs ha hf⟩
  evt [hw, h.rich] with hw h
  exact (hw.add (h.solves p)).rhs (add_zero _)

end Band.Full

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
