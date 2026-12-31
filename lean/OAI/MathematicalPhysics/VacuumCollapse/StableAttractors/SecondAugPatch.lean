module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Tangency
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourcePoseStamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveClip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFldParam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatCompact

/-!
# Global environment data for paralinearization

Build the engine for a given game and tune.

* Compute the finite feedback readings (knobs) on a fixed patch.
* Prepare environment fields: settings data (using these readings)
  and chart derivatives.
* Clip principal and lower order terms to a global symbol acting on
  the rendered unknown + environment.
* Put fields on torus. Pay attention to separate parameter and time
  regularity budgets.
* Exact physical interpretation.

`Link` will apply the paralinearization estimates to turn the
equation into the para-wave evolution + regular source terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
noncomputable section

/-! ## Tracking two budgets

Fluid: joint parameter/time through d, plus through d parameters of each
of the first j time derivatives. -/

public section

open Filter Topology Scale

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Scale} {x : ℋ E} {t : ℋ ℝ}

theorem Scale.PolyAt.derive_right
    {f : ℋ (E × ℝ → F)} {m n : ℕ∞}
    (h : K.PolyAt n f (x, t)) (hle : m+1 ≤ n) :
    K.PolyAt m (fun z => deriv (fun r => f (z.1, r)) z.2) (x, t) :=
  (h.pd_right () hle).congr fun _ _ => Ev.all (pd_real _ _)

namespace Aug

structure Fluid (K : Scale) (d j : ℕ) (u : ℋ (E → ℝ → F)) (x : ℋ E) (t : ℋ ℝ) : Prop where
  both : K.PolyAt d (Function.uncurry u) (x, t)
  time : TimeAt K d j u x t

namespace Fluid

variable {d j : ℕ} {u : ℋ (E → ℝ → F)} {v : ℋ (E → ℝ → G)}

theorem prodMk (hu : Fluid K d j u x t) (hv : Fluid K d j v x t) :
    Fluid K d j (fun y r => (u y r, v y r)) x t :=
  ⟨hu.both.prodMk hv.both, hu.time.prodMk hv.time⟩

theorem val (hu : Fluid K d j u x t) : K.Modt (u x t) :=
  hu.both.val

theorem lower {d' j' : ℕ} (hu : Fluid K d j u x t) (hd : d' ≤ d) (hj : j' ≤ j) :
    Fluid K d' j' u x t :=
  ⟨hu.both.lower (Nat.cast_le.mpr hd), hu.time.lower hd hj⟩

theorem const {u : ℋ (E → F)} (hu : K.PolyAt d u x) :
    Fluid K d j (fun y _ => u y) x t :=
  ⟨hu.via_fst, .const hu⟩

theorem clock (ht : K.Modt t) : Fluid K d j (fun _ t => t) x t :=
  ⟨(PolyAt.id ht).via_snd (f := fun t => t), .clock ht⟩

theorem post {f : ℋ (F → G)} (hu : Fluid K d j u x t)
    (hf : K.PolyAt (d+j : ℕ) f (u x t)) (hd : 1 ≤ d) :
    Fluid K d j (fun y r => f (u y r)) x t :=
  ⟨hu.both.thenPost (hf.lower (by simp)) (by exact_mod_cast hd), hu.time.post hf hd⟩

theorem congr {v : ℋ (E → ℝ → F)} (hu : Fluid K d j u x t)
    (e : ∀ y : ℋ E, K.Negl (y-x) → ∀ r : ℋ ℝ, K.Negl (r-t) → Ev (u y r = v y r)) :
    Fluid K d j v x t :=
  ⟨hu.both.congr fun _ h => e _ h.fst _ h.snd, hu.time.congr fun y hy =>
    monad_nhds (p := fun r => u y r = v y r) (e y hy)⟩

theorem dt (hu : Fluid K d j u x t) {d' j' : ℕ}
    (hd : d'+1 ≤ d) (hj : j'+1 ≤ j) :
    Fluid K d' j' (fun y => deriv (u y)) x t :=
  ⟨hu.both.derive_right (by exact_mod_cast hd),
    (hu.time.dt hj).lower (by omega) le_rfl⟩

theorem pre {u : ℋ (F → ℝ → G)} {f : ℋ (E → F)}
    (hu : Fluid K d j u (f x) t) (hf : K.PolyAt d f x)
    (ht : K.Modt t) (hd : 1 ≤ d) :
    Fluid K d j (fun y => u (f y)) x t :=
  ⟨((Fluid.const hf).prodMk (Fluid.clock ht) (j := j)).both.thenPost hu.both
      (by exact_mod_cast hd),
    hu.time.pre hf hd⟩

theorem fixL (hu : Fluid K d j u x t) (B : F →L[ℝ] G) (hd : 1 ≤ d) :
    Fluid K d j (fun y t => B (u y t)) x t :=
  hu.post ((PolyAt.id hu.val).fixL B) hd

end Fluid

/-! ## Torus fields

Joint spatial/parameter smoothness ⇒ after cutoff and periodization
we can bundle to a map into the torus Sobolev space. -/

open Torus Set

variable {f : ℋ (E → X 3 → F)} {n : ℕ∞}

/-- A joint poly bound for all limited spatial arguments. -/
@[expose] def Within (K : Scale) (n : ℕ∞) (f : ℋ (E → X 3 → F)) (x : ℋ E) : Prop :=
  ∀ y : ℋ (X 3), ∀ z, Cv y z → K.PolyAt n (Function.uncurry f) (x, y)

private theorem shift_right {g : ℋ (E × X 3 → F)} {y s : ℋ (X 3)}
    (h : K.PolyAt n g (x, y+s)) :
    K.PolyAt n (fun u => g (u.1, u.2+s)) (x, y) :=
  h.precompose (w := (x, y)) (g := fun u => (u.1, u.2+s)) (PolyAt.increment.congr fun _ _ =>
    Ev.all (Prod.ext rfl (add_sub_add_right_eq_sub ..).symm))

theorem Within.painted (h : Within K n f x) :
    Within K n (fun u => paint (f u)) x := by
  intro y z hy
  obtain ⟨s, hs⟩ := roll_local_finset (E := F) (isBounded_cube 3)
    (t := Metric.ball z 1) Metric.isBounded_ball
  let g : ℋ (E × X 3 → F) := fun u => dye u.2 • f u.1 u.2
  have hk (k : Z 3) :
      K.PolyAt n (fun u => g (u.1, u.2 + step k)) (x, y) := by
    have he : Cv (y+step k) (z+step k) :=
      hy.post (continuous_id.add continuous_const).continuousAt
    have hp : K.PolyAt n g (x, y+step k) :=
      ((PolyAt.of_cv (CAt.lower dye_reg.contDiffAt le_top) he).via_snd (x := (x, y+step k))).smul
        (h _ _ he)
    exact shift_right hp
  refine (PolyAt.sum s (fun k _ => hk k)).congr ?_
  intro v hv
  have hy' := cv_transfer hy hv.snd
  exact (hy'.ev (Metric.ball_mem_nhds _ one_pos)).mono fun he => (hs (support_dye (f v.1)) _ he).symm

theorem Within.everywhere (h : Within K n f x) (hp : Ev (∀ u, Per (f u))) (y : ℋ (X 3)) :
    K.PolyAt n (Function.uncurry f) (x, y) := by
  let k : ℋ (Z 3) := (existsUnique_cube y).exists.choose
  obtain ⟨z, _, hz⟩ := exists_cv_mem (x := y+step k) (isBounded_cube 3).isCompact_closure
    (Ev.all (subset_closure (existsUnique_cube y).exists.choose_spec))
  exact (shift_right (h _ _ hz)).congr fun u _ => hp.mono fun hp => hp u.1 u.2 k

variable [FiniteDimensional ℝ F] {l : ℕ} {s : ℝ}

theorem Within.has (h : Within K n f x) (hs : s ≤ l) (hn : l ≤ n)
    {u : ℋ E} (hu : K.Negl (u-x)) :
    Ev (Has s (paint (f u))) := by
  have hc : Ev (∀ y, CAt l (Function.uncurry (fun v => paint (f v))) (u, y)) :=
    Ev.forall_dep.mpr fun y =>
      ((h.painted.everywhere (Ev.all fun _ => per_paint _) y).transfer
        (y := (u, y)) (hu.prodMk .refl)).reg l hn
  exact hc.mono fun hc => Fld.has_slice hs hc (per_paint (f u))

open Ode.Polynomial

-- Apply symbol bundling estimates on lines in parameter space.

theorem Within.bundle (h : Within K n f x) (hx : K.Modt x)
    (hs : s ≤ l) (hd : 2 ≤ s)
    {m : ℕ∞} (hn : m+1+l ≤ n) :
    K.PolyAt m (fun u => Fld.bundle s (paint (f u))) x := by
  have ds : (3:ℕ)/(2:ℝ) < s := lt_of_lt_of_le (by norm_num) hd
  have dl := ds.trans_le hs
  have : CompleteSpace (Fld 3 s F) := Fld.complete ds
  apply Tune.Thread.test hx
  intro u hu
  apply poly_of_boost
  intro a ha L hL
  let g : ℋ (ℝ → X 3 → F) := fun b => f (u b)
  have hg : Within K (m+1+l) g a := fun _ _ hy =>
    (hu.move ha).joint ((h _ _ hy).lower hn)
  let r : ℋ (ℝ → X 3 → F) := fun b => paint (g b)
  apply Fld.sym_bundle (f := Function.uncurry r) dl hs

  · intro y
    have w := poly_sym hL (hg.painted.everywhere (Ev.all fun _ => per_paint _) y)
    simp_rw [show (Sum.elim (fun _ => 1) 1 : Unit ⊕ Fin 3 → ℝ) = fun _ => 1 by ext (_ | _) <;> rfl]
    exact w
  · exact Ev.all (Eventually.of_forall fun b => per_paint (g b))

end Aug

end

/-! ## Instantaneous chart data

Only two pose derivatives are needed at an instant, even for arbitrarily
high spatial derivatives of the chart Hessian. We also arrange smooth
dependence on those data and space, by modeling on a quadratic.
-/

namespace Aug

open Scale Filter Topology Set Wave
open Source (Config TimedStamp)

variable {c : Config}

/-- Time + pose two-jet. -/
def Play.stamp (p : Play c) (t : ℝ) := TimedStamp.of p.pose t

theorem Play.mark {p : Play c} {x : X 4}
    (hr : CAt 2 p.pose (x 0)) (hv : (p.pose (x 0)).Valid) :
    (p.stamp (x 0)).mark (X.tail x) = (p.phi x, invChange p.phi x) :=
  TimedStamp.mark_of hr hv

theorem Play.Chime.stamp_eq {s : Stage} {p q : Play c} {a t : ℝ} {j : ℕ}
    (h : Chime s (Icc a (a+s.L)) p q) (hp : Clear s a j p) (hq : Clear s a j q)
    (hj : 2 ≤ j) (ht : t ∈ Icc a (a+s.L)) :
    p.stamp t = q.stamp t := by
  have e : JEq t j p.pose q.pose :=
    (h.slots_jet hp hq ht).post contDiffAt_id.fst.fst
  exact (e.lower (by exact_mod_cast hj)).timedStamp

variable {K : Scale} {p : ℋ (Play c)} {g : Game c} {a t : ℋ ℝ}

/-! ## Regularized settings data

Base data need only be smooth along the tube; extend with sufficient
regularity to use even away from the physical slab.
-/

theorem Play.Chime.knobs {s : Stage} {p q : Play c} {a : ℝ} {j : ℕ} (ha : a = 0)
    (hs : s.par.Studio 0 s.L s.par.patch)
    (h : Chime s (Icc a (a+s.L)) p q) (hp : Clear s a j p) (hq : Clear s a j q)
    (hg : p.Settings) (hj : 1 ≤ j) : s.par.knobs p.g = s.par.knobs q.g := by
  have hh : s.par.patch ⊆ p.lab (Icc a (a+s.L)) := by
    rw [ha, zero_add, ← h.left]
    exact fun x hx => interior_subset (hg.patch_subset hx).1
  refine hs.knobs_congr (h.metric.mono hh) (fun x hx => ?_)
  funext i
  exact (h.g_jet hp hq (hh hx)).jets [i] (by simpa using hj)

namespace Game

variable {x : ℋ (X 4)}

abbrev Knobs (g : Game c) := X g.s.par.knobCount

/-- Read knobs for one slab. If frozen (`free` game), read on anchor. -/
def read (g : Game c) (p q : Play c) : g.Knobs :=
  g.s.par.knobs (if g.free then p.g else q.g)

-- Extension budget: space + parameters + time.

def bedReg (c : Config) := high c + layers c + depth c

def Prepped (g : Game c) (G : X 4 → ER.Data ℝ) : Prop :=
  ContDiff ℝ (bedReg c) G ∧ ∀ x ∈ Cyl.tube 1, g.s.par.base.data =ᶠ[𝓝 x] G

def bed (g : Game c) : X 4 → ER.Data ℝ :=
  Classical.epsilon g.Prepped

theorem Valid.prepped (h : g.Valid K p a) : g.Prepped g.bed := by
  have hf : COn (bedReg c) g.s.par.base.data (Cyl.tube 1) :=
    fun _ hx => (ER.Ports.base_data (k := ⊤) (by simpa using h.studio.reg) hx).lower le_top
  exact Classical.epsilon_spec (p := g.Prepped) (hf.extend_closed_nat (Cyl.tube_closed 1))

/-- Data prepared using one-block knobs. -/
def data (g : Game c) (v : g.Knobs) (x : X 4) :=
  g.bed x + g.s.par.decoder 0 g.s.L x v

theorem Valid.poly_data (h : g.Valid K p a)
    {v : ℋ g.Knobs} (hv : K.Modt v) {y : X 4} (hy : Cv x y) :
    K.PolyAt (bedReg c) (Function.uncurry g.data) (v, x) := by
  have hb : CAt (bedReg c) g.bed y := by simpa [CAt] using h.prepped.1.contDiffAt (x := y)
  have hd := PolyAt.of_cv (K := K)
    (CAt.lower h.studio.decoder_smooth.contDiffAt (show (bedReg c : ℕ∞) ≤ ⊤ from le_top)) hy
  exact ((PolyAt.of_cv hb hy).via_snd (x := (v, x))).add
    ((hd.via_snd (x := (v, x))).clm_apply (PolyAt.id hv |>.via_fst (x := (v, x)) (f := fun w => w)))

/-- Frozen environment used for the true equation (also when testing
off-shell). -/
@[expose] public def ice (g : Game c) (p q : Play c) : ER.Frozen :=
  if g.free then p.frozen else q.frozen

/-- Correct settings data in the whole slab (and as germs). -/
theorem Valid.accurate (h : g.Valid K p a) :
    Ev (∀ q : Play c, q.toStage = g.s → ∀ x ∈ Cyl.slab (g.I a),
      g.data (g.read p q) =ᶠ[𝓝 x] (g.ice p q).data) := by
  have hc : Ev (g.free = false → a = 0) :=
    Ev.imp_iff.mpr fun he => h.origin (Ev.const_iff.mp he)
  evt [hc, h.stage, h.solved] with hc hp hsol
  intro q hq x hx
  have he := (h.prepped.2 x hx.1).symm
  unfold read ice
  cases e : g.free with
  | true =>
    have per := hsol.periodic.g
    rw [hp] at per
    filter_upwards [he] with y hy
    rw [data, hy, ite_eq_left rfl, ite_eq_left rfl, Play.frozen, hp, ← h.studio.decode_periodic per]
  | false =>
    have ht := hx.2
    rw [hc e] at ht
    filter_upwards [he, h.studio.decode 0 (x := x) (by simpa using ht)] with y hy hd
    have hs : ER.shift ((0:ℤ) * g.s.L) q.g = q.g := by
      funext z
      simp [ER.shift]
    rw [data, hy, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Play.frozen,
      hq, Stage.law, hd q.g, hs]

theorem Valid.data_one (h : g.Valid K p a) (v : g.Knobs) (y : X 4) :
    CAt 1 (g.data v) y := by
  have hc : Cv (y : ℋ (X 4)) y := tendsto_const_nhds
  simpa [CAt] using (h.poly_data (const_m v) hc).fix_left.reg 1 (by
    norm_cast; unfold bedReg high; omega)

/-! ## Channel readings and stamp on trials -/

namespace Riff

variable [c.Ready] {Z : ℋ g.Assignment} (h : g.Riff K p a Z)
    {u : ℋ g.Kit}
local notation "F" => g.trial p Z
local notation "o" => g.kit p a
include h

theorem patch_val (ha : Ev (a = 0)) (hu : K.Negl (u-o)) (hx : Ev (x ∈ g.s.par.patch)) :
    Ev (x 0 ∈ g.I a) ∧ (∃ y, Cv x y) ∧ Ev (Temporal ((F u).tensor x)) ∧
      K.Modt (temporalSize ((F u).tensor x)) := by
  have hh : Ev (∃ z ∈ g.s.slab (g.I a), (F u).phi z = x) := by
    evt [h.settings_trial ha hu, hx, ha] with hg hx ha
    unfold Game.I
    rw [ha, zero_add]
    exact show x ∈ (F u).lab _ from interior_subset (hg.patch_subset hx).1
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hh
  obtain ⟨hz, he⟩ := Ev.and_iff.mp hz
  obtain ⟨v, hv, hg⟩ := h.cv_G hu hz .refl
  have ht := hz.mono fun h => h.2

  have cv : Cv ((F u).g x) v :=
    hv.congr_ev (he.mono fun e => congrArg (F u).g e)
  refine ⟨?_, ?_, cv.ev (open_temporal.mem_nhds hg),
    Modt.of_cv ((cv.post ER.continuous_unpack.continuousAt).post hg.temporalSize_cont)⟩
  · evt [ht, he] with ht he
    rw [← he]
    exact ht
  obtain ⟨_, hw⟩ := h.studio.channels
  obtain ⟨_, _, hy⟩ := exists_cv_mem hw.patch_compact hx
  exact ⟨_, hy⟩

open Ode.Polynomial

theorem poly_knobs (ha : Ev (a = 0)) :
    K.PolyAt (layers c) (fun u => g.s.par.knobs (F u).g) o := by
  apply Aug.Tune.Thread.test h.modt_kit
  intro f hf
  apply poly_of_boost
  intro r hr L hL
  apply h.studio.knobs_sym (g := fun t => (F (f t)).g)
  intro x hx
  obtain ⟨ht, ⟨y, hy⟩, hg, hm⟩ := h.patch_val ha (hf.move hr).near hx
  exact ⟨poly_sym hL (((hf.move hr).joint (h.poly_g ht hy)).lower (by costs c [])), hg, boost hL hm⟩

-- In a shifted frozen game the patch may not be on the current slab!
-- Re-run a game on the canonical interval to get moderateness.

theorem modt_knobs : K.Modt (g.s.par.knobs p.g) := by
  have hv : g.Valid K p 0 :=
    { h.toValid with
      start := Ev.all ⟨le_rfl, h.valid.pos.le⟩
      origin := fun _ => Ev.all rfl }
  obtain ⟨F', hh⟩ := hv.tune
  refine (hh.poly_knobs (Ev.all rfl)).val.congr ?_
  evt [hh.self_chime, hh.settings, hh.self_clear, hh.clear .refl] with he hg hp hq
  exact (he.knobs rfl h.studio hp hq hg (by costs c [])).symm

theorem poly_read :
    K.PolyAt (layers c) (fun u => g.read p (F u)) o := by
  unfold read
  cases e : g.free
  · exact h.poly_knobs (h.origin e)
  · exact PolyAt.const h.modt_knobs

-- Feedback receivers off along the ray.

theorem ray_data (hu : K.Negl (u-o)) (ht : Ev (t ∈ g.I a)) {r : ℋ ℝ} (hr : K.Negl (r-t)) :
    Ev (∀ v, g.data v =ᶠ[𝓝 ((F u).ray r)] g.s.par.base.data) := by
  evt [h.ray_off hu ht hr, h.valid_pose ht hu hr] with ho hx
  intro v
  filter_upwards [ho, (h.prepped.2 _ (Play.ray_small hx)).symm] with y ho he
  obtain ⟨m, hm⟩ := h.valid.roll_time (y 0)
  rw [data, he, ← h.studio.decoder_periodic.int_mul m y,
    h.studio.decoder_off (by rw [zero_add, ← zsmul_eq_mul]; exact hm) (ho m)]
  simp

theorem read_match (hu : K.Negl (u-o)) :
    Ev (∀ q, g.Match p a u q → g.read p (F u) = g.read p q) := by
  unfold read
  cases e : g.free with
  | true => exact Ev.all fun _ _ => rfl
  | false =>
    have ha := h.origin e
    evt [h.settings_trial ha hu, h.chime hu, h.clear hu, ha] with hg he hp ha
    intro q hq
    exact (he q hq).knobs ha h.studio hp ((hq.clear h.valid).lower (by costs c [])) hg
      (by costs c [])

variable {r : ℋ ℝ}

theorem motion (ht : Ev (t ∈ g.I a)) :
    Fluid K (layers c) (depth c - 1) (fun u => (F u).stamp) o t := by
  have hp := h.poly_pose _ ht
  have hv := hp.derive_right (m := layers c + 1) (by costs c [])
  have hw := h.time_pose _ ht
  have hw' := hw.dt (k := depth c) le_rfl
  exact (Fluid.clock (h.time_modt ht)).prodMk
    ⟨(hp.lower (by costs c [])).prodMk
      ((hv.lower le_self_add).prodMk (hv.derive_right le_rfl)),
     (hw.lower le_rfl (by omega)).prodMk
      ((hw'.lower le_rfl (by omega)).prodMk (hw'.dt (by costs c [])))⟩

theorem cv_stamp (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u-o)) (hr : K.Negl (r-t)) :
    ∃ z, Cv ((F u).stamp r) z ∧ z.2.1.Valid := by
  obtain ⟨_, _, ht'⟩ := h.moment ht
  obtain ⟨_, hp, hv⟩ := h.pose_cv t
  obtain ⟨_, hd⟩ := h.pose_derivs ht'
  refine ⟨_, cv_transfer (Cv.congr_ev
    (ht'.prodMk_nhds (hp.prodMk_nhds hd)) ?_)
    ((h.motion ht).both.negl (y := (u, r)) (by costs c []) (hu.prodMk hr)), hv⟩
  evt [h.self_chime, h.self_clear, h.clear .refl, ht] with he hp hq ht
  exact he.stamp_eq hp hq (by costs c []) ht

end Game.Riff

/-! ## Engine and setup -/

public abbrev Env := ER.Data ℝ × Change
public abbrev Film := QSym ER.IdS Env

/-- The choices made behind the scenes of a block: anchor `p`, start time `a`,
tune (`Z`), frequency cutoff `b`; indexed by game and fixed clip `Q`.
The many subsequent definitions (`Engine.env`, etc.) can all use this context;
`e.F` is the trial family for this tune. -/
public structure Engine (g : Game c) (_Q : Film) where
  p : Play c
  a : ℝ
  Z : g.Assignment
  b : ℕ

namespace Engine
open scoped Sat.Tactic

variable {Q : Film} (e : Engine g Q)

public abbrev F := g.trial e.p e.Z
public abbrev center := g.kit e.p e.a
public abbrev I := g.I e.a
public abbrev D := g.s.slab e.I
public abbrev mode := Mode.para g.s.cover e.b

/-- The clip is true to the pulled symbol around trials near the slab,
with the appropriate change of coordinates and any settings data. -/
public def Clipped (K : Scale) (e : ℋ (Engine g Q)) : Prop :=
  ∀ u : ℋ g.Kit, K.Negl (u-e.center) → ∀ x y : ℋ (X 4),
    Ev (x ∈ e.D) → K.Negl (y-x) →
    Ev (∀ d, Q.Agrees ER.qsym.pull
      (d, ((e.F u).stamp (y 0)).mark (X.tail y) |>.2) ((e.F u).G y))

/-- Successful choice: prescription, clipping, and para estimates. -/
public structure SetUp (K : Scale) (e : ℋ (Engine g Q)) : Prop
    extends g.Tune K e.p e.a e.Z where
  nice : Q.Nice
  good (x) : (Q.wp x).Good
  clipped : Clipped K e
  cheap : K.Modt ((2:ℝ)^e.b)
  robust_poly (w : ℋ (LinearEq ER.IdS)) (hw : Robust.Nearby K g.s.slice e.I e.p.alignedEqn w)
    (k : ℕ) : 2 ≤ k → Robust.Poly K g.s.slice e.I g.s.cover w e.mode k
  dies (k : ℕ) : k ∈ testLevels c →
    Robust.DiesHigh K g.s.L g.s.slice g.s.cover e.p.alignedEqn e.mode k

/-- Safe in a compact region by testing the trial around the slab;
hence one clip for all trials. -/
public theorem setup [c.Ready] (h : g.Valid K p a) :
    ∃ Q, ∃ Z : ℋ g.Assignment, ∃ b : ℋ ℕ,
      SetUp K (⟨p, a, Z, b⟩ : ℋ (Engine g Q)) := by
  obtain ⟨Z, h⟩ := h.tune
  let S : Set (ER.Ten ℝ × TimedStamp c × X 3) :=
    {z | Temporal (ER.unpack z.1) ∧ z.2.1.2.1.Valid}
  have hs : IsOpen S :=
    (Game.open_temporal.preimage continuous_fst).inter
      (Source.Pose.isOpen_valid.preimage (by fun_prop))
  let P (z : ℋ (g.Kit × X 4 × X 4)) :=
    K.Negl (z.1 - g.kit p a) ∧ Ev (z.2.1 ∈ g.s.slab (g.I a)) ∧ K.Negl (z.2.2 - z.2.1)
  have hp : Sat P := by unfold P; sati

  obtain ⟨B, hB, hsub, hall⟩ := hp.uniform_compact hs (f := fun z =>
    ((g.trial p Z z.1).G z.2.2, (g.trial p Z z.1).stamp (z.2.2 0), X.tail z.2.2)) (by
      rintro z ⟨hu, hx, hy⟩
      obtain ⟨v, hv, hg⟩ := h.cv_G hu hx hy
      obtain ⟨w, hw, hv'⟩ := h.cv_stamp (hx.mono fun h => h.2) hu
        (show K.Negl (z.2.2 0 - z.2.1 0) from hy.fixL (ContinuousLinearMap.proj 0))
      obtain ⟨x, _, he⟩ := h.event hx
      exact ⟨(v, w, X.tail x), ⟨hg, hv'⟩, hv.prodMk_nhds (hw.prodMk_nhds
        ((cv_transfer he hy).post X.continuous_tail.continuousAt))⟩)
  let f (z : ER.Ten ℝ × TimedStamp c × X 3) := (z.1, (z.2.1.mark z.2.2).2.1)
  have hf : ContinuousOn f B := by
    intro z hz
    have hm := (TimedStamp.mark_ok (hsub hz).2 z.2.2).1.continuousAt
    exact (continuousAt_fst.prodMk
      (hm.comp (f := Prod.snd) (x := z) continuousAt_snd).snd.fst).continuousWithinAt
  obtain ⟨Q, hn, hg, U, _, hs', he⟩ := ER.exists_clip_pull (hB.image_of_continuousOn hf)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(hsub hz).1, (TimedStamp.mark_ok (hsub hz).2 _).2⟩)
  obtain ⟨b, hb, hc, hd⟩ := h.wave.para
  refine ⟨Q, Z, b, h, hn, hg, ?_, hb, hc _, hd⟩
  exact fun u hu x y hx hy =>
    (hall (u, x, y) ⟨hu, hx, hy⟩).mono fun hz d => he _ _ (hs' (mem_image_of_mem f hz))

/-! ## Preparing the environment -/

open Torus

/-- The inputs to the environment and the aligned acceleration source. -/
abbrev Feedstock (g : Game c) := TimedStamp c × g.Knobs × g.Mic

def stock (u : g.Kit) (r : ℝ) : Feedstock g :=
  ((e.F u).stamp r, g.read e.p (e.F u), u.1)

def surroundings (g : Game c) (v : Feedstock g) (y : X 3) : Env :=
  let z := v.1.mark y
  (g.data v.2.1 z.1, z.2)

def forcing (v : Feedstock g) (y : X 3) :=
  (g.feed e.p v.2.2).force (v.1.mark y).1

/-- The environment, as high-regularity torus fields. -/
public def env (u : g.Kit) (r : ℝ) : Fld 3 (high c) Env :=
  Fld.bundle _ (paint (surroundings g (e.stock u r)))

/-- Aligned acceleration source as torus field. Its high regularity
will depend on force regularity. -/
public def push (u : g.Kit) (r : ℝ) := paint (e.forcing (e.stock u r))

namespace SetUp
open Game (bedReg)

variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e)
include h

theorem fluid_stock (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.stock e.center t :=
  (h.motion ht).prodMk (.const (h.poly_read.prodMk (PolyAt.id h.modt_kit).fst))

/-- Joint smoothness on stock and limited spatial points. -/
theorem within_stock (ht : Ev (t ∈ e.I)) :
    Within K (bedReg c) (surroundings g) (e.stock e.center t) ∧
    Within K (g.h - 1 : ℕ) e.forcing (e.stock e.center t) := by
  obtain ⟨v, hv, hz⟩ := h.cv_stamp ht .refl .refl
  simp only [Within, ← forall_and]
  intro y z hy
  have i := PolyAt.id (n := ⊤) ((h.fluid_stock ht).val.prodMk (Modt.of_cv hy))
  have hc := (TimedStamp.mark_ok hz z).1
  have hm := (i.fst.fst.prodMk i.snd).thenPost (PolyAt.of_cv hc (hv.prodMk_nhds hy)) le_top
  have b := h.poly_data i.fst.snd.fst.val (Cv.post (hv.prodMk_nhds hy) hc.continuousAt).fst_nhds
  exact ⟨(((i.fst.snd.fst.prodMk hm.fst).lower le_top).thenPost b
      (by unfold bedReg; costs c [])).prodMk (hm.snd.lower le_top),
    ((i.fst.snd.snd.prodMk hm.fst).lower le_top).thenPost
      (h.feed_force (by costs c [h.budget]) _) (by costs c [h.budget])⟩

public theorem fluid_env (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.env e.center t :=
  (h.fluid_stock ht).post
    ((h.within_stock ht).1.bundle (h.fluid_stock ht).val le_rfl
      (by exact_mod_cast show 2 ≤ high c from by costs c [])
      (by unfold bedReg; costs c []))
    (by costs c [])

public theorem fluid_push (ht : Ev (t ∈ e.I))
    {m n k : ℕ} (hm : 1 ≤ m) (hm' : m ≤ layers c) (hn : n ≤ depth c - 1)
    (hk : 2 ≤ k) (hs : m+n+1+k < g.h) :
    Fluid K m n (fun u r => Fld.bundle k (e.push u r)) e.center t :=
  ((h.fluid_stock ht).lower hm' hn).post
    ((h.within_stock ht).2.bundle (h.fluid_stock ht).val le_rfl
      (by exact_mod_cast hk) (by costs c [hs]))
    hm

variable {u : ℋ g.Kit} {r : ℋ ℝ}

theorem env_val (ht : Ev (t ∈ e.I)) (hu : K.Negl (u-e.center)) (hr : K.Negl (r-t)) :
    Ev ((e.env u r).val = paint (surroundings g (e.stock u r))) :=
  ((h.within_stock ht).1.has (l := high c) le_rfl (by unfold bedReg; costs c [])
    ((h.fluid_stock ht).both.negl (y := (u, r)) (by costs c []) (hu.prodMk hr))).mono Fld.val_bundle

public theorem has_push (ht : Ev (t ∈ e.I)) (hu : K.Negl (u-e.center)) (hr : K.Negl (r-t))
    {k : ℕ} (hk : k < g.h) :
    Ev (Has k (e.push u r)) :=
  (h.within_stock ht).2.has le_rfl (by costs c [hk])
    ((h.fluid_stock ht).both.negl (y := (u, r)) (by costs c []) (hu.prodMk hr))

end SetUp

/-! ## Symbol interpretation

Pointwise, in the physical slab, and also for clipping and base
equation on a neighborhood of the aligned ray.
-/

@[expose] public def ports (u : Tensor ℝ) := Wave.slots u (pd 0 u)

theorem ports_congr {u v : Tensor ℝ} {x} (h : JEq x 2 u v) : ports u x = ports v x := by
  funext ⟨k, i⟩
  rcases k with (_|j) | ⟨l, j⟩
  · exact congrFun h.value i
  · have e := congrFun (h.jets [j] (by norm_num)) i
    cases j using Fin.cases <;> exact e
  · have e := congrFun (h.jets [l.succ, j] (by norm_num)) i
    cases j using Fin.cases <;> exact e

section

variable (u : g.Kit) (q : Play c) (d : ER.Frozen) (x : X 4)

local notation "R" => Slate.render (Prod.snd (Prod.snd u))
local notation "E" => Fld.val (e.env u (x 0)) (X.tail x)

/-- The symbol, on the rendered unknown, gives precisely aligned
coefficients and laboratory equation defect. -/
public structure Aim : Prop where
  render : JEq x 2 R q.G
  coeff : Q.coeff E (ports R x) = (d.eWave q.g).align q.phi x
  cone : ∃ r > (0:ℝ), (Q.coeff E (ports R x)).p.metric = r • q.aligned x
  rhs : pd 0 (pd 0 R) x - Q.rhs E (ports R x) = d.F q.g (q.phi x)
  push : e.push u (x 0) (X.tail x) = q.force (q.phi x)

variable {e u q d x}

public theorem Aim.defect (h : e.Aim u q d x) (hd : d = g.ice e.p q) :
    e.p.defect g.free q x =
      pd 0 (pd 0 R) x - Q.rhs E (ports R x) - e.push u (x 0) (X.tail x) := by
  rw [h.push, h.rhs, hd]
  unfold Play.defect Game.ice
  cases g.free <;> rfl

theorem aim_of_spot [c.Ready]
    (s : g.Spot e.p u q x)
    (ha : Q.Agrees ER.qsym.pull E (q.G x))
    (he : E = (d.data (q.phi x), invChange q.phi x))
    (hd : CAt 1 d.data (q.phi x))
    (hp : e.push u (x 0) (X.tail x) = q.force (q.phi x)) :
    e.Aim u q d x := by
  have hj : JEq x 2 R q.G := s.render.lower (by costs c [])
  have hg : CAt 2 q.g (q.phi x) := s.metric.lower (by costs c [])
  have hc : Ray.ChartAt 2 q.phi x :=
    ⟨Source.chart_reg (s.pose_reg.lower (by costs c [])) s.pose,
     Eventually.of_forall fun _ => rfl,
     (Source.chart_det (s.pose_reg.lower (by costs c [])) s.pose).ne'⟩
  have ho := changeJet_time (hc.reg.diff (by decide)) hc.time
  have hw : Q.coeff E (ports R x) = (d.eWave q.g).align q.phi x := by
    rw [ports_congr hj, ha.coeff (u := ports q.G x), he]
    change (d.qeq.align q.phi).linear (q.g ∘ q.phi) x = _
    rw [QSym.linear_align hg (ER.Frozen.qeq_reg hd s.temporal) hc.reg hc.det ho,
      LinearEq.align, d.linear_eq (g := q.g) (x := q.phi x) s.temporal hg]
    rfl
  refine ⟨hj, hw, ?_, ?_, hp⟩
  · have hv := hc.temporal s.temporal
    have hv' : (Q.coeff E (ports R x)).p = wpOf (q.aligned x) := by
      rw [hw]
      exact wpOf_invChange s.temporal ho hc.det
    rw [hv']
    exact ⟨_, neg_pos.mpr hv.inv_zero_neg, hv.metric_wpOf⟩
  · have ht : pd 0 (pd 0 R) x = _ := hj.jets [0, 0] (by decide)
    rw [ht, ports_congr hj, ha.rhs (u := ports q.G x), he]
    change pd 0 (pd 0 q.G) x - (d.qeq.align q.phi).rhs x (Wave.slots q.G _ x) = _
    rw [QSym.rhs_slots, d.F_eq_acc (g := q.g) (x := q.phi x) s.temporal hg]
    exact d.qeq.acc_align hg (hc.reg.lower (by decide)) hc.det ho

end

/-- Around trial data, the interpretation works for any pointwise match,
including switching to just base data where feedback is silent. -/
def Fresh (u : g.Kit) (x : X 4) : Prop :=
  g.Spot e.p u (e.F u) x ∧
  ∀ q, g.Spot e.p u q x → (e.F u).stamp (x 0) = q.stamp (x 0) →
    ∀ d : ER.Frozen,
    g.data (g.read e.p (e.F u)) =ᶠ[𝓝 (q.phi x)] d.data → e.Aim u q d x

namespace SetUp

variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e)
    {u : ℋ g.Kit}
include h

theorem fresh (hu : K.Negl (u-e.center)) {x y : ℋ (X 4)}
    (hx : Ev (x ∈ e.D)) (hy : K.Negl (y-x)) :
    Ev (e.Fresh u y) := by
  have ht := hx.mono fun hx => hx.2
  have hr : K.Negl (y 0 - x 0) := hy.fixL (ContinuousLinearMap.proj 0)
  obtain ⟨z, hz, he⟩ := h.event hx
  have hb : Ev (‖X.tail y‖ ≤ 2) :=
    ((cv_transfer he hy).post X.continuous_tail.norm.continuousAt).ev (ge_mem_nhds
      (((norm_le_len _).trans (h.valid.small hz.1)).trans_lt (by norm_num)))
  evt [h.spot hu hx hy, hb, h.env_val ht hu hr, h.clipped _ hu _ _ hx hy] with s hb he ha
  refine ⟨s, ?_⟩
  intro q hq hc d hd
  have hm := Play.mark (hq.pose_reg.lower (by costs c [])) hq.pose
  apply aim_of_spot hq
  · rw [he, paint_eq _ hb, ← hq.render.value, s.render.value]
    apply ha
  · rw [he, paint_eq _ hb]
    simp only [surroundings, stock, hc, hm, hd.eq_of_nhds]
  · exact (h.data_one _ _).congr_of_eventuallyEq hd.symm
  · rw [push, paint_eq _ hb, Play.force, hq.feed]
    simp only [forcing, stock, hc, hm]

public theorem aim (hu : K.Negl (u-e.center)) :
    Ev ((∀ x ∈ e.D, e.Aim u (e.F u) (g.ice e.p (e.F u)) x) ∧
      ∀ q, g.Match e.p e.a u q → ∀ x ∈ e.D, e.Aim u q (g.ice e.p q) x) := by
  have hf : Ev (∀ x ∈ e.D, e.Fresh u x) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hx => h.fresh hu hx .refl
  evt [hf, h.accurate, h.chime hu, h.clear hu, h.read_match hu]
    with hf hd hc hp hr
  have lift (q : Play c) (x : X 4) (hx : x ∈ e.D) (s : g.Spot e.p u q x)
      (he : (e.F u).stamp (x 0) = q.stamp (x 0)) (hr : g.read e.p (e.F u) = g.read e.p q) :
      e.Aim u q (g.ice e.p q) x := by
    apply (hf x hx).2 q s he
    rw [hr]
    exact hd q s.stage _ ⟨Play.phi_small s.pose (h.valid.small hx.1), hx.2⟩
  refine ⟨fun _ hx => lift _ _ hx (hf _ hx).1 rfl rfl, fun q hq x hx =>
    lift q x hx (hq.spot h.valid hx) ?_ (hr q hq)⟩
  exact (hc q hq).stamp_eq hp ((hq.clear h.valid).lower (by costs c [])) (by costs c []) hx.2

public theorem ray_aim (hu : K.Negl (u-e.center)) {r : ℋ ℝ} (ht : Ev (t ∈ e.I)) (hr : K.Negl (r-t)) :
    Ev (∀ᶠ y in 𝓝 (X.cons r Cyl.focus), e.Aim u (e.F u) (e.F u).par.base y) := by
  have hx : Ev (X.cons t Cyl.focus ∈ e.D) :=
    ht.mono fun ht => ⟨h.valid.ray t, ht⟩
  have hf : Ev (∀ᶠ y in 𝓝 (X.cons r Cyl.focus), e.Fresh u y) :=
    monad_nhds fun _ hy => h.fresh hu hx (hy.trans (negl_cons hr _))
  evt [hf, h.ray_data hu ht hr] with hf he
  have s := hf.self_of_nhds.1
  have hc : ContinuousAt (e.F u).phi (X.cons r Cyl.focus) :=
    (Source.chart_reg s.pose_reg s.pose).continuousAt
  filter_upwards [hf, hc.eventually (he (g.read e.p (e.F u))).eventually_nhds] with y hy hd
  exact hy.2 _ hy.1 rfl _ hd

end Aug.Engine.SetUp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
