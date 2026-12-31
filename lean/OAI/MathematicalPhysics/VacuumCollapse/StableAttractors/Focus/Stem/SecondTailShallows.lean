module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRadix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTwin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform

/-!
# Pruning

Internal to tail finish. Two parts.

* Shallow depths (`¬ K.Negl (j.ρ x)`) and an annulus upgrade.

  * `shallow_wave`. Bake the trimmed mock (`wild`, before pruning)
    on the shallows near the source: acceleration k-negligible.
    Uses locality (fixed settings, no pin target), the mock baking
    and a comparison lemma `twin_op`.
  * `F_strip`. For the regular background we can continue the
    acceleration estimate from below into the strip, obtaining
    any strip order, modulo k-negligible.
  * `padding`, `start_loop`. These estimates, strengthened by
    saturation, allow the annulus iteration (`LoopAPI`) giving a
    **higher** order on the remainder H down to slowly negligible
    depths.

* Pruned remainder, finished plot.

  * `harvest` produces good radii (`Smart`) to prune. Also in a
    batch and can repin. The explicit pruning formula (`prune`) is
    in AT.
  * New remainder has high order (`prune_high`). Still baked near
    source to high k-independent derivative counts (`fog_near`).
  * Pruning gives genuine regularity at the axis. Exact velocity,
    cusp; high wedge smoothness on actual tail (`ws_tail`, `ws_tilt`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem

set_option autoImplicit false

noncomputable section

@[expose] public section
open scoped Dominance EvRW Sat.Tactic Source.Config
open Set Filter Topology ER Wedge Tail Aug Petal Cyl Veil Gauge
open Function (uncurry)
open scoped Accelerate

open Graft (dot)

/-! ### Slices of a through-once estimate -/

section
variable {G : Gauge} {f g : ℋ (ℝ → TenF)} {a : ℋ Pt} {b : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}

lemma dot_cont {f : ℝ → TenF} {x : Pt} (h : CAt 1 (uncurry f) (0, x)) :
    ContinuousAt (dot f) x :=
  ((h.fderiv_fst (l := 0) (by simp)).right.clm_apply (CAt.const 1)).continuousAt

lemma hasDot {f : ℝ → TenF} {x : Pt}
    (h : CAt 1 (uncurry f) (0, x)) :
    HasDerivAt (fun y => f y x) (dot f x) 0 :=
  h.left.diff1.hasDerivAt

lemma dot_eq {f g : ℝ → TenF} {x : Pt}
    (e : uncurry f =ᶠ[𝓝 (0, x)] uncurry g) :
    dot f =ᶠ[𝓝 x] dot g := by
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
    e.eventuallyEq_nhds] with z hz
  exact (hz.comp_tendsto (continuousAt_id.prodMk_nhds continuousAt_const)).deriv_eq

lemma dot_add {z : ℋ Pt}
    (h : UCAt ⊤ (uncurry f) (0, z)) (h' : UCAt ⊤ (uncurry g) (0, z)) :
    Ev (dot (f + g) =ᶠ[𝓝 z] dot f + dot g) := by
  evt [h.ev_one le_top, h'.ev_one le_top] with c d
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
    (c.ev_nat.and d.ev_nat)] with x hx
  exact ((hasDot hx.1).add (hasDot hx.2)).deriv

lemma dot_pd (hf : UCAt ⊤ (uncurry f) (0, a)) :
    Ev (dot f =ᶠ[𝓝 a] fun x => pd (Sum.inl ()) (uncurry f) (0, x)) := by
  evt [hf.ev_one le_top] with hf
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hf.ev_nat] with x hx
  simp only [id_eq] at hx
  rw [pd_inl _ hx.diff1, pd_real]; rfl

lemma collect (hf : UCAt ⊤ (uncurry f) (0, a))
    (hv : G.Sym ⊤ (f 0) a b s) (hd : G.Sym ⊤ (dot f) a b s) :
    G.Sym ⊤ (uncurry f) (0, a) (Sum.elim 1 b) s once := by
  refine sym_of_slices hf ?_
  intro u hu
  rw [Mask.mem_limit] at hu
  rcases u with _|⟨_, _|⟨_, _⟩⟩
  · simpa [pds] using hv
  · simpa [pds] using hd.congr ((dot_pd hf).mono fun h => h.symm)
  · simp at hu

lemma pick (hf : G.Sym ⊤ (uncurry f) (0, a) (Sum.elim 1 b) s once) :
    G.Sym ⊤ (f 0) a b s :=
  hf.onFiber

lemma tilt (hf : G.Sym ⊤ (uncurry f) (0, a) (Sum.elim 1 b) s once) :
    G.Sym ⊤ (dot f) a b s := by
  have h := hf.slice_left [()] (by simp [Mask.mem_limit])
  simp [pds] at h
  exact h.congr (dot_pd hf.uc)

lemma tilt_one (hf : G.Sym ⊤ (uncurry f) (0, a) 1 s once) :
    G.Sym ⊤ (dot f) a 1 s :=
  tilt (by simpa [Sum.elim_one_one])

end

/-! ### The local wave operator

`op`: lab acceleration in fixed settings, on the aligned chart (on AL
components). `Plan.F` below feeds in AT components instead.
`twin_op`: at unit costs a metric adjustment of size s gives an
adjustment of this operator of the same size. Joint symbol estimates
through one plot derivative; used for the negligible adjustment in
the trimmed mock. -/

variable {c : Source.Config} {j : Job c} {v : j.Venue}

def op (j : Job c) (r : ℝ → Source.Pose c) (g : TenF) : TenF :=
  j.base.par.base.F (g ∘ Source.unchart r) ∘ Source.chart r

theorem op_eq {q : Play c} {x : X 4}
    (hp : ContinuousAt q.pose (x 0)) (hv : (q.pose (x 0)).Valid)
    (hf : q.frozen.data (q.phi x) = j.base.par.base.data (q.phi x)) :
    q.law.F q.g (q.phi x) = op j q.pose q.G x :=
  Frozen.F_congr_at (lab_germ (x := q.phi x) hp hv) hf

lemma op_local {u v : ℝ → TenF} {y : ℝ} {x : Pt} {r : ℝ → Source.Pose c}
    (e : uncurry u =ᶠ[𝓝 (y, x)] uncurry v)
    (hp : CAt 0 r (x 0)) (hv : (r (x 0)).Valid) :
    op j r (u y) x = op j r (v y) x := by
  unfold op
  simp only [Function.comp_apply]
  refine Frozen.F_congr_at ?_ rfl
  have hp : CAt 0 (Source.unchart r) (Source.chart r x) :=
    Source.unchart_reg hp hv
  have h := hp.continuousAt
  rw [ContinuousAt, Source.unchart_chart hv] at h
  exact e.comp_tendsto (tendsto_const_nhds.prodMk_nhds h)

section

variable {G : Gauge} {x : ℋ Pt} {s : ℋ ℝ}

-- Estimates for two regular plots (at x) with difference of size s.

local notation "twins" x:arg g:arg h:arg =>
  G.Twin ⊤ (uncurry g) (uncurry h) (0, x) 1 s once

variable {g h : ℋ (ℝ → TenF)}

theorem twin_fiber {u : ℋ (ℝ → Pt → Pt)} (h' : twins (u 0 x) g h)
    (hu : G.Fits ⊤ (uncurry u) (0, x) 1 1 once) :
    twins x (fun q => g q ∘ u q) (fun q => h q ∘ u q) :=
  ⟨fiber (f := uncurry g) (g := uncurry u) h'.left hu,
    fiber (f := uncurry h) (g := uncurry u) h'.right hu,
    fiber h'.sub_sym hu⟩

theorem twin_pd (hm : twins x g h) (i : Fin 4) :
    twins x (fun q => pd i (g q)) (fun q => pd i (h q)) := by
  refine ⟨fiberPD hm.left.drift _ le_top, fiberPD hm.right.drift _ le_top,
    (fiberPD hm.sub_sym.drift i le_top).congr ?_⟩
  evt [hm.left.uc.ev_one le_top, hm.right.uc.ev_one le_top] with q r
  filter_upwards [q.ev_nat, r.ev_nat] with z q r
  exact (pd_sub i (slice_c q).diff1 (slice_c r).diff1).symm

theorem admire {g : ℋ (Ten ℝ)} (hg : ordinary.Safe Timed g) : G.Adm (unpack g) :=
  ⟨hg.mem, Dom.of_ordinary (hg.dom_of_continuousOn (f := temporalSize ∘ unpack)
    (fun _ ht =>
      ((Temporal.temporalSize_cont ht).comp continuous_unpack.continuousAt).continuousWithinAt))⟩

local notation "safe" g:arg => ordinary.Safe Timed (g 0 x)

theorem twin_F {f : Frozen} (hg : safe g) (hh : safe h) (hm : twins x g h)
    (hf : G.Sym ⊤ (fun z : ℝ × Pt => f.data z.2) (0, x) 1 1 once) :
    twins x (fun q => f.F (g q)) (fun q => f.F (h q)) := by
  have hi : twins x (fun q => f.input (g q)) (fun q => f.input (h q)) := by
    unfold uncurry Frozen.input
    exact Inp.mk_twin hm (.pi (twin_pd hm))
      (.pi fun l => .pi fun j => twin_pd (twin_pd hm j) l) (.same hf)
  exact (Inp.F_twin hi (admire hg) (admire hh) :)

variable [c.Ready] {r : ℋ (ℝ → ℝ → Source.Pose c)}
  (hr : Ride G 0 (Mask.limit 1) r (x 0)) (hj : Ground j) (hx : Ev (x ∈ tube 1))
include hr hj hx

theorem twin_op (hg : safe g) (hh : safe h) (hm : twins x g h) :
    twins x (fun q => op j (r q) (g q)) (fun q => op j (r q) (h q)) := by
  let y : ℋ (X 4) := Source.chart (r 0) x
  have e : Ev (Source.unchart (r 0) y = x) :=
    hr.pose.mem.mono fun hv => Source.unchart_chart hv
  unfold op
  refine twin_fiber ?_ hr.phi.fits_one
  refine twin_F (x := y) ?_ ?_ (twin_fiber ?_ ((Ride.psi (x := y) hr).fits_one)) ?_
  · exact hg.congr (e.mono fun e => (congrArg _ e).symm)
  · exact hh.congr (e.mono fun e => (congrArg _ e).symm)
  · evrw [e]
    exact hm
  · exact lift (data hj (by evt [hx, hr.pose.mem]; apply chart_tube <;> assumption)) 0 _

theorem smooth_op (hg : safe g) (hm : G.Sym ⊤ (uncurry g) (0, x) 1 1 once) :
    G.Sym ⊤ (uncurry (fun q => op j (r q) (g q))) (0, x) 1 1 once :=
  (twin_op (s := 1) hr hj hx hg hg (.same hm)).left

end

variable {pin : Bool} {n : ℕ} {K L : Scale}
variable {x : ℋ Pt} [c.Ready] {d : ℋ (Plan v pin n K.val)}
local notation "k" => K.val
open Booth

/-! ### Locality of the wave residual -/

lemma data_eq {s s' : Frozen} {x : Pt}
    (e : lab s =ᶠ[𝓝 x] lab s') :
    s.data x = s'.data x :=
  Frozen.data_congr_at
    (e.mono fun _ h => congrArg Prod.fst h)
    (congrArg (fun z => z.2.1) e.eq_of_nhds)
    (congrArg (fun z => z.2.2) e.eq_of_nhds)

omit [c.Ready] in
lemma zero_target (p : Play c) {r : Target} {x : Pt}
    (h : r.fields =ᶠ[𝓝 x] 0) : r.force p x = 0 := by
  have e : lab r.frozen =ᶠ[𝓝 x] lab Target.zero.frozen :=
    h.mono fun y he => congrArg Prod.snd he
  have a : r.acc x = 0 := congrArg Prod.fst h.eq_of_nhds
  have z : r.frozen.input 0 x = 0 :=
    (Frozen.input_congr_at .rfl (data_eq e)).trans (congrFun Frozen.input_zero x)
  simp only [Target.force, Pi.add_apply, a, zero_add, Frozen.varF, z]
  exact (Inp.linF_linear ..).map_zero

/-- Actual acceleration with the scaled pin target term subtracted. -/
def residual (r : Target) (w : ℝ) (q : ℝ → Play c) (y : ℝ) : TenF :=
  (q y).law.F (q y).g ∘ (q y).phi -
    (y * w⁻¹) • (r.force (q y) ∘ (q y).phi)

/-- Local acceleration with settings fixed, on an AT plot and in
the pose chosen throughout the finish. Definitionally
`Loop.F j (d.frame f y)`. -/
def Plan.F {w : ℝ} (d : Plan v pin n w) (f : ℝ → TenF) (y : ℝ) :=
  op j (d.pose y) (d.al f y)

namespace Plan

variable {w : ℝ} (d : Plan v pin n w)

/-- After trimming but before pruning. -/
def wild := d.B + d.T + d.H

omit [c.Ready] in
lemma wild_split : d.wild = d.m.metric + d.glue := by
  unfold wild H
  abel

end Plan

/-! ### Compact base readings and compactness of pose -/

lemma map_c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ∞}
    {A : E → Mat 4} {f : E → Ten ℝ} {z : E}
    (ha : CAt q A z) (hf : CAt q f z) :
    CAt q (fun z => pullSym (A z) (f z)) z := by
  simp only [pullSym_apply]
  exact (hf.unpack.pull ha).pack

lemma along {x y z : ℋ Pt} (hx : near x) (hy : near y)
    (hz : Ev (z ∈ segment ℝ x y)) : near z := by
  apply cv_segment hx hy
  evt [hz] with hz
  rcases hz with ⟨a, b, ha, hb, he, h⟩
  rw [← h]
  exact ⟨a, b, ha, hb, he, by ext; rfl⟩

namespace Good

variable (g : Good K d)
include g

omit [c.Ready] in
lemma base : Base j := g.ground

lemma same_pose : Ev (∀ y, (d.raw y).pose = d.pose y) :=
  Ev.forall_iff.mpr fun y => (g.settle.pose y).mono fun h => (funext h).symm

/-- Carry sweeps through the primal charts. The pose is still the one
of the input scroll plot; for that plot we can just use `SlotJoint`. -/
lemma sweep {i : ℋ ℤ} {y : Pt} (h : Sweep j i x y) :
    Sweep j i ((d.lab 0).phi x) (j.base.phi y) ∧
    Sweep j i ((d.lab 0).psi x) (j.base.psi y) ∧
    Cv (jac (d.lab 0).psi x) (jac j.base.psi y) := by
  have s : SlotJoint j K.g (fun e => (d.s.plot e).slots) := {
    base := g.base
    center := g.packed.neat.mono fun hn =>
      (Book.eval_origin _).trans (congrArg Chord.slots hn.base)
    sym := fun he t => g.packed.slots_est he.unit t }
  have hf : Fine K.g (a k, (0 : ℝ)) := Fine.a_fine.prod Fine.zero
  have eq : Ev ((d.raw 0).pose = (d.lab 0).pose) := g.same_pose.mono fun e => e 0
  exact ⟨(s.path_sweep true hf h).cv.congr_ev (eq.mono fun e =>
      congrArg (fun p => j.echo i (Source.chart p x)) e),
    (s.path_sweep false hf h).cv.congr_ev (eq.mono fun e =>
      congrArg (fun p => j.echo i (Source.unchart p x)) e),
    (s.jac_cv false hf h).congr_ev (eq.mono fun e =>
      congrArg (fun p => jac (Source.unchart p) x) e)⟩

/-- Safety for any AT metric sufficiently close on the wedge. -/
lemma timed {a : ℋ (Ten ℝ)} (hx : Ev (x ∈ j.D.wedge))
    (ha : Cv (a - j.base.pull x) 0) :
    ordinary.Safe Timed (toAL (d.pose 0) x a) := by
  obtain ⟨_, y, hy, h⟩ := g.base.sweep_wedge hx
  have hp : Cv (j.base.pull x) (j.base.pull y) :=
    h.periodic_cv (g.ground.deck.pull_mid y hy.1.1).continuousAt g.base.deck.pull_periodic
  have hc : Cv a (j.base.pull y) := by simpa using ha.add hp
  have hJ := (g.sweep (g.sweep h).1).2.2
  have e : Cv (toAL (d.pose 0) x a)
      (toAL j.base.pose y (j.base.pull y)) :=
    Cv.post (hJ.prodMk_nhds hc) ((map_c (q := 0) contDiffAt_fst contDiffAt_snd).continuousAt)
  have e₀ : j.base.pull y = toAT j.base.pose y (j.base.G y) := pullTen_eq _ _ _
  rw [e₀, inverseAT ((g.base.charts.pose_reg _).lower le_top)
    (g.base.charts.pose_valid _)] at e
  exact e.safe (timed_open.mem_nhds
    (show j.base.G y ∈ Timed from g.base.lab_temporal ⟨y, hy, rfl⟩))

/-- A lab monad on which the readings are fixed. -/
lemma hush (hx : Ev (x ∈ j.D.wedge)) (hc : near x) :
    Ev (∀ᶠ z in 𝓝 ((d.lab 0).phi x), z ∉ patch j ∧ d.r.fields z = 0) := by
  obtain ⟨i, y, -, h⟩ := g.base.sweep_wedge hx
  have ey : X.tail y = focus := by
    have hy : Cv (X.tail x) (X.tail y) :=
      by simpa only [j.echo_tail] using h.cv.post X.continuous_tail.continuousAt
    exact tendsto_nhds_unique hy hc
  obtain ⟨r, hr, hq⟩ := g.target.clear
  obtain ⟨b, hb, hb'⟩ := g.base.central r hr
  have h₀ := (hb' y (by simp [Drum.rel, ey, g.base.deck.sound.center, hb.le])).2
  evt [(g.sweep h).1.cv.ev (eventually_eventually_nhds.mpr h₀), hq] with hu hq
  filter_upwards [(j.echo_reg i _).continuousAt.eventually hu] with z hz
  refine ⟨fun hm => hz.1 (echo_patch _ hm), hq _ ?_⟩
  have e : j.base.ray (j.echo i z 0) = j.echo i (j.base.ray (z 0)) :=
    g.base.charts.ray_shift _ _
  simpa only [e, j.echo_dist] using hz.2

/-! ### AL and locality -/

lemma al_eq (f : ℋ (ℝ → TenF)) (x : ℋ Pt) :
    Ev (uncurry (d.al f) =ᶠ[𝓝 (0, x)] fun z => toAL (d.pose z.1) z.2 (f z.1 z.2)) := by
  evt [(g.ride _ (P := ⊤)).valid_germ (x := x)] with h
  exact h.mono fun _ hv => playG hv

lemma al_safe {f : ℋ (ℝ → TenF)}
    (hx : Ev (x ∈ j.D.wedge)) (ha : Cv (f 0 x - j.base.pull x) 0) :
    ordinary.Safe Timed (d.al f 0 x) :=
  (g.timed hx ha).congr ((g.al_eq f x).mono fun h => h.eq_of_nhds.symm)

lemma bigride (hl : Bigger L K) (t : ℋ ℝ) :
    Ride L.g 0 (Mask.limit 1) d.pose t :=
  ⟨g.pose t, (g.ride t).sym.fatten hl⟩

lemma al_sym (hl : Bigger L K) {f : ℋ (ℝ → TenF)} {s : ℋ ℝ}
    (hf : L.g.Sym ⊤ (uncurry f) (0, x) 1 s once) :
    L.g.Sym ⊤ (uncurry (d.al f)) (0, x) 1 s once :=
  Ride.metric (j := j) (b := d.frame f) (g.bigride hl _) hf

lemma local_wave {u v' : ℋ (ℝ → TenF)}
    (e : Ev (uncurry u =ᶠ[𝓝 (0, x)] uncurry v')) :
    Ev (uncurry (d.F u) =ᶠ[𝓝 (0, x)] uncurry (d.F v')) := by
  have r := g.ride (x 0) (P := ⊤)
  evt [g.al_eq u x, g.al_eq v' x, e,
    r.valid_germ (x := x), r.sym.uc 0 le_top] with au av e valid pose
  have ea : uncurry (d.al u) =ᶠ[𝓝 (0, x)] uncurry (d.al v') := by
    filter_upwards [au, av, e] with z au av e
    exact (au.trans (congrArg _ e)).trans av.symm
  filter_upwards [valid, (at_time _).eventually pose.ev_nat, ea.eventuallyEq_nhds] with z vz p eq
  dsimp only [uncurry]
  exact op_local eq (slice_c p) vz

lemma fixed (hx : Ev (x ∈ j.D.wedge)) (hc : near x)
    {q : ℋ (ℝ → Play c)} (ep : Ev (∀ y, (q y).pose = d.pose y))
    (el : Ev (∀ y, (q y).law = j.base.law)) :
    Ev (uncurry (residual d.r k q) =ᶠ[𝓝 (0, x)] fun z => op j (d.pose z.1) (q z.1).G z.2) := by
  have r := g.ride (x 0) (P := ⊤)
  evt [ep, el, g.hush hx hc, r.sym.uc 0 le_top, r.valid_germ (x := x),
    (r.phi (x := x)).uc.continuous] with ep el hh hp hv ht
  filter_upwards [hv, ht.eventually (eventually_eventually_nhds.mpr hh),
    (at_time _).eventually hp.ev_nat]
    with z hv hz hp
  have hz : ∀ᶠ u in 𝓝 ((q z.1).phi z.2), u ∉ patch j ∧ d.r.fields u = 0 := by
    rw [Play.phi, ep]; exact hz
  have eh := zero_target (q z.1) (x := (q z.1).phi z.2) (r := d.r) (hz.mono fun _ => And.right)
  simp only [uncurry, residual, Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
    eh, smul_zero, sub_zero]
  rw [← ep]
  refine op_eq (by rw [ep]; exact (slice_c hp).continuousAt) (by rw [ep]; exact hv) (data_eq ?_)
  rw [Play.frozen, el, lab_freeze]
  exact hz.mono fun _ he => g.base.feedback_off _ _ he.1

lemma F_raw (hx : Ev (x ∈ j.D.wedge)) (hc : near x) :
    Ev (uncurry (d.F d.m.metric) =ᶠ[𝓝 (0, x)] uncurry (d.m.error j k d.r)) := by
  evt [g.fixed hx hc g.same_pose (Ev.all fun _ => rfl), g.same_pose] with e h
  have eq (y) : (d.raw y).G = d.al d.m.metric y := by
    change pullTen (d.raw y).psi (d.m.metric y) ∘ (d.raw y).phi = _
    rw [Play.psi, Play.phi, h]
    rfl
  simp only [eq] at e
  exact e.symm

/-! ### Regularity of `F B` -/

lemma AL_slice (x : ℋ Pt) : ordinary.Sym ⊤ (d.lab 0).G x 1 1 := by
  have w : Ride ordinary (0 : ℋ ℝ) ⊤ (fun _ => d.pose 0) (x 0) :=
    Ride.slots (Petal.lift (g.slots_slice _) 0 ⊤) (g.pose _)
  exact slice (w.metric (b := fun _ => d.b 0) (j := j)
    (Petal.lift (g.B_slice x) 0 ⊤))

lemma temporal_near (hx : near x) : ordinary.Safe Timed ((d.lab 0).G x) := by
  let y : ℋ Pt := X.cons (x 0) focus
  have he : Cv (x-y) 0 := by
    have h := Cv.post (hx.sub (cv_const (a := focus)))
      (f := fun z => X.cons 0 z) (by fun_prop)
    simp at h
    apply h.congr_ev
    evt []
    apply X.ext_tail <;> simp [y]
  exact safe_along timed_open (g.temporal (x 0)) he fun z _ => g.AL_slice z

lemma F_reg (hx : near x) :
    K.g.Sym ⊤ (uncurry (d.F d.B)) (0, x) 1 1 once :=
  smooth_op (g := d.al d.B) (g.ride _) g.ground
    (tube_near hx) (g.temporal_near hx) (g.AL x)

/-! ### Baking on shallows -/

omit [c.Ready] in
lemma baked (p : Point j x) (hs : ¬ K.Negl (j.ρ x)) (a : ℝ) :
    K.g.Sym ⊤ (d.m.error j k d.r 0) x 1 (k^a) ∧
      K.g.Sym ⊤ (dot (d.m.error j k d.r)) x 1 (k^a) := by
  have h : K.Modt ((j.ρ x ^ 100)⁻¹) := by dominance only [hs]
  obtain ⟨b, hb⟩ := h
  have e (t : ℝ) : K.g.Dom (k^(t-b) / j.ρ x ^ 100) (k^t) :=
    by dominance only [hb]
  exact ⟨Sym.absorb_one (fun t => (g.source.baked x p.here _).1.mono (e t))
      (fun i => p.moderate hs (.inr i)) _,
    Sym.absorb_one (fun t => (g.source.baked x p.here _).2.mono (e t))
      (fun i => p.moderate hs (.inr i)) _⟩

omit [c.Ready] in
lemma joint (p : Point j x) (hs : ¬ K.Negl (j.ρ x))
    (hc : UCAt ⊤ (uncurry (d.m.error j k d.r)) (0, x)) (a : ℝ) :
    K.g.Sym ⊤ (uncurry (d.m.error j k d.r)) (0, x) 1 (k^a) once := by
  simpa only [Sum.elim_one_one] using collect hc (g.baked p hs a).1 (g.baked p hs a).2

omit [c.Ready] in
lemma raw_metric (hl : Bigger L K) (p : Point j x) (hs : ¬ K.Negl (j.ρ x)) :
    L.g.Sym ⊤ (uncurry d.m.metric) (0, x) 1 1 := by
  refine ((g.source.bound x p.here).fatten hl).cost (fun i => ?_)
  simpa using (costless hl).mul (free hl (p.moderate hs i))

lemma slow_glue (x : ℋ Pt) : ∃ L, Bigger L K ∧
    L.g.Sym ⊤ (uncurry d.glue) (0, x) 1 (L.val^(-1 : ℝ)) once := by
  obtain ⟨L, hl, h⟩ := K.exists_bigger
    (fun L => K.g.Sym ⊤ (uncurry d.glue) (0, x) 1 (L.val^(-1 : ℝ)) once) (by sati)
    (fun z ⟨a, ha⟩ => (g.glue_neg x (-a)).mono (by dominance only [ha]))
  exact ⟨L, hl, h.fatten hl⟩

/-- Compare accelerations at x, using an auxiliary scale L in which
the metric change `glue` is still tiny. Chart derivatives and metrics
are unit size at unit costs on this scale. -/
lemma shallow_wave (p : Point j x) (hc : near x) (hs : ¬ K.Negl (j.ρ x)) (t : ℝ) :
    K.g.Sym ⊤ (uncurry (d.F d.wild)) (0, x) 1 (k^t) once := by
  obtain ⟨L, hl, hd⟩ := g.slow_glue x
  have diff : L.g.Sym ⊤ (uncurry (d.al d.wild) - uncurry (d.al d.m.metric))
      (0, x) 1 (L.val^(-1 : ℝ)) once := by
    apply (g.al_sym hl hd).congr
    evt [g.al_eq d.wild x, g.al_eq d.m.metric x, g.al_eq d.glue x] with a b c
    filter_upwards [a, b, c] with z a b c
    rw [Pi.sub_apply, a, b, c, d.wild_split]
    simp only [Pi.add_apply, map_add, add_sub_cancel_left]
  have raw := g.al_sym hl ((g.raw_metric hl p hs).mask le_top)
  have hx := p.here.mono And.left
  have raw_safe := g.al_safe hx (g.source.small x p.here)
  have safe : ordinary.Safe Timed (d.al d.wild 0 x) := by
    apply raw_safe.perturb timed_open
    simp only [dist_eq_norm]
    have : L.g.Dom (d.al d.wild 0 x - d.al d.m.metric 0 x) (L.val^(-1 : ℝ)) := diff.val
    dominance only [this]
  have tw : L.g.Twin ⊤ (uncurry (d.F d.wild)) (uncurry (d.F d.m.metric))
      (0, x) 1 (L.val^(-1 : ℝ)) once := by
    apply twin_op (g.bigride hl _) g.ground (tube_near hc) safe raw_safe
    refine ⟨?_, raw, diff⟩
    simpa using ((diff.mono (t := 1) (by dominance only)).add raw)
  -- At K itself we wanted unit costs too. Baked gives this before
  -- trimming, once we know joint regularity (from 'tw').
  have eq := g.F_raw hx hc
  have r := (g.joint p hs (tw.right.congr (eq.mono fun e => e.symm)).uc t).congr eq
  have h : ¬ L.g.Dom (k^t) (L.val^(-1 : ℝ)) := by
    dominance only [hl, Ev.all K.one_lt]
  simpa using (tw.sub_sym.bank h).of_ordinary.add r

end Good

/-! ### Taylor from below

Full jets negligible at nearby point strictly under strip. Spread
controlled by an arbitrarily high power of the distance (segment
mean-value repeatedly), modulo negligible. -/

abbrev lower (j : Job c) (x : Pt) := j.D.v x < j.D.lo (j.D.θ x)

omit [c.Ready] in
lemma open_below (hg : Ground j) {x : Pt} (hx : x ∈ interior (cove j)) (h : lower j x) :
    ∀ᶠ y in 𝓝 x, y ∈ below j := by
  have ho : IsOpen {y | lower j y} := isOpen_lt j.D.v_reg.continuous
    (hg.deck.sound.lo_reg.continuous.comp j.D.θ_reg.continuous)
  filter_upwards [mem_interior_iff_mem_nhds.mp hx, ho.mem_nhds h]
    with y hy (hz : _ < _)
  refine ⟨⟨hy, fun e => ?_⟩, hz.le⟩
  simp [Drum.v, Drum.lo, Drum.θ, Drum.rel, e] at hz

omit [c.Ready] in
lemma below_of (hg : Ground j) (hx : near x) (h : Ev (lower j x)) :
    Ev (∀ᶠ y in 𝓝 x, y ∈ below j) := by
  evt [near_cove hg hx, h]
  exact open_below hg ‹_› ‹_›

omit [c.Ready] in
lemma underneath_strict (p : Point j x) (hx : near x) (hs : ¬ strip j x) :
    Ev (lower j x) := by
  evt [p.here, near_cove p.ground hx, Ev.not_iff.mpr hs] with e hx hs
  have hc := interior_subset hx
  exact lt_of_not_ge (fun he => hs ⟨hc.1, he, (wedge_cove p.ground hc).mp e.1⟩)

omit [c.Ready] in
lemma under_point (p : Point j x) (hc : Cv (j.ρ x) 0) :
    ∃ y : ℋ Pt, near y ∧ Ev (lower j y) ∧ ordinary.Dom (x-y) (j.ρ x) := by
  let A := j.D.upper - j.D.lower + 1
  let w : Pt := X.cons 0 (X.cons A 0)
  let y : ℋ Pt := x - j.ρ x • w
  have hd : ordinary.Dom (x-y) (j.ρ x) := by
    simp [y]
    simpa using (Dom.refl (G := ordinary) (a := j.ρ x)).smul (Dom.const w)
  have hz : Cv (X.tail (x-y)) 0 :=
    (hd.cv_zero hc).post X.continuous_tail.continuousAt
  have hy : near y := by
    simpa using (p.close hc).sub hz
  refine ⟨y, hy, ?_, hd⟩
  have s := Point.strip_of hc
  evt [s, Point.rho s, p.pos] with hs e hp
  have ht : j.D.θ y = j.D.θ x := by simp [Drum.θ, y, w, Drum.rel]
  have hv : j.D.v y = j.D.v x - j.ρ x * A := by
    simp [Drum.v, y, w, Drum.rel]; ring
  rw [lower, ht, hv]
  apply (sub_le_sub_right hs.2.2 _).trans_lt
  rw [e] at hp ⊢
  unfold Drum.hi Drum.lo Drum.ρ A barrier
  unfold Drum.ρ at hp
  linarith only [hp]

namespace Good

variable (g : Good K d)
include g

lemma F_under (hx : near x) (h : Ev (lower j x)) (t : ℝ) :
    K.g.Sym ⊤ (uncurry (d.F d.B)) (0, x) 1 (k^t) once := by
  have hb := below_of g.ground hx h
  have p : Point j x := ⟨g.ground, hb.mono fun h => below_arena g.ground h.self_of_nhds⟩
  have e : Ev (j.ρ x = 1) := h.mono fun h => ite_eq_right (fun e => h.not_ge e.2.1)
  refine (g.shallow_wave p hx (by dominance only [e]) t).congr
    (g.local_wave ?_)
  evt [hb, g.H_below, g.envelope] with hy hu he
  filter_upwards [continuousAt_snd.eventually hy] with z hz
  have hT : d.T z.1 z.2 = 0 :=
    ((mute g.ground (free_below g.ground hz)).self_of_nhds _ (he.2 _)).2
  change d.B z.1 z.2 = _ + d.T z.1 z.2 + d.H z.1 z.2
  simp [hT, hu _ hz]

lemma F_strip (p : Point j x) (hc : Cv (j.ρ x) 0) (α t : ℝ) :
    K.g.Sym ⊤ (uncurry (d.F d.B)) (0, x) 1 (j.ρ x ^ α + k^t) once := by
  obtain ⟨y, hy, hb, hd⟩ := under_point p hc
  have hx := p.close hc
  have spread {f : ℋ TenF}
      (hf : ∀ z : ℋ Pt, near z → K.g.Sym ⊤ f z 1 1)
      (a : K.g.Sym ⊤ f y 1 (k^t)) :
      K.g.Sym ⊤ f x 1 (j.ρ x ^ α + k^t) := by
    obtain ⟨m, hm⟩ := exists_nat_gt α
    refine (move_steps (r := j.ρ x) (b := fun l => j.ρ x ^ (l : ℝ) + k^t)
      ?_ hd.of_ordinary ?_ ?_ ?_ m ⊤ le_top).mono (by dominance only [p.pos, p.small, hm])
    · exact fun _ _ _ => (a.lower le_top).mono (by dominance only [p.pos])
    · simp only [Pi.one_apply, one_mul]
      exact fun _ => Dom.refl
    · intro l
      dominance only [p.pos, p.small]
    · exact fun z hz => (hf z (along hy hx hz)).mono (by dominance only [p.pos])
  have start := g.F_under hy hb t
  rw [← Sum.elim_one_one]
  exact collect (g.F_reg hx).uc
    (spread (fun _ hz => slice (g.F_reg hz)) (slice start))
    (spread (fun _ hz => tilt_one (g.F_reg hz)) (tilt_one start))

lemma F_deep (p : Point j x) (hd : K.Negl (j.ρ x)) (t : ℝ) :
    K.g.Sym ⊤ (uncurry (d.F d.B)) (0, x) 1 (k^t) once :=
  (g.F_strip p (Point.cv_deep hd) 1 t).mono (by dominance only [hd, p.pos])

lemma shallow_error (p : Point j x) (hc : Cv (j.ρ x) 0) (hs : ¬ K.Negl (j.ρ x)) (α : ℝ) :
    K.g.Sym ⊤ (uncurry fun y => Loop.wave j (d.b y) (d.H y)) (0, x) 1 (j.ρ x ^ α) once := by
  have : ¬ K.Negl (j.ρ x ^ α) := by dominance only [hs, p.pos, p.small]
  obtain ⟨t, ht⟩ := not_forall.mp this
  have he : K.g.Dom (k^t) (j.ρ x ^ α) := by dominance only [ht]
  exact ((g.shallow_wave p (p.close hc) hs t).mono he).sub
    ((g.F_strip p hc α t).mono (Dom.refl.add he))

end Good

/-! ### Padding the shallows -/

variable (K L) in
/-- Strengthened input down through depth L⁻¹. -/
def Padded (d : ℋ (Plan v pin n K.val)) :=
  ∀ x : ℋ Pt, Ev (x ∈ band j ∧ j.ρ x ∈ Icc L.val⁻¹ k⁻¹) →
  K.g.Sym ⊤ (uncurry d.H) (0, x) (k • fees j x)
      (k^(4*c.W) * j.ρ x ^ (j.m + Loop.bonus c)) once ∧
    K.g.Sym ⊤ (uncurry fun y => Loop.wave j (d.b y) (d.H y)) (0, x)
      1 (j.ρ x ^ Tail.order c) once

lemma padding {ι : Type} (z : ℋ (ι → Plan v pin n K.val)) (s : ℋ (Set ι))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Good K (z i)) :
    ∃ L, Bigger L K ∧ ∀ i : ℋ ι, Ev (i ∈ s) → Padded K L (z i) := by
  apply K.exists_bigger (fun L => ∀ i : ℋ ι, Ev (i ∈ s) → Padded K L (z i))
  · sati
  intro w hw i hi x hx
  have g := h i hi
  have p := Point.of_band g.ground (hx.mono And.left)
  have hc : Cv (j.ρ x) 0 := by
    rw [cv_zero_iff]
    dominance only [p.pos, hx.mono fun h => h.2.2]
  have hs : ¬ K.Negl (j.ρ x) := by
    dominance only [hw, hx.mono fun h => h.2.1]
  exact ⟨g.H_shallow p hc hs, g.shallow_error p hc hs _⟩

/-- Read off input for the annulus iteration in L's own gauge:
if L is much smaller than the padding scale M, we still cover
every inverse-moderate depth we need. -/
lemma start_loop {M : Scale} (hl : Bigger L K) (hm : Bigger M L)
    (g : Good K d) (h : Padded K M d) :
    Loop.Starts j L d.b d.H := by
  have r (x : ℋ Pt) (hx : Loop.In j L x) :
      Ev (x ∈ band j ∧ j.ρ x ∈ Icc M.val⁻¹ k⁻¹) := by
    have p := Point.of_band g.ground hx.strip
    simp only [mem_Icc, Ev.and_iff]
    refine ⟨hx.strip, ?_, ?_⟩
    · dominance only [p.pos, hx.moderate, Scale.bigger_iff.mp hm, Ev.all M.one_lt]
    · dominance only [p.pos, hx.cold, hl]
  constructor
  · intro x hc hx
    have hb : Ev (x ∈ below j) := by
      evt [hx, near_cove g.ground hc] with e h
      exact ⟨⟨interior_subset h, e.1⟩, e.2⟩
    have p : Point j x := ⟨g.ground, hb.mono fun e => below_arena g.ground e⟩
    refine Sym.zero.via_thick (g.H_uc p)
      ((local_below g.ground hc hb).mono thick_pair) ?_
    exact g.H_below.mono fun hz => .of_forall fun _ ez => (hz _ ez.2).symm
  · intro x hx
    refine (((h x (r x hx)).1.fatten hl).mono ?_).cost (fun i => ?_)
    · dominance only [hl]
    · simp only [fees, Pi.smul_apply, smul_eq_mul]
      dominance only [hl]
  · intro x hx
    exact ((h x (r x hx)).2.fatten hl).cost (Point.of_band g.ground hx.strip).one

lemma middle {M : Scale} (h : Bigger M K) :
    ∃ L, Bigger L K ∧ Bigger M L :=
  K.exists_bigger (Bigger M) (by sati) (fun _ hx => hx.boost h)

omit [c.Ready] in
/-- Resolve a very deep point. -/
lemma zoom (p : Point j x) (hd : K.Negl (j.ρ x)) :
    ∃ L, Bigger L K ∧ Loop.In j L x ∧ Ev (L.val = (j.ρ x)⁻¹) := by
  let L := K.enlarge ((j.ρ x)⁻¹)
  have e : Ev (L.val = (j.ρ x)⁻¹) := by
    have h : Ev (k ≤ (j.ρ x)⁻¹) := by dominance only [p.pos, hd]
    exact h.mono fun e => max_eq_right e
  refine ⟨L, Scale.bigger_iff.mpr ?_, ⟨p.band (Point.strip_of (Point.cv_deep hd)), ?_, ?_⟩, e⟩
  · dominance only [p.pos, hd, e]
  · dominance only [e]
  · dominance only [e]

/-! ## Pruning

We now cut the remainder back, towards zero (pin) or towards fixed
base gap (probe). At deep radii the remainder now has high order, enough
to differentiate the acceleration to high order even in an interior
point approaching the axis. Acceleration here means the local one with
fixed settings; we deal with readings later.
-/

abbrev Cut := ℝ × ℝ

variable {r : ℋ Cut}

/-- Final orders. -/
abbrev crown (c : Source.Config) := Tail.order c - 1

def cut (j : Job c) (s : ℝ) (f : TenF) : TenF :=
  fun x => (1 - cover j.D s x) • f x

namespace Plan
variable {w : ℝ} (d : Plan v pin n w) (r : Cut)

/-- Prune towards `rock`, which preserves the probe primals.
Use one radius on the y = 0 part and a potentially different one
on the rest, to preserve primals under repinning. -/
def prune (y : ℝ) :=
  d.rock + cut j r.1 (d.H 0 - d.rock) + cut j r.2 (d.H y - d.H 0)

def field := d.B + d.T + d.prune r

abbrev q := d.play (d.field r)

omit [c.Ready] in
lemma delta : d.field r - d.m.metric = (d.prune r - d.H) + d.glue := by
  unfold field H
  abel

end Plan

abbrev Peak (j : Job c) (x : ℋ Pt) (f : ℋ (ℝ → TenF)) :=
  ordinary.Sym ⊤ (uncurry f) (0, x) (fees j x) (j.ρ x ^ crown c) once

omit [c.Ready] in
lemma Peak.lift {f : ℋ TenF}
    (h : ordinary.Sym ⊤ f x (j.cost x) (j.ρ x ^ crown c)) :
    Peak j x (fun _ => f) :=
  h.comp (f := Prod.snd) Fits.snd_proj

/-- A slowly negligible radius, working for a given remainder. It
already attains the higher order down to this radius at negligible
depths. -/
structure Vigorous (K : Scale) (j : Job c) (s : ℋ ℝ) (f : ℋ (ℝ → TenF)) : Prop where
  pos : Ev (0 < s)
  tiny : K.Negl s
  high {x : ℋ Pt} (p : Point j x) (hd : K.Negl (j.ρ x)) (hs : ordinary.Dom s (j.ρ x)) :
    Peak j x f

omit [c.Ready] in
lemma Vigorous.at_zero {s : ℋ ℝ} {f : ℋ (ℝ → TenF)} (h : Vigorous K j s f) :
    Vigorous K j s (fun _ => f 0) :=
  ⟨h.pos, h.tiny, fun p hd hs => Peak.lift (pick (h.high p hd hs))⟩

/-- Two good radii. The primal radius only requires vigor at y=0,
hence transports when adding pins. -/
structure Smart (K : Scale) (d : ℋ (Plan v pin n K.val)) (r : ℋ Cut) : Prop
    extends Good K d where
  first : Vigorous K j r.1 (fun _ => d.H 0)
  second : Vigorous K j r.2 d.H

/-- Good radii by testing the loop around each depth d, on scale
L = 1/d. It works from shallow down through a radius (inverse B
here) which sits strictly within the padding. -/
lemma harvest {ι : Type} (z : ℋ (ι → Plan v pin n K.val)) (s : ℋ (Set ι))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Good K (z i)) :
    ∃ r, ∀ i : ℋ ι, Ev (i ∈ s) → Smart K (z i) r := by
  obtain ⟨M, hm, hp⟩ := padding z s h
  obtain ⟨B, hb, hb'⟩ := middle hm
  refine ⟨(B.val⁻¹, B.val⁻¹), fun i hi => ?_⟩
  suffices Vigorous K j B.val⁻¹ (z i).H from ⟨h i hi, this.at_zero, this⟩
  refine ⟨Ev.all (inv_pos.mpr B.pos), ?_, ?_⟩
  · dominance only [Scale.bigger_iff.mp hb]
  intro x p hd hs
  have g := h i hi
  obtain ⟨L, hl, hx, e⟩ := zoom p hd
  have hm : Bigger M L := by
    dominance only [hb', e, hs]
  exact (Loop.upgrade g.ground (g.loop_data hl) (start_loop hl hm g (hp i hi)) hx).bank
    (by unfold crown; dominance only [hx.cold, p.pos])

lemma Good.harvest (g : Good K d) : ∃ r, Smart K d r := by
  obtain ⟨r, h⟩ := Stem.harvest (fun _ : Unit => d) univ (fun _ _ => g)
  exact ⟨r, h () (Ev.all trivial)⟩

lemma Smart.repin (h : Smart K d r)
    {d' : ℋ (Plan v pin n K.val)} (g : Good K d') (e : Ev (d'.H 0 = d.H 0)) :
    ∃ s : ℋ ℝ, Smart K d' (r.1, s) := by
  obtain ⟨q, hq⟩ := g.harvest
  refine ⟨q.2, g, ⟨h.first.pos, h.first.tiny, fun p hd hs => ?_⟩, hq.second⟩
  unfold Peak
  evrw [e]
  exact h.first.high p hd hs

omit [c.Ready] in
lemma cut_peak (p : Point j x) (hs : strip j x) {s : ℋ ℝ}
    (hp : Ev (0 < s)) {f : ℋ (ℝ → TenF)}
    (h : ordinary.Dom s (j.ρ x) → Peak j x f) :
    Peak j x (fun y => cut j s (f y)) := by
  by_cases he : ordinary.Dom s (j.ρ x)
  · have c := (p.cover_bit hs hp).mask (m' := once) le_top
    simpa only [one_mul] using! ((Sym.fixed (1 : ℝ)).sub c).smul (h he)
  · apply Sym.zero.congr
    evt [p.cover_hidden hs hp he] with ch
    filter_upwards [continuousAt_snd.eventually ch] with z hz
    simp [uncurry, cut, hz]

namespace Good

variable (g : Good K d)
include g

lemma silent_base (hp : pin = false) :
    Ev (d.b 0 = j.chord.under j ∧ d.glue = 0 ∧
      ∀ y, (d.b y).slots = j.base.slots ∧ d.B y = (j.chord.under j).metric) := by
  have e : Ev (∀ y, d.bend y = j.chord.under j ∧ d.bump y = 0) :=
    g.settle.silent (g.only hp)
  evt [e] with e
  have z (y) : d.glue y = 0 := by funext x; simp [Plan.glue, (e y).2]
  have b (y) : d.B y = (j.chord.under j).metric := by
    rw [Plan.B, z, (e y).1, (e y).2, sub_zero, add_zero]
  refine ⟨?_, funext z, fun y => ⟨congrArg Chord.slots (e y).1, b y⟩⟩
  simp only [Plan.b, Plan.frame, b,
    ite_eq_right (show ¬ (pin = true) by simp [hp]), zero_smul, add_zero, (e 0).1]

lemma silent_H (hp : pin = false) :
    Ev (EqOn (d.H 0) d.rock j.arena) := by
  evt [g.same hp, g.silent_base hp] with h s
  intro x hx
  simp only [Plan.H, Plan.rock, ite_eq_right (show ¬ (pin = true) by simp [hp]),
    s.2.1, add_zero, Pi.sub_apply, h hx]

lemma silent_prune (hp : pin = false) (r : ℋ Cut) :
    Ev (EqOn (d.field r 0) j.base.pull j.arena) := by
  evt [g.silent_H hp] with h
  intro x hx
  change d.B 0 x + d.T 0 x + d.prune r 0 x = _
  simp only [Plan.prune, cut, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, h hx,
    sub_self, smul_zero, add_zero,
    Plan.rock, ite_eq_right (show ¬ (pin = true) by simp [hp])]
  abel

lemma rock_below : Ev (EqOn d.rock 0 (below j)) := by
  cases pin
  · evt [g.H_below, g.silent_H rfl] with h s
    exact fun _ hx => (s (below_arena g.ground hx)).symm.trans (h 0 hx)
  · exact Ev.all fun _ => rfl

lemma rock_peak (p : Point j x) : Peak j x (fun _ => d.rock) := by
  cases pin
  · have e : Ev (d.rock = Scroll.baseGap j) := (g.silent_base rfl).mono fun h => by
      change j.base.pull - (d.b 0).metric - (d.b 0).cusp j = _
      rw [h.1]; rfl
    apply Peak.lift
    evrw [e]
    exact (g.settle.base_gap x p.here).mono
      (by unfold crown; dominance only [p.pos, p.small])
  · exact Sym.zero

lemma prune_below (r : ℋ Cut) :
    Ev (∀ y, EqOn (d.prune r y) 0 (below j)) := by
  evt [g.rock_below, g.H_below] with h e
  intro y x hx
  simp [Plan.prune, cut, h hx, e _ hx]

lemma field_below (r : ℋ Cut) :
    Ev (∀ y, EqOn (d.field r y) (d.B y) (below j)) := by
  evt [g.prune_below r, g.envelope] with e f
  intro y x hx
  have z : d.T y x = 0 :=
    ((mute g.ground (free_below g.ground hx)).self_of_nhds _ (f.2 y)).2
  change d.B y x + d.T y x + d.prune r y x = _
  simp [z, e y hx]

end Good

omit [c.Ready] in
lemma Vigorous.blank {s : ℋ ℝ} {f : ℋ (ℝ → TenF)} (h : Vigorous K j s f)
    (p : Point j x) (hs : ¬ K.Negl (j.ρ x))
    (he : ¬ near x ∨ strip j x) : Ev (cover j.D s =ᶠ[𝓝 x] 0) := by
  apply Stem.blank
  intro ht
  rcases he with e|e
  · apply e
    exact ht.close p.ground h.pos (cv_zero_iff.mpr (by dominance only [h.tiny]))
  · have hb := ht.size p.ground h.pos
    evrw [← Point.rho e] at hb
    exact hs (by dominance only [hb, h.tiny])

namespace Smart

variable (h : Smart K d r)
include h

lemma crown_ok (p : Point j x) (hd : K.Negl (j.ρ x)) :
    Peak j x (d.prune r) := by
  have s := Point.strip_of (Point.cv_deep hd)
  have e := h.toGood.rock_peak p
  exact (e.add (cut_peak p s h.first.pos (f := fun _ => d.H 0 - d.rock)
      (fun a => (h.first.high p hd a).sub e))).add
    (cut_peak p s h.second.pos (f := fun y => d.H y - d.H 0)
      (fun a => (h.second.high p hd a).sub (h.second.at_zero.high p hd a)))

lemma prune_eq (p : Point j x) (hs : ¬ K.Negl (j.ρ x)) :
    Ev (uncurry (d.prune r) =ᶠ[𝓝 (0, x)] uncurry d.H) := by
  by_cases e : ¬ near x ∨ strip j x
  · evt [h.first.blank p hs e, h.second.blank p hs e] with a b
    filter_upwards [continuousAt_snd.eventually a, continuousAt_snd.eventually b]
      with z a b
    simp only [uncurry, Plan.prune, cut, Pi.add_apply, Pi.sub_apply, a, b, Pi.zero_apply,
      sub_zero, one_smul]
    abel
  · push Not at e
    have l := below_of p.ground e.1 (underneath_strict p e.1 e.2)
    evt [l, h.toGood.prune_below r, h.toGood.H_below] with l a b
    filter_upwards [continuousAt_snd.eventually l] with z ez
    exact (a _ ez).trans (b _ ez).symm

lemma wild_eq (p : Point j x) (hs : ¬ K.Negl (j.ρ x)) :
    Ev (uncurry (d.field r) =ᶠ[𝓝 (0, x)] uncurry d.wild) := by
  evt [h.prune_eq p hs] with e
  exact e.mono fun _ hz => congrArg (_ + ·) hz

lemma raw_eq (p : Point j x) (hf : ¬ near x) :
    Ev (uncurry (d.field r) =ᶠ[𝓝 (0, x)] uncurry d.m.metric) := by
  have hs : ¬ K.Negl (j.ρ x) := fun hd => hf (p.close (Point.cv_deep hd))
  have hg : Ev (cover j.D k⁻¹ =ᶠ[𝓝 x] 0) := by
    refine blank fun ht => hf (ht.close p.ground (Ev.all (inv_pos.mpr K.pos)) ?_)
    rw [cv_zero_iff]
    dominance only
  evt [hg, h.wild_eq p hs] with hg e
  apply e.trans
  filter_upwards [continuousAt_snd.eventually hg] with z hz
  simp [uncurry, Plan.wild_split, Plan.glue, hz]

lemma prune_high (hl : Bigger L K) (p : Point j x) :
    Loop.High j L x (d.prune r) (crown c) := by
  by_cases hd : K.Negl (j.ρ x)
  · exact (h.crown_ok p hd).of_ordinary
  have g := h.toGood
  have w := ((((g.raw_metric hl p hd).mask le_top).add
      (((g.glue_neg x 0).fatten hl).mono (by dominance only))).sub
      ((g.B_joint x).fatten hl)).cost p.one
  have high (t : ℝ) : L.g.Dom (j.ρ x ^ t) 1 :=
    free hl (by dominance only [hd, p.pos, p.small])
  have wt : L.g.Dom (1 : ℋ ℝ) (j.ρ x ^ crown c) := by
    dominance only [p.pos, high (-crown c)]
  exact ((w.sub ((g.T_high hl p).mono (high _))).mono wt).congr (h.prune_eq p hd)

lemma pruned_diff (p : Point j x) (a : ℝ) :
    K.g.Sym ⊤ (uncurry (d.prune r - d.H)) (0, x) (fees j x)
      (k^a * j.ρ x ^ j.m) once := by
  by_cases hd : K.Negl (j.ρ x)
  · have a := h.toGood.H_deep p hd a
    refine ((h.crown_ok p hd).of_ordinary.mono ?_).sub a
    have : j.m < crown c := by
      unfold crown; linarith only [gain p.ground, margin (c := c)]
    dominance only [this, p.pos, hd]
  · apply Sym.zero.congr
    evt [h.prune_eq p hd] with e
    exact e.mono fun _ hz => sub_eq_zero.mpr hz

lemma field_change (p : Point j x) (a : ℝ) :
    K.g.Sym ⊤ (uncurry (d.field r - d.m.metric)) (0, x) (fees j x) (k^a) once := by
  have w : K.g.Dom (k^a * j.ρ x ^ j.m) (k^a) := by
    dominance only [p.pos, p.small, low_ok p.ground]
  simp only [Plan.delta]
  exact ((h.pruned_diff p a).mono w).add ((h.toGood.glue_neg x a).cost p.one)

end Smart

/-! ### Fog: residual estimates (here near; far follows in `Spray`)

High order on the pruned remainder allows `Loop` wave estimates
at *all* deep points; can afford to pay inverse depth per derivative
through the high regularity we need (`long`). -/

abbrev long (c : Source.Config) := c.r + 25000
abbrev ampleDust (c : Source.Config) := Tail.order c - 3

lemma depth_ok (hg : Ground j) : (long c : ℝ) < ampleDust c := by
  unfold long ampleDust
  push_cast
  linarith only [gain hg, (m_size hg).1, margin (c := c)]

omit [c.Ready] in
lemma trade (p : Point j x) {G : Gauge} {s : ℋ ℝ} {f : ℋ TenF}
    (hf : G.Sym ⊤ f x (j.cost x) s) (m : ℕ) :
    G.Sym m f x 1 (s * j.ρ x ^ (-(m : ℝ))) := by
  have h := hf.cost (c' := fun _ => (j.ρ x)⁻¹) (fun i => by
    dominance only [(p.cost_spec i).mono And.left, (p.cost_spec i).mono And.right])
  refine Sym.of_one_cost (hf.uc.lower le_top) (fun w hw _ => ?_)
  have hw : (w.length : ℝ) ≤ m := by exact_mod_cast Nat.cast_le.mp hw
  dominance only [h.bound_iso w le_top, p.pos, p.small, hw]

lemma trade_deep (p : Point j x) (hd : K.Negl (j.ρ x)) {f : ℋ TenF}
    (hf : ordinary.Sym ⊤ f x (j.cost x) (j.ρ x ^ ampleDust c)) (a : ℝ) :
    K.g.Sym (long c) f x 1 (k^a) :=
  (trade p hf _).of_ordinary.mono
    (by dominance only [p.pos, hd, depth_ok p.ground])

variable (c K) in
/-- Dust preparations for Graft: negligible through many derivatives
in both value and y-derivative at y = 0. -/
def Fog (x : ℋ Pt) (f : ℋ (ℝ → TenF)) :=
  ∀ a : ℝ,
    K.g.Sym (long c) (f 0) x 1 (k^a) ∧
    K.g.Sym (long c) (dot f) x 1 (k^a)

section
omit [c.Ready]
variable {f g : ℋ (ℝ → TenF)}

lemma Fog.congr (h : Fog c K x f)
    (e : Ev (uncurry g =ᶠ[𝓝 (0, x)] uncurry f)) :
    Fog c K x g := by
  intro a
  exact ⟨(h a).1.congr (e.mono fun e =>
      e.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)),
    (h a).2.congr (e.mono fun e => dot_eq e)⟩

lemma fog_of (h : ∀ a : ℝ, K.g.Sym ⊤ (uncurry f) (0, x) 1 (k^a) once) :
    Fog c K x f :=
  fun a => ⟨(slice (h a)).lower le_top, (tilt_one (h a)).lower le_top⟩

lemma fog_add (u : UCAt ⊤ (uncurry f) (0, x)) (v : UCAt ⊤ (uncurry g) (0, x))
    (h : Fog c K x f) (h' : Fog c K x g) :
    Fog c K x (f+g) :=
  fun a => ⟨(h a).1.add (h' a).1,
    ((h a).2.add (h' a).2).congr (dot_add u v)⟩

end

namespace Smart

variable (h : Smart K d r)
include h

lemma fog_wave (p : Point j x) (hc : near x) :
    Fog c K x (d.F (d.field r)) := by
  have g := h.toGood
  by_cases hs : ¬ K.Negl (j.ρ x)
  · exact (fog_of (g.shallow_wave p hc hs)).congr
      (g.local_wave (h.wild_eq p hs))
  have hd := of_not_not hs
  obtain ⟨L, hl, hx, -⟩ := zoom p hd
  have w : ordinary.Sym ⊤
      (uncurry (d.F (d.field r) - d.F d.B))
      (0, x) (fees j x) (j.ρ x ^ ampleDust c) once :=
    (Loop.wave_high g.ground (g.loop_data hl) hx
      (h.prune_high hl p)).bank (by unfold ampleDust; dominance only [p.pos, hx.cold])
  have s := g.F_deep p hd
  simpa using fog_add w.uc (s 0).uc
    (fun a => ⟨trade_deep p hd (pick w) a, trade_deep p hd (tilt w) a⟩)
    (fog_of s)

lemma fog_near (p : Point j x) (hc : near x) :
    Fog c K x (residual d.r k (d.q r)) :=
  (h.fog_wave p hc).congr
    (h.toGood.fixed (p.here.mono And.left) hc
      (q := d.q r) (Ev.all fun _ => rfl) (Ev.all fun _ => rfl))

/-! ## Actual plot at the axis -/

lemma field_uc (p : Point j x) :
    UCAt ⊤ (uncurry (d.field r)) (0, x) := by
  obtain ⟨L, hl⟩ := larger K
  exact (((h.toGood.B_joint x).uc).add (h.toGood.T_high hl p).uc).add
    (h.prune_high hl p).uc

lemma field_close (p : Point j x) : Cv (d.field r 0 x - j.base.pull x) 0 := by
  have e : K.g.Dom (d.field r 0 x - d.m.metric 0 x) (k^(-1 : ℝ)) :=
    (h.field_change p (-1)).val
  have hc : Cv (d.field r 0 x - d.m.metric 0 x) 0 :=
    cv_zero_iff.mpr (by dominance only [e])
  simpa using hc.add (h.source.small x p.here)

end Smart

abbrev floorLevel (c : Source.Config) := 8 * c.W

lemma level_ok (c : Source.Config) [c.Ready] :
    (floorLevel c : ℕ∞) ≤ Graft.cuspLow c := by budget c [] [floorLevel, Graft.cuspLow]

lemma Good.rock_c (g : Good K d) (hx : Ev (x ∈ j.D.wedge)) :
    Ev (CAt (floorLevel c) d.rock x) := by
  cases pin
  · obtain ⟨L, hl⟩ := larger K
    evt [hx, (g.B_slice x).uc (floorLevel c) le_top,
      (g.T_low hl x).uc (floorLevel c) (level_ok c)] with hx a b
    have c : CAt (floorLevel c) j.base.pull x :=
      (g.ground.deck.pull_mid x hx.1.1).lower (by budget c [] [floorLevel])
    exact (c.sub a).sub (slice_c b)
  · exact Ev.all (CAt.const _)

namespace Smart

variable (h : Smart K d r)
include h

lemma field_c (hx : Ev (x ∈ j.D.wedge)) :
    Ev (CAt (floorLevel c) (uncurry (d.field r)) (0, x)) := by
  rcases Ev.or_iff.mp (hx.mono fun e =>
      show x ∈ j.arena ∨ x = X.cons (x 0) j.D.o by
        by_cases hx : X.tail x = j.D.o
        · right; rw [← hx, X.cons_tail]
        · left; exact ⟨e, hx⟩) with he|he
  · exact h.field_uc ⟨h.ground, he⟩ _ le_top
  obtain ⟨L, hl⟩ := larger K
  have g := h.toGood
  evt [he, g.rock_c hx, (g.B_joint x).uc (floorLevel c) le_top,
    (g.T_low hl x).uc _ (level_ok c)] with e hr hb ht
  have hp : CAt (floorLevel c) (uncurry (d.prune r)) (0, x) := by
    apply (hr.chain (f := Prod.snd) contDiffAt_snd).congr
    have w (s : ℝ) : cover j.D s =ᶠ[𝓝 x] 1 := by rw [e]; exact cover_axis ..
    filter_upwards [continuousAt_snd.eventually (w r.1), continuousAt_snd.eventually (w r.2)]
      with z h1 h2
    simp [uncurry, Plan.prune, cut, h1, h2]
  exact (hb.add ht).add hp

lemma AL_c (hx : Ev (x ∈ j.D.wedge)) :
    Ev (CAt (floorLevel c) (fun z => (d.q r z.1).G z.2) (0, x)) := by
  evt [h.field_c hx, h.toGood.al_eq (d.field r) x,
    ((h.toGood.ride _ (P := ⊤)).bj (x := x)).uc (floorLevel c) le_top] with hc e b
  exact (map_c b hc).congr e

/-- Axis readings in a genuine joint germ, and exact velocity. -/
lemma ray (t : ℋ ℝ) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      (d.q r z.1).G (X.cons z.2 focus) = (d.lab z.1).G (X.cons z.2 focus) ∧
      HasDerivAt (d.q r z.1).slots ((d.q r z.1).velocity z.2) z.2) := by
  have g := h.toGood
  have x : Ev (X.cons t focus ∈ j.D.wedge) := Ev.all (g.base.valid.ray t)
  have lo : (c.arity : ℕ∞) ≤ floorLevel c := by budget c [] [floorLevel]
  have a := g.axis t (g.field_below r) ((h.AL_c x).mono fun hc => hc.lower lo)
  evt [a, g.ray t] with a b
  filter_upwards [a, b] with z az bz
  exact ⟨az.value.trans bz.value.symm, az.velocity⟩

lemma temporal (hx : Ev (x ∈ j.D.wedge)) : Ev ((d.q r 0).G x ∈ Timed) := by
  by_cases e : Ev (X.tail x = j.D.o)
  · evt [e, h.ray (x 0), (h.toGood.temporal (x 0)).mem] with e f t
    rw [h.ground.deck.sound.center] at e
    have : (d.q r 0).G (X.cons (x 0) focus) ∈ Timed := f.self_of_nhds.1.symm ▸ t
    rwa [← e, X.cons_tail] at this
  · have p : Point j x := ⟨h.ground, Ev.and_iff.mpr ⟨hx, Ev.not_iff.mpr e⟩⟩
    exact (h.toGood.al_safe hx (h.field_close p)).mem

lemma true_cusp (x : ℋ Pt) :
    Ev ((fun z => (d.q r z.1).cusp z.2) =ᶠ[𝓝 (0, x)] fun z => (d.lab z.1).cusp z.2) := by
  evt [h.ray (x 0)] with e
  filter_upwards [(at_time _).eventually e] with z hz
  suffices ∀ f g : ℝ → TenF,
      (d.play f z.1).G (X.cons (z.2 0) focus) = (d.play g z.1).G (X.cons (z.2 0) focus) →
      (d.play f z.1).cusp z.2 = (d.play g z.1).cusp z.2 from this (d.field r) d.B hz.1
  intro f g v
  change (d.play f z.1).g ((d.play f z.1).ray (z.2 0)) =
    (d.play g z.1).g ((d.play g z.1).ray (z.2 0)) at v
  rw [Play.cusp, Play.cusp, v]
  rfl

lemma cusp (hl : Bigger L K) (x : ℋ Pt) :
    L.g.Sym (Graft.cuspLow c) (fun z => (d.q r z.1).cusp z.2) (0, x) 1 1 once :=
  (h.toGood.cusp_low hl x).congr (h.true_cusp x)

lemma tail_eq (x : ℋ Pt) :
    Ev ((fun z => (d.q r z.1).tail z.2 - (d.lab z.1).G z.2)
      =ᶠ[𝓝 (0, x)] fun z => toAL (d.pose z.1) z.2 (d.prune r z.1 z.2)) := by
  have g := h.toGood
  have u := g.ride (x 0) (P := ⊤)
  evt [g.al_eq (d.field r) x, g.al_eq d.B x, h.true_cusp x, u.valid_germ (x := x),
    u.sym.uc 1 le_top] with e b t v c
  filter_upwards [e, b, t, v, (at_time _).eventually c.ev_nat] with z e b t v c
  have ce : toAL (d.pose z.1) z.2 (d.T z.1 z.2) = (d.lab z.1).cusp z.2 := by
    rw [Plan.T, playC]
    exact inverseAT (slice_c c) v _
  change (d.q r z.1).G z.2 = toAL _ _
    (d.B z.1 z.2 + d.T z.1 z.2 + d.prune r z.1 z.2) at e
  change (d.lab z.1).G z.2 = toAL _ _ (d.B z.1 z.2) at b
  rw [Play.tail, Pi.sub_apply, e, t, b, map_add, map_add, ce]
  abel

lemma tail_high (hl : Bigger L K) (p : Point j x) :
    Loop.High j L x (fun y => (d.q r y).tail - (d.lab y).G) (crown c) :=
  (Petal.carry (h.prune_high hl p)
    ((h.toGood.bigride hl _).bj.cost p.one)).congr (h.tail_eq x)

lemma tail_below (hx : Ev (x ∈ below j)) :
    Ev (∀ᶠ y in 𝓝 (0 : ℝ), (d.q r y).tail x = (d.lab y).G x) := by
  evt [hx, h.tail_eq x, h.toGood.prune_below r] with hx e hz
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually e] with y he
  simpa [hz _ hx, sub_eq_zero] using he

end Smart

/-! ## Wedge smooth from a global split -/

namespace Smart
variable (h : Smart K d r) (hl : Bigger L K)
include h hl

lemma ws_tail :
    WSmooth L.g j.D univ 1 (crown c) (d.q r 0).tail := by
  refine split_full h.ground (s := 1) (a := (d.lab 0).G)
    (fun x _ _ => slice ((h.toGood.AL x).fatten hl))
    (fun _ hx => (h.tail_below hx).mono fun e => e.self_of_nhds) ?_
  intro x _ p
  simpa only [one_mul] using pick (h.tail_high hl p)

lemma ws_tilt :
    WSmooth L.g j.D univ 1 (crown c) (dot fun y => (d.q r y).tail) := by
  refine split_full h.ground (s := 1) (a := dot fun y => (d.lab y).G)
    (fun x _ _ => tilt_one ((h.toGood.AL x).fatten hl))
    (fun _ hx => (h.tail_below hx).mono fun e => EventuallyEq.deriv_eq e) ?_
  intro x _ p
  simp only [one_mul]
  let f : ℋ (ℝ → TenF) := fun y => (d.q r y).tail
  let g : ℋ (ℝ → TenF) := fun y => (d.lab y).G
  apply (tilt (h.tail_high hl p)).congr
  have e := dot_add (f := f - g) (g := g) (h.tail_high hl p).uc (h.toGood.AL x).uc
  simp only [sub_add_cancel] at e
  evt [e] with e
  exact e.mono fun _ y => sub_eq_of_eq_add y

end Smart

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem
