module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabStationWorkbench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Solver

open scoped Names

open_stabilization_methods

/-!
# The station solver

Construction of a working desk from the tuning hypotheses
(`DeskMaker`; Hc7–8).

* Use the pure solver each time we try rod coefficients `z`. The input
  port for the pure solve takes care of the detuning and pins. The solver
  produces the wire coefficients.
* Extend through the common rim into E, obtaining a raw shot. Take readings.
* Solve for `z` producing the requested readings. Here we particularly
  exploit the square preparation (`Recipe.Matched`). Rather than reduce
  a general finite obstruction system, we have a near-identity map on
  reading vectors: we prove this directly on secants from the pure,
  extension and meter estimates on the genuine linearized solutions.
* Finite local inverse estimates: use the secant bound for existence
  and a residual cube estimate for the higher difference bounds.
  See also the Atelier construction, which then gets chart structure
  including bounds throughout small *real* neighborhoods.

Working over an ordinary base station.
-/

/-!
## The inner solve

Assume the desk satisfies the tuning hypotheses, and set up its head:
pure pins and solver with matched linearized plays.
Compute the input for the pure solver from playback parameters and rod
coefficients. Establish correctness of the resulting pure play: halo,
cube, secant. In particular the slip openings supply legal gap parameters
at detuned frequencies, with good cube estimates.
-/

set_option autoImplicit false

noncomputable section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Desk Branching.Ultra SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

/-- Pins and pure solver. -/
structure Head (s : Console θ) (n r : ℕ) where
  probe : Fin r → Pure.Probe θ n
  tune : Pure.Deck θ s.cmd.rack n r

def face (s : Console θ) (x : Feed) (z : Volts s.board) : Cmd :=
  { s.cmd with knobs := (x.recipe.blend z).2.2, slip := x.slip, tilt := x.tilt }

namespace Head

section

variable {s : Console θ} {n r : ℕ} (a : Head s n r)

def port (x : Feed) (z : Volts s.board) : Pure.Input s.cmd.rack n r where
  setup := x.west
  k := x.k
  rates := x.rates
  tape := (x.recipe.blend z).1
  col := x.recipe.spool n
  gap i := (face s x z).opening i
  test := Pure.pins a.probe (0, s.body) + x.recipe.jolt r z

def coef (x : Feed) (z : Volts s.board) : V n :=
  (a.tune (a.port x z)).1

def west (x : Feed) (z : Volts s.board) : Take θ :=
  (a.tune (a.port x z)).2

end

structure Active [Cusp.Engine] [Tracks] [Gear.Climate]
    (d : Desk θ) (a : Head d.base d.n d.r) : Prop where
  safe : d.Safe
  law : Pure.Law d.base.toTake (d.recipe.spool d.n) a.probe a.tune
  matched : d.recipe.Matched d.base a.probe

theorem start [Cusp.Engine] [Tracks] [Gear.Climate] [PureAPI]
    (d : Desk θ) (h : d.Safe) : ∃ a, Active d a := by
  obtain ⟨p, hs, hm⟩ := h.control
  obtain ⟨R, hR, ht⟩ := h.legal.2
  obtain ⟨t, hq⟩ := PureAPI.solve h.tuned hs (fun i => ⟨_, hR, ht.wires i⟩)
  exact ⟨⟨p, t⟩, h, hq, hm⟩

end Head

/-! ## Cube shortcuts -/

section

variable {b : Hy Ultra.Box}

lemma viaN {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : HC E} (hd : Ev (b.dim ≤ 6)) :
    x ≲g[Gauge.ofNorm.box b] 1 ↔ b.N x ≲ 1 :=
  (gbound_box_ofNorm_iff ((Budget.PowClosed.const 6).of_le hd)).trans Budget.bound_base

lemma viaN_pi {ι : Type*} [Fintype ι]
    {x : HC (ι → ℝ)} (hx : ∀ i, b.N (x i) ≲ 1) :
    x ≲g[Gauge.ofNorm.box b] 1 :=
  gbound_box_of_N (Budget.bound_base.mpr ((Bound.of_le
    (.of_forall (b.N_nonneg _)) (.of_forall (b.N_pi_le_sum _))).trans
    (.sum (f := fun i => b.N (x i)) fun i _ => hx i)))

variable {x y : HC ℝ}

private lemma constN (c : ℝ) : b.N c ≲ 1 := by
  simp only [Box.N_const]
  exact .const _

private lemma mulN (hx : b.N x ≲ 1) (hy : b.N y ≲ 1) : b.N (x * y) ≲ 1 :=
  (Bound.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_mul_le ..))).trans (by
    simpa only [one_mul] using hx.mul hy)

private lemma subN (hx : b.N x ≲ 1) (hy : b.N y ≲ 1) : b.N (x - y) ≲ 1 :=
  (Bound.of_le (.of_forall (b.N_nonneg _)) (.of_forall (b.N_sub_le ..))).trans (hx.add hy)

private lemma invN (hd : Ev (b.dim ≤ 6))
    (hx : b.N x ≲ 1) (he : Ev (b.At (1/2 ≤ x))) : b.N (x⁻¹) ≲ 1 := by
  have ho : b.osc x ≲ 1 :=
    (Bound.of_le (.of_forall (b.osc_nonneg _)) (.of_forall (b.osc_le_N _))).trans hx
  have h : 1 + 2 * b.osc x ≲ 1 := Bound.rfl.add (ho.const_mul 2)
  have hp : (1 + 2 * b.osc x) ^ b.dim ≲ 1 :=
    Budget.bound_base.mp (((Budget.PowClosed.const 6).of_le hd) (Budget.bound_base.mpr h))
  refine (Bound.of_le (.of_forall (b.N_nonneg _)) ?_).trans (hp.const_mul 2)
  filter_upwards [he] with i hi
  rw [mul_comm]
  refine b.N_inv_le (by norm_num) ?_
  intro s hs
  beta_reduce
  rw [Real.norm_eq_abs]
  linarith only [(hi hs).trans (le_abs_self _)]

end

/-! ## Gap inputs -/

private def aperture (c : Cmd) (i : Code.Node) : ℝ :=
  1 - c.slip i * (c.knobs (.offset i .unstable) - c.knobs (.offset i .stable))

private lemma open_bound (c : Cmd) (i : Code.Node) (hn : 0 ≤ c.slip i)
    (ha : 1 / 2 ≤ aperture c i) :
    ‖c.opening i‖ ≤ 8 * c.slip i := by
  have hp : 0 < aperture c i := lt_of_lt_of_le (by norm_num) ha
  rw [Real.norm_eq_abs]
  change |Real.pi * c.slip i / aperture c i| ≤ _
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hp, mul_right_comm (8 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [ha, Real.pi_le_four]) hn

lemma power_nonneg (h : θ.Valid) {P : ℝ} (hp : 0 < P) : 0 ≤ θ.Λ * P := by
  have : 0 ≤ θ.Λ := by upar at h.tower
  exact mul_nonneg this hp.le

private lemma gap_legal (s : Console θ) (x : Feed) (z : Volts s.board)
    (hn : 0 ≤ θ.Λ * s.P) (hr : x.Range s)
    (he : ∀ i : s.cmd.rack.nodes, 1 / 2 ≤ aperture (face s x z) i) :
    Pure.Legal s.toTake x.k (fun i : s.cmd.rack.nodes => (face s x z).opening i) := by
  rcases hr with ⟨hk, h⟩ | ⟨hk, h⟩
  · refine .inl ⟨hk, ?_⟩
    funext i
    simp [face, Cmd.opening, h]
  · have hl : 0 < Real.log (max x.k 2) := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le
      (le_max_right ..))
    refine .inr ⟨hk, (le_div_iff₀ hl).mp ((pi_norm_le_iff_of_nonneg
      (div_nonneg (div_nonneg hn (by norm_num)) hl.le)).mpr ?_)⟩
    intro i
    refine (open_bound _ i (h i).1 (he i)).trans ((le_div_iff₀ hl).mpr ?_)
    change 8 * x.slip i * _ ≤ θ.Λ * s.P / _
    linarith only [hn, (h i).2]

namespace Head.Active

variable [Cusp.Engine] [Tracks] [Gear.Climate] {d : Desk θ}
variable {a : Head d.base d.n d.r} (h : a.Active d)

include h

section

variable {x : Hy Feed} {z : Hy (Volts d.B)} (hx : d.Variant x) (hz : ‖z‖ ≺₀ 1)
include hx hz

private lemma opens (i : Code.Node) :
    Ev (1 / 2 ≤ aperture (face d.base x z) i) ∧
    Near (𝓝 0) ((face d.base x z).opening i) := by
  have hs : Near (𝓝 0) ((face d.base x z).slip i) :=
    near_nil.mpr (GBound.deskLG.mp (hx.slip.deskEval i))
  have hk (k : Hb.Knob) : Near (𝓝 (d.base.cmd.knobs k)) ((face d.base x z).knobs k) :=
    near_dial (hx.blend h.safe hz).deskS.deskS k
  have hg : Near (𝓝 1) (aperture (face d.base x z) i) := by
    simpa only [zero_mul, sub_zero] using! (Near.const (1 : ℝ)).sub (hs.mul
      ((hk (.offset i .unstable)).sub (hk (.offset i .stable))))
  refine ⟨hg.eventually (le_mem_nhds (by norm_num)), ?_⟩
  simpa only [mul_zero, zero_div] using! ((Near.const Real.pi).mul hs).div hg one_ne_zero

/-- Port inputs for the pure solve stay within the pure halo. -/
lemma halo :
    Pure.Halo d.base.toTake (d.recipe.spool d.n) a.probe (a.port x z) := by
  obtain ⟨R, hR, ht⟩ := h.safe.legal.2
  obtain ⟨L, hL, hg⟩ := hx.recipe.footprint
  have hM : 0 < max L R := hR.trans_le (le_max_right ..)
  refine
    { right := hx.cipher.mono fun h => h.west
      setup := hx.west
      freq := hx.freq
      rates := hx.rates
      legal := ?_
      baffle := hx.baffled
      tape := ⟨_, hM, (hx.blend h.safe hz).deskF.map ?_⟩
      col := fun i => ⟨_, hM, (hx.recipe.wires i).map ?_⟩
      gap := near_nil.mp (near_pi.mpr fun i => (h.opens hx hz i).2)
      test := ?_ }
  · have e : Ev (∀ i : d.base.cmd.rack.nodes, 1 / 2 ≤ aperture (face d.base x z) i) :=
      eventually_all.mpr fun i => (h.opens hx hz i).1
    exact (hx.range.and e).mono fun ⟨hr, he⟩ =>
      gap_legal _ _ _ (power_nonneg h.safe.valid h.safe.tuned.pos) hr he
  · have hu := ht.seed.mono hR (le_max_right L R)
    rw [h.safe.seed] at hu
    filter_upwards [hg] with _i hi _ hk
    have hx' : Page.In L (x.recipe.blend z).1 :=
      hi.blend_mem (Page.supported (Page.ann L)) z
    exact ⟨(hx'.mono hL (le_max_left ..)).sub hu, hk⟩
  · filter_upwards [hg] with _j hi _ hk
    exact ⟨((hi.wires i).mono hL (le_max_left ..)).sub
      ((ht.wires i).mono hR (le_max_right ..)), hk⟩
  · simp only [port, add_sub_cancel_left]
    apply near_nil.mp
    simpa only [Recipe.jolt_zero] using hx.jolt (near_nil.mpr hz)

lemma solution : Ev (Pure.Solution d.base.toTake a.probe (a.port x z)
    (a.coef x z) (a.west x z)) :=
  (h.law.halo (h.halo hx hz)).1

lemma coef : ‖a.coef x z‖ ≺₀ 1 :=
  (h.law.halo (h.halo hx hz)).2.1

lemma near : d.base.Near (a.west x z) :=
  (h.law.halo (h.halo hx hz)).2.2

end

section

variable {b : Hy Ultra.Box} {x : HC Feed} {z : HC (Volts d.B)}
variable (hx : d.Panel b x) (hz : Sparks b z)
include hx hz

private lemma openingN (i : Code.Node) : b.N ((face d.base x z).opening i) ≲ 1 := by
  have hs : b.N ((face d.base x z).slip i) ≲ 1 :=
    (viaN hx.dim).mp (hx.socket.boxS.boxF.boxElt i)
  have hk (k : Hb.Knob) : b.N ((face d.base x z).knobs k) ≲ 1 :=
    (viaN hx.dim).mp ((hx.blend h.safe hz).boxS.boxS.boxElt k)
  have he : Ev (b.At (1 / 2 ≤ aperture (face d.base x z) i)) :=
    ev_at.mpr fun _ hj => (h.opens (hx.variant hj) (hz.small hj) i).1
  simp only [Cmd.opening, Hb.opening, div_eq_mul_inv]
  exact mulN (mulN (constN _) hs)
    (invN hx.dim (subN (constN _) (mulN hs (subN (hk _) (hk _)))) he)

lemma boxed : Pure.Boxed d.base.toTake (d.recipe.spool d.n) a.probe b (a.port x z) where
  dim := hx.dim.mono fun i => i.trans (by decide)
  halo _ hi := h.halo (hx.variant hi) (hz.small hi)
  setup := hx.west.mono fun i => ⟨_, i⟩
  two := hx.two
  freq := hx.socket.boxF.boxS
  rates := hx.socket.boxF.boxF
  tape := (hx.blend h.safe hz).boxF
  col i := hx.wires_box i
  gap := viaN_pi (fun i => h.openingN hx hz i)
  test := (Gauge.ofNorm_valid.evValid.box b).add
    ((Gauge.ofNorm_valid.bound_const ⟨_, le_rfl⟩).const_box Gauge.ofNorm_valid.evValid b)
    (hx.jolt hz)

lemma delta : a.coef x z ≲g[Gauge.ofNorm.box b] 1 :=
  (h.law.box (h.boxed hx hz)).1

lemma image : (a.west x z).image ≲g[(Take.brightness θ).box b] 1 :=
  (h.law.box (h.boxed hx hz)).2

lemma tape :
    (a.west x z).tape ≲g[(Page.gauge (Page.cost θ)).box b] 1 := by
  refine (((Page.gauge_valid _).evValid.box b).add (hx.blend h.safe hz).boxF
    (hx.wind (h.delta hx hz))).box_congr ?_
  refine ev_at.mpr fun i hi => (h.solution (hx.variant hi) (hz.small hi)).mono ?_
  intro j hj
  have e := hj.tape
  simp only [port, Recipe.wind_spool] at e
  exact e.symm

end

/-- Even though playback closeness controls differences,
boxed playback on a constant cube controls the absolute field. -/
lemma high {x : Hy Feed} {z : Hy (Volts d.B)} (hx : d.Variant x) (hz : ‖z‖ ≺₀ 1) :
    Ev ((Ground.Iso (θ.S - 100) Set.univ).mem (a.west x z).u) := by
  have pb := hx.panel h.safe (Ev.of_forall (ruler_dim 1))
  have pz : Sparks (ruler 1) z :=
    ⟨fun _ => hz, (GBound.deskOG.mpr hz.bound).const_box Gauge.ofNorm_valid.evValid _⟩
  exact (h.image pb pz).boxF.of_const_box.mem

lemma center :
    a.west (d.base.center d.recipe) 0 = d.base.toTake ∧
    a.coef (d.base.center d.recipe) 0 = 0 := by
  have e : a.port (d.base.center d.recipe) 0 =
      Pure.center d.base.toTake d.base.cmd.rack (d.recipe.spool d.n) a.probe := by
    simp [port, Console.center, Pure.center, face, Cmd.opening, h.safe.cold.2.1, h.safe.seed]
    exact ⟨rfl, rfl⟩
  rw [west, Head.coef, e, h.law.center]
  exact ⟨rfl, rfl⟩

lemma high_base : (Ground.Iso (θ.S - 100) Set.univ).mem d.base.u := by
  obtain ⟨_, hu⟩ := (h.high h.safe.center (z := 0)
    (by simp only [norm_zero]; exact .zero)).exists
  rwa [h.center.1] at hu

end Head.Active

/-! ## Rod secants

Take two voltages in the halo, hold the feed fixed, and normalize
by their distance. Take a standard part `c`. We want to identify the
standard part of the output secant; use the genuine linear solution
matched to `c`, first in the pure solver.
-/

structure Sweep (d : Desk θ) (x : Hy Feed) (z w : Hy (Volts d.B))
    (δ : Hy ℝ) (c : Volts d.B) : Prop where
  variant : d.Variant x
  left : ‖z‖ ≺₀ 1
  right : ‖w‖ ≺₀ 1
  step : Ev (δ ∈ Set.Ioc 0 1)
  width : ‖w - z‖ ≲ δ
  shadow : Near (𝓝 c) (δ⁻¹ • (w - z))

variable {d : Desk θ} {x : Hy Feed} {z w : Hy (Volts d.B)} {δ : Hy ℝ} {c : Volts d.B}

namespace Sweep

variable (s : Sweep d x z w δ c)
include s

lemma sparks : Sparks (ruler δ) (arc z w) :=
  sparks_arc s.step s.left s.right s.width

lemma panel [Cusp.Engine] [Tracks] [Gear.Climate] (h : d.Safe) :
    d.Panel (ruler δ) x :=
  s.variant.panel h (.of_forall (ruler_dim _))

lemma pulse [Cusp.Engine] [Tracks] [Gear.Climate] (h : d.Safe) :
    δ⁻¹ • (x.recipe.blend w - x.recipe.blend z) - d.recipe.blade d.B c ≺₀g[Entry.gauge θ] 1 := by
  refine (s.variant.blade h s.shadow).congr (.of_forall ?_)
  intro
  rw [Recipe.blend, Recipe.blend, add_sub_add_left_eq_sub, map_smul, map_sub]

/-- Read a normalized bound directly off a cube estimate. -/
lemma edge {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {y : HC E} (hy : y ≲g[p.box (ruler δ)] 1) :
    δ⁻¹ • (vertex {0} y - vertex ∅ y) ≲g[p] 1 :=
  (hp.evValid.smul (Budget.bound_base.mpr (.refl (δ⁻¹)))
    ((axis hp s.step).mp hy).2).trans_base
    (.of_ev_eq (s.step.mono fun h => inv_mul_cancel₀ h.1.ne'))

end Sweep

namespace Head.Active

variable [Cusp.Engine] [Tracks] [Gear.Climate] {a : Head d.base d.n d.r}
variable (h : a.Active d)
variable {g : Song θ} {v : Ground (EAlg.Ten ℝ)}
include h

lemma drift (s : Sweep d x z w δ c) :
    δ⁻¹ • ((a.west x w).u - (a.west x z).u) ≲g[Ground.Iso (θ.S - 100) Set.univ] 1 :=
  s.edge Ground.Iso_valid (y := (a.west x (arc z w)).u)
    (h.image (s.panel h.safe) s.sparks).boxF

lemma track (s : Sweep d x z w δ c)
    (hh : d.base.Hit d.base.cmd (d.recipe.blade d.B c) g v)
    (ht : d.base.dtune d.base.cmd.rack g.u = 0)
    (hp : Pure.pins a.probe (0, g.body) = d.recipe.jolt d.r c) :
    δ⁻¹ • ((a.west x w).u - (a.west x z).u) - g.u ≺₀g[Ground.Iso θ.sound Set.univ] 1 := by
  refine (h.law.secant (b := 0) (u := (d.recipe.blade d.B c).1) ?_).2
  refine
    { left := h.halo s.variant s.left
      right := h.halo s.variant s.right
      setup := .of_forall rfl
      freq := .of_forall rfl
      rates := .of_forall rfl
      col := .of_forall rfl
      step := s.step
      adm := hh.tape.exists_in
      loop := by rw [map_zero, add_zero]; exact hh.loop
      tune := ht
      tape := (s.pulse h.safe).deskF
      gap := GBound.deskOG.mp
        (s.edge Gauge.ofNorm_valid (h.boxed (s.panel h.safe) s.sparks).gap)
      test := ?_ }
  simp only [hp, port, add_sub_add_left_eq_sub]
  have he [UIdx] :
      δ⁻¹ • (x.recipe.jolt d.r w - x.recipe.jolt d.r z) =
        x.recipe.jolt d.r (δ⁻¹ • (w - z)) := by
    simp only [← tabs_eq, map_smul, map_sub]
  simp only [he]
  exact GBound.deskLG.mp (GBound.deskNear.mpr (s.variant.jolt s.shadow))

end Head.Active

/-- To show rod secants agree with the identity to higher order it
suffices to pass the normalized estimate along sweeps. -/
lemma sweep_test (hx : d.Variant x) (F : Hy (Volts d.B → Volts d.B))
    (hz : ‖z‖ ≺₀ 1) (hw : ‖w‖ ≺₀ 1)
    (hs : ∀ (δ : Hy ℝ) c, Sweep d x z w δ c → Near (𝓝 c) (δ⁻¹ • (F w - F z))) :
    ‖F w - F z - (w - z)‖ ≺₀ ‖w - z‖ := by
  by_cases e : Ev (w = z)
  · exact (Bound.of_ev_eq (e.mono fun h => by rw [h, sub_self, sub_self, sub_zero, norm_zero]))
      |>.trans_little .zero
  have hd : ‖w - z‖ ≺₀ 1 := by
    apply near_nil.mp
    simpa only [sub_zero] using (near_nil.mpr hw).sub (near_nil.mpr hz)
  have hp : Ev (‖w - z‖ ∈ Set.Ioc 0 1) := by
    filter_upwards [ev_not.mpr e, hd one_pos] with i hi hk
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hi), by simpa using hk⟩
  obtain ⟨c, hc⟩ := exists_near_of_norm_le (x := ‖w - z‖⁻¹ • (w - z)) (C := 1)
    (hp.mono fun h => by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.1.le),
      inv_mul_cancel₀ h.1.ne'])
  have he : ‖‖w - z‖⁻¹ • (F w - F z - (w - z))‖ ≺₀ 1 := by
    apply near_nil.mp
    simpa only [sub_self, smul_sub] using (hs _ c ⟨hx, hz, hw, hp, .rfl, hc⟩).sub hc
  intro C hC
  filter_upwards [hp, he hC] with i hp he'
  simp only [abs_norm, abs_one, mul_one] at *
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le), inv_mul_le_iff₀ hp.1,
    mul_comm] at he'

end

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Desk Branching.Ultra SmoothBranching.Ultra Filter Topology Branching.Ha SmoothBranching.Ha Ha.Extension Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}

local notation "Ch" => Ground (EAlg.Ten ℝ)

/-! ## Pairing a shot

After pure playback we extend through the common rim into E.
The extension theorem works at a high but finite level; we use
`sound`. This step also at nonzero detuning: damping then enters
the I equation, but not on the rim.
-/

section

open Set

lemma pitch_large (h : θ.Valid) : 1000000 ≤ θ.pitch := by
  have := S_large h
  unfold Turf.pitch Turf.sound Turf.cash
  omega

lemma range_high (h : θ.Valid) : Range θ (θ.sound + 100) := by
  have := S_large h
  constructor <;> unfold Turf.sound <;> omega

lemma range_sound (h : θ.Valid) : Range θ θ.sound :=
  ⟨(pitch_large h).trans pitch_le_sound, by have := (range_high h).2; omega⟩

private lemma xt_large (h : θ.Valid) : 10000 ≤ θ.xt := by
  have := S_large h
  unfold Turf.xt
  omega

lemma rim [Cusp.Engine] [RegAPI] [He.DampAPI] {τ : Take θ} (h : τ.On) :
    ZeroRim (τ.setup.shrink.F τ.u) := by
  rw [← h.shrink]
  obtain ⟨r, hr⟩ := h.sound
  obtain ⟨C, _, hg⟩ := Rg_ws (E := EAlg.Ten ℝ) 5
  have hw : WS 5 1 univ τ.u (C * r) := by
    have hw := hg (Iso_rg (j := 1) hr ((by decide : 7 ≤ 1000000).trans
      (range_sound h.valid).1)) h.per
    norm_num at hw
    exact hw
  have ht : WS 4 0 univ τ.u.dt (C * r) :=
    WS_dt (WS_of_le hw (by norm_num) le_rfl)
      (h.smooth.of_le (by have := xt_large h.valid; omega)) .univ
  intro t x hx
  have hc : x ∈ Ha.cube := mem_closedBall_zero_iff.mpr
    ((norm_le_rad x).trans (hx.2.trans (by norm_num)))
  have hp : τ.damp.pad x = 0 := by
    by_contra hn
    have hs : rad x < 0.120 := h.studio.pad ⟨subset_tsupport _ hn, hc⟩
    exact (lt_irrefl _) (hx.1.trans_lt (hs.trans (by norm_num : (0.120 : ℝ) < 0.123)))
  have e := (h.studio.damp.est (E := EAlg.Ten ℝ) h.pos τ.damp.real).supp τ.k (WS_apply hw (mem_univ t))
    (WS_apply ht (mem_univ t)) hp
  have eqn := h.zero t (x := x) hx.2
  rwa [Take.F, Pi.add_apply, Pi.add_apply, He.Damp.op_eq, He.Damp.paint_apply,
    Pi.smul_apply, e, smul_zero, add_zero] at eqn

lemma iso_of_le {u : Ch} {j k : ℕ} (hle : j ≤ k) :
    (Iso k univ).mem u → (Iso j univ).mem u :=
  Exists.imp fun _ hu => Iso_of_le hu hle

def pair (s : Run θ) : Pair := ⟨⟨s.east, s.xi, s.u⟩, s.v⟩

lemma unify [Cusp.Engine] [RegAPI] [He.DampAPI] [Coupling]
    {s : Run θ} (h : s.On) (hc : Cipher s.setup s.east ⊤ s.P)
    {k : ℕ} (hk : θ.pitch ≤ k) (hb : Base θ s.cap s.P k (pair s)) :
    s.Union ⊤ θ.pitch where
  cipher := hc
  studio := { hb.safe.studio with setup := hc.east }
  period := hb.safe.periodic
  canon := hb.canon
  iso := iso_of_le hk hb.safe.iso
  per := hb.safe.per
  pairing := by
    have hle : 100 ≤ k := le_trans (by decide) ((pitch_large h.valid).trans hk)
    exact Coupling.pairing
      { hc with west := hc.west.of_le le_top, east := hc.east.of_le le_top }
      { hb.safe.studio with setup := hc.east.of_le le_top }
      (iso_of_le hle hb.iso) (iso_of_le hle hb.safe.iso)
      h.period hb.safe.periodic h.studio.good hb.transfer (rim h)

end

/-! ## Raw shots -/

private lemma admits {s : Console θ} {τ : Take θ}
    {g : s.cmd.rack.nodes → ℝ} (hl : Pure.Legal s.toTake τ.k g)
    (ht : τ.tune s.cmd.rack = fun i => -(g i ^ 2)) (hn : 0 ≤ θ.Λ * s.P) :
    s.cmd.rack.Admit θ s.P τ.k τ.I := by
  have he (i) (hi : i ∈ s.cmd.rack.nodes) :
      |s.cmd.rack.detune τ.I i| ≤ ‖g‖ ^ 2 := by
    change |τ.tune s.cmd.rack ⟨i, hi⟩| ≤ _
    rw [ht, abs_neg, abs_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm g ⟨i, hi⟩) 2
  rcases hl with ⟨_, rfl⟩ | ⟨hk, hl⟩
  · rw [norm_zero] at he
    exact ⟨0, le_rfl, by rw [zero_mul]; positivity, fun _ => rfl, he⟩
  · exact ⟨_, norm_nonneg _, hl, fun e => ((zero_lt_one.trans_le hk).ne' e).elim, he⟩

private lemma slip_nonneg {s : Console θ} {x : Feed} (h : x.Range s) (i) :
    0 ≤ x.slip i := by
  rcases h with h | h
  · rw [h.2]; exact le_rfl
  · exact (h.2 i).1

private lemma iso_near {k : ℕ} {u : Ch} {v : Hy Ch}
    (h : v - u ≺₀g[Iso k Set.univ] 1) : Near (𝓝 u) v :=
  near_pi.mpr fun t => near_pi.mpr fun x =>
    GBound.deskNear.mp (h.map (.of_forall fun _ hi => Iso_eval hi (Set.mem_univ t) x))

private lemma limit_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {u : E} {v : Hy E}
    (hb : v ≲g[p] 1) (h : v - u ≺₀g[p] 1) :
    p.mem u := by
  have hh := hp.evValid.sub hb h.bound
  simp only [sub_sub_cancel] at hh
  exact hh.mem.exists.choose_spec

namespace Head

section

variable {s : Console θ} {n r : ℕ} (a : Head s n r)

def feed (x : Feed) (z : Volts s.board) : Input :=
  ⟨x.east, (x.recipe.blend z).2.1, (a.west x z).u⟩

def run (x : Feed) (z : Volts s.board) : Run θ where
  toTake := a.west x z
  cap := s.cap
  east := x.east
  xi := (a.feed x z).ξ
  v := extend s.cap s.v (a.feed x z)

def raw (plant : Plant θ) (x : Feed) (z : Volts s.board) : Shot θ n s.board where
  toRun := a.run x z
  site := plant (a.run x z) (face s x z)
  cmd := face s x z
  delta := a.coef x z
  z := z

end

namespace Active

open Set

variable [Cusp.Engine] [Tracks] [Gear.Climate]
variable {d : Desk θ} {a : Head d.base d.n d.r} (h : a.Active d)
include h

lemma studio (k : ℕ) : StudioE d.base.east d.base.xi d.base.cap d.base.v k d.base.P :=
  { h.safe.union.studio with setup := h.safe.union.cipher.east.of_le le_top }

lemma east [API] [Coupling] : Base θ d.base.cap d.base.P θ.sound (pair d.base.toRun) := by
  have he := h.safe.union
  have hb := h.safe.tuned
  have hp := pitch_large h.safe.valid
  have ht := Coupling.transfer (P := d.base.P) (by
    simpa only [Nat.cast_ofNat] using h.studio 100)
    (iso_of_le (le_trans (by decide) (hp.trans pitch_le_sound)) hb.sound)
    (iso_of_le (le_trans (by decide) hp) he.iso) he.pairing
  have hb' (k : ℕ) (hle : k ≤ θ.sound) (hv : (Iso k univ).mem d.base.v) :
      Base θ d.base.cap d.base.P k (pair d.base.toRun) :=
    ⟨⟨h.studio k, h.safe.guard, hv, he.per, he.period⟩, ht, he.canon,
      iso_of_le hle hb.sound, hb.period⟩
  refine hb' _ le_rfl ?_
  exact iso_of_le (Nat.add_sub_cancel _ _).ge
    (API.high (b := pair d.base.toRun) (range_high h.safe.valid)
      (hb' _ (hp.trans pitch_le_sound) (iso_of_le hp he.iso))
      (h.studio _).setup (iso_of_le (by
        have := S_large h.safe.valid
        unfold Turf.sound
        omega) h.high_base))

section

variable {x : Hy Feed} {z : Hy (Volts d.B)} (hx : d.Variant x) (hz : ‖z‖ ≺₀ 1)

include hx hz in
lemma feed_close : Close d.base.P θ.sound (pair d.base.toRun).toInput (a.feed x z) where
  keys := hx.east.keys
  right := hx.cipher.mono fun i => i.east.of_le le_top
  valid := (hx.recipe.routed.and hx.east.keys).mono fun ⟨r, k⟩ => k.valid (r.blend z).valid
  periodic := (h.solution hx hz).mono fun i => i.period ▸ i.on.period
  wires := (hx.east.of_le (by have := sound_sub h.safe.valid; omega)).wires
  xi := (hx.blend h.safe hz).deskS.deskF
  u := (h.near hx hz).image.deskF.map
    (.of_forall (fun _ hr => Iso_of_le hr (by have := sound_sub h.safe.valid; omega)))

include hx hz in
lemma cast : Ev ((a.raw d.plant x z).Cast d.base x) := by
  filter_upwards [h.solution hx hz, hx.east.keys] with _ hs hk
  refine
    { period := hs.period
      cut := hs.cut
      damp := hs.damp
      cap := rfl
      job := rfl
      kit := rfl
      device := rfl
      board := ?_
      scene := hs.on.shrink.trans (congrArg Setup.shrink hs.setup)
      east := rfl
      k := hs.freq
      rates := hs.rates
      slip := rfl
      tilt := rfl
      tape := ?_
      xi := rfl
      knobs := rfl
      zero := ?_ }
  · change Stab.board d.base.cmd.job (x.east.cells (a.west x z).P) d.base.cmd.device.rows = _
    rw [hs.period, ← hk.cells]
    rfl
  · have ht := hs.tape
    simp only [port, Recipe.wind_spool] at ht
    exact ht
  · intro i hi
    change (a.west x z).tune d.base.cmd.rack ⟨i, hi⟩ + _ = _
    rw [hs.tune]
    exact neg_add_cancel _

variable [API] [Coupling]

include hx hz in
lemma close : d.base.Close (a.raw d.plant x z).toConsole where
  near := h.near hx hz
  v := (API.extend_close (range_sound h.safe.valid) h.east (h.feed_close hx hz)).2.map
    (.of_forall fun _ hi => Iso_of_le hi (by have := pitch_sound h.safe.valid; omega))
  cap := .of_forall rfl
  east := hx.east
  job := .of_forall rfl
  kit := .of_forall rfl
  device := .of_forall rfl
  xi := (hx.blend h.safe hz).deskS.deskF
  knobs := (hx.blend h.safe hz).deskS.deskS
  slip := by simp only [h.safe.cold.2.1, sub_zero]; exact hx.slip
  tilt := by simp only [h.safe.cold.2.2, sub_zero]; exact hx.tilt

lemma exact_center :
    a.raw d.plant (d.base.center d.recipe) 0 = ⟨d.base, 0, 0⟩ := by
  let x₀ := d.base.center d.recipe
  have ec : x₀.recipe.blend (0 : Volts d.B) = d.base.input :=
    (Recipe.blend_zero _).trans h.safe.seed
  have ef : face d.base x₀ 0 = d.base.cmd := by
    rw [face, ec]
    rfl
  have ep : a.feed x₀ 0 = (pair d.base.toRun).toInput := by
    rw [feed, ec, h.center.1]
    rfl
  have er : a.run x₀ 0 = d.base.toRun := by
    have ev : extend d.base.cap d.base.v (pair d.base.toRun).toInput = d.base.v :=
      API.extend_eq (b := pair d.base.toRun) (range_sound h.safe.valid) h.east
    rw [run, ep, ev, h.center.1]
    rfl
  rw [raw, er, ef, ← h.safe.site, h.center.2]

variable [RegAPI] [He.DampAPI]

include hx hz in
lemma air : Ev (a.raw d.plant x z).OnAir := by
  filter_upwards [h.cast hx hz, h.high hx hz, h.solution hx hz, hx.recipe.routed,
      (API.extend_close (range_sound h.safe.valid) h.east (h.feed_close hx hz)).1,
      hx.cipher, hx.range, (h.halo hx hz).legal] with _ hc hu hs hr hb he hf hl
  refine
    { on := hs.on
      high := hu
      union := unify hs.on ?_ (by
        have := pitch_sound h.safe.valid
        exact show θ.pitch ≤ θ.sound - 1000 by omega) ?_
      nonneg := slip_nonneg hf
      off := (hr.blend z).off
      zero := hc.zero
      admit := ?_ }
  · rw [hc.period]
    change Cipher (a.west x z).setup x.east ⊤ d.base.P
    rw [hs.setup]
    exact he
  · rw [hc.period]
    exact hb
  · rw [hc.period]
    rw [← hs.freq] at hl
    exact admits hl hs.tune (power_nonneg h.safe.valid h.safe.tuned.pos)

lemma air_base : d.base.OnAir := by
  obtain ⟨_, g⟩ := (h.air h.safe.center (z := 0) (by simp only [norm_zero]; exact .zero)).exists
  rw [h.exact_center] at g
  exact g

include hx hz in
lemma flow : d.Flow x (a.raw d.plant x z).read (a.raw d.plant x z) where
  variant := hx
  cast := h.cast hx hz
  site := .of_forall rfl
  read := .of_forall rfl
  air := h.air hx hz
  close := h.close hx hz
  delta := h.coef hx hz
  z := hz

variable [WiringAPI]

include hx hz in
lemma following :
    MR.Following d.base.toRun d.base.cmd (a.run x z) (face d.base x z) := by
  obtain ⟨_, hw⟩ := h.safe.wired
  exact (h.close hx hz).following h.safe.tuned.on h.safe.union hw.period hw.depth (h.air hx hz)

include hx hz in
lemma read [MR.MeterAPI] : ‖(a.raw d.plant x z).read‖ ≺₀ 1 := by
  obtain ⟨_, hw⟩ := h.safe.wired
  apply near_nil.mp
  have e := hw.read_tends h.safe.tuned.on h.safe.union rfl (h.close hx hz) (h.air hx hz)
  have ee : (fun i : d.B => d.base.outputs i) = 0 := funext h.safe.readings
  rwa [ee] at e

end

/-! ## Cube bounds -/

variable [API] [Coupling]

section

variable {b : Hy Ultra.Box} {x : HC Feed} {z : HC (Volts d.B)}
variable (hx : d.Panel b x) (hz : Sparks b z)

include hx hz

lemma cube_east : (a.run x z).v ≲g[(Iso θ.pitch univ).box b] 1 := by
  have hs : θ.sound ≤ θ.S - 100 := (sound_sub h.safe.valid).trans
    (Nat.sub_le_sub_left (by decide) _)
  have hw := size_of_small Setup.iso_valid (h.studio θ.sound).setup.iso
    (hx.first.east.of_le (by omega)).wires
  let : AddCommGroup (ℕ → Ground Setup.Wire) := inferInstance
  have hv := API.extend_box (range_sound h.safe.valid) h.east
    (z := a.feed x z)
    (fun _ i => h.feed_close (hx.variant i) (hz.small i))
    (hx.dim.mono fun i => i.trans (by decide))
    ((hw.const_box Setup.iso_valid.evValid b).box_congr
      (hx.east.mono fun i _ j => congrArg Setup.wires (i j).symm))
    ((h.image hx hz).boxF.map
      (.of_forall fun _ g f hf => Iso_of_le (g f hf) hs))
    (hx.blend h.safe hz).boxS.boxF
  exact hv.map (.of_forall fun _ g f hf =>
    Iso_of_le (g f hf) (by have := pitch_sound h.safe.valid; omega))

lemma cube_pose : (a.raw d.plant x z).pose ≲g[(Shot.focus θ).box b] 1 :=
  .boxPair ((Gauge.ofNorm_valid.prod Gauge.ofNorm_valid).prod (Entry.gauge_valid _))
    ((Take.brightness_valid _).prod Iso_valid)
    (.boxPair (Gauge.ofNorm_valid.prod Gauge.ofNorm_valid) (Entry.gauge_valid _)
      (.boxPair Gauge.ofNorm_valid Gauge.ofNorm_valid (h.delta hx hz) hz.cube)
      (.boxPair (Page.gauge_valid _) (slotGauge_valid.prod dialGauge_valid)
        (h.tape hx hz) (hx.blend h.safe hz).boxS))
    (.boxPair (Take.brightness_valid _) Iso_valid (h.image hx hz) (h.cube_east hx hz))

lemma cube_read [RegAPI] [He.DampAPI] [WiringAPI] [MR.MeterAPI]
    (hf : Flat b x) : (a.raw d.plant x z).read ≲g[Gauge.ofNorm.box b] 1 := by
  obtain ⟨_, hw⟩ := h.safe.wired
  have hc := (hx.blend h.safe hz).boxS
  have hg : MR.CubeTest d.base.toRun d.base.cmd b θ.pitch (a.run x z) (face d.base x z) :=
    { dim := hx.dim
      vertices := fun _ i => h.following (hx.variant i) (hz.small i)
      slip := fun _ i => ev_at.mp hf _ i
      east := fun _ i => ev_at.mp hx.east _ i
      depth_le := hw.depth
      u := (h.image hx hz).boxF.map
        (.of_forall fun _ g f hf => Iso_of_le (g f hf) (pitch_S h.safe.valid))
      v := h.cube_east hx hz
      xi := fun n i => (viaN hx.dim).mp ((hc.boxF.boxElt n).boxElt i)
      knobs := fun i _ => (viaN hx.dim).mp (hc.boxS.boxElt i)
      tilt := fun i _ => (viaN hx.dim).mp (hx.socket.boxS.boxS.boxElt i) }
  exact viaN_pi (fun i => (hw.arms h.safe.tuned.on h.safe.union).box hg i.prop)

end

/-! ## Through the extension and the meters

Still matching normalized secants to genuine linearized plays.
-/

variable {x : Hy Feed} {z w : Hy (Volts d.B)} {δ : Hy ℝ} {c : Volts d.B}

private lemma follow_hit {g : Song θ} {v : Ch} (s : Sweep d x z w δ c)
    (hh : d.base.Hit d.base.cmd (d.recipe.blade d.B c) g v)
    (ht : d.base.dtune d.base.cmd.rack g.u = 0)
    (hp : Pure.pins a.probe (0, g.body) = d.recipe.jolt d.r c) :
    Near (𝓝 g.u) (δ⁻¹ • ((a.run x w).u - (a.run x z).u)) ∧
    Near (𝓝 v) (δ⁻¹ • ((a.run x w).v - (a.run x z).v)) := by
  let e := (g.u, (d.recipe.blade d.B c).2.1)
  let p : Hy Dir := δ⁻¹ • ((a.feed x w).point - (a.feed x z).point)
  have hx := s.panel h.safe
  have pb : p ≲g[gauge θ.sound] 1 :=
    .deskPair Iso_valid slotGauge_valid
      ((h.drift s).map (.of_forall fun _ hi =>
        Iso_of_le hi (by have := sound_sub h.safe.valid; omega)))
      (s.edge slotGauge_valid (y := (a.feed x (arc z w)).ξ) (hx.blend h.safe s.sparks).boxS.boxF)
  have pc : p - e ≺₀g[gauge θ.sound] 1 :=
    .deskPair Iso_valid slotGauge_valid (h.track s hh ht hp) (s.pulse h.safe).deskS.deskF
  have pnu : Near (𝓝 e.1) p.1 := iso_near pc.deskF
  have pn : Near (𝓝 e) p := pnu.prodMk (near_slots (x := p.2) (a := e.2) pc.deskS)
  have pm := limit_mem (Iso_valid.prod slotGauge_valid) pb pc
  have hdu : (Iso θ.sound univ).mem g.u := pm.imp fun _ hi => hi.1
  have hl : 100 ≤ θ.sound := le_trans (by decide) (range_sound h.safe.valid).1
  have hdv : (Iso 100 univ).mem v :=
    iso_of_le (by have := xt_large h.safe.valid; omega) hh.east.smooth
  have he := Coupling.tangent (P := d.base.P)
    (by simpa only [Nat.cast_ofNat] using! h.studio 100) (iso_of_le hl h.safe.tuned.sound)
    (iso_of_le hl h.east.safe.iso) (iso_of_le hl hdu) hdv h.safe.union.pairing hh.east.variation
  have hr : Response d.base.cap (pair d.base.toRun) e v := ⟨he, hh.east.canon, hh.east.per, hdv⟩
  have hrng := range_sound h.safe.valid
  have q := API.secant hrng h.east (h.feed_close s.variant s.right)
    (h.feed_close s.variant s.left) (.of_forall rfl) pb pn
  rw [API.tangent_unique hrng h.east pm hr] at q
  exact ⟨pnu, q⟩

variable [RegAPI] [He.DampAPI] [WiringAPI] [MR.IsoAPI] [MR.MeterAPI]

private lemma sweep (s : Sweep d x z w δ c) :
    Near (𝓝 c) (δ⁻¹ • ((a.raw d.plant x w).read - (a.raw d.plant x z).read)) := by
  obtain ⟨_, hw⟩ := h.safe.wired
  obtain ⟨g, v, hh, ht, hp, ho⟩ := h.matched c
  have hn := h.follow_hit s hh ht hp
  have hu := MR.IsoAPI.of_pointwise (hw.depth.trans (pitch_S h.safe.valid)) (h.drift s)
    (fun t => near_pi.mp (near_pi.mp hn.1 t))
  have hv := MR.IsoAPI.of_pointwise hw.depth
    (s.edge Iso_valid (y := (a.run x (arc z w)).v) (h.cube_east (s.panel h.safe) s.sparks))
    (fun t => near_pi.mp (near_pi.mp hn.2 t))
  let e := (d.recipe.blade d.B c).2
  have hx := (s.pulse h.safe).deskS
  have hξ : Near (𝓝 e.1) (δ⁻¹ • ((a.run x w).xi - (a.run x z).xi)) :=
    near_slots hx.deskF
  have hk (i) : Near (𝓝 (e.2 i))
      ((δ⁻¹ • ((face d.base x w).knobs - (face d.base x z).knobs)) i) :=
    near_dial hx.deskS i
  refine near_pi.mpr fun i => ?_
  rw [← ho i]
  exact (hw.arms h.safe.tuned.on h.safe.union).secant
    (h.following s.variant s.left) (h.following s.variant s.right)
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
    hu hv hξ (fun j _ => hk j) i.prop

lemma law_raw (e : d.deck.raw = a.raw d.plant) : d.RawLaw where
  center := by rw [e]; exact h.exact_center
  raw hx hz := by
    rw [e]
    exact ⟨.of_forall rfl, h.read hx hz, h.flow hx hz⟩
  cube hx hz := by
    rw [e]
    exact ⟨h.cube_pose hx hz, h.cube_read hx hz⟩
  secant {x} _ _ hx hz hw := by
    rw [e]
    exact sweep_test hx (fun z => (a.raw d.plant x z).read) hz hw fun _ _ => h.sweep

end Active
end Head
end

section
open SmoothBranching SmoothBranching.Stab

open Desk Branching.Ultra SmoothBranching.Ultra Filter

variable {θ : Turf}

/-! ## Final solve

For the requested readings. Use that differences approximate the
identity on sufficiently small balls.
-/

section

open Metric

variable {E : Type*} [NormedAddCommGroup E]

def seek (f : E → E) (y : E) : E :=
  Classical.epsilon fun z => z ∈ closedBall 0 (2 * ‖y - f 0‖) ∧ f z = y

variable [NormedSpace ℝ E] [CompleteSpace E]

lemma seek_spec (f : E → E) (y : E)
    (hf : ApproximatesLinearOn f (.id ℝ E) (closedBall 0 (2 * ‖y - f 0‖)) (1 / 2)) :
    seek f y ∈ closedBall 0 (2 * ‖y - f 0‖) ∧ f (seek f y) = y := by
  let g : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse :=
    ⟨id, 1, by simp, fun _ => rfl⟩
  refine Classical.epsilon_spec (p := fun z => z ∈ closedBall 0 (2 * ‖y - f 0‖) ∧ f z = y) ?_
  refine hf.surjOn_closedBall_of_nonlinearRightInverse g ?_ .rfl ?_
  · positivity
  · rw [mem_closedBall, dist_eq_norm]
    simp only [g, NNReal.coe_one, inv_one, NNReal.coe_div, NNReal.coe_ofNat]
    linarith only

lemma found {f : Hy (E → E)} (hf : ‖f 0‖ ≺₀ 1)
    (hs : ∀ z w : Hy E, (‖z‖ ≺₀ 1) → (‖w‖ ≺₀ 1) →
      ‖f w - f z - (w - z)‖ ≺₀ ‖w - z‖)
    {y : Hy E} (hy : ‖y‖ ≺₀ 1) :
    ‖seek f y‖ ≺₀ 1 ∧ Ev (f (seek f y) = y) := by
  have he : ‖y - f 0‖ ≺₀ 1 := by
    apply near_nil.mp
    simpa using (near_nil.mpr hy).sub (near_nil.mpr hf)
  have small {z : Hy E} (hz : Ev (z ∈ closedBall 0 (2 * ‖y - f 0‖))) :
      ‖z‖ ≺₀ 1 :=
    (Bound.of_at 2 (by simpa using hz)).trans_little he
  have ha : Ev (ApproximatesLinearOn f (.id ℝ E) (closedBall 0 (2 * ‖y - f 0‖)) (1 / 2)) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    simpa using hs z w (small hz) (small hw) (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨small (ha.mono fun hi => (seek_spec _ _ hi).1),
    ha.mono fun hi => (seek_spec _ _ hi).2⟩

end

variable {d : Desk θ}

def gaugeRead (d : Desk θ) (x : Feed) (z : Volts d.B) := (d.deck.raw x z).read

variable [Cusp.Engine]

lemma find_z (h : d.RawLaw) {x : Hy Feed} (hx : d.Variant x)
    {y : Hy (Volts d.B)} (hy : ‖y‖ ≺₀ 1) :
    ‖seek (gaugeRead d x) y‖ ≺₀ 1 ∧
      Ev (gaugeRead d x (seek (gaugeRead d x) y) = y) :=
  found (f := gaugeRead d x)
    (h.raw hx (z := 0) (by simp only [norm_zero]; exact .zero)).2.1
    (fun _ _ => h.secant hx) hy

omit [Cusp.Engine] in
private lemma tiny {r : Hy ℝ} : r ≺[.base] 1 ↔ r ≺₀ 1 :=
  Budget.strict_base.trans little_one_iff.symm

lemma resolve (h : d.RawLaw) (e : d.deck.solve = fun x => seek (gaugeRead d x)) :
    d.Resolve where
  small hx hy := by
    unfold Deck.play
    rw [e]
    exact find_z h hx hy
  cube {b x y} hx hf hy := by
    rw [e]
    let u : HC (Volts d.B) := seek (gaugeRead d x) y
    have hu : TinyVertices .base b u :=
      fun i hi => tiny.mpr (find_z h (hx.variant hi) (hy.small hi)).1
    have hg : gaugeRead d x u ≲g[Gauge.ofNorm.box b] 1 := by
      refine hy.cube.box_congr (ev_at.mpr fun i hi => ?_)
      exact (find_z h (hx.variant hi) (hy.small hi)).2.mono fun e => e.symm
    have hc : CubeBound .base b (gaugeRead d x) := by
      intro z hz hn
      have hs : Sparks b z :=
        ⟨fun hi => tiny.mp (hz _ hi), (viaN hx.dim).mpr (Budget.bound_base.mp hn)⟩
      exact Budget.bound_base.mpr ((viaN hx.dim).mp ((h.cube hx hs).2 hf))
    refine (viaN hx.dim).mpr (Budget.bound_base.mp
      (cube_arg hx.dim hc hu (Budget.bound_base.mpr ((viaN hx.dim).mp hg)) ?_))
    intro i hi z hz
    apply Budget.bound_base.mpr
    apply Bound.of_at 2
    simp only [abs_norm]
    exact h.secant_clip (hx.variant hi) (tiny.mp hz) (tiny.mp (hu i hi))

/-! ## Package the result -/

variable [Tracks] [Gear.Climate] [PureAPI]
variable [Ha.Extension.API] [Ha.Extension.Coupling]
variable [Ground.RegAPI] [He.DampAPI] [WiringAPI] [MR.MeterAPI] [MR.IsoAPI]

theorem make_ready (s : Console θ) (n r : ℕ) (c : Recipe) (plant : Plant θ)
    (hs : Equipped s n r c plant) :
    ∃ deck, Desk.Ready ⟨s, n, r, c, plant, deck⟩ := by
  obtain ⟨a, ha⟩ := Head.start ⟨s, n, r, c, plant, default⟩ hs
  let d' : Desk θ :=
    ⟨s, n, r, c, plant, a.raw plant, fun x => seek (fun z => (a.raw plant x z).read)⟩
  have ha' : a.Active d' := ⟨hs, ha.law, ha.matched⟩
  have h : d'.RawLaw := ha'.law_raw rfl
  have hd : d'.Ready := ⟨hs, ha'.air_base, h, resolve h rfl⟩
  exact ⟨d'.deck, hd⟩

attribute [local instance] service

public theorem make_desk : DeskMaker where
  make := make_ready _ _ _ _ _
  equipped h := Ready.equipped h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Solver.make_desk

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Solver
