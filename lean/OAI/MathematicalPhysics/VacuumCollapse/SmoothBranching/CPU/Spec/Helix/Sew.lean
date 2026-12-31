module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac

/-!
# Output quality

Canonical kernels, including the dark sensor's merged matrix, are
propagated across one wire and summed. We divide out the deliberate
loss of dark insertion before comparing to a slightly tinted version
of the ideal propagation; then cancel gain errors with the two
polarizers.

Sensor order accounting: all big-O's in subpower budget; costs in
units of ι.
* Actual sensor mass is order-1 (cost 1) and prescribed to give zero
  background after including the first moment (to cost 1.8).
* On positive helicity and after taking out this common scale, the
  sensor contributes its phase read cost 0.4. This pairs with 0.4 of
  transmission phase errors for a total 0.8 after removing scale.
* Negative helicity phases can open up one polarizer to cost 0.4; we
  get 0.8 from their product even if the sensor alone would transmit
  background at full strength.
* No other losses: number of spans is standard at YY. Same argument
  on unsensed wires (zero reader; no scale loss).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.UPar

open Ultra Param Cal Code Stab Pass Shine Matrix
open EAlg (Ten SymIx)
open Pulp (seed)
open Pass.Paint (ideal pair)

open scoped Matrix.Norms.Elementwise

/- This is internal to one synthesis construction; work under a common
bundle of earlier contracts (including some that matter only later).
Instances are assembled at project roots.
-/

set_option linter.unusedSectionVars false

@[upar_def] def sand : Hy ℝ := 0.4 * ι
@[upar_def] def dust : Hy ℝ := 0.8 * ι

theorem d0 : Ev (0 ≤ dust) := by upar

theorem twice : Ev (dust ≤ sand + sand) := by upar

theorem speck : Ev (0 ≤ sand) := by upar

private theorem paint : Ev (dust ≤ paintGain) := by upar

/-! ## Feeding kin -/

section
open scoped Ultra.LocalTactic
variable [Scale]

theorem kin_feed {f g : Hy (ℕ → Proc)} {x y : Hy (Ten ℂ)} {d : Hy ℝ} {n : Hy ℕ}
    (hn : Std YY n) (hf : ∀ i : Hy ℕ, Ev (i < n) → Kin d (f i) (g i)) (hx : Kin d x y) :
    Kin d (feed f x n) (feed g y n) := by
  have l : Local YY (fun j : Hy ℕ => Ev (j ≤ n) → Kin d (feed f x j) (feed g y j)) := by
    show_local [local_kin (E := Ten ℂ) (d := d)]
  refine l.induction (fun _ => hx) ?_ n hn (.of_forall le_rfl)
  intro i _ ih e
  exact (hf i e).mv (ih (e.mono Nat.le_of_succ_le))

theorem Kin.ofReal {x y d : Hy ℝ} (h : Kin d x y) :
    Kin d (Complex.ofReal x) (Complex.ofReal y) :=
  ⟨h.src.ofReal, h.dst.ofReal, h.diff.ofReal.congr (.of_forall (Complex.ofReal_sub ..))⟩

end

theorem feed_loss (f g : ℕ → Proc) (z : ℂ) (k : ℕ)
    (e : f k = z • g k) (elsewhere : ∀ i ≠ k, f i = g i)
    (x : Ten ℂ) (n : ℕ) :
    feed f x n = (if k < n then z else 1) • feed g x n := by
  induction n with
  | zero => simp [feed]
  | succ n ih =>
    rw [feed, feed, ih, mulVec_smul]
    obtain rfl|ne := eq_or_ne n k
    · simp [e, smul_mulVec]
    · rw [elsewhere n ne]
      congr 1
      split <;> split <;> first | rfl | omega

/-! ## Jacobian stability at logic

At a logic gate the central patch Jacobian is the quotient of
chart-output and phase-input determinants in absolute value.
The latter matrix uses one row from each ingress chart.
-/

namespace Splice
open scoped Ultra.Grow
open FacePatch FaceJac Filter Topology

def inbox (u : Hinge) := jacmat u.U u.mark
def plate (f : Face) := jacmat f.chart f.center
def outbox (u : Hinge) := plate (u.arm none)

variable {u v : Hy Hinge}

theorem peg (h : Hinge.Logic u) : Peg (inbox u).det := by
  unfold Peg inbox
  simp only [Real.norm_eq_abs]
  ugrow [h.det]

theorem diff {f : Hy (V 4 → V 4)} {x : Hy (V 4)} (h : JetAt small J 1 f x) :
    Ev (DifferentiableAt ℝ f x) :=
  (h.of_le one_le_J).cd.mono fun c => c.differentiableAt (by simp)

theorem row (h : Hinge.Logic u) (i : Hy (Fin 4)) :
    Ev (plate (u.arm (some i)) (Fin.succ 0) = inbox u i) := by
  filter_upwards [h.center_in, (h.arm_in i).chart_diff.center, diff h.U.center] with _ e c d
  unfold plate inbox
  rw [e] at c ⊢
  ext
  rw [jacmat_apply, jacmat_apply, ← pd_apply c, ← pd_apply d]
  simp only [Face.chart_label, Hinge.U]

theorem formula (h : Hinge.Logic u) :
    Ev (|(outbox u).det * (inbox u).det⁻¹| = u.jac 0) := by
  filter_upwards [h.center_out, h.U_zero,
      (h.left.germ (p := fun x => u.point (u.U x) = x)).center,
      diff h.U.center, diff h.patch.center, (peg h).ne]
    with _ e z l du dp ne
  have g : (u.patch ∘ u.U) =ᶠ[𝓝 u.mark] (u.arm none).chart :=
    l.mono fun x hx => congrArg _ hx
  have eq : jacmat (u.patch ∘ u.U) u.mark = outbox u := by
    unfold outbox plate
    rw [e]
    unfold jacmat pd
    rw [g.fderiv_eq]
  rw [← z] at dp
  rw [jacmat_comp dp du, z] at eq
  rw [← eq, det_mul, mul_assoc]
  change |_ * ((inbox u).det * _)| = _
  rw [mul_inv_cancel₀ ne, mul_one, Hinge.jac, fderiv_det_eq]

variable [Scale] [Fact Scale.Ok]

theorem drift {f g : Hy Face} (h : NearFace f g 0.8)
    (hf : SharpFace f) (hg : SharpFace g) : Kin dust (plate f) (plate g) := by
  have near := h.center_small (Scale.Ok.strict_rpow Fact.out (.const _) (by upar))
  have gap := ((h.chart.center.of_le (j := 0 + 1) (by upar)).jacmat_sub hf.chart_cd1.center
    (hg.chart_cd1.halo near)).val
  have lip := halo_lipschitz (fun _ hw => (hg.jac_chart (by upar)).halo hw)
    near (z := g.center) (by simp only [sub_self, norm_zero]; ugrow [])
  have d := lim_trans gap ((lip.mono level_le_sub).trans h.center)
  exact Kin.make d0 (Cap.cost hg.bound_chart.center) ((Cost.of_bound d).mono (by upar))

theorem det_kin {x y : Hy (Matrix (Fin 4) (Fin 4) ℝ)} (h : Kin dust x y) :
    Kin dust x.det y.det := by
  have a : ‖x‖ ≲[sub] 1 := by simpa only [Real.rpow_zero] using h.src.bound
  have b : ‖y‖ ≲[sub] 1 := by simpa only [Real.rpow_zero] using h.dst.bound
  refine Kin.make d0 (.of_one ?_) (.of_bound ?_)
  · simp only [Real.norm_eq_abs]
    ugrow [det_bound b]
  · simp only [Real.norm_eq_abs]
    ugrow [FaceJac.det_sub h.diff.bound a b]

theorem mag {x y : Hy ℝ} (h : Kin dust x y) : Kin dust |x| |y| :=
  Kin.make d0 (h.dst.of_norm_le (.of_forall (by simp)))
    (h.diff.of_norm_le (.of_forall (abs_abs_sub_abs_le_abs_sub ..)))

theorem stable (l : Hinge.Logic u) (r : Hinge.Logic v)
    (out : NearFace (u.arm none) (v.arm none) 0.8)
    (inn : ∀ i : Hy (Fin 4), NearFace (u.arm (some i)) (v.arm (some i)) 0.8) :
    Kin dust (u.jac 0) (v.jac 0) := by
  have a : Kin dust (outbox u) (outbox v) := drift out l.arm_out r.arm_out
  have b : Kin dust (inbox u) (inbox v) := by
    refine Kin.pi (x := inbox u) (y := inbox v) fun i => ?_
    exact (Kin.app (x := plate _) (y := plate _)
      (drift (inn i) (l.arm_in i) (r.arm_in i)) (Fin.succ 0)).congr (row l i) (row r i)
  exact (mag ((det_kin a).mul ((det_kin b).inv (peg l) (peg r)))).congr (formula l) (formula r)

end Splice

variable [Built] [Device] [Program] [Bench] [Stock] [Scope]
variable [Colors] [Flags] [Ink] [Paint] [Shapes] [Pulp] [Wind]
variable [BuiltOK] [ColorsOK] [FlagsOK] [KickOK] [Quad.KernelOK] [PaletteOK]
variable [ShapesOK] [PulpOK] [WindOK]
variable [Dock] [Boost] [DeviceOK] [ProgramOK]
open Boost (gainN)
variable [Annual] [AnnualOK] [Schedule] [WriterMap] [ScheduleOK]
attribute [local instance] makeTuner makePilot
variable [AnnualTuned]

variable [Scale] [Fact Scale.Ok]
variable {i : Hy ℤ} {t u : Hy Trial} {g : Hy Gate} {d : Hy Terminal}
variable {s : Hy Span} {y : Hy ℕ} {w : Hy Wire} {p : Hy Route}

/-! ## Changing tickets -/

structure Near (t u : Hy Trial) : Prop where
  src : Trial.Live t
  dst : Trial.Live u
  twist : Ev (t.Twist u (hh ^ (0.98 : ℝ)))

theorem near (hi : AliveCycle i) : Near (T i) (U i) :=
  ⟨hi.plate.aux_live, hi.live, hi.plate.aux_near⟩

namespace Near

variable (h : Near t u)
include h

theorem optic (p : Seat t s) (q : Seat u s) :
    Kin dust (ideal t s) (ideal u s) := by
  refine Kin.make d0 q.cap.cost ?_
  exact (Cost.of_bound (PaletteOK.stable p q h.twist)).mono (by upar)

theorem lens (p : Deep t g) (q : Deep u g) : Kin dust (pair t g) (pair u g) :=
  Kin.make d0 q.pair ((Cost.of_bound (PaletteOK.pair_stable p q h.twist)).mono (by upar))

theorem put (p : Seat t s) (q : Seat u s) :
    Kin dust (flag t s.src).put (flag u s.src).put :=
  Kin.make d0 (Cap.cost q.src.put) (((Cost.of_bound
    (FlagsOK.twist h.src h.dst h.twist (SocketMem.src p.1)).put)).mono (by upar))

theorem frame (p : Seat t s) (q : Seat u s) (k : Hy (Fin 2)) :
    Kin dust (frame t s k) (frame u s k) := by
  have e : Kin dust (flag t s.dst).see (flag u s.dst).see :=
    Kin.make d0 (Cap.cost q.dst.see) ((Cost.of_bound
      (FlagsOK.twist h.src h.dst h.twist (SocketMem.dst p.1)).see).mono (by upar))
  have a := h.optic p q
  have b := h.put p q
  have m : Kin dust (tt t s k) (tt u s k) := ((e.mat a).mat b).entry k k
  exact (m.inv (p.glint k) (q.glint k)).smul (a.mv (b.mv (unit_cap k).kin))

theorem raw (p : Lit t g) (q : Lit u g) (a : Hy Input) :
    Kin dust (Quad.kick (factory t.req) g (fun i => key (a i)))
      (Quad.kick (factory u.req) g (fun i => key (a i))) := by
  refine Kin.make d0 (q.raw a).cost (Cost.mono (b := dust) (a := 0.8) ?_ (by upar))
  refine (Quad.KernelOK.twist h.src h.dst h.twist p.1.gate _).trans
    (Budget.Bound.mul_right .rfl ?_)
  exact .of_le (.of_forall (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (.of_forall (keys _))

theorem jac (p : Lit t g) (q : Lit u g) : Kin dust (jac t g) (jac u g) := by
  have m := ColorsOK.twist h.src h.dst h.twist
  have sock (j : Hy (Option (Fin 4))) : Ev (.arm (.mk g j) ∈ circuit.sockets) := by
    filter_upwards [p.1] with _ gmem
    rw [Circuit.arm_mem_sockets, Circuit.mk_mem_arms]
    have e := circuit.mem_emitters.mp gmem
    exact ⟨e.1, fun _ => e.2⟩
  exact Splice.stable (((ColorsOK.good h.src.tiny).at_cycle 0).logic p.1)
    (((ColorsOK.good h.dst.tiny).at_cycle 0).logic q.1)
    (m.near (sock none) 0) (fun i => m.near (sock (some i)) 0)

theorem gamma (p : Lit t g) (q : Lit u g) : Kin dust (gamma t g) (gamma u g) :=
  ((theta_peg h.src g).cap.kin.right
      (show Ev (theta t g = theta u g) from
        h.twist.mono fun e => by unfold theta; rw [e.wave])).mul (h.jac p q)

theorem first (p : Lit t g) (q : Lit u g) (a : Hy Input) :
    Kin dust (first t g a) (first u g a) :=
  (h.gamma p q).ofReal.smul (h.raw p q a)

end Near

theorem Power.beacon (hp : Power i d) (hi : AliveCycle i) (hd : Last d) :
    Kin dust (label gainN (T i) d) (tagVec i d) := by
  obtain ⟨wt, wu⟩ := hp.wired hi
  by_cases w : Ev (d.gate.kind = .write)
  · have k := (near hi).frame (hd.plug.atBank wt) (hd.plug.atBank wu) 0
    have l : Kin dust (label gainN (T i) d) (label gainN (U i) d) := peg_M.cap.kin.smul k
    refine l.right ?_
    filter_upwards [hp, w] with _ hp w
    rw [vec_eq, Helix.beacon, ite_eq_left hp, ite_eq_left w]
  · refine (hd.cap wt).kin.right ?_
    filter_upwards [hp, ev_not.mpr w] with _ hp w
    rw [vec_eq, Helix.beacon, ite_eq_left hp, ite_eq_right w]

/-! ## Using a wire -/

abbrev Beam := Send

namespace Beam

variable (h : Beam w i y)
include h

theorem burst : Burst w.src i y := h.2
theorem path : PathMem w := h.1
theorem twist : Near (T i) (U i) := near h.burst.cycle

theorem plate : AlivePlate (cal.label i) := h.burst.cycle.plate

theorem ton : Trial.On (T i) (w.src.nextY y) := h.plate.aux_on h.burst.next

theorem uon : Trial.On (U i) (w.src.nextY y) := h.plate.on h.burst.next

theorem listed : Listed (T i) (w.src.nextY y) := h.plate.dock h.burst.next

theorem rt : Run (T i) w := ⟨h.path, h.burst.lit.2⟩

theorem ru : Run (U i) w := ⟨h.path, powered h.uon h.burst.outBank⟩

theorem dst : Wired (T i) w.dst.gate.bank := powered h.ton h.dst_bank

theorem bounds :
    Ev (70 < layout.testSlot w ∧ layout.testSlot w + 2 < layout.len w) :=
  filter_all _ => (¡BuiltOK.valid).testSlot_bounds ¡h.path

theorem label_arrive : Kin dust (label gainN (T i) w.dst) (tagVec (arrive w i y) w.dst) := by
  have r := h.receives
  have hj : AliveCycle (arrive w i y) := r.alive
  have hp : Power (arrive w i y) w.dst :=
    filter_all _ => ⟨_, ¡h.dst_bank, ¡r.active⟩
  refine (label_close h.path.dst h.dst (hp.wired hj).1 ?_ (by upar)).trans
    (hp.beacon hj h.path.dst)
  apply h.plate.aux_close hj.plate
  apply h.burst.cycle.adj
  exact (r.duration.1.mono level_le_powb).trans
    (Fact.out (p := Scale.Ok) |>.L_sub.1.mono sub_le_powb)

end Beam

def Sensed (w : Hy Wire) := Ev (layout.sensed w.dst = true)

theorem Sensed.sentry (h : Sensed w) (m : PathMem w) : Sentry w.dst.gate :=
  filter_all _ => ⟨layout.mem_terms.mp ¡m.dst, (layout.of_sensed ¡h).2⟩

theorem Beam.dt (h : Beam w i y) (hd : Sensed w) : Deep (T i) w.dst.gate :=
  ⟨hd.sentry h.path, h.dst⟩

theorem Beam.du (h : Beam w i y) (hd : Sensed w) : Deep (U i) w.dst.gate :=
  ⟨hd.sentry h.path, powered h.uon h.dst_bank⟩

abbrev Path (p : Hy Route) (i : Hy ℤ) (y : Hy ℕ) := Beam p.wire i y

namespace Path

variable (h : Path p i y)
include h

theorem route : Ev (p ∈ layout.paths) :=
  filter_all _ => layout.mem_paths.mpr ¡h.path

theorem line : Ev (Line (T i) p) := by
  have c : Ev (∀ n, n < layout.len p.wire → Clean (T i) (layout.span p n)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun e =>
      ((path_plug h.path e).atBank h.rt.2).clean
  have d : Ev (layout.sensed p.wire.dst → Duo (T i) p.wire.dst.gate) :=
    ev_imp.mpr fun hd => PaletteOK.pair_polar (h.dt hd)
  exact filter_all _ => ⟨¡BuiltOK.valid, ¡h.route, ¡c, ¡d⟩

theorem tuned : Ev (∀ n, n + 1 < layout.len p.wire →
    tilt p i n = dial gainN (T i) (layout.link p n)) := by
  filter_upwards [h.plate.recipe h.burst.next, h.route, h.path, BuiltOK.valid, h.dst_bank]
    with _ r hp hw v b n hn
  exact r _ (layout.link_mem hp hn) ((v.node_bank hw n).trans b)

omit h in
theorem blank [UIdx] (i : ℤ) {e : Link} (he : Blank (layout.role e)) : dial gainN (T i) e = 0 := by
  unfold dial
  generalize layout.role e = r at *
  cases r
  · rfl
  · rfl
  · exact (he.polar _ _ _ rfl).elim
  · exact (he.coeff _ rfl).elim
  · rfl
  · exact (he.sensor _ rfl).elim

theorem toll : Ev (weight p i (layout.len p.wire - 1) = toll gainN (T i) p) := by
  let zs : Hy (Fin 2 → Bool → ℂ) := fun j b => foil (T i) p.wire.src j b / gainN
  have pol : Ev (∀ j b, Pulp.mass (Wind.pick (zs j b)) = zs j b) :=
    ev_forall.mpr fun j => ev_forall.mpr fun b =>
      (h.listed.foil h.path.hot h.burst.outBank j b).hit
  filter_upwards [h.tuned, h.route, BuiltOK.valid, pol,
      (h.listed.modulator h.path h.burst.outBank).hit] with _ tuned hp v pol hm
  refine prod_slots v hp (mass := fun n => Pulp.mass (tilt p i n)) (fun n hn => ?_)
  have hi := ((slot_iff _ _).mp hn).1
  rw [tuned n hi]
  constructor
  · intro g j b e
    rw [dial, e, ← ((v.polarizer_slot hp hi).mp e).2.1]
    exact pol _ _
  · intro w e
    rw [dial, e, ← ((v.coeff_slot hp hi).mp e).2]
    exact hm
  · intro he; rw [blank _ he]; rfl

theorem weight : Kin dust (weight p i (layout.len p.wire - 1)) (Helix.toll gainN (T i) p) :=
  (Cap.kin (h.path.seeds.cap.mul
    (((h.rt.lit.foil _ _).div peg_M).mul
      (((h.rt.lit.foil _ _).div peg_M).mul (h.rt.modulator.div peg_M))))).left
        (h.toll.mono Eq.symm)

local notation "slot" => layout.testSlot p.wire
local notation "darkG" => p.wire.dst.gate

theorem bare_mass (hd : ¬ Sensed p.wire) : Ev (Pulp.mass (tilt p i slot) = seed) := by
  filter_upwards [h.tuned, h.bounds, h.route, ev_not.mpr hd, BuiltOK.valid]
    with _ f e hp hd v
  rw [f slot (by omega), blank _ (plain_blank v hp hd)]
  rfl

theorem sensor (hd : Sensed p.wire) :
    Ev (tilt p i slot = Wind.pick (darkMass (T i) darkG)) := by
  filter_upwards [h.tuned, h.bounds, h.route, hd, BuiltOK.valid] with _ f e hp hd v
  have hi : slot + 1 < layout.len p.wire := by omega
  rw [f _ hi, dial, (v.sensor_slot hp hi).mpr ⟨rfl, hd, rfl⟩]

theorem dark_mass (hd : Sensed p.wire) :
    Ev (Pulp.mass (tilt p i slot) = darkMass (T i) darkG) :=
  filter_all _ => (congrArg Pulp.mass ¡(h.sensor hd)).trans ¡((h.dt hd).small.hit)

theorem lever (hd : Sensed p.wire) :
    Kin dust (Pulp.lever (tilt p i slot)) (ratio * seed) := by
  have d := h.dt hd
  have z := (WindOK.dark d.small).mono level_le_sub
  have l : Cost ι (Pulp.lever (Wind.pick (darkMass (T i) darkG)) - ratio * seed) :=
    z.trans d.darkMass.bound
  exact (Kin.make d0 (ratio_cap.mul seed_peg.cap).cost (l.mono (by upar))).left
    ((h.sensor hd).mono fun e => congrArg Pulp.lever e.symm)

end Path

/-! ## Actual response before common loss -/

section
variable [UIdx]

def loss (w : Wire) (y : ℕ) : ℂ :=
  if layout.sensed w.dst then ↑(cal.h (w.src.nextY y) ^ ι) else 1

def crossPair (p : Route) (i : ℤ) (y : ℕ) (m : Fld) :=
  row p i y m (layout.testSlot p.wire + 1) 0 * row p i y m (layout.testSlot p.wire) 0

def cross (p : Route) (i : ℤ) (y : ℕ) (m : Fld) : Proc :=
  if layout.sensed p.wire.dst then
    dark (T i) p.wire.dst.gate • crossPair p i y m +
      Pulp.lever (tilt p i (layout.testSlot p.wire)) • Shine.probe p i y m
  else seed • crossPair p i y m

def carry (p : Route) (i : ℤ) (y : ℕ) (m : Fld) (n : ℕ) : Proc :=
  if n = layout.testSlot p.wire then cross p i y m else Shine.step p i y m n

def send (p : Route) (i : ℤ) (y : ℕ) (m : Fld) (a : Input) : Ten ℂ :=
  feed (carry p i y m) (first (U i) p.wire.src a) (layout.len p.wire)

def traffic (w : Wire) (i : ℤ) (y : ℕ) (m : Fld) (a : Input) : Ten ℂ :=
  ∑ b, weight ⟨w, b⟩ i (layout.len w - 1) • send ⟨w, b⟩ i y m a

end

theorem Path.cross_loss (h : Path p i y) (m : Hy Fld) :
    Ev (joint p i y m = loss p.wire y • cross p i y m) := by
  by_cases hd : Sensed p.wire
  · have e : Ev ((T i).wave p.wire.dst.gate.bank = cal.h (p.wire.src.nextY y)) :=
      filter_all _ => (congrArg (T i).wave ¡h.dst_bank).trans ¡h.ton.wave
    filter_upwards [hd, h.dark_mass hd, e] with _ hd hm e
    dsimp only [joint, cross, crossPair, loss]
    rw [hm, darkMass, e, ite_eq_left hd, ite_eq_left hd, ite_eq_left hd, smul_add, smul_smul, smul_smul]
  · filter_upwards [ev_not.mpr hd, h.bare_mass hd] with _ hd hm
    dsimp only [joint, cross, crossPair, loss]
    rw [hm, ite_eq_right hd, ite_eq_right hd, ite_eq_right hd, one_smul, add_zero]

theorem Beam.response (h : Beam w i y) (m : Hy Fld) (a : Hy Input) :
    Ev (response w i y m a = loss w y • traffic w i y m a) := by
  have e : Ev (∀ b, joint ⟨w, b⟩ i y m = loss w y • cross ⟨w, b⟩ i y m) :=
    ev_forall.mpr fun b => Path.cross_loss (p := ⟨w, b⟩) h m
  filter_upwards [e, h.bounds] with _ e bd
  rw [Shine.response, traffic, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm (loss w y), feed_loss _ (carry ⟨w, b⟩ i y m) (loss w y) (layout.testSlot w),
      ite_eq_left (by omega)]
  · rfl
  · rw [Shine.step, ite_eq_left rfl, carry, ite_eq_left rfl, e]
  · intro j hj; exact (ite_eq_right hj).symm

/-! ## Comparing actual and tinted matrices -/

section
variable [UIdx] (w : Wire) (i : ℤ) (y : ℕ) (m : Fld)

def hue : Tint :=
  fun n s => inkPhase (U i) s (roundAt w i y n) m

def zrc : ℂ :=
  Complex.I * Paint.sensor (U i) w.dst.gate (roundAt w i y (layout.testSlot w + 1)) m

def veil (s : Fin 2) : ℂ :=
  shade (T i) w (zrc w i y m) s

def tinted (p : Route) (i : ℤ) (y : ℕ) (m : Fld) : Proc :=
  tintJoint (T i) p (hue p.wire i y m) (zrc p.wire i y m)
end

open Classical in
/-- Allowed phase error. -/
def blur (w : Hy Wire) : Hy ℝ :=
  -- internal, depends only on the bit
  if layout.sensed w.dst then sand else dust

theorem sand_le (w : Hy Wire) : Ev (sand ≤ blur w) := by
  have h : Ev (sand ≤ dust) := by upar
  filter_upwards [h] with _ h
  rw [blur]
  split
  · exact le_rfl
  · exact h

theorem blur_nn (w : Hy Wire) : Ev (0 ≤ blur w) :=
  filter_all _ => (¡speck).trans ¡(sand_le w)

structure Look (w : Hy Wire) (i : Hy ℤ) (y : Hy ℕ) (m : Hy Fld) : Prop where
  beam : Beam w i y
  read : ReadCost (blur w) m

namespace Look

variable {m : Hy Fld}
variable (h : Look w i y m)
include h

theorem plain : ReadCost 0 m := h.read.mono Fact.out (blur_nn _)

theorem tuned : ReadCost sand m := h.read.mono Fact.out (sand_le _)

theorem hue_kin (n : Hy ℕ) (hs : Plugs s w.src.outBank) :
    Kin (blur w) (hue w i y m n s) 1 := by
  have a := Cost.of_real (PaletteOK.act (hs.atBank h.beam.ru.2) (roundAt w i y n) h.read)
  refine Kin.make (blur_nn _) (.const _) ?_
  simp only [hue, inkPhase, add_sub_cancel_left]
  exact (Cost.const _).mul_left a.ofReal

theorem hue_dust (n : Hy ℕ) (hs : Plugs s w.src.outBank) :
    Kin dust (hue w i y m n s) (hue w i y m n s) :=
  .refl (h.hue_kin n hs).src

theorem zcost (hd : Sensed w) : Cost sand (zrc w i y m) :=
  (Cost.const Complex.I).mul_left
    (Cost.of_real (PaletteOK.sensor (h.beam.du hd) _ h.tuned)).ofReal

theorem pane (n : Hy ℕ) (hs : Plugs s w.src.outBank) :
    Kin dust (Ink.jet (U i) s (roundAt w i y n) m 0)
      (hue w i y m n s • ideal (T i) s) := by
  have b := hs.atBank h.beam.ru.2
  have e := h.beam.twist.optic (hs.atBank h.beam.rt.2) b
  have k := (h.hue_dust n hs).smul e.symm
  refine Kin.trans (Kin.make d0 k.src ?_) k
  exact (Cost.of_bound (PaletteOK.leading b _ h.plain)).mono paint

/-! The paired derivative has its own phase tint and an extra sensor term. -/

local notation "G" => w.dst.gate
local notation "Ls" => layout.sensorLeft G
local notation "Rs" => layout.sensorRight G
local notation "k" => layout.testSlot w
local notation "B" => hue w i y m
local notation "Z" => zrc w i y m

theorem phase_gap :
    Ev ((roundAt w i y k : ℝ) + (U i).N (G).bank = roundAt w i y (k + 1)) := by
  filter_upwards [h.beam.dst_bank, h.beam.uon.N] with _ b n
  rw [b, n]
  unfold roundAt
  push_cast
  ring

theorem replug (hs : Plugs s (G).bank) : Plugs s w.src.outBank :=
  ⟨hs.1, filter_all _ => (¡(hs.2)).trans (¡h.beam.path.bank).symm⟩

theorem sensor_probe (hd : Sensed w) :
    Kin dust (pairJet (U i) G (roundAt w i y k) (roundAt w i y (k + 1)) m)
      ((B k Ls * B (k + 1) Rs) • (pair (T i) G + Z • (ideal (T i) Rs * ideal (T i) Ls))) := by
  have dt := h.beam.dt hd
  have du := h.beam.du hd
  have e := h.beam.twist
  have mtx := (e.optic dt.right du.right).mat (e.optic dt.left du.left)
  have ph := (h.hue_dust k (h.replug dt.1.left)).mul
    (h.hue_dust (k + 1) (h.replug dt.1.right))
  have l := ph.smul ((e.lens dt du).add ((Kin.refl ((h.zcost hd).mono speck)).smul mtx))
  exact (Kin.make d0 l.dst (PaletteOK.pair_leading du h.phase_gap h.tuned)).trans l.symm

end Look

abbrev Color (p : Hy Route) (i : Hy ℤ) (y : Hy ℕ) (m : Hy Fld) := Look p.wire i y m

namespace Color

variable {m : Hy Fld}
variable (h : Color p i y m)
include h

theorem path : Path p i y := h.beam

local notation "wire_" => p.wire
local notation "k" => layout.testSlot p.wire
local notation "B" => hue wire_ i y m
local notation "Z" => zrc wire_ i y m
local notation "L'" => layout.span p k
local notation "R'" => layout.span p (k + 1)
local notation "G" => p.wire.dst.gate

theorem pane_at {n : Hy ℕ} (hn : Ev (n < layout.len wire_)) :
    Kin dust (row p i y m n 0) (B n (layout.span p n) • ideal (T i) (layout.span p n)) :=
  h.pane n (path_plug h.beam.path hn)

local notation "BB" => B k L' * B (k + 1) R'
local notation "PP" => ideal (T i) R' * ideal (T i) L'

theorem pane_pair : Kin dust (crossPair p i y m) ((BB) • (PP)) := by
  have r : Ev (k + 1 < layout.len wire_) := h.beam.bounds.mono fun b => Nat.lt_of_succ_lt b.2
  refine ((h.pane_at r).mat (h.pane_at (r.mono Nat.lt_of_succ_lt))).right ?_
  exact .of_forall (by intro; rw [mul_smul_comm, smul_mul_assoc, smul_smul])

theorem pane_probe (hd : Sensed wire_) :
    Kin dust (Shine.probe p i y m) ((BB) • (pair (T i) G + Z • (PP))) := by
  have e : Ev (L' = layout.sensorLeft G ∧ R' = layout.sensorRight G) := by
    filter_upwards [h.path.route, hd, BuiltOK.valid] with _ hp hd v
    exact ⟨v.span_sensorLeft hp (layout.of_sensed hd).1,
      v.span_sensorRight hp (layout.of_sensed hd).1⟩
  refine (h.sensor_probe hd).congr ?_ ?_
  · filter_upwards [e] with _ e
    dsimp only [Shine.probe, Shine.row]
    rw [e.1, e.2]
    rfl
  · filter_upwards [e] with _ e; rw [e.1, e.2]

theorem pane_cross : Kin dust (cross p i y m) (tinted p i y m) := by
  by_cases hd : Sensed wire_
  · refine (((Kin.refl (h.beam.dt hd).dark).smul h.pane_pair).add
      ((h.path.lever hd).smul (h.pane_probe hd))).congr ?_ ?_
    · exact hd.mono fun hd => (ite_eq_left hd).symm
    · dsimp only [tinted, tintJoint]
      filter_upwards [hd] with _ hd
      rw [ite_eq_left hd, smul_add (BB) ((dark _ _) • _), smul_comm (dark _ _), smul_comm (ratio * seed)]
  · refine (seed_peg.cap.kin.smul h.pane_pair).congr ?_ ?_
    · exact (ev_not.mpr hd).mono fun hd => (ite_eq_right hd).symm
    · dsimp only [tinted, tintJoint]
      filter_upwards [ev_not.mpr hd] with _ hd
      rw [ite_eq_right hd, smul_comm seed]

theorem pane_step {n : Hy ℕ} (hn : Ev (n < layout.len wire_)) :
    Kin dust (carry p i y m n) (tintStep (T i) p B Z n) := by
  by_cases e : Ev (n = k)
  · refine h.pane_cross.congr ?_ ?_
    all_goals exact e.mono fun e => (ite_eq_left e).symm
  have ne := ev_not.mpr e
  by_cases f : Ev (n = k + 1)
  · refine (Kin.const 1).congr ?_ ?_
    · filter_upwards [ne, f] with _ e f
      rw [carry, ite_eq_right e, Shine.step, ite_eq_right e, ite_eq_left f]
    · filter_upwards [ne, f] with _ e f; rw [tintStep, ite_eq_right e, ite_eq_left f]
  refine (h.pane_at hn).congr ?_ ?_
  · filter_upwards [ne, ev_not.mpr f] with _ e f
    rw [carry, ite_eq_right e, Shine.step, ite_eq_right e, ite_eq_right f]
  · filter_upwards [ne, ev_not.mpr f] with _ e f; rw [tintStep, ite_eq_right e, ite_eq_right f]

theorem pane_send (a : Hy Input) :
    Kin dust (send p i y m a)
      (feed (tintStep (T i) p B Z) (first (T i) p.wire.src a) (layout.len p.wire)) :=
  kin_feed (BuiltOK.std_layout.map₂ (std_wire h.beam.path) (fun l w => l.len w))
    (fun _ => h.pane_step) (h.beam.twist.first h.beam.rt.lit h.beam.ru.lit a).symm

end Color

/-! ## Positive transmission and double clearing -/

def spun [UIdx] (w : Wire) (i : ℤ) (y : ℕ) (m : Fld) (a : Input) (s : Fin 2) : Ten ℂ :=
  (veil w i y m s * gain gainN (T i) w (hue w i y m) s * head (T i) w.src a s) •
    frame (T i) (layout.lastSpan w.dst) s

namespace Look

variable {m : Hy Fld}
variable (h : Look w i y m)
include h

theorem spin (a : Hy Input) : Kin dust (traffic w i y m a) (∑ s, spun w i y m a s) := by
  have path (b : Hy (Fin 2 → Bool)) : Color ⟨w, b⟩ i y m := h
  have e : Ev (∀ b, Line (T i) ⟨w, b⟩) :=
    ev_forall.mpr (fun b => (path b).path.line)
  let f : Hy ((Fin 2 → Bool) → Ten ℂ) :=
    fun b => toll gainN (T i) ⟨w, b⟩ •
      feed (tintStep (T i) ⟨w, b⟩ (hue w i y m) (zrc w i y m)) (first (T i) w.src a) (layout.len w)
  have k : Kin dust (traffic w i y m a) (∑ b, f b) :=
    Kin.sum (fun b => (path b).path.weight.smul ((path b).pane_send a))
  exact k.right (e.mono fun e => synthesis gainN e (hue w i y m) (zrc w i y m) a)

local notation "B" => hue w i y m
local notation "t'" => T i
local notation "g'" => w.src

theorem core_blur (s : Hy (Fin 2)) :
    Kin (blur w) (core t' w B s) (core t' w 1 s) :=
  ((seed_peg.mul h.beam.path.seeds).cap.kin).mul
    (Kin.prod (f := fun n => B n (Helix.plain w n) * tt t' (Helix.plain w n) s)
      (g := fun n => 1 * tt t' (Helix.plain w n) s)
      h.beam.path.plains fun n hn =>
      (h.hue_kin n (h.beam.path.plain hn)).mul ((h.beam.rt.plain hn).glint s).cap.kin)

theorem wing_blur (j s : Hy (Fin 2)) :
    Kin (blur w) (wing t' g' B j s) (wing t' g' 1 j s) :=
  Kin.sum (fun b =>
    (((h.beam.rt.lit.foil j b).kin.mul (h.hue_kin (polar j) (h.beam.path.hot.left j b))).mul
      (h.hue_kin (polar j + 1) (h.beam.path.hot.right j b))).mul
        (h.beam.rt.lit.stripe j b s).kin)

theorem wing_neg (j : Hy (Fin 2)) :
    Cost sand (wing t' g' B j 1) := by
  refine (Kin.cost ((h.wing_blur j 1).right ?_)).mono (sand_le _)
  filter_upwards [(h.beam.rt.lit.stripes j).ne] with _ hs
  rw [wing_one hs, ite_eq_right (by decide)]

theorem gain_blur (s : Hy (Fin 2)) :
    Kin (blur w) (gain gainN t' w B s) (gain gainN t' w 1 s) :=
  ((((h.beam.rt.modulator.div (peg_pow 3)).kin.mul (h.core_blur s)).mul
    (h.wing_blur 0 s)).mul (h.wing_blur 1 s))

/-- Unwanted helicity cleared twice. -/
theorem gain_neg : Cost dust (gain gainN t' w B 1) :=
  (((((h.beam.rt.modulator.div (peg_pow 3)).cost.mul_left (h.core_blur 1).src).mul_left
    (h.wing_neg 0)).mul (h.wing_neg 1)).mono twice)

theorem veil_cost (s : Hy (Fin 2)) : Cost 0 (veil w i y m s) := by
  by_cases hd : Sensed w
  · have t := h.beam.dt hd
    exact (ratio_cap.cost.mul_left (((t.beta s).sub (t.beta 0)).add
      ((h.zcost hd).mono speck))).congr (hd.mono fun e => (ite_eq_left e).symm)
  · exact (Cost.const 1).congr ((ev_not.mpr hd).mono fun e => (ite_eq_right e).symm)

theorem frame_cap (s : Hy (Fin 2)) : Cap (frame t' (layout.lastSpan w.dst) s) :=
  (h.beam.path.dst.plug.atBank h.beam.dst).frame s

theorem cleared (a : Hy Input) : Kin dust (spun w i y m a 1) 0 :=
  .abs d0 ((((h.veil_cost 1).mul_left h.gain_neg).mul_right
    (h.beam.rt.lit.head a 1).cost).smul_right (h.frame_cap 1).cost)

local notation "V" => veil w i y m 0

theorem veiled :
    Kin dust (V * gain gainN t' w B 0) (V * gain gainN t' w 1 0) := by
  by_cases hd : Sensed w
  · have v : Cost sand V := by
      refine (ratio_cap.cost.mul_left (h.zcost hd)).congr ?_
      filter_upwards [hd] with _ hd; rw [veil, shade, ite_eq_left hd, sub_self, zero_add]
    exact ((h.gain_blur 0).mono (sand_le _)).scale v speck twice
  · have k : Ev (dust ≤ blur w) := (ev_not.mpr hd).mono fun e => by rw [blur, ite_eq_right e]
    exact (Kin.refl (h.veil_cost 0)).mul ((h.gain_blur 0).mono k)

theorem plus (a : Hy Input) :
    Kin dust (spun w i y m a 0) (V • control w i y a) := by
  let src : Hy (Ten ℂ) := V • (coeff w * join gainN t' w.src a) • label gainN t' w.dst
  have k : Kin dust (spun w i y m a 0) src := by
    refine ((h.veiled.mul (h.beam.rt.lit.head a 0).kin).smul (h.frame_cap 0).kin).right ?_
    have s : Ev (∀ j, stripes t' w.src j ≠ 0) :=
      ev_forall.mpr fun j => (h.beam.rt.lit.stripes j).ne
    exact filter_all _ => gain_zero ¡Boost.pos ¡s ¡((h.beam.rt.core 0).ne) _ _
  exact k.trans ((Kin.refl (h.veil_cost 0)).smul
    ((h.beam.path.coeff.mul (h.beam.rt.lit.join a)).kin.smul h.beam.label_arrive))

/-- Synthesis at full accuracy, for the loss-normalized sum on both
kinds of wires. -/
theorem synthesis (a : Hy Input) :
    Cost dust (traffic w i y m a - V • control w i y a) :=
  ((h.spin a).trans (((h.plus a).add (h.cleared a)).congr
    (.of_forall (Fin.sum_univ_two _).symm) (.of_forall (add_zero _)))).diff

end Look

theorem ordinary (h : Beam w i y) (hd : Ev (layout.sensed w.dst = false)) (a : Hy Input) :
    Cost dust (response w i y 0 a - control w i y a) := by
  have l : Look w i y 0 := ⟨h, .zero⟩
  refine (l.synthesis a).congr ?_
  filter_upwards [hd, h.response 0 a] with _ hd e
  simp [e, loss, veil, shade, hd]

theorem Beam.loss (h : Beam w i y) (hd : Sensed w) : Cost ι (loss w y) := by
  have k := h.ton.live.wave_rpow (Calendar.bank (w.src.nextY y)) (show Std YY ι by upar)
  refine (Cost.of_real (k.1.mono level_le_sub)).ofReal.congr ?_
  filter_upwards [h.ton.wave, hd] with _ e hd
  rw [e, Helix.loss, ite_eq_left hd]

theorem dark_response (h : Beam w i y) (hd : Sensed w) {m : Hy Fld} (hm : ReadCost sand m)
    (a : Hy Input) :
    Cost (1.8 * ι) (response w i y m a - factor w i y m • control w i y a) := by
  have l : Look w i y m := ⟨h, hm.mono Fact.out (hd.mono fun e => by rw [blur, ite_eq_left e])⟩
  refine (((h.loss hd).smul (l.synthesis a)).mono (by upar)).congr ?_
  filter_upwards [hd, h.response m a] with _ hd e
  have f : factor w i y m = loss w y * veil w i y m 0 := by
    rw [factor, loss, ite_eq_left hd, veil, shade, ite_eq_left hd, sub_self, zero_add, zrc]
    unfold U
    ring
  rw [e, f, smul_sub, smul_smul]

omit [Scale] [Fact Scale.Ok] in
theorem shine : ShineOK where
  ordinary h hd a :=
    letI : Fact Scale.Ok := ⟨h.emits.alive.ok⟩
    ordinary h hd a
  darkMass h hd :=
    letI : Fact Scale.Ok := ⟨h.emits.alive.ok⟩
    (Beam.dt h hd).darkMass.congr ((Path.dark_mass h hd).mono Eq.symm)
  dark h hd _ hm a :=
    letI : Fact Scale.Ok := ⟨h.emits.alive.ok⟩
    dark_response h hd hm a

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Spec.Helix.shine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix
