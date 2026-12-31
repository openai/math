module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas.RibbonLodging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.StabStationBladeRicci
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonGloss
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Clean ribbons: geometric control through every cycle
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Code Hb Stab Ultra Param Matrix Filter
open Stab.Display (cmd)
open Colors (sample labels)
open Stab.Scope (rates)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology ContDiff

set_option genSizeOf false
set_option genInjectivity false

/-!
## Clean ribbons at every echo

Combine the sharp estimates near generic and translate from the
zeroth cycle to each echo. Wheel: the coherent time grid carries exact
periodic markings, though for the play of the circuit we can even
change station with cycle.
-/
section Wheel

open FacePatch
local notation "yy" => Budget.level YY

lemma unit_move {a b : Hy ℝ} (h : a ≐[yy] 1) (he : Ev (b = a)) : b ≐[yy] 1 := by
  ugrow [h, he]

def Matches {F : Type} (z : V 4) (f g : V 4 → F) :=
  ∀ x, g (x+z) = f x

namespace Matches

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V 4 → F} {z : V 4} (h : Matches z f g)
include h

lemma fd (x) : fderiv ℝ g (x+z) = fderiv ℝ f x := by
  rw [← funext h, add_comm, ← fderiv_comp_add_left]
  simp only [add_comm]

lemma norm (n x) : jnorm n g (x+z) = jnorm n f x := by
  rw [← funext h, add_comm, ← jnorm_comp_add_left]
  simp only [add_comm]

lemma cd {x} {n : ℕ∞ω} (d : ContDiffAt ℝ n f x) : ContDiffAt ℝ n g (x+z) := by
  have e : g = (fun x => f (x-z)) := funext fun y => by rw [← h, sub_add_cancel]
  rw [e]
  exact ContDiffAt.comp _ (by simpa only [add_sub_cancel_right])
    (contDiffAt_id.sub contDiffAt_const)

end Matches

lemma Matches.jac {m : ℕ} {f g : V 4 → V m} {z} (h : Matches z f g) (x) :
    jacmat g (x+z) = jacmat f x := by simp only [jacmat, pd, h.fd]

lemma Matches.normal {f g : V 4 → ℝ} {z} (h : Matches z f g) (x) :
    grad g (x+z) = grad f x := funext fun i => by simp only [grad, pd, h.fd]

lemma Matches.sub {F : Type} [Sub F] {f g f' g' : V 4 → F} {z}
    (h : Matches z f g) (h' : Matches z f' g') :
    Matches z (f-f') (g-g') :=
  fun _ => congrArg₂ (· - ·) (h _) (h' _)

lemma match_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Hy (V 4 → F)} {b : Budget} {k : Hy ℕ} {A : Hy ℝ} {z x y : Hy (V 4)}
    (eq : Ev (y = x + z)) (h : Ev (Matches z f g))
    (hf : JetAt b k A f x) : JetAt b k A g y :=
  ⟨filter_all _ => (¡eq).symm ▸ (¡h).cd ¡(hf.cd),
    lim_congr hf.bound (filter_all _ => by rw [¡eq, (¡h).norm])⟩

abbrev turn [Cal.Device] : Hy (ℤ → V 4) := fun i => tx (cal.time i) 0

lemma slide {x₀ x p y z : Hy (V 4)} (hx : NearStd YY x₀ x)
    (hp : Ev (p = x + z)) (hy : ‖y - p‖ ≺[yy] 1) :
    NearStd YY x₀ (y-z) :=
  hx.of_close (small_congr hy (hp.mono fun e => by rw [e, dist_eq_norm, add_comm x z, sub_sub]))

lemma plus (y z : Hy (V 4)) : Ev (y = (y-z)+z) := .of_forall (sub_add_cancel _ _).symm

lemma tiny {E : Type} [NormedAddCommGroup E] {x₀ x : Hy E} (h : NearStd YY x₀ x) :
    ‖x - x₀‖ ≺[yy] 1 := by simpa only [dist_eq_norm] using h.close

namespace Brush

variable [Bench] [Display] [Scope] [Venue] [Stock] [Cal.Device] [Colors] [Brush] [UIdx]
    (s : Station) (w : Socket) (g : Gate) (i : ℤ)

lemma leaf : Colors.face s w i = (flower basis s w).echo (cal.time i) :=
  Brush.face ..

lemma complete : (Colors.face s w i).complete = Colors.face s w i := by
  rw [leaf, Face.complete_echo]; rfl

lemma center : (Colors.face s w i).center = (sample s).event w.cord + turn i := by
  rw [leaf]; rfl

lemma sp_center : sp (Colors.face s w i).center = sp ((sample s).event w.cord) := by
  rw [leaf, Face.sp_center_echo]; rfl

lemma side : (Colors.face s w i).side = (flower basis s w).side := by rw [leaf]; rfl

lemma phase : Matches (turn i) ((sample s).U w) (Colors.face s w i).phase := by
  rw [leaf]
  exact fun _ => Face.phase_echo ..

lemma chart : Matches (turn i) (flower basis s w).chart (Colors.face s w i).chart := by
  rw [leaf]
  exact fun _ => Face.chart_echo ..

lemma normal : (Colors.face s w i).normal = (flower basis s w).normal := by
  unfold Face.normal
  rw [center]
  exact (phase s w i).normal _

lemma at_center : (Colors.face s w i).phase (Colors.face s w i).center =
    (sample s).U w ((sample s).event w.cord) := by rw [center, phase]

lemma hmark : (Colors.hinge s g i).mark = (sample s).gate g + turn i := mark ..

lemma ins : Matches (turn i) (inputs (sample s) g) (Colors.hinge s g i).U :=
  fun _ => funext fun k => phase s (.arm (.into ⟨g,k⟩)) i _

lemma signed : Matches (turn i) (hinge basis (cmd s).job.d (sample s) g).signed
    (Colors.hinge s g i).signed := by
  rw [hinge_echo]
  exact fun _ => Hinge.signed_echo ..

lemma redA : (Colors.red s g i).a = (ink turf s g).a := by rw [red]; rfl

lemma redV : Matches (turn i) (ink turf s g).V (Colors.red s g i).V := by
  rw [red]; exact fun _ => RedFuse.V_echo ..

lemma redB : Matches (turn i) (ink turf s g).B (Colors.red s g i).B := by
  rw [red]; exact fun _ => RedFuse.B_echo ..

lemma redT : Matches (turn i) (ink turf s g).T (Colors.red s g i).T := by
  rw [red]; exact fun _ => RedFuse.T_echo ..

lemma redY : Matches (turn i) (ink turf s g).Y (Colors.red s g i).Y := by
  rw [red]; exact fun _ => RedFuse.Y_echo ..

lemma tvy : Matches (turn i) (ink turf s g).chart (Colors.red s g i).chart := by
  rw [red]; exact fun _ => RedFuse.chart_echo ..

end Brush

section
variable [Cal.Device] [UIdx]

lemma sp_turn (x : V 4) (i) : sp (x + turn i) = sp x := by rw [sp_add, turn, sp_tx, add_zero]

lemma time_turn {x : V 4} (hx : x 0 ∈ Set.Ioo 0 cal.P) (i) :
    (x + turn i) 0 ∈ Set.Ioo (cal.time i) (cal.time (i+1)) := by
  rw [Pi.add_apply, turn, tx_zero, Calendar.time_add_one, add_comm (x 0)]
  exact ⟨lt_add_of_pos_right _ hx.1, add_lt_add_right hx.2 _⟩

end

open Colors (face)

namespace Brush

variable [Bench] [Display] [Scope] [Venue] [Stock] [Cal.Device] [Colors] [Brush] [UIdx]

lemma center_arm (s : Station) (a : Arm) (i) :
    (Colors.face s (.arm a) i).center = Colors.mark s a.gate i := by
  rw [center, mark]; rfl

lemma center_link (s : Station) (e : Link) (i) :
    (Colors.face s (.link e .unstable) i).center = (Colors.face s (.link e .stable) i).center := by
  rw [center, center]; rfl

lemma side_link (s : Station) (e : Link) (i) :
    (Colors.face s (.link e .unstable) i).side = (Colors.face s (.link e .stable) i).side := by
  rw [side, side]; rfl

end Brush

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]
variable [Colors] [Brush]

namespace Plaid

omit [Channel] [Cal.Program]

variable [UIdx] {s : Station} {q} (h : Plaid s q)
include h

section
variable [MarkAPI]

lemma span {w} (hw : w ∈ circuit.sockets) (i) :
    rad (sp (face s w i).center) < 0.130 ∧
    (face s w i).center 0 ∈ Set.Ioo (cal.time i) (cal.time (i+1)) := by
  rw [Brush.center, sp_turn]
  refine ⟨Lock.event h.toLocker ((cmd s).job.c.mem_sockets.mp (h.socket hw)),
    time_turn ?_ _⟩
  rw [← h.jobP]
  exact h.registered.event_time (h.socket hw)

lemma gate_span {g} (hg : g ∈ circuit.gates) (i) :
    rad (sp (Colors.mark s g i)) < 0.130 ∧
    Colors.mark s g i 0 ∈ Set.Ioo (cal.time i) (cal.time (i+1)) := by
  simpa only [Brush.center_arm] using! h.span (in_mem hg 0) i

end

lemma link_time {s' : Station} (hs : SameKit s s') {e} (he : e ∈ circuit.links) (d i) :
    (face s' (.link e d) i).center 0 = (face s (.link e .stable) 0).center 0 + cal.time i := by
  rw [Brush.center, Brush.center, turn, turn, Calendar.time_zero, tx_zero_zero, add_zero]
  exact congrArg (· + cal.time i) (hs.presets (.linkTime e) (mem_presets.mpr (h.link he)))

variable [ReadingAPI]

lemma arm_zero {a} (ha : a ∈ circuit.arms) (i) :
    let f := face s (.arm a) i
    f.phase f.center = 0 := by
  dsimp only
  rw [Brush.at_center]
  exact h.registered.arm_zero (h.arm ha) basis

lemma stable_zero {e} (he : e ∈ circuit.links) (i) :
    let f := face s (.link e .stable) i
    f.phase f.center = 0 := by
  dsimp only
  rw [Brush.at_center]
  exact h.registered.stable_zero (h.link he) basis

lemma resonant {g} (he : g ∈ circuit.emitters) (i) :
    (Colors.hinge s g i).Resonant (hingeRatio g) := by
  simp only [Hinge.Resonant, Colors.hinge, Brush.normal]
  exact h.registered.resonant (h.emitter he) (h.logic _ he) basis

variable [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma signed {g} (hg : g ∈ circuit.writes) (i) :
    let u := Colors.hinge s g i
    let w := Colors.red s g i
    jnorm J (fun x => u.signed x - w.a * w.V x * w.T x) u.mark = 0 := by
  dsimp only
  rw [Brush.hmark]
  have he : Matches (turn i)
      (fun x => (ink turf s g).a * (ink turf s g).V x * (ink turf s g).T x)
      (fun x => (Colors.red s g i).a * (Colors.red s g i).V x * (Colors.red s g i).T x) :=
    fun _ => by dsimp only; rw [Brush.redA, Brush.redV, Brush.redT]
  refine (((Brush.signed s g i).sub he).norm _ _).trans ?_
  rw [← h.J_eq]
  exact (h.dipped hg).signed basis

end Plaid

variable [Resort] [MarkAPI]

namespace Lodged
variable {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

lemma timing : Binding.Timing (face s) (Colors.mark s) where
  center_arm := .of_forall (fun a _ => Brush.center_arm s a)
  center_link := .of_forall (fun e _ => Brush.center_link s e)
  rad_face := h.plaid.mono fun p _ hw i => (p.span hw i).1
  time_face := h.plaid.mono fun p _ hw i => (p.span hw i).2
  rad_mark := h.plaid.mono fun p _ hg i => (p.gate_span hg i).1
  time_mark := h.plaid.mono fun p _ hg i => (p.gate_span hg i).2
  near_face hw i := by
    simp only [Brush.center, turn, Calendar.time_zero, tx_zero_zero, add_zero,
      add_sub_add_right_eq_sub]
    exact tiny (h.center hw)
  near_mark hg i := by
    simp only [Brush.mark, Calendar.time_zero, tx_zero_zero, add_zero, add_sub_add_right_eq_sub]
    exact tiny (h.gate hg)
  time_link := filter_all _ => fun _ => (¡(Resort.center.plaid)).link_time ¡(h.same)

section

variable {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) (i : Hy ℤ)
include hw

lemma sp_center :
    NearStd YY (sp ((sample generic).event w.cord)) (sp (face s w i).center) := by
  simp only [Brush.sp_center]
  exact (h.center hw).map_const (spCLM 3).continuous

lemma phase_gap : jnorm J ((face s w i).phase - (face generic w i).phase)
    (face generic w i).center ≺[yy] 1 := by
  have a := (h.phase hw (.refl (h.center hw).std)).gap
  refine small_congr a (.of_forall ?_)
  intro
  rw [Brush.center, ((Brush.phase s w i).sub (Brush.phase generic w i)).norm]

lemma side_gap : jnorm J ((face s w i).side - (face generic w i).side)
    (sp (face generic w i).center) ≺[yy] 1 := by
  simp only [Brush.sp_center, Brush.side]
  exact (h.side hw (.refl (h.sp_center hw i).std)).gap

variable [ReadingAPI]

lemma raw_phase : (face s w i).phase (face s w i).center ≺[yy] 1 := by
  simp only [Brush.at_center]
  have t := (h.phase hw (h.center hw)).value
  refine small_congr ((nearAt_real_iff t.std).mp t.near) ?_
  filter_upwards [Resort.center.plaid, hw] with _ p hw
  rw [ReadingAPI.socket_zero p.registered.good p.registered.rows (p.socket hw), sub_zero]

lemma raw : Face.Raw (face s w i) depth where
  center := (h.sp_center hw i).bound_norm
  phase_center := h.raw_phase hw i
  side_center := .of_forall (by
    intro
    rw [Brush.leaf, Face.side_echo, Face.sp_center_echo]
    exact side_zero ..)
  phase x hx :=
    match_jet (plus x (turn i)) (.of_forall (Brush.phase s w i))
      (h.phase hw (slide (h.center hw) (.of_forall (Brush.center ..)) hx)).jet
  side x hx := by
    simp only [Brush.side]
    exact (h.side hw ((h.sp_center hw i).of_close (by simpa only [dist_eq_norm] using hx))).jet
  det := by
    refine unit_move ((h.chart hw).det (n := 4) ?_) (.of_forall ?_)
    · exact filter_all _ =>
        let p := ¡(Resort.center.plaid)
        p.registered.leaf_det (p.socket ¡hw)
    · intro; rw [Brush.center, (Brush.chart s w i).jac]

lemma sharp : SharpFace (face s w i) :=
  ((h.raw hw i).mono deepJ).sharp.congr (.of_forall (Brush.complete ..))

end

variable [ReadingAPI] {g : Hy Gate} (i : Hy ℤ)

lemma hingeInputs (hg : Ev (g ∈ circuit.gates)) :
    Hinge.Inputs (Colors.hinge s g i) where
  arm_in k := h.sharp (hg.mono fun hg => in_mem hg k) i
  center_in := .of_forall (fun k => Brush.center_arm s (.into ⟨g,k⟩) i)
  U_zero := by
    filter_upwards [h.plaid, hg] with _ p hg
    rw [Brush.hmark, Brush.ins]
    exact p.registered.inputs_zero (p.gate hg)

lemma logic (he : Ev (g ∈ circuit.emitters)) :
    Hinge.Logic (Colors.hinge s g i) := by
  have hg := logic_gate he
  have ha := he.mono fun he => circuit.away_mem_arms.mpr he
  have c : Ev (((Colors.hinge s g i).arm none).center = (Colors.hinge s g i).mark) :=
    .of_forall (Brush.center_arm s (.away g) i)
  refine .make (h.hingeInputs i hg)
    (h.sharp (ha.mono fun ha => circuit.arm_mem_sockets.mpr ha) i) c ?_ ?_
  · filter_upwards [h.plaid, c, ha] with _ p c ha
    rw [← c]; exact p.arm_zero ha i
  · refine unit_move ((h.ins hg).det ?_) (.of_forall ?_)
    · filter_upwards [Resort.center.plaid, hg, he] with _ p hg he
      exact p.registered.logic_det (p.gate hg) (p.logic g he)
    · intro; rw [Brush.hmark, (Brush.ins s g i).jac]

variable [Frame.ReadingAPI] [Frame.ZoomAPI]

section
variable (hw : Ev (g ∈ circuit.writes))
include hw
local notation "r" => Colors.red s g i
local notation "u" => Colors.hinge s g i

lemma tvy_det : (jacmat (r).chart (u).mark).det ≐[yy] 1 := by
  refine unit_move ((h.tvy hw (h.gate (bank_gate hw))).det ?_) (.of_forall ?_)
  · exact filter_all _ => ((¡(Resort.center.plaid)).dipped ¡hw).det
  · intro; rw [Brush.hmark, (Brush.tvy s g i).jac]

lemma replace_det (k : Hy (Fin 4)) :
    (jacmat (fun x => Function.update ((u).U x) k ((r).V x)) (u).mark).det ≐[yy] 1 := by
  refine unit_move ((h.replaced hw (h.gate (bank_gate hw)) k).det ?_) (.of_forall ?_)
  · exact filter_all _ => ((¡(Resort.center.plaid)).dipped ¡hw).det_replace k
  · intro
    rw [Brush.hmark]
    apply congrArg det
    refine Matches.jac ?_ _
    intro x; dsimp only; rw [Brush.ins, Brush.redV]

omit [ReadingAPI] in
lemma a_unit : (r).a ≐[yy] 1 := by
  simp only [Brush.redA]
  exact (h.redA hw).order_one
    (filter_all _ => ((¡(Resort.center.plaid)).dipped ¡hw).a_pos.ne')

lemma B_unit : (r).B (u).mark ≐[yy] 1 :=
  unit_move ((h.redB hw (h.gate (bank_gate hw))).value.order_one
    (filter_all _ => ((¡(Resort.center.plaid)).dipped ¡hw).B_ne))
    (.of_forall (by intro; rw [Brush.hmark, Brush.redB]))

lemma writes : Hinge.Writes (u) (r) := by
  have hg := bank_gate hw
  have hs {y : Hy (V 4)} (hy : ‖y - (u).mark‖ ≺[yy] 1) :=
    slide (h.gate hg) (.of_forall (Brush.hmark s g i)) hy
  refine .make (h.hingeInputs i hg) (filter_all _ => (¡(h.plaid)).signed ¡hw i)
    ?_ ?_ ?_ ?_ (h.B_unit i hw) ?_ (h.a_unit i hw) (h.replace_det i hw) (h.tvy_det i hw)
    (.of_jet fun _ hy => match_jet (plus _ _) (.of_forall (Brush.redV s g i))
      ((h.redV hw (hs hy)).jet.of_le deepJ))
    (.of_jet fun _ hy => match_jet (plus _ _) (.of_forall (Brush.redY s g i))
      ((h.redY hw (hs hy)).jet.of_le deepJ))
    (.of_jet fun _ hy => match_jet (plus _ _) (.of_forall (Brush.redT s g i))
      ((h.redT hw (hs hy)).jet.of_le deepJ))
    (.of_jet fun _ hy => match_jet (plus _ _) (.of_forall (Brush.redB s g i))
      ((h.redB hw (hs hy)).jet.of_le deepJ))
  · simp only [Brush.match_T, sub_self]
    exact .of_forall (jzero (EqJet.const 0))
  · filter_upwards [h.plaid, hw] with _ p hw
    rw [Brush.hmark, Brush.redV]
    exact (p.dipped hw).v_zero
  · filter_upwards [h.plaid, hw] with _ p hw
    rw [Brush.hmark, Brush.redY]
    exact (p.dipped hw).y_zero
  · filter_upwards [h.plaid, hw] with _ p hw
    rw [Brush.hmark, Brush.redT]
    exact (p.dipped hw).T_zero
  · simp only [Brush.redA]
    exact filter_all _ => ((¡(h.plaid)).dipped ¡hw).a_pos

end

lemma ingress (hg : Ev (g ∈ circuit.gates)) :
    Hinge.Ingress (Colors.hinge s g i) := by
  by_cases hw : Ev (g.kind = .write)
  · exact (h.writes i (filter_all _ => circuit.mem_writes.mpr ⟨¡hg,¡hw⟩)).toIngress
  · exact (h.logic i
      (filter_all _ => circuit.mem_emitters.mpr ⟨¡hg,¡(ev_not.mpr hw)⟩)).toIngress

lemma wheel :
    Binding.Sharp (face s) (Colors.hinge s) (Colors.red s) i where
  sharp hw := h.sharp hw i
  phase_arm := h.plaid.mono fun p _ ha => p.arm_zero ha i
  phase_stable := h.plaid.mono fun p _ he => p.stable_zero he i
  side_link := .of_forall fun e _ => Brush.side_link s e i
  ingress := h.ingress i
  logic := h.logic i
  writes := h.writes i
  resonant := h.plaid.mono fun p _ hg => p.resonant hg i

theorem good : Colors.Good s where
  timing := h.timing
  at_cycle i := h.wheel i
  match_T := .of_forall fun g _ => Brush.match_T s g
  near_phase := h.phase_gap
  near_side := h.side_gap
  near_frame hg := by
    simp only [Brush.frame]
    exact tiny (h.frame hg)
  near_scale hg := by
    simp only [Brush.scale]
    exact (nearAt_real_iff (h.scale hg).std).mp (h.scale hg).near

end Lodged

namespace Resort

lemma gate_inj :
    Ev (Set.InjOn (fun g => Colors.mark generic g 0 0) circuit.gates) := by
  simp only [Brush.mark₀]
  exact center.plaid.mono fun p _ hg _ hg' =>
    p.registered.gate_inj (p.gate hg) (p.gate hg')

lemma link_inj :
    Ev (Set.InjOn (fun e => (face generic (.link e .stable) 0).center 0) circuit.links) := by
  simp only [Brush.face₀]
  exact center.plaid.mono fun p _ he _ he' =>
    p.registered.link_inj (p.link he) (p.link he')

lemma apart :
    Ev (∀ g ∈ circuit.gates, ∀ e ∈ circuit.links,
      Colors.mark generic g 0 0 ≠ (face generic (.link e .stable) 0).center 0) := by
  simp only [Brush.mark₀, Brush.face₀]
  exact center.plaid.mono fun p _ hg _ he => p.registered.apart (p.gate hg) (p.link he)

end Resort

end Wheel

/-!
## Reading off resonance and lenses

On live clean trials, logic phase jets satisfy resonance modulo powered
error controlled by detuning; the link-phase mismatch has the exact
prescribed lens jet.
-/
section Reading

def fault (s : Sample) (g : Gate) (r : ℝ) : V 4 → ℝ :=
  fun x => s.U (.arm (.away g)) x - r * ∑ i, sign i * inputs s g x i

def resonance (s : Sample) (g : Gate) (r : ℝ) (n : ℕ) :=
  jnorm n (fault s g r) (s.gate g)

def residue (s : Sample) (g : Gate) (n : ℕ) :=
  jnorm (n-2) (Coord.ricci (physical s.g)) (s.gate g)

def weights (r : ℝ) : Option (Fin 4) → ℝ
  | none => 1
  | some i => -r * sign i

lemma weighted {E : Type} [AddCommGroup E] [Module ℝ E] (r) (f : Option (Fin 4) → E) :
    ∑ i, weights r i • f i = f none - r • ∑ i, sign i • f (some i) := by
  simp [Fintype.sum_option, weights, mul_smul, ← Finset.smul_sum, sub_eq_add_neg]

def Cost (s : Sample) (g : Gate) (r : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  residue s g n ≤ B⁻¹ → resonance s g r n ≤ B * residue s g n

lemma cost [Knot.API] {j : Job} (hj : j.Good) (top : j.tier = .top)
    {g : Gate} (hg : g ∈ j.c.emitters) {r} (hl : LogicDesign j.d g r) (B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s tilt, Registered j s tilt → ‖s.frame g‖ ≤ B →
      ‖(s.frame g)⁻¹‖ ≤ B → (∀ k ∈ j.keys, |s.z k| ≤ B) → Cost s g r j.d.J C := by
  obtain ⟨C, hc, ε, he, h⟩ := Knot.API.logic hj top hg (r := weights r)
    (by rw [weighted, hl.balance, sub_self]) B
  refine ⟨max C ε⁻¹, hc.trans_le (le_max_left ..), fun s tilt hs f i b e => ?_⟩
  have u : 0 ≤ residue s g j.d.J := jnorm_nonneg ..
  have a := h s tilt _ ⟨u, e.trans (by
    calc
      _ ≤ ε⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr he) (le_max_right ..)
      _ = _ := inv_inv _)⟩ hs.regular hs.rows f i
    (b _ (j.mem_keys.mpr (.inl hg))) (fun _ _ m => b _ (Finset.mem_union_right _ m))
    (fun _ m => iteratedFDeriv_le_jnorm m)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) u)
  unfold resonance
  have eq : fault s g r = fun x => ∑ i, weights r i • s.U (.arm (.mk g i)) x :=
    funext fun x => (weighted r (fun i => s.U (.arm (.mk g i)) x)).symm
  rw [eq]
  exact jnorm_le_iff.mpr a.combo

lemma Tour.logic [Bench] [Display] [Scope] [Venue] [Cal.SiteCore] [Cal.SiteData]
    {e : Cal.Env} {P : ℝ} {s : Station} {a : Req} {ι : Type} {l : Filter ι}
    {u : ι → Station} {q : ι → Req} (h : Procession e P s a l u q)
    [MarkAPI] [Knot.API] {g} (hg : g ∈ (cmd s).job.c.emitters) {r}
    (hl : LogicDesign (cmd s).job.d g r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, Cost (sample (u i)) g r (cmd s).job.d.J C := by
  have hs := (Tour.dye h).toRegistered
  have gg := ((cmd s).job.c.mem_emitters.mp hg).1
  obtain ⟨D,d⟩ := ((cmd s).job.keys.image (fun k => |(cmd s).knobs k|)).exists_le
  obtain ⟨B,b⟩ := exists_gt (max D (max ‖(sample s).frame g‖ ‖((sample s).frame g)⁻¹‖))
  rw [max_lt_iff, max_lt_iff] at b
  have k : ∀ᶠ i in l, ∀ k ∈ (cmd s).job.keys, |(cmd (u i)).knobs k| ≤ B := by
    exact (Finset.eventually_all _).mpr fun k m =>
      (h.knobs k m).abs.eventually (ge_mem_nhds ((d _ (Finset.mem_image_of_mem _ m)).trans_lt b.1))
  have inv := continuousAt_matrix_inv ((sample s).frame g) (by
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hs.frame_ne gg))

  obtain ⟨C,c,t⟩ := cost hs.good hs.top hg hl B
  have f := Tour.frame h gg
  refine ⟨_, c, ?_⟩
  filter_upwards [Tour.dyes h, h.same, k, f.norm.eventually (ge_mem_nhds b.2.1),
    (inv.tendsto.comp f).norm.eventually (ge_mem_nhds b.2.2)] with i a b k f w
  exact t _ (q i).tilt (b.job ▸ a.toRegistered) f w k

open FacePatch
local notation "yy" => Budget.level YY
open Colors (face)
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] [MarkAPI]

lemma Lodged.cost [Knot.API] {s : Hy Station} {q : Hy Req} (h : Lodged s q)
    {g : Hy Gate} (he : Ev (g ∈ circuit.emitters)) :
    ∃ C : Hy ℝ, Std YY C ∧ Ev (0 < C) ∧ Ev (Cost (sample s) g (hingeRatio g) J C) := by
  have sg := Resort.std_gate (logic_gate he)
  have sr : Std YY hingeRatio := by
    unfold hingeRatio
    ustd [std_bY.mono (show _ ≤ YY from by decide)]
  have sp : Std YY (fun C : ℝ => 0 < C ∧
      ∀ᶠ i in current, Cost (sample i.1) g (hingeRatio g) J C) := by ustd [sg,sr,J_std,h.here.std]
  obtain ⟨C,c,w⟩ := sp.ev_exists.mp (by
    filter_upwards [Resort.tour,Resort.center.plaid,he] with _ ht p he
    rw [← p.J_eq]
    exact Tour.logic ht (p.emitter he) (p.logic g he))
  exact ⟨C, c, w.mono And.left, h.here.ev
    (p := fun i => Cost (sample i.1) g (hingeRatio g) J C) (by ustd [sg,sr,J_std,c])
    (w.mono And.right)⟩

variable [Colors] [Brush] [Scale] {t : Hy Trial} (ht : Trial.Live t)
include ht
local notation "s" => factory (Trial.req t)

lemma resonance_live [Knot.API] [BladeRicci] {g : Hy Gate} (he : Ev (g ∈ circuit.emitters))
    (i : Hy ℤ) : Hinge.ResonantJet (Colors.hinge s g i) (hingeRatio g) := by
  have p := Resort.ticket ht.tiny
  have err : residue (sample s) g J ≲[sub] hh ^ ((400:ℝ) * A) :=
    BladeRicci.estimate ht ((sample s).gate g) (by
      filter_upwards [p.plaid, logic_gate he] with _ q hg
      have w := q.gate_span hg 0
      rwa [Brush.mark₀, Calendar.time_add_one, Calendar.time_zero, zero_add] at w)
  have sa : Std YY A := (std_giant (by decide)).mono (by decide)
  have pa : Ev (0 < A) := (Std.const _).lt_giant (show 0 < _ from by decide)
  have gap : residue (sample s) g J ≺[yy] hh ^ ((300:ℝ) * A) := by
    have d := (ht.ok.rpow_lt_rpow (sa.map (fun n => (400:ℝ) * n))
      (sa.map (fun n => (300:ℝ) * n))).mpr (pa.mono fun h => by gcongr; norm_num)
    exact fun e => d ((e.mono level_le_sub).trans err)
  have tiny : residue (sample s) g J ≺[yy] 1 :=
    fun e => (ht.ok.strict_rpow (sa.map (fun n => (400:ℝ) * n)) (pa.mono fun h => by positivity))
      ((e.mono level_le_sub).trans err)
  obtain ⟨C,c,k,b⟩ := p.cost he
  have low := OnPatch.small_lt tiny (c.map Inv.inv) (k.mono fun h => inv_pos.mpr h)
  have le : Ev (|resonance (sample s) g (hingeRatio g) J| ≤ C * residue (sample s) g J) :=
    filter_all _ => by
      rw [abs_of_nonneg (show 0 ≤ resonance (sample s) g (hingeRatio g) J from jnorm_nonneg ..)]
      exact (¡b) (¡low).le
  have bd : resonance (sample s) g (hingeRatio g) J ≲[yy] hh ^ ((300:ℝ) * A) := by
    ugrow [le, gap, (NearStd.refl c).bound]
  unfold Hinge.ResonantJet
  refine lim_congr bd (.of_forall ?_)
  intro
  rw [Brush.hmark]
  unfold resonance
  symm
  apply Matches.norm
  intro x
  change (face s (.arm (.away g)) i).phase (x + turn i) -
    hingeRatio g * (Colors.hinge s g i).signed (x + turn i) = _
  rw [Brush.phase, Brush.signed]
  rfl

theorem focused [Knot.API] [BladeRicci] [ReadingAPI] [WriterMap] [Cal.BootSpecs] (i : Hy ℤ) :
    Binding.Focused t (face s) (Colors.hinge s) i where
  resonance he := resonance_live ht he i
  lens {e} he := by
    have p := Resort.ticket ht.tiny
    have w (d : End) : Ev (Socket.link e d ∈ circuit.sockets) :=
      he.mono fun h => circuit.link_mem_sockets.mpr h
    refine like (p.sharp (w .stable) i) (p.sharp (w .unstable) i)
      (.of_forall (Brush.center_link _ _ _).symm) ?_
    have sharp := p.sharp (w .stable) 0
    have loc := stableLoc sharp (filter_all _ => (¡(p.plaid)).stable_zero ¡he 0)
    have rt := OnPatch.nhds (p := fun x =>
      (face s (.link e .stable) 0).chart ((face s (.link e .stable) 0).loc x) = x) sharp.right
    filter_upwards [p.plaid, he, ht.links, Cal.BootSpecs.target, sharp.loc_cd.center,
        loc, rt] with _ k he hl hd cd lc rt
    have aim : Registered.Aim (cmd s).job t.req.tilt e (t.focus e).poly := by
      refine ⟨(focus_cd _).contDiffAt, fun _ _ => ?_⟩
      rw [k.d,hd]; exact (hl e he).jet _
    rw [Brush.face₀] at cd lc rt
    rw [← k.J_eq] at cd ⊢
    rw [Brush.leaf, Brush.leaf, Face.diff_echo]
    exact k.registered.lens basis (k.link he) aim cd lc rt

end Reading

/-!
## Periodic geometry around clean ribbons

Luster on every echo.
-/
section Lacquer

open EAlg EAlg.Reduced Gloss Stab.Venue
local notation "yy" => Budget.level YY

lemma patch_lim {x : Hy (V 4)} {f : Hy (V 4 → ℝ)}
    (h : ∀ y : Hy (V 4), ‖y - x‖ ≺[yy] 1 → f y ≲[yy] 1) :
    OnPatch YY x (fun y => f y ≲[yy] 1) := by
  obtain ⟨_, _, hr, hc, hp, b⟩ := OnPatch.uniform (d := fun y => ‖y - x‖) (a := f)
    (p := fun _ => True) (fun y hy => ⟨.of_forall trivial, h y hy⟩)
  simp only [abs_norm, true_and] at b
  refine ⟨_, hr, hp, fun y hy => ?_⟩
  ugrow [(NearStd.refl hc).bound, show Ev (|f y| ≤ _) from filter_all _ => (¡b) y ¡hy]

lemma patch_unit {x : Hy (V 4)} {f : Hy (V 4 → ℝ)}
    (h : ∀ y : Hy (V 4), ‖y - x‖ ≺[yy] 1 → f y ≐[yy] 1) :
    OnPatch YY x (fun y => f y ≐[yy] 1) :=
  ((patch_lim (fun y hy => (h y hy).1)).and
    ((patch_lim (f := fun y => (f y)⁻¹) (fun y hy => by ugrow [h y hy])).and
      (OnPatch.of_ev (p := fun y => f y ≠ 0) (fun y hy => by ugrow [h y hy])))).mono
    fun _ ⟨h₁,h₂,h₃⟩ => by ugrow [h₁,h₂,h₃]

lemma patch_luster {x : Hy (V 4)} {u : Hy (V 4 → Ten ℝ)} {k : Hy (V 4 → V 4)}
    (h : ∀ y : Hy (V 4), ‖y - x‖ ≺[yy] 1 → Luster (u y) (k y)) :
    OnPatch YY x (fun y => Luster (u y) (k y)) :=
  ((OnPatch.of_ev (p := fun y => Good (u y)) (fun y hy => (h y hy).good)).and
    ((OnPatch.of_ev (p := fun y => bil (psym (u y)) (k y) (k y) = 0)
      (fun y hy => (h y hy).char)).and
    ((OnPatch.of_ev (p := fun y => bil (psym (u y)) (Pi.single 0 1) (k y) < 0)
      (fun y hy => (h y hy).time)).and
    ((patch_unit (f := fun y => bil (psym (u y)) (Pi.single 0 1) (k y))
      (fun y hy => (h y hy).speed)).and
    ((patch_unit (f := fun y => ‖k y‖) (fun y hy => (h y hy).norm)).and
      (patch_unit (f := fun y => ‖sp (k y)‖) (fun y hy => (h y hy).spatial))))))).mono
    fun _ ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩

lemma patch_red {x : Hy (V 4)} {u : Hy (V 4 → Ten ℝ)} {r : Hy RedFuse}
    (h : ∀ y : Hy (V 4), ‖y - x‖ ≺[yy] 1 → LusterRed (u y) r y) :
    OnPatch YY x (fun y => LusterRed (u y) r y) :=
  ((patch_luster (fun y hy => (h y hy).toLuster)).and
    ((OnPatch.of_ev (p := fun y => ∀ j, bil (psym (u y))
      (grad (fun z => r.Y z j) y) (grad r.V y) = 0)
      (fun y hy => (h y hy).Y)).and
    ((OnPatch.of_ev (p := fun y => bil (psym (u y)) (grad r.T y) (grad r.V y) < 0)
      (fun y hy => (h y hy).T)).and
      (patch_unit (f := fun y => bil (psym (u y)) (grad r.T y) (grad r.V y))
      (fun y hy => (h y hy).rate))))).mono
    fun _ ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩

section
variable {u : Ten ℝ} {v w : V 4}

lemma psym_bil (u : Ten ℝ) (v w) :
    bil (psym u) v w = (-(decode u)⁻¹ 0 0)⁻¹ * bil (decode u)⁻¹ v w := by
  rw [psym_decode, bil, smul_mulVec, dotProduct_smul]; rfl

lemma psym_zero (h : bil (decode u)⁻¹ v w = 0) : bil (psym u) v w = 0 := by
  rw [psym_bil, h, mul_zero]

lemma psym_neg (hu : Sliced (decode u)) (h : bil (decode u)⁻¹ v w < 0) :
    bil (psym u) v w < 0 := by
  rw [psym_bil]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (neg_pos.mpr hu.inv_neg)) h

end

structure Glint (u₀ u : Hy (Ten ℝ)) : Prop where
  near : NearStd YY u₀ u
  base : Ev (Sliced (decode u₀))
  cur : Ev (Sliced (decode u))

namespace Glint

variable {u₀ u : Hy (Ten ℝ)} (h : Glint u₀ u)
include h

lemma good : Ev (Good u) := h.cur.mono (sliced_decode _).mp

lemma rate {v₀ w₀ v w : Hy (V 4)}
    (hv : NearStd YY v₀ v) (hw : NearStd YY w₀ w)
    (hn : Ev (bil (decode u₀)⁻¹ v₀ w₀ < 0)) :
    Ev (bil (psym u) v w < 0) ∧ bil (psym u) v w ≐[yy] 1 := by
  have a := h.near.map (.const psym) (h.base.mono fun g =>
    (psym_cd (n := 0) contDiffAt_id ((sliced_decode _).mp g)).continuousAt)

  have b := (a.prod (hv.prod hw)).map_const (f := fun p => bil p.1 p.2.1 p.2.2)
    (by unfold bil; fun_prop)
  have c : Ev (bil (psym u₀) v₀ w₀ < 0) := filter_all _ => psym_neg ¡(h.base) ¡hn
  exact ⟨b.ev (.const (· < 0)) (c.mono fun h => gt_mem_nhds h), b.order_one (c.mono ne_of_lt)⟩

lemma luster {k₀ k : Hy (V 4)}
    (hk : NearStd YY k₀ k)
    (hb : Ev (Bichar.Wav (decode u₀) k₀)) (hc : Ev (Bichar.Wav (decode u) k)) :
    Luster u k := by
  have a := h.rate (.const (Pi.single 0 1)) hk (hb.mono fun b => by
    rw [bil, single_dotProduct, one_mul]
    exact b.neg)
  exact ⟨h.good, hc.mono (fun c => psym_zero c.null), a.1, a.2,
    (hk.map_const continuous_norm).order_one (hb.mono fun b => norm_ne_zero_iff.mpr b.ne),
    (hk.map_const (spCLM 3).continuous.norm).order_one
      (filter_all _ => norm_ne_zero_iff.mpr ((¡hb).sp_ne ¡(h.base)))⟩

lemma congr {v : Hy (Ten ℝ)} (he : Ev (u = v)) : Glint u₀ v :=
  ⟨h.near.congr he, h.base, filter_all _ => (¡he) ▸ ¡(h.cur)⟩

end Glint

lemma shift_base {α : Type} [TopologicalSpace α] {a c b : Hy α}
    (h : NearStd YY a b) (he : Ev (a = c)) : NearStd YY c b :=
  ⟨h.std.congr he, fun _ hp hpc => h.ev hp (filter_all _ => (¡he).symm ▸ ¡hpc)⟩

lemma reach_region {x₀ x : Hy (V 4)} (hx : NearStd YY x₀ x)
    (hr : Ev (x₀ ∈ socketRegion)) : Ev (x ∈ socketRegion) :=
  (hx.map_const (continuous_rad.comp continuous_sp)).ev
    (.const (· < 0.133)) (hr.mono fun h => gt_mem_nhds h)

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

lemma loss_le [Resort] [MarkAPI] : Ev ((1 + (cmd generic).job.loss) * 20 ≤ depth * 3) := by
  have m : Ev (5 * (4 * invHalf + 151) < Param.J) :=
    ((std_giant (show 0 < 1000 by decide)).map
      (fun n => 5 * (4 * (75*n+37) + 151))).lt_giant (by decide)
  filter_upwards [Resort.center.plaid,m] with _ p hm
  have e : (cmd generic).job.a = invHalf := by rw [p.job]; rfl
  unfold depth
  rw [Job.loss, p.registered.depth, p.J_eq, ite_eq_left p.registered.top, e]
  omega

namespace Plaid

omit [Stock] [Channel] [Cal.Program]

variable [UIdx] {s : Station} {q} (h : Plaid s q)
include h

lemma periodic (i : ℤ) (x) : field s (x + turn i) = field s x := by
  simp only [field, Ground.uncurry]
  rw [sp_turn, Pi.add_apply, turn, tx_zero,
    Calendar.time, ← zsmul_eq_mul, ← h.period, h.surface.per_u.zsmul]

lemma decoded {x} (hr : x ∈ socketRegion) : decode (field s x) = (site s).i x :=
  (h.surface.i _ (le_of_lt hr)).symm

variable [MarkAPI]

lemma region {w} (hw : w ∈ circuit.sockets) : (sample s).event w.cord ∈ socketRegion :=
  keyhole_subset_socketRegion (Lock.event h.toLocker ((cmd s).job.c.mem_sockets.mp (h.socket hw)))

lemma gate_region {g} (hg : g ∈ circuit.gates) : (sample s).gate g ∈ socketRegion :=
  h.region (in_mem hg 0)

end Plaid

variable [Resort]

namespace Lodged
variable {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

section
variable {x₀ x : Hy (V 4)} (hx : NearStd YY x₀ x) (hr : Ev (x₀ ∈ socketRegion))
include hx hr

lemma metric : Drift (site generic).i x₀ (site s).i x :=
  h.drift _ (.const fun t => (site t).i) hx
    (filter_all _ => ((¡Resort.tour).metric.tends x₀ ¡hr).of_le
      (Nat.cast_le.mpr (Nat.le_add_right _ _)))

lemma sliced : Ev (Sliced ((site s).i x)) :=
  (h.here.prod hx.halo).ev
    (p := fun p => Sliced ((site p.1.1).i p.2)) (.const _)
    (filter_all _ => (¡Resort.tour).metric.sliced x₀ ¡hr)

variable [MarkAPI]

lemma decoded : Ev (decode (field s x) = (site s).i x) :=
  filter_all _ => (¡(h.plaid)).decoded ¡(reach_region hx hr)

lemma glint : Glint (field generic x₀) (field s x) := by
  have z := NearStd.refl hx.std
  have old := Resort.center.decoded z hr
  have b := Resort.center.sliced z hr
  have new := h.decoded hx hr
  refine ⟨?_, filter_all _ => (¡old).symm ▸ ¡b,
    filter_all _ => (¡new).symm ▸ ¡(h.sliced hx hr)⟩
  have ne := (h.metric hx hr).value.map (.const encode) (b.mono fun hb =>
    (encode_cd (n := 0) contDiffAt_id (sliced_entry hb).ne').continuousAt)
  refine shift_base (ne.congr ?_) ?_
  · exact new.mono fun e => by rw [← e, encode_decode]
  · exact old.mono fun e => by rw [← e, encode_decode]

end

variable [MarkAPI]

lemma region {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    Ev ((sample s).event w.cord ∈ socketRegion) :=
  filter_all _ => (¡(h.plaid)).region ¡hw

lemma gate_region {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Ev ((sample s).gate g ∈ socketRegion) :=
  filter_all _ => (¡(h.plaid)).gate_region ¡hg

lemma periodic (y : Hy (V 4)) (i : Hy ℤ) : Ev (field s (y - turn i) = field s y) :=
  h.plaid.mono fun p => by rw [← p.periodic i, sub_add_cancel]

variable [Colors] [Brush]
open Colors (face)

section
variable {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets))
include hw

lemma face_glint (i : Hy ℤ) :
    Glint (field generic (face generic w 0).center) (field s (face s w i).center) := by
  simp only [Brush.center, turn, Calendar.time_zero, tx_zero_zero, add_zero]
  exact (h.glint (h.center hw) (Resort.center.region hw)).congr
    (h.plaid.mono fun p => (p.periodic i _).symm)

lemma lacquer (i : Hy ℤ) :
    OnPatch YY (face s w i).center
      (fun y => Luster (field s y) (grad (face s w i).phase y)) := by
  refine patch_luster fun y hy => ?_
  have x := slide (h.center hw) (.of_forall (Brush.center s w i)) hy
  have r := Resort.center.region hw
  have z := NearStd.refl x.std
  have eq : Ev (grad ((sample s).U w) (y - turn i) = grad (face s w i).phase y) :=
    .of_forall (by intro; rw [← (Brush.phase s w i).normal, sub_add_cancel])
  refine ((h.glint x r).congr (h.periodic y i)).luster (((h.phase hw x).grad).congr eq) ?_ ?_
  · filter_upwards [Resort.center.decoded z r, Resort.center.optical hw z] with _ e b
    rw [e]; exact ⟨b.1,b.2⟩
  · filter_upwards [h.periodic y i, eq, h.decoded x r, h.optical hw x] with _ per eq e b
    rw [← per, e, ← eq]
    exact ⟨b.1,b.2⟩

end

lemma mark_glint {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    Glint (field generic (Colors.mark generic g 0)) (field s (Colors.mark s g i)) := by
  simp only [Brush.mark, Calendar.time_zero, tx_zero_zero, add_zero]
  exact (h.glint (h.gate hg) (Resort.center.gate_region hg)).congr
    (h.plaid.mono fun p => (p.periodic i _).symm)

variable [ReadingAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma lacquer_red {g : Hy Gate} (hw : Ev (g ∈ circuit.writes)) (i : Hy ℤ) :
    OnPatch YY (Colors.mark s g i)
      (fun y => LusterRed (field s y) (Colors.red s g i) y) := by
  refine patch_red fun y hy => ?_
  have x := slide (h.gate (bank_gate hw)) (.of_forall (Brush.mark s g i)) hy
  have z := NearStd.refl x.std
  have r := Resort.center.gate_region (bank_gate hw)
  have v : Ev (grad (ink turf s g).V (y - turn i) = grad (Colors.red s g i).V y) :=
    .of_forall (by intro; rw [← (Brush.redV s g i).normal, sub_add_cancel])
  have t : Ev (grad (ink turf s g).T (y - turn i) = grad (Colors.red s g i).T y) :=
    .of_forall (by intro; rw [← (Brush.redT s g i).normal, sub_add_cancel])
  have d := Resort.center.decoded z r
  have e := filter_all _ => (congrArg decode (¡(h.periodic y i)).symm).trans ¡(h.decoded x r)
  have b := (h.redV hw x).grad.congr v
  have p := (h.glint x r).congr (h.periodic y i)
  have rate := p.rate ((h.redT hw x).grad.congr t) b (by
    filter_upwards [d, Resort.center.plaid, hw] with _ d pc hw
    rw [d]
    exact (pc.dipped hw).cross)
  refine ⟨p.luster b ?_ ?_, ?_, rate.1, rate.2⟩
  · filter_upwards [d, Resort.center.sheen hw z] with _ d s
    rw [d]
    exact s.wav
  · filter_upwards [e,v,h.sheen hw x] with _ e v sh
    rw [e, ← v]
    exact sh.wav
  · filter_upwards [e,v,h.sheen hw x] with _ e v sh j
    apply psym_zero
    have m : Matches (turn i) (fun z => (ink turf s g).Y z j)
        (fun z => (Colors.red s g i).Y z j) := fun _ => congrFun (Brush.redY s g i _) j
    have a := m.normal (y-turn i)
    rw [sub_add_cancel] at a
    rw [e, ← v, a]
    exact sh.ortho j

theorem coat : Coat s where
  socket := h.lacquer
  writes := h.lacquer_red
  near_face hw i := tiny (h.face_glint hw i).near
  near_mark hg i := tiny (h.mark_glint hg i).near
  at_mark := ev_forall.mpr fun _ => ev_imp.mpr fun hg =>
    ev_forall.mpr fun i => (h.mark_glint hg i).good
  tetrad := by
    filter_upwards [h.plaid] with _ p g hg i
    rw [Brush.frame, Brush.scale, Brush.mark, p.periodic, p.decoded (p.gate_region hg)]
    exact p.registered.regular.tetrad _ (p.gate hg)
  phase := by
    filter_upwards [h.plaid] with _ p a ha i
    rw [Brush.frame, Brush.normal, ← p.d]
    exact p.registered.normal (p.arm ha) basis
  red_phase := by
    filter_upwards [h.plaid] with _ p g hg i
    rw [Brush.frame, Brush.mark, Brush.redA, (Brush.redV s g i).normal]
    exact (p.dipped hg).phase_pair.2
  det hg := by
    simp only [Brush.frame]
    refine ((h.frame hg).map_const continuous_id.matrix_det).order_one ?_
    filter_upwards [Resort.center.plaid, hg] with _ p hg
    exact p.registered.frame_ne (p.gate hg)
  frame_norm hg := by
    simp only [Brush.frame]
    refine ((h.frame hg).map_const continuous_norm).order_one ?_
    filter_upwards [Resort.center.plaid, hg] with _ p hg
    exact norm_ne_zero_iff.mpr fun e =>
      p.registered.frame_ne (p.gate hg) (by rw [e, det_zero])
  scale hg := by
    simp only [Brush.scale]
    refine (h.scale hg).order_one ?_
    filter_upwards [Resort.center.plaid, hg] with _ p hg
    exact (p.registered.regular.tetrad _ (p.gate hg)).scale.ne'

end Lodged

end Lacquer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
