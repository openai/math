module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas.RibbonWheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabStationKnobLip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Moving ribbons: comparisons and the actual calendar
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped FilterAll Ultra.Grow

open Code Hb Stab Ultra Param Matrix Filter
open Stab.Display (cmd)
open Colors (sample labels)
open Stab.Scope (rates)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology ContDiff

set_option genSizeOf false
set_option genInjectivity false

/-!
## Motion from pointwise comparisons

In comparing markings between trials we only have to compare values on
the zeroth echoes (with a little room in the power). High derivative
control, interpolation, and comparison of inverse maps then give the jet
comparisons at every echo.

For the close-trial comparison use this idea and twin-session FEAS.
-/
section Motion

open FacePatch
open Colors (face)
local notation "yy" => Budget.level YY
variable [Scale]

lemma interpolate (ok : Scale.Ok)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} {b θ : Hy ℝ} {j k : Hy ℕ}
    (hk : (Budget.level YY).PowClosed k)
    (ha : ∀ y : Hy E, ‖y - x‖ ≺[yy] 1 → ‖f y‖ ≲[yy] hh ^ b)
    (hb : ∀ y : Hy E, ‖y - x‖ ≺[yy] 1 → JetAt yy k 1 f y)
    (lo : Ev (0 ≤ θ)) (hi : Ev (θ ≤ 1)) (hj : Ev ((j : ℝ) ≤ k * θ)) :
    JetAt yy j (hh ^ (b*(1-θ))) f x := by
  refine (JetAt.interp_rpow hk ha hb lo hi hj).mono (.of_ev_eq ?_)
  filter_upwards [ok.pos] with _ p
  rw [abs_one, Real.one_rpow, mul_one, abs_of_pos (Real.rpow_pos_of_pos p _),
    Real.rpow_mul p.le]

abbrev room (a : Hy ℝ) : Hy ℝ := hh ^ (1.02 * a)

structure Offset (f g : Hy Face) (a : Hy ℝ) : Prop where
  center : ‖f.center - g.center‖ ≲[yy] room a
  phase {x : Hy (V 4)} : ‖x - f.center‖ ≺[yy] 1 → ‖f.phase x - g.phase x‖ ≲[yy] room a
  side {x : Hy (V 3)} : ‖x - sp f.center‖ ≺[yy] 1 → ‖f.side x - g.side x‖ ≲[yy] room a

section
variable [Bench] [Built] [Colors]

structure Pointwise (s t : Hy Station) (a : Hy ℝ) : Prop where
  offset {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    Offset (face s w 0) (face t w 0) a
  frame {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    ‖Colors.frame s g - Colors.frame t g‖ ≲[yy] room a
  scale {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Colors.scale s g - Colors.scale t g ≲[yy] room a

end

lemma offset_echo {f g : Hy Face} {a : Hy ℝ} (h : Offset f g a) (i : Hy ℝ) :
    Offset (f.echo i) (g.echo i) a where
  center := by simpa only [Face.center_echo,add_sub_add_right_eq_sub] using h.center
  phase hx := h.phase (by simpa only [Face.center_echo,add_comm,sub_sub] using hx)
  side hx := h.side (by simpa only [Face.sp_center_echo] using hx)

section
variable {a : Hy ℝ} (ok : Scale.Ok) (sa : Std YY a) (pa : Ev (0 < a))
include ok pa

lemma relax {x : Hy ℝ} (h : x ≲[yy] room a) :
    x ≲[sub] hh ^ a :=
  (h.mono level_le_sub).trans (ok.rpow_le (pa.mono fun p => by linarith))

include sa

lemma diff_patch {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy E} {f g : Hy (E → F)}
    (hf : OnPatch YY x (JetAt yy J 1 f)) (hg : OnPatch YY y (JetAt yy J 1 g))
    (hd : ‖x - y‖ ≺[yy] 1)
    (h : ∀ z : Hy E, ‖z - x‖ ≺[yy] 1 → ‖f z - g z‖ ≲[yy] room a) :
    OnPatch YY x (JetAt sub (giant 1600) (hh ^ a) (f - g)) := by
  refine (OnPatch.of_ev (p := fun z =>
    ContDiffAt ℝ (giant 1600) (f - g) z ∧ jnorm (giant 1600) (f - g) z ≤ hh ^ a) ?_).mono
      fun _ e => ⟨e.mono And.left,
        .of_le (.of_forall (jnorm_nonneg ..)) (e.mono And.right)⟩
  intro z hz
  have order : Ev ((giant 1600 : ℝ) ≤ (J:ℝ) * (1/100)) :=
    ((std_giant (show 0 < 1600 by decide)).map (· * 100) |>.lt_giant
      (show _ < 1800 by decide)).mono fun e => by
        rw [← div_eq_mul_one_div, le_div_iff₀ (by norm_num)]
        exact_mod_cast e.le
  have j := interpolate ok (f := f-g) (x := z) J_closed
    (fun _ hw => h _ (small_trans hw hz)) (fun _ hw =>
      (hf.halo (small_trans hw hz)).sub (hg.halo (small_trans (small_trans hw hz) hd)))
    (.of_forall (by norm_num)) (.of_forall (by norm_num)) order
  have small : jnorm (giant 1600) (f-g) z ≺[sub] hh ^ a :=
    fun n => (ok.rpow_lt_rpow (sa.map fun a => 1.02 * a * (1 - 1/100)) sa).mpr
      (pa.mono fun p => by linarith) (n.trans (j.bound.mono level_le_sub))
  filter_upwards [j.cd, small.strict.lt, ok.rpow_pos a] with _ j s p
  rw [abs_of_pos p] at s
  exact ⟨j, (le_abs_self _).trans s.le⟩

lemma offset_near {f g : Hy Face} (h : Offset f g a) (hf : SharpFace f) (hg : SharpFace g) :
    NearFace f g a := by
  have c := relax ok pa h.center
  have d : ‖f.center - g.center‖ ≺[yy] 1 :=
    fun n => ok.strict_rpow sa pa ((n.mono level_le_sub).trans c)
  exact NearFace.mk_of_phase hf hg (ok.strict_rpow sa pa) c
    (diff_patch ok sa pa hf.phase hg.phase d fun _ hx => h.phase hx)
    (diff_patch ok sa pa hf.side hg.side (small_sp_sub d) fun _ hx => h.side hx)

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Colors] [Brush] [Resort] [MarkAPI] [ReadingAPI]

lemma motion {s t : Hy Station} {q r : Hy Req} (u : Lodged s q) (v : Lodged t r)
    (h : Pointwise s t a) : Colors.Motion s t a := by
  have o {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) (i : Hy ℤ) :
      Offset (face s w i) (face t w i) a := by
    have e := offset_echo (h.offset hw) (cal.time i)
    simp only [Brush.face₀] at e
    simp only [Brush.leaf]
    exact e
  exact {
    near := fun hw i => offset_near ok sa pa (o hw i) (u.sharp hw i) (v.sharp hw i)
    mark := fun hg i => by
      have c := relax ok pa (o (hg.mono fun hg => in_mem hg 0) i).center
      simp only [Brush.center_arm] at c
      exact c
    frame := fun hg => relax ok pa (h.frame hg)
    scale := fun hg => relax ok pa (h.scale hg)
  }

end

namespace TwinProof
open Feas

variable {a : Hy ℝ}

lemma bill (ok : Scale.Ok) (sa : Std YY a) {b : Hy ℝ} (h : b ≺[powb] 1) :
    b ≲[yy] room a :=
  (show b ≺[yy] room a from fun n => h
    ((ok.powb_rpow (sa.map (1.02 * ·))).2.trans (n.mono level_le_powb))).bound

private lemma aroma {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Coords F] [CoordSpace F] (k : Huge TicketLvl hh⁻¹)
    (c : Hy (Bool → V n)) (f : Hy (Bool → V n → F))
    (h : letI := Session.twin k
      HaloExec .high blank (fun x => f Feas.side (c Feas.side + x)))
    (d : ‖c false - c true‖ ≺[powb] 1) {x : Hy (V n)} (hx : ‖x - c false‖ ≺[yy] 1) :
    ‖f false x - f true x‖ ≺[powb] 1 := by
  let := Session.twin k
  have dd : ‖c false - c true‖ ≺[yy] 1 := fun t => d (t.mono level_le_powb)
  have dc := twin_put k (fun b => x - c b) (hx.bound.mono level_le_powb)
    (small_congr (small_symm d) (.of_forall (by intro; rw [sub_sub_sub_cancel_left])))
  refine twin_get k (fun b => f b x) ?_
  simpa only [add_sub_cancel] using h.app dc (by
    intro _ _
    rcases side_cases with e|e
    · exact small_congr hx (e.mono fun e => by rw [e])
    · exact small_congr (small_trans hx dd) (e.mono fun e => by rw [e]))

private lemma offset (ok : Scale.Ok) (sa : Std YY a)
    (k : Huge TicketLvl hh⁻¹) (f : Hy (Bool → Face))
    (h : letI := Session.twin k
      Face.Exec .high blank 0 (f Feas.side)) :
    Offset (f false) (f true) a := by
  let := Session.twin k
  have d := twin_get k (fun b => (f b).center) h.center_zero
  exact {
    center := bill ok sa d
    phase := fun hx => bill ok sa (aroma k (fun b => (f b).center) (fun b => (f b).phase)
      h.phase d hx)
    side := fun hx => bill ok sa (aroma k (fun b => sp (f b).center) (fun b => (f b).side)
      h.side (small_sp_sub d) hx)
  }

variable [Bench] [Stock] [Built] [Cal.Device] [Cal.Program] [Colors]
variable [Cal.DeviceOK] [Cal.ProgramOK] [ColorsExec]

lemma coherent (sa : Std YY a) (t : Hy (Bool → Trial))
    (ht : Trial.Live (t false)) (hu : Trial.Live (t true)) (e : Trial.Close (t false) (t true)) :
    Pointwise (factory (t false).req) (factory (t true).req) a := by
  let := Session.twin ht.huge_ticket
  have r := (e.feasible (t := t) ht hu).req
  exact {
    offset := fun {w} hw => offset ht.ok sa ht.huge_ticket
      (fun b => face (factory (t b).req) w 0) (ColorsExec.socket_zero r hw)
    frame := fun {g} hg => bill ht.ok sa (twin_get ht.huge_ticket
      (fun b => Colors.frame (factory (t b).req) g) (ColorsExec.frame r hg))
    scale := fun {g} hg => bill ht.ok sa (twin_get_real ht.huge_ticket
      (fun b => Colors.scale (factory (t b).req) g) (ColorsExec.scale r hg))
  }

end TwinProof

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Colors] [Brush] [Resort] [MarkAPI] [ReadingAPI]
variable [Cal.DeviceOK] [Cal.ProgramOK] [ColorsExec]

lemma close {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u) (e : Trial.Close t u) :
    Colors.Motion (factory t.req) (factory u.req) (400 * A) := by
  have a : Std YY A := (std_giant (by decide)).mono (by decide)
  have p : Ev (0 < A) := (Std.const _).lt_giant (show 0 < _ from by decide)
  have sa := a.map (fun n => (400:ℝ) * n)
  exact motion ht.ok sa (p.mono fun p => by positivity)
    (Resort.ticket ht.tiny) (Resort.ticket hu.tiny)
    (TwinProof.coherent sa (fun b => if b then u else t) ht hu e)

end Motion

/-!
## Mark kinematics under a twist

Trial twist doesn't change the slip. Thus after metric and knob
interpolation, we can run the marking kit along a straight path with
slip constant. The path has the two inputs at parameter values 0
and d (tiny), and we transfer the C¹ plot result.
-/
section Tilt

namespace Bend

open Stab.Venue (site)
open FacePatch Gloss EAlg EAlg.Reduced
local notation "yy" => Budget.level YY

section
variable [Bench]

structure Stop where
  s : Station
  q : Req
  t : Station
  r : Req
  d : ℝ

namespace Stop
variable [Display] [Venue]

def met (z : Stop) : Bichar.Met := z.d⁻¹ • ((site z.t).i - (site z.s).i)

def dial (z : Stop) : Knob → ℝ := z.d⁻¹ • ((cmd z.t).knobs - (cmd z.s).knobs)

def loft (z : Stop) (a : ℝ) : Bichar.Met := (site z.s).i + a • z.met

def tune (z : Stop) (a : ℝ) := (cmd z.s).knobs + a • z.dial

def reader (o : Station) (z : Stop) (a : ℝ) : Sample :=
  (cmd o).kit.sample (cmd o).job (z.loft a) (z.tune a) (cmd z.s).slip

lemma ends {o z} (hs : SameKit o z.s) (ht : SameKit o z.t)
    (hd : z.d ≠ 0) (he : (cmd z.s).slip = (cmd z.t).slip) :
    reader o z 0 = sample z.s ∧ reader o z z.d = sample z.t := by
  simp [reader, loft, tune, met, dial, hd, Colors.sample,
    hs.job, hs.kit, ht.job, ht.kit, he]

end Stop

variable [Display] [Scope] [Venue] [Cal.SiteCore] [Cal.SiteData]
variable {e : Cal.Env} {P : ℝ} {o : Station} {b : Req} {l : Filter Stop}
local notation "j" => Cmd.job (cmd o)
local notation "k" => (1 + Job.loss (j) : ℕ)

lemma readings [MarkAPI]
    (hs : Procession e P o b l Stop.s Stop.q)
    (ht : Procession e P o b l Stop.t Stop.r)
    (hp : TendsCOn ↑(k) l Stop.met 0 (interior keyhole))
    (hd : ∀ u, Tendsto (fun z => z.dial u) l (𝓝 0)) :
    TendsSampleAt (j) 1 l (Stop.reader o) (fun _ => sample o) 0 := by
  rw [Tour.sample_eq hs]
  refine (MarkAPI.execute (hs.base.works.of_le (Tour.highN hs)) hs.keyed.mounted.accepts
    (g := Stop.loft) (z := Stop.tune) (g₀ := fun _ => (site o).i)
    (z₀ := fun _ => (cmd o).knobs) ?_ ?_ hs.slip).sample
  · refine ⟨fun y hy => ?_, .of_forall fun _ => hs.metric.periodic, ?_⟩
    · have h := keyhole_subset_socketRegion (interior_subset hy)
      have a := hs.metric.of_le (Nat.add_le_add_right (Tour.highN hs) _)
      refine Bichar.plotAt_of_symm ?_ (by exact_mod_cast (by
        have := (j).loss_bound; omega : 2 ≤ k)) (a.base y h).sliced ?_ ?_
      · have t := tendsCAt_id (n := (k : ℕ)) (l := l) (x := ((0 : ℝ), y))
        simpa only [Function.comp_def, Pi.zero_apply, smul_zero, add_zero] using!
          (t.snd.andThen (a.tends y h)).add (t.fst.smul (t.snd.andThen (hp y hy)))
      · exact (continuous_snd.tendsto ((0:ℝ),y)).eventually
           ((a.base y h).sliced_near.mono fun _ t => t.isSymm)
      · filter_upwards [(tendsto_id.prodMap continuousAt_snd).eventually
          ((a.sliced y h).and (ht.metric.sliced y h))] with v hv
        exact hv.1.isSymm.add (((hv.2.isSymm.sub hv.1.isSymm).smul v.1.d⁻¹).smul v.2.1)
    · filter_upwards [tendsto_fst.eventually (hs.metric.eventuallyPeriodic.and
        ht.metric.eventuallyPeriodic)] with v hv
      intro x
      simp only [Stop.loft, Stop.met, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, hv.1 x, hv.2 x]
  · intro u hu
    simpa only [smul_zero, add_zero] using!
      (tendsCAt_const (hs.knobs u hu)).add (tendsCAt_id.smul (tendsCAt_const (hd u)))
        (x := (0 : ℝ)) (n := (1 : ℕ))

end

/-! ## Using the conditional law for plot hypotheses -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {B : Type} {x : Hy E}

abbrev law (z : Hy B) : Hy (Filter B) := distAt YY z

lemma projects (z : Hy B) {C : Type} (f : B → C) {l : Hy (Filter C)}
    (h : InHalo YY l (f z)) :
    Ev (Tendsto f (law z) l) :=
  (nearAt_iff h.std).mp h.near

omit [NormedSpace ℝ E] in
lemma jointly (z : Hy B) (sx : Std YY x) {p : Hy (B × E → Prop)} (sp' : Std YY p)
    (h : ∀ y : Hy E, NearStd YY x y → Ev (p (z,y))) :
    Ev (∀ᶠ q in law z ×ˢ 𝓝 x, p q) := by
  obtain ⟨r,sr,rp,w⟩ := OnPatch.of_ev (p := fun y => p (z,y)) fun _ hy =>
    h _ ((NearStd.iff_dist sx).mpr (by simpa only [dist_eq_norm] using hy))
  have t : Ev (∀ᶠ b in law z, ∀ y, ‖y - x‖ ≤ r → p (b,y)) :=
    (mem_distAt (s := {b | ∀ y, ‖y - x‖ ≤ r → p (b,y)}) (by ustd [sr,sx,sp'])).mpr
      (ev_forall.mpr fun y => ev_imp.mpr (w y))
  simp only [← dist_eq_norm] at t
  filter_upwards [t,rp] with _ t hr using eventually_prod_iff.mpr
    ⟨_,t, _, Metric.closedBall_mem_nhds x hr, fun h _ h' => h _ h'⟩

lemma along (z : Hy B) (f : B → E → F) {n : Hy ℕ} (sn : Std YY n) (sx : Std YY x)
    (h : ∀ y : Hy E, NearStd YY x y →
      Ev (ContDiffAt ℝ n (f z) y) ∧ jnorm n (f z) y ≺[yy] 1) :
    Ev (TendsCAt n (law z) f 0 x) := by
  have cd := jointly z sx (sn.map (fun n q => ContDiffAt ℝ n (f q.1) q.2))
    (fun y hy => (h y hy).1)
  have sl : Std YY (law z) := (inHalo_distAt YY z).std
  have t : Ev (∀ ε : ℝ, 0 < ε → ∀ᶠ q in law z ×ˢ 𝓝 x,
      dist (jnorm n (f q.1) q.2) 0 < ε) := by
    refine (Std.ev_forall (k := YY) ?_).mpr fun ε s => ev_imp.mpr fun e => ?_
    · ustd [sl,sn,sx]
    · simp only [Real.dist_eq, sub_zero]
      exact jointly z sx (by ustd [sn,s]) fun y hy =>
        Budget.infinitesimal_level_iff.mp (h y hy).2 ε s e
  exact filter_all _ => TendsCAt.of_tendsto_jnorm ¡cd (Metric.tendsto_nhds.mpr ¡t)

end

omit [NormedSpace ℝ E] in
lemma wiggle {x y a : Hy E} (h : NearStd YY a x) (hw : ‖y - x‖ ≺[yy] 1) :
    NearStd YY a y := h.of_close (by simpa only [dist_eq_norm] using hw)

/-! ## Straight-path criterion -/

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

abbrev job : Hy Job := (cmd generic).job
abbrev fee : Hy ℕ := 1 + job.loss

structure Pier (z : Hy Stop) : Prop where
  left : Lodged z.s z.q
  right : Lodged z.t z.r
  d_ne : Ev (z.d ≠ 0)
  d : NearStd YY 0 z.d
  slip : Ev (z.q.slip = z.r.slip)
  knobs (u : Hy Knob) : NearStd YY 0 (z.dial u)

  met {x y : Hy (V 4)} (hx : Ev (x ∈ socketRegion)) (hy : NearStd YY x y) :
    Ev (ContDiffAt ℝ fee z.met y) ∧ jnorm fee z.met y ≺[yy] 1

variable [Resort]
open Resort (tour station)

lemma std_job : Std YY job := station.map fun s => (cmd s).job
lemma std_fee : Std YY fee := std_job.map fun j => 1+j.loss

namespace Pier
variable {z : Hy Stop} (h : Pier z)
include h

lemma ends : Ev (Stop.reader generic z 0 = sample z.s ∧
     Stop.reader generic z z.d = sample z.t) :=
  filter_all _ => Stop.ends ¡(h.left.same) ¡(h.right.same) ¡(h.d_ne)
    ((¡(h.left.locker)).slip.trans ((¡h.slip).trans (¡(h.right.locker)).slip.symm))

lemma hp : Ev (TendsCOn fee (law z) Stop.met 0 (interior keyhole)) := by
  have sl : Std YY (law z) := (inHalo_distAt YY z).std
  unfold TendsCOn
  refine (Std.ev_forall (k := YY) ?_).mpr fun x sx => ev_imp.mpr fun hx =>
    along _ _ std_fee sx fun _ hy => h.met (hx.mono fun hx =>
      keyhole_subset_socketRegion (interior_subset hx)) hy
  ustd [std_fee,sl]

omit [Scope] [Cal.SiteCore] [Cal.SiteData] [Cal.CoreSeed] [Cal.Device]
  [Cal.Program] [Built] [Cal.BootPlan] [Resort] in
lemma hd : Ev (∀ u, Tendsto (fun r => Stop.dial r u) (law z) (𝓝 0)) := by
  have sl : Std YY (law z) := (inHalo_distAt YY z).std
  refine (Std.ev_forall (k := YY) ?_).mpr fun u su => ?_
  · ustd [sl]
  · have t := (nearAt_iff (Std.const (𝓝 (0 : ℝ)))).mp (h.knobs u).near
    filter_upwards [t,su.given_eq] with i ti eu
    have g : Tendsto (fun k => (@z k).dial (@u k)) (Ultra.Frame.given YY i) (𝓝 0) := ti
    change Tendsto (fun k => (@z k).dial (@u i)) (Ultra.Frame.given YY i) (𝓝 0)
    exact g.congr' (eu.mono fun k e => congrArg (@z k).dial e)

variable [MarkAPI]

lemma lifts : Ev (TendsSampleAt job 1 (law z) (Stop.reader generic)
    (fun _ => sample generic) 0) := by
  have l := projects z (fun x => (x.s,x.q)) h.left.here
  have r := projects z (fun x => (x.t,x.r)) h.right.here
  exact filter_all _ => readings ((¡tour).reindex ¡l) ((¡tour).reindex ¡r) ¡(h.hp) ¡(h.hd)

omit [MarkAPI] in
lemma gap (f : Hy (Sample → E → F)) (sf : Std YY f)
    {x₀ x : Hy E} (hx : NearStd YY x₀ x)
    (ht : Ev (TendsCAt ↑(1 : ℕ) (law z)
      (fun i y => f (Stop.reader generic i y.1) y.2)
      (fun y => f (sample generic) y.2) (0,x₀))) :
    ‖f (sample z.s) x - f (sample z.t) x‖ ≲[yy] z.d := by
  have p := (NearStd.const (k := YY) (0 : ℝ)).prod hx
  have g := halo_lipschitz (b := yy)
    (f := fun y => f (Stop.reader generic z y.1) y.2)
    (fun _ hw => ((inHalo_distAt YY z).nearJet (.const 1)
      (by ustd [sf,station]) (by ustd [sf,station]) (wiggle (.refl p.std) hw) ht).jet)
    (tiny p) (tiny (h.d.prod hx))
  refine .trans (.of_ev_eq ?_) (g.trans (.of_abs_le ?_))
  · exact h.ends.mono fun e => by rw [← e.1, ← e.2]
  · exact .of_forall (by intro; simp [Prod.norm_def])

omit [MarkAPI] in
lemma gap₀ (f : Hy (Sample → F)) (sf : Std YY f)
    (ht : Ev (TendsCAt ↑(1 : ℕ) (law z)
      (fun i y => f (Stop.reader generic i y))
      (fun _ => f (sample generic)) 0)) :
    ‖f (sample z.s) - f (sample z.t)‖ ≲[yy] z.d :=
  h.gap (fun s _ => f s) (by ustd [sf]) (.const (0:ℝ))
    (ht.mono fun ht => (tendsCAt_id (x := ((0:ℝ),(0:ℝ)))).fst.andThen ht)

section
variable {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets))
local notation "x₀" => Sample.event (sample generic) (Socket.cord w)
local notation "ft" => flower basis
include hw

lemma phase {x : Hy (V 4)} (hx : NearStd YY x₀ x) :
    ‖(sample z.s).U w x - (sample z.t).U w x‖ ≲[yy] z.d :=
  h.gap (fun s => s.U w) (by ustd [Resort.std_socket hw]) hx
    (filter_all _ => (¡(h.lifts)).U w ((¡(Resort.center.plaid)).socket ¡hw))

variable [ReadingAPI]

lemma event : Ev (TendsCAt ↑(1 : ℕ) (law z)
    (fun i y => (Stop.reader generic i y).event w.cord) (fun _ => x₀) 0) := by
  filter_upwards [h.lifts,Resort.center.plaid,hw] with _ l p hw
  have t := ReadingAPI.tends l p.registered.good
    (fun _ hg => (p.registered.regular.tetrad _ hg).scale.ne')
  exact t.event _ (job.c.mem_sockets.mp (p.socket hw))

lemma center :
    ‖(sample z.s).event w.cord - (sample z.t).event w.cord‖ ≲[yy] z.d :=
  h.gap₀ (fun s => s.event w.cord) (by ustd [Resort.std_socket hw]) (h.event hw)

lemma side {x : Hy (V 3)} (hx : NearStd YY (sp x₀) x) :
    ‖(ft z.s w).side x - (ft z.t w).side x‖ ≲[yy] z.d := by
  refine .trans (.of_ev_eq ?_) (h.gap (fun s => (leaf basis job.d s w).side)
    (by ustd [Resort.std_socket hw, Resort.std_basis, std_job]) hx ?_)
  · filter_upwards [h.left.same,h.right.same] with _ l r
    simp only [flower,l.job,r.job,job]
  · filter_upwards [hw,Resort.center.plaid,h.lifts,h.event hw] with _ hw p l t
    have i := tendsCAt_id (n := (1:ℕ)) (l := law z) (x := ((0:ℝ), sp x₀))
    exact tends_side basis (j := job) (w := w) (n := (1:ℕ)) (l := law z) (x := ((0:ℝ), sp x₀))
      (v := fun _ => Prod.snd) (v' := Prod.snd)
      (s := fun r x => Stop.reader generic r x.1) (t := fun _ => sample generic)
      (fun k hk => i.fst.andThen (l.knob k hk)) (p.socket hw) (i.fst.andThen t) i.snd
end

variable [Colors] [Brush] [Scale] [ReadingAPI]

lemma pointwise (d : z.d ≲[yy] room 0.8) :
    Pointwise z.s z.t 0.8 where
  offset {w} hw := by
    have a := h.left.center hw
    have s := a.map_const (spCLM 3).continuous
    simp only [Brush.face₀]
    exact ⟨(h.center hw).trans d, fun hx => (h.phase hw (wiggle a hx)).trans d,
      fun hx => (h.side hw (wiggle s hx)).trans d⟩
  frame {g} hg := by
    simp only [Brush.frame]
    exact (h.gap₀ (fun s => s.frame g) (by ustd [Resort.std_gate hg])
      (filter_all _ => (¡(h.lifts)).frame g ((¡(Resort.center.plaid)).gate ¡hg))).trans d
  scale {g} hg := by
    simp only [Brush.scale]
    have x := h.gap₀ (fun s => s.scale g) (by ustd [Resort.std_gate hg])
      (filter_all _ => (¡(h.lifts)).scale g ((¡(Resort.center.plaid)).gate ¡hg))
    simp only [Real.norm_eq_abs] at x
    exact .trans (.of_abs_le (.of_forall (by intro; rw [abs_abs]))) (x.trans d)

end Pier

end

/-! ## The twist supplies the straight path -/

lemma smooth {a x y : Hy E} (f : E → F)
    (hx : NearStd YY a x) (hy : NearStd YY a y) (hf : Ev (ContDiffAt ℝ 1 f a)) :
    ‖f x - f y‖ ≲[yy] ‖x - y‖ :=
  halo_lipschitz (fun _ hw =>
    ((wiggle (.refl hx.std) hw).nearJet (.const 1) (.const f)
      (by simpa only [Nat.cast_one] using hf)).jet) (tiny hx) (tiny hy)

variable [Scale]
abbrev d : Hy ℝ := room 0.8
abbrev amount : Hy ℝ := hh ^ (0.98 : ℝ)

section
variable (ok : Scale.Ok)
include ok

lemma little {α : ℝ} (h : 1.02 * 0.8 < α) : hh ^ α ≺[yy] d :=
  fun n => (ok.rpow_lt_rpow (.const α) (.const _)).mpr (.of_forall h) (n.mono level_le_sub)

lemma little_inv {α : ℝ} (h : 1.02 * 0.8 < α) : d⁻¹ * hh ^ α ≺[yy] 1 := by
  ugrow [little ok h]

lemma little_d : d ≺[yy] 1 :=
  fun n => ok.strict_rpow (.const _) (.of_forall (by norm_num)) (n.mono level_le_sub)
end

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

abbrev visit (q r : Hy Req) : Hy Stop :=
  ⟨factory q,q,factory r,r,d⟩

variable [Resort] [MarkAPI]

omit [Scale] in
lemma fee_le : Ev ((fee : ℝ) ≤ depth * (3/20 : ℝ)) := by
  filter_upwards [loss_le] with _ p
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
  suffices fee * 20 ≤ depth * 3 by exact_mod_cast this
  exact p

variable [TiltLip] {q r : Hy Req} (h : TiltChange q r amount)
local notation "s" => factory q
local notation "t" => factory r
include h

lemma value {x y : Hy (V 4)} (hx : Ev (x ∈ socketRegion)) (hy : NearStd YY x y) :
    ‖(site t).i y - (site s).i y‖ ≲[yy] amount := by
  have a := Resort.ticket h.left
  have b := Resort.ticket h.right
  refine .trans (.of_ev_eq ?_) ((smooth decode (a.glint hy hx).near (b.glint hy hx).near
    (.of_forall (decode_cd contDiffAt_id))).trans (TiltLip.u h y))
  exact filter_all _ => by rw [¡(a.decoded hy hx),¡(b.decoded hy hx),norm_sub_rev]

lemma visit_pier [KnobLip] (ok : Scale.Ok) : Pier (visit q r) := by
  have a := Resort.ticket h.left
  have b := Resort.ticket h.right
  refine ⟨a,b,(ok.rpow_pos _).mono ne_of_gt, ?_,
    h.update.mono (fun e => (congrArg Req.slip e).symm), ?_, ?_⟩
  · exact ⟨.const 0, (nearAt_real_iff (.const 0)).mpr (by simpa using little_d ok)⟩
  · intro u
    refine ⟨.const 0, (nearAt_real_iff (.const 0)).mpr ?_⟩
    change d⁻¹ * ((cmd t).knobs u - (cmd s).knobs u) - 0 ≺[yy] 1
    have sm : amount ≺[yy] d := little ok (by norm_num)
    have g : (cmd t).knobs u - (cmd s).knobs u ≲[yy] amount :=
      .trans (.of_abs_le (.of_forall (abs_sub_comm _ _).le)) (KnobLip.knobs h u)
    simp only [sub_zero]
    ugrow [g, sm]
  · intro x y hx hy
    have j := interpolate ok (x := y) (f := (site t).i - (site s).i)
      (Budget.level_powers _ deep_std) (fun _ hw => value h hx (wiggle hy hw))
      (fun _ hw => (b.metric (wiggle hy hw) hx).jet.sub (a.metric (wiggle hy hw) hx).jet)
      (.of_forall (by norm_num)) (.of_forall (by norm_num)) fee_le
    have k := j.const_smul (.refl (x := d⁻¹))
    exact ⟨k.cd, fun n => little_inv ok (by norm_num) (n.trans k.bound)⟩

lemma carry (ok : Scale.Ok) {x y a : Hy (V 4)}
    (hx : NearStd YY a x) (hy : NearStd YY a y)
    (hr : Ev (a ∈ socketRegion)) (e : ‖x - y‖ ≲[yy] d) :
    ‖field s x - field t y‖ ≲[sub] hh ^ (0.8 : ℝ) := by
  have l := Resort.ticket h.right
  have met := halo_lipschitz
    (fun _ hw => (l.metric (wiggle (.refl hx.std) hw) hr).jet.of_le deep₁)
    (tiny hx) (tiny hy)
  have f : ‖field t x - field t y‖ ≲[yy] d := by
    refine .trans (.of_ev_eq ?_) ((smooth encode (l.metric hx hr).value
      (l.metric hy hr).value ?_).trans (met.trans e))
    · exact filter_all _ => by rw [← ¡(l.decoded hx hr), ← ¡(l.decoded hy hr),
        encode_decode, encode_decode]
    · exact (Resort.center.sliced (.refl hx.std) hr).mono fun p =>
        encode_cd contDiffAt_id (sliced_entry p).ne'
  have g : ‖field s x - field t x‖ ≲[yy] d :=
    (TiltLip.u h x).trans (little ok (by norm_num)).bound
  exact relax ok (.of_forall (by norm_num))
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      (norm_sub_le_norm_sub_add_norm_sub _ _ _))) (g.add f))

variable [Colors] [Brush] [ReadingAPI] [KnobLip]

lemma twist (ok : Scale.Ok) : Colors.Motion s t 0.8 :=
  motion ok (.const _) (.of_forall (by norm_num))
    (Resort.ticket h.left) (Resort.ticket h.right)
    ((visit_pier h ok).pointwise (.refl d))

lemma vary (ok : Scale.Ok) : Gloss.Vary s t := by
  have l := Resort.ticket h.left
  have b := Resort.ticket h.right
  have same {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) (i : Hy ℤ) :
      ‖field s (Colors.face s w i).center - field t (Colors.face t w i).center‖
        ≲[sub] hh ^ (0.8 : ℝ) := by
    simp only [Brush.center]
    exact .trans (.of_ev_eq (filter_all _ => by
      rw [(¡(l.plaid)).periodic,(¡(b.plaid)).periodic]))
      (carry h ok (l.center hw) (b.center hw) (Resort.center.region hw)
        ((visit_pier h ok).center hw))
  exact ⟨same, fun hg i => by
    have f := same (hg.mono fun hg => in_mem hg 0) i
    simp only [Brush.center_arm] at f; exact f⟩

end Bend

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Colors] [Brush] [Resort] [MarkAPI] [ReadingAPI] [TiltLip] [KnobLip]
variable [Frame.ReadingAPI] [Frame.ZoomAPI]

theorem makeGloss : ColorsGloss where
  gloss_generic := Resort.center.coat
  gloss h := (Resort.ticket h).coat
  twist ht hu e := Bend.vary (ht.change hu e) ht.ok

theorem makeColorsOK [Cal.DeviceOK] [Cal.ProgramOK] [StockOK] [WriterMap] [Cal.BootSpecs]
    [Knot.API] [BladeRicci] [ColorsExec] : ColorsOK where
  std_face := Brush.std_face
  std_mark := Brush.std_mark
  std_frame := Brush.std_frame
  std_scale := Brush.std_scale
  std_red := Brush.std_red Resort.std_turf
  face_add := .of_forall Brush.face_add
  mark_add := .of_forall Brush.mark_add
  hinge_add := .of_forall Brush.hinge_add
  red_add := .of_forall Brush.red_add
  axes := ⟨_, .of_forall Brush.axes⟩
  gate_inj := Resort.gate_inj
  link_inj := Resort.link_inj
  apart := Resort.apart
  good_generic := Resort.center.good
  good h := (Resort.ticket h).good
  focused h := focused h
  close := close
  twist ht hu e := Bend.twist (ht.change hu e) ht.ok

end Tilt

/-!
## The actual ribbons: calendar synthesis

Pass the binding of the reads to actual cycles. Smooth the full
section preserving the absolute marking jet: in particular the
hinge charts (and Jacobian) needed for synthesis retain their jets,
since this is all determined by finite jets with exact inversion.
-/
section Calendar

open FacePatch

lemma touch_normal {f g : Hy Face} (h : Face.Touch f g) : Ev (f.normal = g.normal) := by
  filter_upwards [h.phase, h.center, one_le_J] with _ t c j
  funext k
  rw [Face.normal, Face.normal, pd, pd, t.fderiv_eq j, c]

lemma touch_resonant {h h₀ : Hy Hinge} (t : Hinge.TouchIn h h₀)
    (w : Face.Touch (h.arm none) (h₀.arm none))
    {r : Hy ℝ} (hr : Ev (h₀.Resonant r)) :
    Ev (h.Resonant r) := by
  have a : Ev (∀ k, (h.arm (some k)).normal = (h₀.arm (some k)).normal) :=
    ev_forall.mpr fun k => touch_normal (t.arm k)
  filter_upwards [hr,a,touch_normal w] with _ hr a o
  simp only [Hinge.Resonant, a, o]
  exact hr

lemma jnorm_equal {n : ℕ} {x : V 4} {f g : V 4 → ℝ} (h : EqJet n f g x) :
    jnorm n f x = jnorm n g x := by
  apply le_antisymm
  · exact jnorm_le_iff.mpr fun i m => by rw [h.eq i m]; exact iteratedFDeriv_le_jnorm m
  · exact jnorm_le_iff.mpr fun i m => by rw [← h.eq i m]; exact iteratedFDeriv_le_jnorm m

lemma touch_resonantJet [Scale] {h h₀ : Hy Hinge} (t : Hinge.TouchIn h h₀)
    (w : Face.Touch (h.arm none) (h₀.arm none))
    (c : Ev ((h.arm none).center = h.mark)) {r : Hy ℝ} (hr : Hinge.ResonantJet h₀ r) :
    Hinge.ResonantJet h r := by
  unfold Hinge.ResonantJet at *
  apply lim_congr hr
  filter_upwards [w.phase,t.signed,t.mark,c] with _ p u m c
  rw [c] at p
  rw [← m]
  exact (jnorm_equal (p.sub ((EqJet.const r).mul u))).symm

namespace Year
private lemma swap {α : Type} {p : Hy (α → Prop)} {q : Hy (α → ℤ → Prop)}
    (h : ∀ i : Hy ℤ, Ev (∀ a, p a → q a i)) :
    Ev (∀ a, p a → ∀ i, q a i) := by
  have e : Ev (∀ i a, p a → q a i) := ev_forall.mpr h
  exact e.mono fun t a ha i => t i a ha

open Ribbons (cut)
open Colors (face)

variable [Bench] [Stock] [Colors] [Cal.Device] [Annual]

abbrev stock : Hy (ℤ → Station) := fun i => ticket (cal.label i)

@[instance_reducible] def ribbons [Silk] : Ribbons where
  mark g i := Colors.mark (stock i) g i
  cut w i := polish (actual (cal.label i)).req.h (face (stock i) w i)

attribute [local instance] ribbons

variable [Built] [Cal.Program] [AnnualOK] [ColorsOK]

lemma good (i : Hy ℤ) : Colors.Good (stock i) :=
  ColorsOK.good (AnnualOK.late _).tiny

lemma wheel (i : Hy ℤ) :
    Binding.Sharp (face (stock i)) (Colors.hinge (stock i)) (Colors.red (stock i)) i :=
  (good i).at_cycle i

variable [Silk]

lemma timing : Binding.Timing cut Ribbons.mark where
  center_arm := swap fun i => (good i).timing.center_arm.mono fun t a h => t a h i
  center_link := swap fun i => (good i).timing.center_link.mono fun t a h => t a h i
  rad_face := swap fun i => (good i).timing.rad_face.mono fun t a h => t a h i
  rad_mark := swap fun i => (good i).timing.rad_mark.mono fun t a h => t a h i
  time_face := swap fun i => (good i).timing.time_face.mono fun t a h => t a h i
  time_mark := swap fun i => (good i).timing.time_mark.mono fun t a h => t a h i
  near_face hw i := (good i).timing.near_face hw i
  near_mark hg i := (good i).timing.near_mark hg i
  time_link := ev_forall.mpr fun _ => ev_imp.mpr fun he =>
    ev_forall.mpr fun d => ev_forall.mpr fun i =>
      filter_all _ => (¡((good i).timing.time_link)) _ ¡he d i

variable [Display] [Scope] [Venue] [Channel] [Cal.SiteCore] [Cal.SiteData]
variable [Cal.CoreSeed] [Cal.BootPlan] [Brush] [Resort]
variable [MarkAPI] [ReadingAPI] [Silk.OK]

section
variable [Scale] {i : Hy ℤ} (hi : AliveCycle i)
include hi

lemma transfer {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    SoftFace (cut w i) ∧ NearFace (cut w i) (face (stock i) w i) (400 * A) ∧
      Face.Touch (cut w i) (face (stock i) w i) := by
  have l := hi.plate.live
  have p := Resort.ticket l.tiny
  have r := p.raw hw i
  obtain ⟨t,n,z⟩ := Silk.OK.success l.ok l.huge_ticket l.h l.h_pos (r.mono deep) (by
    apply OnPatch.lim.mono
    intro x hx
    have b : ‖x‖ ≲[Budget.level YY] 1 := by
      have c := r.center
      let y : Hy (V 3) := sp (face (stock i) w i).center
      change ‖x - y‖ ≲[Budget.level YY] 1 at hx
      change ‖y‖ ≲[Budget.level YY] 1 at c
      ugrow [hx,c,show Ev (‖x‖ ≤ ‖x - y‖ + ‖y‖) from .of_forall (norm_le_norm_sub_add _ _)]
    simp only [Brush.side]
    exact ⟨.of_forall (cd_side ..).contDiffAt, fun _ => p.side_all hw b⟩)
  exact ⟨t, n.congr (.of_forall rfl) (.of_forall (Brush.complete ..)),
    t.sharp, (wheel i).sharp hw, .of_forall rfl, .of_forall rfl, z⟩

lemma touch {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    Face.Touch (cut w i) (face (stock i) w i) := (transfer hi hw).2.2

lemma touch_zero {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets))
    (hz : Ev ((face (stock i) w i).phase (face (stock i) w i).center = 0)) :
    Ev ((cut w i).phase (cut w i).center = 0) :=
  filter_all _ => (¡((touch hi hw).phase)).value.trans ¡hz

variable {g : Hy Gate}
local notation "base" => Colors.hinge (stock i) g i
local notation "real" => Ribbons.hinge g i

lemma touch_in (hg : Ev (g ∈ circuit.gates)) :
    Hinge.TouchIn real base :=
  ⟨((wheel i).ingress hg).inputs, .of_forall rfl, fun k =>
    touch hi (hg.mono fun h => in_mem h k)⟩

lemma touch_out (he : Ev (g ∈ circuit.emitters)) :
    Face.Touch ((real).arm none) ((base).arm none) :=
  touch hi (he.mono fun e =>
    circuit.arm_mem_sockets.mpr (circuit.away_mem_arms.mpr e))

lemma logic (he : Ev (g ∈ circuit.emitters)) :
    Hinge.Logic real ∧ Hinge.Jets real base := by
  have t := touch_in hi (logic_gate he)
  obtain ⟨l,o,p,j⟩ := ((wheel i).logic he).touch t.mark t.arm (touch_out hi he)
  exact ⟨l,o,p,j⟩

lemma writes (hw : Ev (g ∈ circuit.writes)) :
    Hinge.Writes real (Ribbons.red g i) :=
  let t := touch_in hi (bank_gate hw)
  ((wheel i).writes hw).touch t.mark t.arm

lemma ingress (hg : Ev (g ∈ circuit.gates)) : Hinge.Ingress real := by
  by_cases hw : Ev (g.kind = .write)
  · exact (writes hi (filter_all _ => circuit.mem_writes.mpr ⟨¡hg,¡hw⟩)).toIngress
  · exact (logic hi
      (filter_all _ => circuit.mem_emitters.mpr ⟨¡hg,¡(ev_not.mpr hw)⟩)).1.toIngress

lemma sharp : Binding.Sharp cut Ribbons.hinge Ribbons.red i where
  sharp hw := (touch hi hw).left
  phase_arm := ev_forall.mpr fun a => ev_imp.mpr fun ha =>
    touch_zero hi (ha.mono fun h => circuit.arm_mem_sockets.mpr h)
      (filter_all _ => (¡((wheel i).phase_arm)) a ¡ha)
  phase_stable := ev_forall.mpr fun e => ev_imp.mpr fun he =>
    touch_zero hi (he.mono fun h => circuit.link_mem_sockets.mpr h)
      (filter_all _ => (¡((wheel i).phase_stable)) e ¡he)
  side_link := (wheel i).side_link
  logic he := (logic hi he).1
  writes := writes hi
  ingress := ingress hi
  resonant := ev_forall.mpr fun g => ev_imp.mpr fun he =>
    touch_resonant (touch_in hi (logic_gate he)) (touch_out hi he)
      (filter_all _ => (¡((wheel i).resonant)) g ¡he)

lemma focused : Binding.Focused (actual (cal.label i)) cut Ribbons.hinge i := by
  have f := ColorsOK.focused hi.plate.live i
  refine ⟨fun he => like_touch (f.lens he)
      (touch hi (he.mono fun h => circuit.link_mem_sockets.mpr h))
      (touch hi (he.mono fun h => circuit.link_mem_sockets.mpr h))
      (filter_all _ => ((¡(timing.center_link)) _ ¡he i).symm)
      (filter_all _ => (¡((sharp hi).phase_stable)) _ ¡he),
    ?_⟩
  exact fun he => touch_resonantJet (touch_in hi (logic_gate he)) (touch_out hi he)
    (logic hi he).1.center_out (f.resonance he)

end

theorem success : RibbonsOK where
  timing := timing
  clean_mark := .of_forall fun _ _ => rfl
  clean_center := .of_forall fun _ _ => rfl
  clean_side := .of_forall fun _ _ => rfl
  sharp := sharp
  focused := focused
  jets hi _ he := (logic hi he).2
  soft hi _ hw := (transfer hi hw).1
  phase hi := ev_forall.mpr fun _ => ev_imp.mpr fun hw => (touch hi hw).jzero
  normal hi := ev_forall.mpr fun _ => ev_imp.mpr fun hw => touch_normal (touch hi hw)
  near hi _ hw := (transfer hi hw).2.1
  near_close hi _ ht e _ hw := by
    have a : Std YY A := (std_giant (by decide)).mono (by decide)
    have p : Ev (0 < A) := (Std.const _).lt_giant (show 0 < _ from by decide)
    exact ((transfer hi hw).2.1.trans ((ColorsOK.close hi.plate.live ht e).near hw _)
      (ht.ok.strict_rpow (a.map (fun n => (400:ℝ) * n)) (p.mono fun h => by positivity))).mono
      (ht.ok.rpow_le (.of_forall (by intro; gcongr; norm_num)))

end Year

end Calendar

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Canvas.makeGloss SmoothBranching.CPU.Canvas.makeColorsOK

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Canvas.Year.ribbons SmoothBranching.CPU.Canvas.Year.success

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
