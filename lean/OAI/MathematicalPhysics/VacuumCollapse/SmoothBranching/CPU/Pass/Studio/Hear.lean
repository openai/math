module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.SensorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Acoustic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Comb
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Two-wing readings

We apply the through-flight `Ripple` properties on the two sides of a dark
sensor. We see the through-leg reading as oriented from the varied end
(the sensing junction) toward the far end; in particular, we read
backwards through the first leg.

* The endpoint Acoustic.phase-space path for this reading touches the variation
  along the wavefront (`Contact`). Indeed position is specified in chart
  coordinates (up to the left label), the variation of that label is
  infinitesimal and the momentum variation agrees with that along the
  wavefront.
* The through-leg ray variations decay. Thus one-wing readings
  (`record`) are bounded even for fields with a growth allowance.

See Ci4.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped FilterAll

section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Geo Ch Acoustic Ultra Param Filter Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

def pick {α : Type*} (w : Bool) (x y : α) := if w then x else y

def needle (w : Bool) (b : Bow) : AimPath :=
  fun x => pick w b.start b.finish (tintAim w x)

def tip (w : Bool) (b : Bow) :=
  pick w (b.l 0) (b.r 0)

def tail (w : Bool) (b : Bow) :=
  pick w (b.r 0) (b.l 0)

attribute [local simp] pick needle tip tail tint_zero
variable (w : Bool)
section
variable {u : Fld} {b : Bow}

lemma diff_tint : DifferentiableAt ℝ (tintAim w) 0 := by
  rw [funext (tint_smul w)]
  exact differentiableAt_id.smul_const _

lemma span (b : Bow) : uIcc (tip w b) (tail w b) = uIcc (b.l 0) (b.r 0) := by
  cases w
  · exact uIcc_comm ..
  · rfl

@[simp] lemma tint_l (x : ℝ) (b : Bow) : b.l (tintAim w x) = b.l 0 := by
  cases w <;> rfl

@[simp] lemma tint_r (x : ℝ) (b : Bow) : b.r (tintAim w x) = b.r 0 := by
  cases w <;> rfl

structure Segment (u : Fld) (b : Bow) : Prop where
  carrier : Carrier b.g u
  through : Through b.g strip (b.l 0) (b.start 0) (b.r 0)
  diff : DifferentiableAt ℝ b.start 0

namespace Segment
variable (h : Segment u b)
include h

lemma begin_diff : DifferentiableAt ℝ (fun x => b.start (tintAim w x)) 0 :=
  .comp _ (by simpa using h.diff) (diff_tint w)

lemma diff_needle : DifferentiableAt ℝ (needle w b) 0 := by
  cases w
  · change DifferentiableAt ℝ (fun x => ray b.g (b.l 0) (b.start (tintAim false x)) (b.r 0)) 0
    refine .comp (g := fun q => ray b.g (b.l 0) q (b.r 0)) _ ?_ (h.begin_diff false)
    simpa using (cd_phase h.through.lives.cd1).differentiableAt (by simp)
  · exact h.begin_diff true

lemma oriented : Through (picture u) strip (tip w b) (needle w b 0) (tail w b) := by
  rw [h.carrier.picture_iff]
  cases w
  · simpa [Bow.finish, Bow.path] using h.through.rev
  · simpa using h.through

lemma over : ∀ᶠ x in 𝓝 0, Through b.g strip (b.l 0) (b.start (tintAim w x)) (b.r 0) := by
  have d := (h.begin_diff w).continuousAt.tendsto
  simp only [tint_zero] at d
  exact (tendsto_const_nhds.prodMk_nhds (d.prodMk_nhds tendsto_const_nhds)).eventually
    (h.through.eventually isOpen_strip)

lemma phase_path {v : ℝ} (hv : v ∈ uIcc (b.l 0) (b.r 0)) :
    Acoustic.phase u (needle w b) (tip w b) v =ᶠ[𝓝 0] fun x => b.path (tintAim w x) v := by
  filter_upwards [h.over w] with x o
  simp only [Acoustic.phase, needle, Bow.path, tint_l]
  rw [← h.carrier.ray_picture (o.sub hv)]
  cases w
  · have r := h.carrier.picture_iff.mpr o
    simpa [h.carrier.ray_picture o, Bow.finish, Bow.path] using
      r.lives.comp (r.lives.sub hv)
  · rfl

lemma phase_zero {v : ℝ} (hv : v ∈ uIcc (b.l 0) (b.r 0)) :
    Acoustic.phase u (needle w b) (tip w b) v 0 = b.path 0 v := by
  simpa only [tint_zero] using (h.phase_path w hv).eq_of_nhds

lemma backward (m : Fld) :
    deriv (fun x => b.diffuse u m (tintAim false x)) 0 =
      record u m (tip false b) (needle false b) (tail false b) := by
  apply EventuallyEq.deriv_eq
  filter_upwards [h.over false] with x o
  simpa [Bow.diffuse, Bow.finish, Bow.path, h.carrier.ray_picture o] using!
    (h.carrier.picture_iff.mpr o).lives.action_rev (m := vary u m) |>.symm

omit h in
lemma forward (m : Fld) :
    deriv (fun x => b.diffuse u m (tintAim true x)) 0 =
      -record u m (tip true b) (needle true b) (tail true b) :=
  deriv.fun_neg

end Segment
end

/-! ## At the junction cut -/

open FacePatch
def injectDir : V 3 := tx 0 (Pi.single 0 1)

/-- The endpoint variation agrees infinitesimally with
varying along the wavefront along one transverse chart direction,
starting at the mark. -/
structure Contact (f : Hy Face) (p : Hy AimPath) : Prop where
  position : ‖(p 0).1 - sp f.center‖ ≺[ly] 1
  momentum : ‖(p 0).2 - waves f (p 0).1‖ ≺[ly] 1
  lateral : ‖deriv (fun x => conn f (p x).1) 0 - injectDir‖ ≺[ly] 1
  tangent : ‖deriv (fun x => (p x).2 - waves f (p x).1) 0‖ ≺[ly] 1

section
open SmoothBranching.Extensions
open scoped Ultra.Grow
variable {f : Hy Face} (sharp : SharpFace f) {p : Hy AimPath}
include sharp

lemma waves_jet {x : Hy (V 3)} (hx : ‖x - sp f.center‖ ≺[ly] 1) :
    JetAt ly 2 1 (waves f) x :=
  .pi fun i => ((label_jet sharp hx).of_le j3).pd i

lemma Contact.bound (h : Contact f p) : ‖(p 0).2‖ ≲[ly] 1 := by
  vgrow! [h.momentum, (waves_jet sharp h.position).val]

def coord (v : ℝ → ℝ) (x : ℝ) : V 3 := tx (v x) (x • Pi.single 0 1)

lemma lateral {v : Hy (ℝ → ℝ)} (s : v 0 ≺[ly] 1)
    (d : Ev (DifferentiableAt ℝ v 0)) (t : deriv v 0 ≺[ly] 1)
    (a : Ev (∀ᶠ x in 𝓝 0, (p x).1 = f.pos 0 (coord v x))) :
    ‖(p 0).1 - sp f.center‖ ≺[ly] 1 ∧
    ‖deriv (fun x => conn f (p x).1) 0 - injectDir‖ ≺[ly] 1 := by
  have c : ‖coord v 0‖ ≺[ly] 1 := small_tx s (by simp only [zero_smul, norm_zero]; exact small0)
  refine ⟨small_congr (sharp.pos_small small0 c)
    (filter_all _ => by rw [(¡a).self_of_nhds]), ?_⟩
  have e := (OnPatch.germ (p := fun z =>
    f.uv (tx (f.center 0 + z 0) (f.pos (z 0) (sp z))) = sp z)
      sharp.right_sp).halo_zero (small_tx small0 c)
  refine small_congr (small_tx t (show ‖(0 : V 2)‖ ≺[ly] 1 by simpa using small0)) ?_
  filter_upwards [d, a, e] with i d a e
  have g := d.hasDerivAt.tx ((hasDerivAt_id' 0).smul_const (Pi.single 0 1 : V 2))
  have eq : (fun x => conn f (p x).1) =ᶠ[𝓝 0] coord v := by
    filter_upwards [(continuousAt_const.tx g.continuousAt).eventually e, a] with x e a
    rw [a]
    simpa using! e
  rw [(g.congr_of_eventuallyEq eq).deriv]
  simp [injectDir, ← tx_sub]

end

/-! ## One long leg -/

def rim (w : Bool) (b : Bow) := pick w b.src b.dst

def labelPath (w : Bool) (b : Bow) (x : ℝ) := pick w (b.u (tintAim w x)) 0

variable [Scale]
structure Route (u : Hy Fld) (b : Hy Bow) : Prop where
  full_run : ∃ (g : Hy Met) (E : Hy ℝ), FullBVP b 0 E ∧ Run g b 0 E
  carrier : Ev (Carrier b.g u)
  ripple : Ripple b
  sharp (w : Bool) : SharpFace (rim w b)

namespace Route
open scoped Ultra.UPar
variable {u : Hy Fld} {b : Hy Bow} (h : Route u b)
include h

lemma position :
    Ev (∀ᶠ x in 𝓝 0, (needle w b x).1 = (rim w b).pos 0 (coord (labelPath w b) x)) := by
  obtain ⟨_, _, ⟨r, _, p, a⟩, _⟩ := h.full_run
  have e : Ev (∀ x, ‖x‖ ≤ r →
      (needle w b x).1 = (rim w b).pos 0 (coord (labelPath w b) x)) := by
    rw [ev_forall]
    intro x
    rw [ev_imp]
    intro m
    have z := (a (tintAim w x) (by simpa only [tint_norm])).1
    cases w
    · simpa [tintAim, Bow.outPos] using! z.atRight
    · simpa [tintAim, Bow.inPos] using! z.atLeft
  filter_upwards [p, e] with _ p e
  exact (continuous_norm.continuousAt.eventually (eventually_le_nhds (by simpa))).mono e

omit h in
lemma tiny' {x : Hy ℝ} (ok : Scale.Ok) (h : x ≲[sub] hh ^ (1 + overshoot)) :
    x ≺[ly] 1 :=
  tiny ok (h.trans ((le_err ok (by upar)).trans (le_step ok)))

lemma mark :
    labelPath w b 0 ≺[ly] 1 ∧ Ev (DifferentiableAt ℝ (labelPath w b) 0) ∧
    deriv (labelPath w b) 0 ≺[ly] 1 := by
  cases w
  · exact ⟨small0, .of_forall (differentiableAt_const 0), by
      change deriv (fun _ : ℝ => (0 : ℝ)) 0 ≺[ly] 1; simpa using small0⟩
  obtain ⟨_, _, _, r⟩ := h.full_run
  refine ⟨?_, ?_, h.ripple.label⟩
  · simpa [labelPath] using tiny' r.long.ok r.target.label
  · filter_upwards [r.target.diffLabel] with i d
    exact .comp (g := b.u) 0 (by simpa) (diff_tint true)

lemma contact (f : Hy Face) (e : Ev (rim w b = f)) : Contact f (needle w b) := by
  obtain ⟨s, d, t⟩ := h.mark w
  obtain ⟨p, q⟩ := lateral ((h.sharp w).congr e) s d t (p := needle w b)
    (filter_all _ => by rw [← ¡e]; exact ¡(h.position w))
  obtain ⟨_, _, _, r⟩ := h.full_run
  refine ⟨p, ?_, q, ?_⟩
  · cases w
    · refine small_congr (tiny' r.long.ok r.target.right)
        (filter_all _ => by rw [← ¡e, ¡(drops_zero.r b)]; simp; rfl)

    · refine small_congr (tiny' r.long.ok r.target.left)
        (filter_all _ => by rw [← ¡e, ¡(drops_zero.l b)]; simp; rfl)
  · cases w
    · exact small_congr h.ripple.momentum_right
        (filter_all _ => by rw [← ¡e, ¡(drops_zero.r b)]; rfl)
    · exact small_congr h.ripple.momentum_left
        (filter_all _ => by rw [← ¡e, ¡(drops_zero.l b)]; rfl)

lemma far : Far w (tip w b) (tail w b) := by
  obtain ⟨_, _, _, r⟩ := h.full_run
  cases w
  · exact far_left r.long.huge
  · exact far_right r.long.huge

lemma segment : Ev (Segment u b) := by
  obtain ⟨_, _, _, r⟩ := h.full_run
  exact filter_all _ => ⟨¡h.carrier, by rw [¡r.metric]; exact ¡r.through, ¡r.target.diff⟩

lemma stays :
    Ev (Through (picture u) (disc 0.1289) (tip w b) (needle w b 0) (tail w b)) := by
  obtain ⟨_, _, _, r⟩ := h.full_run
  filter_upwards [h.segment, r.times, r.inner] with _ s t g
  refine ⟨(s.oriented w).lives, fun v m => ?_⟩
  rw [span] at m
  change rad (sp (tx _ (Acoustic.phase _ _ _ v 0).1)) ≤ _
  rw [sp_tx, s.phase_zero w m]
  exact g v (by rwa [t])

lemma launch_bound :
    ‖(b.path 0 (tip w b)).2‖ ≲[ly] 1 := by
  refine Budget.Bound.trans (.of_ev_eq ?_) ((h.contact w _ (.of_forall rfl)).bound (h.sharp w))
  filter_upwards [h.segment] with _ s
  rw [← s.phase_zero w (by rw [← span w]; exact left_mem_uIcc)]
  simp only [Acoustic.phase, ray_self]

open Real (exp)

lemma frequency {v : Hy ℝ} (m : Ev (v ∈ uIcc (b.l 0) (b.r 0))) :
    ‖(Acoustic.phase u (needle w b) (tip w b) v 0).2‖ ≲[ly] exp |v - tip w b| := by
  obtain ⟨_, _, _, r⟩ := h.full_run
  have s : Ev (tip w b ∈ uIcc (b.l 0) (b.r 0)) :=
    .of_forall (by intro; rw [← span w]; exact left_mem_uIcc)
  refine Budget.Bound.trans (.of_ev_eq ?_) ((r.ratio _ _ s m).trans ?_)
  · exact filter_all _ => by rw [(¡h.segment).phase_zero w ¡m, Bow.path, ¡r.metric]
  · refine .trans (.of_ev_eq ?_) (by
      simpa only [one_mul] using (h.launch_bound w).mul (.refl (exp |v - tip w b|)))
    exact filter_all _ => by rw [Bow.path, ¡r.metric]

lemma fades : Fades u (needle w b) (tip w b) (tail w b) where
  diff := h.segment.mono fun s => s.diff_needle w
  through := h.stays w
  freq m := h.frequency w (by simpa only [span] using m)
  fade {v} m := by
    simp only [span] at m
    obtain ⟨_, _, _, r⟩ := h.full_run
    have mv : Ev (v ∈ b.times 0) := filter_all _ => by rw [¡r.times]; exact ¡m
    refine Budget.Bound.trans (.of_ev_eq (filter_all _ =>
      congrArg norm ((¡h.segment).phase_path w ¡m).deriv_eq)) ?_
    cases w
    · refine (h.ripple.path_right v mv).trans (.of_ev_eq ?_)
      exact filter_all _ => by erw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (¡mv).2)]
    · refine (h.ripple.path_left v mv).trans (.of_ev_eq ?_)
      exact filter_all _ => by erw [abs_of_nonneg (sub_nonneg.mpr (¡mv).1)]

end Route

end

/-! ## The sensing window -/

section

open Geo Ch Acoustic Ultra Param Set Code Stab

lemma window {c : Calendar} {i j : ℤ} {a b N : ℝ}
    (ha : a ∈ Ioo (c.time i) (c.time (i+1))) (hb : b ∈ Ioo (c.time j) (c.time (j+1)))
    (lr : a ≤ b) (time : (i : ℝ) + N = j) (pos : 0 < N) (w : Bool) :
    ∀ v ∈ uIcc a b, |v - c.time (pick w i j)| ≤ (N + 1) * c.P := by
  have e : c.time j = c.time i + N * c.P := by rw [Calendar.time, ← time, add_mul]; rfl
  rw [uIcc_of_le lr]
  intro v m
  have l := ha.1.trans_le m.1
  have u := m.2.trans_lt hb.2
  rw [Calendar.time_add_one] at u
  rw [add_mul, one_mul, abs_le]
  have p := c.P_pos
  have q := mul_pos pos p
  cases w <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

variable [Cal.Device] [Cal.Program] [Built] [Scale]
variable {τ : Hy Trial} {g : Hy Gate} {i j : Hy ℤ}

lemma wide (h : Trial.Live τ) (b : Hy Bool) :
    Huge YY ((τ.N b + 1) * cal.P) :=
  fun _ s => (Long.huge ⟨h.ok, h.duration b⟩ _ s).mono fun e =>
    e.trans (by dsimp only; rw [add_mul, one_mul]; exact lt_add_of_pos_right _ cal.P_pos)

def side (w : Bool) : Hb.End := pick w .stable .unstable

variable [Bench] [Stock] [Scope] [Colors]

abbrev stationFace [UIdx] (τ : Trial) (e : Link) (d : Hb.End) (i : ℤ) :=
  cut τ (.link e d) i

abbrev note [UIdx] (τ : Trial) (w : Bool) (b : Bow) (m : Fld) :=
  record (blank τ) m (tip w b) (needle w b) (tail w b)

/-- One sensing wing. -/
structure Wand (τ : Hy Trial) (g : Hy Gate) (i : Hy ℤ) (w : Bool) (b : Hy Bow) : Prop where
  dark : Dark τ g
  route : Route (blank τ) b
  face : Ev (rim w b = stationFace τ (layout.sensor g) (side w) i)
  mem : Ev (layout.sensor g ∈ circuit.links)
  reach : Ev (∀ v ∈ uIcc (b.l 0) (b.r 0),
    |v - cal.time i| ≤ (τ.N g.bank + 1) * cal.P)

/-- Reading formula between two wings. -/
structure Tuning [Paint] (τ : Hy Trial) (g : Hy Gate) (i : Hy ℤ) (a b : Hy Bow) : Prop where
  pre : Wand τ g i false a
  post : Wand τ g i true b
  sensor : Ev (∀ m, Paint.sensor τ g i m = note τ false a m - note τ true b m)

section

variable [ColorsOK] [Rain]

namespace Arch

open Geo.Rain (bow)
variable {p : Hy Span} (h : Arch τ p i j)
include h

local notation "b" => bow τ p i

lemma reach (w : Bool) :
    Ev (∀ v ∈ uIcc ((b).l 0) ((b).r 0), |v - cal.time (pick w i j)| ≤ (τ.N p.island + 1) * cal.P) := by
  have z := (ColorsOK.good h.trip.live.tiny).timing
  filter_upwards [z.time_face, h.trip.src_mem, h.trip.dst_mem, drops_zero.l b, drops_zero.r b,
    h.trip.src, h.trip.dst, (h.trip.run (touch_zero _)).lr, h.trip.time, h.trip.live.pos p.island]
    with _ z sm dm l r s d lr time pos
  exact window (by rw [l, s]; exact z _ sm _) (by rw [r, d]; exact z _ dm _) lr time pos w

end Arch

variable [Venue] [WarpAPI] [AdvancedAPI] [Gait] [Master] [CartoonAPI]

lemma Arch.route {p : Hy Span} (h : Arch τ p i j) : Route (blank τ) (Rain.bow τ p i) where
  full_run := ⟨_, _, h.trip.bright.full, h.trip.run (touch_zero _)⟩
  carrier := filter_all _ => by rw [¡h.trip.bright.metric]; exact ¡(live_story h.trip.live).carrier
  ripple := h.ripple
  sharp
  | false => (sharp_cut h.trip.live h.trip.dst_mem j).congr (h.trip.dst.mono Eq.symm)
  | true => (sharp_cut h.trip.live h.trip.src_mem i).congr (h.trip.src.mono Eq.symm)

variable [BuiltOK] [BowAPI] [Flags] [Pigment]

attribute [local instance] paint

lemma tuning (h : Dark τ g) (i : Hy ℤ) : ∃ a b : Hy Bow, Tuning τ g i a b := by
  have l : Arch τ (layout.sensorLeft g) (prev τ g i) i := by
    refine ⟨ride (left h) ?_, .of_forall (by intro; trivial)⟩
    filter_upwards [integral_floor h.2] with _ e
    rw [prev, Int.cast_sub, e]
    exact sub_add_cancel _ _
  obtain ⟨j, v⟩ := ride_any (right h) i
  have r : Arch τ (layout.sensorRight g) i j := ⟨v, .of_forall (by intro; trivial)⟩
  have m := v.src_mem.mono fun m => circuit.link_mem_sockets.mp m
  refine ⟨_, _, ⟨h, l.route, l.trip.dst, m, l.reach false⟩, ⟨h, r.route, v.src, m, r.reach true⟩, ?_⟩
  filter_upwards [l.route.segment] with _ s m
  rw [sub_eq_add_neg]
  exact congrArg₂ (· + ·) (s.backward m) (Segment.forward m)

end

omit [Cal.Device] [Cal.Program] [Built] [Scale] [Bench] [Stock] [Scope] [Colors] in
lemma port_strip : port ⊆ strip :=
  fun z e => lt_trans (α := ℝ) (a := rad (sp z)) (b := 0.130) (c := 0.1327) e (by norm_num)

omit [Colors] in
lemma solid [DrumClean] (h : Trial.Live τ) : Solid (blank τ) where
  jet x := (clean_at h (x.mono fun e => port_strip e)).field.of_le
    (.of_forall (by omega))
  good x := (clean_at h (x.mono fun e => port_strip e)).good

abbrev profile [UIdx] (e : Link) (d : Hb.End) :=
  Colors.face generic (.link e d) 0

abbrev linkTime [UIdx] (e : Link) :=
  (profile e .stable).center 0

variable {a b : Hy Bow} {w : Bool} {m n : Hy Fld}

namespace Wand
variable (h : Wand τ g i w b)
include h

lemma live : Trial.Live τ := h.dark.2.1

lemma ear {x : Hy (V 4)} (s : Ev (x ∈ port)) (t : Ev (x 0 ∈ uIcc (tip w b) (tail w b))) :
    InEar τ g i x :=
  filter_all _ => ⟨le_of_lt ¡s, (¡h.reach) _ (by rw [← span w]; exact ¡t)⟩

lemma localize
    (g' : ∀ x : Hy (V 4), InEar τ g i x →
      Ev (∃ c : ℝ, m x = n x + c • EAlg.Reduced.scale)) :
    Ev (note τ w b m = note τ w b n) := by
  have e : Ev (∀ x ∈ port, x 0 ∈ uIcc (tip w b) (tail w b) →
      ∃ c : ℝ, m x = n x + c • EAlg.Reduced.scale) := by
    rw [ev_forall]
    intro x
    rw [ev_imp]
    intro s
    rw [ev_imp]
    exact fun t => g' _ (h.ear s t)
  have f := h.route.fades w
  exact filter_all _ => record_eq (¡f.diff).continuousAt ¡f.through ¡e

variable [ColorsOK]

lemma time :
    Ev (tip w b = linkTime (layout.sensor g) + cal.time i) := by
  filter_upwards [h.face, (ColorsOK.good h.live.tiny).timing.time_link, h.mem,
    drops_zero.l b, drops_zero.r b] with _ f t m l r
  refine Eq.trans (b := (rim w b).center 0) ?_ ?_
  · cases w
    · exact r
    · exact l
  · rw [f]
    exact t _ m _ _

end Wand

omit [Cal.Device] [Cal.Program] [Scale] [Bench] [Stock] [Scope] [Colors] in
lemma std_link [BuiltOK] {e : Hy Link} (m : Ev (e ∈ circuit.links)) : Std YY e :=
  (BuiltOK.std_layout.map (fun c => (c.links : Set Link))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) m

variable [ColorsOK] [BuiltOK] [StockOK]

omit [Scale] [Scope] in
lemma std_profile {e : Hy Link} (m : Ev (e ∈ circuit.links)) (d : Hb.End) :
    Std YY (profile e d) := by
  unfold profile
  ustd [std_link m, ColorsOK.std_face, StockOK.std_generic]

namespace Wand
variable (h : Wand τ g i w b)
include h

lemma std : Std YY (linkTime (layout.sensor g)) :=
  (std_profile h.mem _).map (fun f => f.center 0)

lemma offset : cal.time i - tip w b ≲[Budget.level YY] 1 := by
  have s := h.std.map Neg.neg
  exact .trans (.of_ev_eq (h.time.mono fun e => by rw [e]; ring)) s.level_bound

lemma mild (a : Audible τ g i m) : Mild m (tip w b) (tail w b) :=
  fun _ s t => ⟨a.cd (h.ear s t), (a.bound (h.ear s t)).trans (separate h.offset _)⟩

lemma bounded [DrumClean] (a : Audible τ g i m) : note τ w b m ≲[Budget.level YY] 1 :=
  (h.route.fades w).bound (solid h.live) (h.mild a)

end Wand

end

/-! ## Locality and growth assembly -/

section

open Geo Ch Stab Ultra Param

attribute [local instance] paint

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Venue] [Colors] [Rain]
  [Flags] [Pigment] [BuiltOK] [StockOK] [ColorsOK] [Gait] [Master] [DrumClean] [CartoonAPI]
  [BowAPI] [WarpAPI] [AdvancedAPI]

theorem sensorAPI : SensorAPI where
  locality h := by
    intro i _ _ e
    obtain ⟨_, _, t⟩ := tuning h i
    exact filter_all _ => by
      rw [¡t.sensor, ¡t.sensor, ¡(t.pre.localize e), ¡(t.post.localize e)]
  limit_sensor h := by
    intro i _ a
    obtain ⟨_, _, t⟩ := tuning h i
    exact .trans (.of_ev_eq (t.sensor.mono fun e => e _)) ((t.pre.bounded a).sub (t.post.bounded a))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.Studio.sensorAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
