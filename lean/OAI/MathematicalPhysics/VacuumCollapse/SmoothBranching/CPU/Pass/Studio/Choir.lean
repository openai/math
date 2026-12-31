module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Hear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.SensorTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Sensor test against the generic model

Field convergence: on a YY fiber the clean fields about the echo
converge (at least) C² and the perturbing fields C¹. Indeed the echo
shift leaves the clean fields unchanged; shifted perturbations are
assumed close to a standard one on each fixed part of the window.
Hence on compact parts of the reading region we have the convergence
needed for ray variations.

Launch convergence: in the calibration-level cut, the endpoint
phase-space path through the launched ray converges to the generic
one at the basepoint through one derivative. Indeed, the mark and
wavefront data converge in corresponding jets. Thus our control of
the chart paths and the momentum error (`Contact`) suffices, using
nonsingularity of the marking coordinates.

For comparison with the generic sensing measurement both wings need
the *same* lateral tangent in physical coordinates. This follows by
convergence of the marking coordinates and alignment of momentum at
the mark (here we simply use focused-trial alignment and pass to the
limit).

Finally, `Tuning.quiet` and `sensorTest`: by both convergences and
the tail estimates, a vanishing sensor reading for the focused trial
leads to vanishing of the generic link measurement (as both endpoints
go to infinity, in their respective directions).

See Ci4.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.UPar

section
open scoped VacuumCollapse.Extensions.Matrix

open Acoustic Bichar Ch Ultra Param _root_.Filter _root_.Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

def Clear (m n : Fld) (B ε : ℝ) :=
  ∀ z ∈ port, |z 0| ≤ B → ContDiffAt ℝ 1 m z ∧ ContDiffAt ℝ 1 n z ∧
    jnorm 1 (m - n) z < ε

section
variable {ι : Type*} {l : Filter ι} {m : ι → Fld} {n : Fld}
variable (h : ∀ B, ∀ ε > 0, ∀ᶠ i in l, Clear (m i) n B ε)
  {z : V 4} (hz : z ∈ port)
include h hz

lemma clear_local (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ x in l ×ˢ 𝓝 z, ContDiffAt ℝ 1 (m x.1) x.2 ∧ ContDiffAt ℝ 1 n x.2 ∧
      jnorm 1 (m x.1 - n) x.2 < ε := by
  obtain ⟨B, b⟩ := exists_gt |z 0|
  have a : ∀ᶠ y in 𝓝 z, |y 0| ≤ B :=
    (continuous_apply _).abs.continuousAt.eventually (eventually_le_nhds b)
  filter_upwards [tendsto_fst.eventually (h B ε p), tendsto_snd.eventually a,
    tendsto_snd.eventually (open_port.eventually_mem hz)] with x f e g using f _ g e

lemma clear_limit [l.NeBot] : TendsCAt 1 l m n z := by
  obtain ⟨_, c⟩ := (h |z 0| _ zero_lt_one).exists
  have a := (c z hz le_rfl).2.1
  refine ⟨a, fun le _ => (clear_local h hz _ zero_lt_one).mono fun _ g => g.1.of_le le, ?_⟩
  intro k hk
  refine ((a.continuousAt_iteratedFDeriv hk).tendsto.comp tendsto_snd).congr_dist ?_
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [clear_local h hz ε p] with x c
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm,
    Function.comp_apply, ← iteratedFDeriv_sub_apply (c.1.of_le hk) (c.2.1.of_le hk)]
  exact (iteratedFDeriv_le_jnorm (by exact_mod_cast hk)).trans_lt c.2.2

end

lemma clear_fiber {m n : Hy Fld} (s : Std YY n)
    (h : ∀ B ε : Hy ℝ, Std YY B → Std YY ε → Ev (0 < ε) → Ev (Clear m n B ε)) :
    Ev (TendsCOn 1 (onFiber YY) @m n port) := by
  have a : Std YY (fun b : ℝ × ℝ => 0 < b.2 → ∀ᶠ j in onFiber YY, Clear (@m j) n b.1 b.2) :=
    std_onFiber.map₂ s (fun l n (b : ℝ × ℝ) => 0 < b.2 → ∀ᶠ j in l, Clear (@m j) n b.1 b.2)
  refine (a.ev_forall.mpr ?_).mono fun g z hz => clear_limit (fun B ε => g (B, ε)) hz
  intro b sb
  rw [ev_imp]
  intro p
  filter_upwards [(h _ _ (sb.map Prod.fst) (sb.map Prod.snd) p).fiber YY, s.fiber_eq,
    sb.fiber_eq] with _ g c d
  filter_upwards [g, c, d] with j k l t
  rwa [← l, ← t]

def echoShift (o : ℝ) (m : Fld) : Fld :=
  fun z => m (z + tx o 0)

open Code

section
variable [Cal.Device] [Cal.Program] [Built] [Scale]
  {τ : Hy Trial} {g : Hy Gate} {i : Hy ℤ} {m n : Hy Fld}

lemma shifted_limit (h : Trial.Live τ) (a : Audible τ g i m)
    (l : Approaches m i n) :
    Ev (TendsCOn 1 (onFiber YY) (fun j => echoShift ((@cal _ j).time (@i j)) (@m j)) n port) := by
  refine clear_fiber l.std ?_
  intro B ε sb se pos
  unfold Clear
  rw [ev_forall]
  intro z
  rw [ev_imp]
  intro hz
  rw [ev_imp]
  intro b
  have rad' : Ev (rad (sp z) ≤ 0.130) := hz.mono fun h => le_of_lt h
  have t : z 0 ≲[ly] 1 :=
    .trans (.of_abs_le (b.mono fun h => h.trans (le_abs_self _))) sb.level_bound
  have ear : InEar τ g i (z + tx (cal.time i) 0) := by
    filter_upwards [rad', b, wide h g.bank B sb] with _ r t w
    simpa [sp_add] using! And.intro r (t.trans w.le)
  filter_upwards [a.cd ear, l.cd rad' t,
    Budget.infinitesimal_level_iff.mp (l.close rad' t) ε se pos] with _ c d e
  exact ⟨cdComp (contDiffAt_id.add contDiffAt_const) c, d, lt_of_abs_lt e⟩

end

/-! ## The limiting fields -/

open EAlg.Reduced

lemma good_limit {u v : Hy Fld} (b : Solid u) (s : Std YY v)
    (h : Ev (TendsCOn 2 (onFiber YY) @u v port)) :
    Ev (∀ z ∈ port, Good (v z)) := by
  have a : Std YY (fun z => z ∈ port → Good (v z)) := by ustd [s]
  refine a.ev_forall.mpr ?_
  intro z sz
  rw [ev_imp]
  intro hz
  obtain ⟨y, sy, p, k⟩ := b.good hz
  filter_upwards [(fiber_nhds sy).mpr k, h, hz, p, sz.fiber_eq] with _ k l m g c
  rwa [tendsto_nhds_unique ((l _ m).tendsto_apply (tendsto_const_nhds.congr' (c.mono
    fun _ => Eq.symm))) k]

lemma echoic {u m v n : Hy Fld} {g : Hy Met} {o : Hy ℝ}
    (b : Solid u) (s : Std YY v) (r : Ev (∀ z ∈ port, Bichar.Regular (picture u) z))
    (h : Ev (TendsCOn 2 (onFiber YY) @u v port))
    (eq : Ev (EqOn (picture v) g port)) (echo : Ev (echoShift o u = u))
    (k : Ev (TendsCOn 1 (onFiber YY) (fun j => echoShift (@o j) (@m j)) n port)) :
    Echoic o u m g (vary v n) := by
  have r' : Ev (∀ z ∈ port, Bichar.Regular (picture (echoShift o u)) z) :=
    filter_all _ => by rw [¡echo]; exact ¡r
  filter_upwards [good_limit b s h, h, eq, echo.fiber YY, r'.fiber YY, k]
    with i good h eq echo reg k z hz
  have t : TendsCAt 2 (onFiber YY) (fun j => echoShift (@o j) (@u j)) v z :=
    (h z hz).congr ((tendsto_fst.eventually echo).mono fun _ e => congrFun e.symm _) .rfl
  have d := t.andThen (decode_cd contDiffAt_id).tendsCAt
  have y := eq.eventuallyEq_of_mem (open_port.mem_nhds hz)
  refine ⟨Bichar.Regular.congr ?_ y.symm, d.congr (.of_forall fun _ => rfl) y, ?_, ?_⟩
  · exact ⟨d.contDiffAt, (open_port.eventually_mem hz).mono fun _ z => (sliced_decode _).mpr (good _ z)⟩
  · filter_upwards [tendsto_fst.eventually reg,
      tendsto_snd.eventually (open_port.eventually_mem hz)] with _ g m using g _ m
  · exact (((t.of_le (m := 1) (by norm_num)).andThen
        ((decode_cd contDiffAt_id).fderiv_right le_rfl).tendsCAt).prodMk
      (k z hz)).andThen (contDiffAt_fst.clm_apply contDiffAt_snd).tendsCAt

open Stab

variable [Bench] [Stock] [Scope] [Venue]

abbrev background : Hy Fld := uT generic
abbrev sound : Hy Met := (Venue.site generic).i
abbrev soundVar [UIdx] (n : Fld) := vary background n

variable [Cal.Device] [Cal.Program] [Channel] [Cal.CoreSeed] [Cal.SiteCore] [Cal.SiteData]
  [ChannelOK] [SurfaceChannel]

lemma ticket_limit {q : Hy Req} (h : IsTiny q) :
    Ev (TendsCOn 2 (onFiber YY) (fun j => uT (@factory _ _ j (@q j))) background port ∧
      EqOn (picture background) sound port) := by
  have w := (fiber_near ChannelOK.current_std).mpr (ChannelOK.current_near h)
  have s : Ev (2 ≤ labEnv.θ.S - 200) := show Ev (2 ≤ S - 200) by upar
  filter_upwards [w, SurfaceChannel.now, s] with _ w l s
  refine ⟨fun z _ => ((l.u z trivial).reindex w).of_le (by exact_mod_cast s), fun _ m => ?_⟩
  exact (l.center.i _ (((show rad (sp _) < 0.130 from m).le.trans (by norm_num)))).symm

variable [Built] [Colors] [Scale] [ColorsOK] [StockOK] [DrumClean] [Gait] [Master] [CartoonAPI]
variable {τ : Hy Trial} {g : Hy Gate} {i : Hy ℤ} {m n : Hy Fld}

lemma echoic_sensor (h : Trial.Live τ) (a : Audible τ g i m) (l : Approaches m i n) :
    Echoic (cal.time i) (blank τ) m sound (soundVar n) := by
  have t := ticket_limit h.tiny
  refine echoic (solid h) (StockOK.std_generic.map uT) ?_ t.left t.right ?_
    (shifted_limit h a l)
  · exact (live_story h).carrier.mono fun c _ m => c.reg_picture (port_strip m)
  · exact (uniform h).echo.mono fun e => funext fun x => e x i

end

/-! ## Face jets through the echo

The available near-phase and near-side jet estimates are at a
fixed point. We use them to obtain jet convergence at varying
points on the launch slice, using the bounds at one higher order.
-/

section

open Acoustic Ultra Param _root_.Filter _root_.Set FacePatch
open scoped Topology FastInstances
local notation "ly" => Budget.level YY

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Snap (n : ℕ) (f g : Hy (E → F)) (y : Hy E) : Prop where
  std : Std YY g
  center : Std YY y
  cd : Ev (ContDiffAt ℝ n g y)
  tiny : jnorm n (f - g) y ≺[ly] 1
  halo {z : Hy E} : ‖z - y‖ ≺[ly] 1 → JetAt ly (n+1) 1 f z

namespace Snap
variable {n : ℕ} {f g : Hy (E → F)} {x y : Hy E}

lemma local_cd (h : Snap n f g y) (hx : ‖x - y‖ ≺[ly] 1) :
    Ev (ContDiffAt ℝ n f x) :=
  ((h.halo hx).of_le (.of_forall (Nat.le_succ n))).cd

lemma value (h : Snap n f g y) (hx : ‖x - y‖ ≺[ly] 1) :
    Ev (Tendsto (fun j => @f j (@x j)) (onFiber YY) (𝓝 (g y))) := by
  rw [fiber_nhds (h.std.map₂ h.center (· <| ·))]
  simp only [dist_eq_norm]
  refine halo_map_jet (fun _ b => (h.halo b).of_le (.of_forall (by omega))) ?_ hx
  exact Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_jnorm n (f - g) y))) h.tiny

lemma step (h : Snap (n+1) f g y) : Snap n (fderiv ℝ f) (fderiv ℝ g) y where
  std := h.std.map _
  center := h.center
  cd := h.cd.mono fun c => c.fderiv_right (by simp)
  tiny := by
    refine Budget.Bound.trans_strict (.of_le (.of_forall (jnorm_nonneg ..)) ?_) h.tiny
    filter_upwards [h.local_cd (small_self y), h.cd] with _ d e
    have a : fderiv ℝ f - fderiv ℝ g =ᶠ[𝓝 y] fderiv ℝ (f - g) := by
      filter_upwards [d.eventually (by simp), e.eventually (by simp)] with z d e
      exact (fderiv_sub (d.differentiableAt (by simp)) (e.differentiableAt (by simp))).symm
    exact le_trans (jnorm_congr a).le jnorm_fderiv_le
  halo b := (h.halo b).fderiv

lemma fiber (h : Snap n f g y) (hx : ‖x - y‖ ≺[ly] 1) :
    Ev (TendsJet n (onFiber YY) @f @x g y) := by
  induction n generalizing F with
  | zero =>
      filter_upwards [h.value hx, (h.local_cd hx).fiber YY, h.cd] with _ a b c
      exact .zero a b c
  | succ n ih =>
      exact filter_all _ =>
        .succ ¡(h.value hx) ¡((h.local_cd hx).fiber YY) ¡h.cd ¡(ih h.step)

end Snap
end

abbrev core (f : Face) := sp f.center

def ImageJet {ι : Type*} (l : Filter ι) (F : ι → Face) (f : Face) (x : ι → V 3) :=
  Tendsto x l (𝓝 (core f)) ∧
    TendsJet 1 l (fun i => conn (F i)) x (conn f) (core f) ∧
    TendsJet 1 l (fun i => waves (F i)) x (waves f) (core f)

lemma conn_split (f : Face) :
    conn f = fun x => tx (label f x) (f.side x) := by
  funext x
  simp [conn, Face.uv, label]

lemma image_slice {ι : Type*} {l : Filter ι} {F : ι → Face} {f : Face} {x : ι → V 3}
    (hx : Tendsto x l (𝓝 (core f)))
    (ht : Tendsto (fun i => (F i).center 0) l (𝓝 (f.center 0)))
    (p : TendsJet 2 l (fun i => (F i).phase) (fun i => tx ((F i).center 0) (x i)) f.phase f.center)
    (s : TendsJet 2 l (fun i => (F i).side) x f.side (core f)) :
    ImageJet l F f x := by
  have v : TendsJet 2 l (fun i => label (F i)) x (label f) (core f) :=
    (((TendsJet.const ht).prodMk (.id hx)).clm (txCLE 3).toContinuousLinearMap).andThen
      (p.congr_point .rfl (tx_sp _).symm)
  refine ⟨hx, ?_, .pi fun i => (v.fderiv_right le_rfl).clm_apply (.fixed (c := Pi.single i 1))⟩
  simp only [conn_split]
  exact ((v.prodMk s).clm (txCLE 2).toContinuousLinearMap).of_le (by decide)

structure Glimpse (F f : Hy Face) : Prop where
  close : ‖core F - core f‖ ≺[ly] 1
  jet {x : Hy (V 3)} : ‖x - core f‖ ≺[ly] 1 → Ev (ImageJet (onFiber YY) @F f @x)

section
variable {F f : Hy Face}

lemma snap_glimpse (b : ‖F.center - f.center‖ ≺[ly] 1)
    (p : Snap 2 F.phase f.phase f.center)
    (s : Snap 2 F.side f.side (core f)) : Glimpse F f := by
  refine ⟨small_sp_sub b, ?_⟩
  intro x hx
  have t : F.center 0 - f.center 0 ≺[ly] 1 :=
    Budget.Bound.trans_strict (.of_abs_le (.of_forall (by
      intro
      rw [abs_norm]
      exact norm_le_pi_norm (F.center - f.center) 0))) b
  have z : ‖tx (F.center 0) x - f.center‖ ≺[ly] 1 := by
    simpa only [core, tx_sub, tx_sp] using small_tx t hx
  exact filter_all _ => image_slice ¡((fiber_nhds s.center).mpr (by simpa only [dist_eq_norm]))
    ¡((fiber_real (p.center.map (· 0))).mpr t) ¡(p.fiber z) ¡(s.fiber hx)

lemma echo_maps (f : Face) (t : ℝ) :
    core (f.echo t) = core f ∧ conn (f.echo t) = conn f ∧ waves (f.echo t) = waves f := by
  have e : label (f.echo t) = label f := by
    funext x
    simp [label, Face.echo, ← tx_sub]
  rw [conn_split, conn_split, e]
  exact ⟨by simp [core, Face.center_echo, sp_add], rfl, congrArg (fun g x i => pd i g x) e⟩

lemma Glimpse.echo {F' : Hy Face} {o : Hy ℝ} (e : Ev (F' = F.echo o)) (h : Glimpse F f) :
    Glimpse F' f := by
  have a : Ev (core F' = core F ∧ conn F' = conn F ∧ waves F' = waves F) :=
    filter_all _ => by rw [¡e]; exact echo_maps ..
  refine ⟨small_congr h.close (filter_all _ => by rw [¡a.left]), ?_⟩
  intro x hx
  filter_upwards [a.fiber YY, h.jet hx] with _ a k
  exact ⟨k.1, k.2.1.congr (a.mono fun _ i => i.2.1.symm.eventuallyEq) .rfl,
    k.2.2.congr (a.mono fun _ i => i.2.2.symm.eventuallyEq) .rfl⟩
end

lemma snap_patch {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Hy (E → F)} {x y : Hy E} (b : ‖x - y‖ ≺[ly] 1)
    (p : OnPatch YY x (fun z => JetAt ly J 1 f z)) (q : JetAt ly J 1 g y)
    (d : jnorm J (f - g) y ≺[ly] 1) (s : Std YY g) (c : Std YY y) :
    Snap 2 f g y :=
  have le : Ev (2 ≤ J) := by upar
  ⟨s, c, (q.of_le le).cd, Budget.Bound.trans_strict (.of_le (.of_forall (jnorm_nonneg ..))
    (le.mono jnorm_mono)) d, fun hx => (p.halo (small_trans hx (small_symm b))).of_le j3⟩

open Stab Code
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors]
  [ColorsOK] {e : Hy Link}

lemma profile_sharp (m : Ev (e ∈ circuit.links)) (d : Hb.End) :
    SharpFace (profile e d) :=
  (ColorsOK.good_generic.at_cycle 0).sharp (m.mono fun m => circuit.link_mem_sockets.mpr m)

lemma profile_view [Scale] [BuiltOK] [StockOK] {τ : Hy Trial} (h : Trial.Live τ)
    (m : Ev (e ∈ circuit.links)) (d : Hb.End) (i : Hy ℤ) :
    Glimpse (stationFace τ e d i) (profile e d) := by
  have a : Ev (.link e d ∈ circuit.sockets) :=
    m.mono fun m => circuit.link_mem_sockets.mpr m
  have q := profile_sharp m d
  have p := sharp_cut h a 0
  have u := ColorsOK.good h.tiny
  have s := std_profile m d
  have b : ‖(stationFace τ e d 0).center - (profile e d).center‖ ≺[ly] 1 := by
    simpa [Calendar.time_zero] using! u.timing.near_face a 0
  exact Glimpse.echo (ColorsOK.face_echo ..) (snap_glimpse b
    (snap_patch b p.phase q.phase.center (u.near_phase a 0) (s.map _) (s.map _))
    (snap_patch (small_sp_sub b) p.side q.side.center (u.near_side a 0) (s.map _) (s.map _)))

end

/-! ## Launching in a face -/

section

open Acoustic Ultra Param FacePatch _root_.Filter
open scoped Topology FastInstances
local notation "ly" => Budget.level YY

def keymap (f : Face) := fderiv ℝ (conn f) (core f)
def tap (f : Face) := waves f (core f)
def refraction (f : Face) := (keymap f).inverse injectDir

def probe (f : Face) : AimPath := fun y =>
  let x := core f + y • refraction f
  (x, waves f x)

lemma probe_zero (f : Face) : probe f 0 = (core f, tap f) := by simp [probe, tap]

structure Tuned (f : Face) : Prop where
  slope : DifferentiableAt ℝ (waves f) (core f)
  phase : ContDiffAt ℝ 1 f.phase f.center
  label : DifferentiableAt ℝ (Studio.label f) (core f)
  side : DifferentiableAt ℝ f.side (core f)
  key : (keymap f).IsInvertible

namespace Tuned
variable {f : Face} (h : Tuned f)
include h

lemma row (x : V 3) : keymap f x =
    tx (∑ i, x i • tap f i) (fderiv ℝ f.side (core f) x) := by
  rw [keymap, conn_split]
  have d := (txCLE 2).hasFDerivAt.comp (core f)
    (h.label.hasFDerivAt.prodMk h.side.hasFDerivAt)
  refine (congrArg (fun L : V 3 →L[ℝ] V 3 => L x) d.fderiv).trans ?_
  exact congrArg (fun t => tx t _) (fderiv_apply_eq_sum_pd ..)

lemma nonzero : tap f ≠ 0 := by
  intro e
  obtain ⟨x, p⟩ := h.key.surjective (tx 1 0)
  rw [h.row, e] at p
  simpa using congrFun p 0

lemma slope_probe :
    HasDerivAt (probe f) (refraction f, fderiv ℝ (waves f) (core f) (refraction f)) 0 := by
  have d : HasDerivAt (fun y : ℝ => core f + y • refraction f) (refraction f) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (refraction f)).const_add (core f)
  exact d.prodMk (HasFDerivAt.comp_hasDerivAt _
    (by simpa only [zero_smul, add_zero] using! h.slope.hasFDerivAt) d)

end Tuned

lemma key_of_left (f : Face) (d : DifferentiableAt ℝ (conn f) (core f))
    (g : DifferentiableAt ℝ (f.pos 0) (conn f (core f)))
    (h : f.pos 0 ∘ conn f =ᶠ[𝓝 (core f)] id) : (keymap f).IsInvertible := by
  have e := (g.hasFDerivAt.comp (core f) d.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq h)
  have v : Function.LeftInverse (fderiv ℝ (f.pos 0) (conn f (core f)))
      (keymap f) :=
    fun x => congrArg (fun L : V 3 →L[ℝ] V 3 => L x) e
  let a := LinearEquiv.ofBijective (keymap f).toLinearMap
    ⟨v.injective, LinearMap.injective_iff_surjective.mp v.injective⟩
  exact ⟨a.toContinuousLinearEquiv, rfl⟩

lemma tuned {f : Hy Face} (h : SharpFace f) : Ev (Tuned f) := by
  have x := small_self (b := ly) (core f)
  have a : ‖conn f (core f)‖ ≺[ly] 1 := by
    simpa only [conn, core, tx_sp, Face.sp_chart] using small_sp h.chart_center
  have g := ((h.pos.halo_zero (small_tx small0 a)).of_le one_le_J).cd
  have l := (OnPatch.germ (p := fun z => f.pos (z 0 - f.center 0) (f.uv z) = sp z)
    h.left_sp).halo (to_center x)
  filter_upwards [(waves_jet h x).cd, (h.phase.center.of_le one_le_J).cd,
    label_d h x, (h.side.center.of_le one_le_J).cd, g, l] with _ w p d s g l
  have side := s.differentiableAt (by simp)
  refine ⟨w.differentiableAt (by simp), p, d, side, key_of_left _ ?_ ?_ ?_⟩
  · rw [conn_split]
    exact (txCLE 2).differentiableAt.comp _ (d.prodMk side)
  · have b := (g.differentiableAt (by simp)).comp (conn f (core f)) (f := tx 0)
      ((txCLE 3).differentiableAt.comp _ (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_id))
    simpa [Function.comp_def] using b
  · filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually l] with y a
    simpa using! a

section
variable {ι : Type*} {l : Filter ι} {F : ι → Face} {f : Face} {p : ι → AimPath}

def miss (f : Face) (p : AimPath) (x : ℝ) := (p x).2 - waves f (p x).1
def push (f : Face) (p : AimPath) := deriv (fun x => conn f (p x).1) 0

lemma flight_limit (t : Tuned f)
    (h : ImageJet l F f (fun i => (p i 0).1))
    (d : ∀ᶠ i in l, DifferentiableAt ℝ (p i) 0)
    (m : Tendsto (fun i => miss (F i) (p i) 0) l (𝓝 0))
    (e : Tendsto (fun i => deriv (miss (F i) (p i)) 0) l (𝓝 0))
    (g : Tendsto (fun i => push (F i) (p i)) l (𝓝 injectDir)) :
    LaunchLimit l p (probe f) := by
  obtain ⟨z, c, w⟩ := h
  refine ⟨t.slope_probe.differentiableAt, d, ?_, ?_⟩
  · rw [probe_zero]
    exact z.prodMk_nhds (by simpa [miss, tap] using m.add w.tendsto)
  rw [t.slope_probe.deriv]
  have x : Tendsto (fun i => (deriv (p i) 0).1) l (𝓝 (refraction f)) := by
    have v := ((c.fderiv_right (m := 0) le_rfl).post t.key.contDiffAt_map_inverse).tendsto
    refine ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (v.prodMk_nhds g)).congr' ?_
    filter_upwards [d, c.eventually_cd, c.eventually_invertible le_rfl t.key] with i d a k
    have r := (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (f := fun x => (p i x).1) d.hasDerivAt.fst
    exact k.inverse_apply_eq.mpr r.deriv
  have y := e.add ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    ((w.tendsto_fderiv le_rfl).prodMk_nhds x))
  rw [zero_add] at y
  refine x.prodMk_nhds (y.congr' ?_)
  filter_upwards [d, w.eventually_cd] with i d a
  have k := (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun x => (p i x).1) d.hasDerivAt.fst
  have b : HasDerivAt (fun x => (p i x).2) (deriv (p i) 0).2 0 := d.hasDerivAt.snd
  have r := (b.sub k).deriv
  exact eq_sub_iff_add_eq.mp r

end

lemma Contact.limit {F f : Hy Face} {p : Hy AimPath}
    (c : Contact F p) (d : Ev (DifferentiableAt ℝ p 0))
    (h : Glimpse F f) (g : SharpFace f) :
    Ev (LaunchLimit (onFiber YY) @p (probe f) ∧ (probe f 0).2 ≠ 0) := by
  have z := h.jet (small_trans c.position h.close)
  have u (x : Hy (V 3)) (e : ‖x‖ ≺[ly] 1) := (fiber_nhds (x := x) (k := YY) (.const 0)).mpr
    (by simpa [dist_eq_norm] using e)
  have l := (fiber_nhds (x := push F p) (k := YY) (.const injectDir)).mpr
    (by simpa only [dist_eq_norm] using! c.lateral)
  exact filter_all _ => ⟨flight_limit ¡(tuned g) ¡z ¡(d.fiber YY) ¡(u _ c.momentum)
    ¡(u _ c.tangent) ¡l, by rw [probe_zero]; exact (¡(tuned g)).nonzero⟩

lemma Glimpse.tap_limit {F f : Hy Face} (h : Glimpse F f) (g : SharpFace F) :
    Ev (Tendsto (fun i => (spot (@F i) 0).2) (onFiber YY) (𝓝 (tap f))) := by
  have j := h.jet (small_trans (g.pos_small (z := 0) small0 (by simpa using small0)) h.close)
  exact filter_all _ => (¡j).2.2.tendsto

lemma refraction_eq {f g : Face} (h : Tuned f) (l : Tuned g)
    (c : f.center = g.center) (s : f.side = g.side) (t : tap f = tap g) :
    refraction f = refraction g := by
  have e : keymap f = keymap g := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [h.row, l.row, s, t, core, core, c]
  rw [refraction, refraction, e]

end

/-! ## Agreement with the generic launch -/

section

open Acoustic Generic.Sense Code Bichar _root_.Filter
open scoped Topology FastInstances

structure Depicts (s : Hb.Sample) (d : Hb.Design) (e : Link) (b : Hb.End) (f : Face) : Prop where
  tuned : Tuned f
  center : f.center = Hb.linkEvent s.z e
  phase : f.phase = s.U (.link e b)
  side (x) : f.side x = Hb.linkLat d s.z e (x - core f)

namespace Depicts
variable {s : Hb.Sample} {d : Hb.Design} {e : Link} {b : Hb.End} {f : Face}

lemma time (h : Depicts s d e b f) : s.z (.linkTime e) = f.center 0 := by
  rw [h.center]
  rfl

lemma cut (h : Depicts s d e b f) (x : V 3) :
    Hb.linkCut s.z e x = tx (f.center 0) (core f + x) := by
  rw [Hb.linkCut, ← h.center]
  simpa only [core, tx_sp, add_zero] using (tx_add (f.center 0) 0 (sp f.center) x).symm

lemma dir : injectDir = Pi.single 1 1 := by
  ext i
  fin_cases i <;> rfl

lemma refraction_same (h : Depicts s d e .stable f) :
    across s d e = refraction f := by
  have a : s.linkCoords d e =
      fun x => conn f (core f + x) - tx (s.cutPhase e .stable 0) 0 := by
    funext x
    rw [Hb.Sample.linkCoords, conn_split]
    dsimp only [label]
    rw [h.phase, h.side, add_sub_cancel_left,
      ← tx_sub, sub_zero, ← h.cut]
    rfl
  rw [across, a, fderiv_sub_const, fderiv_comp_add_left, add_zero, ← dir]
  rfl

lemma probe_agrees (h : Depicts s d e b f) (r : across s d e = refraction f) :
    (fun y : ℝ => launch s e b (y • across s d e)) =ᶠ[𝓝 0] probe f := by
  rw [r]
  have t : Tendsto (fun y : ℝ => tx (f.center 0) (core f + y • refraction f))
      (𝓝 0) (𝓝 f.center) := by
    have c : Continuous (fun y : ℝ => tx (f.center 0) (core f + y • refraction f)) :=
      continuous_const.tx (continuous_const.add (continuous_id.smul continuous_const))
    simpa [core] using c.tendsto 0
  filter_upwards [t.eventually (h.tuned.phase.eventually (by simp))] with y c
  rw [launch, h.cut, ← h.phase, probe]
  rw [sp_tx]
  congr 1
  exact funext fun i => (pd_tx_right (c.differentiableAt (by simp)) i).symm

lemma reading_eq {g n : Met} {s t : ℝ} {p q : AimPath} (e : p =ᶠ[𝓝 0] q) :
    reading g n s p t = reading g n s q t :=
  EventuallyEq.deriv_eq (e.mono fun _ h => by dsimp only; rw [h])

lemma sensing {k : Face} (h : Depicts s d e .stable f) (l : Depicts s d e .unstable k)
    (r : refraction k = refraction f) (g n : Met) (a b : ℝ) :
    (Generic.Sense.sensor s d e).read g n a b =
      reading g n (f.center 0) (probe k) a - reading g n (f.center 0) (probe f) b := by
  rw [← h.time, ← reading_eq (l.probe_agrees (h.refraction_same.trans r.symm)),
    ← reading_eq (h.probe_agrees h.refraction_same)]
  rfl

end Depicts
end

/-! ## Passing to the generic sensor test -/

section

open Geo Ch Acoustic Stab Ultra Param _root_.Filter Code Generic.Sense
open scoped Topology FastInstances
local notation "ly" => Budget.level YY

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [ColorsOK]
  {e : Hy Link} {τ : Hy Trial} {g : Hy Gate}

lemma common_refraction [Scale] [BuiltOK] [StockOK] (m : Ev (e ∈ circuit.links))
    (h : Wired τ e.src.bank) :
    Ev (refraction (profile e .unstable) = refraction (profile e .stable)) := by
  let point : Hy (Hb.End → V 3) := fun d => (spot (stationFace τ e d 0) 0).2
  have z (d) : Ev (Tendsto (fun i => @point i d) (onFiber YY) (𝓝 (tap (profile e d)))) :=
    (profile_view h.1 m d 0).tap_limit
      (sharp_cut h.1 (m.mono fun m => circuit.link_mem_sockets.mpr m) 0)
  have a := (spot_link m h drop_zero 0).small h.1.ok
  have y : dist (point .unstable) (point .stable) ≺[ly] 1 := by
    simp only [dist_eq_norm]
    exact Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_max_right _ _))) a
  have g := ColorsOK.good_generic
  filter_upwards [z .unstable, z .stable, fiber_zero.mpr y, tuned (profile_sharp m .unstable),
    tuned (profile_sharp m .stable), g.timing.center_link, (g.at_cycle 0).side_link, m]
    with _ u s d t v f l m
  exact refraction_eq t v (f _ m 0) (l _ m) (tendsto_nhds_unique (u.congr_dist d) s)

variable [Scope] [Venue]

abbrev limitNote [UIdx] (e : Link) (b : Hb.End) (n : Fld) :=
  reading sound (soundVar n) (linkTime e) (probe (profile e b))

section
variable [Display] [ColorsTrace]

lemma depicts (m : Ev (e ∈ circuit.links)) (b : Hb.End) :
    Ev (Depicts (Colors.sample generic) (Display.cmd generic).job.d e b (profile e b)) := by
  filter_upwards [ColorsTrace.center, ColorsTrace.phase, ColorsTrace.link,
    tuned (profile_sharp m b)] with _ c p l t
  have c' := c generic (.link e b)
  refine ⟨t, c', p _ _, fun x => ?_⟩
  rw [core, profile, c']
  exact l _ _ _ _

def Null [UIdx] (e : Link) (n : Fld) :=
  Tendsto (fun ab : ℝ × ℝ => limitNote e .unstable n ab.1 - limitNote e .stable n ab.2)
    (atBot ×ˢ atTop) (𝓝 0)

lemma missed [Scale] [BuiltOK] [StockOK] (m : Ev (e ∈ circuit.links))
    (h : Wired τ e.src.bank) (slip : Ev ((Display.cmd generic).slip = 0))
    {n : Hy Fld} (t : Ev (Null e n)) :
    Ev (Misses e n) := by
  filter_upwards [depicts m .stable, depicts m .unstable, common_refraction m h, slip, t]
    with _ s u r z t
  dsimp only [Misses]
  rw [← z]
  exact t.congr (fun ab => (s.sensing u r sound (soundVar n) ab.1 ab.2).symm)

end

variable [BuiltOK] [StockOK] [DrumClean]

section
variable [Scale] {i : Hy ℤ} {m n : Hy Fld} {w : Bool} {x y : Hy Bow}

lemma Wand.hearing (h : Wand τ g i w x) (a : Audible τ g i m)
    (e : Echoic (cal.time i) (blank τ) m sound (soundVar n)) :
    let N : Hy ℝ := note τ w x m
    Ev (Acoustic.Heard (onFiber YY) (wing w) @N (limitNote (layout.sensor g) (side w) n)) :=
  (h.route.fades w).hear (solid h.live) (h.mild a) (h.route.far w) h.std h.time e
    ((h.route.contact w _ h.face).limit (h.route.fades w).diff
      (profile_view h.live h.mem (side w) i) (profile_sharp h.mem _))

lemma Tuning.quiet [Paint] (t : Tuning τ g i x y) (a : Audible τ g i m)
    (e : Echoic (cal.time i) (blank τ) m sound (soundVar n))
    (b : Paint.sensor τ g i m ≺[ly] 1) :
    Ev (Null (layout.sensor g) n) := by
  have v : note τ false x m - note τ true y m ≺[ly] 1 :=
    FacePatch.small_congr b (t.sensor.mono fun h => h m)
  filter_upwards [t.pre.hearing a e, t.post.hearing a e, fiber_zero.mpr v]
    with _ l r s using l.zero r s

end

attribute [local instance] paint

variable [Display] [ColorsTrace] [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Tracks] [Stage]
  [Gear.Climate] [Cal.CoreSeed] [Channel] [ChannelOK] [SurfaceChannel] [TransmissionChannel]
  [Ch.Gait] [Ch.Master] [CartoonAPI] [Rain] [BowAPI] [WarpAPI] [AdvancedAPI] [Flags] [Pigment]

theorem sensorTest : SensorTest where
  test h := by
    intro i _ _ a l b
    obtain ⟨_, _, t⟩ := tuning h i
    exact missed t.pre.mem h.2 (TransmissionChannel.now.mono fun h => h.keyed.slip)
      (t.quiet a (echoic_sensor t.pre.live a l) b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.Studio.sensorTest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
