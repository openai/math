module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Proscenium
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Table
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Two sources of inverses

In conjunction with the ledger argument these yield the trade identity.
We also get resolution for exterior data.
-/

/-!
# Vouchers: a laser solution for soft bids and actuator requests

Use the aperture laser in the wedge. The right side and the remainder
need care as we are changing the stage of the laser, going back from
the detuning trial to an earlier, non-canonical approximation where
we have answers.

* The two base waves coincide in the wedge; their environments
  and reactions to variations agree everywhere.
* The slot equations transport by the tip comparison.
* So does the cusp term, so we retain high regularity of the remainder.
  We can canonically extend the remainder data to the state space.

All estimates here need just one period, even for pinned gain. The
answer fields don't themselves need to be canonical.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
section
namespace Laser.Dual.Theater
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground
local notation "Field" => Ground (Ten ℝ)
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request.Spun.iso
    {P : ℝ} {z} {q : Hy SignalPair} (h : GlobalK.Request.Spun P z q)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) {a b : ℝ} (hab : a < b) (k : ℕ) :
    q w ≲g[pulse.poly, Iso k (Icc a b)] 1 := by
  refine GBound.iso_of_jet (.of_forall (.Icc hab)) fun x hx => ?_
  have xt : x 0 ≲ 1 :=
    bound_one_iff.mpr ⟨max (-a) b, hx.mono fun hx =>
      abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans hx.1, hx.2.trans (le_max_right ..)⟩⟩
  exact (h.timed w x hw xt).mono_budget pulse.sub_le k

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request.Spun.drum [RegAPI]
    {P : ℝ} {z} {q : Hy SignalPair} (h : GlobalK.Request.Spun P z q)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) {a b : ℝ} (hab : a < b) {θ : Turf} {j : ℝ} :
    q w ≲g[pulse.poly, DrumForce θ j (Icc a b)] 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (j-1)
  have hj : j-1 ≤ (↑(k + θ.S) : ℝ) :=
    hk.le.trans (by exact_mod_cast Nat.le_add_right ..)
  exact drum_of_iso ((h.profile.mono fun p _ _ => (p w).per _))
    (by omega) hj (h.iso hw hab _)

section

local notation "order" => Aperture.order e.θ

variable [Cusp.Engine]

/-- What we use of the laser answers. -/
public structure Notice (N : Theater e) (q : Hy SignalPair) (m : Hy ActPair)
    (b : Hy (Band e.θ)) (d : Hy (Cx (Band e.θ))) : Prop where
  force : GlobalK.Request.Spun N.P N.z q
  messages : GlobalK.Request.Spun N.P N.z m
  compare : Ev (Same N.τ b (closure N.wedge))
  chair : Ev ((b.take N.τ).tip.Reg N.τ.cut univ)
  unit : ¬N.pin → Ev (‖N.z‖ = 1)
  pin : N.pin → Ev (∀ w, (d w).page = 0)
  twist : Ev (Band.Twist N.τ.P N.z d)
  stint (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Band.Stint (b.take N.τ) N.venue order (d w) (Band.whirl N.z d w) ∅
  eqn (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev (EqOn ((b.take N.τ).dF (d w).u + denomination • (b.take N.τ).extra (m w)).uncurry
      ((d w).source + denomination • q w).uncurry N.wedge)
end

variable {q : Hy SignalPair} {m : Hy ActPair} {w : Hy ℂ}
variable {b : Hy (Band e.θ)} {d : Hy (Cx (Band e.θ))}

public abbrev pages (d : Hy (Cx (Band e.θ))) : Hy (Cx Page) := Cx.map Band.page d

@[expose] public def chorus (N : Theater e) (q : Hy SignalPair) (d : Hy (Cx (Band e.θ))) :
    Hy (Cx (Song e.θ)) :=
  Cx.ofLinear (((bill (N.poster (pages d)) q).toLinear).prod (Band.body.comp d.toLinear))

namespace chorus

variable [UIdx]

lemma drive (w : ℂ) : (N.chorus q d w).drive = bill (N.poster (pages d)) q w := rfl

lemma force (w : ℂ) : (N.chorus q d w).force = denomination • q w := by
  rw [Song.force, drive, bill_eval, map_add, map_smul]
  exact zero_add _

lemma tape (w : ℂ) : (N.chorus q d w).tape = Band.whirl N.z d w := by
  rw [Song.tape, drive, bill_eval, map_add, map_smul]
  change _ + denomination • 0 = _
  rw [smul_zero, add_zero]; rfl

lemma tip (w : ℂ) : (N.chorus q d w).tip = (d w).beat := by
  refine Prod.ext ?_ rfl
  change (N.chorus q d w).drive.rates = 0
  rw [drive, bill_eval, map_add, map_smul]
  change _ + denomination • 0 = _
  rw [smul_zero, add_zero]; rfl

end chorus

/-! ## Page estimates -/

namespace Notice

variable [Cusp.Engine] (n : N.Notice q m b d)
include n

lemma pinned (h : N.pin) : Ev (pages d = 0) :=
  (n.pin h).mono fun h => Cx.ext h

lemma wide : Wide N.venue (pages d) := by
  have a := n.stint 1 (.const _)
  have c := n.stint (-Complex.I) (.const _)
  refine ⟨?_, fun k => (Page.gauge_valid k).evValid.cx_iff.mpr ⟨a.page k, c.page k⟩⟩
  filter_upwards [a.box, c.box] with i h k w
  rw [Cx.formula]
  intro x hx
  by_contra hn
  have e : (pages d).re x = 0 := not_not.mp (mt (@h x) hn)
  have f : (pages d).im x = 0 := not_not.mp (mt (@k x) hn)
  apply hx
  change w.re • (pages d).re x - w.im • (pages d).im x = 0
  rw [e, f, smul_zero, smul_zero, sub_self]

public lemma play : PagePlay e.θ N.venue N.z N.pin (N.poster (pages d)) :=
  ⟨fun h => (n.pinned h).mono (fun e => by beta_reduce; rw [Theater.poster, e, map_zero, map_zero]),
    _, n.wide, .of_forall rfl⟩

variable [Tracks] (g : N.Backstage)
include g

lemma poster {T : Set ℝ} {j : ℝ} (hw : ‖w‖ ≲ 1) :
    N.Affordable T j (N.poster (pages d) w) := by
  by_cases h : N.pin
  · refine Take.Affordable.zero.congr ((n.pinned h).mono fun e => ?_)
    rw [Theater.poster, e, map_zero, map_zero]; rfl
  obtain ⟨c, hc, bd⟩ := n.wide.page (e.θ.S ^ 4 + e.θ.μ)
  rw [← g.freq] at bd
  refine ⟨_, g.venue, c * ‖w‖, ?_, by ugrow [bd, N.poly.of_bound hw]⟩
  filter_upwards [hc, n.wide.box, n.unit h] with i hc box hz
  rw [Theater.poster, Drive.wind_apply]
  refine volume_signal fun k => (Page.ink_valid ..).mono (r := c * ‖w‖) ⟨?_, ?_⟩ ?_
  · exact Page.In.long ((box _).trans inter_subset_left) _
  · have hc := Gauge.cx_apply hc (w * N.z ^ k)
    rw [norm_mul, norm_zpow, hz, one_zpow, mul_one] at hc
    exact (Weyl.size_Dv ..).trans hc
  · refine le_mul_of_one_le_right ?_ (Real.one_le_exp_iff.mpr ?_)
    · exact mul_nonneg ((Page.gauge_valid _).cx.nonneg hc) (norm_nonneg _)
    · exact mul_nonneg e.θ.gain_nonneg (abs_nonneg _)

lemma cost [RegAPI] (hw : ‖w‖ ≲ 1) :
    N.Affordable N.interval (wage e.θ) (N.chorus q d w).drive := by
  have h : N.Drum N.interval (wage e.θ) (q w) := by
    unfold Drum poly
    rw [g.freq]
    exact n.force.drum hw g.pos
  simp only [chorus.drive, bill_eval]
  exact (n.poster g hw).add ((Take.Affordable.accel h).smul g.value.1)

end Notice

/-! ## Transport and close equation -/

section
open Branching.Ha SmoothBranching.Ha
variable {θ : Turf} {τ : Take θ} {b : Band θ} {T : Set ℝ} {x : V 4}

lemma copyState {S : Set (V 4)} (h : Same τ b S) (hx : x ∈ S) :
    (τ.scene.state τ.u).uncurry x = (τ.scene.state b.u).uncurry x :=
  Prod.ext (congrFun (congrFun h.env _) _) (h.j2 hx)

lemma copyEq {S : Set (V 4)} (h : Same τ b S) (hx : x ∈ S)
    (u : Field) (r : ℝ) (m : Ground Reduced.Param) :
    (τ.dF u + r • τ.extra m).uncurry x =
      ((b.take τ).dF u + r • (b.take τ).extra m).uncurry x := by
  let F := fderiv ℝ Reduced.form.resid
  change F ((τ.scene.state τ.u).uncurry x) ((τ.scene.denv τ.u u).uncurry x, _)
    + _ + r • F ((τ.scene.state τ.u).uncurry x) _ = _
  rw [copyState h hx, h.denv]
  rfl

lemma continuous_eq (g : Reduced.Good (τ.u.uncurry x)) (k : Shape ⊤ τ.scene) (d : τ.k = 0)
    {u : Field} (v : τ.u.Class 2 T) (e : u.Class 2 T)
    (ht : x 0 ∈ T) (r : ℝ) {m : Ground Reduced.Param} (hc : Profile ⊤ m) :
    ContinuousAt (τ.dF u + r • τ.extra m).uncurry x := by
  have k := k.of_le (j := 0 + 1) le_top
  have s : ContinuousAt (τ.scene.state τ.u).uncurry x :=
    (k.env orthodox τ.u).cd.continuous.continuousAt.prodMk ((v.j2.at ht).continuousAt)
  have df : ContDiffAt ℝ 1 Reduced.form.resid ((τ.scene.state τ.u).uncurry x) :=
    Reduced.form_resid_cd contDiffAt_id g
  have df := (df.continuousAt_fderiv one_ne_zero).comp s
  rw [Take.dF, d, He.Damp.op_off, add_zero]
  exact (df.clm_apply ((k.denvξ orthodox τ.u u 0).cd.continuous.continuousAt.prodMk
    ((e.j2.at ht).continuousAt))).add
      ((continuousAt_const (y := r)).smul (df.clm_apply (hc.cd.continuous.continuousAt.prodMk continuousAt_const)))
end

abbrev surround (N : Theater e) := Ioo (-(N.P+1)) (N.P+1)

lemma surround_sub : N.interval ⊆ N.surround :=
  fun _ hx => ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩

namespace Notice

variable [Cusp.Engine] [Tracks]
variable (n : N.Notice q m b d) (g : N.Backstage) (hw : ‖w‖ ≲ 1)
include n g hw

lemma base : N.Baseline N.interval (d w).u := by
  have h := (n.stint w hw).u (N.P+1)
  rw [← g.freq] at h
  have l : depth e.θ + 1 ≤ e.θ.sound := by
    unfold depth Turf.xt Turf.sound; upar at g.valid.tower
  have h := (h.iso_of_le l).iso_mono (.of_forall fun (h : _ ∈ N.surround) => Ioo_subset_Icc_self h)
  exact ⟨fun _ hx => h.iso_jet (.of_forall isOpen_Ioo) (hx.mono fun x => surround_sub x)⟩

lemma slots :
    (d w).slots ≲g[N.poly, Gauge.ofNorm.cube e.θ.pitch N.surround] 1 := by
  unfold poly
  rw [g.freq]
  exact ((n.stint w hw).slots (N.P+1)).map (.of_forall fun _ h =>
    Gauge.cube_mono h Ioo_subset_Icc_self)

lemma qclass : Ev ((N.chorus q d w).tip.QClass 1 N.interval) :=
  (n.slots g hw).mem.mono fun ⟨_, h⟩ _ ht =>
    (cube_contDiffOn (Gauge.cube_of_le h (show 1+1 ≤ _ by unfold Turf.pitch Turf.sound Turf.cash; upar at g.valid.tower))
      isOpen_Ioo).contDiffAt (isOpen_Ioo.mem_nhds (surround_sub ht))

lemma residual [MoldAPI] {x : Hy (V 4)} (hx : Ev (x ∈ closure N.wedge))
    (ht : Ev (x 0 ∈ N.interval)) :
    ‖residual N.τ (d w).u (N.chorus q d w).drive (N.adjust m w) x‖ ≺[N.poly] 1 := by
  have st := ((n.stint w hw).source (N.P+1)).iso_mono (.of_forall fun (h : _ ∈ N.surround) => Ioo_subset_Icc_self h)
  rw [← g.freq] at st
  obtain ⟨c, hs, he⟩ := st
  suffices hh : Ev (‖Theater.residual N.τ (d w).u (N.chorus q d w).drive
    (N.adjust m w) x‖ ≤ c) by ugrow [he, hh]
  have l : 2 ≤ e.θ.xt / 10 := by unfold Turf.xt; upar at g.valid.tower
  have a := (n.base g hw).cd_two g.toStage
  filter_upwards [n.eqn w hw, n.compare, g.basic, g.off, g.shape, g.wedge_cl_sub,
    hx, ht, n.force.profile, n.messages.profile, hs, a] with i eq copy t k p sub hx ht f s u a
  have l' : 0+1 ≤ Aperture.order e.θ := by unfold Aperture.order; upar at g.valid.tower
  have hc := continuous_eq (t.studio.good _ _ (g.mem_chamber.mp (sub hx))) p k
    ((t.smooth.of_le l).mono (subset_univ _)) a ht denomination (s w)
  have r := Iso_class (Iso_of_le u l') isOpen_Ioo
  have hr : ContinuousAt ((d w).source + denomination • q w).uncurry x :=
    (r.at (surround_sub ht)).continuousAt.add
      ((continuousAt_const (y := denomination)).smul (f w).cd.continuous.continuousAt)
  have e := tendsto_nhds_unique_of_frequently_eq hc hr ((mem_closure_iff_frequently.mp hx).mono
    fun _ hy => (copyEq copy (subset_closure hy) _ _ _).trans (eq hy))
  unfold Theater.residual
  rw [show (N.chorus q d w).drive.force = _ from chorus.force w]
  change ‖(N.τ.dF _ + denomination • _).uncurry x - _‖ ≤ _
  rw [e]
  change ‖(d w).source.uncurry x + (denomination • q w) (x 0) (sp x) - _‖ ≤ _
  rw [add_sub_cancel_right]
  exact Iso_eval u (surround_sub ht) _

end Notice

/-! ## Tip comparison -/

section
open Branching.Cusp SmoothBranching.Cusp
variable [Engine] {θ : Turf}

structure SameTip (τ : Take θ) (b : Band θ) : Prop where
  basic : τ.Basic
  band : (b.take τ).tip.Reg τ.cut univ
  q : τ.tip.q = (b.take τ).tip.q
  tape : τ.tape = b.tape
  u (t : ℝ) : EqJet (buffer θ) τ.tip.u.uncurry (b.take τ).tip.u.uncurry (τ.tip.tip t)

namespace SameTip

variable {τ : Take θ} {b : Band θ} (h : SameTip τ b)
include h

lemma enough : Cusp.depth θ + 1 ≤ buffer θ := by
  unfold Cusp.depth buffer Cusp.N; upar at h.basic.valid.tower

lemma tip : τ.tip.tip = (b.take τ).tip.tip := by
  unfold Input.tip Input.frame
  rw [h.q]

lemma view (t) : τ.tip.view t = (b.take τ).tip.view t := by
  rw [Input.view, Input.view, h.q, ← h.tip, (h.u t).value]
  rfl

lemma dview (t) (v) : τ.tip.dview v t = (b.take τ).tip.dview v t := by
  simp only [Input.dview, ← h.tip, (h.u t).fderiv_eq (le_trans (Nat.succ_pos _) h.enough)]

lemma jar {k} (hk : k ≤ buffer θ) (t) :
    jar k τ.tip.g (τ.tip.tip t) = jar k (b.take τ).tip.g (τ.tip.tip t) :=
  (((EqJet.refl (h.basic.reg.base.s.at trivial)).prodMk (h.u t)).of_le hk).jar_eq

lemma field [LocatorAPI] {s : Song θ} {T : Set ℝ}
    (c : s.u.Class (Cusp.depth θ) T) {t : ℝ} (ht : t ∈ T) :
    τ.tip.dfield s.tip t = (b.take τ).tip.dfield s.tip t := by
  have hv : ContDiffAt ℝ (Cusp.depth θ) s.tip.g (τ.tip.tip t) :=
    contDiffAt_const.prodMk (c.at ht)
  rw [LocatorAPI.dfield hv, LocatorAPI.dfield (h.tip ▸ hv)]
  simp only [Input.lens, Input.dlens, h.q, ← h.tip,
    h.jar (Nat.le_of_succ_le h.enough), h.jar h.enough]
  rfl

lemma rem [EmitAPI] (s : Song θ) :
    τ.drem s = (b.take τ).drem s := by
  rw [Take.drem_apply, Take.drem_apply, Take.dcusp_apply, Take.dcusp_apply]
  refine congrArg (s.u - ·) (funext fun t => funext fun x => ?_)
  change _ = (b.take τ).tip.dplay _ τ.cut τ.P (fun _ => b.tape) _ _ _
  rw [EmitAPI.dplay h.basic.valid h.basic.pos _ _ (h.basic.reg.view trivial),
    EmitAPI.dplay h.basic.valid h.basic.pos _ _ (h.band.view trivial), h.tape, h.view, h.dview]

end SameTip
end

namespace Notice

variable [Cusp.Engine] [Tracks] [MoldAPI]
variable (n : N.Notice q m b d) (g : N.Backstage)
include n g

lemma sameTip : Ev (SameTip N.τ b) := by
  have l : Cusp.buffer e.θ < e.θ.sound := by
    unfold Cusp.buffer Cusp.N Turf.sound; upar at g.valid.tower
  filter_upwards [n.compare, n.chair, g.basic, g.tip_wedge] with i h k t x
  exact ⟨t, k, h.slots, h.tape, fun u => ⟨t.reg.base.u.at trivial, k.base.u.at trivial,
    fun j hj => h.jet j (hj.trans_lt l) (x u)⟩⟩

variable (hw : ‖w‖ ≲ 1)
include hw

lemma timely [Cusp.LocatorAPI] : N.Timely N.interval (N.chorus q d w) where
  baseline := n.base g hw
  slots := n.qclass g hw
  law := by
    have l : Cusp.depth e.θ ≤ depth e.θ := by
      unfold depth Turf.xt Cusp.depth Cusp.N; upar at g.valid.tower
    filter_upwards [n.sameTip g, (n.stint w hw).law, (n.base g hw).cd] with i h law c t ht
    rw [h.field (c.of_le l) ht, chorus.tip]
    exact law t trivial

variable [Cusp.EmitAPI]

lemma iso : N.τ.drem (N.chorus q d w) ≲g[N.poly, Iso (Aperture.order e.θ) N.surround] 1 := by
  unfold poly; rw [g.freq]
  refine (((n.stint w hw).rem (N.P+1)).iso_mono (.of_forall fun h => Ioo_subset_Icc_self h)).congr ?_
  filter_upwards [n.sameTip g] with i h
  rw [h.rem, Take.drem_apply, Take.dcusp_apply, chorus.tip, chorus.tape]
  rfl

omit [MoldAPI] in
lemma per : Ev ((N.τ.drem (N.chorus q d w)).Per univ) := by
  filter_upwards [g.basic, (n.stint w hw).per] with i k p
  rw [Take.drem_apply, Take.dcusp_apply]
  intro t ht
  exact (p t ht).sub ((Cusp.EmitAPI.foot k.valid k.pos k.reg.toWell _ _ _).2.per t ht)

lemma regular : Ev ((N.τ.drem (N.chorus q d w)).Class 1 N.surround) :=
  (n.iso g hw).mem.mono fun ⟨_, h⟩ =>
    Iso_class (Iso_of_le h (by unfold Aperture.order; upar at g.valid.tower)) isOpen_Ioo

lemma wave [RegAPI] : N.τ.drem (N.chorus q d w) ≲g[N.poly, Wave (wage e.θ) N.surround] 1 := by
  have l : e.θ.S + 300 + 1 ≤ Aperture.order e.θ := by unfold Aperture.order; upar at g.valid.tower
  have hl : wage e.θ ≤ (↑(e.θ.S+300) : ℝ) := by unfold wage; norm_cast
  have h := ((n.iso g hw).iso_of_le l).iso_tri
    ((n.per g hw).mono fun h t _ => h t trivial)
  refine (h.tri_of_le hl (show 0+1 ≤ _ by omega)).map ((n.regular g hw).mono fun r _ a => ?_)
  exact Wave_iff.mpr ⟨r, Tri_ws_zero a, Tri_ws_zero (Tri_dt a r (.Ioo (by linarith [g.pos])))⟩

end Notice

/-! ## Shift and cut -/

section
open Branching.Cusp SmoothBranching.Cusp

lemma pair_translate {u v : Field} {P} (h : ∀ t, u (t + P) = v t) :
    u.pair P = v.pair 0 := by
  rw [← zero_add P]
  refine Prod.ext (h 0) (funext fun x => ?_)
  change deriv (fun t => u t x) _ = deriv (fun t => v t x) _
  rw [← deriv_comp_add_const]
  simp only [h]

lemma drem_translate [Engine] [EmitAPI] {θ : Turf} {τ : Take θ} (t : τ.Basic)
    {s s' : Song θ} (hp : τ.Spool s.tape) (hx : s.tip.shift τ.P = s'.tip)
    (hy : (fun k => s.tape (k+1)) = s'.tape) (a) :
    τ.drem s (a+τ.P) = τ.drem s' a := by
  obtain ⟨_, hp, _, h⟩ := hp
  obtain ⟨_, hb, p⟩ := t.tape
  have l : θ.gain ≤ 0.001 := by unfold Turf.gain; upar at t.valid.tower
  have i : τ.tip.shift τ.P = τ.tip :=
    Prod.ext rfl (Prod.ext (funext t.periodic.s)
      (Prod.ext (funext t.periodic.u) (funext t.periodic.q)))
  have e := EmitAPI.dshift t.valid t.pos (fed_const hb p) (fed h hp l) 1
    (t := a) (v := s.tip) (t.reg.view trivial)
  rw [Int.cast_one, one_mul, i, hx, hy] at e
  exact congrArg₂ (· - ·) (congrArg (fun x : Input θ => x.u a) hx) e.symm

end

namespace Notice

variable [Cusp.Engine] [Tracks] (g : N.Backstage)
include g

lemma turns (hw : ‖w‖ ≲ 1) : ‖w * N.z‖ ≲ 1 := by
  simp only [norm_mul]
  ugrow [hw, g.z_upper]

lemma seam [LawAPI] [Cusp.EmitAPI] [MoldAPI] [RegAPI]
    (n : N.Notice q m b d) (hw : ‖w‖ ≲ 1) :
    Ev (N.τ.slice N.P (N.chorus q d w) = N.τ.slice 0 (N.chorus q d (w * N.z))) := by
  filter_upwards [n.regular g hw, n.regular g (turns g hw), n.twist, g.period, g.basic,
    (n.cost g hw).spool, g.z_ne] with i r r' t p k spool hz
  apply State.ext
  · rw [LawAPI.slice_pair r (surround_sub g.right), LawAPI.slice_pair r' (surround_sub g.left), ← p]
    apply pair_translate
    apply drem_translate k spool
    · rw [chorus.tip, chorus.tip]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext (t.u w)) (funext (t.slots w))))
    · funext k
      rw [chorus.tape, chorus.tape]
      unfold Band.whirl
      rw [add_comm k, zpow_add₀ hz, zpow_one, mul_assoc]
  · rw [LawAPI.slice_slots, LawAPI.slice_slots, ← p, ← zero_add N.τ.P]
    exact t.slots w 0

end Notice

def cut {θ : Turf} : State θ →ₗ[ℝ] State θ :=
  Ha.shopI.cutPair.prodMap LinearMap.id

section
variable [Cusp.Engine] [Tracks] [Ha.PanelAPI] (g : N.Backstage)
variable {x : Hy (State e.θ)}
include g

lemma cut_blank [MoldAPI] (hp : x.pair ≲g[N.poly, Phase.gauge (wage e.θ)] 1)
    (t : ℝ) : N.Hush (x - cut x) t := by
  apply Hush.of_blank
  filter_upwards [g.wedge_cl_sub, hp.mem] with i sub h
  obtain ⟨_, h⟩ := h
  refine ⟨?_, fun y hy => ?_⟩
  · rw [map_sub]; exact sub_self _
  have hy' := g.mem_chamber.mp (sub hy)
  rw [sp_tx] at hy'
  rw [map_sub]
  refine ⟨sub_eq_zero.mpr (Ha.PanelAPI.projectsI.agree ?_ hy').symm,
    sub_eq_zero.mpr (Ha.PanelAPI.projectsI.agree ?_ hy').symm⟩
  · exact ⟨_, (Phase.gauge_of_le h (by unfold wage; linarith)).1⟩
  · rw [show (5 : ℝ) = 6-1 by norm_num]
    exact ⟨_, (Phase.gauge_of_le h (show 6 ≤ _ by unfold wage; linarith)).2⟩

omit g in
lemma cut_high [LawAPI] [Ha.StateAPI] (hp : x.pair ≲g[N.poly, Phase.gauge (wage e.θ)] 1)
    (hs : ‖x.slots‖ ≲[N.poly] 1) : N.High (cut x) (wage e.θ) := by
  obtain ⟨C, _, h⟩ := Ha.StateAPI.cut_bound SymIx Ha.shopI.st (wage e.θ)
  have l : 20 ≤ wage e.θ := by unfold wage; linarith
  have a := Ha.PanelAPI.goodI
  obtain ⟨c, hc, bd⟩ := hp
  refine ⟨C*c + ‖x.slots‖, hc.mono fun p => LawAPI.st_iff.mpr ?_, by ugrow [hs, bd]⟩
  have q := h a rfl ⟨_, Phase.gauge_of_le p l⟩ p
  exact ⟨⟨(Ha.Shop.state_mem.mp (a.cutPair_mem l ⟨_, p⟩ 0)).1,
      Phase.gauge_valid.mono q (le_add_of_nonneg_right (norm_nonneg _))⟩,
    le_add_of_nonneg_left (Phase.gauge_valid.nonneg q)⟩
end

namespace Notice

variable [Cusp.Engine] [Tracks] [MoldAPI] [LawAPI] [Cusp.EmitAPI] [RegAPI]

public def purse (N : Theater e) (q : Hy SignalPair) (d : Hy (Cx (Band e.θ))) :
    Hy (Cx (State e.θ)) :=
  Cx.map (cut.comp (N.τ.slice 0)) (N.chorus q d)

variable (n : N.Notice q m b d) (g : N.Backstage)
include n g

lemma phase (hw : ‖w‖ ≲ 1) :
    (N.τ.slice 0 (N.chorus q d w)).pair ≲g[N.poly, Phase.gauge (wage e.θ)] 1 := by
  have hz := surround_sub g.left
  refine (n.wave g hw).map (.of_forall fun _ h => ?_)
  rw [LawAPI.slice_pair h.smooth hz]
  exact h.pair 0 hz

variable [Ha.StateAPI] [Ha.PanelAPI]

lemma high (hw : ‖w‖ ≲ 1) : N.High (purse N q d w) (wage e.θ) := by
  refine cut_high (n.phase g hw) (gbound_ofNorm_iff.mp ?_)
  refine (n.slots g hw).map (.of_forall fun _ h => ?_)
  rw [LawAPI.slice_slots]
  exact Gauge.cube_apply h (surround_sub g.left)

omit [Ha.StateAPI] in
public lemma writ [Cusp.LocatorAPI] (hw : ‖w‖ ≲ 1) :
    N.Writ (N.chorus q d w) (bill (N.poster (pages d)) q w)
      (purse N q d w) (purse N q d (w * N.z)) (N.adjust m w) where
  drive := .of_forall rfl
  timely := n.timely g hw
  residual _ hx ht := n.residual g hw hx ht
  start := cut_blank g (n.phase g hw) 0
  final := (cut_blank g (n.phase g (turns g hw)) N.P).congr
    ((n.seam g hw).mono fun e => by rw [e]; rfl)

public lemma voucher [Cusp.LocatorAPI] :
    N.Voucher q m (N.poster (pages d)) (purse N q d) :=
  fun _ hw => ⟨n.cost g hw, n.high g hw, n.high g (turns g hw), _, n.writ g hw⟩

end Notice

lemma shorten [Cusp.Engine] {t : Hy (Take e.θ)} {R n B U}
    (v : e.θ.Valid) (h : Band.Follow t R n b B U) : Band.Stint t R n b B U where
  per := h.per
  per_source := h.per_source
  box := h.box
  page := h.page
  source _ := h.source.iso_mono (.of_forall fun _ => trivial)
  u _ := h.u.iso_mono (.of_forall fun _ => trivial)
  slots _ := h.slots.map (.of_forall fun _ h => Gauge.cube_mono h (subset_univ _))
  reg := by
    have l : 1 ≤ e.θ.sound := by unfold Turf.sound; upar at v.tower
    exact h.u.mem.mono fun ⟨_, u⟩ =>
      Iso_class (Iso_of_le u (by omega)) isOpen_univ
  law := h.law
  rem _ := h.rem.iso_mono (.of_forall fun _ => trivial)
  eqn := h.eqn

end Laser.Dual.Theater
end

section
namespace Laser.Dual.Active
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open Theater Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set
open Port.Control.Base (show0)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim]
  {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop} (h : Active p z pin)
include h

local notation "H" => hall p z pin

public lemma backstage [Cusp.Engine] [Tracks] [Piano.LockerAPI] [Booking] [Roster] [StageAPI] :
    (H).Backstage where
  toStage := stage h.book
  freq := rfl
  scene := ⟨(show0 e).scene, rfl⟩
  stack := Piano.stack h.valid p h.wider h.tune

variable {q : Hy SignalPair} {m : Hy ActPair} {s : Hy (Song e.θ)}
variable [Cal.SiteCore] [Cal.SiteData] [Branching.Stab.Stage] [StoryAPI] [Port.Control.RenderBaseAPI]
  [Cal.HeaderFace] [Frame.ReadingAPI]

public lemma target (hq : (H).Soft q) (hm : (H).Replies s m) :
    GlobalK.Request.TargetOK (show0 e) z q m where
  force := hq.spun
  act := hm.spun
  away := by
    obtain ⟨δ, hp, hd⟩ := hq.away
    refine ⟨δ, hp, hd.mono fun k w y hy => k w y ?_⟩
    have hs := (Port.Control.RenderBaseAPI.rendered h.valid).bare.story
    change ‖sp y - sp (tx _ (((show0 e).ref.s _).X 0))‖ < δ
    rwa [sp_tx, hs.zero_eq]
  locus := hm.locus

variable [Cusp.Engine] [Tracks] [Plan] [Next.West] [Fill.Data] [Fill.Aux]
  [CompareAPI] [Aperture.API] [Fill.API]

omit [Cal.SiteCore] [Cal.SiteData] [Branching.Stab.Stage] [StoryAPI] [Port.Control.RenderBaseAPI]
  [Cal.HeaderFace] [Frame.ReadingAPI] in
public lemma notice (g : (H).Backstage) {k d} (hk : pin → k = GlobalK.Kind.pin)
    (ht : GlobalK.Request.TargetOK (show0 e) z q m)
    (hd : Aperture.Answer (((Aperture.band e).fn p).take (show0 e).toTake)
      (Album.Base.venue e + 4) (Aperture.zone e p) k z q m d) :
    (H).Notice q m ((Aperture.band e).fn p) d := by
  have v := Aperture.good h.valid
  have chair := v.round.chair p h.six
  have vz : Ev ((H).wedge ⊆ Aperture.zone e p) :=
    g.rho_nn.mono fun hh => refines_subset (Fill.grown h.valid).refines hh
  refine ⟨ht.force, ht.act, h.compare.aperture, chair.reg, h.control,
    fun hp => hd.page (hk hp), hd.twist, fun w hw => ?_,
    fun _ hw => ((hd.eqn _ hw).and vz).mono fun x => x.1.mono x.2⟩
  by_cases hk : k = .pin
  · exact hd.stint w hw hk
  · exact shorten g.valid (hd.follow w hw hk)

omit h in
public lemma vouchers [Cusp.LocatorAPI] [Cusp.EmitAPI] [LawAPI] [MoldAPI] [Ground.RegAPI]
    [Ha.StateAPI] [Ha.PanelAPI] (t : Ticket p z pin false) (g : (H).Backstage) :
    (H).Vouchers (PagePlay e.θ (H).venue z pin) := by
  intro q m s hq hm
  have h := t.active
  have ht := h.target hq hm
  suffices ∃ d, (H).Notice q m ((Aperture.band e).fn p) d by
    obtain ⟨d, n⟩ := this
    exact ⟨_, _, n.play, n.voucher g⟩
  have v := Aperture.good h.valid
  by_cases hp : pin
  · obtain ⟨d, hd⟩ := v.pin h.six (t.pin hp) ht
    exact ⟨_, h.notice g (fun _ => rfl) ht hd⟩
  obtain ⟨d, hd⟩ := v.control h.six (h.control hp) ht
  exact ⟨_, h.notice g (fun k => (hp k).elim) ht hd⟩

end Laser.Dual.Active
end

/-!
# Outside the wedge

First, data missing a smaller cap are killed in a bounded number of
periods by chamber lifetime. Use the auxiliary fill model's exact
supported inverse on the wedge exterior. Its cycle agrees with actual
evolution on the smaller cap; on this domain the model wave really
solves the current equation, and for these data there is neither slot
nor sensor response. Thus:

* On the wedge exterior we can solve the seam equation to within
  errors that are killed.
* Consequently we can solve exactly there.
* In particular state readings supported off the wedge are even.
-/

section
namespace Laser.Dual.Theater
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast ContDiff

variable {e : Cal.Env} {N : Theater e}

open Branching.Ground SmoothBranching.Ground Life
open Branching.Ha (Machine)
open SmoothBranching.Ha (Shop)
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Pair" => Phase (Ten ℝ)
local notation "Field" => Ground (Ten ℝ)

/-! ## Closure and predecessor lemmas -/

section
open SmoothBranching.Extensions
variable [MoldStencilAPI] {U : Set (V 4)} {ε a b t : ℝ} {x : V 4}
  {y : V 3} {T : Set ℝ} {u v : Field} {k : ℕ}

public lemma shore_dense (r : Roomy ε U) (p : 0 < ε) (hy : tx t y ∈ closure U) :
    ∃ᶠ z in 𝓝 y, tx t z ∈ U :=
  mem_closure_iff_frequently.mp (show y ∈ closure {z | tx t z ∈ U} by
    rw [r.closure_slice p]; exact hy)

public lemma slab_dense (r : Roomy ε U) (p : 0 < ε)
    (hx : x ∈ closure U) (ab : a < b) (ht : x 0 ∈ Icc a b) :
    ∃ᶠ z in 𝓝 x, z ∈ U ∧ z 0 ∈ Ioo a b := by
  apply (mem_closure_iff_frequently (s := U ∩ {z | z 0 ∈ Ioo a b})).mp
  have hh : sp x ∈ closure {z | tx (x 0) z ∈ U} := by
    rw [r.closure_slice p, mem_ofPred, tx_sp]; exact hx
  rw [← tx_sp x]
  apply closure_minimal _ isClosed_closure
    (mem_closure_image (f := tx (x 0)) (continuous_const.tx continuous_id).continuousAt hh)
  rintro _ ⟨z, hz, rfl⟩
  refine r.isOpen.inter_closure ⟨hz, ?_⟩
  rw [← closure_Ioo ab.ne] at ht
  exact closure_mono (by rintro _ ⟨_, h, rfl⟩; exact h)
    (mem_closure_image (f := (tx · z)) (continuous_id.tx continuous_const).continuousAt ht)

public lemma slab_germ (r : Roomy ε U) (p : 0 < ε)
    (hx : x ∈ closure U) (ab : a < b) (ht : x 0 ∈ Icc a b)
    {P : V 4 → Prop}
    (h : ∀ᶠ y in 𝓝 x, y ∈ U → y 0 ∈ Ioo a b → P y) :
    ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, P z := by
  refine ((slab_dense r p hx ab ht).and_eventually h.eventually_nhds).mono ?_
  rintro y ⟨⟨hy, hs⟩, e⟩
  filter_upwards [e, r.isOpen.eventually_mem hy,
    (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hs)]
    with _ g using g

public lemma slab_flat (r : Roomy ε U) (p : 0 < ε)
    (hx : x ∈ closure U) (ab : a < b) (ht : x 0 ∈ Icc a b)
    (h : u.Class k (Icc a b))
    (gone : ∀ᶠ y in 𝓝 x, y ∈ U → y 0 ∈ Ioo a b → u.uncurry y = 0) :
    jnorm k u.uncurry x = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (h.at ht).continuousAt_jnorm tendsto_const_nhds
  refine (slab_germ r p hx ab ht gone).mono fun y eq => ?_
  rw [jnorm_congr (g := 0) eq]
  exact jnorm_zero_fun

public lemma shore_j1 (r : Roomy ε U) (p : 0 < ε) (ht : t ∈ T) (h : u.Class 1 T)
    (hy : tx t y ∈ closure U)
    (gone : ∀ᶠ z in 𝓝 y, tx t z ∈ U → u t z = 0 ∧ u.dt t z = 0) :
    u.j1 t y = 0 := by
  have hh := (h.j1.space ht).continuous.continuousAt (x := y)
  apply tendsto_nhds_unique_of_frequently_eq hh tendsto_const_nhds
  refine ((shore_dense r p hy).and_eventually gone.eventually_nhds).mono ?_
  rintro z ⟨hz, e⟩
  obtain ⟨hz1, hz2⟩ := mem_of_mem_nhds e hz
  refine Prod.ext ?_ <| funext fun i => ?_
  · exact hz1
  rw [h.grad ht]
  cases i using Fin.cases with
  | zero => exact hz2
  | succ i =>
    have eg : u t =ᶠ[𝓝 z] 0 :=
      (e.and ((continuous_const.tx continuous_id).continuousAt.eventually
        (r.isOpen.eventually_mem hz))).mono fun _ hh => (hh.1 hh.2).1
    rw [derivSlice_succ]
    exact eg.pd_eq.trans pd_zero

public lemma shore_ic (r : Roomy ε U) (p : 0 < ε) (ht : x 0 ∈ T)
    (h : u.Class 2 T) (hx : x ∈ closure U)
    (ic : PairZero U (x 0) (u.pair (x 0))) : u.j1.uncurry x = 0 :=
  shore_j1 r p ht (h.of_le (by decide)) (by rwa [tx_sp]) <|
    .of_forall fun z hz => ic z (subset_closure hz)

lemma slab_j2 (r : Roomy ε U) (p : 0 < ε)
    (hx : x ∈ closure U) (ab : a < b) (ht : x 0 ∈ Icc a b)
    (h : u.Class 2 (Icc a b))
    (gone : ∀ y ∈ U, y 0 ∈ Ioo a b → u.uncurry y = 0) :
    u.j2.uncurry x = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (h.j2.at ht).continuousAt tendsto_const_nhds
  refine (slab_germ r p hx ab ht (P := fun z => u.uncurry z = 0)
    (.of_forall gone)).mono fun y h => ?_
  have eq : u.uncurry =ᶠ[𝓝 y] (0 : Field).uncurry := h
  have e : (0 : Field).j2 = 0 := by simpa using Ground.j2_smul 0 u
  rw [uncurry_j2, WJ.j2_congr eq, ← uncurry_j2, e]; rfl

variable {θ : Turf} {τ : Take θ}
section
omit [MoldStencilAPI]

public lemma resid_free (k : τ.k = 0) (u : Field) (x : V 4) :
    (τ.linF false u).uncurry x =
      ((τ.scene.lc τ.u).uncurry x).resid (u.j2.uncurry x) := by
  change (τ.dF0 u).uncurry x = _
  rw [Take.dF0, k, He.Damp.op_off, add_zero]
  rfl

public lemma resid_sub (k : τ.k = 0) (hu : u.Class 2 T) (hv : v.Class 2 T) (ht : x 0 ∈ T) :
    (τ.linF false (u-v)).uncurry x = (τ.linF false u).uncurry x - (τ.linF false v).uncurry x := by
  rw [resid_free k, resid_free k, resid_free k]
  have he : (u-v).j2.uncurry x = u.j2.uncurry x - v.j2.uncurry x :=
    congrFun (hu.j2_sub hv ht) _
  rw [he, ← WJ.LC.residL_apply, map_sub]; rfl

public lemma pair_sub (hu : u.Class 1 T) (hv : v.Class 1 T) (ht : t ∈ T) :
    (u-v).pair t = u.pair t - v.pair t := by
  rw [← (hu.sub hv).trace_eq ht, map_sub, hu.trace_eq ht, hv.trace_eq ht]

public lemma shore_pair (hu : u.Class 1 T) (ht : t ∈ T)
    (gone : ∀ x ∈ closure U, x 0 = t → u.j1.uncurry x = 0) :
    PairZero U t (u.pair t) := by
  intro x hx
  have e := gone _ hx rfl
  rw [uncurry_tx] at e
  exact ⟨congrArg Prod.fst e, (hu.grad ht x 0).symm.trans (congrArg (·.2 0) e)⟩

end

public lemma predecessor [Cusp.Engine] [Tracks] [LifeAPI]
    (h : Clear τ) (w : Yard τ ε U (Icc a b))
    (hu : u.Class 2 (Icc a b)) (ic : PairZero U a (u.pair a))
    (hx : x ∈ closure U) (ht : x 0 ∈ Icc a b) (hne : u.j1.uncurry x ≠ 0) :
    ∃ y ∈ closure U, y 0 ∈ Icc a b ∧
      (Lor.ofSlice τ.I).Causal {z | z ∈ closure U ∧ z 0 ∈ Icc a b} y x ∧
      (τ.linF false u).uncurry y ≠ 0 := by
  obtain ⟨y, hy, t, c, e⟩ := LifeAPI.predecessor h isClosed_closure w.inside
    (fun _ hz ht => w.step _ hz (Ioc_subset_Icc_self ht)) hu hx ht hne
  refine ⟨y, hy, t, c, e.resolve_right ?_⟩
  rintro ⟨rfl, ne⟩
  exact ne (shore_ic w.roomy w.pos t hu hy ic)

end

/-! ## Comparing cycles -/

section
variable {D U : Set (V 4)} {θ : Turf} {x : Pair} {j A ε : ℝ}

def deck (θ : Turf) : Pair →ₗ[ℝ] State θ := LinearMap.inl ℝ _ _

lemma copy {s : Set (V 3)} : s ⊆ Ha.copies s := fun _ h =>
  ⟨0, by rwa [show Micro.grid 0 = (0 : V 3) from funext fun _ => Int.cast_zero, add_zero]⟩

lemma inner {t : ℝ} {y : V 3} (h : tx t y ∈ D) : y ∈ (Fill.shop D).inner t :=
  copy (s := {z | tx t z ∈ D}) h

lemma blank_deck [MoldStencilAPI] (r : Roomy ε D) (p : 0 < ε)
    (h : (Fill.shop D).state j 0 x A) : Life.Blank D 0 (deck θ x) := by
  refine ⟨rfl, fun y hy => ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique_of_frequently_eq
      (h.2.1.continuous.tendsto y) tendsto_const_nhds
      ((shore_dense r p hy).mono fun z hz => h.1.1.2 z (inner hz))
  · exact tendsto_nhds_unique_of_frequently_eq
      (h.2.2.continuous.tendsto y) tendsto_const_nhds
      ((shore_dense r p hy).mono fun z hz => h.1.2.2 z (inner hz))

lemma paid_deck [Cusp.Engine] [Tracks] [LawAPI] (h : (Fill.shop D).state j 0 x A) :
    stGauge θ j (deck θ x) A :=
  LawAPI.st_iff.mpr
    ⟨⟨⟨⟨h.1.1.1, by nofun⟩, ⟨h.1.2.1, by nofun⟩⟩, h.2⟩,
    (norm_zero.trans_le (Shop.state_valid.nonneg h))⟩

lemma funded_shop [Cusp.Engine] [Tracks] [LawAPI] {y : State θ}
    (b : Life.Blank D 0 y) (h : stGauge θ j y A) :
    (Fill.shop D).state j 0 y.pair A := by
  obtain ⟨⟨⟨f, g⟩, p⟩, _⟩ := LawAPI.st_iff.mp h
  refine ⟨⟨⟨f.1, ?_⟩, ⟨g.1, ?_⟩⟩, p⟩
  · rintro z ⟨k, hk⟩
    exact (p.1.per z k).symm.trans (b.2 _ (subset_closure hk)).1
  · rintro z ⟨k, hk⟩
    exact (p.2.per z k).symm.trans (b.2 _ (subset_closure hk)).2

variable [MoldStencilAPI]
  {τ : Take θ} {l : Machine SymIx} {r C : ℝ}

lemma compatible {u : Field} {y : V 4}
    (pos : 0 < τ.P) (off : τ.k = 0)
    (rm : Roomy ε D) (p : 0 < ε)
    (q : Fill.Quiet τ.P (Fill.shop D) r C l)
    (h : l.Sol (Fill.shop D) 20 τ.slab 0 u)
    (hy : rad (sp y) < 0.133) (ht : y 0 ∈ τ.slab)
    (lc : y ∉ D → (τ.scene.lc τ.u).uncurry y = l.lc.uncurry y) :
    (τ.linF false u).uncurry y = 0 := by
  rw [resid_free off]
  by_cases hd : y ∈ D
  · rw [slab_j2 rm p (subset_closure hd) pos ht h.smooth,
        ← WJ.LC.residL_apply, map_zero]
    intro z hz ht
    exact (h.fits _ (Ioo_subset_Icc_self ht)).1.2 _ (inner (by rwa [tx_sp]))
  · have hz := h.eqn _ ht (show sp y ∈ Ha.ball 0.133 from copy (s := {z | _}) hy)
    rw [q.noDelay.op_apply h.smooth ht, q.actual, q.k, He.Damp.op_off,
      Pi.zero_apply, add_zero, Micro.WaveChoice.op_actual] at hz
    rw [lc hd]
    exact hz

variable [Cusp.Engine] [Tracks] [StateAPI] [LawAPI] [LifeAPI] [Ha.RunAPI]

lemma compare_cycle {δ : ℝ}
    (h : Clear τ) (ready : τ.Ready)
    (main : Ward τ ε D τ.slab) (w : Yard τ δ U τ.slab)
    (small : ∀ y ∈ closure U, rad (sp y) < 0.133)
    (q : Fill.Quiet τ.P (Fill.shop D) r C l)
    (lc : EqOn (τ.scene.lc τ.u).uncurry l.lc.uncurry (closure U \ D))
    (base : 20 ≤ j) (level : θ.bottom ≤ j)
    (hx : (Fill.shop D).state j 0 x A) :
    Life.Blank U τ.P (τ.A (deck θ x) - deck θ (l.cycle (Fill.shop D) 0 τ.P x)) := by
  obtain ⟨s, flow, hd, ic, step, silence⟩ := through h ready main
    (mem_st_down ⟨_, paid_deck hx⟩ level) (blank_deck main.roomy main.pos hx)
  have tune := (LawAPI.flow_iff h.toBasic (by nofun)).mp (flow false)
  have cs : s.u.Class 2 τ.slab := tune.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower)
  have mach := q.regular.ready.mono (subset_univ τ.slab)
  obtain ⟨u, sol, iu⟩ := (mach.runs ready.pos Machine.aligned_zero).ex
    (Shop.state_mem_of_le ⟨_, hx⟩ base) Shop.force_valid.zero_mem
  have cu := sol.smooth
  have cd := cs.sub cu
  have hp : 0 ∈ τ.slab := ⟨le_rfl, ready.pos.le⟩
  have ht : τ.P ∈ τ.slab := ⟨ready.pos.le, le_rfl⟩
  have split {t} (ht : t ∈ τ.slab) :=
    pair_sub (cs.of_le (by decide)) (cu.of_le (by decide)) ht
  have ini : PairZero U 0 ((s.u - u).pair 0) := by
    rw [split hp, ← (silence.bare _ hp).pair, ic, iu, show (deck θ x).pair = x from rfl, sub_self]
    exact fun _ _ => ⟨rfl, rfl⟩
  rw [← step, ← mach.eq_cycle ready.pos Machine.aligned_zero sol iu]
  constructor
  · rw [map_sub, LawAPI.slice_slots, (silence.bare _ ht).slots]
    exact sub_self _
  rw [map_sub, (silence.bare _ ht).pair, show (deck θ (u.pair τ.P)).pair = u.pair τ.P from rfl, ← split ht]
  apply shore_pair (cd.of_le (by decide)) ht
  intro z hz he
  by_contra ne
  obtain ⟨y, hy, t, _, ny⟩ := predecessor h w cd ini hz (he.symm ▸ ht) ne
  have gone : (τ.linF false s.u).uncurry y = 0 :=
    (tune.eqn _ t (show sp y ∈ Ha.ki from (small y hy).le)).trans
      (by rw [Song.force, hd, map_zero]; rfl)
  exact ny (by
    rw [resid_sub h.off cs cu t, gone,
      compatible ready.pos h.off main.roomy main.pos q sol (small y hy) t
        (fun nh => lc ⟨hy, nh⟩), sub_self])

end

section

variable [Tracks] {θ : Turf}

def fault (τ : Take θ) (z : ℂ) (y x : Cx (State θ)) :=
  Cx.map τ.A x - (z • x - y)

def Replay (τ : Take θ) (z : ℂ) (D U : Set (V 4)) (K : ℝ) : Prop :=
  ∀ {y : Cx (State θ)} {M}, (stGauge θ (wage θ)).cx y M → (∀ w, Life.Blank D 0 (y w)) →
    ∃ x, (stGauge θ θ.high).cx x (K*M) ∧ (∀ w, Life.Blank D 0 (x w)) ∧
      ∀ w, Life.Blank U τ.P (fault τ z y x w)

lemma replay [Cusp.Engine] [StateAPI] [LawAPI] [LifeAPI] [Ha.RunAPI] [MoldStencilAPI]
    {τ : Take θ} {z : ℂ} {D U : Set (V 4)} {δ ε r C K R : ℝ} {l : Machine SymIx}
    (h : Clear τ) (ready : τ.Ready)
    (main : Ward τ ε D τ.slab) (yard : Yard τ δ U τ.slab)
    (small : ∀ y ∈ closure U, rad (sp y) < 0.133)
    (q : Fill.Quiet τ.P (Fill.shop D) r C l)
    (lc : EqOn (τ.scene.lc τ.u).uncurry l.lc.uncurry (closure U \ D))
    (inv : Fill.Inverts τ.P (Fill.shop D) (θ.S + 150) R K l)
    (hz : R ≤ ‖z‖) :
    Replay τ z D U K := by
  intro y M hy b
  have hm : ((Fill.shop D).state (θ.S + 150) 0).cx (Cx.map State.pair y) M :=
    ⟨hy.1, fun w _ hw => funded_shop (b w)
      (st_down (hy.2 hw) (by unfold wage; gcongr; norm_num))⟩
  obtain ⟨x, hx, eq⟩ := inv z hz _ _ hm
  refine ⟨Cx.map (deck θ) x, ⟨hx.1, fun _ _ hw =>
    st_down (paid_deck (hx.2 hw)) (by unfold Turf.high; gcongr; norm_num)⟩,
    (fun w => blank_deck main.roomy main.pos (Gauge.cx_apply hx w)), fun w => ?_⟩
  have ey : Cx.map (deck θ) (Cx.map State.pair y) = y :=
    Cx.ext fun w => State.ext rfl (b w).1.symm
  rw [fault, ← map_smul, ← ey, ← map_sub, ← eq, sub_sub_cancel, Cx.sub_apply]
  apply compare_cycle h ready main yard small q lc _ _ (hx.2 (show ‖w‖ ≤ ‖w‖ from le_rfl))
  · upar at h.valid.tower
  · upar at h.valid.tower

end

section

variable {U : Set (V 4)} {t : ℝ} {θ : Turf} {x y : State θ}

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.Blank.add (h : Life.Blank U t x) (k : Life.Blank U t y) :
    Life.Blank U t (x+y) := by
  refine ⟨by rw [map_add, h.1, k.1, add_zero], ?_⟩
  rw [map_add]
  intro z hz
  change x.pair.1 z + y.pair.1 z = 0 ∧ x.pair.2 z + y.pair.2 z = 0
  rw [(h.2 z hz).1, (k.2 z hz).1, (h.2 z hz).2, (k.2 z hz).2, add_zero]
  exact ⟨rfl, rfl⟩

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.Blank.smul (h : Life.Blank U t x) (c : ℝ) :
    Life.Blank U t (c • x) := by
  refine ⟨by rw [map_smul, h.1, smul_zero], ?_⟩
  rw [map_smul]
  intro z hz
  change c • x.pair.1 z = 0 ∧ c • x.pair.2 z = 0
  rw [(h.2 z hz).1, (h.2 z hz).2, smul_zero]
  exact ⟨rfl, rfl⟩

end

section
open scoped SmoothBranching.RealArith

variable [Tracks]

/-- Exact seam resolution with blank wedge. -/
@[expose] public def Reimbursement (N : Theater e) : Prop :=
  ∀ {y : Hy (Cx (State e.θ))}, N.Tall y (wage e.θ) → Ev (∀ w, Life.Blank N.wedge 0 (y w)) →
    ∃ x : Hy (Cx (State e.θ)), N.Tall x e.θ.high ∧ Ev (∀ w, Life.Blank N.wedge 0 (x w)) ∧
      Ev (N.z • x - Cx.map N.τ.A x = y)

variable [StateAPI]

public lemma Reimbursement.exterior (h : N.Reimbursement) {ℓ : Hy (Cash e.θ)} (l : N.Ledger ℓ) :
    N.Exterior ℓ := by
  intro y hy b
  obtain ⟨x, hx, _, e⟩ := h hy.single (b.mono fun b w => by rw [Cx.single_apply]; exact b.smul _)
  exact (l.defect hx).congr (e.mono fun e => congrArg ℓ e)

variable [Cusp.Engine] {x y : Hy (Cx (State e.θ))}

omit [StateAPI] in
lemma high_level (g : N.Stage) : e.θ.Level e.θ.roof e.θ.high := by
  unfold Turf.Level Turf.high
  upar at g.valid.tower

lemma tall_A (g : N.Stage) (hx : N.Tall x e.θ.high) :
    N.Tall (Cx.map N.τ.A x) e.θ.high :=
  cx_bound st_valid (g.A (high_level g) hx.re) (g.A (high_level g) hx.im)

variable [MoldAPI] [LifeAPI]

lemma black_A (g : N.Stage) (hx : N.Tall x e.θ.high)
    (b : Ev (∀ w, Life.Blank N.wedge 0 (x w))) :
    Ev (∀ w, Life.Blank N.wedge 0 (N.τ.A (x w))) := by
  obtain ⟨_, _, ward⟩ := g.ward_wedge
  obtain ⟨_, m, _⟩ := hx
  filter_upwards [g.clear, g.ready, g.period, g.wedge_shore, ward, b, m]
    with i c r p shore ward b m w
  obtain ⟨_, _, _, _, e, h⟩ := through c r (ward.mono (subset_univ _))
    (mem_st_down ⟨_, Gauge.cx_apply m w⟩ (high_level g).1) (b w)
  rw [← e]
  apply (h.blank _ (right_mem_Icc.mpr r.pos.le)).mono
  rw [p, ← zero_add N.P, shore]

/-- Picard correction on a nilpotent. -/
lemma repair (g : N.Stage) (hy : N.Tall y e.θ.high) (by' : Ev (∀ w, Life.Blank N.wedge 0 (y w)))
    (hx : N.Tall x e.θ.high) (bx : Ev (∀ w, Life.Blank N.wedge 0 (x w)))
    (n : ℕ) (nil : Ev (∀ w, (N.τ.A ^ n) (fault N.τ N.z y x w) = 0)) :
    ∃ x : Hy (Cx (State e.θ)), N.Tall x e.θ.high ∧ Ev (∀ w, Life.Blank N.wedge 0 (x w)) ∧
      Ev (N.z • x - Cx.map N.τ.A x = y) := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, hx, bx, ?_⟩
    filter_upwards [nil] with i nil
    simp only [pow_zero, Module.End.one_apply] at nil
    have e : fault N.τ N.z y x = 0 := Cx.ext nil
    rw [fault, sub_eq_zero] at e
    rw [e, sub_sub_cancel]
  | succ n ih =>
    apply ih (x := N.z⁻¹ • (Cx.map N.τ.A x + y))
    · exact cx_smul st_valid (st_valid.evValid.cx.add (tall_A g hx) hy)
        (N.poly.of_bound (by simp only [norm_inv]; ugrow [g.z_ge]))
    · filter_upwards [black_A g hx bx, by'] with i a b w
      exact (a (w * N.z⁻¹)).add (b _)
    · filter_upwards [nil, g.z_ne] with i nil ne w
      have e : fault N.τ N.z y (N.z⁻¹ • (Cx.map N.τ.A x + y)) =
          N.z⁻¹ • Cx.map N.τ.A (fault N.τ N.z y x) := by
        rw [fault, smul_inv_smul₀ ne, add_sub_cancel_right, ← map_sub, ← map_smul,
          fault, sub_sub_eq_add_sub, smul_sub, inv_smul_smul₀ ne]
      rw [e]
      simp only [pow_succ, Module.End.mul_apply] at nil
      exact nil (w * N.z⁻¹)

lemma of_replay {u : ℝ} (hu : |u| ≤ 2) (g : N.Stage) {K : Hy ℝ} (hk : K ≲ 1)
    (h : Ev (Replay N.τ N.z N.wedge (N.rim.cap u) K)) : N.Reimbursement := by
  intro y hy b
  have yy := hy.down (show e.θ.high ≤ wage e.θ by unfold wage Turf.high; rarith)
  obtain ⟨M, m, hm⟩ := hy
  obtain ⟨x, xx⟩ := ev_exists.mp <|
    ((h.and m).and b).mono fun ⟨⟨h, m⟩, b⟩ => h m b
  have hx : N.Tall x e.θ.high := ⟨_, xx.mono And.left, by ugrow [hk, hm]⟩
  have fc : N.Tall (fault N.τ N.z y x) e.θ.high :=
    st_valid.evValid.cx.sub (tall_A g hx)
      (st_valid.evValid.cx.sub (cx_smul st_valid hx (N.poly.of_bound g.z_upper)) yy)
  obtain ⟨_, fc, _⟩ := fc
  obtain ⟨n, _, wipe⟩ := g.wipe_cap hu
  apply repair g yy b hx (xx.mono fun h => h.2.1) n
  filter_upwards [wipe, xx, fc, g.period] with i h xx fc p w
  apply h _ (mem_st_down ⟨_, Gauge.cx_apply fc w⟩ (high_level g).1) ((xx.2.2 w).mono _)
  rw [p, ← zero_add N.P, g.cap_shore]

lemma of_hearth [LawAPI] [Ha.RunAPI] [MoldStencilAPI]
    (g : N.Stage)
    {γ : ℝ} (eg : Ev (N.τ.γ = γ)) {Q : Hy (V 4 → WJ.LC SymIx ℝ)}
    {m : Hy (Machine SymIx)} (h : Fill.Hearth e.θ N.P γ Q N.cap N.wedge m)
    (eq : Ev (EqOn N.real Q (closure N.cap))) : N.Reimbursement := by
  have level : |(-2 : ℝ)| ≤ 2 := by norm_num
  obtain ⟨_, _, w⟩ := g.ward_wedge
  obtain ⟨_, _, d⟩ := g.ward_cap level
  obtain ⟨_, _, f⟩ := g.built.fit
  have sub : closure (N.rim.cap (-2)) ⊆ N.cap :=
    fun y hy => lt_of_le_of_lt ((f.closed_cap level y).mp hy) (by norm_num)
  have small (y) (hy : y ∈ closure (N.rim.cap (-2))) : rad (sp y) < 0.133 :=
    g.radius ▸ g.built.inside _ (((f.closed_cap level y).mp hy).trans (by norm_num))
  obtain ⟨_, _, q⟩ := h.quiet
  obtain ⟨_, k, inv⟩ := h.inverse
  apply of_replay level g k
  filter_upwards [w, d, g.clear, g.ready, q, inv, eg, g.period, eq, h.agrees, g.z_lower]
    with i w d c r q inv eg p e lc z
  rw [← p] at q inv z
  refine replay c r (w.mono (subset_univ _)) (d.toYard.mono (subset_univ _))
    small q (fun y hy =>
      (e (subset_closure (sub hy.1))).trans (lc ⟨sub hy.1, hy.2⟩).symm) inv ?_
  rw [← eg]
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) r.gamma.le) r.pos.le)) z

end

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Plan] [Next.West] [Fill.Data] [Fill.Aux] [CompareAPI]
  [Cusp.Engine] [Tracks] [StateAPI] [MoldAPI] [LifeAPI] [LawAPI] [Ha.RunAPI] [MoldStencilAPI]
  [Fill.API]

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Active.reimbursement
    {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop} (h : Active p z pin)
    (g : (hall p z pin).Stage) :
    (hall p z pin).Reimbursement :=
  of_hearth g (.of_forall rfl) (Fill.warm h.valid p h.six) (h.compare.fill.mono fun e => e.lc)

end Laser.Dual.Theater
end

public section
section
namespace Laser.Dual
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open Theater Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Life Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Cusp.Engine] [Tracks]

/-- Enough to have vouchers, using the permitted controls. -/
class RevenueAPI : Prop where
  defy {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop} {allowed}
    (h : Active p z pin) (g : (hall p z pin).Backstage)
    (v : (hall p z pin).Vouchers allowed) :
    Defy (trial p) z allowed

variable [Plan] [Next.West] [Fill.Data] [Fill.Aux]
  [Cal.SiteCore] [Cal.SiteData] [Branching.Stab.Stage] [Booking]
  [CompareAPI] [Roster] [StageAPI] [StoryAPI] [Port.Control.RenderBaseAPI] [Cal.HeaderFace]
  [Frame.ReadingAPI] [Fill.API] [Aperture.API] [Piano.LockerAPI]
  [MoldAPI] [Cusp.LocatorAPI] [Cusp.EmitAPI] [LawAPI] [RegAPI]
  [Ha.StateAPI] [Ha.PanelAPI]

theorem mkVictory [RevenueAPI] : Victory where
  duel t :=
    let g := t.active.backstage
    RevenueAPI.defy t.active g (Active.vouchers t g)

end Laser.Dual
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.mkVictory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
