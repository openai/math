module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabGenericWavesIncoming
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

open scoped Names

open_stabilization_methods

/-!
# Completing probes: through the focus and around the period

Cd3, Cf, Xp2. Continue the fundamental packets and wrap them,
postponing regularity right at the red ray.

* `port`: a whole fundamental set (diamond and all lanes). This
  avoids checking index choices when reading a packet even in a
  region where it is zero. The packet fields can simply be extended
  by zero outside, with echoes and with corresponding twist in
  variation pairs.
* `Flare` fixes pose, focus plan and aperture margins.
* `Route` equips the plan with label-page apertures, including
  tail boxes in which we can read narrow echoes in comoving coordinates.
* Given a ready incoming row we can complete it, and also complete
  matching variations. At this stage we keep complex fields;
  variation pairs are for ultimately forming a twisted field.
  The estimates include demodulation through the whole window.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "Z" => V 4
variable {e : Cal.Env} {r : Rig e}

namespace Rig

variable (r)

structure Solid : Prop extends r.Firm where
  setup : Packet.Setup e r.laser r.s r.M r.pose r.deploy
  built : r.M.Built r.s.ref
  inside : r.f.BaseCore (r.M.D r.s.view (-1.9) (-1.9))
  red (x : Z) : r.τ.view.coord x = 0 ↔ x ∈ Ray.source r.s.site.shell

def port : Set Z := r.f.wing 16 ∪ r.f.diamond 0 r.f.maxT

abbrev zone := r.M.cap 1.9

abbrev berth := r.D ∩ r.port

lemma vertex : r.C.vertex = r.pose.z := Fleet.center_zero ..

lemma seen_port {w η x} (h : Deployment.Seen r.f w η x) : x ∈ r.port :=
  let ⟨_, on, _⟩ := h; Or.inl (on.wing on.small)

variable {r}

lemma SetUp.solid [Stage] [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI]
    (h : r.SetUp) (hr : ∀ x, r.τ.view.coord x = 0 ↔ x ∈ Ray.source r.s.site.shell) :
    r.Solid :=
  ⟨h.firm, h.setup, h.vocal.built, h.fleet (by norm_num) (by norm_num), hr⟩

namespace Solid

variable (g : r.Solid) {x : Z}
include g

lemma core : r.f.BaseCore r.D := g.fleet

lemma full : r.f.Full (e.θ.S / 10^15) (Ray.source r.s.site.shell) :=
  g.setup.valid.safe.full

lemma zone_field : r.zone ⊆ r.f.field :=
  fun _ hx => (g.built.inside _ ((show _ < _ from hx).le.trans (by norm_num))).trans
    (by change (0.133 : ℝ) < _; norm_num [Rig.f, Deployment.fleet])

lemma zone_open : IsOpen r.zone :=
  isOpen_lt g.built.smooth.continuous continuous_const

lemma lanes (hx : x ∈ r.zone) (hl : x ∈ r.f.lanes) : x ∈ r.D :=
  (g.setup.valid.license.clearance g.built g.setup.small
    (by norm_num) (by norm_num) ⟨subset_closure hl,hx⟩).resolve_right (g.full.away hl)

lemma diamond (hx : x ∈ r.f.diamond 0 r.f.maxT) : r.M.f x < -1.9 :=
  (g.inside.diamond 0 hx).1

lemma not_red (hx : x ∈ r.D) : r.τ.view.coord x ≠ 0 := by
  intro e
  have h := ((r.M.mem_D ..).mp hx).2 (by rw [e,norm_zero]; exact g.built.rad_pos.le)
  simp [Wedge.View.v,Wedge.View.ρ,e,show sp (0 : V 3) = 0 from rfl] at h

lemma berth (hx : x ∈ r.zone) (hp : x ∈ r.port) : x ∈ r.berth :=
  ⟨hp.elim (fun w => g.lanes hx (r.f.wing_lanes _ w)) (fun d => g.core.diamond 0 d), hp⟩

lemma port_open : IsOpen r.port :=
  (g.full.wing_open _).union (g.core.diamond_open _ le_rfl)

lemma berth_open : IsOpen r.berth := g.core.openD.inter g.port_open

lemma port_one (hx : x ∈ r.port) (k : ℤ) (hy : x - r.f.step k ∈ r.port) : k = 0 := by
  rcases hx with w | d <;> rcases hy with w' | d'
  · exact g.core.toGeometry.wing_unique w w'
  · obtain ⟨s,l,on,_⟩ := w
    have e : r.f.Echo 0 (-k) s l (x - r.f.step k) := by
      simpa [sub_eq_add_neg] using on.add (-k)
    exact neg_eq_zero.mp (g.core.own e d').2
  · obtain ⟨_,_,on,_⟩ := w'
    exact (g.core.own (show r.f.Echo _ k _ _ _ from on) d).2
  · exact (g.core.toLocalOK.diamond_unique d' (j := 0) (by simpa using d)).2

lemma tip (x : Z) : r.τ.view.coord x = 0 ↔ x = r.τ.tip.tip (x 0) := by
  constructor
  · intro h
    have eq : (r.s.ref.s (x 0)).X (r.τ.view.coord x) = sp x :=
      (g.built.ok.aligned.good _).ok.X_inv _
    rw [h] at eq
    change x = tx (x 0) ((r.s.ref.s (x 0)).X 0)
    rw [eq,tx_sp]
  · intro h
    conv_lhs => rw [h]
    exact Test.coord_tip g.built _

lemma coord_step (x : Z) (k : ℤ) : r.τ.view.coord (x + r.f.step k) = r.τ.view.coord x := by
  change (r.s.ref.s (x 0 + k * r.s.ref.P)).inv _ = _
  have e := g.built.ok.aligned.periodic.zsmul k (x 0)
  rw [zsmul_eq_mul] at e
  rw [e,sp_add,r.f.sp_step,add_zero]; rfl

lemma step (k : ℤ) : Function.Periodic r.M.f (r.f.step k) := by
  have e := tx_smul r.s.ref.P (0 : V 3) (k : ℝ)
  rw [smul_zero, Int.cast_smul_eq_zsmul] at e
  exact (show r.f.step k = _ from e) ▸ g.built.periodic.zsmul k

lemma zone_sub (hx : x ∈ r.zone) (k : ℤ) : x - r.f.step k ∈ r.zone :=
  lt_of_eq_of_lt ((g.step k).sub_eq x) hx

lemma closure (a : ℝ) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), closure (r.f.tree b) ∩ (r.f.field \ Ray.source r.s.site.shell)
      ⊆ r.f.tree a :=
  g.full.closure_tree_subset ha

end Solid
end Rig

/-- Focus and aperture plan, fixed before seeds. `margin` is a desired
margin of observations from vertex time (also from launch time). `belt`
is a narrowed tree width within the client's request. -/
structure Flare (r : Rig e) where
  margin : ℝ
  belt : ℝ
  width : ℝ
  ε : ℝ
  p : r.C.Plan

namespace Flare

variable (a : Flare r)

structure Valid : Prop where
  solid : r.Solid
  order : 0 < a.ε ∧ a.ε < a.width ∧ a.width < a.belt ∧ a.belt < 1
  strip : a.ε < a.margin
  ball : Metric.ball r.pose.z a.belt ⊆ r.f.diamond 0 r.f.maxT
  wall : closure (r.f.tree a.width) ∩ (r.f.field \ Ray.source r.s.site.shell)
    ⊆ r.f.tree a.belt
  plan : a.p.Valid a.ε
  works : a.p.Works a.ε

lemma choose [Focus.FocusAPI] (g : r.Solid) {b η : ℝ} (hb : 0 < b) (hp : 0 < η) :
    ∃ a : Flare r, a.Valid ∧ a.margin = η ∧ a.belt < b := by
  obtain ⟨v,ball,v0,v1,vb⟩ := (g.core.toGeometry.ball_diamond.and
    ((eventually_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds zero_lt_one).and (eventually_lt_nhds hb)))))).exists
  obtain ⟨u,wall,u0,uv⟩ := ((g.closure _ v0).and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds v0)))).exists

  obtain ⟨ε,hε,h⟩ := exists_between (lt_min (show 0 < u from u0) hp)
  obtain ⟨p,hp,works⟩ := Focus.FocusAPI.plan g.crossing hε
  exact ⟨⟨η,v,u,ε,p⟩, ⟨g,⟨hε,(lt_min_iff.mp h).1,uv,v1⟩,(lt_min_iff.mp h).2,
    ball,wall,hp,works⟩,rfl,vb⟩

abbrev stop := a.p.s + a.p.δ

def seen := Deployment.Seen r.f 1 a.margin

namespace Valid

variable {a} (v : a.Valid) {x : Z}
include v

lemma width_lt : a.width < a.belt := v.order.2.2.1
lemma waist : a.p.width < a.width :=
  (lt_min_iff.mp v.plan.narrow).1.trans v.order.2.1

lemma cover : r.f.skin a.belt ⊆ r.port :=
  union_subset_union (r.f.wing_mono (v.order.2.2.2.le.trans (by norm_num))) v.ball

lemma berth (hx : x ∈ r.zone) (k : ℤ) (h : x - r.f.step k ∈ r.f.skin a.belt) :
    x - r.f.step k ∈ r.berth :=
  v.solid.berth (v.solid.zone_sub hx k) (v.cover h)

lemma off (hx : x ∈ r.f.field) (hv : r.τ.view.coord x ≠ 0) (hn : x ∉ r.f.tree a.belt) :
    (r.f.tree a.width)ᶜ ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds, interior_compl]
  exact fun hc => hn (v.wall ⟨hc, hx, mt (v.solid.red _).mpr hv⟩)

lemma vertex : a.p.s < r.pose.z 0 ∧ r.pose.z 0 < a.p.t := by
  rw [← r.vertex]
  exact ⟨v.plan.s_mem.2, v.plan.t_mem.1⟩

lemma times : a.p.s < a.stop :=
  lt_add_of_pos_right _ (v.plan.agree_pos.trans_le v.plan.agree_le)

lemma split (hx : a.seen x) :
    (∀ d, d < a.margin → x 0 < a.p.s ∧ x ∈ r.gate d) ∨ a.p.t < x 0 := by
  obtain ⟨s,on,w,p,h⟩ := hx
  change _ ≤ _ * (_ - r.pose.z 0) at h
  rw [← r.vertex] at h
  cases s
  · rw [Half.sign,one_mul] at h
    right; linarith only [h,v.plan.t_mem.2,v.strip]
  · rw [Half.sign] at h p
    left; intro d hm
    refine ⟨by linarith only [h,v.plan.s_mem.1,v.strip],
      (Rig.mem_gate v.solid.toFirm on).mpr ⟨w.trans (by norm_num),?_⟩⟩
    change _ < r.f.clock 0 (r.f.phase x)
    linarith only [p,hm]

lemma ends (hx : a.seen x) : x 0 < a.p.s ∨ a.p.t < x 0 :=
  (v.split hx).imp_left (fun h => (h _ v.strip).1)

lemma back (hx : a.seen x) (ht : x 0 < r.pose.z 0) {d} (hd : d < a.margin) :
    x 0 < a.p.s ∧ x ∈ r.gate d :=
  (v.split hx).resolve_right (ht.trans v.vertex.2).not_gt _ hd

end Valid
end Flare

/-! ## Completion interface -/

abbrev Row.bill (m : Row r) : Hy ℝ := K ^ (m.cost + 1)

def pole (b : Bool) : ℂ := if b then -Complex.I else 1

lemma pair_pole {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Bool → E) (b : Bool) :
    Cx.pair (f false) (f true) (pole b) = f b := by
  cases b <;> simp [pole,Cx.pair_apply]

lemma pole_span {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Cx E) (w : ℂ) :
    f w = w.re • f (pole false) - w.im • f (pole true) := Cx.formula _ _

namespace Flare

variable (a : Flare r)

/-- Contained globally in wedge and narrow tree. -/
def support : Set Z := r.D ∩ r.f.tree a.width

/-- Where demodulated symbol estimates apply. Includes both ends and
outside a vertex ball. -/
def Clear (x : Z) := x 0 ≤ a.p.s ∨ a.p.t ≤ x 0 ∨ a.ε < dist x r.pose.z

def Wide (m : Row r) : Prop :=
  ∃ w ≤ a.p.width, m.Ready a.stop w

structure On (seed final R : Hy Wave) (bill : Hy ℝ) : Prop where
  support : Ev (Function.support final ⊆ a.support)
  ticket : Ev (∀ x ∈ r.berth, x 0 ≤ a.p.s → final x = seed x)
  calm {x} (hx : x ∈ r.berth) : Calm x final R
  satin {x} (hx : x ∈ r.berth) (c : a.Clear x) : Satin x r.φ bill final

structure Ray (m : Row r) (f : Hy Wave) : Prop extends a.On m.light f (emit r.C.l f) 1 where
  echo : Ev (∀ k, Function.Periodic f (r.f.step k))
  transfer : a.p.Transfers m.light f

structure Tag (m : Bool → Row r) (z : ℂ) (f : Hy Wave) (df : Hy (Cx Wave)) : Prop where
  on_pole (b) : a.On (m b).dlight (df (pole b))
    (emit r.C.l (df (pole b)) + emit (Test.dl r.τ (m b).dir.song) f) (m b).bill
  twist : Ev (∀ k w x, df w (x + r.f.step k) = df (w * z^k) x)

def Completes : Prop :=
  ∀ m : Row r, a.Wide m →
  ∃ f, a.Ray m f ∧ ∀ dm : Bool → Row r, (∀ b, a.Wide (dm b)) →
    (∀ b [UIdx], (dm b).light = m.light) →
    ∀ z : ℂ, z ≠ 0 → ∃ df, a.Tag dm z f df

/-! ## Wrapping -/

open Classical in
/-- Paste echoes from a family, using index k to read the fundamental field. -/
def wrap (r : Rig e) (f : ℤ → Wave) (x : Z) : Ten ℂ :=
  if h : ∃ k, x - r.f.step k ∈ r.berth then
    f h.choose (x - r.f.step h.choose)
  else 0

section

lemma wrap_nonzero {f : ℤ → Wave} {x} (h : wrap r f x ≠ 0) :
    ∃ k, x - r.f.step k ∈ r.berth ∧ f k (x - r.f.step k) ≠ 0 := by
  unfold wrap at h
  split at h
  next e => exact ⟨_,e.choose_spec,h⟩
  exact (h rfl).elim

lemma wrap_cancel (g : r.Solid) (f : ℤ → Wave) {x k} (hx : x - r.f.step k ∈ r.berth) :
    wrap r f x = f k (x - r.f.step k) := by
  have p : ∃ k, x - r.f.step k ∈ r.berth := ⟨k,hx⟩
  have h := g.port_one hx.2 (p.choose - k) (by
    rw [Fleet.step_sub]
    rw [sub_sub, ← add_sub_assoc, add_sub_cancel_left]
    exact p.choose_spec.2)
  rw [wrap, dite_eq_left p,sub_eq_zero.mp h]

lemma wrap_original (g : r.Solid) (f : ℤ → Wave) {x} (hx : x ∈ r.berth) :
    wrap r f x = f 0 x := by
  rw [wrap_cancel g f (k := 0) (by simpa), Fleet.step_zero, sub_zero]

lemma wrap_add (g : r.Solid) (f : ℤ → Wave) (x k) :
    wrap r f (x + r.f.step k) = wrap r (fun j => f (j + k)) x := by
  by_cases p : ∃ j, x - r.f.step j ∈ r.berth
  · obtain ⟨j,p⟩ := p
    rw [wrap_cancel g _ p, wrap_cancel g _ (k := j+k), Fleet.step_add,
        add_sub_add_right_eq_sub]
    rwa [Fleet.step_add,add_sub_add_right_eq_sub]
  rw [wrap,wrap,dite_eq_right p,dite_eq_right]
  rintro ⟨j,h⟩
  apply p; refine ⟨j-k, ?_⟩
  rwa [Fleet.step_sub, sub_sub_eq_add_sub]

def twistWrap (r : Rig e) (z : ℂ) (f : Cx Wave) : Cx Wave :=
  Cx.ofLinear {
    toFun := fun w => wrap r (fun j => f (w * z^j))
    map_add' := by
      intro u w
      funext x
      rw [Pi.add_apply, wrap, wrap, wrap]
      split
      · rw [add_mul,map_add, Pi.add_apply]
      · rw [add_zero]
    map_smul' := by
      intro c w
      funext x
      rw [Pi.smul_apply, wrap, wrap]
      split
      · rw [smul_mul_assoc,map_smul]; rfl
      · rw [smul_zero]
  }

lemma twist_wrap (z : ℂ) (f : Cx Wave) (w : ℂ) :
    twistWrap r z f w = wrap r (fun j => f (w * z^j)) := rfl

lemma twist_original (g : r.Solid) (z : ℂ) (f : Cx Wave) (w : ℂ) {x} (hx : x ∈ r.berth) :
    twistWrap r z f w x = f w x := by
  rw [twist_wrap]
  simpa using wrap_original g (fun j => f (w * z^j)) hx

lemma twist_add (g : r.Solid) {z : ℂ} (h : z ≠ 0) (f : Cx Wave) (w : ℂ) (x k) :
    twistWrap r z f w (x + r.f.step k) = twistWrap r z f (w * z^k) x := by
  rw [twist_wrap,twist_wrap]
  rw [wrap_add g]
  apply congrArg (fun p => wrap r p x)
  funext j
  rw [add_comm j,zpow_add₀ h, mul_assoc]

lemma wrap_support {a : Flare r} (g : r.Solid) (f : ℤ → Wave)
    (hf : ∀ k, ∀ x ∈ r.berth, f k x ≠ 0 → x ∈ r.f.skin (Flare.width a)) :
    Function.support (wrap r f) ⊆ a.support := by
  intro x hx
  obtain ⟨k,p,h⟩ := wrap_nonzero hx
  exact ⟨sub_add_cancel x _ ▸ g.core.perD p.1 k, k, hf k _ p h⟩

end

/-! ## Focus gluing -/

def splice (u v : Wave) : Wave :=
  fun x => if x 0 ≤ a.p.s then u x else v x

/-- A single component before wrapping. -/
structure Piece (seed final incoming residual : Hy Wave) (bill : Hy ℝ) : Prop where
  west {x} (hx : x ∈ r.berth) (ht : x 0 ≤ a.stop) : Calm x seed incoming ∧ Satin x r.φ bill seed
  west_skin : Ev (Function.support seed ⊆ r.f.skin a.width)
  east : a.p.Out a.ε bill seed final residual

variable {a}

namespace Wide

variable {m : Row r} (g : a.Valid) (w : a.Wide m)
include w

lemma sharp : m.Sharp := let ⟨_,_,h⟩ := w; h.toSharp

variable [RetAPI] [Focus.FadesAPI]

lemma entry : a.p.In 1 m.light m.leak ∧ a.p.In m.bill m.dlight m.dleak :=
  let ⟨_,h,h'⟩ := w; h'.entry _ le_rfl h

include g

lemma piece {f R} (out : a.p.Out a.ε 1 m.light f R) : a.Piece m.light f m.leak R 1 := by
  obtain ⟨_,h,q⟩ := w
  refine ⟨?_, ?_, out⟩
  · intro x hx ht
    have u := g.solid.core.subset (subset_closure hx.1)
    exact ⟨(q.calm u ht).1,(q.satin u ht).1⟩
  · filter_upwards [q.narrow q.narrowSeed] with i H x hn
    obtain ⟨_,on,b⟩ := (H x).resolve_right (hn <| ·.light)
    exact Or.inl (on.wing (b.trans (h.trans_lt g.waist)))

lemma dpiece {f R} (out : a.p.Out a.ε m.bill m.dlight f R) :
    a.Piece m.dlight f m.dleak R m.bill := by
  obtain ⟨_,h,q⟩ := w
  refine ⟨?_, ?_, out⟩
  · intro x hx ht
    have u := g.solid.core.subset (subset_closure hx.1)
    exact ⟨(q.calm u ht).2,(q.satin u ht).2⟩
  · filter_upwards [q.narrow q.narrowSeed] with i H x hn
    obtain ⟨_,on,b⟩ := (H x).resolve_right (hn <| ·.dlight)
    exact Or.inl (on.wing (b.trans (h.trans_lt g.waist)))

end Wide

def Projects (a : Flare r) (u v f : Hy Wave) : Prop :=
  Ev (EqOn f (a.splice u v) r.berth)

namespace Piece

variable {u v S R f : Hy Wave} {b : Hy ℝ} {x : Z}
  (p : a.Piece u v S R b) (g : a.Valid)
include p g

lemma skin : Ev (∀ x ∈ r.berth, a.splice u v x ≠ 0 → x ∈ r.f.skin a.width) := by
  filter_upwards [p.west_skin,p.east.support,p.east.symbol.support] with i h he ho x hx
  rw [splice]
  split
  · exact fun hn => h hn
  next ht =>
    intro hn
    rcases le_total (x 0) a.p.t with ht' | ht'
    · have hv := he x hx.1 ⟨(not_le.mp ht).le,ht'⟩ hn
      rw [r.vertex] at hv
      exact Or.inr (hv.trans_lt g.order.2.1)
    · obtain ⟨_,on,k⟩ := ho x ⟨hx.1,ht'⟩ hn
      exact Or.inl (on.wing (k.trans_lt ((lt_min_iff.mp g.plan.small).1.trans g.order.2.1)))

lemma before (q : a.Projects u v f) (hx : x ∈ r.berth) (ht : x 0 ≤ a.p.s) : Germ x f u := by
  have op := g.solid.berth_open.mem_nhds hx
  have t := (continuous_apply (0 : Fin 4)).continuousAt
    (gt_mem_nhds (ht.trans_lt (lt_add_of_pos_right _ g.plan.agree_pos)))
  refine ⟨_,inter_mem op t,?_⟩
  filter_upwards [q,p.east.agree] with i h agree y hy
  rw [h hy.1,splice]
  split
  · rfl
  next e =>
    exact agree y hy.1.1 (abs_lt.mpr (by
      have : y 0 < _ := hy.2
      constructor <;> linarith only [e,this,g.plan.agree_pos]))

omit p in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Flare.Projects.after
    (q : a.Projects u v f) (hx : x ∈ r.berth) (ht : a.p.s < x 0) : Germ x f v := by
  have op := g.solid.berth_open.mem_nhds hx
  have t := (continuous_apply (0 : Fin 4)).continuousAt (x := x) (lt_mem_nhds ht)
  refine ⟨_,inter_mem op t,?_⟩
  filter_upwards [q] with i h y hy
  rw [h hy.1,splice, ite_eq_right (show _ < _ from hy.2).not_ge]

lemma satin_after (hx : x ∈ r.berth) (ht : a.p.s < x 0) (c : a.Clear x) : Satin x r.φ b v := by
  rcases lt_or_ge (x 0) a.p.t with h | h
  · have hd := (c.resolve_left ht.not_ge).resolve_left h.not_ge
    rw [← r.vertex] at hd
    have d := (continuous_id.dist continuous_const).continuousAt (lt_mem_nhds hd)
    have t := (continuous_apply (0 : Fin 4)).continuousAt (Ioo_mem_nhds ht h)
    refine Satin.zero.congr ⟨_,inter_mem (g.solid.core.openD.mem_nhds hx.1) (inter_mem t d),?_⟩
    filter_upwards [p.east.support] with i s y hy
    by_contra hn
    exact (s y hy.1 ⟨hy.2.1.1.le,hy.2.1.2.le⟩ hn).not_gt hy.2.2
  · exact p.east.symbol.symbol x ⟨hx.1,h⟩

lemma glue (q : a.Projects u v f) {R' : Hy Wave}
    (hs : Ev (Function.support f ⊆ a.support))
    (bef : ∀ x ∈ r.berth, x 0 ≤ a.p.s → Germ x R' S)
    (aft : ∀ x ∈ r.berth, a.p.s < x 0 → Germ x R' R) :
    a.On u f R' b where
  support := hs
  ticket := by
    filter_upwards [q] with i h x hx ht
    rw [h hx,splice,ite_eq_left ht]
  calm {x} hx := by
    rcases le_or_gt (x 0) a.p.s with ht | ht
    · exact (p.west hx (ht.trans g.times.le)).1.congr (p.before g q hx ht) (bef x hx ht)
    · have hm : x ∈ a.p.target := ⟨hx.1,ht.le⟩
      have c : Calm x v R :=
        ⟨p.east.quality.regular _ hm, p.east.fades _ hm, p.east.quality.residual _ hm⟩
      exact c.congr (q.after g hx ht) (aft x hx ht)
  satin {x} hx c := by
    rcases le_or_gt (x 0) a.p.s with ht | ht
    · exact (p.west hx (ht.trans g.times.le)).2.congr (p.before g q hx ht)
    · exact (p.satin_after g hx ht c).congr (q.after g hx ht)

end Piece

namespace Valid

variable (g : a.Valid)
include g

lemma shoot {m : Row r} {v : Hy Wave} (p : a.Piece m.light v m.leak (emit r.C.l v) 1)
    (tr : a.p.Transfers m.light v) :
    ∃ f, a.Projects m.light v f ∧ a.Ray m f := by
  let f : Hy Wave := wrap r (fun _ => a.splice m.light v)
  have q : a.Projects m.light v f :=
    .of_forall (fun hx => wrap_original g.solid (fun _ => a.splice m.light v) hx)
  refine ⟨f, q, ⟨p.glue g q ?_ (fun _ hx ht => (p.before g q hx ht).waves _)
    (fun _ hx ht => (q.after g hx ht).waves _), ?_, ?_⟩⟩
  · filter_upwards [p.skin g] with i H using wrap_support g.solid _ (fun _ => H)
  · exact .of_forall fun _ _ => wrap_add g.solid ..
  · intro t pass hm k lim
    refine (tr t pass hm k lim).congr ?_
    have hx : r.C.center t ∈ r.berth := ⟨hm.1,.inl (pass.on.wing pass.small)⟩
    have ht := (g.vertex.1.trans g.vertex.2).trans_le hm.2
    filter_upwards [q] with i h
    rw [Focus.demod, Focus.demod,h hx,splice,ite_eq_right ht.not_ge]

lemma wrap_tag {m : Bool → Row r} {z : ℂ} (hz : z ≠ 0)
    {u v f : Hy Wave}
    (pre : ∀ x ∈ r.berth, x 0 ≤ a.p.s → Germ x f u)
    (post : ∀ x ∈ r.berth, a.p.s < x 0 → Germ x f v)
    (eq : ∀ b [UIdx], (m b).light = u)
    (dv : Bool → Hy Wave)
    (dp : ∀ b, a.Piece (m b).dlight (dv b) (m b).dleak
      (emit r.C.l (dv b) + emit (Test.dl r.τ (m b).dir.song) v) (m b).bill) :
    ∃ df, a.Tag m z f df := by
  let V (b) : Hy Wave := a.splice (m b).dlight (dv b)
  let df : Hy (Cx Wave) := twistWrap r z (Cx.pair (V false) (V true))
  refine ⟨df, ?_, .of_forall (fun _ _ _ => twist_add g.solid hz ..)⟩
  intro b
  have q : a.Projects (m b).dlight (dv b) (df (pole b)) := by
    unfold df
    refine .of_forall (fun hx => ?_)
    dsimp only
    rw [twist_original g.solid _ _ _ hx, pair_pole (fun b => V b)]
  refine (dp b).glue g q ?_ ?_ ?_

  · filter_upwards [(dp false).skin g,(dp true).skin g] with i h h'
    unfold df
    rw [twist_wrap]
    refine wrap_support g.solid _ (fun k x hx hn => ?_)
    by_contra hs
    have e : V false x = 0 := by_contra fun ne => hs (h x hx ne)
    have e' : V true x = 0 := by_contra fun ne => hs (h' x hx ne)
    apply hn; simp [Cx.pair_apply,e,e']
  · intro x hx ht
    unfold Row.dleak
    simp only [@eq b]
    exact (((dp b).before g q hx ht).waves _).add ((pre x hx ht).waves _)
  · intro x hx ht
    exact ((q.after g hx ht).waves _).add ((post x hx ht).waves _)

lemma completes [RetAPI] [Focus.FadesAPI] : a.Completes := by
  intro m h
  obtain ⟨v,o,t,L⟩ := g.works m.light h.entry.1
  have p := h.piece g o
  obtain ⟨f,q,hf⟩ := g.shoot p t
  refine ⟨f,hf,?_⟩
  intro dm w eq z hz
  have H b := L ((dm b).cost+1) (by omega) _
    (fun _ hx => ((w b).sharp.tune.dl hx).contDiffWithinAt)
    (dm b).dlight (by simp only [← @eq b]; exact (w b).entry.2)
  choose dv out using H
  exact g.wrap_tag hz (fun _ => p.before g q) (fun _ => q.after g)
    eq dv (fun b => (w b).dpiece g (out b))

end Valid

/-! ## Through a window -/

namespace Valid

variable (g : a.Valid) {b : ℝ} {x : Z}
include g

lemma footprint (hb : a.belt ≤ b) {f : Wave} (hf : Function.support f ⊆ a.support) :
    Footprint r.s r.M (r.f.tree b) f := by
  intro x hx n h
  have hfld := g.solid.zone_field (a := x) (lt_trans hx (by norm_num : (1:ℝ) < 1.9))
  have hc : r.τ.view.coord x ≠ 0 := mt (g.solid.red _).mp n
  filter_upwards [g.off hfld hc (fun k => h (r.f.tree_mono hb k))] with y hy
  exact not_ne_iff.mp (fun hn => hy (hf hn).2)

lemma demod {f : Hy Wave} {A : Hy ℝ}
    (satin : ∀ y ∈ r.berth, a.Clear y → Satin y r.φ A f)
    (hx : x ∈ r.zone) (hs : a.seen x) : Demod r.φ f A x := by
  have p := g.solid.berth_open.mem_nhds (g.solid.berth hx (r.seen_port hs))
  have c : ∀ᶠ y in 𝓝 x, a.Clear y := by
    rcases g.ends hs with h | h
    · filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt
        (x := x) (gt_mem_nhds h)] with y hy using .inl (le_of_lt hy)
    · filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt
        (x := x) (lt_mem_nhds h)] with y hy using .inr (.inl (le_of_lt hy))
  obtain ⟨_, k, wk, K⟩ := LocallyCompactSpace.local_compact_nhds x _ (inter_mem p c)
  refine ⟨_, k, fun y hy => ?_⟩
  obtain ⟨x,hx,j⟩ := K.exists_near hy
  exact satin _ (wk hx).1 (wk hx).2 y j

end Valid

variable {b : ℝ} {U : Set Z}

lemma Rig_step_one (r : Rig e) : r.f.step 1 = tx r.s.P 0 := by
  rw [Fleet.step,Int.cast_one, one_mul]; rfl

lemma Ray.base {m : Row r} {f} (p : a.Ray m f) (g : a.Valid) (hb : a.belt ≤ b)
    (hx : U ⊆ r.zone) (hs : ∀ x ∈ U, a.seen x) :
    Solo.Base r.s r.M b r.pose r.deploy U f where
  echo := p.echo.mono (by intro i h; rw [← Rig_step_one]; exact h _)
  support := p.support.mono (g.footprint hb)
  demod _ h := g.demod (fun _ => p.satin) (hx h) (hs _ h)

namespace Tag

variable {m : Bool → Row r} {f df z} (p : a.Tag m z f df)
include p

lemma support : Ev (∀ w, Function.support (df w) ⊆ a.support) := by
  filter_upwards [(p.on_pole false).support,(p.on_pole true).support]
    with i h d w x hx
  by_contra hn
  apply hx
  have e : df (pole false) x = 0 := by_contra fun k => hn (h k)
  have e' : df (pole true) x = 0 := by_contra fun k => hn (d k)
  rw [pole_span _ w]
  simp [e,e']

lemma satin (w : ℂ) {n} (hn : ∀ j, (m j).cost = n) (x) (hx : x ∈ r.berth)
    (h : a.Clear x) : Satin x r.φ (K ^ (n+1)) (df w) := by
  intro y hy
  have S (j) := (p.on_pole j).satin hx h y hy
  simp only [Row.bill,hn] at S
  have q := ((AllJetAt.const (.const ‖w.re‖)).smul (S false)).sub
    ((AllJetAt.const (.const ‖w.im‖)).smul (S true))
  simp only [one_mul] at q
  refine q.congr (.of_forall (.of_forall fun z => ?_))
  dsimp only
  rw [pole_span _ w, Focus.demod, Pi.sub_apply, smul_sub,Pi.smul_apply,Pi.smul_apply]
  congr 1 <;> exact smul_comm _ _ _

lemma tag (g : a.Valid) (v : Voice) (hz : v.z = z) (hb : a.belt ≤ b)
    {n} (hn : ∀ j, (m j).cost = n) (hx : U ⊆ r.zone) (hs : ∀ x ∈ U, a.seen x) :
    Solo.Tag r.s r.M b r.pose r.deploy v n U df where
  twist := by
    filter_upwards [p.twist] with i h x w
    simpa only [hz,Rig_step_one,zpow_one] using h 1 w x
  support := by
    filter_upwards [p.support] with i h w using g.footprint hb (h w)
  demod w _ h := g.demod (p.satin w hn) (hx h) (hs _ h)

end Tag

end Flare

namespace Rig.Solid

variable (g : r.Solid)

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Budget}
  {n : Hy ℕ} {A : Hy ℝ} {f : Hy (Z → F)} {x : Hy Z}

lemma jet_of_period (d : Hy Z) (hp : Ev (Function.Periodic f d))
    (h : JetAt B n A f (x - d)) : JetAt B n A f x := by
  simp only [sub_eq_neg_add] at h
  refine (JetAt.comp_add_left (-d) h).congr ?_
  filter_upwards [hp] with i e
  exact .of_forall (fun z => by dsimp only; rw [← sub_eq_neg_add,e.sub_eq])

lemma all_of_period (d : Hy Z) (hp : Ev (Function.Periodic f d))
    (h : AllJetAt B A f (x - d)) : AllJetAt B A f x :=
  fun _ => jet_of_period d hp (h _)

end

include g

lemma period_shift (x : Hy Z) : ∃ k : Hy ℤ, (x - r.f.step k) 0 ≲ 1 := by
  have hm : Ev (∃ k, (x - r.f.step k) 0 ∈ Ico 0 r.f.P) := by
    refine .of_forall ?_
    intro
    simpa [Fleet.step] using (existsUnique_sub_zsmul_mem_Ico g.core.P_pos (x 0) 0).exists
  obtain ⟨k,h⟩ := ev_exists.mp hm
  refine ⟨k,bound_one_iff.mpr ⟨r.f.P,?_⟩⟩
  filter_upwards [h] with i h
  rw [abs_of_nonneg h.1]; exact h.2.le

lemma std (x : Hy Z) (hx : Ev (r.M.f x ≤ 2)) (ht : x 0 ≲ 1) :
    ∃ y, Near (𝓝 y) x := by
  obtain ⟨C,h⟩ := bound_one_iff.mp ht
  refine exists_near_of_norm_le (C := max C r.s.ref.R) ?_
  filter_upwards [hx,h] with i hx h
  rw [← tx_sp x,norm_tx]
  exact max_le_max h ((norm_le_rad _).trans (g.built.inside x hx).le)

end Rig.Solid

namespace Rig

def jacket (r : Rig e) : Z → ℝ := r.pose.f ∘ r.deploy.j.φ

lemma Solid.jacket (g : r.Solid) (k : ℤ) : Function.Periodic r.jacket (r.f.step k) := by
  have h := (g.setup.valid.safe.jacket.per_φ.comp r.pose.f).zsmul k
  have e := tx_smul r.f.P (0 : V 3) (k : ℝ)
  rw [smul_zero, Int.cast_smul_eq_zsmul] at e
  rw [Fleet.step,e]; exact h

end Rig

/-! ## Exit through the stripe -/

namespace Flare

variable {a : Flare r}

namespace Valid

variable (g : a.Valid) {x : Z}
include g

lemma wears (hx : -1.9 ≤ r.M.f x) (hs : x ∈ r.f.tree a.belt) :
    r.deploy.j.ρ x ≤ a.belt ∧ r.jacket x = r.φ x := by
  obtain ⟨k,w|d⟩ := hs
  · obtain ⟨s,l,on,h⟩ := w
    have he : r.f.Echo 0 k s l x := on
    rw [← g.solid.core.toGeometry.echo_label he] at h
    obtain ⟨e,e'⟩ := g.solid.setup.valid.safe.jacket.toWears.low he.lanes
      ((h.trans g.order.2.2.2).le.trans (by norm_num))
    exact ⟨e.trans_le h.le,congrArg r.pose.f e'⟩
  · have b := g.solid.diamond (g.ball d)
    rw [(g.solid.step k).sub_eq] at b
    exact (b.not_ge hx).elim

lemma clear (hx : -1.9 ≤ r.M.f x) : a.Clear x := by
  right; right
  by_contra! hn
  exact (g.solid.diamond (g.ball (hn.trans_lt (g.order.2.1.trans g.width_lt)))).not_ge hx

end Valid

namespace Ray

variable {m : Row r} {f} (p : a.Ray m f)
include p

variable (g : a.Valid)
include g

lemma period : Ev (∀ k, Function.Periodic (Focus.demod r.jacket f) (r.f.step k)) := by
  filter_upwards [p.echo] with i h k x
  rw [Focus.demod,Focus.demod,h,g.solid.jacket]

lemma halo {x} (hx : r.M.f x ∈ Ioo (-1.9) 1.9) :
    Satin x r.jacket 1 f := by
  by_cases hs : x ∈ r.f.tree a.belt
  · obtain ⟨k,d⟩ := hs
    have hm := g.berth hx.2 k d
    have hd := (g.solid.step k).sub_eq x ▸ hx.1
    have op := g.solid.built.smooth.continuous.continuousAt
      (x := x - r.f.step k) (lt_mem_nhds hd)
    intro y hy
    have ht := hy.sub (.const (r.f.step k))
    refine Rig.Solid.all_of_period (r.f.step k) ?_
      ((p.satin hm (g.clear hd.le) _ ht).congr ?_)
    · exact (p.period g).mono (fun h => h _)
    · filter_upwards [ht.mem (eventually_mem_nhds_iff.mpr op),p.support] with i h s
      filter_upwards [h] with z hz
      by_cases e : f z = 0
      · simp [Focus.demod,e]
      · rw [Focus.demod,Focus.demod,
          (g.wears (le_of_lt hz) (r.f.tree_mono g.width_lt.le (s e).2)).2]
  · have hn : r.τ.view.coord x ≠ 0 := by
      intro h
      rw [(g.solid.tip _).mp h] at hx
      exact (Test.tip_inside g.solid.built _).not_ge
        ((by norm_num : (-2:ℝ) ≤ -1.9).trans hx.1.le)
    refine Satin.zero.congr ⟨_,g.off (g.solid.zone_field hx.2) hn hs,?_⟩
    filter_upwards [p.support] with i s y hy
    exact not_ne_iff.mp (fun hn => hy (s hn).2)

lemma exit_jet (x : Hy Z) (hx : Ev (x ∈ Packet.stripe r.M)) :
    AllJetAt .base 1 (Focus.demod r.jacket f) x := by
  obtain ⟨k,h⟩ := g.solid.period_shift x
  have lev : Ev (r.M.f (x - r.f.step k) ∈ Icc (-1) 0) := by
    filter_upwards [hx] with i hx
    rw [(g.solid.step k).sub_eq]
    exact ⟨hx.1.le,hx.2.le⟩
  obtain ⟨y,hy⟩ := g.solid.std _ (lev.mono fun h => h.2.trans (by norm_num)) h
  have hx := hy.closed (isClosed_Icc.preimage g.solid.built.smooth.continuous) lev
  exact Rig.Solid.all_of_period (r.f.step k) ((p.period g).mono fun h => h _)
    (p.halo g ⟨lt_of_lt_of_le (by norm_num) hx.1,hx.2.trans_lt (by norm_num)⟩ _ hy)

lemma exit {w : Hy Field} (hw : Ev (w.uncurry = CVec.reV ∘ f))
    {b : ℝ} (hb : a.belt ≤ b) : Packet.Exit r.s r.M r.pose r.deploy b w := by
  refine ⟨_, ?_, p.exit_jet g, ?_⟩
  · filter_upwards [p.period g] with i h
    rw [← Rig_step_one]
    exact h _
  · filter_upwards [p.support,hw] with i s e x hx
    constructor
    · intro h
      have hz : f x = 0 := by_contra fun hn => h.not_ge
        ((g.wears ((by norm_num : (-1.9 : ℝ) < -1).trans hx.1).le
          (r.f.tree_mono g.width_lt.le (s hn).2)).1.trans hb)
      simp [Focus.demod,hz]
    · rw [e]
      have q := congrFun (Focus.modulate_demod r.jacket f) x
      rw [Focus.modulate,Focus.tone,Complex.ofReal_mul,mul_comm _ Complex.I,← mul_assoc] at q
      exact congrArg CVec.reV q.symm

end Ray
end Flare

/-! ## Page apertures -/

local notation "Y" => V 3

namespace Rig

variable (r)

abbrev page := r.f.page r.τ 0
abbrev σ := r.f.σ r.τ 0
abbrev leaf := r.f.ofPage r.τ 0
abbrev ink := r.deploy.ink r.s r.pose

abbrev center := r.σ 0

namespace Solid

variable {r} (g : r.Solid) {z : Y}
include g

lemma center_eq : r.center = Deployment.address r.s r.pose :=
  g.setup.valid.σ

lemma tail : r.f.Tail r.τ r.deploy.cost := g.setup.valid.tail

lemma paged : r.f.Paged r.τ 0 r.deploy.cost := g.tail.paged 0
lemma tag : 0 ∈ r.f.tags := Fleet.tags_of g.core.zero_label

lemma center : r.center ∈ r.page := Fleet.σ_page g.tag
lemma leaf_center : r.leaf r.center = 0 := g.paged.ofPage_σ g.tag

lemma ink_σ {l} (hl : l ∈ r.f.tags) : r.ink (r.σ l) = r.pose.f l.1 :=
  congrArg (fun l : Label => r.pose.f l.1) (g.paged.ofPage_σ hl)

lemma ink_cd (hz : z ∈ r.page) : ContDiffAt ℝ ∞ r.ink z :=
  g.setup.valid.pose.cd.contDiffAt.comp z (g.paged.ofPage_cd hz).fst

lemma size_leaf : ContinuousAt (r.f.size ∘ r.leaf) r.center :=
  (r.f.cd_size (m := ∞)).continuous.continuousAt.comp
    (g.paged.ofPage_cd g.center).continuousAt

lemma ink_pos (hz : z ∈ r.page) : 0 < pd 0 r.ink z := by
  let l := r.leaf z
  have h : |l.1| ≤ 5 * r.f.width := by
    have p := g.core.width_pos
    have e := (div_lt_iff₀ (pow_pos p 2)).mp (show r.f.size l < 17 from (Fleet.ofPage_spec hz).1)
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    linarith [sq_nonneg (rad l.2), sq_nonneg r.f.width]
  have hd := (g.paged.ofPage_cd hz).differentiableAt (by decide)
  have d := (g.setup.valid.pose.cd.differentiable (by decide) l.1).hasDerivAt
  have j := d.comp_hasFDerivAt z hd.hasFDerivAt.fst
  rw [pd, show fderiv ℝ r.ink z = _ from j.fderiv]
  exact mul_pos (g.setup.valid.pitch _ h) (g.paged.vertical hz)

lemma narrow {w : ℝ} (hw : 0 < w) :
    ∀ᶠ z in 𝓝 r.center, z ∈ r.page ∧ r.f.size (r.leaf z) < w :=
  (g.paged.isOpen.eventually_mem g.center).and (g.size_leaf.eventually_lt continuousAt_const
    (by simpa only [Function.comp_apply,g.leaf_center,Fleet.size_zero]))

end Solid
end Rig

structure Route (r : Rig e) extends Flare r where
  gap : ℝ
  radius : ℝ
  small : ℝ

namespace Route

open Metric

variable (a : Route r)

/-- Closed box in comoving space, whose interior will be used for
boosting estimates towards the red ray. -/
abbrev box := closedBall r.center a.radius

/-- Allowable support box for pulses. -/
abbrev boxlet := closedBall r.center a.small

structure Valid : Prop extends a.toFlare.Valid where
  gap : 0 < a.gap ∧ a.gap < a.margin
  early {l} : r.f.size l ≤ a.p.width → a.stop + a.gap < r.f.clock 0 l.1
  radius_pos : 0 < a.radius
  box {z} : z ∈ a.box → z ∈ r.page ∧ r.f.size (r.leaf z) < 1
  belt {l} : r.f.size l ≤ a.belt → dist (r.σ l) r.center < a.radius / 4
  small_pos : 0 < a.small
  boxlet {z} : z ∈ a.boxlet → z ∈ r.page ∧ r.f.size (r.leaf z) < a.p.width

lemma choose [Focus.FocusAPI] (g : r.Solid) {b η : ℝ} (hb : 0 < b) (hp : 0 < η) :
    ∃ a : Route r, a.Valid ∧ a.margin = η ∧ a.belt < b := by
  obtain ⟨R,hR,H⟩ := nhds_basis_closedBall.mem_iff.mp (g.narrow zero_lt_one)
  have P : ∀ᶠ l in 𝓝 (0 : Label), r.σ l ∈ ball r.center (R/4) :=
    (g.paged.σ_cd g.tag).continuousAt (ball_mem_nhds _ (by positivity))
  obtain ⟨c,hc,c0⟩ := ((g.core.toLocalOK.small_size P).and eventually_mem_nhdsWithin).exists
  obtain ⟨v,hv,e,d⟩ := Flare.choose g (lt_min hb (show 0 < c from c0)) hp

  have w := hv.plan.width_pos
  obtain ⟨s,hs,S⟩ := nhds_basis_closedBall.mem_iff.mp (g.narrow w)
  have m := (lt_min_iff.mp hv.plan.narrow).2
  obtain ⟨l,hl,hn⟩ := (r.f.compact_labels g.core.width_pos v.p.width).exists_isMinOn
    ⟨0,(Fleet.size_zero r.f).le.trans w.le⟩
    (f := fun l => r.f.clock 0 l.1)
    (fun l (h : _ ≤ _) => ((g.core.clock_cd _ _
      (g.core.toLocalOK.label_time (h.trans_lt m))).continuousAt.comp
        continuous_fst.continuousAt).continuousWithinAt)
  have t : v.stop < r.f.clock 0 l.1 :=
    (hv.plan.gap (le_trans hl (le_max_left ..))).1
  obtain ⟨δ,hδ,a⟩ := exists_between (lt_min (show 0 < v.margin by rwa [e]) (sub_pos.mpr t))
  rw [lt_min_iff,lt_sub_iff_add_lt'] at a
  exact ⟨⟨v,δ,R,s⟩,⟨hv,⟨hδ,a.1⟩,fun h => a.2.trans_le (hn h),
    hR, fun h => H h,fun h => hc _ (h.trans (lt_min_iff.mp d).2.le),
    hs,fun h => S h⟩, e, (lt_min_iff.mp d).1⟩

end Route

/-! ## Tail box -/

namespace Rig

variable (r)
abbrev d := r.τ.rates.d 0
abbrev Trip := r.f.Trip r.τ 0
abbrev B := r.f.B r.τ

variable {r}
lemma loc {x y z : Hy Z} (t : r.Trip y x z) :
    Near (𝓝 0) (dist (sp z) (r.σ (Label.unpack y))) := by
  have b := t.err_A.val
  have h : dist (sp z) (r.σ (Label.unpack y)) ≲[Budget.base]
      r.d (y 0) ^ (0.4 * e.θ.α) := by
    refine .trans (.of_le (.of_forall dist_nonneg) ?_) b
    filter_upwards [t.A_eq] with i he
    rw [Pi.sub_apply, he, Fleet.A₀, dist_eq_norm]
    simpa only [sp_sub,sp_tx] using norm_sp_le (z - tx (y 0) (r.σ (Label.unpack y)))
  have pos : 0 < 0.4 * e.θ.α := by unfold Turf.α; positivity
  refine near_zero_iff.mpr ((Budget.bound_base.mp h).trans_strict ?_)
  apply near_zero_iff.mp
  have k := (near_zero_iff.mpr t.tiny).tendsto.rpow_const
    (p := 0.4 * e.θ.α) (.inr pos.le)
  rwa [Real.zero_rpow pos.ne'] at k

namespace Solid

variable (g : r.Solid)
include g

lemma rates : r.τ.rates.Valid e.θ.a := g.built.ok.aligned.valid

lemma tiny_iff {t : Hy ℝ} : r.d t ≺ 1 ↔ Near atBot t := by
  have eq (w) : r.d w = Real.exp (w * r.τ.rates.κ) := by simp [Rig.d, Frame.Rates.d_eq]
  simp only [eq]
  constructor
  · intro h
    apply tendsto_atBot.2
    intro b
    have H := (near_zero_iff.mpr h).mem (gt_mem_nhds (Real.exp_pos (b*r.τ.rates.κ)))
    exact H.mono fun h => ((mul_lt_mul_iff_left₀ g.rates.κ_pos).mp
      (Real.exp_lt_exp.mp h)).le
  · intro h
    refine near_zero_iff.mp (Real.tendsto_exp_atBot.comp ?_)
    exact Tendsto.atBot_mul_const g.rates.κ_pos h

lemma leaf {x y z : Hy Z} {z₀} (t : r.Trip y x z)
    (hz : z₀ ∈ r.page) (hs : Near (𝓝 z₀) (sp z)) :
    Near (𝓝 (r.leaf z₀)) (Label.unpack y) :=
  ((hs.trans_dist (Rig.loc t)).map_nhds (g.paged.ofPage_cd hz).continuousAt).congr
    (t.labels.mono fun h => g.paged.ofPage_σ (Fleet.tags_of h))

lemma coord_sub (x : Z) (k : ℤ) : r.τ.view.coord (x - r.f.step k) = r.τ.view.coord x := by
  rw [sub_eq_add_neg,← Fleet.step_neg,g.coord_step]

lemma off_vertex {x : Hy Z} (h : ‖r.τ.view.coord x‖ ≺ 1) :
    Ev (x ∉ r.f.diamond 0 r.f.maxT) := by
  filter_upwards [(near_zero_iff.mpr h).mem (gt_mem_nhds g.setup.valid.positive)]
    with i he hx
  exact (g.setup.valid.halo.collision
    (subset_closure (Fleet.mem_collision hx))).not_gt he

end Solid
end Rig

namespace Route

/-- Boosting box (closed). -/
structure Far (a : Route r) (z : Hy Z) : Prop where
  time : Near atBot (z 0)
  box : Ev (sp z ∈ a.box)

namespace Valid

variable {a : Route r} (g : a.Valid) {z : Hy Z}
include g

lemma read (h : a.Far z) : r.Trip (r.B z) (rewind r.τ z) z :=
  g.solid.tail.read (h.box.mono fun hz => (g.box hz).1)
    (h.box.mono fun hz => ((g.box hz).2.trans (by norm_num)).le)
    (g.solid.tiny_iff.mpr h.time)

lemma page_limit (h : a.Far z) :
    ∃ z₀ ∈ a.box, z₀ ∈ r.page ∧ Near (𝓝 z₀) (sp z) ∧
      Near (𝓝 (r.leaf z₀)) (Label.unpack (r.B z)) := by
  obtain ⟨_,hx,hy⟩ := (isCompact_closedBall ..).exists_near h.box
  exact ⟨_,hx,(g.box hx).1,hy,g.solid.leaf (g.read h) (g.box hx).1 hy⟩

lemma launch (h : a.Far z) :
    Ev (rewind r.τ z ∈ r.berth ∧ rewind r.τ z ∈ r.gate a.gap ∧
      rewind r.τ z 0 < a.p.s) := by
  obtain ⟨z₀,hz,_,_,l⟩ := g.page_limit h
  have b := (g.box hz).2
  have cs := (r.f.cd_size (m := ∞)).continuous
  have hl : r.leaf z₀ ∈ r.f.labels := b.trans (by norm_num)
  have nc := (l.map_nhds continuous_fst.continuousAt).map_nhds
    (g.solid.core.clock_cd 0 _ (g.solid.core.toLocalOK.label_time hl)).continuousAt
  let c := r.f.clock 0 (r.leaf z₀).1
  filter_upwards [(g.read h).on_,(l.map_nhds cs.continuousAt).mem (gt_mem_nhds b),
    h.time.ev (eventually_lt_atBot a.p.s),
    h.time.ev (eventually_lt_atBot (c - 1 - a.gap)),
    nc.mem (lt_mem_nhds (show c - 1 < c by linarith))] with i on hw t d k
  refine ⟨⟨g.solid.core.back on,.inl (on.wing on.small)⟩,?_,t⟩
  exact (Rig.mem_gate g.solid.toFirm on).mpr
    ⟨lt_trans hw (by norm_num),((lt_sub_iff_add_lt).mp d).trans k⟩

lemma tiny (h : a.Far z) : ‖r.τ.view.coord (rewind r.τ z)‖ ≺ 1 :=
  (g.solid.tail.tiny_iff (g.read h).on_).mpr (g.solid.tiny_iff.mpr h.time)

lemma capture_fund {x : Hy Z} (h : ‖r.τ.view.coord x‖ ≺ 1)
    (hx : Ev (x ∈ r.f.skin a.belt)) :
    r.Trip (r.f.inv x) x (unwind r.τ x) ∧ Near atBot (x 0) ∧
      Ev (dist (sp (unwind r.τ x)) r.center < a.radius / 2) := by
  have q : Ev ((∃ s, r.f.On 0 s (r.f.label x) x) ∧ r.f.size (r.f.label x) < a.belt) := by
    filter_upwards [hx,g.solid.off_vertex h] with i hx hf
    exact g.solid.core.toGeometry.on_wing (hx.resolve_right (fun d => hf (g.ball d)))
  obtain ⟨_,on⟩ := ev_exists.mp q.left
  have t := (g.solid.tail.tiny_iff on).mp h
  have k := (g.solid.tail.back on t).2
  refine ⟨k,g.solid.tiny_iff.mp t,?_⟩
  filter_upwards [(Rig.loc k).mem (gt_mem_nhds (div_pos g.radius_pos (by norm_num : (0:ℝ)<4))),
    q.right] with i hi hw
  rw [Fleet.inv,Label.unpack_pack] at hi
  exact lt_of_le_of_lt (dist_triangle ..) ((add_lt_add hi (g.belt hw.le)).trans_le (by linarith))

lemma capture {x : Hy Z} (h : ‖r.τ.view.coord x‖ ≺ 1)
    (hx : Ev (x ∈ r.f.tree a.belt)) :
    ∃ (z : Hy Z) (k : Hy ℤ), a.Far z ∧ Ev (x = rewind r.τ z + r.f.step k) := by
  obtain ⟨k,hk⟩ := ev_exists.mp hx
  have m : ‖r.τ.view.coord (x - r.f.step k)‖ ≺ 1 := by
    simp only [g.solid.coord_sub]; exact h

  obtain ⟨p,t,d⟩ := g.capture_fund m hk
  refine ⟨unwind r.τ (x - r.f.step k), k, ⟨t,d.mono
    (fun hd => hd.le.trans (half_lt_self g.radius_pos).le)⟩, ?_⟩
  filter_upwards [p.rewind] with i e
  rw [e,sub_add_cancel]

lemma edge (h : a.Far z) (he : Ev (a.radius / 2 ≤ dist (sp z) r.center)) :
    Ev (rewind r.τ z ∉ r.f.tree a.belt) := by
  rw [ev_not]
  intro hn
  have hx : Ev (rewind r.τ z ∈ r.f.skin a.belt) := by
    filter_upwards [hn,g.launch h] with i hi hh
    obtain ⟨k,hk⟩ := hi
    have e := g.solid.port_one hh.1.2 k (g.toValid.cover hk)
    rwa [e,Fleet.step_zero,sub_zero] at hk
  have hit := g.capture_fund (g.tiny h) hx
  have : Ev False := by
    filter_upwards [hit.2.2,he,(g.read h).unwind] with i d e hz
    rw [hz] at d
    exact d.not_ge e
  exact ev_const.mp this

lemma boxlet_box : a.boxlet ⊆ a.box := by
  intro z hz
  obtain ⟨hu,b⟩ := g.boxlet hz
  have h := g.belt
    ((b.trans g.toValid.waist).trans g.toValid.width_lt).le
  rw [show r.σ (r.leaf z) = z from (Fleet.ofPage_spec hu).2] at h
  exact h.le.trans (by linarith [g.radius_pos])

lemma boxlet_read (ht : Near atBot (z 0)) (hz : Ev (sp z ∈ a.boxlet)) :
    Ev (rewind r.τ z ∈ r.f.skin a.width) := by
  have h : a.Far z := ⟨ht,hz.mono fun h => g.boxlet_box h⟩
  obtain ⟨z₀,_,_,hx,l⟩ := g.page_limit h
  have b := (g.boxlet (hx.closed Metric.isClosed_closedBall hz)).2.trans g.toValid.waist

  filter_upwards [(g.read h).on_, (l.map_nhds
    ((r.f.cd_size (m := ∞)).continuous.continuousAt)).mem (gt_mem_nhds b)]
    with i on hw using Or.inl (on.wing hw)

end Valid
end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
