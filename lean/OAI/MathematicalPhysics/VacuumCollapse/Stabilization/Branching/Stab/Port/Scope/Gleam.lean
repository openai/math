module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Umbra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

open scoped Names

open_stabilization_methods

/-!
# A primitive producing low receive

The compact Hamiltonian arc gives an auxiliary integral, `total`,
depending regularly with low estimates on both deformation parameters
and an extra parameter. Differentiating in the latter gives on genuine
data exactly the incoming readout; thus giving not just its low stability
but also access for packet estimates via derivative interpolation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped _root_.ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

/-! ## Matching the corner formula -/

namespace Film

variable (f : Film θ) (p : Param)

def law (t a : ℝ) :=
  Frame.field (f.g p + a • f.k p) f.rates t (f.s p t + a • f.w p t)

def var (t : ℝ) (l : Phase) (a : ℝ) :=
  comovingHam (f.g p + a • f.k p) f.rates t (f.s p t + a • f.w p t) (f.law p t a) l

lemma price_deriv (d t : ℝ) (l : Phase) :
    deriv (fun a => f.price d d (t,(p,a),l)) 0 = deriv (f.var p t l) 0 := by
  change deriv (fun a => Real.exp (-d*t) * f.var p t l (Real.exp (d*t)*a)) 0 = _
  rw [deriv_const_mul_field,deriv_comp_mul_left]
  simp [← mul_assoc,← Real.exp_add,neg_mul]

lemma symm_k (x) : (f.k p x).IsSymm := by
  rw [k,drift, Reduced.fderiv_decode]
  exact (isSymm_mat _).smul _

end Film

-- Factory locality (as in Twist)

lemma tape_germ (a : ℕ) {k k' : Met} {z} (h : k =ᶠ[𝓝 z] k') :
    tape a k z = tape a k' z := by
  have c : ContinuousAt (fun x => z + tx 0 x) 0 :=
    continuousAt_const.add (continuousAt_const.tx continuousAt_id)
  exact Prod.ext (funext fun i => congrFun (Taylor.coeff_congr
    (h.comp_tendsto (by simpa using c.tendsto))) i.val) h.pd_eq

lemma lin_germ [InstantAPI] {a : ℕ} (ha : 2 ≤ a)
    {g g' k k' : Met} {s : Slot a} {t}
    (h : Good g t s) (h' : Good g' t s) (eq : g =ᶠ[𝓝 (s.pt t)] g')
    (ek : k =ᶠ[𝓝 (s.pt t)] k') (cd : ContDiffAt ℝ a k' (s.pt t)) (r d w) :
    lin g r t s k d w = lin g' r t s k' d w := by
  have e : tape a g =ᶠ[𝓝 (s.pt t)] tape a g' :=
    eq.eventuallyEq_nhds.mono fun _ z => tape_germ a z
  rw [lin_factory ha h (cd.congr_of_eventuallyEq ek), lin_factory ha h' cd,
    tape_germ a eq,tape_germ a ek,e.fderiv_eq]

namespace Pod
open scoped SmoothBranching.Ultra.UPar

variable [SiteCore] [Tracks] [Cusp.Engine] (p : b.Pod)
include p

lemma west_room {x} (hx : x ∈ room) : b.g =ᶠ[𝓝 x] b.τ.I :=
  (room_open.eventually_mem hx).mono fun _ y => p.hut.west ((show _ < (0.12:ℝ) from y).le.trans
    (by norm_num))

lemma encode_room {x} (hx : x ∈ room) : Reduced.encode (b.g x) = b.τ.u.uncurry x := by
  have h := (p.hut.regular hx).sliced
  rw [(p.west_room hx).self_of_nhds] at h ⊢
  exact Reduced.encode_decode ((Reduced.sliced_decode _).mp h)

lemma k_germ {x} (hx : x ∈ room) (v) :
    (b.still v).k 0 =ᶠ[𝓝 x] b.ripple (b.mode v) := by
  filter_upwards [room_open.eventually_mem hx] with y hy
  dsimp only [Scope.still,Film.k,Film.drift]
  rw [p.encode_room hy]; rfl

variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]

lemma mode_ripple_cd (v x) : ContDiffAt ℝ e.θ.a (b.ripple (b.mode v)) x := by
  have le : e.θ.a ≤ e.θ.xt / 100 := by unfold Turf.xt; upar at p.valid.tower
  have g := (p.basic.smooth.of_le (le.trans (by omega))).at (z := x) trivial
  have d := via g ((cd_decode _).of_le (WithTop.coe_le_coe.mpr le_top))
  exact d.clm_apply ((((p.mode_air v).tune p).smooth.of_le le).at trivial)

variable [Cusp.LocatorAPI]

lemma mode_tilt (v t) : HasDerivAt (tilt (b.mode v)) (lin b.τ.I b.τ.rates t (b.slots t)
    (b.ripple (b.mode v)) 0 (tilt (b.mode v) t)) t := by
  let a := p.mode_air v
  have tu := a.tune p
  rw [← show (b.mode v).rates = 0 from congrArg Drive.rates a.drive]
  refine tu.law.dframed ⟨p.basic.reg.toFine,p.basic.reg.base⟩
    ⟨Ground.Class.zero,tu.smooth.of_le ?_⟩ p.valid _ trivial
  unfold Cusp.buffer Cusp.N Turf.xt
  upar at p.valid.tower

variable [InstantAPI]

lemma velocity (v t) :
    ∃ w, HasDerivAt b.slots ((b.still v).law 0 t 0) t ∧
      HasDerivAt (tilt (b.mode v)) w t ∧ HasDerivAt ((b.still v).law 0 t) w 0 := by
  refine ⟨_,?_,p.mode_tilt v t,?_⟩
  · simp [Film.law]
    exact p.hut.align.hasDerivAt _
  have h := p.hut.align.good t
  have m := p.hut.tip_room t
  have g := p.k_germ m v
  have c := p.mode_ripple_cd v ((b.slots t).pt t)
  rw [← lin_germ p.hut.two h (p.basic.aligned.good t) (p.west_room m) g c]
  simpa only [smul_zero,add_zero] using!
    field_hasDerivAt p.hut.two h (c.congr_of_eventuallyEq g) b.τ.rates 0 (tilt (b.mode v) t)

end Pod

namespace Spire

variable [SiteCore] [Tracks] [Cusp.Engine]
variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI]
variable (s : b.Spire) {z : Sky} {T d : ℝ}
include s

lemma price_loop (hz : z ∈ b.recv) (lt : z.t < T) {t} (ht : t ≤ z.t) (v) :
    deriv (fun a => (b.still v).price d d (t,(0,a),b.loop T z (tick T t))) 0 =
      b.jump (b.mode v) (t,b.loop T z (tick T t)) := by
  rw [Film.price_deriv]
  refine sub_right_inj.mp (HasDerivAt.unique ?_ ((s.mode_reg hz lt v).corner ht))
  unfold loop
  rw [(s.arc hz lt).1.eq ht]
  obtain ⟨w,h,j,k⟩ := s.pod.velocity v t
  have m := s.pod.hut.radius (s.pod.past_heart hz ht).1
  have g := s.pod.k_germ m v
  have c := (s.pod.mode_ripple_cd v _).congr_of_eventuallyEq g
  have d := c.differentiableAt (by have := s.pod.hut.two; simp; omega)
  refine Sky.corner_deriv _ (recv_lives hz ht) (s.pod.hut.slot_ok _) h j k
    .rfl d ((b.still v).symm_k 0) ?_
  rw [g.self_of_nhds]
  exact mat_ten_of_isSymm (b.symm_ripple _ _)

lemma kernel_deriv (hz : z ∈ b.recv) (lt : z.t < T) {u}
    (hu : u ∈ Icc 0 (tick T z.t)) (v) :
    deriv (fun a => (b.still v).kernel d T (u,(0,a),b.loop T z u)) 0 =
      fold T (b.jump (b.mode v)) (u,b.loop T z u) := by
  by_cases hp : 0 < u
  · simp only [Film.kernel,fold,hp, ite_true, smul_eq_mul,deriv_const_mul_field]
    have h := s.price_loop (d := d) hz lt (time_le hp hu.2) v
    rw [tick_time] at h
    rw [h]
  · simp [Film.kernel,fold,hp]

end Spire

/-! ## The primitive -/

abbrev Record := Arg × Sky

namespace Film

variable (f : Film θ)

def walk (T : ℝ) (p : Param) :=
  orbit T (f.g p) f.rates (f.s p)

def noise (y : Record) : ℝ :=
  y.1.2 * Sky.corner (f.s y.1.1) (f.w y.1.1) y.2

def sample (d T : ℝ) (y : Record) (u : ℝ) : ℝ :=
  f.kernel d T (u,y.1,f.walk T y.1.1 y.2 u)

def total (d T : ℝ) (y : Record) : ℝ :=
  -f.noise y - ∫ u in 0..tick T y.2.t, f.sample d T y u

def hear (d T : ℝ) (p : Param × Sky) : ℝ :=
  deriv (fun a => f.total d T ((p.1,a),p.2)) 0

end Film

open MeasureTheory

lemma segment_deriv {f : ℝ → ℝ → ℝ} {x u v} (le : u ≤ v)
    (cd : ∀ t ∈ Icc u v, ContDiffAt ℝ 1 (Function.uncurry f) (x,t)) :
    HasDerivAt (fun a => ∫ t in u..v, f a t) (∫ t in u..v, deriv (fun a => f a t) x) x := by
  simp only [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc]
  exact hasDerivAt_setIntegral_compact isCompact_Icc cd

namespace Match

variable [Tracks]
variable {f : Film e.θ} {v : V n} {p : Param} (m : Match b v f p)
include m

lemma noise (a z) : f.noise ((p,a),z) = a * Sky.corner b.slots (tilt (b.mode v)) z := by
  have w : f.w p = tilt (b.mode v) := by funext; simp only [Film.w,m.voice]
  simp only [Film.noise,w,m.s]

lemma price (d t a l) : f.price d d (t,(p,a),l) =
    (b.still v).price d d (t,(0,a),l) := by
  have k : f.k p = (b.still v).k 0 := by
    funext; simp only [Film.k,Film.u,m.g,m.voice]; rfl
  simp only [Film.price, Film.cost, Film.vel, Film.metric, Film.slot, k, Film.amp, Film.w,
    m.g, m.voice, m.s, m.rates]
  rfl

lemma sample (d T a z u) :
    f.sample d T ((p,a),z) u = (b.still v).kernel d T (u,(0,a),b.loop T z u) := by
  simp only [Film.sample,Film.walk,m.g,m.rates,m.s,Film.kernel,fold,m.price]; rfl

variable [SiteCore] [Cusp.Engine]
variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI]

attribute [local irreducible] Film.sample Film.kernel Film.noise

lemma hear (s : b.Spire) {z : Sky} {d T}
    (hz : z ∈ b.recv) (lt : z.t < T)
    (cd : ∀ u ∈ Icc 0 (tick T z.t), ContDiffAt ℝ 1 (Function.uncurry (f.sample d T))
      (((p,0),z),u)) :
    f.hear d T (p,z) = b.yRecv v z := by
  have pos := (tick_pos lt).le
  have i := segment_deriv (x := 0) (f := fun a => f.sample d T ((p,a),z)) pos
    (fun u hu => via (g := Function.uncurry (f.sample d T)) (((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_const).prodMk
      contDiffAt_snd) (cd u hu))
  have q : (∫ u in 0..tick T z.t, deriv (fun a => f.sample d T ((p,a),z) u) 0) =
      charge T (b.jump (b.mode v)) (b.loop T z) z.t := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp_rw [m.sample]
    exact s.kernel_deriv hz lt (by simpa [uIcc_of_le pos] using hu) v
  rw [q] at i
  have o : HasDerivAt (fun a => f.noise ((p,a),z))
      (Sky.corner b.slots (tilt (b.mode v)) z) 0 := by
    simp_rw [m.noise]
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (Sky.corner b.slots (tilt (b.mode v)) z)
  exact (o.neg.sub i).deriv.trans (Sky.ReadAPI.read_eq (s.mode_reg hz lt v).reads).symm

end Match

/-! ## Low estimates -/

abbrev five : ℕ := 5
abbrev four : ℕ := 4

lemma tc_X {f : Hy (Param → Energy)} {g} {x}
    (h : TC order (Function.uncurry f) (Function.uncurry g) x) :
    TC five (fun y => X (f y.1) y.2) (fun y => X (g y.1) y.2) x := by
  have m := tc (k := order) (x := (x,x.2.2)) (contDiffAt_fst.fst.prodMk
    (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  have d := (m.andThen h).fderiv2 (m := five) (by decide)
  have j := (tc (contDiffAt_id.prodMk contDiffAt_snd.snd)).andThen d
  refine j.andThen (tc (g := hamVec) ?_)
  exact (contDiffAt_pi.mpr (fun _ => contDiffAt_id.clm_apply contDiffAt_const)).prodMk
    (contDiffAt_pi.mpr fun _ => (contDiffAt_id.clm_apply contDiffAt_const).neg)

lemma tc_flow {f : Hy (Param → ℝ × Phase → Phase)} {g : Param → ℝ × Phase → Phase}
    {p t x u} (l : (odeC (g p)).Lives t x u)
    (h : ∀ v ∈ uIcc t u, TC five (Function.uncurry f) (Function.uncurry g)
      (p,v,(odeC (g p)).flow t x v)) :
    TC five (fun y => (odeC (f y.1)).flowMap y.2) (fun y => (odeC (g y.1)).flowMap y.2)
      (p,t,x,u) ∧
    ∀ {y : Hy (Param × ℝ × Phase × ℝ)}, Near (𝓝 (p,t,x,u)) y →
      Ev ((odeC (f y.1)).Lives y.2.1 y.2.2.1 y.2.2.2) := by
  have down {f : Param → ℝ × Phase → Phase} {y}
      (cd : ContDiffAt ℝ five (Function.uncurry f) y) :
      ContDiffAt ℝ 1 (f y.1) y.2 :=
    via (k := 1) (g := Function.uncurry f) (contDiffAt_const.prodMk contDiffAt_id) (cd.of_le (by decide))
  obtain ⟨a,b,_⟩ := tendsCAt_flowMap_param (v := g) (a := p) (w := @f)
    (D := fun a => {x | ContDiffAt ℝ 1 (g a) x})
    (D' := fun i a => {x | ContDiffAt ℝ 1 (@f i a) x}) l (.of_forall fun _ => odeC_good _)
    (.of_forall fun _ => odeC_good _) (by decide) (by decide)
    (fun v hv => ((h v hv).contDiffAt.eventually (by decide)).mono fun _ => down)
    (fun v hv => ((h v hv).eventually_contDiffAt le_rfl (by decide)).mono fun _ => down) h
  exact ⟨a,fun hy => hy.index_pair.ev b⟩

def head {a} (y : Rates × Slot a × Sky) :=
  start y.1 (fun _ => y.2.1) y.2.2

lemma head_cd {a} {y : Rates × Slot a × Sky} (ok : y.2.1.OK) :
    ContDiffAt ℝ ∞ head y :=
  Bell.cd_phase contDiffAt_fst (via contDiffAt_snd.snd cd_t).neg
    (cd_back contDiffAt_snd.fst
      (contDiffAt_snd.snd.fst.sp.prodMk contDiffAt_snd.snd.snd) ok)

def knock {a} (y : Slot a × Slot a × Sky) :=
  y.2.2.2 ⬝ᵥ y.2.1.X (y.1.inv (sp y.2.2.1))

lemma knock_cd {a} {y : Slot a × Slot a × Sky} (ok : y.1.OK) :
    ContDiffAt ℝ ∞ knock y :=
  contDiffAt_snd.snd.snd.dotProduct (Slot.cd_X contDiffAt_snd.fst
    (Slot.cd_inv contDiffAt_fst contDiffAt_snd.snd.fst.sp ok))

variable [SiteCore] [Tracks] [Cusp.Engine]

namespace Ripe

variable {v : V n} {T : ℝ} {f : Hy (Film e.θ)} (h : Ripe b v T f)
include h

variable {z : Sky} {u : ℝ}

omit [SiteCore] [Tracks] [Cusp.Engine] h in
lemma enough5 : (five : ℕ∞ω) ≤ level θ :=
  le_trans (by decide) (Nat.cast_le.mpr (enough _))

lemma pod : b.Pod := h.spire.pod

lemma tc_noise (lt : z.t < T) :
    TC five f.noise (b.still v).noise (0,z) := by
  have i := tc (k := five) (x := ((0,z):Record)) (contDiffAt_fst.fst.prodMk (via contDiffAt_snd cd_t))
  have j := (i.andThen ((h.s _).of_le enough5)).prodMk
    ((i.andThen ((h.w lt).of_le enough5)).prodMk (tc contDiffAt_snd))
  exact (tc contDiffAt_fst.snd).mul (j.andThen (tc (knock_cd (h.pod.hut.slot_ok _))))

lemma tc_start :
    TC five (fun y => start f.rates (f.s y.1) y.2) (fun y => start b.τ.rates b.slots y.2)
      ((0:Param),z) := by
  have i := tc (k := five) (x := ((0:Param),z)) (contDiffAt_fst.prodMk (via contDiffAt_snd cd_t))
  have j := (i.andThen ((h.s _).of_le enough5)).prodMk (tc contDiffAt_snd)
  exact ((tendsCAt_const h.rates).prodMk j).andThen (tc (head_cd (h.pod.hut.slot_ok _)))

variable (hz : z ∈ b.recv) (lt : z.t < T) (hu : u ∈ Icc 0 (tick T z.t))
include hz lt hu

lemma tc_travel :
    let flow (f : Film e.θ) (y : Param × ℝ × Phase × ℝ) :=
        (travel (f.H T y.1)).flowMap y.2
    let atPoint := ((0:Param),tick T z.t,start b.τ.rates b.slots z,u)
    TC five (flow f) (flow (b.still v)) atPoint ∧
    ∀ {y : Hy (Param × ℝ × Phase × ℝ)}, Near (𝓝 atPoint) y →
      Ev ((travel (f.H T y.1)).Lives y.2.1 y.2.2.1 y.2.2.2) := by
  refine tc_flow (f := fun p => X (f.H T p)) (g := fun p => X ((b.still v).H T p))
    ((h.spire.arc hz lt).1.seg hu) ?_
  intro w hw
  rw [uIcc_of_ge hu.2] at hw
  exact tc_X (h.tcH hz lt ⟨hu.1.trans hw.1,hw.2⟩)

lemma tc_walk :
    TC five (fun y => f.walk T y.1.1 y.1.2 y.2)
      (fun y => b.loop T y.1.2 y.2) (((0:Param),z),u) := by
  have i := tc (k := five) (x := (((0:Param),z),u)) contDiffAt_id
  have t := i.fst.snd.andThen (tc (via cd_t (cd_tick lt)))
  exact (i.fst.fst.prodMk (t.prodMk ((i.fst.andThen h.tc_start).prodMk i.snd))).andThen
    (h.tc_travel hz lt hu).1

lemma tc_sample :
    TC five (Function.uncurry (f.sample b.dimRate T))
      (Function.uncurry ((b.still v).sample b.dimRate T)) ((0,z),u) := by
  have i := tc (k := five) (x := (((0:Arg),z),u)) contDiffAt_id
  have w := ((i.fst.fst.fst.prodMk i.fst.snd).prodMk i.snd).andThen (h.tc_walk hz lt hu)
  exact (i.snd.prodMk (i.fst.fst.prodMk w)).andThen ((h.tcKernel hz lt hu).of_le (by decide))

omit hu

lemma tc_total : TC five (f.total b.dimRate T) ((b.still v).total b.dimRate T) (0,z) := by
  unfold Film.total
  refine (h.tc_noise lt).neg.sub (TendsCAt.integral (tc contDiffAt_const)
    (tc (via (via contDiffAt_snd cd_t) (cd_tick lt))) (fun _ hu => h.tc_sample hz lt ?_) (by decide))
  simpa only [Function.comp_apply,uIcc_of_le (tick_pos lt).le] using hu

lemma tc_hear : TC four (f.hear b.dimRate T) ((b.still v).hear b.dimRate T) (0,z) := by
  have i := tc (k := five) (x := (((0:Param),z),(0:ℝ)))
    ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  have m := (i.andThen (h.tc_total hz lt)).fderiv2 (m := four) (by decide)
  exact ((tc (contDiffAt_id.prodMk contDiffAt_const)).andThen m).clm_apply
    (tc (contDiffAt_const (c := 1)))

lemma samples {p : Hy Param} (hp : Near (𝓝 0) p) {y : Hy Sky} (ny : Near (𝓝 z) y) :
    Ev (∀ u ∈ Icc 0 (tick T y.t), ContDiffAt ℝ 1 (Function.uncurry (f.sample b.dimRate T))
      (((p,0),y),u)) := by
  suffices ∀ u : Hy ℝ, Ev (u ∈ Icc 0 (tick T y.t)) → Ev (ContDiffAt ℝ 1
      (Function.uncurry (f.sample b.dimRate T)) (((p,0),y),u)) from
    ev_forall.mpr fun u => ev_imp.mpr (this u)
  intro u hu
  obtain ⟨w,hw,nw⟩ := Spire.unit_near
    (ny.map (h.spire.arc hz lt).1.cd_tick.continuousAt) hu
  exact ((h.tc_sample hz lt hw).of_le (by decide : (1:ℕ∞ω) ≤ five)).ev_contDiffAt
    (((hp.prodMk (.const _)).prodMk ny).prodMk nw) (by decide)

variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI]

lemma hear_match {p : Hy Param} (hp : Near (𝓝 0) p) {y : Hy Sky} (ny : Near (𝓝 z) y) :
    Ev (∀ c : Scope e n, c.Spire → y ∈ c.recv → ∀ v, Match c v f p →
      f.hear b.dimRate T (p,y) = c.yRecv v y) := by
  filter_upwards [h.samples hz lt hp ny, (ny.map cd_t.continuousAt).ev (gt_mem_nhds lt)]
    with i cd ls
  exact fun c s hy v m => m.hear s hy ls cd

lemma base_hear :
    (b.still v).hear b.dimRate T (0,z) = b.yRecv v z :=
  Match.hear ⟨rfl,rfl,rfl,rfl⟩ h.spire hz lt
    (fun _ u => (h.tc_sample hz lt u).contDiffAt.of_le (by decide))

end Ripe

variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]

attribute [local irreducible] Film.hear yRecv

theorem Refit.yRecv_tc [Stage] {c : Hy (Scope e n)} (h : Refit b c)
    (v) {z} (hz : z ∈ b.recv) :
    TC four (c.yRecv v) (b.yRecv v) z := by
  obtain ⟨T,lt⟩ := exists_gt z.t
  have r := (h.still v T).ripe h.spire
  refine ((tc (contDiffAt_const.prodMk contDiffAt_id)).andThen (r.tc_hear hz lt)).congr ?_ ?_
  · refine (eventually_prod_near (fun y =>
      (c.still v).hear b.dimRate T (0,y) = c.yRecv v y)).mpr fun y ny => ?_
    filter_upwards [r.hear_match hz lt (.const 0) ny, h.spire', h.recv hz ny] with i m s hy
    exact m c s hy v ⟨rfl,rfl,rfl,rfl⟩
  · filter_upwards [r.pod.geom.recv.isOpen.eventually_mem hz,
      cd_t.continuousAt.eventually (gt_mem_nhds lt)] with y hy ls
    exact r.base_hear hy ls

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
