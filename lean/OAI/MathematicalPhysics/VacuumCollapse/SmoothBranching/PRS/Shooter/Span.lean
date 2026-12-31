module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksShooterClear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterBasic

/-!
# Shooting and sewing

PRS I.B and SB Ra.

* Primary endpoints: on a sufficiently small collar, we have the
  phase invariants with smooth dependence on settings.
* Matching in measure space and bridge construction. The bridge
  spans from horizon to horizon and carries a field in each of
  the two gauges. We defer regularity across horizons and packaging
  the solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Sphere.Shooting.Normed Spec.Tempo

open scoped DecArith RealArith

open Sphere Sphere.Shooting

open Sphere.Radial Sphere.Shooting.Primary

def left (p : Plane) (y : ℝ) := base.tip.front p y

def hit (p : Plane) := head (base.peak p) (base.c p)

def goal (p : Plane) := (hit p).ν

theorem goal_real (p : Plane) : starMass (goal p) = goal p := pour_star _

variable {p : Plane} {y : ℝ}

namespace Clear

variable (h : Clear p)
include h

theorem peak_X : project (base.peak p) = Phase.X (pour (base.peak p).ρ) := by
  have hz := h.success.root
  refine Phase.ext ?_ ?_ rfl ?_
  · rw [Phase.qX,projected_q,hz,Complex.ofReal_zero]
  · rw [Phase.bX,projected_b,Point.x_eq,hz]; norm_num
  · rw [Phase.mX,projected_m,State.τ_zero h.success.peak_b,map_zero]

theorem peak_fair : Phase.Fair (pour (base.peak p).ρ) := by
  rw [Phase.Fair,pour_one,← State.A,h.success.peak_A,Complex.ofReal_re]
  exact ⟨by rarith [h.success.κ_le], by rarith [h.success.κ_pos]⟩

theorem peak_stable : (project (base.peak p)).Stable :=
  h.peak_X.symm ▸ Phase.stableX h.peak_fair

theorem hit_c : (hit p).1 = base.c p := by
  change _ + (project (base.peak p)).Y.re = _
  rw [h.peak_X,Phase.YX h.peak_fair,Complex.zero_re,add_zero]

theorem hit_a : (hit p).2.2 = (base.peak p).o.R • (base.peak p).a := by
  change act _ (project (base.peak p)).M _ = _
  rw [h.peak_X,Phase.MX h.peak_fair,act_scalar]; rfl

theorem hit_nice : Nice (hit p).2.2 := by
  rw [h.hit_a]
  exact h.success.peak_high.ok.a.smul (base.peak p).o.R_pos.le

theorem hit_occ : occ (hit p).2.2 = prim p := by
  rw [h.hit_a,occ_smul (base.peak p).o.R_pos.ne', h.success.peak_occ]

theorem goal_eq : goal p = pour (base.peak p).ρ := by
  rw [goal, Head.ν,h.hit_a,Point.R,← act_scalar,act_mol _ _ _ (map_zero _),
    Disk.exp_zero, weight_one]
  rfl

theorem goal_fair : Phase.Fair (goal p) := h.goal_eq.symm ▸ h.peak_fair

theorem hit_κ : (hit p).κ = base.κ p := by
  apply Complex.ofReal_injective
  rw [← Head.vol,← goal,h.goal_eq,pour_one,← State.A,h.success.peak_A]
  simp

theorem hit_p : (hit p).p = (base.κ p)⁻¹ := by rw [Head.p,h.hit_κ]

theorem hit_pos : 0 < (hit p).p := h.hit_p.symm ▸ inv_pos.mpr h.success.κ_pos

end Clear

theorem prim_shell (p : Plane) : prim p ⊆ shell :=
  fun _ he => ⟨by darith [(prim_lo p he).1], by darith [(prim_lo p he).2]⟩

structure Lip (p : Plane) (y : ℝ) : Prop where
  clear : Clear p
  lo : base.base p < y
  hi : y ≤ base.c p
  stable : (project (left p y)).Stable

namespace Lip

variable (h : Lip p y)
include h

theorem point : base.incoming p y = (left p y).o :=
  h.clear.success.point_eq h.lo.le

theorem neg (hy : y < base.c p) : (left p y).o.q < 0 :=
  h.point ▸ h.clear.success.q_neg hy

theorem here : base.tip.Here p y :=
  Launch.tip_seg h.clear.success.hit.here ⟨h.lo.le,h.hi⟩

theorem run : State.Run (left p) y := h.here.run_pos rfl

theorem occ_b (hy : y < base.c p) : occ (left p y).b = prim p := by
  refine (h.here.occ_b ?_).trans h.clear.success.ready.overlap.occ_b
  rw [uIcc_of_le (show base.tip.base p ≤ y from h.lo.le)]
  exact fun _ ht => h.clear.success.sign _ ⟨ht.1,ht.2.trans_lt hy⟩

theorem clean : Clean (left p y) := by
  refine ⟨⟨h.here.ok, h.stable.ok, ?_, ?_⟩, h.here.lock,h.stable⟩
  · rw [left,h.here.occ_a]
    exact subset_trans h.clear.success.ready.overlap.occ_a.subset (prim_shell p)
  · rcases h.hi.eq_or_lt with rfl|hy
    · change occ (base.peak p).b ⊆ _
      rw [h.clear.success.peak_b,occ_zero]
      exact empty_subset _
    · rw [h.occ_b hy]; exact prim_shell p

end Lip

private theorem abs_cd {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → ℝ} {n : WithTop ℕ∞} {x : U} (c : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun t => |f t|) x := by
  simp_rw [← Real.sqrt_sq_eq_abs]
  exact (c.pow 2).sqrt (pow_ne_zero _ h)

private theorem high_of_point {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {x : U} {f : U → State} {n : ℕ}
    (hp : Point.High n (fun t => (f t).o) x)
    (hq : (f x).o.q ≠ 0) (ev : ∀ᶠ t in 𝓝 x, (f t).Ok) :
    State.High n f x := by
  have z := ev.self_of_nhds.zone
  have a : Fiber n (fun t => (f t).a) x := by
    refine Fiber.of_eval (g := fun r => (f r.1).o.f (plus (f r.1).o.q r.2))
      (ev.mono fun _ h _ => (h.plus_val _).symm) (fun e he => ?_)
    have d := hp.q.comp (x,e) contDiffAt_fst
    exact (hp.f _).comp (f := fun r => (r.1,plus (f r.1).o.q r.2)) (x,e)
      (contDiffAt_fst.prodMk (contDiffAt_plus d
        contDiffAt_snd (gap z (in_band he))))
  have b : Fiber n (fun t => (f t).b) x := by
    refine Fiber.of_eval (g := fun r => (f r.1).o.f |minus (f r.1).o.q r.2|)
      (ev.mono fun _ h _ => (h.minus_val _).symm) (fun e he => ?_)
    have d := hp.q.comp (x,e) contDiffAt_fst
    exact (hp.f _).comp (f := fun r => (r.1,|minus (f r.1).o.q r.2|)) (x,e)
      (contDiffAt_fst.prodMk (abs_cd (contDiffAt_minus d
        contDiffAt_snd (gap z (in_band he))) (minus_ne hq (band_pos (in_band he)))))
  exact State.High.of_ne hq ev
    (State.cdMk hp.q hp.k hp.r hp.l (a.cd (ev.mono fun _ h => h.a.supp))
      (b.cd (ev.mono fun _ h => h.b.supp))) a b

theorem Lip.high [Primaries] (h : Lip p y) (hy : y < base.c p) (n : ℕ) :
    State.High n (Function.uncurry left) (p,y) := by
  refine high_of_point ((h.clear.high hy n).congr ?_) (h.neg hy).ne
    h.here.low.ev
  exact (h.clear.success.ready.in_right h.lo.le).symm

/-- A collar containing the negative potential depth d. -/
structure Anchor (p : Plane) (d : ℝ) : Prop where
  clear : Clear p
  pos : 0 < d
  lip : ∀ y ∈ Icc (base.yin p d) (base.c p), Lip p y

def launch (d : ℝ) (p : Plane) := left p (base.yin p d)

def dark (d : ℝ) (p : Plane) := tail (launch d p)

variable {d : ℝ}

namespace Anchor

variable (h : Anchor p d)
include h

theorem lt : base.yin p d < base.c p := h.clear.success.yin_lt h.pos

theorem first : Lip p (base.yin p d) := h.lip _ (left_mem_Icc.mpr h.lt.le)

theorem fromDepth {x : ℝ} (hx : x ∈ Icc 0 d) :
    base.yin p x ∈ Icc (base.yin p d) (base.c p) := by
  have s := h.clear.success
  obtain ⟨l,q⟩ := s.yin_spec hx.1
  exact ⟨(s.q_mono.le_iff_le h.lt.le l).mp
    (by rw [q,(s.yin_spec h.pos.le).2]; exact neg_le_neg hx.2),l⟩

theorem invariant (hy : y ∈ Ico (base.yin p d) (base.c p)) :
    head (left p y) y = head (launch d p) (base.yin p d) ∧ tail (left p y) = dark d p :=
  segment (g := left p) (convex_Ico ..) (fun _ hz =>
    let g := h.lip _ (Ico_subset_Icc_self hz)
    ⟨g.run,g.clean,(g.neg hz.2).ne⟩) hy (left_mem_Ico.mpr h.lt)

theorem hit_start : hit p = head (launch d p) (base.yin p d) := by
  have s := h.clear.success
  have st : (project (left p (base.c p))).Stable := h.clear.peak_stable
  have ch : ContinuousAt (Function.uncurry head) (left p (base.c p),base.c p) :=
    (head_cd contDiffAt_fst st contDiffAt_snd).continuousAt
  have cl : ContinuousAt (left p) (base.c p) := s.hit.here.cont_x
  have t : Tendsto (fun y => head (left p y) y) (𝓝[<] (base.c p)) (𝓝 (hit p)) :=
    (ch.tendsto.comp (cl.prodMk_nhds continuousAt_id)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT h.lt] with y hy using (h.invariant hy).1.symm

theorem profile (hy : y ∈ Icc (base.yin p d) (base.c p)) :
    Profile (left p y) y (hit p) (dark d p) := by
  have c := (h.lip _ hy).clean
  rcases hy.2.eq_or_lt with rfl|g
  · exact ⟨c,rfl,fun n => (n h.clear.success.root).elim,h.clear.hit_pos⟩
  have f := h.invariant ⟨hy.1,g⟩
  exact ⟨c,f.1.trans h.hit_start.symm,fun _ => f.2,h.clear.hit_pos⟩

theorem launch_q : (launch d p).o.q = -d :=
  ((congrArg Point.q h.first.point).symm.trans (h.clear.success.yin_spec h.pos.le).2)

theorem dark_nice : Nice (dark d p) :=
  (act_nice _ _ _ h.first.here.ok.b).smul (Real.rpow_nonneg (abs_nonneg _) _)

theorem dark_occ : occ (dark d p) = prim p := by
  have n : 0 < |(launch d p).o.q| := abs_pos.mpr (h.first.neg h.lt).ne
  rw [dark,tail,occ_smul (Real.rpow_pos_of_pos n _).ne',act_occ]
  exact h.first.occ_b h.lt

variable [Primaries]

theorem launch_high (n : ℕ) : State.High n (launch d) p :=
  (h.first.high h.lt n).comp (f := fun x => (x,base.yin x d))
    (contDiffAt_id.prodMk ((h.clear.yin_cd h.pos).of_le (nat_le_inf n)))

theorem launch_cd : ContDiffAt ℝ ∞ (launch d) p :=
  contDiffAt_infty.mpr fun n => (h.launch_high n).cd

theorem dark_cd : ContDiffAt ℝ ∞ (dark d) p :=
  (tail_cd h.first.stable (h.first.neg h.lt).ne).comp p h.launch_cd

theorem dark_fiber (n : ℕ) : Fiber n (dark d) p :=
  tail_fiber (h.launch_high n).cd h.first.stable (h.first.neg h.lt).ne (h.launch_high n).b

end Anchor

namespace Clear

variable (h : Clear p)
include h

theorem near_lip :
    ∀ᶠ z : Plane × ℝ in 𝓝 (p,base.c p), z.2 ≤ base.c z.1 → Lip z.1 z.2 := by
  have c : ContinuousAt (project ∘ Function.uncurry left) (p,base.c p) :=
    project_cd.continuous.continuousAt.comp h.success.hit.here.cont
  have l : ContinuousAt (base.base ∘ Prod.fst) (p,base.c p) :=
    h.success.ready.cont.comp continuousAt_fst
  have e : ∀ᶠ z in 𝓝 (p,base.c p), (project (left z.1 z.2)).Stable :=
    c.eventually h.peak_stable.near
  filter_upwards [continuousAt_fst.eventually h.ev,l.eventually_lt continuousAt_snd h.success.lt,e]
    with z q lo st
  exact fun hi => ⟨q,lo,hi,st⟩

theorem anchor : ∃ d, ∀ᶠ x in 𝓝 p, Anchor x d := by
  obtain ⟨U,hu,V,hv,box⟩ := mem_nhds_prod_iff.mp h.near_lip
  obtain ⟨a,b,⟨al,bl⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have t : Tendsto (base.yin p) (𝓝[>] 0) (𝓝 (base.c p)) :=
    h.success.yin_zero ▸ h.success.yin_tendsto le_rfl tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ h => le_of_lt h)
  obtain ⟨d,dp,lo⟩ := (eventually_mem_nhdsWithin.and (t.eventually (eventually_gt_nhds al))).exists
  have c : ContinuousAt (base.yin · d) p :=
    (h.success.yin_cont dp).comp (f := (·,d)) (continuousAt_id.prodMk continuousAt_const)
  refine ⟨d,?_⟩
  filter_upwards [hu,h.ev,c.eventually (eventually_gt_nhds lo),
    h.success.cd.continuousAt.eventually (eventually_lt_nhds bl)] with x hx g lo hi
  exact ⟨g,dp,fun y hy => box (a := (x,y)) ⟨hx,sub ⟨lo.trans_le hy.1,hy.2.trans_lt hi⟩⟩ hy.2⟩

variable [Primaries]

theorem hit_cd : ContDiffAt ℝ ∞ hit p := by
  obtain ⟨d,v⟩ := h.anchor
  have i := v.self_of_nhds
  exact (head_cd i.launch_cd i.first.stable (h.yin_cd i.pos)).congr_of_eventuallyEq
    (v.mono fun _ g => g.hit_start)

theorem hit_fiber (n : ℕ) : Fiber n (fun x => (hit x).2.2) p := by
  obtain ⟨d,v⟩ := h.anchor
  have i := v.self_of_nhds
  exact (head_fiber (base.yin · d) (i.launch_high n).cd i.first.stable (i.launch_high n).a).congr
    (v.mono fun _ g => congrArg (fun z => z.2.2) g.hit_start)

theorem goal_cd : ContDiffAt ℝ ∞ goal p :=
  mol_cd.comp_contDiffAt p h.hit_cd.snd.snd

end Clear

/-- At the zero-width diagonal we approach an atomic target in the
Banach phase space. -/
theorem goal_thin [Primaries] (a : ℝ)
    (h : ∀ᶠ x in Edge.atZero a, Clear (load x)) :
    Tendsto (goal ∘ load) (Edge.atZero a) (𝓝 (Phase.dot (1-rate (0,a)))) := by
  let n := atom center
  let g (x : Knob) := Phase.dot (1-Edge.rate x)
  have t : Tendsto g (Edge.atZero a) (𝓝 (Phase.dot (1-rate (0,a)))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (rate_lim a))).smul tendsto_const_nhds
  have u : Tendsto (upper ∘ load) (Edge.atZero a) (𝓝 (√3)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using!
      (tendsto_const_nhds (x := (3:ℝ))).add ((Edge.thin a).pow 2) |>.sqrt
  have d : dirac (√3) = n := dirac_shell
    ⟨by darith [Primary.sqrt_lo], (Real.sqrt_lt (by rarith) (by darith)).mpr (by darith)⟩
  refine t.congr_dist (tendsto_order.mpr ⟨fun _ l => .of_forall fun _ => l.trans_le dist_nonneg,
    fun ε hp => ?_⟩)
  obtain ⟨l,r,⟨lc,cr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((d ▸ (dirac_cd.continuous.tendsto (√3)) : Tendsto dirac _ (𝓝 n)) (Metric.ball_mem_nhds _ hp))
  filter_upwards [h,u.eventually (eventually_lt_nhds cr)] with x f hi
  let s := base.peak (load x)
  have near (e : band.S) (he : s.ρ e ≠ 0) : ‖dirac e - n‖ ≤ ε := by
    have m : s.a e ≠ 0 := (s.ρ_pos e).mp ((s.ρ_nn e).lt_of_ne (Ne.symm he))
    have b := prim_sub _ (f.success.peak_occ ▸ (occ_eval _ _).mpr m)
    rw [← dist_eq_norm]
    exact le_of_lt (sub ⟨lc.trans b.1,b.2.trans hi⟩)
  have cap : band.int s.ρ = 1 - base.κ (load x) := f.success.peak_A
  have eq : g x = (band.int s.ρ : ℂ) • n := by
    rw [cap, ← floor_eq f.gap]
    rfl
  dsimp only [Function.comp_apply]
  rw [dist_comm,f.goal_eq,eq,dist_eq_norm]
  exact (concentrated s.ρ s.ρ_nn n ε near).trans_lt
    (by rw [cap]; rarith [f.success.κ_pos*hp])

/-! ## Bridge construction -/

open Phase

/-- Two-sided primary parameters and matching bridge seeds (the
latter are the same up to reversal). -/
structure Frame where
  par : Bool → Plane
  seed : Bool → Phase

namespace Frame

variable (F : Frame)

structure Works : Prop where
  clear : ∀ i, Clear (F.par i)
  agree : ∀ i j, (F.par i).2 = 0 ↔ (F.par j).2 = 0
  good : ∀ i, (F.seed i).Good
  reverse : ∀ i, (F.seed i).rev = F.seed (!i)
  realSeed : ∀ i, bar (F.seed i) = F.seed i
  zero : ∀ i, (F.seed i).E = 0
  aim : ∀ i, (F.seed i).ν = goal (F.par i)

def z (i : Bool) := dyn.flow (F.seed i)

def c (i : Bool) := base.c (F.par i)

/-- Position in each gauge. -/
def pos (i : Bool) (t : ℝ) := F.c i - (F.z i t).Y.re

def seam (i : Bool) := F.pos i 0

def sum := F.seam false + F.seam true

def far (i : Bool) := F.sum - F.c (!i)

def mid (i : Bool) := (F.c i + F.far i)/2

def span (i : Bool) := Ioo (F.c i) (F.far i)

def time (i : Bool) := Function.invFun (F.pos i)

def state (i : Bool) (y : ℝ) := F.z i (F.time i y)

theorem reflect {i : Bool} (hy : y ∈ F.span i) : F.sum - y ∈ F.span (!i) := by
  obtain ⟨l,r⟩ := hy
  rw [far] at r
  exact ⟨by rarith [r], by rw [far,Bool.not_not]; rarith [l]⟩

variable {F}

namespace Works

variable (h : F.Works)
include h

theorem all_time (i : Bool) (t : ℝ) : dyn.Has (F.seed i) t := by
  rcases le_total 0 t with g|g
  · exact (h.good i).stable.1 t g
  have f := (rev_flow ((h.good (!i)).stable.1 (-t) (neg_nonneg.mpr g))).1
  rwa [h.reverse,Bool.not_not,neg_neg] at f

theorem stable (i : Bool) (t : ℝ) : (F.z i t).Stable :=
  (h.good i).stable.stable (h.all_time i t)

theorem aimed (i : Bool) (t : ℝ) : (F.z i t).ν = goal (F.par i) :=
  ((h.good i).stable.ν_flow (h.all_time i t)).trans (h.aim i)

theorem bar_z (i : Bool) (t : ℝ) : bar (F.z i t) = F.z i t :=
  (bar_flow (h.all_time i t)).2.symm.trans (by rw [h.realSeed]; rfl)

theorem rev_z (i : Bool) (t : ℝ) : (F.z i t).rev = F.z (!i) (-t) :=
  (rev_flow (h.all_time i t)).2.symm.trans (by rw [h.reverse]; rfl)

theorem E_z (i : Bool) (t : ℝ) : (F.z i t).E = 0 := by
  rw [z,E_factor (h.all_time i t),h.zero,mul_zero]

theorem qr (i : Bool) (t : ℝ) : ((F.z i t).q.re : ℂ) = (F.z i t).q :=
  ofReal_full ((q_bar _).symm.trans (congrArg Phase.q (h.bar_z i t)))

theorem br (i : Bool) (t : ℝ) : ((F.z i t).b.re : ℂ) = (F.z i t).b :=
  ofReal_full ((b_bar _).symm.trans (congrArg b (h.bar_z i t)))

theorem kr (i : Bool) (t : ℝ) : ((F.z i t).k.re : ℂ) = (F.z i t).k :=
  ofReal_full ((k_bar _).symm.trans (congrArg Phase.k (h.bar_z i t)))

theorem qpos (i : Bool) (t : ℝ) : 0 < (F.z i t).q.re := by
  have r := ofReal_full ((scale_bar (h.all_time i t)).symm.trans (by rw [h.realSeed]))
  rw [z,q_factor (h.all_time i t),← r,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  exact mul_pos (Real.exp_pos _) (h.good i).pos

theorem bound (i : Bool) (t : ℝ) : (F.z i t).q.re < 10 := by
  rcases le_total 0 t with g|g
  · exact (h.good i).bound t g
  rw [← q_rev, h.rev_z]
  exact (h.good _).bound _ (neg_nonneg.mpr g)

theorem tick_neg (i : Bool) (t : ℝ) : tick (F.z i t).q.re < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos (delay_pos (h.stable i t).ok)) (h.qpos i t)

theorem deriv (i : Bool) (t : ℝ) :
    HasDerivAt (F.pos i) (tick (F.z i t).q.re) t := by
  have g := (dre ((h.good i).stable.derivY (h.all_time i t))).const_sub (F.c i)
  rw [Complex.neg_re,neg_neg] at g
  refine g.congr_deriv ?_
  have e : (F.z i t).dy = (tick (F.z i t).q.re : ℂ) := by
    rw [tick,Complex.ofReal_mul,Complex.ofReal_neg,
      ← delay_eq (q := (F.z i t).q.re) (h.stable i t).ok,h.qr]
    rfl
  exact congrArg Complex.re e

theorem anti (i : Bool) : StrictAnti (F.pos i) :=
  strictAnti_of_deriv_neg fun t => (h.deriv i t).deriv.trans_lt (h.tick_neg i t)

theorem rev_pos (i : Bool) (t : ℝ) : F.pos (!i) (-t) = F.sum - F.pos i t := by
  rw [eq_sub_iff_add_eq]
  have e : F.sum = F.pos (!i) (-0) + F.pos i 0 := by
    rw [neg_zero]; cases i
    · exact add_comm ..
    · rfl
  rw [e]
  refine constant (f := fun t => F.pos (!i) (-t) + F.pos i t)
    (convex_univ) (mem_univ t) (mem_univ 0) ?_
  intro u _
  refine (((h.deriv (!i) (-u)).comp u (hasDerivAt_id' u).neg).add (h.deriv i u)).congr_deriv ?_
  rw [← h.rev_z,q_rev]
  rarith

theorem tendsto_z (i : Bool) :
    Tendsto (F.z i) atTop (𝓝 (X (goal (F.par i)))) := by
  rw [← h.aim]
  exact (h.good i).stable.tends

theorem tends (i : Bool) : Tendsto (F.pos i) atTop (𝓝 (F.c i)) := by
  have g := (h.clear i).goal_fair
  have v := (Complex.continuous_re.continuousAt.tendsto.comp
    (stableX g).diffY.continuousAt.tendsto).comp (h.tendsto_z i)
  rw [YX g,Complex.zero_re] at v
  exact sub_zero (F.c i) ▸ (tendsto_const_nhds (x := F.c i)).sub v

theorem lower (i : Bool) (t : ℝ) : F.c i < F.pos i t := by
  obtain ⟨u,l⟩ := exists_gt t
  exact (le_of_tendsto (h.tends i) ((eventually_ge_atTop u).mono
    (fun _ hu => (h.anti i).antitone hu))).trans_lt (h.anti i l)

theorem pos_span (i : Bool) (t : ℝ) : F.pos i t ∈ F.span i :=
  ⟨h.lower i t, lt_sub_comm.mpr ((h.lower (!i) _).trans_eq (h.rev_pos i t))⟩

theorem lt (i : Bool) : F.c i < F.far i :=
  (h.lower i 0).trans (h.pos_span i 0).2

variable {i : Bool}

theorem pos_time (hy : y ∈ F.span i) : F.pos i (F.time i y) = y := by
  obtain ⟨t,g⟩ := ((h.tends i).eventually (eventually_le_nhds hy.1)).exists
  obtain ⟨v,l⟩ := ((h.tends (!i)).eventually (eventually_le_nhds (F.reflect hy).1)).exists
  refine Function.invFun_eq (intermediate_value_univ t (-v)
    (continuous_iff_continuousAt.mpr fun t => (h.deriv i t).continuousAt) ⟨g,?_⟩)
  have e := h.rev_pos i (-v)
  rw [neg_neg] at e
  rarith [e,l]

theorem time_pos (i : Bool) (t : ℝ) : F.time i (F.pos i t) = t :=
  (h.anti i).injective (h.pos_time (h.pos_span i t))

theorem rev_time (hy : y ∈ F.span i) : F.time (!i) (F.sum-y) = -F.time i y :=
  (h.anti _).injective (by rw [h.pos_time (F.reflect hy),h.rev_pos,h.pos_time hy])

theorem rev_state (hy : y ∈ F.span i) :
    (F.state i y).rev = F.state (!i) (F.sum-y) := by rw [state,state,h.rev_z,h.rev_time hy]

theorem time_deriv (hy : y ∈ F.span i) :
    HasDerivAt (F.time i) (tick (F.state i y).q.re)⁻¹ y := by
  have ev : ∀ᶠ z in 𝓝 y, F.pos i (F.time i z) = z :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun _ hz => h.pos_time hz
  refine HasDerivAt.of_local_left_inverse ?_ (h.deriv i _) (h.tick_neg i _).ne ev
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · have l := h.anti i ha; rw [h.pos_time hy] at l
    filter_upwards [ev,eventually_lt_nhds l] with z e g
    rw [← (h.anti i).lt_iff_gt,e]; exact g
  · have l := h.anti i ha; rw [h.pos_time hy] at l
    filter_upwards [ev,eventually_gt_nhds l] with z e g
    rw [← (h.anti i).lt_iff_gt,e]; exact g
end Works

/-! ## Reading off the fields -/

def logR (F : Frame) (i : Bool) (y : ℝ) := (hit (F.par i)).2.1 - (F.state i y).R.re

def bridge (F : Frame) (i : Bool) (y : ℝ) : State :=
  let z := F.state i y
  let r := F.logR i y
  State.mk z.q.re z.k.re r ((1-z.b.re)/(2*z.q.re))
    (act (-r) (-z.M) (hit (F.par i)).2.2)
    (act (-r) (-z.rev.M) (hit (F.par (!i))).2.2)

variable (F) (i : Bool) (y : ℝ)

theorem qB : (F.bridge i y).o.q = (F.state i y).q.re := rfl
theorem kB : (F.bridge i y).o.k = (F.state i y).k.re := rfl
theorem rB : (F.bridge i y).o.r = F.logR i y := rfl
theorem lB : (F.bridge i y).o.l = (1-(F.state i y).b.re)/(2*(F.state i y).q.re) := rfl

theorem aB : (F.bridge i y).a =
    act (-F.logR i y) (-(F.state i y).M) (hit (F.par i)).2.2 := rfl

theorem bB : (F.bridge i y).b =
    act (-F.logR i y) (-(F.state i y).rev.M) (hit (F.par (!i))).2.2 := rfl

variable {F}

namespace Works

variable (h : F.Works)
include h

theorem qp : 0 < (F.bridge i y).o.q := h.qpos _ _

theorem small : (F.bridge i y).o.q < 10 := h.bound _ _

theorem occ_a : occ (F.bridge i y).a = prim (F.par i) := by
  rw [aB,act_occ,(h.clear _).hit_occ]

theorem occ_b : occ (F.bridge i y).b = prim (F.par (!i)) := by
  rw [bB,act_occ,(h.clear _).hit_occ]

theorem tight : Tight (F.bridge i y) where
  ok := {
    zone := ⟨by rarith [h.qp i y], by rarith [h.small i y]⟩
    a := act_nice _ _ _ (h.clear i).hit_nice
    b := act_nice _ _ _ (h.clear (!i)).hit_nice
    zero := fun he => ((h.qp i y).ne' he).elim
  }
  good := (h.stable i _).ok
  shell_a := by rw [h.occ_a]; exact prim_shell _
  shell_b := by rw [h.occ_b]; exact prim_shell _

theorem st : (F.state i y).Stable := h.stable i _
theorem st' : (F.state i y).rev.Stable := by rw [state,h.rev_z]; exact h.stable _ _

private theorem measure (t : ℝ) (r : ℝ) (a : Packet)
    (hp : a = act (-r) (-(F.z i t).M) (hit (F.par i)).2.2) :
    pour (dens r a) = (F.z i t).n := by
  have s := h.stable i t
  have m := s.M_bar
  rw [h.bar_z] at m
  have e : act r (F.z i t).M a = (hit (F.par i)).2.2 := by rw [hp,act_cancel']
  rw [s.n_eq,h.aimed,goal,Head.ν,← e,act_mol _ _ _ m.symm,weight_inverse]

theorem x : (F.bridge i y).o.x = -(F.state i y).b.re := by
  have p := h.qp i y
  rw [qB] at p
  rw [Point.x_eq,lB,qB,mul_div_cancel₀ _ (mul_ne_zero (by rarith) p.ne')]
  rarith

theorem projection : project (F.bridge i y) = F.state i y := by
  refine Phase.ext (h.qr _ _) ?_ (h.measure i _ _ _ (F.aB i y)) ?_
  · rw [projected_b,h.x,Complex.ofReal_neg,neg_neg,state,h.br]
  · rw [projected_m, ← n_rev,state,h.rev_z,State.τ]
    exact h.measure _ _ _ _ (by rw [rB,bB,state,h.rev_z])

theorem clean : Clean (F.bridge i y) := by
  refine ⟨h.tight i y,(h.tight i y).lock (h.qp i y).ne' ?_ ?_,?_⟩
  · rw [h.projection,kB,state,h.kr]
  · rw [h.projection,state,h.E_z]
  · rw [h.projection]
    exact h.st i y

variable {i y}

theorem tangent (hy : y ∈ F.span i) : Tangent (F.bridge i) y := by
  refine ⟨h.clean i y,(h.qp i y).ne',?_⟩
  rw [show project ∘ F.bridge i = F.state i from funext (h.projection i),
    h.projection]
  exact (deriv_go (h.all_time i _)).scomp (h := F.time i) y (h.time_deriv hy)

theorem bridge_head (hy : y ∈ F.span i) :
    head (F.bridge i y) y = hit (F.par i) := by
  rw [head,h.projection,rB,aB,act_cancel',logR,sub_add_cancel]
  refine Prod.ext ?_ rfl
  exact ((sub_eq_iff_eq_add.mp (h.pos_time hy)).symm.trans (h.clear i).hit_c.symm)

end Works

def offset (F : Frame) (i : Bool) (y : ℝ) :=
  F.logR (!i) (F.sum-y) - F.logR i y

theorem rev_offset (F : Frame) :
    F.offset (!i) (F.sum-y) = - F.offset i y := by
  rw [offset,offset,Bool.not_not,sub_sub_self,neg_sub]

namespace Works

private theorem transfer (u v : ℝ) (f : Disk) (a : Packet) :
    Real.exp (-(v-u)) • act (-u) f a = act (-v) f a := by
  rw [← act_scalar,act_act,add_zero,show -u + -(v-u) = -v by rarith]

theorem matching {i y} (h : F.Works) (hy : y ∈ F.span i) :
    F.bridge (!i) (F.sum-y) = (F.bridge i y).rev (F.offset i y) := by
  apply State.ext
  · rw [State.rev_q,qB,qB,← h.rev_state hy,q_rev]
  · rw [State.rev_k,kB,kB,← h.rev_state hy,k_rev,Complex.neg_re]
  · rw [State.rev_r,rB,rB,offset]; rarith
  · have w := h.x i y; rw [Point.x] at w
    rw [State.rev_l,lB,qB,← h.rev_state hy,q_rev,b_rev,Complex.neg_re,← div_div]
    congr 1
    rarith [w]
  · rw [State.rev_a,aB,bB,offset,transfer,h.rev_state hy]
  · rw [State.rev_b,bB,aB,offset,transfer,← h.rev_state hy,Phase.rev_rev,Bool.not_not]

end Works

/-! ## Smooth families of matched seeds -/

section

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Path (G : U → Frame) (x : U) : Prop where
  ev : ∀ᶠ u in 𝓝 x, (G u).Works
  par : ∀ i, ContDiffAt ℝ ∞ (fun u => (G u).par i) x
  seed : ∀ i, ContDiffAt ℝ ∞ (fun u => (G u).seed i) x

namespace Path

theorem const (x : U) (h : F.Works) : Path (fun _ => F) x :=
  ⟨.of_forall fun _ => h,fun _ => contDiffAt_const,fun _ => contDiffAt_const⟩

variable {G : U → Frame}

theorem comp {f : V → U} {v : V} (g : Path G (f v)) (c : ContDiffAt ℝ ∞ f v) :
    Path (G ∘ f) v :=
  ⟨c.continuousAt.eventually g.ev, fun j => (g.par j).comp _ c,
    fun j => (g.seed j).comp _ c⟩

variable {i y} {x : U} (g : Path G x) {r : U → ℝ}
include g

theorem works : (G x).Works := g.ev.self_of_nhds

theorem z_cd (i : Bool) (cr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun u => (G u).z i (r u)) x :=
  (g.works.all_time i (r x)).cd.comp (f := fun u => ((G u).seed i,r u)) x
    ((g.seed i).prodMk cr)

variable [Primaries]

theorem c_cd (i : Bool) : ContDiffAt ℝ ∞ (fun u => (G u).c i) x :=
  (g.works.clear i).cd.comp x (g.par i)

theorem hit_cd (i : Bool) : ContDiffAt ℝ ∞ (fun u => hit ((G u).par i)) x :=
  (g.works.clear i).hit_cd.comp (f := fun u => (G u).par i) x (g.par i)

theorem hit_fiber (i : Bool) (n : ℕ) : Fiber n (fun u => (hit ((G u).par i)).2.2) x :=
  ((g.works.clear i).hit_fiber n).comp (f := fun u => (G u).par i) ((g.par i).of_le (nat_le_inf n))

theorem pos_cd (i : Bool) (cr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun u => (G u).pos i (r u)) x := by
  have cy := (g.works.stable i (r x)).cdY.comp x (g.z_cd i cr)
  exact (g.c_cd i).sub (cd_re cy)

theorem seam_cd (i : Bool) : ContDiffAt ℝ ∞ (fun u => (G u).seam i) x :=
  g.pos_cd i contDiffAt_const

theorem sum_cd : ContDiffAt ℝ ∞ (fun u => (G u).sum) x :=
  (g.seam_cd false).add (g.seam_cd true)

theorem far_cd (i : Bool) : ContDiffAt ℝ ∞ (fun u => (G u).far i) x :=
  g.sum_cd.sub (g.c_cd (!i))

theorem mid_cd (i : Bool) : ContDiffAt ℝ ∞ (fun u => (G u).mid i) x :=
  ((g.c_cd i).add (g.far_cd i)).div_const 2

theorem interior (cr : ContinuousAt r x) (hr : r x ∈ (G x).span i) :
    ∀ᶠ u in 𝓝 x, r u ∈ (G u).span i :=
  ((g.c_cd i).continuousAt.eventually_lt cr hr.1).and
    (cr.eventually_lt (g.far_cd i).continuousAt hr.2)

/-- Uniform settling of phase as one approaches the horizon from inside. -/
theorem late {W : Set Phase} (hW : W ∈ 𝓝 (X (goal ((G x).par i))))
    (cr : ContinuousAt r x) (e : r x = (G x).c i) :
    ∀ᶠ u in 𝓝 x, r u ∈ (G u).span i → (G u).state i (r u) ∈ W := by
  have s := (g.works.good i).stable
  rw [← g.works.aim, ← s.last_eq] at hW
  obtain ⟨T,_,ev⟩ := s.late hW
  have lt := cr.eventually_lt (g.pos_cd i (contDiffAt_const (c := T))).continuousAt
    (e.trans_lt (g.works.lower i T))
  filter_upwards [g.ev,(g.seed i).continuousAt.eventually ev,lt] with u h l f
  exact fun hu => l.2 _ (((h.anti i).lt_iff_gt.mp
    ((h.pos_time hu).trans_lt f)).le)

variable [CompleteSpace U]

variable (cr : ContDiffAt ℝ ∞ r x) (hr : r x ∈ (G x).span i)
include cr hr

theorem time_cd : ContDiffAt ℝ ∞ (fun u => (G u).time i (r u)) x := by
  let t := (G x).time i (r x)
  let f (w : U × ℝ) := (G w.1).pos i w.2 - r w.1
  have cf : ContDiffAt ℝ ∞ f (x,t) :=
    ((g.comp (v := (x,t)) contDiffAt_fst).pos_cd i contDiffAt_snd).sub
      (cr.comp (x,t) contDiffAt_fst)
  obtain ⟨v,-,cv,ev,-⟩ := Pair.implicitScalar (by simp) cf
    ((g.works.deriv i t).sub_const (r x)) (g.works.tick_neg i t).ne
  refine cv.congr_of_eventuallyEq ?_
  filter_upwards [g.ev,ev] with u h e
  have et : (G u).pos i (v u) = r u :=
    sub_eq_zero.mp (e.trans (sub_eq_zero.mpr (g.works.pos_time hr)))
  exact et ▸ h.time_pos i (v u)

theorem state_cd : ContDiffAt ℝ ∞ (fun u => (G u).state i (r u)) x :=
  g.z_cd i (g.time_cd cr hr)

theorem logR_cd : ContDiffAt ℝ ∞ (fun u => (G u).logR i (r u)) x :=
  (g.hit_cd i).snd.fst.sub
    (cd_re ((g.works.st i (r x)).cdR.comp x (g.state_cd cr hr)))

theorem offset_cd : ContDiffAt ℝ ∞ (fun u => (G u).offset i (r u)) x :=
  (g.logR_cd (g.sum_cd.sub cr) ((G x).reflect hr)).sub (g.logR_cd cr hr)

theorem bridge_high (n : ℕ) :
    State.High n (fun u => (G u).bridge i (r u)) x := by
  have cs := g.state_cd cr hr
  have cs' := (hol_real (.of_forall diff_rev)).comp x cs
  have cq := cd_re cs.fst.fst
  have ck := cd_re ((hol_real (.of_forall diff_k)).comp x cs)
  have cb := cd_re cs.snd.fst
  have qpos : 0 < ((G x).state i (r x)).1.1.re := g.works.qp i _
  have cl := ((contDiffAt_const (c := (1:ℝ))).sub cb).div
    ((contDiffAt_const (c := (2:ℝ))).mul cq) (mul_ne_zero (by rarith) qpos.ne')
  have r := g.logR_cd cr hr
  have m := (g.works.st i _).cdM.comp x cs
  have m' := (g.works.st' i _).cdM.comp x cs'
  have a := act_cd le_rfl r.neg m.neg (g.hit_cd i).snd.snd
  have b := act_cd le_rfl r.neg m'.neg (g.hit_cd (!i)).snd.snd
  have d := State.cdMk cq ck r cl a b
  have le := nat_le_inf n
  have ha := act_fiber (r.neg.of_le le) (m.neg.of_le le) (g.hit_fiber i n)
  have hb := act_fiber (r.neg.of_le le) (m'.neg.of_le le) (g.hit_fiber (!i) n)
  exact State.High.of_ne (g.works.qp _ _).ne'
    (g.ev.mono fun _ h => (h.tight _ _).ok) (d.of_le le) ha hb

end Path
end

namespace Works

variable {i y} [Primaries] (h : F.Works)
include h

theorem run (hy : y ∈ F.span i) : State.Run (F.bridge i) y := by
  have hi := (Path.const y h).bridge_high (r := id) contDiffAt_id hy 2
  apply (h.tangent hy).bridge (by rw [h.projection]; exact h.st' _ _) hi
    (hit (F.par i)).2.1 (hit (F.par i)).2.2 (hit (F.par (!i))).2.2
  refine .of_forall fun t => ⟨h.clean _ _,?_,?_,?_⟩
  · rw [rB,logR,h.projection]
  · rw [h.projection,rB,aB,act_cancel']
  · rw [h.projection,rB,bB,act_cancel']

theorem offset_deriv (hy : y ∈ F.span i) :
    HasDerivAt (F.offset i) (1/(F.bridge i y).o.q) y := by
  have k := (((h.run (F.reflect hy)).point.dr).comp y
    ((hasDerivAt_id' y).const_sub _)).sub (h.run hy).point.dr
  refine k.congr_deriv ?_
  rw [h.matching hy, State.rev_l, Point.p]
  field_simp [(h.qp i y).ne']
  rarith

end Works

def bright (F : Frame) (i : Bool) := tail (F.bridge i (F.seam i))

namespace Works

variable {i y} (h : F.Works)
include h

theorem seam_span (i : Bool) : F.seam i ∈ F.span i := h.pos_span i 0

theorem bright_nice (i : Bool) : Nice (F.bright i) :=
  (act_nice _ _ _ (h.tight i _).ok.b).smul (Real.rpow_nonneg (abs_nonneg _) _)

theorem bright_occ (i : Bool) : occ (F.bright i) = prim (F.par (!i)) := by
  rw [bright,tail,occ_smul (Real.rpow_pos_of_pos (abs_pos.mpr (h.qp i _).ne') _).ne',
    act_occ,h.occ_b]

theorem profile [Primaries] (hy : y ∈ F.span i) :
    Profile (F.bridge i y) y (hit (F.par i)) (F.bright i) :=
  ⟨h.clean i y,h.bridge_head hy,
    fun _ => (segment (g := F.bridge i) (convex_Ioo ..) (fun t ht =>
      ⟨h.run ht,h.clean i t,(h.qp i t).ne'⟩) hy (h.seam_span i)).2,
    (h.clear i).hit_pos⟩

end Works

namespace Path

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {G : U → Frame} {x : U} (g : Path G x)
    [Primaries]
include g

theorem bright_cd : ContDiffAt ℝ ∞ (fun u => (G u).bright i) x :=
  (tail_cd (g.works.clean i _).stable (g.works.qp i _).ne').comp x
    (f := fun u => (G u).bridge i ((G u).seam i))
    (contDiffAt_infty.mpr (fun n => (g.bridge_high (g.seam_cd i) (g.works.seam_span i) n).cd))

theorem bright_fiber (n : ℕ) : Fiber n (fun u => (G u).bright i) x := by
  have h := g.bridge_high (g.seam_cd i) (g.works.seam_span i) n
  exact tail_fiber h.cd (g.works.clean i _).stable (g.works.qp i _).ne' h.b

end Path

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
