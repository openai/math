module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# The phase needle

We recover an intrinsic phase-gradient in the virtual chart, using
the characterization of peeled rays in cell addresses.

Despite possible rough dependence of recurrence inputs, each half
solution depends C¹ on its endpoint: we have Lipschitz dependence,
and recover from an address by working backward.

The next step will be to analyze convergence without assuming any
uniformity in this slot description.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Hb Filter Set Ultra Recur
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Calm (x : E) (g : E → F) := (fun y => g y - g x) =O[𝓝 x] (fun y => y - x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Calm.cont {x : E} {g : E → F} (h : Calm x g) : ContinuousAt g x :=
  tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto <| tendsto_sub_nhds_zero_iff.mpr tendsto_id)

omit [NormedSpace ℝ E] in
theorem Calm.map {x : E} {g : E → F} (h : Calm x g) {f : F → G}
    (hf : ContDiffAt ℝ 1 f (g x)) : Calm x (fun y => f (g y)) :=
  ((hf.differentiableAt one_ne_zero).isBigO_sub.comp_tendsto h.cont).trans h

theorem Calm.section_cd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : F → E} {g : E → F} {x} (hg : Calm x g) (hf : ContDiffAt ℝ 1 f (g x))
    (fd : Module.finrank ℝ F = Module.finrank ℝ E)
    (hi : ∀ᶠ y in 𝓝 x, f (g y) = y) : ContDiffAt ℝ 1 g x := by
  let L := fderiv ℝ f (g x)
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have d : HasFDerivAt (L ∘ g) (ContinuousLinearMap.id ℝ E) x := by
    rw [hasFDerivAt_iff_isLittleO]
    apply (((hd.isLittleO.comp_tendsto hg.cont).trans_isBigO hg).neg_left).congr'
    · filter_upwards [hi] with y hy
      simp [L,hy,hi.self_of_nhds]
    · exact .rfl
  have h : Function.Surjective L.toLinearMap := by
    intro v
    have t := d.lim v (c := id) (tendsto_atTop_mono le_abs_self tendsto_id)
    apply L.toLinearMap.range.closed_of_finiteDimensional.mem_of_tendsto t
    filter_upwards with z
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨_,rfl⟩ ⟨_,rfl⟩)
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let T := (LinearEquiv.ofBijective L.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mpr h,h⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt f (T : F →L[ℝ] E) (g x) := hd
  have hc := hf.to_localInverse hd' one_ne_zero
  rw [hi.self_of_nhds] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [hi,hg.cont.eventually
    (hf.hasStrictFDerivAt' hd' one_ne_zero).eventually_left_inverse] with y hi e
  rw [hi] at e
  exact e.symm

end

variable (p : Board)

def path (r : Roll) (s : End) (x : Q) : Track := fun i => (p.ops r).half s 0 i x
def posn (r s n x) := spot s 0 (p.path r s x) n
def edgeN (r s n x) := join s (p.posn r s n x) (p.posn r s (n+1) x)
def dir (r s n x) := send r s (p.edgeN r s n x)
def st (r s n x) := p.c.seam r.g (p.dir r s n x)
def head (r s) := p.st r s 0

structure Runs (r : Roll) (s : End) (x : Q) : Prop extends p.Good r where
  mem : x ∈ p.cone s

variable {p} {r : Roll} {s : End} {x : Q} {ι : Type} {l : Filter ι} {R : ι → Roll}

theorem Good.runs (h : p.Good r) (hx : x ∈ p.cone s) : p.Runs r s x := ⟨h,hx⟩

namespace Good
variable (h : p.Good r)
include h

theorem path_zero (s x) : p.path r s x 0 = x := h.recurs.half_self ..

theorem posn_zero (s x) : p.posn r s 0 x = x := by rw [posn,spot_zero,h.path_zero]

theorem sol (s x) : (p.ops r).Sol (tail s 0) (p.path r s x) := h.recurs.half_sol ..

theorem posn_calm (s n x) : Calm x (p.posn r s n) :=
  Asymptotics.isBigO_iff.mpr ⟨_,.of_forall fun _ => (h.recurs.half_lip (reach_mem ..) ..).trans
    (mul_right_comm ..).le⟩

end Good

theorem cd_join (s : End) {k} :
    ContDiff ℝ k (fun z : Q × Q => join s z.1 z.2) := by
  cases s
  · exact contDiff_fst.prodMk contDiff_snd.snd
  · exact contDiff_snd.prodMk contDiff_fst.snd

namespace Runs
variable (h : p.Runs r s x)
include h

theorem eventually : ∀ᶠ y in 𝓝 x, p.Runs r s y :=
  ((p.cone_open s).eventually_mem h.mem).mono fun _ => h.toGood.runs

theorem trail : ∃ c, p.Trail r s 0 (p.path r s x) c ∧
    signed s x.1 ≤ 2 * signed s (c 0).1 := by
  simpa only [h.path_zero] using h.toGood.trail (h.sol s x) (by rw [h.path_zero]; exact h.mem)

theorem orbit : p.Tail r s 0 (p.path r s x) :=
  let ⟨_,a,_⟩ := h.trail
  a.orbit

theorem based (n) : p.c.Based r.g (p.dir r s n x) := h.orbit.based n

theorem facing : p.c.Facing r.g (p.head r s x) := (h.based 0).facing_seam p.good

theorem peel [EndAPI] : Peeled r.G s r.e 0 (p.head r s x) :=
  let ⟨_,a,_⟩ := h.trail
  h.orbit.peel_iff.mpr a.slow

theorem dir_fst (n) : (p.dir r s n x).1 = r.z + p.posn r s n x := h.orbit.fst n

theorem loc (n) : p.Local (p.edgeN r s n x) := h.orbit.loc n

theorem grab_head : p.grab r (p.head r s x) = x :=
  (h.orbit.grab_eq 0).trans (h.posn_zero s x)

theorem head_calm : Calm x (p.head r s) := by
  have t (n) : Calm x (fun y => (p.posn r s n y,p.posn r s (n+1) y)) :=
    (h.posn_calm ..).prod_left (h.posn_calm ..)
  have tc : Calm x (p.dir r s 0) :=
    ((t 0).map (cd_join s).contDiffAt).map (h.cd_send s (h.loc 0))
  exact tc.map ((h.based 0).cd_seam p.good (VSeam.smooth_one ..))

end Runs

theorem head_unit (p : Board) (r s x) : normed (p.head r s x) = p.head r s x := normed_normed _

namespace Family

theorem posn (h : p.Family l R r) (s n) {X} (t : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => p.posn (R i) s n (X i)) l (𝓝 (p.posn r s n x)) :=
  h.varies.half (reach_mem ..) t

theorem edgeN (h : p.Family l R r) (s n) {X} (t : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => p.edgeN (R i) s n (X i)) l (𝓝 (p.edgeN r s n x)) :=
  tends_join s (h.posn s n t) (h.posn s _ t)

variable (h : p.Family l R r) (hx : x ∈ p.cone s) {X} (t : Tendsto X l (𝓝 x))
include h hx t

theorem dir (n) :
    Tendsto (fun i => p.dir (R i) s n (X i)) l (𝓝 (p.dir r s n x)) :=
  h.send s ((h.good.runs hx).loc n) (h.edgeN s n t)

theorem head :
    Tendsto (fun i => p.head (R i) s (X i)) l (𝓝 (p.head r s x)) :=
  ((h.good.runs hx).based 0).tends_seam p.good h.bg (h.dir hx t 0)

theorem runs : ∀ᶠ i in l, p.Runs (R i) s (X i) :=
  (h.ev.and (t.eventually ((p.cone_open s).eventually_mem hx))).mono fun _ e => e.1.runs e.2

theorem bundle [EndAPI] {Y}
    (hy : ∀ᶠ i in l, normed (Y i) = p.head (R i) s (X i)) :
    Bundle p.c.p s l (fun i => (R i).G) (fun _ => 0) Y r.e := by
  intro U hU
  have he : ∀ᶠ z in l ×ˢ atTop, p.st (R z.1) s z.2 (X z.1) ∈ U :=
    (h.reindex tendsto_fst).late
      (tendsto_fst.eventually ((h.runs hx t).mono fun _ a => a.orbit)) tendsto_snd hU
  obtain ⟨A,ha,B,hb,hs⟩ := mem_prod_iff.mp he
  obtain ⟨N,hn⟩ := eventually_atTop.mp hb
  refine ⟨signed s (s.reach 0 N),?_⟩
  filter_upwards [ha, h.runs hx t, hy] with i hi g eq j hj
  have hj' : s.later _ _ := hj
  obtain ⟨n,rfl⟩ := ((s.later_reach 0 N).trans hj').exists_reach
  rw [←lives_normed,←pRay_normed,eq]
  obtain ⟨hw,hv⟩ := g.orbit.go n
  exact ⟨hw.lives,hv.symm ▸ hs (a := (i,n)) ⟨hi,hn n ((s.reach_mono _).mp hj')⟩⟩

end Family

variable (p)

/-- One pinned cell; it doesn't matter which one. -/
def disk (r : Roll) := Classical.epsilon (r.pinned p.c)

structure Read (r : Roll) (s : End) (x : Q) (c : Cell) (a : Address) : Prop
    extends a.Valid c p.c.p r.G s where
  time : a.x.1 = 0
  direction : a.direction c p.c.p r.G s = p.head r s x

def addr (r s x) := Classical.epsilon (p.Read r s x (p.disk r))
def value (r s x) := (p.addr r s x).value (p.disk r) p.c.p s 0
def load (r s x) := (p.addr r s x).loaded (p.disk r) p.c.p r.G s 0

variable {p}

theorem Good.disk (h : p.Good r) : r.pinned p.c (p.disk r) := Classical.epsilon_spec h.pin

section
variable [EndAPI] {c : Cell} {a b : Address}

namespace Runs
variable (h : p.Runs r s x)
include h

theorem exists_read (hc : r.pinned p.c c) : ∃ a, p.Read r s x c a := by
  obtain ⟨i,hi,he⟩ := (h.peel.late_valid ⟨hc.1,hc.2⟩).exists
  exact ⟨_,hi,rfl,he.trans (p.head_unit ..)⟩

theorem addr : p.Read r s x (p.disk r) (p.addr r s x) :=
  Classical.epsilon_spec (h.exists_read h.disk)

variable [TransferAPI]

theorem agrees (ha : p.Read r s x (p.disk r) a) :
    p.value r s x = a.value (p.disk r) p.c.p s 0 ∧
    p.load r s x = a.loaded (p.disk r) p.c.p r.G s 0 := by
  obtain ⟨d,g⟩ := h.disk.1.transfer h.disk.1 rfl 1 (by simp)
  have ge := (g.agreement ⟨ha.toValid,ha.toValid,rfl,rfl⟩).value
  have m := g.agreement ⟨h.addr.toValid,ha.toValid,h.addr.time.trans ha.time.symm,
    h.addr.direction.trans ha.direction.symm⟩
  exact ⟨add_right_cancel (m.value.symm.trans ge),m.loaded⟩

end Runs

variable [CellAPI]

namespace Runs
variable (h : p.Runs r s x)
include h

theorem props : (p.addr r s x).Properties (p.disk r) p.c.p r.G s :=
  h.disk.1.valid.facts.good h.addr.good

omit [CellAPI] in
theorem onClock : (p.disk r).win.onClock s 0 (p.addr r s x).x.2.1 :=
  h.addr.onClock ⟨le_rfl,h.disk.1.valid.chart.bound.le⟩

theorem norm_load : normed (p.load r s x) = p.head r s x :=
  (h.props.normed_loaded h.onClock).trans h.addr.direction

theorem facing_load : p.c.Facing r.g (p.load r s x) := by
  rw [←VSeam.facing_normed,h.norm_load]
  exact h.facing

variable [TailAPI]

theorem patch :
    ∃ A : Q → ℝ × Wing, A x = (p.addr r s x).x ∧ ContDiffAt ℝ 1 A x ∧
      ∀ᶠ y in 𝓝 x, p.Read r s y (p.disk r) ⟨(p.addr r s x).i,A y⟩ := by
  let c := p.disk r
  let i := (p.addr r s x).i
  let A (y) := c.decode p.c.p r.G s i 0 (p.head r s y)
  have hb := (h.toGood.family (𝓝 x)).bundle h.mem tendsto_id
    (.of_forall fun y => p.head_unit r s y)
  rw [←h.disk.2] at hb
  have hy := (h.disk.1.local_bundle h.addr.toValid hb (h.addr.time ▸ tendsto_const_nhds)
    (by simpa only [ContinuousAt,head_unit,h.addr.direction] using h.head_calm.cont)).2
  have he : A x = p.addr r s x := by
    simpa only [h.addr.time,h.addr.direction] using h.props.decode
  refine ⟨fun y => (A y).x,congrArg Address.x he,?_,hy.mono fun _ hy =>
    ⟨hy.1,rfl,hy.2.trans (p.head_unit ..)⟩⟩
  let b (y) := (A y).x.2
  have hc : Calm x b := by
    have hd := h.props.cd_decode
    rw [h.addr.time,h.addr.direction] at hd
    exact h.head_calm.map ((hd.comp (p.head r s x) (contDiffAt_const.prodMk contDiffAt_id)).snd)
  let d (z : Wing) := (Address.mk i (0,z)).direction c p.c.p r.G s
  have hd : ∀ᶠ y in 𝓝 x, d (b y) = p.head r s y :=
    hy.mono fun _ hy => hy.2.trans (p.head_unit ..)
  have dc : ContDiffAt ℝ 1 d (b x) := by
    refine ContDiffAt.comp (g := fun u => (Address.mk i u).direction c p.c.p r.G s) _
      ?_ (contDiffAt_const.prodMk contDiffAt_id)
    change ContDiffAt _ _ _ (A x).x
    rw [he]
    exact h.props.cd_direction
  have cg : ContDiffAt ℝ 1 (p.grab r) (d (b x)) := by
    rw [hd.self_of_nhds]
    exact (h.facing.cd_chart p.good (VSeam.smooth_one ..)).fst.sub contDiffAt_const
  change ContDiffAt ℝ 1 (fun y => (0,b y)) x
  refine contDiffAt_const.prodMk (hc.section_cd (cg.comp _ dc) (by simp [Q,Wing,Side,V]) ?_)
  filter_upwards [hd,h.eventually] with y he gy
  exact (congrArg (p.grab r) he).trans gy.grab_head

variable [TransferAPI]

theorem cd_load : ContDiffAt ℝ 1 (p.load r s) x := by
  obtain ⟨A,he,hc,hy⟩ := h.patch
  have d := h.props.cd_loaded h.onClock
  rw [← he] at d
  exact (d.comp x hc).congr_of_eventuallyEq ((h.eventually.and hy).mono fun _ g => (g.1.agrees g.2).2)

theorem action :
    ContDiffAt ℝ 1 (p.value r s) x ∧ ∀ v,
      fderiv ℝ (p.value r s) x v = taut (p.load r s x) (fderiv ℝ (p.load r s) x v) := by
  obtain ⟨A,he,hc,hy⟩ := h.patch
  let a := p.addr r s x
  let f (z) := (Address.mk a.i z).value (p.disk r) p.c.p s 0
  let g (z) := (Address.mk a.i z).event (p.disk r) p.c.p r.G s
  have fe : p.value r s =ᶠ[𝓝 x] f ∘ A := (h.eventually.and hy).mono fun _ u => (u.1.agrees u.2).1
  have ge : g ∘ A =ᶠ[𝓝 x] fun y => tx 0 (p.load r s y).1 := by
    filter_upwards [h.eventually,hy] with y u v
    change tx _ _ = _
    rw [v.time,v.direction,←u.norm_load]
    rfl
  have cf : ContDiffAt ℝ 1 f (A x) := by
    rw [he]
    exact contDiffAt_const.mul ((((h.disk.1.valid.chart.reg.cd_clock h.onClock).of_le
      (by decide : (1:ℕ∞ω) ≤ 5)).comp (f := fun z => z.2.1) a.x contDiffAt_snd.fst).add
        (contDiffAt_const (c := (a.i:ℝ))))
  have cg : ContDiffAt ℝ 1 g (A x) := he.symm ▸ h.props.cd_event
  refine ⟨(cf.comp x hc).congr_of_eventuallyEq fe,fun v => ?_⟩
  have dt := (txCLE 3).hasFDerivAt.comp x ((hasFDerivAt_const (c := (0:ℝ)) x).prodMk
    (h.cd_load.differentiableAt_one.hasFDerivAt.fst))
  have ev : fderiv ℝ (g ∘ A) x v = tx 0 (fderiv ℝ (p.load r s) x v).1 :=
    DFunLike.congr_fun (dt.congr_of_eventuallyEq ge).fderiv v
  rw [fderiv_comp x cg.differentiableAt_one hc.differentiableAt_one,he] at ev
  rw [fe.fderiv_eq,fderiv_comp x cf.differentiableAt_one hc.differentiableAt_one,he]
  refine (h.props.pull h.onClock _).symm.trans ?_
  change _ ⬝ᵥ ((fderiv ℝ g _).comp _ v) = _
  rw [ev,dot_tx_zero,cov,sp_wav]
  rfl

omit [TransferAPI] [TailAPI] in
theorem chart_load : p.c.chart r.g (p.load r s x) = p.dir r s 0 x := by
  rw [←VSeam.chart_normed,h.norm_load]
  exact (h.based 0).chart_seam p.good

theorem cd_dir (n) : ContDiffAt ℝ 1 (p.dir r s n) x := by
  induction n with
  | zero =>
    exact ((h.facing_load.cd_chart p.good (VSeam.smooth_one ..)).comp _ h.cd_load).congr_of_eventuallyEq
      (h.eventually.mono fun _ g => g.chart_load.symm)
  | succ n ih =>
    exact (((h.orbit.flight n).pass.cd_pass p.good (VSeam.smooth_one ..) (VSeam.smooth_one ..)).comp
      (f := p.dir r s n) _ ih).congr_of_eventuallyEq
        (h.eventually.mono fun _ g => (g.orbit.flight n).next.symm)

theorem cd_posn (n) : ContDiffAt ℝ 1 (p.posn r s n) x :=
  ((h.cd_dir n).fst.sub (contDiffAt_const (c := r.z))).congr_of_eventuallyEq
    (h.eventually.mono fun _ g => by dsimp only; rw [g.dir_fst,add_sub_cancel_left])

end Runs
end

variable (p)

/-- Pullback of the cut contact form to section. -/
def α (d : Phase) : Q →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _ -
  (dotProductB d.2).comp (ContinuousLinearMap.snd _ _ _)

def mulN (r s n x) := multiplier r s (p.edgeN r s n x)
def M (r s n x) := ∏ i ∈ Finset.range n, p.mulN r s i x
def lamp (r s x) := p.c.omega r.g (p.load r s x)

theorem α_apply (d v) : α d v = v.1 - d.2 ⬝ᵥ v.2 := rfl

theorem cont_α : Continuous α :=
  continuous_const.sub (((dotProductB (n := Fin 2)).continuous.comp
    (continuous_snd (X := Q))).clm_comp continuous_const)

@[simp] theorem M_zero (r s x) : p.M r s 0 x = 1 := Finset.prod_range_zero _
theorem M_succ (r s n x) : p.M r s (n+1) x = p.M r s n x * p.mulN r s n x :=
  Finset.prod_range_succ ..

variable {p}

namespace Runs
variable (h : p.Runs r s x)
include h

theorem flight (n) : p.Flight r s (p.dir r s n x) (p.dir r s (n+1) x) (p.mulN r s n x) :=
  h.orbit.flight n

theorem mul_pos (n) : 0 < p.mulN r s n x :=
  inv_pos.mp ((h.flight n).freq ▸ (h.flight n).pass.freq_pos)
theorem M_pos (n) : 0 < p.M r s n x := Finset.prod_pos fun _ _ => h.mul_pos _

variable [EndAPI] [CellAPI]

theorem lamp_pos : 0 < p.lamp r s x := h.facing_load.omega_pos

theorem load_eq :
    p.load r s x = rescale (p.lamp r s x) (p.c.state r.g (p.dir r s 0 x)) := by
  rw [←h.chart_load]
  exact h.facing_load.rescale_state.symm

variable [TailAPI] [TransferAPI]

theorem α_dir (n v) :
    Hb.pair (p.dir r s n x) (fderiv ℝ (p.dir r s n) x v) =
      α (p.dir r s n x) (fderiv ℝ (p.posn r s n) x v) := by
  have ee := h.eventually.mono fun _ g => g.dir_fst n
  have d := ((h.cd_posn n).differentiableAt_one.hasFDerivAt.const_add r.z).congr_of_eventuallyEq ee
  exact congrArg (α (p.dir r s n x))
    (DFunLike.congr_fun ((h.cd_dir n).differentiableAt_one.hasFDerivAt.fst.unique d) v)

theorem pair_zero (v) :
    Hb.pair (p.dir r s 0 x) (fderiv ℝ (p.dir r s 0) x v) = α (p.dir r s 0 x) v := by
  rw [h.α_dir,show p.posn r s 0 = id from funext (h.posn_zero s),fderiv_id]
  rfl

theorem contact (n v) :
    α (p.dir r s n x) (fderiv ℝ (p.posn r s n) x v) =
      p.M r s n x * α (p.dir r s 0 x) v := by
  rw [←h.α_dir]
  induction n with
  | zero => rw [M_zero,one_mul,h.pair_zero]
  | succ n ih =>
    have d := ((h.flight n).pass.cd_pass p.good (VSeam.smooth_one ..)
      (VSeam.smooth_one ..)).differentiableAt_one
    have he := ((d.hasFDerivAt.comp x
      (h.cd_dir n).differentiableAt_one.hasFDerivAt).congr_of_eventuallyEq
        (h.eventually.mono fun _ g => (g.flight n).next.symm)).fderiv
    rw [he,ContinuousLinearMap.comp_apply,←(h.flight n).next,p.M_succ,mul_right_comm,←ih,
      ←(h.flight n).pass.contact p.good,(h.flight n).freq,mul_right_comm,
      inv_mul_cancel₀ (h.mul_pos n).ne',one_mul]

theorem grad :
    fderiv ℝ (p.value r s) x = p.lamp r s x • α (p.dir r s 0 x) := by
  have de := h.facing_load.cd_chart p.good (VSeam.smooth_one ..)
  have he := ((de.differentiableAt_one.hasFDerivAt.comp x
    h.cd_load.differentiableAt_one.hasFDerivAt).congr_of_eventuallyEq
      (h.eventually.mono fun _ g => g.chart_load.symm)).fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [h.action.2,←h.facing_load.contact_chart,smul_apply,
    ←h.pair_zero,he,h.chart_load]
  rfl

theorem cd_lamp : ContDiffAt ℝ 1 (p.lamp r s) x := by
  have hn : (p.load r s x).2 ≠ 0 := by
    rw [h.load_eq]
    exact smul_ne_zero h.lamp_pos.ne' (h.based 0).ne
  have hc := (contDiffAt_rad hn).comp (f := fun y => (p.load r s y).2) x
    h.cd_load.snd
  have hd := (contDiffAt_rad (h.based 0).ne).comp
    (f := fun y => (p.c.state r.g (p.dir r s 0 y)).2) x
    (((h.based 0).cd_state p.good (VSeam.smooth_one ..)).comp x (h.cd_dir 0)).snd
  apply (hc.div hd (rad_pos_iff.mpr (h.based 0).ne).ne').congr_of_eventuallyEq
  filter_upwards [h.eventually] with y g
  simp [g.load_eq,rescale,rad_smul,abs_of_pos g.lamp_pos,(rad_pos_iff.mpr (g.based 0).ne).ne']

end Runs

/-- Asymptotic frequency coefficient of all addresses. -/
def constant (p : Board) (r : Roll) :=
  (p.c.p / (p.disk r).pitch 0) / rad (p.c.state r.g (knot r)).2

namespace Runs
variable [CellAPI] [EndAPI] (h : p.Runs r s x)
include h

theorem reaches (n) : Lives r.G 0 (p.load r s x) (p.time s n) :=
  lives_normed.mp (h.norm_load.symm ▸ (h.orbit.go n).1.lives)

theorem frequency (n) :
    ray r.G 0 (p.load r s x) (p.time s n) =
      rescale (p.lamp r s x / p.M r s n x) (p.c.state r.g (p.dir r s n x)) := by
  induction n with
  | zero =>
    rw [time_zero,ray_self,M_zero,div_one]
    exact h.load_eq
  | succ n ih =>
    have f := h.flight n
    rw [←(h.reaches n).comp (h.reaches _),ih,ray_rescale (div_pos h.lamp_pos (h.M_pos n)),
      (h.step_echo f.pass.step n).2.2,f.pass.actual,f.freq,f.next,←rescale_mul,M_succ,
      div_mul_eq_div_div,div_eq_mul_inv _ (p.mulN ..)]

omit [CellAPI] [EndAPI] in
theorem dir_tends : Tendsto (fun n => p.dir r s n x) atTop (𝓝 (knot r)) := by
  have hx := h.orbit.tends_spot
  have ht : Tendsto (fun n => p.edgeN r s n x) atTop (𝓝 0) :=
    join_zero s ▸ tends_join s hx (hx.comp (tendsto_add_atTop_nat 1))
  rw [←h.send_zero s]
  exact (h.cd_send s p.local_zero).continuousAt.tendsto.comp ht

omit [EndAPI] in
theorem ratio_pos : 0 < p.c.p / (p.disk r).pitch 0 :=
  div_pos p.good.pos (h.disk.1.valid.facts.pitch_pos (by
    rw [norm_zero]
    exact h.disk.1.valid.chart.pos.le))

omit [EndAPI] in
theorem constant_pos : 0 < p.constant r := div_pos h.ratio_pos (rad_pos_iff.mpr h.base.ne)

variable [TailAPI]

theorem lamp_limit :
    Tendsto (fun n => ((s.reach 0 n : ℝ)^2)⁻¹ * (p.lamp r s x / p.M r s n x))
      atTop (𝓝 (p.constant r)) := by
  have ta := (h.disk.1.tail.peeled h.addr.toValid).frequency
  rw [h.addr.time,←s.map_reach 0,tendsto_map'_iff] at ta
  have tn := (continuous_rad.tendsto _).comp ta
  rw [rad_smul,h.disk.1.valid.facts.unit,abs_of_pos h.ratio_pos,mul_one] at tn
  have td := (continuous_rad.tendsto _).comp
    ((h.base.cd_state p.good (VSeam.smooth_one ..)).continuousAt.tendsto.comp h.dir_tends).snd_nhds
  refine (tn.div td (rad_pos_iff.mpr h.base.ne).ne').congr (fun n => ?_)
  change rad (_ • (ray r.G _ (p.load r s x) (p.time s n)).2) /
    rad (p.c.state r.g (p.dir r s n x)).2 = _
  rw [h.frequency,rescale]
  rw [rad_smul,rad_smul,abs_of_nonneg (by positivity),
    abs_of_pos (div_pos h.lamp_pos (h.M_pos n)),←mul_assoc,
    mul_div_cancel_right₀ _ (rad_pos_iff.mpr (h.based n).ne).ne']

open Real in
theorem log_ratio {y} (g : p.Runs r s y) :
    Tendsto (fun n => log (p.M r s n x) - log (p.M r s n y))
      atTop (𝓝 (log (p.lamp r s x) - log (p.lamp r s y))) := by
  have t := (g.lamp_limit.log g.constant_pos.ne').sub (h.lamp_limit.log h.constant_pos.ne')
  rw [sub_self] at t
  apply tendsto_sub_nhds_zero_iff.mp (t.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hz : (s.reach 0 n : ℝ) ≠ 0 := by
    exact_mod_cast show s.reach 0 n ≠ 0 by cases s <;> simp [End.reach,hn.ne']
  rw [log_mul (by positivity) (div_pos g.lamp_pos (g.M_pos n)).ne',
    log_mul (by positivity) (div_pos h.lamp_pos (h.M_pos n)).ne',
    log_div g.lamp_pos.ne' (g.M_pos n).ne',log_div h.lamp_pos.ne' (h.M_pos n).ne']
  abel

end Runs

theorem Good.posn_posn (h : p.Good r) (s m n x) :
    p.posn r s m (p.posn r s n x) = p.posn r s (n+m) x := by
  have e (m) : s.reach 0 m + s.reach 0 n = s.reach 0 (n+m) := by
    cases s <;> simp [End.reach]
    abel
  have sol' : (p.ops r).Sol (tail s 0) (fun i => p.path r s x (i+s.reach 0 n)) :=
    (h.sol s x).shift ⟨fun _ => rfl,fun _ => rfl⟩ (by
      intro i hi
      obtain ⟨m,rfl⟩ := (mem_tail_iff.mp hi).exists_reach
      rw [e]; exact reach_mem ..)
  have eq := h.recurs.half_eq sol' (reach_mem s 0 m)
  rw [zero_add,e] at eq
  exact eq

theorem Good.head_posn (h : p.Good r) (s n x) :
    p.head r s (p.posn r s n x) = p.st r s n x := by
  simp only [head,st,dir,edgeN,h.posn_posn,Nat.add_zero]

theorem Runs.next_cone (h : p.Runs r s x) :
    ∃ n, p.time s n ≠ 0 ∧ p.posn r s n x ∈ p.cone s := by
  obtain ⟨_,ht,_⟩ := h.trail
  have he := ht.late
  rw [←s.map_reach 0, eventually_map] at he
  obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨n, mul_ne_zero (Int.cast_ne_zero.mpr ?_) p.good.pos.ne', g⟩
  cases s <;> simp [End.reach,hn.ne']

theorem Runs.jump [EndAPI] [CellAPI] [TransferAPI] (h : p.Runs r s x)
    {n} (hn : p.posn r s n x ∈ p.cone s) :
    p.value r s x - p.value r s (p.posn r s n x) = p.time s n := by
  let b := (p.addr r s x).atTime (p.time s n)
  obtain ⟨ha,hb⟩ := h.orbit.go n
  obtain ⟨hc,hd⟩ := h.props.time (t := p.time s n)
    (by rw [h.addr.time,h.addr.direction]; exact ha.lives)
  obtain ⟨he,hf,-⟩ := (h.disk.1.valid.facts.good hc).echo h.disk.1.per (-s.reach 0 n)
  rw [h.addr.time,h.addr.direction] at hd
  have hr : p.Read r s (p.posn r s n x) (p.disk r) (b.echo p.c.p (-s.reach 0 n)) := by
    refine ⟨⟨he,h.addr.sign⟩,?_,?_⟩
    · simp [b,Address.echo,Address.atTime,time]
    · rw [h.head_posn]
      exact hf.trans (hd.trans hb)
  rw [((h.toGood.runs hn).agrees hr).1]
  simp only [value,b,Address.value,Address.atTime,Address.echo,Int.cast_add,Int.cast_neg,time]
  ring

/-! ## The port -/

variable (p)

def anchor (s) := Classical.epsilon (· ∈ p.cone s)

def locate (r : Roll) (y : V 3) := p.c.cut.coord y - r.z
def tip (r s x) := p.c.cut.ofChart (p.dir r s 0 x)
def needle (r s x) := p.lamp r s x • (p.tip r s x).2
def val (r s x) := p.value r s x - p.value r s (p.anchor s)

def dock : Port where
  cone r s := p.locate r ⁻¹' p.cone s
  pp r s := p.val r s ∘ p.locate r
  kk r s := p.needle r s ∘ p.locate r

theorem anchor_mem (s) : p.anchor s ∈ p.cone s := by
  refine Classical.epsilon_spec (p := (· ∈ p.cone s)) ?_
  refine ⟨(signed s (p.height/2),0),?_⟩
  simp only [cone,mem_ofPred_eq,norm_zero,show signed s (signed s (p.height/2)) = p.height/2 by
    cases s <;> simp [signed]]
  have := p.height0
  have := p.S.C0
  exact ⟨half_lt_self (by positivity), by positivity⟩

theorem cd_locate (r) : ContDiff ℝ ∞ (p.locate r) :=
  p.good.coord.sub contDiff_const

theorem cd_ofChart : ContDiff ℝ ∞ p.c.cut.ofChart := by
  apply contDiff_iff_contDiffAt.mpr
  intro d
  have ht := Cut.tends_fixed (l := pure ()) (a := (0 : ℝ)) (x := p.c.cut.space d.1)
    p.good.coord.contDiffAt p.good.space.contDiffAt
  exact (Cut.Tends.ofChart (n := ∞) ht (p.good.cut.there d.1)).contDiffAt.comp d
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

variable {p} {y : V 3}

namespace Good

variable (h : p.Good r)
include h

variable (hy : y ∈ p.dock.cone r s)
include hy

theorem run : p.Runs r s (p.locate r y) := h.runs hy

theorem tip_fst : p.c.cut.space (p.dir r s 0 (p.locate r y)).1 = y := by
  rw [(h.run hy).dir_fst,h.posn_zero,locate,add_sub_cancel,(p.good.cut.here y).eq]

theorem virtual_eq :
    (y,p.dock.kk r s y) = rescale (p.lamp r s (p.locate r y)) (p.tip r s (p.locate r y)) :=
  Prod.ext (h.tip_fst hy).symm rfl

variable [EndAPI] [CellAPI]

theorem backward : Through r.g p.c.U p.c.τ (y,p.dock.kk r s y) 0 := by
  rw [h.virtual_eq hy,through_rescale (h.run hy).lamp_pos]
  exact (h.run hy).based 0

theorem aim : p.dock.aim p.c r s y = p.load r s (p.locate r y) := by
  rw [Port.aim,h.virtual_eq hy,VSeam.bwd_rescale (h.run hy).lamp_pos,(h.run hy).load_eq]
  rfl

theorem norm_aim : normed (p.dock.aim p.c r s y) = p.head r s (p.locate r y) := by
  rw [h.aim hy]
  exact (h.run hy).norm_load

end Good

theorem Family.locate (h : p.Family l R r) {Y} (t : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => p.locate (R i) (Y i)) l (𝓝 (p.locate r y)) :=
  ((p.good.coord.continuous.tendsto _).comp t).sub h.pos

theorem Family.aim_bundle [EndAPI] [CellAPI] (h : p.Family l R r) {Y}
    (hy : y ∈ p.dock.cone r s) (t : Tendsto Y l (𝓝 y)) :
    Bundle p.c.p s l (fun i => (R i).G) (fun _ => 0)
      (fun i => p.dock.aim p.c (R i) s (Y i)) r.e :=
  h.bundle (x := p.locate r y) hy (h.locate t)
    ((h.runs hy (h.locate t)).mono fun _ g => g.toGood.norm_aim g.mem)

theorem Stay.head [EndAPI] {v} (h : p.Stay r (tail s 0) v) :
    p.head r s (p.grab r (v 0)) = v 0 := by
  have ee n : p.posn r s n (p.grab r (v 0)) = spot s 0 (p.holds r v) n :=
    h.recurs.half_eq h.sol (reach_mem ..)
  rw [Board.head,st,dir,edgeN,ee,ee]
  exact h.initial

variable [EndAPI] [CellAPI]

theorem Good.captures (h : p.Good r) {δ} (hr : p.Radius r δ) : Captures p.dock p.c δ r := by
  intro s e he
  let v (i : ℤ) := pRay r.G 0 e (i*p.c.p)
  have hs : p.Stay r (tail s 0) v :=
    h.ray_stay hr (fun i hi => he i (mem_tail_iff.mp hi))
  have eq : v 0 = normed e := by simp [v]
  refine ⟨through_normed.mp (eq ▸ (hs.near (mem_tail ..)).face.fwd),fun hy => ?_⟩
  have hd := hs.head
  rw [eq,grab,phase,VSeam.chart_normed] at hd
  exact (h.norm_aim hy).trans hd

theorem Family.capture (h : p.Family l R r) :
    ∃ δ > (0:ℝ), Captures p.dock p.c δ r ∧ ∀ᶠ i in l, Captures p.dock p.c δ (R i) :=
  let ⟨a,ha,e⟩ := h.good.radius
  let ⟨b,hb,f⟩ := h.radius
  ⟨min a b,lt_min ha hb,h.good.captures (e.mono (min_le_left ..)),
    (h.ev.and f).mono fun _ g => g.1.captures (g.2.mono (min_le_right ..))⟩

variable [TransferAPI]

theorem Good.realize (h : p.Good r) (s) {c} (hc : r.pinned p.c c) :
    ∃ d, Realizes p.dock p.c r s c d := by
  obtain ⟨d,g⟩ := h.disk.1.transfer hc.1 (h.disk.2.trans hc.2.symm) 1 (by simp)
  refine ⟨p.value r s (p.anchor s) + d,⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨a,ha⟩ := (h.run hy).exists_read hc
    exact ⟨a,ha.toValid,ha.time,ha.direction.trans (h.norm_aim hy).symm⟩
  · intro y a hy ha ht he
    have b := (h.run hy).addr
    rw [h.norm_aim hy] at he
    have e := g.agreement ⟨b.toValid,ha,b.time.trans ht.symm,b.direction.trans he.symm⟩
    rw [h.aim hy,←add_assoc]
    exact ⟨e.loaded.symm,by simp only [dock,Function.comp_apply,val,sub_add_cancel]; exact e.value⟩

variable [TailAPI]

theorem Runs.d_val (h : p.Runs r s x) :
    HasFDerivAt (p.val r s) (p.lamp r s x • α (p.dir r s 0 x)) x :=
  h.grad ▸ h.action.1.differentiableAt_one.hasFDerivAt.sub_const _

theorem Runs.cd_needle (h : p.Runs r s x) : ContDiffAt ℝ 1 (p.needle r s) x :=
  h.cd_lamp.smul (((p.cd_ofChart.of_le (by decide)).comp_contDiffAt x (h.cd_dir 0)).snd)

theorem Good.sound (h : p.Good r) (s) : Sound p.dock p.c r s where
  op := (p.cone_open s).preimage (p.cd_locate r).continuous
  backward hy := h.backward hy
  tail hy t ht := by
    rw [←through_normed,h.norm_aim hy]
    exact (h.run hy).orbit.ray ht
  cd hy := (h.run hy).cd_needle.comp _ ((p.cd_locate r).of_le (by decide)).contDiffAt
  diff hy := (h.run hy).d_val.differentiableAt.comp _ (((p.cd_locate r).differentiable
    (by decide)) _)
  grad {y} hy v := by
    have d := (((p.good.coord.differentiable (by decide)) y).hasFDerivAt.sub_const r.z)
    change fderiv ℝ (p.val r s ∘ p.locate r) y v = p.needle r s _ ⬝ᵥ _
    rw [((h.run hy).d_val.comp (f := p.locate r) y d).fderiv,needle,tip,smul_dotProduct,
      Cut.ofChart_dot,h.tip_fst hy]
    rfl
  realizes hc := h.realize s hc
  bundle hy := (h.family _).aim_bundle hy tendsto_id
  late he := (h.late he).mono fun _ hh => ⟨hh.1.fwd,hh.2⟩

/-! ## Reduction of convergence to a lamp-ratio problem -/

variable (p)

def light (r s) := p.lamp r s (p.anchor s)
def shade (r s x) := p.val r s x / p.light r s
def ratio (r s x) := p.lamp r s x / p.light r s
def paint (r s x) := p.ratio r s x • α (p.dir r s 0 x)

def RatioStable : Prop :=
  ∀ {ι : Type} {l : Filter ι} {R : ι → Roll} {r}, p.Family l R r →
    ∀ {s x} {X}, x ∈ p.cone s → Tendsto X l (𝓝 x) →
      Tendsto (fun i => p.ratio (R i) s (X i)) l (𝓝 (p.ratio r s x))

variable {p}

omit [TransferAPI] [TailAPI] in
theorem Good.light_pos (h : p.Good r) (s) : 0 < p.light r s :=
  (h.runs (p.anchor_mem s)).lamp_pos

theorem Runs.d_shade (h : p.Runs r s x) :
    HasFDerivAt (p.shade r s) (p.paint r s x) x := by
  rw [paint,ratio,div_eq_inv_mul,mul_smul]
  exact (h.d_val.const_smul (p.light r s)⁻¹).congr_of_eventuallyEq (.of_forall fun _ => div_eq_inv_mul ..)

namespace RatioStable
open SmoothBranching.Extensions
variable (hp : p.RatioStable) (h : p.Family l R r) (hx : x ∈ p.cone s) {X}
  (t : Tendsto X l (𝓝 x))
include hp h hx t

omit [EndAPI] [CellAPI] [TailAPI] [TransferAPI] in
theorem paint :
    Tendsto (fun i => p.paint (R i) s (X i)) l (𝓝 (p.paint r s x)) :=
  (hp h hx t).smul ((cont_α.tendsto _).comp (h.dir hx t 0))

theorem shade :
    Tendsto (fun i => p.shade (R i) s (X i)) l (𝓝 (p.shade r s x)) := by
  let a := p.anchor s
  have ta := p.anchor_mem s
  have e (d : ℝ) (hd : 0 < d) :
      ∀ᶠ i in l, ‖p.shade (R i) s (X i) - p.shade r s (X i)‖ ≤ d * ‖X i - a‖ := by
    have b : ∀ᶠ i in l, ∀ t ∈ Icc (0:ℝ) 1,
        let y := AffineMap.lineMap a (X i) t
        ‖p.paint (R i) s y - p.paint r s y‖ ≤ d := by
      apply isCompact_Icc.eventually_all
      intro z hz
      have hc := (p.cone_convex s).mapsTo_lineMap ta hx hz
      have tj : Tendsto (fun v => AffineMap.lineMap a (X v.1) v.2) (l ×ˢ 𝓝 z)
          (𝓝 (AffineMap.lineMap a x z)) :=
        tendsto_const_nhds.lineMap (t.comp tendsto_fst) tendsto_snd
      exact (((hp.paint (h.reindex tendsto_fst) hc tj).sub (hp.paint (h.good.family _) hc tj)).norm
        ).eventually (ge_mem_nhds (by simpa))
    filter_upwards [b,h.runs hx t] with i hi g
    have hs := (p.cone_convex s).segment_subset ta g.mem
    have hm := (convex_segment a (X i)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => ((g.toGood.runs (hs hy)).d_shade.sub
        (h.good.runs (hs hy)).d_shade).hasFDerivWithinAt)
      (C := d) (by
        intro y hy
        rw [segment_eq_image_lineMap] at hy
        obtain ⟨z,hz,rfl⟩ := hy
        exact hi z hz)
      (left_mem_segment ..) (right_mem_segment ..)
    simpa [a,Board.shade,Board.val] using hm
  have ee : (fun i => p.shade (R i) s (X i) - p.shade r s (X i)) =o[l] (fun i => X i - a) :=
    Asymptotics.isLittleO_iff.mpr e
  have tu := ee.norm_right.tendsto_zero_of_tendsto (t.sub_const a).norm
  simpa [Function.comp_def] using tu.add ((h.good.runs hx).d_shade.continuousAt.tendsto.comp t)

omit hx t in
theorem light (s) :
    Tendsto (fun i => p.light (R i) s) l (𝓝 (p.light r s)) := by
  have ha := p.anchor_mem s
  obtain ⟨n,hn,hc⟩ := (h.good.runs ha).next_cone
  have tp := h.posn s n (tendsto_const_nhds (x := p.anchor s))
  have e {u} (g : p.Runs u s (p.posn u s n (p.anchor s))) :
      p.shade u s (p.posn u s n (p.anchor s)) = - p.time s n / p.light u s := by
    rw [Board.shade,Board.val,← (g.toGood.runs ha).jump g.mem,neg_sub]
  have ts := hp.shade h hc tp
  rw [e (h.good.runs hc)] at ts
  have hn' := neg_ne_zero.mpr hn
  have t' := (tendsto_const_nhds (x := -p.time s n)).div ts
    (div_ne_zero hn' (h.good.light_pos s).ne')
  rw [div_div_cancel₀ hn'] at t'
  refine t'.congr' ((h.runs hc tp).mono fun _ g => ?_)
  simp only [Pi.div_apply,e g,div_div_cancel₀ hn']

theorem lamp :
    Tendsto (fun i => p.lamp (R i) s (X i)) l (𝓝 (p.lamp r s x)) := by
  have t' := (hp h hx t).mul (hp.light h s)
  unfold Board.ratio at t'
  rw [div_mul_cancel₀ _ (h.good.light_pos s).ne'] at t'
  exact t'.congr' (h.ev.mono fun _ g => div_mul_cancel₀ _ (g.light_pos s).ne')

theorem val :
    Tendsto (fun i => p.val (R i) s (X i)) l (𝓝 (p.val r s x)) := by
  have t' := (hp.shade h hx t).mul (hp.light h s)
  unfold Board.shade at t'
  rw [div_mul_cancel₀ _ (h.good.light_pos s).ne'] at t'
  exact t'.congr' (h.ev.mono fun _ g => div_mul_cancel₀ _ (g.light_pos s).ne')

theorem needle :
    Tendsto (fun i => p.needle (R i) s (X i)) l (𝓝 (p.needle r s x)) :=
  (hp.lamp h hx t).smul (((p.cd_ofChart.continuous.tendsto _).comp (h.dir hx t 0)).snd_nhds)

omit hx t in
theorem converges (hy : y ∈ p.dock.cone r s) {Y} (ty : Tendsto Y l (𝓝 y)) :
    Converges p.dock p.c l R r s Y y := by
  have tk := hp.needle h hy (h.locate ty)
  refine ⟨(h.runs hy (h.locate ty)).mono (fun _ g => g.mem),
    hp.val h hy (h.locate ty),tk,?_,h.aim_bundle hy ty⟩
  exact (h.bg (h.good.backward hy) (ty.prodMk_nhds tk)).1

end RatioStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board
