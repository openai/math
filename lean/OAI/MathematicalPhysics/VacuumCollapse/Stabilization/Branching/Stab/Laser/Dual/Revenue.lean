module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamNear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.SourceTip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

open scoped Names

open_stabilization_methods

/-!
# Back from spacetime prices to Cauchy data

We localize the earnings using a short-time transition. The whole
transition is away from the red curve (finite speed); we may also
throw away the part in the strict exterior (short lifetime).
-/
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Theater
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast _root_.ContDiff

variable {e : Cal.Env} {N : Theater e}

open Life Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

variable [Cusp.Engine] [Tracks]

variable {a b z : ℝ} {U H : Set (V 4)}

/-- All Cauchy inputs for a neighborhood of the source lie in U. -/
def Gate (N : Theater e) (a : ℝ) (U H : Set (V 4)) : Prop :=
  Ev (∀ y ∈ H, ∀ x, x 0 = a →
    (Lor.ofSlice N.τ.I).Causal {x | x ∈ N.R.chamber ∧ x 0 ∈ Icc a N.P} x y → x ∈ U)

section
variable [Lor.PathTheory] (g : N.Stage)
include g

open SmoothBranching.Bichar in
lemma Stage.synchronous {x y} (h : N.caus x y) (he : x 0 = y 0) : x = y := by
  unfold caus at h
  rw [← g.chamber_eq] at h
  let S := {x | Regular N.R.g x}
  have sub : N.R.chamber ⊆ S := fun x hx =>
    g.ok.setting.setup.reg x (by rw [Geometry.tube_univ]; exact hx)
  have hs : ∀ x ∈ S, Sliced (N.R.g x) := fun _ h => Regular.sliced h
  have reg := Lor.regular_ofSlice hs (isOpen_iff_mem_nhds.mpr fun _ h => Regular.eventually h)
    (fun _ h => (Regular.cd h).contDiffWithinAt)
  by_contra n
  exact ((h.mono sub).temporal_lt reg.toGoodOn (Lor.temporalOn_ofSlice hs) n).ne he

lemma Stage.gate (L : ClosedLight) (hu : U ∈ 𝓝 (N.src a)) :
    ∃ H ∈ 𝓝 (N.src a), N.Gate a U H := by
  refine exists_set_of_near _ ?_
  intro y ny
  refine ev_forall.mpr fun x => ev_imp.mpr fun e => ev_imp.mpr fun c => ?_
  obtain ⟨p,_,np⟩ := (g.compact a N.P).exists_near (c.mono fun c => c.left_mem)
  have t : p 0 = a := tendsto_nhds_unique
    (np.map_nhds (continuous_apply 0).continuousAt)
    (tendsto_const_nhds.congr' (e.mono Eq.symm))
  have h := g.synchronous (g.limit_light L (g.compact ..) (fun _ h => h.1) np ny c) t
  exact np.mem (h ▸ hu)

end

variable {s : Hy (Song e.θ)}

structure Fallow (N : Theater e) (a z : ℝ) (H : Set (V 4)) (s : Hy (Song e.θ)) : Prop where
  solo : N.Solo (Icc a z) (till e.θ) s
  ap : a < N.P
  pz : N.P ≤ z
  slots : Ev (s.slots a = 0)
  gone : Ev (∀ x ∈ H, x ∈ closure N.wedge → x 0 ∈ Icc a N.P → s.u.uncurry x = 0)

variable [MoldAPI] [MoldStencilAPI]

section
variable [LawAPI]

lemma Solo.awake [NearAPI] (g : N.Stage)
    (hs : N.Solo (Icc a z) (till e.θ) s) (az : a < z)
    (u : IsOpen U) (hu : N.src a ∈ U)
    (ic : Ev (Dual.Blank (N.τ.slice a s) (N.wedge ∩ U) a)) :
    Ev (Life.Bare N.τ s a) := by
  have t := Effort.of_solo hs
  obtain ⟨_, p, r⟩ := g.wedge_room
  obtain ⟨M,high,-⟩ := t.slice (left_mem_Icc.mpr az.le)
  filter_upwards [ic, hs.1.flow, hs.2, t.rates, t.tape, g.clear, g.tip_wedge, r,
    high, (g.tip_limit (.const a)).open u hu] with i ic flow q rates tape cl tip r high ut
  have f : s.force = 0 := by change Drive.force _ = _; rw [q, map_zero]
  refine NearAPI.source cl az .free flow rates tape r p (tip a) ⟨ic.1, ?_⟩
    (.of_forall fun _ _ _ => by rw [f]; rfl)
  have ct := (LawAPI.st_iff.mp high).1.2
  have oy : IsOpen {y | tx a y ∈ U} := u.preimage (continuous_const.tx continuous_id)
  have yt : tx a (sp (N.tip a)) ∈ U := ut
  filter_upwards [oy.eventually_mem yt] with y hy hw
  have d := (shore_dense r p hw).and_eventually (oy.eventually_mem hy)
  exact ⟨tendsto_nhds_unique_of_frequently_eq (ct.1.continuous.tendsto y) tendsto_const_nhds
    (d.mono fun z e => (ic.2 z e).1),
    tendsto_nhds_unique_of_frequently_eq (ct.2.continuous.tendsto y) tendsto_const_nhds
    (d.mono fun z e => (ic.2 z e).2)⟩

lemma Stage.fallow [LifeAPI] [NearAPI] (g : N.Stage)
    (hs : N.Solo (Icc a z) (till e.θ) s) (ap : a < N.P) (pz : N.P ≤ z)
    (u : IsOpen U) (hu : N.src a ∈ U)
    (ic : Ev (Dual.Blank (N.τ.slice a s) (N.wedge ∩ U) a))
    (gate : N.Gate a U H) : N.Fallow a z H s := by
  have az := ap.trans_le pz
  have awake := Solo.awake g hs az u hu ic
  refine ⟨hs, ap, pz, awake.mono (·.slots), ?_⟩
  obtain ⟨_, _, w⟩ := g.ward_wedge
  filter_upwards [awake, ic, gate, g.wedge_cl_sub, g.clear, w,
    ((Effort.of_solo hs).baseline g (.Icc az)).cd_two g, Solo.solve hs g]
    with i awake ic gate sub c w cd d x hx h t
  suffices s.u.j1.uncurry x = 0 from congrArg Prod.fst this
  by_contra n
  obtain ⟨y, hy, t, causal, e⟩ := LifeAPI.predecessor c isClosed_closure
    (fun _ h _ => w.inside _ h trivial) (fun _ h _ => w.step _ h trivial)
    (cd.mono (Icc_subset_Icc_right pz)) h t n
  rcases e.resolve_left (not_not_intro (d y (sub hy) (Icc_subset_Icc_right pz t))) with ⟨rfl, ne⟩
  have u' := gate x hx y rfl (causal.mono fun _ h => ⟨sub h.1,h.2⟩)
  apply ne
  apply shore_j1 w.roomy w.pos (Icc_subset_Icc_right pz t) (cd.of_le (by decide)) (by rwa [tx_sp])
  have oy : IsOpen {z | tx (y 0) z ∈ U} := u.preimage (continuous_const.tx continuous_id)
  filter_upwards [oy.eventually_mem (by simpa)] with v hv dv
  have d := ic.2 v ⟨dv,hv⟩
  rw [awake.pair] at d
  exact d

end

structure Screen (N : Theater e) (a : ℝ) (H : Set (V 4)) where
  t : ℝ
  lo : a < t
  hi : t < N.P
  tip : Ev (∀ r ∈ Icc a t, N.tip r ∈ interior H)
  fade : V 4 → ℝ
  mask : V 4 → ℝ
  fd : ContDiff ℝ ∞ fade
  md : ContDiff ℝ ∞ mask
  support : tsupport mask ⊆ N.isle (Icc a t)
  left {x} (h : x 0 ≤ a) : ∀ᶠ y in 𝓝 x, fade y = 0
  right {x} (h : t ≤ x 0) : ∀ᶠ y in 𝓝 x, fade y = 1
  δ : ℝ
  pos : 0 < δ
  clean {x} (h : x ∈ N.R.chamber)
    (l : ¬∀ᶠ y in 𝓝 x, fade y = 0) (r : ¬∀ᶠ y in 𝓝 x, fade y = 1)
    (m : mask x ≠ 1) (far : x ∉ interior H) :
    δ ≤ N.excess x

omit [MoldStencilAPI] in
lemma Stage.covers (g : N.Stage) {x} (h : N.excess x ≤ 0) (n : x ≠ N.src (x 0)) :
    x ∈ N.region := by
  have ne : N.R.view.coord x ≠ 0 := by
    intro e
    apply n
    calc
      x = tx (x 0) ((N.R.s (x 0)).X (N.R.view.coord x)) := by
        change _ = tx _ ((N.R.s _).X ((N.R.s _).inv (sp x)))
        rw [(g.src_ok _).X_inv, tx_sp]
      _ = _ := by rw [e]; rfl
  obtain ⟨_,_,fit⟩ := g.built.fit
  exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (subset_closure (g.built.covers x (max_le_iff.mp h).1 ne)) ne

omit [Cusp.Engine] [Tracks] [MoldAPI] [MoldStencilAPI] in
lemma each_point {P : V 4 → Prop} (h : ∀ᶠ x in 𝓝ˢ H, P x) {x} (hx : x ∈ H) : ∀ᶠ y in 𝓝 x, P y :=
  h.filter_mono (nhds_le_nhdsSet hx)

omit [MoldStencilAPI] in
lemma Stage.screen (g : N.Stage) (ap : a < N.P) (hu : H ∈ 𝓝 (N.src a)) :
    Nonempty (N.Screen a H) := by
  obtain ⟨_,t,ax,h,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (gt_mem_nhds ap) ((g.src_diff a).continuousAt (interior_mem_nhds.mpr hu)))
  have lo : a < t := (Icc_mem_nhds_iff.mp h).2
  have hi : t < N.P := (sub (right_mem_Icc.mpr (ax.1.trans ax.2))).1
  have inside r (hr : r ∈ Icc a t) := (sub (Icc_subset_Icc_left ax.1 hr)).2
  obtain ⟨b,ab,bt⟩ := exists_between lo
  obtain ⟨c,bc,ct⟩ := exists_between bt
  let K := {x | x ∈ N.R.chamber ∧ x 0 ∈ Icc b c} \ interior H
  have ck : IsCompact K := (g.compact ..).diff isOpen_interior
  obtain ⟨δ,p,cost⟩ := (ck.diff g.region_open).exists_forall_le'
    g.cont_excess.continuousOn fun x hx => show 0 < N.excess x from
      lt_of_not_ge fun h => hx.2 (g.covers h fun e =>
        hx.1.2 (e.symm ▸ inside _ (Icc_subset_Icc ab.le ct.le hx.1.1.2)))
  obtain ⟨m,md,_,one,zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (ck.isClosed.inter (isClosed_le g.cont_excess (continuous_const (y := δ/2))))
    (g.isle_open (Icc a t)).isClosed_compl
    (disjoint_left.mpr fun x hx n => n
      ⟨by
        by_contra ne
        exact not_lt_of_ge ((cost x ⟨hx.1, ne⟩).trans hx.2) (half_lt_self p),
        Icc_mem_nhds_iff.mpr
          ⟨ab.trans_le hx.1.1.2.1,hx.1.1.2.2.trans_lt ct⟩ |> mem_interior_iff_mem_nhds.mpr⟩)
  have clock : Continuous (fun x : V 4 => x 0) := continuous_apply _
  obtain ⟨f,fd,_,r,l⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    ((isClosed_Ici (a := c)).preimage clock) ((isClosed_Iic (a := b)).preimage clock)
    (disjoint_left.mpr fun _ h j => bc.not_ge (le_trans h j))
  refine ⟨t,lo,hi,?_,f,m,fd,md,?_,
    fun h => each_point l (h.trans ab.le),
    fun h => each_point r (ct.le.trans h),_,half_pos p,?_⟩
  · refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    obtain ⟨_,m,h⟩ := isCompact_Icc.exists_near hr
    exact (g.tip_limit h).open isOpen_interior (inside _ m)
  · intro x hx
    by_contra ne
    exact (notMem_tsupport_iff_eventuallyEq.mpr (each_point zero ne)) hx
  · intro x hx L R M far
    have h : b < x 0 := lt_of_not_ge fun n => L (each_point l n)
    have j : x 0 < c := lt_of_not_ge fun n => R (each_point r n)
    exact le_of_not_gt fun v =>
      M ((each_point one ⟨⟨⟨hx,h.le,j.le⟩,far⟩,v.le⟩).self_of_nhds)

namespace Screen

variable (F : N.Screen a H)

def showField (s : Song e.θ) : Field :=
  Ground.curry fun x => F.fade x • s.u.uncurry x

def showCost [UIdx] (s : Song e.θ) : Script :=
  fun x => F.mask x • N.glow (F.showField s).uncurry x

section
omit [MoldAPI] [MoldStencilAPI]

lemma fits (g : N.Stage) : Fits (F.showCost s) (N.isle (Icc a F.t)) := by
  have c := (g.compact a F.t).of_isClosed_subset (isClosed_tsupport _)
    (F.support.trans fun _ h => ⟨g.region_sub h.1, interior_subset h.2⟩)
  exact (Fits.of_compact (f := F.showCost s) c
    (.of_forall fun k => tsupport_smul_subset_left _ _ k)).mono F.support

lemma window (g : N.Stage) : Window (F.showCost s) a F.t :=
  (F.fits g).mono fun _ h => by simpa only [interior_Icc] using h.2

omit [Cusp.Engine] [Tracks]
variable {v : Song e.θ} {x : V 4}

lemma early (h : ∀ᶠ y in 𝓝 x, F.fade y = 0) :
    (F.showField v).uncurry =ᶠ[𝓝 x] 0 := by
  unfold showField
  rw [uncurry_curry]
  exact h.mono fun _ e => by dsimp only; rw [e, zero_smul]; rfl

lemma late (h : ∀ᶠ y in 𝓝 x, F.fade y = 1) :
    (F.showField v).uncurry =ᶠ[𝓝 x] v.u.uncurry := by
  unfold showField
  rw [uncurry_curry]
  exact h.mono fun _ e => by dsimp only; rw [e, one_smul]

lemma smooth {k} (h : v.u.Class k (Icc a z)) : (F.showField v).Class k (Icc b z) := by
  intro t ht x
  rcases le_total t a with l | r
  · exact contDiffAt_const.congr_of_eventuallyEq (F.early (F.left l))
  rw [showField, uncurry_curry]
  exact ((F.fd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).smul (h t ⟨r,ht.2⟩ x)

end

omit [MoldStencilAPI] in
lemma reg [LawAPI] [RegAPI] [StateAPI] [Cusp.EmitAPI] (g : N.Backstage)
    (h : N.Fallow a z H s) :
    Dual.Reg N.ω (N.pitch.m+200) (F.showCost s) N.region := by
  apply Reg.extend _ (F.fits g.toStage)
  apply Reg.smul ((Slow.of_std fun _ _ => F.md.contDiffAt).reg _)
  have u := (Effort.of_solo h.solo).reg (k := N.pitch.m+201)
    g (.Icc (h.ap.trans_le h.pz))
    (by simp only [till,pitch]; push_cast; linarith only)
    (by simp only [pitch]; omega) (Solo.solve h.solo g.toStage) .zero
  have showReg : Dual.Reg N.ω (N.pitch.m+202) (F.showField s).uncurry (N.isle (Icc a F.t)) := by
    simp only [showField, uncurry_curry]
    exact ((Slow.of_std fun _ _ => F.fd.contDiffAt).reg _).smul (u.mono fun _ x =>
      ⟨x.1, interior_mono (Icc_subset_Icc_right (F.hi.le.trans h.pz)) x.2⟩)
  intro x hx
  exact jet_resid
    (g.reg_real.le (by simp only [pitch]; omega) x (hx.mono inter_subset_left))
    (jet_j2 (showReg x hx))

end Screen

section
omit [Cusp.Engine] [Tracks] [MoldAPI] [MoldStencilAPI]
variable {v w : Field}

lemma pair_congr (h : ∀ x, v.uncurry =ᶠ[𝓝 (tx a x)] w.uncurry) :
    v.pair a = w.pair a := by
  have e (x) : (fun t => v t x) =ᶠ[𝓝 a] fun t => w t x := by
    simpa only [uncurry_tx, id_eq, EventuallyEq] using
      (continuous_id.tx continuous_const).continuousAt.eventually (h x)
  exact Prod.ext (funext fun x => (e x).self_of_nhds) (funext fun x => (e x).deriv_eq)

lemma glow_eq_zero [UIdx] {x} (e : v.j2.uncurry x = 0) : N.glow v.uncurry x = 0 := by
  rw [glow, ← uncurry_j2, e, ← WJ.LC.residL_apply, map_zero]

lemma j2_zero {x} (e : v.uncurry =ᶠ[𝓝 x] 0) : v.j2.uncurry x = 0 := by
  have h : (0 : Field).j2 = 0 := by simpa using Ground.j2_smul 0 v
  rw [uncurry_j2, WJ.j2_congr (g := (0 : Field).uncurry) e, ← uncurry_j2, h]
  rfl

end

omit [Cusp.Engine] [Tracks] [MoldAPI] in
lemma Screen.price [UIdx] (F : N.Screen a H)
    {v : Song e.θ} {ε} (r : Roomy ε N.wedge) (p : 0 < ε)
    (cd : v.u.Class 2 (Icc a z))
    (gone : ∀ x ∈ H, x ∈ closure N.wedge → x 0 ∈ Icc a N.P → v.u.uncurry x = 0)
    {x} (hx : x ∈ closure N.wedge) (chamber : x ∈ N.R.chamber)
    (tz : x 0 ≤ z)
    (solve : x 0 ∈ Icc a z → N.glow v.u.uncurry x = 0)
    (ne : F.showCost v x - N.glow (F.showField v).uncurry x ≠ 0) :
    x 0 ≤ N.P ∧ F.δ ≤ N.excess x := by
  rw [showCost] at ne
  have mask : F.mask x ≠ 1 := by
    intro e
    rw [e, one_smul, sub_self] at ne
    exact ne rfl
  have n : N.glow (F.showField v).uncurry x ≠ 0 := by
    intro e
    rw [e, smul_zero, sub_self] at ne
    exact ne rfl
  have l : ¬∀ᶠ y in 𝓝 x, F.fade y = 0 := fun e =>
    n (glow_eq_zero (j2_zero (F.early e)))
  have lo := lt_of_not_ge fun e => l (F.left e)
  have j : ¬∀ᶠ y in 𝓝 x, F.fade y = 1 := by
    intro e
    apply n
    rw [glow, WJ.j2_congr (F.late e)]
    exact solve ⟨lo.le,tz⟩
  have hi := (lt_of_not_ge fun e => j (F.right e)).trans F.hi
  refine ⟨hi.le, F.clean chamber l j mask fun h => n (glow_eq_zero ?_)⟩
  have hh := (F.smooth (b := a) cd).j2
  apply tendsto_nhds_unique_of_frequently_eq
    (hh.at ⟨lo.le,tz⟩).continuousAt tendsto_const_nhds
  refine (slab_germ r p hx (lo.trans hi) ⟨lo.le,hi.le⟩
    (P := fun y => (F.showField v).uncurry y = 0) ?_).mono fun y => j2_zero
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy w t
  rw [showField, uncurry_curry]
  erw [gone y hy (subset_closure w) (Ioo_subset_Icc_self t), smul_zero]

structure Replay (N : Theater e) (b a z : ℝ) (H : Set (V 4))
    (F : N.Screen a H) (s u : Hy (Song e.θ)) : Prop extends N.Fallow a z H s where
  ba : b < a
  fuse : ∃ c, N.Fuse F.δ N.P c ∧ c ≤ z
  launch : N.Launches b z (F.showCost s) u

variable {F : N.Screen a H} {u : Hy (Song e.θ)}

namespace Replay

variable (r : N.Replay b a z H F s u)
include r

section
omit [Cusp.Engine] [MoldAPI] [MoldStencilAPI]

lemma az : a < z := r.ap.trans_le r.pz

lemma bz : b < z := r.ba.trans r.az

end

variable [LawAPI] [LifeAPI]
variable (g : N.Stage)
include g

omit [LawAPI] [MoldStencilAPI] in
lemma start : Ev (u.slots b = 0 ∧ u.u.pair b = 0) :=
  r.launch.dawns g ((F.window g).widen r.ba.le (F.hi.le.trans r.pz)) r.bz

lemma burn :
    N.Dark (Icc b z) (u.u - F.showField s) ∧
    Ev (PairZero N.wedge z ((u-s).u.pair z)) := by
  obtain ⟨_, fuse, cz⟩ := r.fuse
  have sCD := ((Effort.of_solo r.solo).baseline g (.Icc r.az))
  have uCD := (r.launch.work.baseline g (.Icc r.bz))
  have fire := fuse r.bz cz
    ((uCD.cd.and sCD.cd).mono fun h => h.1.sub (F.smooth h.2))
  have ic : Ev (PairZero N.wedge b ((u.u - F.showField s).pair b)) := by
    filter_upwards [r.start g] with i e
    have h : (u.u - F.showField s).pair b = u.u.pair b :=
      pair_congr fun _ => (F.early (F.left r.ba.le)).mono fun _ => sub_eq_self.mpr
    rw [h, e.2]
    exact fun _ _ => ⟨rfl,rfl⟩
  obtain ⟨_, p, room⟩ := g.wedge_room
  obtain ⟨dark,endPair⟩ := fire ic (by
    filter_upwards [room, g.off, g.wedge_cl_sub, r.gone, uCD.cd_two g, sCD.cd_two g,
      Solo.solve r.solo g, r.launch.solve g] with i room k ch gone cu cs s0 u0 x hx ht
    rw [resid_sub k cu (F.smooth cs) ht, u0 x (ch hx) ht, free_glow k]
    apply F.price room p cs gone hx (ch hx) ht.2
    intro t; rw [← free_glow k]; exact s0 x (ch hx) t)
  refine ⟨dark,?_⟩
  filter_upwards [endPair] with i e
  rw [pair_congr (w := u.u - F.showField s) ?_]
  · exact e
  · exact fun _ => (F.late (F.right (F.hi.le.trans r.pz))).mono fun _ h =>
      congrArg (_ - ·) h.symm

lemma slot : Ev ((u-s).slots a = 0) := by
  have work := r.launch.work.mono g (Icc_subset_Icc_right r.az.le)
  have d : N.Dark (Icc b a) u.u := by
    filter_upwards [(r.burn g).1] with i d t ht
    rw [← d _ (Icc_subset_Icc_right r.az.le ht)]
    exact jnorm_congr ((F.early (F.left ht.2)).mono fun _ e => (sub_eq_self.mpr e).symm)
  filter_upwards [work.tail g r.ba ((r.start g).mono And.left) d, r.slots] with i h e
  exact sub_eq_zero.mpr ((h a ⟨r.ba.le,le_rfl⟩).slots.trans e.symm)

lemma dark : N.Dark (Icc a z) (u-s).u := by
  obtain ⟨_, p, room⟩ := g.wedge_room
  have small : Cusp.buffer e.θ ≤ depth e.θ := (Nat.le_add_right ..).trans g.deep
  filter_upwards [(r.burn g).1, F.tip, g.tip_wedge, room, r.gone,
    ((Effort.of_solo r.solo).baseline g (.Icc r.az)).cd,
    (r.launch.work.baseline g (.Icc r.bz)).cd]
    with i d tip tw room gone cs cu t ht
  rw [← d _ (Icc_subset_Icc_left r.ba.le ht)]
  rcases le_total F.t t with h | h
  · exact jnorm_congr ((F.late (F.right h)).mono fun _ e => congrArg (_ - ·) e.symm)
  have atU := (cu.mono (Icc_subset_Icc_left r.ba.le)).of_le small
  have atS := cs.of_le small
  apply tendsto_nhds_unique_of_frequently_eq
    ((atU.sub atS).at ht).continuousAt_jnorm
    ((atU.sub (F.smooth atS)).at ht).continuousAt_jnorm
  refine (slab_germ room p (tw t) r.ap ⟨ht.1,h.trans F.hi.le⟩
    (P := fun x => s.u.uncurry x = (F.showField s).uncurry x) ?_).mono
    fun _ e => jnorm_congr (e.mono fun x => congrArg (u.u.uncurry x - ·))
  filter_upwards [mem_interior_iff_mem_nhds.mp (tip t ⟨ht.1,h⟩)] with y hy w j
  rw [Screen.showField, uncurry_curry]
  erw [gone y hy (subset_closure w) (Ioo_subset_Icc_self j), smul_zero]

variable [StateAPI]

omit [LawAPI] [LifeAPI] [MoldAPI] [MoldStencilAPI] [Cusp.Engine] g in
lemma cheapSolo : N.Solo (Icc a z) (wage e.θ) s :=
  ⟨r.solo.1.down (by unfold wage till; linarith only), r.solo.2⟩

omit [LawAPI] [LifeAPI] [MoldAPI] [MoldStencilAPI] in
lemma work : N.Effort (Icc a z) (u-s) := by
  apply Effort.accel
    (((r.launch.work.mono g (Icc_subset_Icc_left r.ba.le)).funded).sub r.cheapSolo.1)
    (d := u.force)
  filter_upwards [r.launch.work.pure,r.solo.2] with i e h
  rw [map_sub,h,sub_zero,e]

lemma endHush : N.Hush (N.τ.slice z (u-s)) z :=
  .of_blank (blank_of_bare
    (((r.work g).tail g r.az (r.slot g) (r.dark g)).mono fun h => h z ⟨r.az.le,le_rfl⟩)
    (r.burn g).2)

end Replay

variable [StateAPI] [LawAPI] [LifeAPI] [RegAPI] [Take.LawMajor] [Cusp.EmitAPI] [Lor.PathTheory]
  {ℓ : Hy (Cash e.θ)}

public theorem House.returns [NearAPI] (g : N.House ℓ) (L : ClosedLight)
    (d : N.Drowned ℓ) : N.Returns ℓ where
  solo hs := g.trade.solo hs
  source := by
    intro a ha y hy U hu ic
    -- Short gate and long stage.
    obtain ⟨V, sub, op, hv⟩ := mem_nhds_iff.mp hu
    obtain ⟨H, live, gate⟩ := g.gate L (op.mem_nhds hv)
    obtain ⟨F⟩ := g.screen ha.2 live
    obtain ⟨c, fuse⟩ := g.fuse F.pos N.P
    obtain ⟨l,ll⟩ := exists_lt a
    obtain ⟨m,n,mn,hm,hn⟩ := g.expand l (max N.P c)
    have ba := hm.trans_lt ll
    obtain ⟨pz,cz⟩ := max_le_iff.mp hn
    -- Solo.
    obtain ⟨f,drive,start⟩ := g.priced.perform (ha.2.trans_le pz)
      (.of_forall .free) g.till_level .zero hy
    have h := g.fallow ⟨f,drive⟩ ha.2 pz op hv
      ((ic.and start).mono fun h => h.2.symm ▸
        ⟨h.1.1, fun x hx => h.1.2 x ⟨hx.1,sub hx.2⟩⟩) gate
    -- Replay and collect.
    have reg := F.reg g.toBackstage h
    obtain ⟨u,launch⟩ := g.launchpad ((F.fits g.toStage).mono inter_subset_left)
      (reg.le (Nat.le_add_right ..)) (g.mark_mono mn)
    have r := Replay.mk h ba ⟨_,fuse,cz⟩ launch
    apply g.trade.collect g.toStage ha.2
      (g.mark_mono.le_iff_le.mp (by simpa [mark])) r.cheapSolo start
    have a₀ := (g.trade.cheap_iff g.toStage mn.le
      ((F.window g.toStage).widen ba.le (F.hi.le.trans pz)) launch).mp
        (d.test ((F.fits g.toStage).mono inter_subset_left) reg)
    have a₁ := Exterior.at_mark g.ext g.toStage g.ledger
      ((r.work g.toStage).slice (right_mem_Icc.mpr r.az.le)) (r.endHush g.toStage)
    exact (a₀.sub a₁).congr (.of_forall (by intro; rw [map_sub,map_sub,sub_sub_cancel]))

end Theater
end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open Theater SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Life Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast ContDiff

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim] [Plan] [Next.West] [Fill.Data] [Fill.Aux]
  [Cusp.Engine] [Tracks] [Booking]

variable [CompareAPI] [Roster] [EarningsAPI] [TravelAPI]
  [Frame.ReadingAPI] [Receipt.Register] [Cross.ProbeAPI] [Lor.PathTheory]
  [Fill.API]
  [MoldAPI] [MoldStencilAPI] [Cusp.EmitAPI]
  [LawAPI] [LifeAPI] [StateAPI] [Take.LawMajor] [LicenseStackAPI] [RegAPI]
  [Ha.RunAPI] [Ha.Wiring.API]

public theorem mkRevenue [Geometry.TubeAPI] [NearAPI] [PileAPI] : RevenueAPI where
  defy {e p z pin _} h g v := by
    have L : ClosedLight := by
      intro _ _ _ _ _ _ _ c g g' t e x y
      exact Geometry.TubeAPI.causal_closed c g g' t e x y
    let N := hall p z pin
    have b : booked N := Roster.book_iff.mpr ⟨_,_,_,h,rfl⟩
    apply N.defy rfl
    intro ℓ l w x hx
    have ext : N.Exterior ℓ := Reimbursement.exterior (h.reimbursement g.toStage) l
    have trade := v.trade g l w ext
    have H : N.House ℓ := ⟨g, l, trade, ext⟩
    have d : N.Drowned ℓ := TravelAPI.safe b _ (H.paid (PileAPI.clear b) L)
    exact (H.returns L d).zero g.toStage l b hx

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.mkRevenue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
