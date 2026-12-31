module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Stage

/-!
# Testing at marked rays

For ordinary inputs it suffices to aim unconstrained at a target.
If the incidence involves a marked arm, we can instead aim at the arm
with just one (time) parameter. Or with none, if the event time
is witnessed e.g. by a crossing.

The stages have to be quiet for fighters. We show this first
for aiming at an arm, in particular that the whole segment to the
mark can be kept private.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open scoped Hall Battery Hb.CountableKeys
open Leaf

abbrev Wire := Arm × ℤ

def start (u : Arena) (w : Wire) (v : u.panel.Space) : ℝ × Phase :=
  ((u.panel.sample v).gate w.1.gate 0 + w.2 * u.panel.j.P,
    (u.panel.scan v).direction u.panel.j (u.panel.metric v) (.arm w.1))

def track (u : Arena) (w : Wire) (z : u.panel.Space × ℝ) : Phase :=
  pRay (u.panel.metric z.1) (start u w z.1).1 (start u w z.1).2 z.2

variable [Battery] {u : Arena}

namespace Place

/-- Following a marked flight; track actual metric as in the leaf
book. -/
structure Line (a : Place u) (b : End) (x : Generic.Shot) (w : Wire) : Prop
    extends a.Lone b x where
  eq : track u w (a.e,x.time) = a.d.dir b x
  germ : ∀ᶠ t in 𝓝 x.time, track u w (a.e,t) = pRay a.g x.time (a.d.dir b x) t
  cd : ContDiffAt ℝ 3 (track u w) (a.e,x.time)
  guards {c y} : a.Fighter c y → a.Guards c y b x
  quiet {c y} : a.Fighter c y →
    ∀ᶠ v in a.silence c y, track u w (v,x.time) = a.d.dir b x

variable {a : Place u} {b c : End} {x y : Generic.Shot} {w : Wire}

lemma starts (a : Place u) (hw : w.1 ∈ a.d.c.arms) :
    start u w a.e = (a.p.time (.arm w.1) + w.2 * a.P, a.p.ray (.arm w.1)) ∧
    ContDiffAt ℝ 3 (start u w) a.e ∧
    ∀ b x, ∀ᶠ v in a.silence b x, start u w v = start u w a.e := by
  have hu : w.1 ∈ u.panel.j.c.arms := by rw [a.job]; exact hw
  have hg := (u.panel.j.c.mem_arms.mp hu).1
  have hs := u.panel.j.c.arm_mem_sockets.mpr hu
  have he := u.panel.j.c.arm_mem_cords.mpr hu
  have h := a.screen.toBase
  have m := h.mounted
  refine ⟨Prod.ext ?_ (m.represents.ray _ hs), ?_, ?_⟩
  · have q : (u.panel.sample a.e).gate w.1.gate 0 = a.p.time (.arm w.1) :=
      congrFun (MarkAPI.event m.calibrated.toValid.basic m.represents he) 0
    exact congrArg₂ (· + ·) q (congrArg (_ * ·) a.period)
  · have s := contDiffAt_pi.mp (h.run.sample.gate _ hg).contDiffAt 0
    exact ((s.add contDiffAt_const).prodMk (h.run.direction _ hs).contDiffAt).of_le (by decide)
  · intro b x
    filter_upwards [a.hushed, h.run.accepts.filter_mono a.near] with v hush hv
    have gate : (u.panel.sample v).gate w.1.gate = (u.panel.sample a.e).gate w.1.gate := by
      unfold Panel.sample
      rw [hush.z]
      exact hush.priv.gate _ hg
    have U : (u.panel.sample v).U (.arm w.1) =ᶠ[𝓝 ((u.panel.sample a.e).gate w.1.gate)]
        (u.panel.sample a.e).U (.arm w.1) := by
      unfold Panel.sample
      rw [hush.z]
      exact hush.priv.U _ hs trivial
    let toRay (s : Sample) := normed (sp (s.gate w.1.gate),
      sp (grad (s.U (.arm w.1)) (s.gate w.1.gate)))
    unfold start
    rw [gate]
    refine Prod.ext rfl (?_ : (u.panel.scan v).direction _ _ _ = _)
    calc
      _ = toRay (u.panel.sample v) :=
        (MarkAPI.geometry h.works.job hv.valid.basic).direction _ hs
      _ = toRay (u.panel.sample a.e) := by unfold toRay grad pd; rw [gate, U.fderiv_eq]
      _ = _ :=
        ((MarkAPI.geometry h.works.job m.calibrated.toValid.basic).direction _ hs).symm

lemma segment {r : Anchor} {t}
    (h : a.Here r.1 r.2) (hl : Lives a.i r.1 r.2 t)
    (k : a.Here t (pRay a.i r.1 r.2 t)) :
    a.court.Shadow r.1 r.2 t ∧
    ∀ b x, ¬ a.Echo (a.pin b x) r →
      ∀ᶠ v in a.silence b x, pRay (u.panel.metric v) r.1 r.2 t = pRay a.i r.1 r.2 t := by
  have g m (hm : m ∈ uIcc r.1 t) : a.H.gap (Bichar.event a.i r.1 r.2 m) ≤ 0 := by
    by_contra! pos
    rcases le_max_iff.mp hm.2 with e|e
    · have bad := a.sheet.pos_after a.dag.setting.facing (hl.sub hm)
        (hl.sub left_mem_uIcc) e pos
      rw [Bichar.event, ray_self] at bad
      exact h.gap.not_gt bad
    · exact k.gap.not_gt (a.sheet.pos_after a.dag.setting.facing (hl.sub hm) hl e pos)
  refine ⟨Court.shadow hl g, fun b x ne => ?_⟩
  let f : Fiber := ⟨r.1,r.2,uIcc r.1 t⟩
  have c : a.ClearFiber f :=
    ⟨⟨isClosed_Icc, fun _ hm => hl.sub hm, g, .inl bddBelow_Icc, .inl bddAbove_Icc⟩, h.unit⟩
  have d : a.Apart b x f := fun _ e => False.elim (ne e.echo)
  filter_upwards [a.quiet c d] with v hush
  have ht : Through a.i (f.image a.i) r.1 r.2 t :=
    ⟨hl, fun m hm => ⟨m,hm,rfl⟩⟩
  exact congrArg normed (ht.congr
    (by
      rintro _ ⟨m,hm,rfl⟩
      exact (hush m hm).trans (a.germ (a.court.key (g m hm))).symm)).2

lemma cd_track {t} (s : ContDiffAt ℝ 3 (start u w) a.e)
    (h : a.court.Shadow (start u w a.e).1 (start u w a.e).2 t) :
    ContDiffAt ℝ 3 (track u w) (a.e,t) := by
  have k := h.dst
  have l : Lives (u.panel.metric a.e) _ _ t := k.lives
  have c := l.cd_param (k := 3) (G := u.panel.metric) (by decide) (by decide)
    (fun m hm => ⟨u.panel.metric_cd.contDiffAt.of_le (by
      have := high (u := u)
      norm_cast; omega), a.screen.toBase.path.sliced _ (k.2 m hm)⟩)
  let f (z : u.panel.Space × ℝ) := (z.1,(start u w z.1).1,(start u w z.1).2,z.2)
  have d := s.comp (a.e,t) (f := Prod.fst) contDiffAt_fst
  exact ((cd_normed l.finish.2).comp (f (a.e,t))
    (f := fun z => inputs (ray (u.panel.metric z.1)) z.2) c).comp _ (f := f)
    (contDiffAt_fst.prodMk (d.fst.prodMk (d.snd.prodMk contDiffAt_snd)))

lemma Lone.line (h : a.Lone b x) (nh : ¬ a.Fighter b x) : ∃ w, a.Line b x w := by
  obtain ⟨z,hz,-,-,j,e⟩ := h.arm nh
  let w := (z,j)
  obtain ⟨s,cd,q⟩ := a.starts (w := w) hz
  let r := start u w a.e
  have m : a.Move 0 (a.pin b x) r := by
    rw [show r = _ from s]
    refine ⟨h.unit, ?_, ?_⟩
    · rw [Int.cast_zero, zero_mul, add_zero]; exact e.lives
    · rw [Int.cast_zero, zero_mul, add_zero]; exact e.eq
  have k : a.Move 0 r (a.pin b x) := by simpa using m.symm
  have hl : Lives a.i r.1 r.2 x.time := by
    simpa only [Int.cast_zero, zero_mul, add_zero,pin] using k.lives
  have he : pRay a.i r.1 r.2 x.time = a.d.dir b x := by
    simpa only [Int.cast_zero, zero_mul, add_zero,pin] using k.eq
  have hr : a.Here r.1 r.2 := by
    refine ⟨?_, k.unit⟩
    rw [show r = _ from s]
    dsimp only
    rw [a.shift_gap]
    have g := (a.geo.socket (a.d.c.arm_mem_sockets.mpr hz)).gap le_rfl
    rw [Hb.Program.along, pRay_self] at g
    exact g
  obtain ⟨sh,quiet⟩ := segment hr hl (by rw [he]; exact h.here)
  have no {c y} (f : a.Fighter c y) (d : a.Echo (a.pin c y) (a.pin b x)) :=
    f.free _ (a.d.c.arm_mem_cords.mpr hz) (d.trans e.echo)
  have eq : pRay a.g r.1 r.2 x.time = a.d.dir b x := sh.pRay.symm.trans he
  refine ⟨w,h,eq,?_,cd_track cd sh,fun f => a.guards (no f),?_⟩
  · have l : Lives a.g r.1 r.2 x.time := sh.dst.lives
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually l.eventually] with t lt
    rw [← eq]; exact (l.p_comp lt).symm
  · intro c y f
    filter_upwards [q c y, quiet c y (fun d => no f (d.trans k.echo))] with v s vq
    rw [track,s]
    exact vq.trans he

def flightEvent (u : Arena) (w : Wire) (z : u.panel.Space × ℝ) :=
  tx z.2 (track u w z).1

lemma Line.event (h : a.Line b x w) :
    (fun t => flightEvent u w (a.e,t)) =ᶠ[𝓝 x.time] Bichar.event a.i x.time (a.d.dir b x) := by
  have k := (h.shadow le_rfl).src.eventually Court.open_keyhole
  filter_upwards [h.germ, (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually k] with t e ht
  rw [flightEvent,e,pRay_fst]
  exact congrArg (fun z : Phase => tx t z.1) (ht.congr (fun _ hy => (a.germ hy).symm)).2

lemma Line.deriv (h : a.Line b x w) :
    HasDerivAt (fun t => flightEvent u w (a.e,t))
      (tang (a.i (a.d.event b x)) (a.d.dir b x).2) x.time := by
  have d := (h.lives le_rfl).base_deriv
  rw [ray_self] at d
  exact d.congr_of_eventuallyEq h.event

lemma Line.also (h : a.Line b x w) :
    ∀ᶠ t in 𝓝 x.time, track u w (a.e,t) =
      (a.book b x.node).dir (x.a.atTime t) := by
  have k : Lives a.g x.time (a.d.dir b x) x.time := (h.shadow le_rfl).dst.lives
  rw [← h.dir] at k
  filter_upwards [h.germ, (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually k.eventually] with t e ht
  rw [e, ← h.dir]
  exact (((a.pinned b h.mem).valid.facts.good h.good).time ht).2.symm

end Place

/-! ## Trigger times

Scalar constraints crossed by the wire; one less free parameter. -/

def spot (u : Arena) (w : Wire) (z : u.panel.Space × ℝ) : Spot :=
  (z.2, (track u w z).1, 0)

namespace Place

/-- All listeners. -/
abbrev BudgetAt (a : Place u) (b : End) (x : Generic.Shot) (n : ℕ) :=
  a.Limit (fun _ => True) x.time (a.d.dir b x).1 0 n

/-- No fighter here. -/
def Safe (a : Place u) (b : End) (x : Generic.Shot) :=
  ∀ c y, ¬ a.On c y x.time (a.d.dir b x).1

variable {a : Place u} {b : End} {x : Generic.Shot} {w : Wire}

lemma Line.spot (h : a.Line b x w) :
    Optic.spot u w (a.e,x.time) = (x.time,(a.d.dir b x).1,0) := by
  rw [Optic.spot,h.eq]

lemma Line.smooth (h : a.Line b x w) :
    ContDiffAt ℝ 3 (Optic.spot u w) (a.e,x.time) :=
  contDiffAt_snd.prodMk (h.cd.fst.prodMk contDiffAt_const)

lemma Line.fixed (h : a.Line b x w) {c y} (on : a.On c y x.time (a.d.dir b x).1) :
    ∀ᶠ v in a.silence c y, Optic.spot u w (v,x.time) = (x.time,(a.d.dir b x).1,0) := by
  filter_upwards [h.quiet on.fighter] with v hv
  rw [Optic.spot,hv]

def Trigger (a : Place u) (F : u.panel.Space × ℝ → ℝ) :=
  ∀ {b x w}, a.Line b x w →
    ContDiffAt ℝ 3 F (a.e,x.time) →
    F (a.e,x.time) = 0 →
    deriv (fun t => F (a.e,t)) x.time ≠ 0 →
    (∀ c y, a.On c y x.time (a.d.dir b x).1 →
      ∀ᶠ v in a.silence c y, F (v,x.time) = 0) →
    a.Safe b x

end Place

lemma trigger (F : u.panel.Space × ℝ → ℝ) :
    ∀ᶠ a in typical u, a.Trigger F := by
  let s (i : ℕ) (z : u.panel.Space × V 0) := (z.1,solve F i z.1)
  filter_upwards [eventually_countable_forall.mpr fun w =>
    eventually_countable_forall.mpr fun i => prudent (spot u w ∘ s i)]
    with a test b x w h cd e d q
  have inv : (fderiv ℝ (fun t => F (a.e,t)) x.time).IsInvertible := by
    refine invertible _ rfl (fun v hv => ?_)
    rw [show v = v • (1 : ℝ) by simp, map_smul, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_right d
  obtain ⟨i, eq, c, settle⟩ := solve_here (by decide) cd e inv
  suffices l : a.BudgetAt b x 0 from fun _ _ on => Place.Limit.zero l on trivial
  specialize test w i
  rw [Place.Prudent, show Module.finrank ℝ (V 0) = 0 by simp] at test
  have r : s i (a.e,0) = (a.e,x.time) := Prod.ext rfl eq
  refine test 0 _ (by rw [Function.comp_apply, r, h.spot]) ?_ ?_
  · have g := h.smooth
    rw [← r] at g
    exact g.comp _ (contDiffAt_fst.prodMk
      (c.comp (a.e,0) (f := Prod.fst) contDiffAt_fst))
  · intro _ _ _ on
    filter_upwards [settle.filter_mono a.near, q _ _ on, h.fixed on] with v eq z o
    dsimp [s]
    rw [eq z,o]

namespace Place
open SmoothBranching.Extensions

variable {a : Place u} {b c : End} {x y : Generic.Shot} {w w' : Wire} {t : ℝ}

def motion (a : Place u) (b x) := tang (a.i (a.d.event b x)) (a.d.dir b x).2

lemma Flight.motion (h : a.Flight b x) :
    SmoothBranching.dir (mom (a.i (a.d.event b x)) (a.motion b x)) = (a.d.dir b x).2 :=
  (dir_mom_tang h.here.slice h.here.ne).trans (SmoothBranching.dir_eq h.unit)

def clash (u : Arena) (w w' : Wire) (i : Fin 4) (z : u.panel.Space × ℝ) :=
  flightEvent u w z i - flightEvent u w' z i

lemma Line.clash (h : a.Line b x w) (g : a.Line c y w')
    (ht : x.time = y.time) (hp : (a.d.dir b x).1 = (a.d.dir c y).1)
    (ne : a.d.dir b x ≠ a.d.dir c y)
    (test : ∀ i, a.Trigger (Place.clash u w w' i)) :
    a.Safe b x := by
  have same : a.d.event b x = a.d.event c y := by rw [Generic.Scene.event,ht,hp]; rfl
  have : ∃ i, a.motion b x i ≠ a.motion c y i := by
    by_contra! k
    refine ne (Prod.ext hp ?_)
    rw [← h.motion, same, (funext k), g.motion]
  obtain ⟨i,di⟩ := this
  have zero {v} (e : track u w (v,x.time) = a.d.dir b x)
      (e' : track u w' (v,y.time) = a.d.dir c y) :
      Place.clash u w w' i (v,x.time) = 0 := by
    dsimp only [Place.clash, flightEvent]
    rw [e,ht,e',hp,sub_self]
  refine test i h ?_ (zero h.eq g.eq) ?_ ?_
  · refine (contDiffAt_pi.mp (contDiffAt_snd.tx h.cd.fst) i).sub ?_
    rw [ht]
    exact contDiffAt_pi.mp (contDiffAt_snd.tx g.cd.fst) i
  · have de := hasDerivAt_pi.mp g.deriv i
    rw [← ht] at de
    exact ((hasDerivAt_pi.mp h.deriv i).sub de).deriv ▸ sub_ne_zero.mpr di
  · intro _ _ on
    filter_upwards [h.quiet on.fighter, g.quiet on.fighter] with _ e e' using zero e e'

/-! ## Singularity of projection is itself a trigger -/

def coords (u : Arena) (w : Wire) (f : Face) (m : Mode) (L : Label)
    (z : u.panel.Space × ℝ) : Y :=
  (z.2, L.value u z.1, m.uv ((front f).chart (track u w z)))

def bell (u : Arena) (w : Wire) (f : Face) (m : Mode) (L : Label) (σ : Stamp)
    (z : u.panel.Space × ℝ) :=
  σ.row u Shape.large z.1 (coords u w f m L z) (.inl ⟨2, by decide⟩)

lemma Line.bell (h : a.Line b x w) {p σ} (pr : a.Print b x p σ)
    (fault : p.Fault (a.book b x.node)) {L} (name : a.Name a.Lone (a.mark b x) L)
    (test : a.Trigger (Place.bell u w p.face p.mode L σ)) :
    a.Safe b x := by
  let B := a.book b x.node
  let c := coords u w p.face p.mode L
  let F := Place.bell u w p.face p.mode L σ
  have ce {v} (e : track u w (v,x.time) = a.d.dir b x) (l : L.value u v = a.mark b x) :
      c (v,x.time) = a.seed b x p := by
    dsimp only [c,coords]; rw [l,e]; rfl
  have hit := ce h.eq name.eq
  have cd : ContDiffAt ℝ 3 c (a.e,x.time) := by
    have k := pr.valid
    rw [← h.eq] at k
    exact contDiffAt_snd.prodMk ((name.cd_prod x.time).prodMk
      (p.mode.cd_uv.contDiffAt.comp _ ((front_cd_chart k).comp _ h.cd)))
  have tends : Tendsto (fun t => c (a.e,t)) (𝓝 x.time) (𝓝 (a.seed b x p)) := by
    rw [← hit]
    exact cd.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have eq : (fun t => F (a.e,t)) =ᶠ[𝓝 x.time]
      (fun t => p.alarm B (p.coords B (p.also t).x)) := by
    filter_upwards [h.also, tends.eventually (Patch.du_germ (Patch.du_germ pr.base))]
      with t et dt
    have chart : c (a.e,t) = p.coords B (p.also t).x := by
      dsimp only [c,coords]
      rw [et,name.eq,← pr.label]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      rw [← pr.center]
      rfl
    rw [← chart]
    dsimp only [F,Place.bell,Stamp.row]
    rw [Shape.table_yy]
    exact DFunLike.congr_fun (DFunLike.congr_fun dt ey) ey
  have zero : F (a.e,x.time) = 0 := by
    refine eq.self_of_nhds.trans ?_
    rw [← pr.time]
    exact pr.opens.alarm_zero fault
  refine test h ?_ zero ?_ ?_
  · have cr := pr.cd_row Shape.large_fits
    rw [← hit] at cr
    exact contDiffAt_pi.mp (cr.comp (a.e,x.time) (f := fun z => (z.1,c z))
      (contDiffAt_fst.prodMk cd)) _
  · change _root_.deriv (fun t => F (a.e,t)) x.time ≠ _
    rw [eq.deriv_eq, ← pr.time]
    exact (a.live b h.mem).crosses (by decide) pr.fits fault
  · intro _ _ on
    filter_upwards [h.quiet on.fighter, name.quiet on.toLone,
      pr.quiet_row Shape.large (h.guards on.fighter)] with v e l quiet
    rw [← zero]
    dsimp only [F,Place.bell]
    unfold c at ce hit
    rw [ce e l, hit, quiet]

lemma Flight.fault (h : a.Flight b x) (nr : ¬ (a.book b x.node).Regular x.a) :
    ∃ p, a.Image b x p ∧ p.Fault (a.book b x.node) := by
  by_cases blind : (a.book b x.node).Blind x.a
  · obtain ⟨_,k⟩ := h.dual blind
    exact ⟨_,k,.inl ⟨rfl,blind⟩⟩
  · obtain ⟨_,_,_,k⟩ := h.mixed blind
    exact ⟨_,k,.inr ⟨⟨_,_,rfl⟩,nr⟩⟩

def Mark (a : Place u) (b x) := a.Lone b x ∧ ¬ a.Fighter b x

/-- Tests involving marks. -/
structure Polite (a : Place u) : Prop where
  one {b : End} {x : Generic.Shot} : a.Mark b x → a.BudgetAt b x 1
  clash {b : End} {x : Generic.Shot} {c : End} {y : Generic.Shot} :
    a.Mark b x → a.Mark c y → x.time = y.time →
    (a.d.dir b x).1 = (a.d.dir c y).1 → a.d.dir b x ≠ a.d.dir c y →
      a.Safe b x
  fault {b : End} {x : Generic.Shot} : a.Mark b x → ¬ (a.book b x.node).Regular x.a → a.Safe b x

end Place

open Place

theorem polite : ∀ᶠ a in typical u, a.Polite := by
  filter_upwards [sharp, eventually_countable_forall.mpr fun w => prudent (spot u w),
    eventually_countable_forall.mpr fun w => eventually_countable_forall.mpr fun w' =>
      eventually_countable_forall.mpr fun i => trigger (clash u w w' i),
    eventually_countable_forall.mpr fun w => eventually_countable_forall.mpr fun f =>
      eventually_countable_forall.mpr fun m => eventually_countable_forall.mpr fun L =>
        eventually_countable_forall.mpr fun σ => trigger (bell u w f m L σ)]
    with a sharp one two three
  constructor
  · intro _ _ hx
    obtain ⟨w,h⟩ := hx.1.line hx.2
    specialize one w
    rw [Prudent, Module.finrank_self] at one
    exact one _ _ h.spot h.smooth fun _ _ _ => h.fixed
  · intro _ _ _ _ hx hy ht hp ne
    obtain ⟨_,h⟩ := hx.1.line hx.2
    obtain ⟨_,g⟩ := hy.1.line hy.2
    exact h.clash g ht hp ne (two _ _)
  · intro _ _ hx nr
    obtain ⟨_,h⟩ := hx.1.line hx.2
    obtain ⟨p,hi,fault⟩ := h.fault nr
    obtain ⟨_,pr⟩ := hi.stamp
    obtain ⟨_,n⟩ := sharp.launch h.issued
    exact h.bell pr fault n (three _ _ _ _ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
