module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Detune

/-!
# The radial shots

Assemble the Track solutions into the Shot contract. In particular
we now set the shift of the E radius, realize the two-chart profiles
at all flight lengths required, and put together both the working
family around the double shot and the path of simple shots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed Normed

section

namespace Track
open scoped RealArith

variable {T : Track} {p : Plane} {x y l a lo : ℝ}

/-- E profile with shifted E radius x, so flight = l - x. -/
def reply (T : Track) (p : Plane) (l x : ℝ) := (T.echo p (l-x)).o

def shot (T : Track) (p : Plane) (l a : ℝ) : Shot where
  I := Point.radial (T.main p)
  E := Point.radial (T.reply p l)
  c := T.c p.1
  Y := T.c p.1 + l
  h := a
  w y := T.w p (y-T.c p.1)
  prim := T.first p.1
  sec := sec p

lemma rate (T : Track) (p : Plane) (l a : ℝ) :
    (T.shot p l a).κ = T.κ p.1 :=
  congrArg (fun s => -s.k) (T.main_base p)

lemma length (T : Track) (p : Plane) (l a : ℝ) :
    (T.shot p l a).Y - (T.shot p l a).c = l :=
  add_sub_cancel_left _ _

namespace HereE

lemma reply_run (h : T.HereE p (l-x)) : Point.Run (T.reply p l) x := by
  unfold reply
  have r : Point.Run (fun y => (T.echo p (-y)).o) (x-l) := by rw [← neg_sub l]; exact h.back.point
  simpa only [neg_sub] using r.shift

lemma val (h : T.HereE p (l-x)) (a : ℝ) :
    (T.shot p l a).E.q x = T.Q p (l-x) := h.q_eq.symm

lemma slope (h : T.HereE p (l-x)) (a : ℝ) :
    (T.shot p l a).E.k x = -T.K p (l-x) := by rw [K,h.k_eq,neg_neg]; rfl

lemma d1 (h : T.HereE p (l-x)) (a : ℝ) :
    deriv (T.shot p l a).E.q x = T.K p (l-x) :=
  h.reply_run.dq.deriv.trans h.k_eq.symm

lemma nearby (h : T.HereE p (l-x)) : ∀ᶠ y in 𝓝 x, T.HereE p (l-y) :=
  (continuousAt_const.prodMk (continuousAt_const.sub continuousAt_id)).eventually h.ev

lemma d2 (h : T.HereE p (l-x)) (a : ℝ) :
    deriv (deriv (T.shot p l a).E.q) x = -(T.phase p (l-x)).dk :=
  ((h.dk.comp_const_sub _ _).congr_of_eventuallyEq (h.nearby.mono fun _ b => b.d1 a)).deriv

lemma d3 (h : T.HereE p (l-x)) (a : ℝ)
    (hh : State.High T.n (Function.uncurry T.echo) (p,l-x)) :
    deriv (deriv (deriv (T.shot p l a).E.q)) x = T.jerk p (l-x) := by
  have d := ((h.d_dk hh).comp_const_sub _ _).neg
  rw [neg_neg] at d
  exact (d.congr_of_eventuallyEq (h.nearby.mono fun _ b => b.d2 a)).deriv

end HereE

/-! ## Span geometry -/

namespace Span

lemma height (h : T.Span p l a lo) : T.GoodE p (l-a) :=
  h.good _ ⟨sub_pos.mpr h.length,sub_lt_sub_left h.lower _⟩

lemma reach (h : T.Span p l a lo) (hx : x ∈ Ioo 0 (l-lo))
    (hp : x < l-a ∨ T.Q p (l-a) ≠ 0) : T.Reach p x :=
  (h.good _ hx).here.reach_phase fun y hy =>
    h.q y ⟨hy.1,hy.2.trans_lt hx.2⟩ (hp.imp_left fun b => hy.2.trans_lt b)

lemma mem (_h : T.Span p l a lo) (hx : x ∈ Ioo lo ((T.shot p l a).Y - (T.shot p l a).c)) :
    l-x ∈ Ioo 0 (l-lo) := by
  rw [Track.length] at hx
  exact ⟨sub_pos.mpr hx.2,sub_lt_sub_left hx.1 _⟩

open Radial in
lemma gas (h : T.Span p l a lo) (hx : l-x ∈ Ioo 0 (l-lo)) :
    (T.shot p l a).GasE x := by
  have e := (h.good _ hx).here
  intro z hz
  dsimp only
  rw [show (T.shot p l a).h = a from rfl,h.height.here.val a]
  let s := T.echo p (l-x)
  change 0 < s.o.f z ↔ (energy s.o.q z ∈ sec p ∧ energy s.o.q z < z) ∨
    (-energy s.o.q z ∈ T.first p.1 ∧ (a < x ∨ T.Q p (l-a) ≠ 0))
  by_cases b : a < x ∨ T.Q p (l-a) ≠ 0
  · have d := b.imp_left fun u => sub_lt_sub_left u l
    have q : 0 ≤ s.o.q := (h.q _ hx d).le.trans_eq e.q_eq
    have occ' : occ s.b = T.first p.1 := by
      rw [show s = _ from e.out (h.reach hx d), outgoing,State.rev_occ_b,occ_a]
    rw [and_iff_left b,and_iff_left (energy_lt q hz), e.ok.gas_positive q hz,e.occ_a,occ']
  · rw [or_iff_left (fun m => b m.2)]
    push Not at b
    have zero := h.height.here.q_eq.symm.trans b.2
    rw [e.ok.gas_post (e.b_zero ⟨h.height.here.pos,sub_le_sub_left b.1 l⟩ zero) hz,e.occ_a]

lemma inside (h : T.Span p l a lo) (hy : y < T.c p.1 + l - a)
    (hc : T.c p.1 < y) :
    T.Reach p (y-T.c p.1) ∧ T.GoodE p (y-T.c p.1) := by
  have m : y - T.c p.1 ∈ Ioo 0 (l-lo) :=
    ⟨sub_pos.mpr hc,by rarith [hy,h.lower]⟩
  exact ⟨h.reach m (.inl (by rarith [hy])),h.good _ m⟩

lemma here (h : T.Span p l a lo) (hy : y < T.c p.1 + l - a) :
    T.HereI p y := fun hc => (h.inside hy hc).1

lemma positive (h : T.Span p l a lo) (hy : y < T.c p.1 + l - a) :
    (T.main p y).Positive := by
  rcases le_or_gt y (T.c p.1) with b|b
  · rw [main_left b]
    exact (T.good _).positive b
  obtain ⟨r,e⟩ := h.inside hy b
  have q := r.qpos (sub_pos.mpr b)
  have v := e.positive
  rw [e.here.out r,outgoing] at v
  rw [main_right b.le,post,← State.rev_rev (T.w p (y-T.c p.1)) q]
  exact State.rev_positive _ q v

lemma matching (h : T.Span p l a lo) (hy : y < T.c p.1 + l - a)
    (hc : T.c p.1 < y) :
    (T.shot p l a).Match y (T.c p.1 + l - y) := by
  obtain ⟨r,e⟩ := h.inside hy hc
  have b := sub_pos.mpr hc
  constructor
  all_goals
    simp only [shot,Point.radial,Radial.P,reply,main_right hc.le,post,
      show l - (T.c p.1 + l - y) = y - T.c p.1 by rarith,e.here.out r,outgoing]
  · rfl
  · rfl
  · exact State.rev_R ..
  · rfl
  · exact (r.d_w b).comp_sub_const ..
  · exact fun _ hz => State.rev_f _ _ (r.qpos b) r.run.ok hz

theorem frozen (h : T.Span p l a lo) :
    (T.shot p l a).Frozen lo where
  lo_lt := h.lower
  c_lower := (T.good p.1).inbound.lt
  c_lt := lt_sub_iff_add_lt.mpr (add_lt_add_right h.length _)
  frozenI y hy := (h.here hy).run.frozen (h.here hy).lock (h.positive hy)
  frozenE x hlo hx := by
    have e := h.good _ (h.mem ⟨hlo,hx⟩)
    exact e.here.reply_run.frozen e.here.lock e.positive
  core y hy := by
    have hc : y ≤ T.c p.1 := hy.trans (T.good p.1).inbound.lt.le
    have core : (T.main p y).Core y := by rw [main_left hc]; exact (T.good _).core hy
    exact ⟨core.q,core.k,core.R,core.l,congrFun core.f⟩
  matching _ hc hy := h.matching hy hc
  κ_pos := by rw [rate]; exact T.κ_pos _
  κ_le := by rw [rate]; exact T.κ_le _
  kI_neg y hy := by
    change (T.main p y).k < 0
    rw [main_left hy]
    exact ((T.good _).point hy).k
  qI_neg y hy := by
    change (T.main p y).q < 0
    rw [main_left hy.le]
    exact (T.good _).q_neg hy
  qI_c := by
    change (T.main p (T.c p.1)).q = 0
    rw [main_base]
    exact (T.good _).root
  qI_pos _ hc hy := (h.here hy).q_pos hc
  qI_bound _ hc hy := (h.here hy).q_bound hc
  qE_pos _ ha hx := by
    have m := h.mem ⟨h.lower.trans ha,hx⟩
    rw [(h.good _ m).here.val]
    exact h.q _ m (.inl (sub_lt_sub_left ha _))
  qE_bound _ hlo hx := by
    have e := h.good _ (h.mem ⟨hlo,hx⟩)
    exact ⟨e.q.trans_eq e.here.q_eq,e.here.ok.zone.2⟩
  primary := by
    rw [show (1.7:ℝ) = 17/10 by norm_num,show (1.8:ℝ) = 18/10 by norm_num]
    exact Primary.prim_lo _
  secondary := sec_sub _
  gasI _ hy _ hz := (h.here hy).gas hz
  gasE _ hlo hx := h.gas (h.mem ⟨hlo,hx⟩)

end Span

/-! ## Joint regularity -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X} {P : X → Plane} {L A : X → ℝ} {m : ℕ}

/-- Smooth parameters and length; continuous height. -/
structure Setting (T : Track) (P : X → Plane) (L A : X → ℝ) (u : X) : Prop where
  p : ContDiffAt ℝ T.n P u
  l : ContDiffAt ℝ T.n L u
  a : ContinuousAt A u

namespace Setting

variable (c : Setting T P L A u)
include c

lemma argI (y : ℝ) :
    ContDiffAt ℝ T.n (fun r => (P r.1,r.2)) (u,y) :=
  (c.p.comp _ contDiffAt_fst).prodMk contDiffAt_snd

lemma argE (x : ℝ) :
    ContDiffAt ℝ T.n (fun r => (P r.1,L r.1-r.2)) (u,x) :=
  (c.p.comp _ contDiffAt_fst).prodMk ((c.l.comp _ contDiffAt_fst).sub contDiffAt_snd)

lemma marks (h : T.Span (P u) (L u) (A u) lo) (hm : m ≤ T.n) :
    Shot.Marks m (fun t => T.shot (P t) (L t) (A t)) u := by
  have cc := (T.c_cd _).comp u c.p.fst
  have m' : (m : ℕ∞ω) ≤ T.n := by exact_mod_cast hm
  refine ⟨cc.of_le m',(cc.add c.l).of_le m',c.a,fun y hc hy => ?_⟩
  have hr := (h.inside hy hc).1.w_cd (sub_pos.mpr hc)
  exact (hr.comp (u,y) ((argI c y).fst.prodMk
    (contDiffAt_snd.sub (cc.comp (u,y) contDiffAt_fst)))).of_le m'

lemma low (h : T.Span (P u) (L u) (A u) lo) (hm : m ≤ T.n) :
    Shot.Low m (fun t => T.shot (P t) (L t) (A t)) u lo where
  toMarks := c.marks h hm
  I y hy := Point.Low.lowAt (F := fun t => T.main (P t))
    ((h.here hy).low.comp
      (y := (u,y)) (f := fun r => (P r.1,r.2)) (c.argI y)) hm
  E x hlo hx := Point.Low.lowAt (F := fun t => T.reply (P t) (L t))
    ((h.good _ (h.mem ⟨hlo,hx⟩)).here.low.point.comp
      (y := (u,x)) (f := fun r => (P r.1,L r.1-r.2)) (c.argE x)) hm

lemma high (h : T.HighSpan (P u) (L u) (A u) lo) (hm : m ≤ T.n) :
    Shot.High m (fun t => T.shot (P t) (L t) (A t)) u lo where
  toMarks := c.marks h.toSpan hm
  I y hy := Point.High.regularAt (F := fun t => T.main (P t))
    (((h.here hy).high h.narrow).comp
      (y := (u,y)) (f := fun r => (P r.1,r.2)) (c.argI y)) hm
  E x hlo hx := Point.High.regularAt (F := fun t => T.reply (P t) (L t))
    ((h.high _ (h.mem ⟨hlo,hx⟩)).point.comp
      (y := (u,x)) (f := fun r => (P r.1,L r.1-r.2)) (c.argE x)) hm
  dlI y hy := (h.here hy).run.focus_cont
    ((((h.here hy).high h.narrow).D T.order).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  dlE x hlo hx := by
    have m' := h.mem ⟨hlo,hx⟩
    exact (h.good _ m').here.reply_run.focus_cont
      ((((h.high _ m').point.D T.order).comp (f := fun t => (P u,L u-t)) x
        (contDiffAt_const.prodMk (contDiffAt_const.sub contDiffAt_id))).continuousAt)

end Setting
end

/-! ## Rolling -/

namespace Cross

lemma root (h : T.Cross p a lo) :
    (T.shot p (T.last p + a) a).E.q a = 0 := by
  rw [h.height.here.val,add_sub_cancel_right]
  exact h.simple.root

lemma rate (h : T.Cross p a lo) : (T.shot p (T.last p + a) a).χ ∈ Ioc 0 1 := by
  change -(T.shot p _ a).E.k a ∈ _
  rw [h.height.here.slope,neg_neg,add_sub_cancel_right]
  exact h.simple.k

lemma after (h : T.Cross p a lo) (hx : lo < x) (ha : x < a) :
    (T.shot p (T.last p + a) a).E.q x < 0 := by
  have up := sub_lt_sub_left hx (T.last p + a)
  rw [(h.good _ ⟨sub_pos.mpr (ha.trans h.length),up⟩).here.val]
  exact h.neg _ ⟨by rarith [ha],up⟩

end Cross

variable {m : ℕ}

def roll (T : Track) (a : ℝ) (p : Plane) (s : ℝ) :=
  T.shot (ramp p s) (T.last (ramp p s) + a) a

lemma roll_setting {s : ℝ} (h : T.Cross (ramp p s) a lo) :
    Setting T (ramp p) (fun t => T.last (ramp p t) + a) (fun _ => a) s :=
  ⟨(ramp.cd ..).contDiffAt, (h.simple.cd.comp s (ramp.cd ..).contDiffAt).add contDiffAt_const,
    continuousAt_const⟩

lemma rolling (hm : m ≤ T.n)
    (h : ∀ s, T.Cross (ramp p s) a lo)
    (high : T.HighSpan p (T.last p + a) a lo) :
    Shot.Rolling m (T.shot p (T.last p + a) a) (T.roll a p) lo where
  frozen s := (h s).frozen
  low s := (roll_setting (h s)).low (h s).toSpan hm
  final_high := Setting.high (P := fun _ => p) (L := fun _ => T.last p+a) (A := fun _ => a)
    ⟨contDiffAt_const,contDiffAt_const,continuousAt_const⟩ high hm
  fixed_h _ := rfl
  root s := (h s).root
  rate s := (h s).rate
  q_neg s _ := (h s).after
  early s hs := by rw [roll,roll,ramp.start p hs,ramp.start p le_rfl]
  start_prim := by rw [roll,ramp.start p le_rfl]; exact Primary.prim_empty _ T.start
  start_sec := by rw [roll,ramp.start p le_rfl]; exact sec_empty (volume_zero _)
  late s hs := by rw [roll,ramp.finish p hs]

lemma HighSpan.access (h : T.HighSpan p l a lo) (hp : 0 ≤ p.2)
    (s : T.Simple p) (hl : l-a = T.last p) (hm : m ≤ T.n) :
    Shot.Accessible m (T.shot p l a) := by
  have : l = T.last p + a := sub_eq_iff_eq_add.mp hl
  subst l
  obtain ⟨d,d₁,d₂,c⟩ := s.ramp hp h.lower
  exact ⟨_,_,rolling hm c (h.mono d₁ d₂)⟩

/-! ## Working family -/

lemma same {p' : Plane} {l' a' : ℝ} (he : p.1 = p'.1) :
    (T.shot p l a).SameI (T.shot p' l' a') := by
  have e : T.c p.1 = T.c p'.1 := congrArg _ he
  have g y (hy : y ≤ T.c p'.1) : T.main p y = T.main p' y := by
    rw [main_left (hy.trans e.ge),main_left hy,interior,interior,he]
  exact ⟨e,fun y hy => congrArg Point.q (g y hy),fun y hy => congrArg Point.k (g y hy),
    fun y hy => congrArg Point.R (g y hy),fun y hy => congrArg Point.l (g y hy),
    fun y hy => congrArg Point.f (g y hy)⟩

variable {ε b : ℝ}

namespace Node

lemma at_shift (h : T.Node ε p b) (hx : |x| < 2*b) :
    T.Bowl p (T.center p - x) :=
  h.collar _ (by simpa using hx.le)

lemma at_zero (h : T.Node ε p b) : T.Bowl p (T.center p - 0) :=
  h.at_shift (by rw [abs_zero]; rarith [h.width.1])

lemma double (h : T.Node ε p b) :
    (T.shot p (T.center p) (T.height p)).Double proportion ε b (T.depth p) where
  toFrozen := h.span.frozen
  b_range := h.width
  c_large := h.c_large
  length_large := by rw [length]; exact h.long
  length_ratio := by rw [length]; exact h.ratio
  prim := h.prim
  sec := h.sec
  κ_small := by rw [rate]; exact h.κ_small
  value := by rw [h.at_zero.here.val,sub_zero]; rfl
  k_zero := by rw [h.at_zero.here.slope,sub_zero,h.zero,neg_zero]
  convex x hx := by rw [(h.at_shift hx).here.d2]; exact (h.at_shift hx).curvature
  third := by rw [h.at_zero.here.d3 _ h.at_zero.high]; exact h.at_zero.jerk.le
  collar x hx hx' := by
    rw [(h.at_shift hx').here.val]
    apply h.outer
    simpa using (show |x| ∈ Icc _ _ from ⟨hx,hx'.le⟩)
  h_range := h.height
  h_zero := h.height_zero
  h_split d := by
    have s := h.simple d
    refine ⟨h.height_split s,?_⟩
    exact (h.span.height.here.val _).trans (by rw [s.root.center_height]; exact s.root)

lemma access (h : T.Node ε p b) (hm : m ≤ T.n) (d : T.depth p < 0) :
    Shot.Accessible m (T.shot p (T.center p) (T.height p)) :=
  h.span.access h.pos.le (h.simple d) (h.simple d).root.center_height hm

end Node

def family (T : Track) (s d : ℝ) :=
  let p := T.runAt (s,d)
  T.shot p (T.center p) (T.height p)

lemma Settings.setting {b : ℝ → ℝ} {s d : ℝ} (h : T.Settings ε b s d) :
    Setting T T.runAt (T.center ∘ T.runAt) (T.height ∘ T.runAt) (s,d) :=
  ⟨h.1,h.2.2.cd.comp _ h.1,h.2.2.height_cont.comp h.1.continuousAt⟩

theorem work (he : 0 < ε) (n : ℕ) : Nonempty (Shot.Work proportion ε n) := by
  obtain ⟨T,e,b,r,cb,cr,pr,h⟩ := exists_settings ⟨n+2,by omega⟩ he
  have hn : n ≤ T.n := e.symm ▸ (show n ≤ n+2 by omega)
  exact ⟨{
    shot := T.family
    radius := r
    b := b
    radius_pos := pr
    smooth_radius := cr
    smooth_b := cb
    geometry := fun s d hd => by
      have g := (h s d hd).2.2.double
      rw [(h s d hd).2.1] at g
      exact g
    high := fun s d hd => (h s d hd).setting.high (h s d hd).2.2.span hn
    sameI := fun _ _ _ => same rfl
    access := fun s d hd u => (h s d hd).2.2.access hn ((h s d hd).2.1.trans_lt u)
    tiny := fun _ ha => by
      obtain ⟨s,hs,hk⟩ := T.far_run ha
      exact ⟨s,hs,(T.rate ..).trans_lt hk⟩
  }⟩

end Track

/-- The radial shooting theorem. -/
theorem makeShots : Shots where
  exists_work := ⟨Track.proportion,Track.proportion_pos,fun _ => Track.work⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Shooting.makeShots

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
