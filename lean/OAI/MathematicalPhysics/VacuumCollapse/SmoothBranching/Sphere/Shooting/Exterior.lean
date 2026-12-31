module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Crest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exterior field; phase equations

Continue `Track` from the crest. Variable x in this file is flight distance,
I-radius minus c. Chart E physical radius is for now -x. The E field (`echo`)
agrees with the reverse of the crest for positive runs. It will also cover through
and past its first horizon (the second horizon of the shot).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

lemma pick_small {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : X → ℝ → Prop}
    (h : ∀ x, ∃ d, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ e ∈ Ioc 0 d, P y e) :
    ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, 0 < f x ∧ P x (f x) := by
  let s (x : X) := {d | 0 < d ∧ ∀ e ∈ Ioc 0 d, P x e}
  have c (x : X) : Convex ℝ (s x) :=
    OrdConnected.convex ⟨fun _ ha _ hb _ hd => ⟨ha.1.trans_le hd.1,
      fun e he => hb.2 e ⟨he.1,he.2.trans hd.2⟩⟩⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ X) (n := ⊤) c fun x =>
      let ⟨d,hd,H⟩ := h x; ⟨d,H.mono fun _ hy => ⟨hd,hy⟩⟩
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x =>
    ⟨(hg x).1,(hg x).2 _ ⟨(hg x).1,le_rfl⟩⟩⟩

lemma local_small {X : Type} [TopologicalSpace X] {x : X} {P : X → ℝ → Prop}
    (h : ∀ᶠ r in 𝓝 (x, (0:ℝ)), P r.1 r.2) :
    ∃ d, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ e, |e| ≤ d → P y e := by
  obtain ⟨_,hu,_,hv,i⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨d,hd,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  exact ⟨d,hd,eventually_of_mem hu fun y hy e he =>
    i (a := (y,e)) ⟨hy,j (by simpa [Real.dist_eq] using he)⟩⟩

namespace Track

/-! ## Feeding the returning wave -/

variable (T : Track)

lemma choose_cut :
    ∃ f, ContDiff ℝ ∞ f ∧ ∀ p, 0 < f p ∧ T.Reach p (f p) := by
  apply pick_small
  intro p
  obtain ⟨d,hd,H⟩ := local_small (T.reach_zero p).eventually
  exact ⟨d,hd,H.mono fun _ hy e he => hy e ((abs_of_pos he.1).symm ▸ he.2)⟩

def cut := T.choose_cut.choose

lemma cut_cd : ContDiff ℝ T.n T.cut := T.choose_cut.choose_spec.1.of_le (WithTop.coe_le_coe.mpr (le_top (a := (T.n : ℕ∞))))
lemma cut_pos (p : Plane) : 0 < T.cut p := (T.choose_cut.choose_spec.2 p).1
lemma cut_reach (p : Plane) : T.Reach p (T.cut p) := (T.choose_cut.choose_spec.2 p).2

def outgoing (p : Plane) (x : ℝ) := (T.crest p x).rev (T.w p x)

def returnWave : Wave T.n :=
  ⟨-1,by norm_num,fun p => T.outgoing p (T.cut p), T.cut,T.order⟩

variable {T} {p : Plane} {x y : ℝ}

lemma Reach.out_high (h : T.Reach p x) (hx : 0 < x) :
    State.High T.n (Function.uncurry T.outgoing) (p,x) :=
  h.high.rev (h.qpos hx) (h.w_cd hx)

lemma Reach.out_run (h : T.Reach p (-x)) (hx : 0 < -x) :
    State.Run (fun y => T.outgoing p (-y)) x := by
  apply State.Run.rev T.order h.run _ (h.qpos hx) h.lock (hasDerivAt_neg x)
  · simpa only [one_div,mul_neg_one] using! (h.d_w hx).comp x (hasDerivAt_neg x)
  · exact (h.out_high hx).comp (f := fun y => (p,-y))
      (contDiffAt_const.prodMk contDiffAt_id.neg)

lemma Reach.out_lock (h : T.Reach p x) (hx : 0 < x) :
    (T.outgoing p x).o.Lock :=
  h.run.ok.rev_lock _ (h.qpos hx) h.lock

lemma Reach.out_a (h : T.Reach p x) (hx : 0 < x) :
    occ (T.outgoing p x).a = sec p := by
  rw [outgoing, State.rev_occ_a,T.occ_b p x (h.qpos hx)]

lemma ret_s (T : Track) : T.returnWave.s = -1 := rfl

lemma ret_good (T : Track) (p : Plane) : T.returnWave.Good p where
  seed := ((T.cut_reach p).out_high (T.cut_pos p)).comp
    (f := fun u => (u,T.cut u)) (contDiffAt_id.prodMk T.cut_cd.contDiffAt)
  lock := .of_forall fun u => (T.cut_reach u).out_lock (T.cut_pos u)
  sign := by rw [ret_s,neg_neg,one_mul]; exact (T.cut_reach p).qpos (T.cut_pos p)
  base := T.cut_cd.contDiffAt

/-! ## E domain -/

def echo (T : Track) (p : Plane) (x : ℝ) :=
  if x ≤ T.cut p then T.outgoing p x else T.returnWave.front p x

structure HereE (T : Track) (p : Plane) (x : ℝ) : Prop where
  pos : 0 < x
  wave : T.cut p ≤ x → T.returnWave.Here p x

lemma echo_wave (hx : T.cut p ≤ x) : T.echo p x = T.returnWave.front p x := by
  rcases hx.eq_or_lt with (rfl|hx)
  · rw [echo,ite_eq_left le_rfl]; exact (T.ret_good p).front.symm
  · exact ite_eq_right hx.not_ge

lemma before_cut (hx : 0 < x) (hc : x ≤ T.cut p) : T.HereE p x :=
  ⟨hx,fun h => hc.antisymm h ▸ (T.ret_good p).here⟩

lemma reach_before (hx : 0 < x) (hc : x ≤ T.cut p) : T.Reach p x :=
  (T.cut_reach p).seg (mem_uIcc_of_le hx.le hc)

namespace HereE

lemma le (h : T.HereE p x) (hy : 0 < y) (hl : y ≤ x) : T.HereE p y :=
  ⟨hy,fun hc => (h.wave (hc.trans hl)).seg (mem_uIcc_of_le hc hl)⟩

lemma ev (h : T.HereE p x) : ∀ᶠ r in 𝓝 (p,x), T.HereE r.1 r.2 := by
  have he : ∀ᶠ r in 𝓝 (p,x), 0 < r.2 := continuousAt_snd.eventually (eventually_gt_nhds h.pos)
  rcases lt_or_ge x (T.cut p) with (hl|hc)
  · filter_upwards [he,continuousAt_snd.eventually_lt
      (T.cut_cd.continuous.continuousAt.comp continuousAt_fst) hl] with r hp hl
    exact before_cut hp hl.le
  · exact (he.and (h.wave hc).eventually).mono fun _ a => ⟨a.1,fun _ => a.2⟩

lemma out (h : T.HereE p x) (hr : T.Reach p x) : T.echo p x = T.outgoing p x := by
  rcases le_or_gt x (T.cut p) with (hl|hc)
  · exact ite_eq_left hl
  rw [echo_wave hc.le]
  let X := -T.cut p
  have i y (hy : y ∈ uIcc X (-x)) : -y ∈ Icc (T.cut p) x := by
    rw [uIcc_of_ge (neg_le_neg hc.le)] at hy
    exact ⟨le_neg.mpr hy.2,neg_le.mp hy.1⟩
  have pos y hy := (T.cut_pos p).trans_le (i y hy).1
  have r y hy : T.Reach p (-y) := hr.seg (mem_uIcc_of_le (pos y hy).le (i y hy).2)
  have e := State.unique
    (fun y hy => (r y hy).out_run (pos y hy))
    (fun y hy => ((h.wave hc.le).seg (mem_uIcc_of_le (i y hy).1 (i y hy).2)).run_neg T.ret_s)
    (by dsimp [X]; simpa only [neg_neg] using! (T.ret_good p).front.symm)
    (fun y hy _ => ((r y hy).qpos (pos y hy)).ne')
  simpa only [neg_neg] using e.symm

lemma ev_out (h : T.HereE p x) (hr : T.Reach p x) :
    Function.uncurry T.echo =ᶠ[𝓝 (p,x)] Function.uncurry T.outgoing :=
  (h.ev.and hr.eventually).mono fun _ a => a.1.out a.2

lemma ev_cut (hc : T.cut p < x) :
    ∀ᶠ r in 𝓝 (p,x), T.cut r.1 < r.2 :=
  (T.cut_cd.continuous.continuousAt.comp continuousAt_fst).eventually_lt continuousAt_snd hc

lemma ev_wave (hc : T.cut p < x) :
    Function.uncurry T.echo =ᶠ[𝓝 (p,x)] Function.uncurry T.returnWave.front :=
  (ev_cut hc).mono fun _ a => echo_wave a.le

lemma low (h : T.HereE p x) : State.Low T.n (Function.uncurry T.echo) (p,x) := by
  rcases le_or_gt x (T.cut p) with (hl|hc)
  · have hr := reach_before h.pos hl
    exact (hr.out_high h.pos).low.congr (h.ev_out hr)
  · exact (h.wave hc.le).low.congr (ev_wave hc)

lemma cont (h : T.HereE p x) : ContinuousAt (Function.uncurry T.echo) (p,x) := h.low.cont

lemma cont_x (h : T.HereE p x) : ContinuousAt (T.echo p) x :=
  h.cont.comp (f := fun y => (p,y)) (continuousAt_const.prodMk_nhds continuousAt_id)

lemma ok (h : T.HereE p x) : (T.echo p x).Ok := h.low.ok

lemma run (h : T.HereE p (-x)) : State.Run (fun y => T.echo p (-y)) x := by
  rcases le_or_gt (-x) (T.cut p) with (hl|hc)
  · have hr := reach_before h.pos hl
    exact (hr.out_run h.pos).congr (continuousAt_id.neg.eventually (section_eq (h.ev_out hr)))
  · exact ((h.wave hc.le).run_neg T.ret_s).congr
      (continuousAt_id.neg.eventually (section_eq (ev_wave hc)))

lemma back (h : T.HereE p x) : State.Run (fun y => T.echo p (-y)) (-x) :=
  run (by simpa only [neg_neg] using h)

lemma lock (h : T.HereE p x) : (T.echo p x).o.Lock := by
  rcases le_or_gt x (T.cut p) with (hl|hc)
  · have hr := reach_before h.pos hl
    rw [h.out hr]; exact hr.out_lock h.pos
  · rw [echo_wave hc.le]; exact (h.wave hc.le).lock

lemma occ_a (h : T.HereE p x) : occ (T.echo p x).a = sec p := by
  rcases le_or_gt x (T.cut p) with (hl|hc)
  · have hr := reach_before h.pos hl
    rw [h.out hr]; exact hr.out_a h.pos
  · rw [echo_wave hc.le,(h.wave hc.le).occ_a]
    exact (T.cut_reach p).out_a (T.cut_pos p)

lemma lt_root (h : T.HereE p x) (hz : (T.echo p x).o.q = 0) : T.cut p < x := by
  by_contra! hl
  have hr := reach_before h.pos hl
  rw [h.out hr] at hz; exact (hr.qpos h.pos).ne' hz

lemma b_zero (h : T.HereE p x) (hy : y ∈ Ioc 0 x) (hz : (T.echo p y).o.q = 0) :
    (T.echo p x).b = 0 := by
  have hc := ((h.le hy.1 hy.2).lt_root hz).le
  rw [echo_wave hc] at hz
  rw [echo_wave (hc.trans hy.2)]
  exact (h.wave (hc.trans hy.2)).b_zero (mem_uIcc_of_le hc hy.2) hz

/-! ### Positive runs include the whole I solution -/

lemma reach (h : T.HereE p x) (hp : ∀ y ∈ Ioc 0 x, 0 < (T.echo p y).o.q) :
    T.Reach p x := by
  by_contra hn
  obtain ⟨y,hy,hf,H⟩ := first_failure h.pos.le (T.reach_zero p) hn fun _ _ hr =>
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hr.eventually).mono fun _ hu _ => hu
  have he := h.le hy.1 hy.2
  have ev : ∀ᶠ u in 𝓝[<] y, (T.echo p u).rev (-(T.w p u)) = T.crest p u := by
    filter_upwards [Ioo_mem_nhdsLT hy.1] with u hu
    have hr : T.Reach p u := H u ⟨hu.1.le,hu.2⟩
    rw [(he.le hu.1 hu.2.le).out hr,outgoing]
    exact State.rev_rev _ (hr.qpos hu.1)
  have cq := State.cQ he.cont_x
  apply hf
  refine reach_limit (k := -(T.echo p y).o.k) (l := (T.echo p y).o.p / (T.echo p y).o.q)
    hy.1 H ?_ ?_ ?_ (hp y hy) he.ok.zone
  · exact (State.cK he.cont_x).neg.continuousWithinAt.tendsto.congr' (ev.mono fun _ e =>
      congrArg (fun s => s.o.k) e)
  · exact (((State.p_cont.comp he.cont_x).div cq (hp y hy).ne').continuousWithinAt).tendsto.congr'
      (ev.mono fun _ e => congrArg (fun s => s.o.l) e)
  · exact cq.continuousWithinAt.tendsto.congr' (ev.mono fun _ e => congrArg (fun s => s.o.q) e)

private lemma sign_wave (hp : ∀ y ∈ Ioo 0 x, 0 < (T.echo p y).o.q)
    (y : ℝ) (hy : y ∈ Ico (T.cut p) x) :
    0 < -T.returnWave.s * (T.returnWave.front p y).o.q := by
  rw [ret_s,neg_neg,one_mul,← echo_wave hy.1]
  exact hp y ⟨(T.cut_pos p).trans_le hy.1,hy.2⟩

lemma high_root (h : T.HereE p x) (hz : (T.echo p x).o.q = 0)
    (hp : ∀ y ∈ Ioo 0 x, 0 < (T.echo p y).o.q)
    (hk : -Wave.tiny T.n < (T.echo p x).o.k) :
    State.High T.n (Function.uncurry T.echo) (p,x) := by
  have hc := h.lt_root hz
  rw [echo_wave hc.le] at hk
  exact ((h.wave hc.le).high_first hc (sign_wave hp) hk).congr (ev_wave hc)

lemma root (h : T.HereE p x) (hz : (T.echo p x).o.q = 0)
    (hk : (T.echo p x).o.k ≠ 0) :
    ∃ g, g p = x ∧ ContDiffAt ℝ T.n g p ∧ ∀ᶠ u in 𝓝 p, (T.echo u (g u)).o.q = 0 := by
  have hc := h.lt_root hz
  rw [echo_wave hc.le] at hz hk
  obtain ⟨g,hg⟩ := (h.wave hc.le).root hz hk
  refine ⟨g,hg.eq,hg.cd,?_⟩
  filter_upwards [hg.root,T.cut_cd.continuous.continuousAt.eventually_lt hg.cd.continuousAt
    (hg.eq.symm ▸ hc)] with u hu hc
  rw [echo_wave hc.le]; exact hu.2

lemma advance (hx : 0 < x) (h : ∀ y ∈ Ioo 0 x, T.HereE p y)
    (hp : ∀ y ∈ Ioo 0 x, 0 < (T.echo p y).o.q)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ y in 𝓝[<] x, (T.echo p y).o.q ∈ Icc (-1) 19 ∧
      |(T.echo p y).o.k| ≤ C ∧ |(T.echo p y).o.l| ≤ C) :
    T.HereE p x := by
  rcases le_or_gt x (T.cut p) with (hl|hl)
  · exact before_cut hx hl
  refine ⟨hx,fun _ => Wave.advance hl
    (fun y hy => (h y ⟨(T.cut_pos p).trans_le hy.1,hy.2⟩).wave hy.1) (sign_wave hp) hc ?_⟩
  filter_upwards [hb,Ioo_mem_nhdsLT hl] with y b hy
  rw [← echo_wave hy.1.le]; exact b

end HereE
end Track

/-! ## Phase variables -/

/-- Variables continuous in either chart. Orientation always I.
Here z is `Point.x` in chart I, not a velocity coordinate. -/
abbrev Face := (ℝ × ℝ) × (ℝ × ℝ) × Packet × Packet

def total (w ρ τ : Packet) := band.int (w * (ρ+τ))

namespace Face

def mk (q k z G : ℝ) (ρ τ : Packet) : Face := ((q,k),(z,G),ρ,τ)

variable (s : Face)

def q := s.1.1
def k := s.1.2
def z := s.2.1.1
def G := s.2.1.2
def ρ := s.2.2.1
def τ := s.2.2.2

def P := (1-s.z^2)/2

def A := band.int s.ρ
def B := band.int s.τ

def sum (f : ℝ → ℝ → ℝ) := total (band.pull (f s.q)) s.ρ s.τ
def C := s.sum cc

def dk := -2+3*s.G+3*s.C
def dz := 2*s.G+s.C-1

structure Valid : Prop where
  zone : s.q ∈ zone
  ρ : ∀ e, 0 ≤ s.ρ e
  τ : ∀ e, 0 ≤ s.τ e
  first : ∀ e, 0 < s.ρ e → 3 ≤ e.1^2
  second : ∀ e, 0 < s.τ e → e.1 ∈ shore
  stride : s.k = s.z+s.A-s.B
  balance : s.q = s.P + s.sum stretch + s.z*(s.A - s.B)
  qG : s.q*s.G = s.P

variable {s} {n : ℕ∞ω}
lemma q_cd : ContDiffAt ℝ n q s := contDiffAt_id.fst.fst
lemma k_cd : ContDiffAt ℝ n k s := contDiffAt_id.fst.snd
lemma z_cd : ContDiffAt ℝ n z s := contDiffAt_id.snd.fst.fst
lemma G_cd : ContDiffAt ℝ n G s := contDiffAt_id.snd.fst.snd
lemma ρ_cd : ContDiffAt ℝ n ρ s := contDiffAt_id.snd.snd.fst
lemma τ_cd : ContDiffAt ℝ n τ s := contDiffAt_id.snd.snd.snd

lemma A_cd : ContDiffAt ℝ n A s := band.int.contDiff.comp_contDiffAt s ρ_cd
lemma B_cd : ContDiffAt ℝ n B s := band.int.contDiff.comp_contDiffAt s τ_cd

lemma C_cd {m : ℕ} (h : s.q ∈ zone) : ContDiffAt ℝ m C s :=
  band.int.contDiff.comp_contDiffAt s
    (((cc_coeff.cd h).comp s q_cd).mul (ρ_cd.add τ_cd))

lemma dk_cd {m : ℕ} (h : s.q ∈ zone) : ContDiffAt ℝ m dk s :=
  (contDiffAt_const.add (contDiffAt_const.mul G_cd)).add (contDiffAt_const.mul (C_cd h))
lemma q_cont : ContinuousAt q s := (q_cd (n := 0)).continuousAt
lemma k_cont : ContinuousAt k s := (k_cd (n := 0)).continuousAt
lemma z_cont : ContinuousAt z s := (z_cd (n := 0)).continuousAt
lemma G_cont : ContinuousAt G s := (G_cd (n := 0)).continuousAt
lemma ρ_cont : ContinuousAt ρ s := (ρ_cd (n := 0)).continuousAt
lemma τ_cont : ContinuousAt τ s := (τ_cd (n := 0)).continuousAt
lemma A_cont : ContinuousAt A s := (A_cd (n := 0)).continuousAt
lemma B_cont : ContinuousAt B s := (B_cd (n := 0)).continuousAt

lemma dk_cont (h : s.q ∈ zone) : ContinuousAt dk s := (dk_cd (m := 0) h).continuousAt

lemma Valid.A (h : s.Valid) : 0 ≤ s.A := band.int_nn h.ρ
lemma Valid.B (h : s.Valid) : 0 ≤ s.B := band.int_nn h.τ

end Face

lemma total_swap (w a b : Packet) : total w a b = total w b a := by
  unfold total; rw [add_comm]

namespace State

variable (s : State)

def faceI := Face.mk s.o.q s.o.k s.o.x s.o.G s.ρ s.τ
def faceE := Face.mk s.o.q (-s.o.k) (-s.o.x) s.o.G s.τ s.ρ

variable {s} {n : ℕ}

lemma rev_face (w : ℝ) (hq : 0 < s.o.q) : (s.rev w).faceE = s.faceI := by
  rw [faceE,rev_q,rev_k,neg_neg,rev_x w hq,neg_neg,rev_G w hq,rev_τ,rev_ρ]; rfl

lemma faceI_cd : ContDiffAt ℝ n faceI s :=
  ((cdQ contDiffAt_id).prodMk (cdK contDiffAt_id)).prodMk
    ((x_cd.prodMk G_cd).prodMk (ρ_cd.prodMk τ_cd))

lemma faceE_cd : ContDiffAt ℝ n faceE s :=
  ((cdQ contDiffAt_id).prodMk (cdK contDiffAt_id).neg).prodMk
    ((x_cd.neg.prodMk G_cd).prodMk (τ_cd.prodMk ρ_cd))

lemma faceE_sum (s : State) (f : ℝ → ℝ → ℝ) : s.faceE.sum f = s.total f :=
  total_swap _ _ _

lemma Ok.faceE_C (h : s.Ok) : s.faceE.C = s.o.C := by
  rw [Face.C,faceE_sum,h.C]; rfl

lemma Ok.faceI_C (h : s.Ok) : s.faceI.C = s.o.C := h.C.symm

lemma Ok.faceI_dk (h : s.Ok) : s.faceI.dk = s.o.dk := h.dk.symm

lemma Ok.faceE_dk (h : s.Ok) : s.faceE.dk = s.o.dk := by
  rw [Face.dk,h.faceE_C]; rfl

end State

/-! ## Continuous phase, smooth on the open span and through a critical shot -/

namespace Track

open Classical in
def phase (T : Track) (p : Plane) (x : ℝ) : Face :=
  if T.Reach p x then (T.crest p x).faceI else (T.echo p x).faceE

variable {T : Track} {p : Plane} {x : ℝ}

namespace Reach

lemma phase (h : T.Reach p x) : T.phase p x = (T.crest p x).faceI := ite_eq_left h

lemma ev_phase (h : T.Reach p x) :
    Function.uncurry T.phase =ᶠ[𝓝 (p,x)] fun r => (T.crest r.1 r.2).faceI :=
  h.eventually.mono fun _ a => phase a

lemma phase_cd (h : T.Reach p x) : ContDiffAt ℝ T.n (Function.uncurry T.phase) (p,x) :=
  (State.faceI_cd.comp (p,x) h.high.cd).congr_of_eventuallyEq h.ev_phase

lemma q_eq (h : T.Reach p x) : (T.phase p x).q = (T.crest p x).o.q := by rw [h.phase]; rfl
lemma k_eq (h : T.Reach p x) : (T.phase p x).k = (T.crest p x).o.k := by rw [h.phase]; rfl
lemma z_eq (h : T.Reach p x) :
    (T.phase p x).z = -1 + 2*(T.phase p x).q*(T.crest p x).o.l := by
  rw [h.phase]; exact (T.crest p x).o.x_eq

lemma phase_pos (h : T.Reach p x) (hx : 0 < x) : 0 < (T.phase p x).q :=
  h.q_eq.symm ▸ h.qpos hx

lemma first_band (h : T.Reach p x) (e : band.S) (he : 0 < (T.phase p x).ρ e) :
    e.1 ∈ T.first p.1 := by
  rw [← T.occ_a p x,occ_eval,← State.ρ_pos]
  rw [h.phase] at he; exact he

lemma valid (h : T.Reach p x) : (T.phase p x).Valid := by
  let s := T.crest p x
  rw [h.phase]
  refine ⟨h.run.ok.zone,s.ρ_nn,s.τ_nn,?_,?_,h.run.ok.stride h.lock,h.run.ok.balance h.lock,?_⟩
  · exact fun e he => (Primary.prim_sq _ (h.first_band e (by rw [h.phase]; exact he))).1.le
  · intro e he
    have ho : e.1 ∈ occ (T.crest p x).b :=
      (occ_eval _ _).mpr ((s.τ_pos e).mp he)
    rcases le_or_gt x 0 with (hx|hx)
    · rw [h.b_zero hx, occ_zero] at ho; exact ho.elim
    rw [T.occ_b p x (h.qpos hx)] at ho
    exact sec_sub p ho
  · change s.o.q*s.o.G = (1-s.o.x^2)/2
    rarith [s.o.G_eq]

end Reach

namespace HereE

lemma phase (h : T.HereE p x) : T.phase p x = (T.echo p x).faceE := by
  by_cases hr : T.Reach p x
  · rw [hr.phase,h.out hr,outgoing,State.rev_face _ (hr.qpos h.pos)]
  · exact ite_eq_right hr

lemma ev_phase (h : T.HereE p x) :
    Function.uncurry T.phase =ᶠ[𝓝 (p,x)] fun r => (T.echo r.1 r.2).faceE :=
  h.ev.mono fun _ a => phase a

lemma phase_cont (h : T.HereE p x) : ContinuousAt (Function.uncurry T.phase) (p,x) :=
  ((State.faceE_cd (n := 0)).continuousAt.comp h.cont).congr_of_eventuallyEq h.ev_phase

lemma phase_cd (h : T.HereE p x) (hh : State.High T.n (Function.uncurry T.echo) (p,x)) :
    ContDiffAt ℝ T.n (Function.uncurry T.phase) (p,x) :=
  (State.faceE_cd.comp (p,x) hh.cd).congr_of_eventuallyEq h.ev_phase

lemma q_eq (h : T.HereE p x) : (T.phase p x).q = (T.echo p x).o.q := by rw [h.phase]; rfl
lemma k_eq (h : T.HereE p x) : (T.phase p x).k = -(T.echo p x).o.k := by rw [h.phase]; rfl
lemma z_eq (h : T.HereE p x) :
    (T.phase p x).z = 1 - 2*(T.phase p x).q*(T.echo p x).o.l := by
  rw [h.q_eq,h.phase]
  change -(T.echo p x).o.x = _
  rarith [(T.echo p x).o.x_eq]

lemma reach_phase (h : T.HereE p x) (hp : ∀ y ∈ Ioc 0 x, 0 < (T.phase p y).q) :
    T.Reach p x :=
  h.reach fun y hy => (hp y hy).trans_eq (h.le hy.1 hy.2).q_eq

lemma post (h : T.HereE p x) (hn : ¬ T.Reach p x) : (T.echo p x).b = 0 := by
  have hf : ¬ ∀ y ∈ Ioc 0 x, 0 < (T.echo p y).o.q := mt h.reach hn
  push Not at hf
  obtain ⟨y,hy,hq⟩ := hf
  let z := min y (T.cut p)
  have hz := lt_min hy.1 (T.cut_pos p)
  have he u (hu : u ∈ Icc z y) := h.le (hz.trans_le hu.1) (hu.2.trans hy.2)
  have hl : z ≤ y := min_le_left ..
  have hr := reach_before hz (min_le_right ..)
  have hp := (hr.phase_pos hz).trans_eq (he z ⟨le_rfl,hl⟩).q_eq
  obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' (f := fun u => (T.echo p u).o.q) hl
    (fun u hu => (State.cQ (he u hu).cont_x).continuousWithinAt) ⟨hq,hp.le⟩
  exact h.b_zero ⟨hz.trans_le hu.1,hu.2.trans hy.2⟩ hu0

lemma valid (h : T.HereE p x) : (T.phase p x).Valid := by
  by_cases hr : T.Reach p x
  · exact hr.valid
  let s := T.echo p x
  rw [h.phase]
  refine ⟨h.ok.zone,s.τ_nn,s.ρ_nn,?_,?_,?_,?_,?_⟩
  · intro e he
    have : 0 < s.τ e := he
    rw [State.τ_zero (h.post hr)] at this
    exact (lt_irrefl (0:ℝ) this).elim
  · intro e he
    apply sec_sub p
    rw [← h.occ_a,occ_eval,← State.ρ_pos]
    exact he
  · change -s.o.k = -s.o.x+s.B-s.A
    rw [h.ok.stride h.lock]; rarith
  · rw [State.faceE_sum]
    change s.o.q = (1-(-s.o.x)^2)/2 + s.total stretch + -s.o.x*(s.B-s.A)
    rarith [show s.o.q = _ from h.ok.balance h.lock]
  · change s.o.q*s.o.G = (1-(-s.o.x)^2)/2
    rarith [s.o.G_eq]

lemma B_pos (h : T.HereE p x) : 0 < (T.phase p x).B ↔ volumeFactor p ≠ 0 := by
  rw [h.phase]
  change 0 < (T.echo p x).A ↔ _
  rw [State.A_pos,← occ_nonempty,h.occ_a,sec,occ_nonempty,secondary,
    smul_ne_zero_iff,and_iff_left sea_ne]

lemma B_zero (h : T.HereE p x) (hs : volumeFactor p = 0) : (T.phase p x).B = 0 :=
  (not_lt.mp (mt h.B_pos.mp (not_not.mpr hs))).antisymm h.valid.B

lemma horizon (h : T.HereE p x) (hq : (T.phase p x).q = 0) :
    (T.phase p x).z = 1 ∧ (T.phase p x).A = 0 ∧ (T.phase p x).k = 1-(T.phase p x).B := by
  have ha : (T.phase p x).A = 0 := by
    rw [h.phase]; exact State.B_zero (h.ok.zero (h.q_eq.symm.trans hq))
  rw [h.valid.stride,h.z_eq,hq,ha]; simp

end HereE

section
variable (T : Track) (p : Plane)

lemma phase_zero : T.phase p 0 = (T.peak p.1).faceI := by
  rw [(T.reach_zero p).phase,T.crest_zero]

lemma q_zero : (T.phase p 0).q = 0 := by rw [phase_zero]; exact T.peak_q _
lemma k_zero : (T.phase p 0).k = -T.κ p.1 := by rw [phase_zero]; exact T.peak_k _
lemma z_zero : (T.phase p 0).z = -1 := by rw [(T.reach_zero p).z_eq,q_zero]; rarith
lemma B_zero : (T.phase p 0).B = 0 := by rw [phase_zero]; exact State.B_zero (T.peak_b _)
lemma A_zero : (T.phase p 0).A = 1 - T.κ p.1 := by
  have := (T.reach_zero p).valid.stride
  rw [k_zero,z_zero,B_zero] at this; rarith [this]

end

end Track

/-! ## Phase dynamics -/

lemma deriv_back {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {v : X} {x : ℝ}
    (h : HasDerivAt (fun y => f (-y)) v (-x)) :
    HasDerivAt f (-v) x := by
  simpa only [Function.comp_def,neg_neg,neg_smul,one_smul] using! h.scomp_of_eq x (hasDerivAt_neg x) rfl

namespace Track.HereE

variable {T : Track} {p : Plane} {x : ℝ}

lemma phase_x (h : T.HereE p x) :
    T.phase p =ᶠ[𝓝 x] fun y => (T.echo p y).faceE :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.ev_phase

lemma dq (h : T.HereE p x) :
    HasDerivAt (fun y => (T.phase p y).q) (-(T.phase p x).k) x := by
  rw [h.k_eq]
  refine HasDerivAt.congr_of_eventuallyEq (deriv_back ?_) (ecomp h.phase_x Face.q)
  simpa only [neg_neg] using! h.back.point.dq

lemma dk (h : T.HereE p x) :
    HasDerivAt (fun y => (T.phase p y).k) (T.phase p x).dk x := by
  rw [h.phase,h.ok.faceE_dk]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (ecomp h.phase_x Face.k)
  apply neg_neg (T.echo p x).o.dk ▸ deriv_back _
  simpa only [neg_neg] using! h.back.point.dk.neg

lemma dz (h : T.HereE p x) :
    HasDerivAt (fun y => (T.phase p y).z) (T.phase p x).dz x := by
  rw [h.phase,Face.dz,h.ok.faceE_C]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (ecomp h.phase_x Face.z)
  rw [← neg_neg (2*_+_-1)]
  apply deriv_back
  simpa only [neg_neg] using! (h.back.point.dx_lock (by simpa using h.lock)).neg

end Track.HereE

/-- Positive convention: coefficient 2(l-μ). -/
def flux (q l : ℝ) (a : Packet) :=
  (2:ℝ) • (l • a - μ q * a)

lemma flux_eval {q : ℝ} (hq : q ∈ zone) (l : ℝ) (a : Packet) (e : band.S) :
    flux q l a e = 2*(l - mult q e)*a e := by
  simp only [flux, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    smul_eq_mul, μ_eval hq]; rarith

lemma State.Run.dρ {g : ℝ → State} {x : ℝ} (h : State.Run g x) :
    HasDerivAt (fun y => (g y).ρ) (-flux (g x).o.q (g x).o.l (g x).ρ) x := by
  have r := (h.point.dr.exp.pow 2).smul
    ((hasDerivAt_const x band.arg).mul (h.da.pow 2))
  refine r.congr_deriv ?_
  ext e
  simp [flux,State.ρ,dens,State.da]
  rw [show (2 : Packet) e = 2 by rfl]
  rarith

namespace Track

variable {T : Track} {p : Plane} {x : ℝ}

def lI (T : Track) (p : Plane) (x : ℝ) := (T.crest p x).o.l
def lE (T : Track) (p : Plane) (x : ℝ) := (T.echo p x).o.l

lemma Reach.z_l (h : T.Reach p x) :
    (T.phase p x).z = -1 + 2*(T.phase p x).q*T.lI p x := h.z_eq

lemma HereE.z_l (h : T.HereE p x) :
    (T.phase p x).z = 1 - 2*(T.phase p x).q*T.lE p x := h.z_eq

lemma Reach.l_cont (h : T.Reach p x) :
    ContinuousAt (Function.uncurry T.lI) (p,x) :=
  State.cL h.high.cd.continuousAt

lemma HereE.l_cont (h : T.HereE p x) :
    ContinuousAt (Function.uncurry T.lE) (p,x) :=
  State.cL h.cont

def flowI (T : Track) (p : Plane) (x : ℝ) :=
  -flux (T.phase p x).q (T.lI p x) (T.phase p x).ρ

def flowE (T : Track) (p : Plane) (x : ℝ) :=
  flux (T.phase p x).q (T.lE p x) (T.phase p x).τ

lemma Reach.dρ (h : T.Reach p x) :
    HasDerivAt (fun y => (T.phase p y).ρ) (T.flowI p x) x := by
  have ev := (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.ev_phase
  rw [flowI,h.phase]
  exact h.run.dρ.congr_of_eventuallyEq (ecomp ev Face.ρ)

lemma HereE.dτ (h : T.HereE p x) :
    HasDerivAt (fun y => (T.phase p y).τ) (T.flowE p x) x := by
  rw [flowE,h.phase,← neg_neg (flux ..)]
  refine HasDerivAt.congr_of_eventuallyEq (deriv_back ?_) (ecomp h.phase_x Face.τ)
  simpa only [neg_neg] using! h.back.dρ

lemma Reach.dA (h : T.Reach p x) :
    HasDerivAt (fun y => (T.phase p y).A) (band.int (T.flowI p x)) x :=
  band.int.hasFDerivAt.comp_hasDerivAt x h.dρ

lemma HereE.dB (h : T.HereE p x) :
    HasDerivAt (fun y => (T.phase p y).B) (band.int (T.flowE p x)) x :=
  band.int.hasFDerivAt.comp_hasDerivAt x h.dτ

lemma Reach.flow (h : T.Reach p x) (e : band.S) :
    T.flowI p x e = -(2*(T.lI p x - mult (T.phase p x).q e)) * (T.phase p x).ρ e := by
  rw [flowI,ContinuousMap.neg_apply, flux_eval h.valid.zone, neg_mul]

lemma HereE.flow (h : T.HereE p x) (e : band.S) :
    T.flowE p x e = 2*(T.lE p x - mult (T.phase p x).q e) * (T.phase p x).τ e :=
  flux_eval h.valid.zone ..

lemma Reach.current (h : T.Reach p x) (e : band.S) :
    (T.phase p x).q * T.flowI p x e =
      (-(T.phase p x).z - (stretch (T.phase p x).q e)⁻¹) * (T.phase p x).ρ e := by
  rw [h.flow,h.z_l,stretch_mult h.valid.zone e.property]; rarith
lemma HereE.current (h : T.HereE p x) (e : band.S) :
    (T.phase p x).q * T.flowE p x e =
      (-(T.phase p x).z + (stretch (T.phase p x).q e)⁻¹) * (T.phase p x).τ e := by
  rw [h.flow,h.z_l,stretch_mult h.valid.zone e.property]; rarith

end Track

/-! ## Barriers and phase estimates

In the positive-q zone use the barriers |z| ≤ rim, where
rim = 3/(3+q). These imply l ≥ rim/6 on both sides. This beats
the coefficient μ for both bands, so A decreases and B increases
(if active). The vector field crosses either barrier strictly
downward up to B=1, as long as A<1.

Some other useful estimates in this region:
* 1 ≥ G ≥ rim·(1+rim)/6; q,k,k',z' bounded;
* while z ≤ 0, k ≤ 2q-(1-A). Moreover k' ≳ -(4q-k), using
  the primary band's upper energy bound. This gives a lower
  bound on flight distance;
* at q=0 in chart E we have l>.2 if B ≤ 1.
-/

open Radial

def rim (q : ℝ) := 3/(3+q)

namespace rim

variable {q : ℝ}

lemma den (h : q ∈ zone) : 0 < 3+q := by rarith [h.1]

lemma eq (h : q ∈ zone) : rim q * (3+q) = 3 := div_mul_cancel₀ _ (den h).ne'

lemma pos (h : q ∈ zone) : 0 < rim q := div_pos (by norm_num) (den h)

lemma lower (h : q ∈ zone) : 1/8 ≤ rim q := by
  rw [rim,le_div_iff₀ (den h)]
  rarith [h.2]

lemma le (h : q ∈ zone) (hp : 0 ≤ q) : rim q ≤ 1 := by
  rarith [eq h,hp*pos h]

lemma lt (h : q ∈ zone) (hp : 0 < q) : rim q < 1 := by
  rarith [eq h,hp*pos h]

@[simp] lemma zero : rim 0 = 1 := by norm_num [rim]
lemma deriv (h : q ∈ zone) : HasDerivAt rim (-(rim q ^ 2)/3) q := by
  refine ((hasDerivAt_const q 3).div ((hasDerivAt_id' q).const_add 3) (den h).ne').congr_deriv ?_
  dsimp [rim]; field_simp; rarith

lemma cont (h : q ∈ zone) : ContinuousAt rim q := (deriv h).continuousAt

lemma iff {l : ℝ} (h : q ∈ zone) (hp : 0 < q) :
    (1-2*q*l ≤ rim q ↔ rim q / 6 ≤ l) ∧ (1-2*q*l < rim q ↔ rim q / 6 < l) := by
  constructor <;> constructor <;> intro hl
  · by_contra! hf; rarith [hf*hp,hl,eq h]
  · rarith [hl*hp,eq h]
  · by_contra! hf; rarith [hf*hp,hl,eq h]
  · rarith [hl*hp,eq h]

end rim

section

variable {q e : ℝ}

lemma shore_sq (he : e ∈ shore) : 1000000 ≤ e^2 := by rarith [he.1*he.1,he.1]
lemma shore_three (he : e ∈ shore) : 3 ≤ e^2 := by rarith [shore_sq he]

variable (h : q ∈ zone) (hp : 0 ≤ q) (he : e ∈ band.S)
include h he

lemma mult_pos : 0 < mult q e :=
  inv_pos.mpr (mul_pos (disc_b h he) (plus_b _ he))

include hp

lemma disc_lower : e ≤ disc q e :=
  le_of_sq_le_sq (by rarith [hp,disc_sq (gap h he).le]) (disc_b h he).le

lemma disc_prod : e^2 ≤ e*disc q e := by
  rarith [band_pos he*disc_lower h hp he]

lemma stretch_one : 1 ≤ stretch q e :=
  (le_div_iff₀ (band_pos he)).mpr (by simpa only [one_mul] using disc_lower h hp he)

omit hp in
lemma stretch_five : stretch q e ≤ 5 := by
  apply (div_le_iff₀ (band_pos he)).mpr
  have a : 8/5 ≤ e := he.1
  exact le_of_sq_le_sq (by rarith [disc_sq (gap h he).le,h.2,a*a,a]) (by rarith [a])

lemma cc_bound {d : ℝ} (hd : 0 < d) (hl : d ≤ e^2) : cc q e ≤ 1/d := by
  rw [cc,← one_div]
  exact one_div_le_one_div_of_le hd (hl.trans (disc_prod h hp he))

lemma dd_bound (hl : 3 ≤ e^2) : dd q e ≤ 1/36 := by
  rw [dd,div_le_iff₀ (pow_pos (plus_b q he) _),plus]
  rarith [disc_sq (gap h he).le, hp,hl,disc_prod h hp he,cc_bound h hp he (by rarith) hl]

lemma mult_rim (hl : 3 ≤ e^2) : mult q e ≤ rim q / 6 := by
  rw [mult,rim]
  field_simp [rim.den h, plus_b q he, disc_b h he]
  rw [plus]; rarith [disc_sq (gap h he).le, hl,disc_prod h hp he]

lemma mult_shore (hs : e ∈ shore) : mult q e ≤ 1/1000000 := by
  rw [mult,← one_div]
  apply one_div_le_one_div_of_le (by rarith)
  rw [plus]; rarith [disc_sq (gap h he).le, hp,shore_sq hs,disc_prod h hp he]

end

lemma packet_upper {a w : Packet} (ha : ∀ e, 0 ≤ a e) {c : ℝ}
    (h : ∀ e, 0 < a e → w e ≤ c) :
    band.int (w * a) ≤ c * band.int a := by
  rw [← band.int_smul]
  apply band.int_mono
  intro e
  change w e * a e ≤ c * a e
  rcases (ha e).eq_or_lt with (he|he)
  · rw [←he]; simp
  · exact mul_le_mul_of_nonneg_right (h e he) he.le

lemma packet_lower {a w : Packet} (ha : ∀ e, 0 ≤ a e) {c : ℝ}
    (h : ∀ e, 0 < a e → c ≤ w e) :
    c * band.int a ≤ band.int (w * a) := by
  rw [← band.int_smul]
  apply band.int_mono
  intro e
  change c * a e ≤ w e * a e
  rcases (ha e).eq_or_lt with (he|he)
  · rw [←he]; simp
  · exact mul_le_mul_of_nonneg_right (h e he) he.le

namespace Face

variable {s : Face}

namespace Valid

variable {f : ℝ → ℝ → ℝ} {c d : ℝ}

lemma upper (h : s.Valid) (hf : Coeff f)
    (ha : ∀ e, 0 < s.ρ e → f s.q e ≤ c) (hb : ∀ e, 0 < s.τ e → f s.q e ≤ d) :
    s.sum f ≤ c*s.A + d*s.B := by
  rw [sum,total,mul_add,map_add]
  exact add_le_add (packet_upper h.ρ fun e he => by rw [hf.eval h.zone]; exact ha e he)
    (packet_upper h.τ fun e he => by rw [hf.eval h.zone]; exact hb e he)
lemma lower (h : s.Valid) (hf : Coeff f)
    (ha : ∀ e, 0 < s.ρ e → c ≤ f s.q e) (hb : ∀ e, 0 < s.τ e → d ≤ f s.q e) :
    c*s.A + d*s.B ≤ s.sum f := by
  rw [sum,total,mul_add,map_add]
  exact add_le_add (packet_lower h.ρ fun e he => by rw [hf.eval h.zone]; exact ha e he)
    (packet_lower h.τ fun e he => by rw [hf.eval h.zone]; exact hb e he)

lemma C (h : s.Valid) : 0 ≤ s.C := by
  simpa only [zero_mul,zero_add] using! h.lower cc_coeff
    (fun e _ => (cc_pos h.zone e.property).le)
    (fun e _ => (cc_pos h.zone e.property).le)

lemma C_bound (h : s.Valid) (hq : 0 ≤ s.q) : s.C ≤ 1/3*s.A + 1/1000000*s.B :=
  h.upper cc_coeff
    (fun e he => cc_bound h.zone hq e.property (by rarith) (h.first e he))
    (fun e he => cc_bound h.zone hq e.property (by rarith) (shore_sq (h.second e he)))

lemma dd (h : s.Valid) (hq : 0 ≤ s.q) : s.sum dd ≤ 1/36*s.A + 1/36*s.B :=
  h.upper dd_coeff
    (fun e he => dd_bound h.zone hq e.property (h.first e he))
    (fun e he => dd_bound h.zone hq e.property (shore_three (h.second e he)))

end Valid

structure Boxed (s : Face) : Prop extends s.Valid where
  pos : 0 < s.q
  bot : -rim s.q ≤ s.z
  top : s.z ≤ rim s.q
  small : s.A < 1
  bound : s.B ≤ 1

namespace Boxed

lemma z_lower (h : s.Boxed) : -1 < s.z := by
  rarith [h.bot,rim.lt h.zone h.pos]
lemma z_upper (h : s.Boxed) : s.z < 1 :=
  h.top.trans_lt (rim.lt h.zone h.pos)

lemma P (h : s.Boxed) : s.P ≤ s.q := by
  have hw := h.lower stretch_coeff
    (fun e _ => stretch_one h.zone h.pos.le e.property)
    (fun e _ => stretch_one h.zone h.pos.le e.property)
  rarith [h.balance,hw,h.z_lower*h.A,h.z_upper*h.B]

lemma q (h : s.Boxed) : s.q ≤ 13 := by
  have hw := h.upper stretch_coeff (fun e _ => stretch_five h.zone e.property)
    (fun e _ => stretch_five h.zone e.property)
  have p : s.P ≤ 1/2 := by rw [Face.P]; rarith [sq_nonneg s.z]
  rarith [h.balance,hw,p,h.z_lower*h.B,h.z_upper*h.A,h.bound,h.small]

lemma k (h : s.Boxed) : |s.k| ≤ 2 := abs_le.mpr
  ⟨by rarith [h.stride,h.z_lower,h.A,h.bound],by rarith [h.stride,h.z_upper,h.B,h.small]⟩

private lemma q_rim (h : s.Boxed) :
    s.q * (rim s.q * (1+rim s.q)/6) = (1-(rim s.q)^2)/2 := by
  rarith [rim.eq h.zone*(1+rim s.q)]
lemma G_lower (h : s.Boxed) : rim s.q * (1+rim s.q)/6 ≤ s.G := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [h.q_rim,h.qG,Face.P]
  rarith [h.bot*h.top]

lemma G_upper (h : s.Boxed) : s.G ≤ 1 := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [h.qG,mul_one]; exact h.P

lemma G (h : s.Boxed) : 0 ≤ s.G := by
  have := rim.pos h.zone
  rarith [this,this*this,h.G_lower]

lemma c_le (h : s.Boxed) : s.C ≤ 2/5 := by
  rarith [h.C_bound h.pos.le,h.small,h.bound]

lemma dk (h : s.Boxed) : |s.dk| ≤ 3 := by
  rw [Face.dk,abs_le]
  exact ⟨by rarith [h.C,h.G],by rarith [h.G_upper,h.c_le]⟩

lemma dz (h : s.Boxed) : |s.dz| ≤ 2 := by
  rw [Face.dz,abs_le]
  exact ⟨by rarith [h.C,h.G],by rarith [h.G_upper,h.c_le]⟩

lemma left (h : s.Boxed) (hz : s.z ≤ 0) : s.k ≤ 2*s.q + s.A - 1 := by
  have p := h.P
  rw [Face.P] at p
  rarith [p,h.stride,h.B,h.z_lower*hz]

private lemma boundary (h : s.Boxed) (hz : s.z^2 = rim s.q^2) :
    s.dz = rim s.q*(1+rim s.q)/3 + s.C-1 := by
  have g : s.G = rim s.q*(1+rim s.q)/6 := by
    apply mul_left_cancel₀ h.pos.ne'
    rw [h.qG,h.q_rim,Face.P,hz]
  rw [Face.dz,g]; rarith

lemma bot_exit (h : s.Boxed) (hz : s.z = -rim s.q) :
    s.dz + rim s.q^2/3*s.k < 0 := by
  let r := rim s.q
  have lo := rim.lower h.zone; have up := rim.lt h.zone h.pos
  have u : r^2 ≤ 1 := by rarith [up*lo,up]
  have l : 1/64 ≤ r^2 := by rarith [lo*lo,lo]
  rw [h.boundary (by rw [hz]; rarith),h.stride,hz]
  rarith [h.C_bound h.pos.le,h.small,h.small*sq_nonneg r,h.B*l,h.B,u*up,u,up]

lemma top_exit (h : s.Boxed) (hz : s.z = rim s.q) :
    s.dz - rim s.q^2/3*s.k < 0 := by
  let r := rim s.q
  have lo := rim.lower h.zone; have up := rim.lt h.zone h.pos
  have u : r^2 ≤ 1 := by rarith [up*lo,up]
  have l : 1/64 ≤ r^2 := by rarith [lo*lo,lo]
  rw [h.boundary (by rw [hz]),h.stride,hz]
  rarith [h.C_bound h.pos.le,h.small*u,h.bound,h.bound*sq_nonneg r,u,l,up,lo,l*lo]

end Boxed
end Face

namespace Track

variable {T : Track} {p : Plane} {x : ℝ}

namespace Reach

lemma bot_iff (h : T.Reach p x) (hp : 0 < (T.phase p x).q) :
    let r := rim (T.phase p x).q
    (-r ≤ (T.phase p x).z ↔ r/6 ≤ T.lI p x) ∧
    (-r < (T.phase p x).z ↔ r/6 < T.lI p x) := by
  dsimp
  rw [neg_le,neg_lt,h.z_l]
  rw [show -(-1 + 2*(T.phase p x).q*T.lI p x) = 1-2*(T.phase p x).q*T.lI p x by rarith]
  exact rim.iff h.valid.zone hp

lemma decrease (h : T.Reach p x) (hp : 0 < (T.phase p x).q)
    (hb : -rim (T.phase p x).q ≤ (T.phase p x).z) :
    band.int (T.flowI p x) ≤ 0 := by
  rw [← map_zero band.int]
  apply band.int_mono
  intro e
  rw [h.flow, ContinuousMap.zero_apply]
  rcases (h.valid.ρ e).eq_or_lt with (he|he)
  · rw [←he,mul_zero]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ he.le
  rarith [(h.bot_iff hp).1.mp hb, mult_rim h.valid.zone hp.le e.property (h.valid.first e he)]

open Primary in
private lemma cc_est {t q e : ℝ} (h : q ∈ zone) (hp : 0 ≤ q) (he : e ∈ band.S)
    (hf : e ∈ T.first t) :
    1/3-q-T.κ t ≤ cc q e := by
  obtain ⟨lo,hi⟩ := prim_sq _ hf
  have u := cc_bound h hp he (by rarith) lo.le
  have v : e*disc q e ≤ 3+q+2*T.κ t := by
    unfold κ
    rarith [disc_sq (gap h he).le, sq_nonneg (disc q e - e),hi,T.size t,
      scale_pos (T.path t)*scale_lt (T.path t),scale_pos (T.path t)]
  have w : e*disc q e * cc q e = 1 :=
    mul_inv_cancel₀ (mul_pos (band_pos he) (disc_b h he)).ne'
  rarith [w,v*cc_pos h he,u*hp,u*T.κ_pos t,hp,T.κ_pos t]

lemma slow (h : T.Reach p x) (b : (T.phase p x).Boxed)
    (ha : (T.phase p x).A ≤ 1 - T.κ p.1) (hz : (T.phase p x).z ≤ 0) :
    let s := T.phase p x;
    -(4*s.k)-s.dk ≤ 16*(4*s.q-s.k) := by
  intro s
  have c : (1/3-s.q-T.κ p.1)*s.A + 0*s.B ≤ s.C := h.valid.lower cc_coeff
    (fun e he => cc_est b.zone b.pos.le e.property (h.first_band e he))
    (fun e _ => (cc_pos b.zone e.property).le)
  have g : 1/3-s.q ≤ s.G := by
    rarith [b.G_lower,rim.eq b.zone,b.pos,rim.lt b.zone b.pos*b.pos,
      sq_nonneg (1-rim s.q)]
  rw [Face.dk]
  rarith [g,c,b.small*b.pos,b.small*T.κ_pos p.1,ha,b.left hz,b.pos,b.small]

end Reach

namespace HereE

lemma top_iff (h : T.HereE p x) (hp : 0 < (T.phase p x).q) :
    let r := rim (T.phase p x).q
    ((T.phase p x).z ≤ r ↔ r/6 ≤ T.lE p x) ∧
    ((T.phase p x).z < r ↔ r/6 < T.lE p x) := by
  dsimp; rw [h.z_l]; exact rim.iff h.valid.zone hp

lemma increase (h : T.HereE p x) (hp : 0 ≤ (T.phase p x).q)
    (hl : rim (T.phase p x).q/6 ≤ T.lE p x) :
    (1/100)*(T.phase p x).B ≤ band.int (T.flowE p x) := by
  rw [Face.B,← band.int_smul]
  apply band.int_mono
  intro e
  rw [h.flow, ContinuousMap.smul_apply,smul_eq_mul]
  rcases (h.valid.τ e).eq_or_lt with (he|he)
  · rw [←he]; simp
  refine mul_le_mul_of_nonneg_right ?_ he.le
  rarith [mult_shore h.valid.zone hp e.property (h.valid.second e he),hl,rim.lower h.valid.zone]

lemma G_eq (h : T.HereE p x) (hq : (T.phase p x).q = 0) :
    (T.phase p x).G = 2*T.lE p x := by
  rw [h.phase]
  change (T.echo p x).o.G = _
  rw [Point.G,Point.p,← h.q_eq,hq,lE]; rarith

lemma l_eq (h : T.HereE p x) (hq : (T.phase p x).q = 0) :
    2*(1+(T.phase p x).B)*T.lE p x + (T.phase p x).C = 1 := by
  let s := T.echo p x
  have e := h.lock.balance
  rw [h.ok.N,Point.W,← h.q_eq,hq] at e
  have b : s.B = 0 := State.B_zero (h.ok.zero (h.q_eq.symm.trans hq))
  have g : s.o.G = 2*s.o.l := by
    simpa only [h.phase] using! h.G_eq hq
  rw [g,b] at e
  rw [h.phase,h.ok.faceE_C]
  change 2*(1+s.A)*s.o.l+s.o.C = 1
  rarith [e]

lemma l_lower (h : T.HereE p x) (hq : (T.phase p x).q = 0)
    (hb : (T.phase p x).B ≤ 1) :
    1/5 < T.lE p x := by
  by_contra! hl
  rarith [h.l_eq hq,h.valid.C_bound hq.ge,(h.horizon hq).2.1,hb,hl,hl*h.valid.B]
lemma curvature (h : T.HereE p x) (hq : (T.phase p x).q = 0)
    (hb : (T.phase p x).B = 1) :
    -(T.phase p x).dk ∈ Ioo 0.49 0.51 := by
  have a := h.valid.C_bound hq.ge
  have b := h.l_eq hq
  rw [hb,(h.horizon hq).2.1] at a
  rw [hb] at b
  rw [Face.dk,h.G_eq hq]
  norm_num
  constructor <;> rarith [a,b,h.valid.C]

end HereE
end Track

/-! ## Third derivative near a double -/

namespace Point

lemma Run.d_dk {g : ℝ → Point} {x : ℝ} {n : ℕ}
    (h : Run g x) (hn : 2 ≤ n) (hh : High n g x)
    (hq : (g x).q = 0) (hk : (g x).k = 0) :
    HasDerivAt (fun y => (g y).dk)
      (6*((g x).l^2+(g x).D-(g x).l*(g x).C)) x := by
  have dw := (moment_change hn hh h.ray h.toRates).2
  have dd := hh.D hn
  have dq := h.dq.mul ((dd.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))).hasDerivAt)
  have dl := h.focus_cont dd.continuousAt
  have dg := (dl.const_mul 2).mul h.dp
  have c : HasDerivAt (fun y => (g y).C) (-2*(g x).l*(g x).C+4*(g x).D) x := by
    refine HasDerivAt.congr_of_eventuallyEq ((dw.sub (dq.const_mul 2)).congr_deriv ?_)
      (.of_forall fun y => by dsimp [W]; rarith)
    rw [W,hq,hk]; rarith
  refine (((dg.const_mul 3).const_add (-2)).add (c.const_mul 3)).congr_deriv ?_
  rw [dp_eq,hk,p,hq,Point.dl]; rarith

end Point

namespace Track

lemma n_ne (T : Track) : (T.n : ℕ∞ω) ≠ 0 := by
  have := T.order; exact_mod_cast (show T.n ≠ 0 by omega)

/-- Third derivative of q with respect to E radius. -/
def jerk (T : Track) (p : Plane) (x : ℝ) :=
  fderiv ℝ (fun z : Space => (T.phase z.1 z.2).dk) (p,x) (0,1)

namespace HereE

variable {T : Track} {p : Plane} {x : ℝ}

lemma dk_cd (h : T.HereE p x) (hh : State.High T.n (Function.uncurry T.echo) (p,x)) :
    ContDiffAt ℝ T.n (fun z : Space => (T.phase z.1 z.2).dk) (p,x) :=
  (Face.dk_cd h.valid.zone).comp (g := Face.dk) (p,x) (h.phase_cd hh)

lemma jerk_cont (h : T.HereE p x) (hh : State.High T.n (Function.uncurry T.echo) (p,x)) :
    ContinuousAt (Function.uncurry T.jerk) (p,x) :=
  ((h.dk_cd hh).continuousAt_fderiv T.n_ne).clm_apply continuousAt_const

lemma d_dk (h : T.HereE p x) (hh : State.High T.n (Function.uncurry T.echo) (p,x)) :
    HasDerivAt (fun y => (T.phase p y).dk) (T.jerk p x) x :=
  dir (g := fun y => (p,y)) ((h.dk_cd hh).differentiableAt T.n_ne)
    ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))

lemma jerk_bound (h : T.HereE p x) (hh : State.High T.n (Function.uncurry T.echo) (p,x))
    (hq : (T.phase p x).q = 0) (hb : (T.phase p x).B = 1) :
    |T.jerk p x| < 1000 := by
  obtain ⟨-,ha,hk⟩ := h.horizon hq
  rw [hb,sub_self,h.k_eq, neg_eq_zero] at hk
  let s := T.echo p x
  have q : s.o.q = 0 := h.q_eq.symm.trans hq
  have hh' := State.High.comp (y := -x) (f := fun y => (p,-y))
    (g := Function.uncurry T.echo) (by simpa only [neg_neg] using hh)
    (contDiffAt_const.prodMk contDiffAt_id.neg)
  have d := h.back.point.d_dk T.order hh'.point
    (by simpa only [neg_neg] using! q) (by simpa only [neg_neg] using! hk)
  have ev : (fun y => (T.phase p y).dk) =ᶠ[𝓝 x] fun y => (T.echo p y).o.dk :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually h.ev).mono fun y hy => by
      dsimp at hy ⊢; rw [hy.phase,hy.ok.faceE_dk]
  have e : T.jerk p x = -(6*(T.lE p x^2+s.o.D - T.lE p x*s.o.C)) :=
    (h.d_dk hh).unique (HasDerivAt.congr_of_eventuallyEq
      (deriv_back (by simpa only [neg_neg] using! d)) ev)
  have D : s.o.D ≤ 1 := by
    have a := h.valid.dd hq.ge
    rw [hb,ha,h.phase,State.faceE_sum] at a
    rw [h.ok.D,q]
    change s.D0 ≤ _ at a
    norm_num; rarith [a]
  have c : (T.phase p x).C = s.o.C := by rw [h.phase]; exact h.ok.faceE_C
  have b := h.l_eq hq; rw [hb] at b
  have lo := h.l_lower hq hb.le
  have u : T.lE p x ≤ 1 := by rarith [b,h.valid.C]
  rw [e,← c,abs_neg,abs_lt]
  constructor <;> rarith [b,b*T.lE p x,lo,u,sq_nonneg (T.lE p x),lo*u,D,s.o.D_nn]

end HereE
end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
