module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Echo

/-!
# Ward propagation for a pair of waves

Reflecting proof (ADS G-end). We close the Ward lemma, passing from
the wave equations to Einstein in the relevant quadratic combination,
including the contribution from the encounter at the wall.

We apply `Echo` to a special collection of paths combining both waves
so that the wall data collapse correctly. Then we separate different
beats in the subsidiary fields (using slow envelopes and transverse
frequency gap). Finally apply the Einstein identity to paths for the
individual waves. `Note.Ready.propagate` is the main result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter
open scoped Matrix
open scoped FastInstances

open Reed
open scoped ComplexConjugate

variable [Zoom]

namespace Note

variable (n : Note)

theorem near {x} (hx : x ∈ n.patch) : ∀ᶠ y in nhdsZ x, y ∈ n.patch :=
  mem_nhdsZ.mpr ((WideZ.disc ..).near hx)

/-! ## Separating the rapid beats in an identity

We have three waves modulated by slow envelopes. If there's
a linear relation even on a small germ, we can differentiate
it repeatedly. We normalize a transverse derivative to give
the three waves different eigenvalues and be **contractive**
on envelopes.

The independence argument is by successive elimination to any
target price.
-/

abbrev Envelope := Space → KC

def plus (x : Space) := KC.wave (n.gap x)
def minus (x : Space) := KC.wave (-n.gap x)
def factor (x : Space) :=
  KC.I * (2 * (K.pi : KC)) * difZ n.gap x (Echo.n x)

def d (a : Envelope) (x : Space) : KC :=
  (n.factor x)⁻¹ * difZ a x (Echo.n x)

def Relation (x : Space) (a b c : Envelope) : Prop :=
  ∀ᶠ y in nhdsZ x, a y + n.plus y * b y + n.minus y * c y = 0

structure Gap (J : ℝ) : Prop extends n.Ready where
  less : n.r < J
  amount : ∀ x ∈ n.patch, ExactPrice (-J) (difZ n.gap x (Echo.n x))

structure Bound (J p : ℝ) (i : ℕ) (a : Envelope) : Prop where
  hol : Hol a n.patch
  price {x} : x ∈ n.patch → Price (p - i * (J-n.r)) (a x)

variable {n} {x : Space} {a b c : Envelope} {J p : ℝ} {i j k : ℕ}

theorem Bound.add (u : n.Bound J p i a) (v : n.Bound J p i b) : n.Bound J p i (a+b) :=
  ⟨u.hol.add v.hol,fun hx => (u.price hx).add (v.price hx)⟩

theorem Bound.sub (u : n.Bound J p i a) (v : n.Bound J p i b) : n.Bound J p i (a-b) :=
  ⟨u.hol.sub v.hol,fun hx => (u.price hx).sub (v.price hx)⟩

theorem Bound.none (u : n.Bound J p 0 a) (hx : x ∈ n.patch) : Price p (a x) := by
  simpa using u.price hx

namespace Gap
variable (h : Gap n J)
include h

theorem factor_price (x) (hx : x ∈ n.patch) : ExactPrice (-J) (n.factor x) := by
  have t : ExactPrice 0 ((2:KC) * (K.pi : KC)) := by
    have v : ExactPrice 0 (2:K) := by
      simpa only [map_ofNat] using ExactPrice.real (c:=2) (by norm_num)
    simpa using v.ofK.mul ExactPrice.pi_const.ofK
  simpa [factor] using (ExactPrice.I.mul t).mul (h.amount x hx).ofK

open Drums (FrameTheory)

variable [ArcTheory] [FrameTheory]

omit h [FrameTheory] [ArcTheory] in
theorem emb {s : Set Space} {g : Space → K} (u : Hol g s) :
    Hol (fun x => (g x : KC)) s :=
  u.linear (Algebra.linearMap K KC)

omit [ArcTheory] in
theorem nhol : Hol Echo.n n.patch :=
  (FrameTheory.velvet.dr.neg.hol (Silk.around_of_wall h.wall)).mono (disc_anti h.rate)

theorem moves {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : Space → A} (hg : Hol g n.patch) :
    Hol (fun y => difZ g y (Echo.n y)) n.patch := by
  intro x hx m
  exact hg.arc_difZ (WideZ.disc ..) hx (h.nhol hx m) m

theorem factor_hol : Hol n.factor n.patch :=
  (Hol.const _).mul (emb (h.moves h.gap))

theorem gain (u : n.Bound J p i a) (l : i ≤ j+1) : n.Bound J p j (n.d a) := by
  refine ⟨(h.factor_hol.inv h.factor_price).mul (h.moves u.hol), ?_⟩
  intro x hx
  have t := u.hol.price_difZ_disc (fun _ => u.price) hx
    (FrameTheory.velvet.dr.neg.price ((h.live x hx).port.around))
  refine ((h.factor_price x hx).inv.price.mul t).mono ?_
  have e : (i:ℝ) ≤ j+1 := by exact_mod_cast l
  have b := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h.less.le)
  linarith

variable [ElemTheory]

omit [FrameTheory] in
theorem move (hx : x ∈ n.patch) (u : Hol a n.patch) (v : Hol b n.patch) (w : Hol c n.patch)
    (r : n.Relation x a b c) :
    n.Relation x (n.d a) (n.d b + b) (n.d c - c) := by
  filter_upwards [eventually_eventually_nhdsZ r,n.near hx] with y e hy
  have hd := (h.gap.at_disc hy).hasDifZ (Echo.n y)
  have f : HasDifZ n.plus y (Echo.n y) (n.plus y * n.factor y) :=
    hd.wave.congr_value (by simp only [plus, factor,mul_assoc])
  have g : HasDifZ n.minus y (Echo.n y) (-(n.minus y * n.factor y)) :=
    hd.neg.wave.congr_value (by simp [minus,factor,mul_assoc])
  have t := (((u.at_disc hy).hasDifZ _).add (f.mul ((v.at_disc hy).hasDifZ _))).add
    (g.mul ((w.at_disc hy).hasDifZ _))
  have z := (t.congr (g:=fun _ => 0) e).uniq (.const 0)
  simp only [d, Pi.add_apply, Pi.sub_apply]
  have q := (h.factor_price y hy).ne_zero
  linear_combination (n.factor y)⁻¹ * z +
    (n.minus y * c y - n.plus y * b y) * inv_mul_cancel₀ q

theorem eliminate (hx : x ∈ n.patch)
    (u : n.Bound J p i a) (v : n.Bound J p j b) (w : n.Bound J p k c)
    (r : n.Relation x a b c) : Price p (a x) := by
  induction m : i+j+k using Nat.strong_induction_on generalizing a b c i j k with
  | h m ih =>
    cases i with
    | zero => exact u.none hx
    | succ i =>
      have l := h.move hx u.hol v.hol w.hol r
      have da := h.gain u (Nat.le_succ _)
      have db := (h.gain v (Nat.le_succ _)).add v
      have dc := (h.gain w (Nat.le_succ _)).sub w
      have d := ih _ (by omega) (h.gain u le_rfl) db dc l rfl
      cases j with
      | succ j =>
        have rr : n.Relation x (n.d a - a) (n.d b) (n.d c - c - c) := by
          filter_upwards [r,l] with y e t
          simp only [Pi.add_apply,Pi.sub_apply] at t ⊢
          linear_combination t - e
        have q := ih _ (by omega) (da.sub u) (h.gain v le_rfl) (dc.sub w) rr rfl
        simpa using d.sub q
      | zero =>
        cases k with
        | succ k =>
          have rr : n.Relation x (n.d a + a) (n.d b + b + b) (n.d c) := by
            filter_upwards [r,l] with y e t
            simp only [Pi.add_apply,Pi.sub_apply] at t ⊢
            linear_combination t + e
          have q := ih _ (by omega) (da.add u) (db.add v) (h.gain w le_rfl) rr rfl
          simpa using q.sub d
        | zero =>
          have e := of_eventually_nhdsZ r
          rw [add_assoc] at e
          rw [eq_neg_of_add_eq_zero_left e]
          have f : Price 0 (n.plus x) := .wave _
          have g : Price 0 (n.minus x) := .wave _
          simpa only [zero_add] using ((f.mul (v.none hx)).add (g.mul (w.none hx))).neg

omit [ArcTheory] [FrameTheory] [ElemTheory] in
theorem some_bound (u : n.Even a) (p) : ∃ i, n.Bound J p i a := by
  obtain ⟨q,v⟩ := u.price
  obtain ⟨i,e⟩ := exists_nat_gt ((p-q)/(J-n.r))
  rw [div_lt_iff₀ (sub_pos.mpr h.less)] at e
  exact ⟨i,u.hol,fun hx => (v _ hx).mono (by linarith)⟩

end Gap

open Drums (FrameTheory)
variable [FrameTheory] [ArcTheory] [ElemTheory]

namespace Ready
variable (h : Ready n)
include h

theorem solo (u : n.Even a) (v : n.Even b) (w : n.Even c)
    (r : n.Relation n.o a b c) (hx : x ∈ n.patch) : a x = 0 := by
  obtain ⟨J,lt,t⟩ := h.separated
  have g : n.Gap J := ⟨h,lt,t⟩
  apply u.hol.eqOn_disc_of_eventuallyEq (.const 0) _ hx
  filter_upwards [n.near mem_disc_self,eventually_eventually_nhdsZ r] with y hy s
  refine zero_of_price fun p => ?_
  obtain ⟨_,u⟩ := g.some_bound u p
  obtain ⟨_,v⟩ := g.some_bound v p
  obtain ⟨_,w⟩ := g.some_bound w p
  exact g.eliminate hy u v w s

variable {f : Drums.Scalar} (hg : Reservoir f)
include hg

theorem split_signal (s : ∀ᶠ y in nhdsZ n.o, n.signal f true y + n.signal f false y = 0)
    (hx : x ∈ n.patch) (σ) : n.signal f σ x = 0 := by
  let u σ y := demod (n.phase σ y) (n.signal f σ y)
  have t (σ) : n.Even (u σ) := (h.slow hg).leg σ
  have w : n.Even (fun _ => (0:KC)) := ⟨.const _,0,fun _ _ => .zero⟩
  have r : n.Relation n.o (u false) (u true) (fun _ => 0) := by
    filter_upwards [s] with y e
    rw [mul_zero,add_zero]
    apply mul_left_cancel₀ (KC.wave_ne_zero (n.phase false y))
    rw [mul_zero,mul_add,← mul_assoc,plus,← KC.wave_add,Note.gap,
      add_comm (n.phase false y),sub_add_cancel]
    rw [add_comm]
    exact (congrArg₂ (·+·) (undemod ..) (undemod ..)).trans e
  have z {y} (hy : y ∈ n.patch) := h.solo (t false) (t true) w r hy
  have l := undemod (n.phase σ x) (n.signal f σ x)
  suffices zz : u σ x = 0 from l.symm.trans ((congrArg (_ * ·) zz).trans (mul_zero _))
  cases σ with
  | false => exact z hx
  | true =>
    apply (t true).hol.eqOn_disc_of_eventuallyEq (.const 0) _ hx
    filter_upwards [n.near mem_disc_self,r] with y hy e
    rw [z hy,zero_add,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (KC.wave_ne_zero _)

theorem split_soft
    (s : ∀ᶠ y in nhdsZ n.o, n.response f y + (2:K) • Tint.re (n.beat f y) = 0)
    (hx : x ∈ n.patch) : n.response f x = 0 := by
  let a y : KC := KC.ofK (n.response f y)
  let b y := demod (n.gap y) (n.beat f y)
  have ua : n.Even a :=
    have t := (h.slow hg).soft
    let ⟨p,l⟩ := t.price
    ⟨Gap.emb t.hol,p,fun _ hy => (l _ hy).ofK⟩
  have ub : n.Even b := (h.slow hg).mixed
  have c : n.Even (fun y => conj (b y)) :=
    let ⟨p,l⟩ := ub.price
    ⟨(ub.hol.linear flipPart).congr (fun _ _ => bar_conj _),p,fun _ hy => (l _ hy).conj⟩
  have z : a x = 0 := by
    refine h.solo ua ub c ?_ hx
    filter_upwards [s] with y e
    have t : n.plus y * b y = n.beat f y := undemod ..
    rw [show n.minus y = conj (n.plus y) from (KC.conj_wave _).symm,← map_mul,t,add_assoc]
    ext
    · simp only [a,KC.add_re,KC.conj_re,KC.ofK_re,← two_mul,KC.zero_re]
      exact e
    · simp [a]
  simpa [a] using congrArg KC.re z

end Ready

end Note

/-! ## Sweeping the two waves together and apart

In these sweeps we have one or two complex directions. For each,
take two paths with velocities the real and imaginary parts.
On one path only put an independent second-order term.

The first sweep combines two waves meeting at the wall, so the sweep
has genuine data there, and we can propagate the subsidiary equations.
The other gets those equations by separation and gives us the individual
waves and the soft metric.
-/

open Tint Audience Drums

def strum {B Z : Type} [Tint Z B] : Bool → Z → B
  | true => re
  | false => im

omit [Zoom] in
theorem strum_zero {B Z : Type} [Tint Z B] [AddCommGroup Z] [AddCommGroup B] [Plus Z B] (i) :
    strum i (0:Z) = 0 := by cases i <;> simp [strum]

omit [Zoom] in
theorem of_strum {B Z : Type} [Tint Z B] [AddCommGroup Z] [AddCommGroup B] [Plus Z B] {z : Z}
    (h : ∀ i, strum i z = 0) : z = 0 :=
  Tint.ext ((h true).trans (strum_zero true).symm) ((h false).trans (strum_zero false).symm)

theorem note_strum {x} {u : ZConn} (h : ChordAt u x) (i) : NoteAt (strum i u) x := by
  cases i
  · exact h.im
  · exact h.re

namespace Sweep

variable {I : Type} [DecidableEq I]

def once (s : Kit) (i : I) (v : I → Conn) (w : Conn) : Sweep I :=
  ⟨s,v,fun j => if j = i then w else 0⟩

variable {s : Kit} {i : I} {v : I → Conn} {w : Conn} {x : Space}

theorem once_good (h : Live s x) (hv : ∀ j, NoteAt (v j) x) (hw : NoteAt w x) :
    (once s i v w).Good x := by
  refine ⟨h,hv,fun j => ?_⟩
  change NoteAt (if j = i then w else 0) x
  split
  · exact hw
  · simpa only [zero_smul] using hw.smul 0

variable [Fintype I] [ArcTheory]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {f : Instrument B}

omit [DecidableEq I] [ArcTheory] [Arcs B] [Cart B] in
theorem cut_base (P : Sweep I) (f : Instrument B) (x) (j) :
    P.cut (Audience.base j) f x = f P.s x :=
  P.at_zero f x j

omit [DecidableEq I] in
theorem Good.cut_vel {P : Sweep I} (h : P.Good x) (hf : Audible f) (j) :
    P.cut (Audience.vel j) f x = d₁ f P.s x (P.v j) := by
  rw [cut,Audience.proj]
  rw [show (fun t => P.hear f x (j,t)) = listen f P.s (P.v j) (P.w j) x from rfl]
  exact hf.speed_listen h.live.port (h.v j).hol (h.w j).hol

theorem once_beam (h : (once s i v w).Good x) (hf : Audible f) :
    (once s i v w).cut beam f x = d₁ f s x w + ∑ j, d₂ f s x (v j) (v j) := by
  have p : Port s x := h.live.port
  have z : d₁ f s x 0 = 0 := by simpa only [zero_smul] using hf.d₁_smul p (h.v i).hol 0
  have q j := hf.accel_listen p (h.v j).hol (h.w j).hol
  refine (Finset.sum_congr rfl fun j _ => q j).trans ?_
  simp [once,Finset.sum_add_distrib,apply_ite (d₁ f s x),z]

end Sweep

namespace Note

variable (n : Note)

def duet (i : Bool) : Conn := strum i (n.leg true) + strum i (n.leg false)

def clash : Conn := n.soft + (2:K) • re n.mixed

def chorus : Sweep Bool := .once n.kit true n.duet n.clash

def sectionals : Sweep (Bool × Bool) :=
  .once n.kit (true,true) (fun i => strum i.2 (n.leg i.1)) n.soft

namespace Ready
variable {n} (h : n.Ready) {x : Space} (hx : x ∈ n.patch)
include h hx

theorem duet_ok (i) : NoteAt (n.duet i) x :=
  (note_strum (h.leg _ _ hx) i).add (note_strum (h.leg _ _ hx) i)

theorem chorus_good : n.chorus.Good x :=
  Sweep.once_good (h.live _ hx) (h.duet_ok hx)
    ((h.soft _ hx).add ((h.mixed _ hx).re.smul _))

theorem sectionals_good : n.sectionals.Good x :=
  Sweep.once_good (h.live _ hx) (fun _ => note_strum (h.leg _ _ hx) _) (h.soft _ hx)

section
variable [ArcTheory]
variable {B Z : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup Z] [Tint Z B] [Hue B Z] [Plus Z B]
  {f : Instrument B} (hf : Audible f)
include hf

omit [AddCommGroup Z] [Plus Z B] in
theorem sectionals_vel (σ i) :
    n.sectionals.cut (Audience.vel (σ,i)) f x = strum i (n.signal f σ x) := by
  rw [(h.sectionals_good hx).cut_vel hf]
  cases i
  · exact (im_pack ..).symm
  · exact (re_pack ..).symm

theorem sectionals_beam :
    n.sectionals.cut beam f x = n.response f x := by
  refine (Sweep.once_beam (h.sectionals_good hx) hf).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [response,Fintype.sum_bool,wick,strum]

theorem chorus_vel (i) :
    n.chorus.cut (Audience.vel i) f x =
      strum i (n.signal f true x + n.signal f false x) := by
  rw [(h.chorus_good hx).cut_vel hf]
  refine (hf.d₁_add (h.live _ hx).port (note_strum (h.leg _ _ hx) i).hol
    (note_strum (h.leg _ _ hx) i).hol).trans ?_
  cases i <;> simp [strum, signal, z₁, tint]

theorem chorus_beam :
    n.chorus.cut beam f x = n.response f x + (2:K) • re (n.beat f x) := by
  refine (Sweep.once_beam (h.chorus_good hx) hf).trans ?_
  have p := (h.live _ hx).port
  have t := (h.leg true _ hx)
  have v := (h.leg false _ hx)
  have m := (h.mixed _ hx).re
  rw [clash,hf.d₁_add p (h.soft _ hx).hol (m.smul _).hol,hf.d₁_smul p m.hol]
  simp only [Fintype.sum_bool,duet,strum,hf.polar p t.re.hol v.re.hol,
    hf.polar p t.im.hol v.im.hol,response,wick,beat,z₁,tint,z₂,tint2,
    re_add,re_pack,re_bar,im_bar,hf.d₂_neg p t.im.hol v.im.hol,sub_neg_eq_add, smul_add]
  abel

theorem chorus_no :
    n.chorus.No f x ↔ f n.kit x = 0 ∧
      n.signal f true x + n.signal f false x = 0 ∧
      n.response f x + (2:K) • re (n.beat f x) = 0 := by
  constructor
  · intro u
    exact ⟨(n.chorus.cut_base f x true).symm.trans (u.check _),
      of_strum fun i => (h.chorus_vel hx hf i).symm.trans (u.check _),
      (h.chorus_beam hx hf).symm.trans (u.check _)⟩
  · rintro ⟨a,b,c⟩
    refine ⟨(h.chorus_good hx).smooth hf,fun j => ?_⟩
    change n.chorus.cut j f x = 0
    rcases j with i|i|⟨⟩
    · exact (n.chorus.cut_base f x i).trans a
    · exact (h.chorus_vel hx hf i).trans (by rw [b,strum_zero])
    · exact (h.chorus_beam hx hf).trans c

theorem sectionals_no (a : f n.kit x = 0) (b : ∀ σ, n.signal f σ x = 0)
    (c : n.response f x = 0) : n.sectionals.No f x := by
  refine ⟨(h.sectionals_good hx).smooth hf,fun j => ?_⟩
  change n.sectionals.cut j f x = 0
  rcases j with i|⟨σ,i⟩|⟨⟩
  · exact (n.sectionals.cut_base f x i).trans a
  · exact (h.sectionals_vel hx hf σ i).trans (by rw [b,strum_zero])
  · exact (h.sectionals_beam hx hf).trans c

end

/-! ## Cauchy data on the chorus -/

open Cache (traceZ)

variable [ArcTheory]

section
omit h hx

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {u v : Space → B}

theorem trace_add (a : HolAt u x) (b : HolAt v x) :
    traceZ (u+v) x = traceZ u x + traceZ v x :=
  Prod.ext rfl (a.difZ_add b _)

theorem trace_smul (a : HolAt u x) (t : K) :
    traceZ (t • u) x = t • traceZ u x :=
  Prod.ext rfl (a.difZ_const_smul t _)

theorem trace_re {u : ZConn} (a : HolAt u x) : traceZ (re u) x = re (traceZ u x) :=
  Prod.ext rfl (a.difZ_linear realPart _)

theorem trace_im {u : ZConn} (a : HolAt u x) : traceZ (im u) x = im (traceZ u x) :=
  Prod.ext rfl (a.difZ_linear imagPart _)

/-- Adding TT data. -/
theorem stress_add {d : Drum K} {τ σ} (a : HolAt τ x) (b : HolAt σ x)
    (u : d.StressAt τ x) (v : d.StressAt σ x) : d.StressAt (τ+σ) x where
  symm := u.symm.add v.symm
  tangent := by rw [Pi.add_apply,Matrix.add_mulVec,u.tangent,v.tangent,add_zero]
  trace := by
    rw [Drum.wallTrace,Pi.add_apply,mul_add,Matrix.trace_add]
    exact (congrArg₂ (·+·) u.trace v.trace).trans (add_zero _)
  div := by
    have e i j k : d.nabla (τ+σ) x i j k = d.nabla τ x i j k + d.nabla σ x i j k := by
      unfold Drum.nabla
      rw [show difZ (τ+σ) x _ = _ from a.difZ_add b _]
      simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      abel
    have l : d.wallDiv (τ+σ) x = d.wallDiv τ x + d.wallDiv σ x := by
      ext
      simp only [Drum.wallDiv,e,mul_add, Finset.sum_add_distrib, Pi.add_apply]
    rw [l,u.div,v.div,add_zero]
end

variable (hz : z x = 0)
include hz

theorem trace_clash : traceZ n.clash x = 0 := by
  have m := (h.mixed _ hx)
  rw [clash,trace_add (h.soft _ hx).hol (m.re.smul _).hol,trace_smul m.re.hol,trace_re m.hol]
  exact (h.collapse _ hx hz).soft

theorem trace_w (i) : traceZ (n.chorus.w i) x = 0 := by
  change traceZ (if i = true then n.clash else 0) x = 0
  split
  · exact h.trace_clash hx hz
  · exact Prod.ext rfl (difZ_const ..)

theorem trace_duet (i) :
    traceZ (n.duet i) x = (0, n.kit.d.initial 0 (strum i n.key) x) := by
  have a := h.leg true _ hx
  have b := h.leg false _ hx
  rw [duet,trace_add (note_strum a i).hol (note_strum b i).hol]
  cases i with
  | true =>
    rw [strum,trace_re a.hol,trace_re b.hol,← re_add,(h.collapse _ hx hz).leg]
    exact Prod.ext (re_zero) (re_pack ..)
  | false =>
    rw [strum,trace_im a.hol,trace_im b.hol,← im_add,(h.collapse _ hx hz).leg]
    exact Prod.ext (im_zero) (im_pack ..)

omit [ArcTheory] in
theorem key_hol (i) : HolAt (strum i n.key) x := by
  have k := (h.collapse _ hx hz).hol
  cases i
  · exact hol_im k
  · exact hol_re k

variable [FrameTheory] [Silk.Ward]

omit h hx hz [ArcTheory] [FrameTheory] [Silk.Ward] in
def shift (n : Note) (j : Bool × K) :=
  Wall.stress n.kit.d 0 (j.2 • strum j.1 n.key)

theorem trace_curve (i t) :
    traceZ (n.chorus.kit (i,t)).A x =
      traceZ n.kit.A x + (0,n.kit.d.slope x (shift n (i,t) x)) := by
  have p := (h.live _ hx).port
  obtain ⟨_,s,_⟩ := Silk.Ward.initial p.frame
  have r := s.smul p.around (h.key_hol hx hz i) 0 t
  rw [smul_zero] at r
  have v := h.duet_ok hx i
  have w := (h.chorus_good hx).w i
  change traceZ (n.kit.A + (t • n.duet i + (bend t).2 • n.chorus.w i)) x = _
  rw [trace_add p.A ((v.smul _).add (w.smul _)).hol,
    trace_add (v.smul _).hol (w.smul _).hol,
    trace_smul v.hol,trace_smul w.hol,h.trace_w hx hz,smul_zero,add_zero,h.trace_duet hx hz]
  exact congrArg (_ + ·) (Prod.ext (smul_zero _) r.symm)

theorem shift_good (j) :
    HolAt (shift n j) x ∧ n.kit.d.StressAt (shift n j) x := by
  have p := (h.live _ hx).port
  have k : HolAt (j.2 • strum j.1 n.key) x :=
    .smul (.const _) (h.key_hol hx hz _)
  obtain ⟨_,s,_⟩ := Silk.Ward.stress p.frame
  exact ⟨s.holAt p.around k 0,Silk.Ward.stress_tt p.frame hz 0 k⟩

variable [Theory]

theorem chorus_hits : n.chorus.Hits x := by
  obtain ⟨τ,p⟩ := h.wallAt
  refine ⟨fun j => τ + shift n j, fun i => ((h.chorus_good hx).sound i).mono fun t e =>
    ⟨e,hz,(p _ hx hz).hol.add (h.shift_good hx hz (i,t)).1,?_⟩⟩
  filter_upwards [n.near hx, (p _ hx hz).cauchy] with y hy u hw
  obtain ⟨a,b,c⟩ := u hw
  obtain ⟨d,k⟩ := h.shift_good hy hw (i,t)
  have tr : traceZ n.kit.A y = (0,n.kit.d.slope y (τ y)) := Prod.ext b c
  have l := h.trace_curve hy hw i t
  rw [tr] at l
  exact ⟨stress_add (p _ hy hw).hol d a k,
    (congrArg Prod.fst l).trans (add_zero _),
    (congrArg Prod.snd l).trans ((n.kit.d.slopeLinear y).map_add ..).symm⟩

omit hz

/-! ## The chorus propagates! -/

omit [Silk.Ward] in
theorem chorus_wave : n.chorus.No Kit.wave x :=
  have e := h.equations _ hx
  (h.chorus_no hx Audible.wave).mpr
    ⟨e.base,by rw [e.leg,e.leg,add_zero],by rw [e.soft,e.mixed,re_zero,smul_zero,add_zero]⟩

omit hx in
theorem chorus_tone :
    ∀ᶠ x in nhdsZ n.o, ∀ i, n.chorus.No (Sweep.T i) x := by
  obtain ⟨τ,p⟩ := h.wallAt
  have g := n.near mem_disc_self
  have hr : Echo.Rim n.o n.kit :=
    ⟨(p _ mem_disc_self h.wall).toFitAt,
      g.mono fun _ hx hz => (Theory.wall (p _ hx hz)).g⟩
  exact Sweep.propagate h.wall hr (g.mono fun _ hx => h.chorus_good hx)
    (g.mono fun _ hx hz => h.chorus_hits hx hz) (g.mono fun _ hx => h.chorus_wave hx)

variable [ElemTheory]

theorem sectionals_tone (i) : n.sectionals.No (Sweep.T i) x :=
  have hr : Reservoir (Sweep.T i) := stores_poly (Theory.weights.tone i)
  have g := ((n.near mem_disc_self).and h.chorus_tone).mono
    (fun _ q => (h.chorus_no q.1 (Sweep.audible_T i)).mp (q.2 i))
  h.sectionals_no hx (Sweep.audible_T i)
    (show Sweep.cell i (n.kit.tone x) = 0 by rw [h.tone _ hx,map_zero])
    (h.split_signal hr (g.mono fun _ q => q.2.1) hx)
    (h.split_soft hr (g.mono fun _ q => q.2.2) hx)

theorem sectionals_ein (i j) :
    n.sectionals.No (fun s y => s.ein y i j) x :=
  Sweep.ein (h.sectionals_good hx) ((n.near hx).mono fun _ hy => h.sectionals_tone hy) i j

end Ready
end Note

/-! ## Passing to Einstein

We now have Taylor vanishing of Einstein along paths. Express
this in the linear and bilinear slots of WAction.
-/

namespace Sweep

open Cal WAction

abbrev Met := Space → Sq 4 K

variable [ZoomTheory] {x : Space}

theorem speed_ein {g : K → Met} (hn : niceJointM g 0 x) (hd : (g 0 x).det ≠ 0) (i j) :
    speed (fun t => B omega (g t) x i j) =
      dB omega (g 0) (WAction.vel g 0) x i j :=
  congrArg (fun m => m i j) (dotM_B omega hn hd)

theorem accel_ein {g : K → Met} (hn : niceJointM g 0 x) (hd : (g 0 x).det ≠ 0) (i j) :
    accel (fun t => B omega (g t) x i j) =
    (d2B omega (g 0) (WAction.vel g 0) (WAction.vel g 0) x +
      dB omega (g 0) (WAction.vel (WAction.vel g) 0) x) i j := by
  have h : niceJointM (WAction.vel g) 0 x := hn.diffTime
  rw [← dotM_dB omega hn hd h]
  have e := eventually_moves_zero hn hd
  rw [hoodAt_zoom] at e
  exact difZ_congr (g:=fun t => dB omega (g t) (WAction.vel g t) x i j)
    (e.mono fun _ l => congrArg (fun m => m i j) (dotM_B omega l.nice l.det)) _

variable {I : Type}

def met (P : Sweep I) (i : I) (t : K) : Met := (P.kit (i,t)).g

omit [ZoomTheory] in
theorem met_zero (P : Sweep I) (i) : P.met i 0 = P.s.g := by rw [met,P.kit_zero]

def jump (P : Sweep I) (i : I) : Met := WAction.vel (P.met i) 0

def spring (P : Sweep I) (i : I) : Met := WAction.vel (WAction.vel (P.met i)) 0

variable [ArcTheory] [Drums.Theory] [FrameTheory] {P : Sweep I}

namespace Good
variable (h : P.Good x)
include h

omit [ZoomTheory] in
theorem nice (i) : niceJointM (P.met i) 0 x :=
  niceJointM_zoom.mpr (h.joint Audible.fabric i)

theorem nice_jump (i) : niceM (P.jump i) x :=
  (h.nice i).diffTime.space

theorem nice_spring (i) : niceM (P.spring i) x :=
  (h.nice i).diffTime.diffTime.space

omit [ZoomTheory] [ArcTheory] [Drums.Theory] [FrameTheory] in
theorem det (i) : (P.met i 0 x).det ≠ 0 :=
  P.met_zero i |>.symm ▸ h.live.port.det

variable [Fintype I]

def entry (i j : Fin 4) : Sq 4 K →ₗ[K] K :=
  ⟨⟨(· i j),fun _ _ => rfl⟩,fun _ _ => rfl⟩

omit [ZoomTheory] in
theorem metric_vel (i) :
    P.jump i x = P.cut (Audience.vel i) Kit.g x := by
  ext a b
  exact proj_linear (h.smooth Audible.fabric) (entry a b) (Audience.vel i)

omit [ZoomTheory] in
theorem metric_beam :
    (∑ i, P.spring i) x = P.cut beam Kit.g x := by
  ext a b
  rw [Finset.sum_apply,Matrix.sum_apply]
  exact proj_linear (h.smooth Audible.fabric) (entry a b) beam

variable (m : ∀ a b, P.No (fun s y => s.ein y a b) x)
include m

theorem ein_jump {i} {v : Met} (ev : P.jump i =ᶠ[hood x] v) :
    dB omega P.s.g v x = 0 := by
  refine ((dB_slot _ _ _).congr (h.nice_jump i) ev).symm.trans ?_
  ext a b
  have e := speed_ein (h.nice i) (h.det i) a b
  rw [P.met_zero] at e
  exact e.symm.trans ((m a b).check (Audience.vel i))

theorem ein_spring {v : I → Met} {w : Met} (ev : ∀ i, P.jump i =ᶠ[hood x] v i)
    (ew : (∑ i, P.spring i) =ᶠ[hood x] w) :
    dB omega P.s.g w x + ∑ i, d2B omega P.s.g (v i) (v i) x = 0 := by
  have ns : niceM (∑ i, P.spring i) x := by
    intro i j
    simp only [Finset.sum_apply, Matrix.sum_apply]
    exact nice_sum fun k => h.nice_spring k i j
  have lin := dB_slot omega P.s.g x
  have l := (lin.congr ns ew).symm.trans (lin.sum _ _ h.nice_spring)
  rw [l,add_comm,← Finset.sum_add_distrib]
  have e (i) : d2B omega P.s.g (v i) (v i) x =
      d2B omega P.s.g (P.jump i) (P.jump i) x :=
    (((d2B_slot1 ..).congr (h.nice_jump i) (ev i)).trans
      ((d2B_slot2 ..).congr (h.nice_jump i) (ev i))).symm
  simp only [e]
  ext a b
  rw [Matrix.sum_apply]
  refine .trans ?_ ((m a b).check beam)
  rw [Audience.proj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l := accel_ein (h.nice i) (h.det i) a b
  rw [P.met_zero] at l
  exact l.symm

end Good
end Sweep

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [Theory] [FrameTheory] [Silk.Ward]

theorem Note.Ready.propagate {n : Note} (h : n.Ready) {x} (hx : x ∈ n.patch) : n.Einstein x := by
  have good := h.sectionals_good hx
  have m := h.sectionals_ein hx
  let v (i : Bool × Bool) := strum i.2 (n.dleg i.1)
  have ev (i) : n.sectionals.jump i =ᶠ[nhdsZ x] v i := by
    filter_upwards [n.near hx] with y hy
    refine ((h.sectionals_good hy).metric_vel i).trans
      ((h.sectionals_vel hy Audible.fabric i.1 i.2).trans ?_)
    rcases i with ⟨σ,_|_⟩ <;> rfl
  have ew : (∑ i, n.sectionals.spring i) =ᶠ[nhdsZ x] n.dsoft :=
    (n.near hx).mono fun _ hy => (h.sectionals_good hy).metric_beam.trans
      (h.sectionals_beam hy Audible.fabric)
  constructor
  · intro σ
    apply Tint.ext
    · rw [tint,re_pack,re_zero]
      exact good.ein_jump m (ev (σ,true))
    · rw [tint,im_pack,im_zero]
      exact good.ein_jump m (ev (σ,false))
  · have t := good.ein_spring m ev ew
    rw [Fintype.sum_prod_type] at t
    simp_rw [Fintype.sum_bool] at t ⊢
    exact t

omit [Zoom] in
theorem wardProof : WardTheory where
  propagate _ h _ hx := h.propagate hx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Unary.wardProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
