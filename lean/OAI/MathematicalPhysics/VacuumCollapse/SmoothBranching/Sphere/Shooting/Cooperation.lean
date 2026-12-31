module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Exit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cooperative shooting derivative

V C5. Infinitesimal comparison along a free shot at secondary
amplitude η. Corollary: on a critical shot, η∂η q is positive
at the double. Thus increasing (positive) η takes us from simple
through critical to stopping, nondegenerately.

On positive prefixes take variation
δ = η∂η + r∂x
normalized by δw = -1, so it commutes with q∂x.

* A scalar invariant cone specified by g = -δz > 0 and lower
  bounds on δq and q∂x g. While in this cone (and on a short
  starting segment), δα ≥ 0 and δβ ≥ -g/100 for energies
  supporting the respective packets. This uses the transport
  laws for α and β. Hence good variations of the densities:
  δρ ≥ 0 and δτ ≥ (2-g/100)τ; these in turn keep us in the cone.
* At a terminal double, the shift r cannot be too negative (the
  integrated δτ estimate). If η∂η q were nonpositive there,
  we'd contradict this using q∂x r = δq.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

/-! ## Variation inequalities in the box -/

open Radial

def shrink (q e : ℝ) := (stretch q e)⁻¹

def bend (q e : ℝ) := cc q e / stretch q e^2

lemma shrink_coeff : Coeff shrink :=
  fun h i => (stretch_coeff h i).inv (stretch_pos h i).ne'

section

variable {q e : ℝ} (hz : q ∈ zone) (hp : 0 < q) (he : e ∈ band.S)
include hz he

lemma dstretch : HasDerivAt (fun t => stretch t e) (cc q e) q :=
  ((deriv_disc (hasDerivAt_id' q) (hasDerivAt_const q e) (gap hz he)).div_const e).congr_deriv
    (by simp [cc,div_eq_mul_inv,mul_comm])

lemma dshrink : HasDerivAt (fun t => shrink t e) (-bend q e) q :=
  ((dstretch hz he).inv (stretch_pos hz he).ne').congr_deriv (by simp [bend,neg_div])

include hp

lemma stretch_bounds (_hl : 3 ≤ e^2) : stretch q e ∈ Icc (rim q) 5 :=
  ⟨(rim.le hz hp.le).trans (stretch_one hz hp.le he), stretch_five hz he⟩

lemma shrink_bounds (hl : 3 ≤ e^2) : shrink q e ∈ Icc (rim q) 5 := by
  rw [shrink, stretch_mult hz he]
  constructor
  · rarith [rim.eq hz,hp * mult_rim hz hp.le he hl]
  · rarith [hp * mult_pos hz he]

lemma bend_bounds {d : ℝ} (hd : 0 < d) (hl : d ≤ e^2) : bend q e ∈ Icc 0 (1/d) :=
  ⟨div_nonneg (cc_pos hz he).le (sq_nonneg _),
   (div_le_self (cc_pos hz he).le (one_le_pow₀ (stretch_one hz hp.le he))).trans
    (cc_bound hz hp.le he hd hl)⟩

end

namespace Face

def weight (f : ℝ → ℝ → ℝ) (s : Face) : Packet :=
  band.pull (f s.q) * (s.ρ+s.τ) + s.z • (s.ρ-s.τ)

variable {f : ℝ → ℝ → ℝ} {s : Face}

lemma weight_cd (hf : Coeff f) (hz : s.q ∈ zone) :
    DifferentiableAt ℝ (weight f) s :=
  (((hf.cd (n := 1) hz).comp s q_cd).mul (ρ_cd.add τ_cd) |>.add
    (z_cd.smul (ρ_cd.sub τ_cd))).differentiableAt (by simp)

lemma weight_eval (hf : Coeff f) (hz : s.q ∈ zone) (e : band.S) :
    s.weight f e =
      (f s.q e + s.z)*s.ρ e + (f s.q e - s.z)*s.τ e := by
  simp [weight,hf.eval hz]
  rarith

lemma weight_int : band.int (s.weight f) = s.sum f + s.z*(s.A-s.B) := by
  simp [weight,sum,total,A,B]

lemma Valid.weight_stretch (h : s.Valid) : band.int (s.weight stretch) = s.q - s.P := by
  rw [weight_int]; rarith [h.balance]

lemma Valid.weight_shrink (h : s.Valid) :
    band.int (s.weight shrink) = -2*(s.q*s.dz) + 3*s.P - s.q := by
  have : s.sum stretch - s.sum shrink = 2*s.q*s.C := by
    unfold Face.C sum total
    rw [← smul_eq_mul (α := ℝ) (2*s.q),← map_sub,← map_smul]
    congr 1
    ext e
    simp [stretch_coeff.eval h.zone,shrink_coeff.eval h.zone,cc_coeff.eval h.zone,shrink]
    rarith [stretch_split h.zone e.property * (s.ρ e + s.τ e)]
  rw [weight_int,dz]
  rarith [this,h.qG,h.balance]

/-- Density cone conditions at one point along a variation. -/
structure GoodVar (F : ℝ → Face) (g v : ℝ) : Prop where
  box : (F 0).Boxed
  valid : ∀ᶠ t in 𝓝 0, (F t).Valid
  diff : DifferentiableAt ℝ F 0
  pos : 0 < g
  dq : HasDerivAt (fun t => (F t).q) v 0
  dz : HasDerivAt (fun t => (F t).z) (-g) 0
  dρ : ∀ e, ∃ a, HasDerivAt (fun t => (F t).ρ e) ((F 0).ρ e * a) 0 ∧
    (3 ≤ e.1^2 → 0 ≤ a)
  dτ : ∀ e, ∃ b, HasDerivAt (fun t => (F t).τ e) ((F 0).τ e * b) 0 ∧
    (e.1 ∈ shore → 2 - g/100 ≤ b)

namespace GoodVar

variable {F : ℝ → Face} {g v w : ℝ} (h : GoodVar F g v)
include h

lemma dP : HasDerivAt (fun t => (F t).P) ((F 0).z*g) 0 :=
  (((h.dz.pow 2).const_sub 1).div_const 2).congr_deriv (by norm_num; rarith)

private lemma lower (hf : Coeff f)
    (hb : ∀ e : band.S, 3 ≤ e.1^2 → f (F 0).q e ∈ Icc (rim (F 0).q) 5)
    {a b : ℝ}
    (hd : ∀ e : band.S, ∃ c, HasDerivAt (fun t => f (F t).q e) c 0 ∧
      (3 ≤ e.1^2 → a ≤ c) ∧ (e.1 ∈ shore → b ≤ c))
    (hw : HasDerivAt (fun t => band.int ((F t).weight f)) w 0) :
    (a-g)*(F 0).A + (b+g/2)*(F 0).B ≤ w := by
  have d := ((weight_cd hf h.box.zone).comp 0 h.diff).hasDerivAt
  rw [hw.unique (band.int_deriv d)]
  unfold A B
  rw [← smul_eq_mul _ (band.int _), ← smul_eq_mul (b+g/2) _, ← map_smul, ← map_smul,
    ← map_add]
  apply band.int_mono
  intro e
  obtain ⟨c,dc,ca,cb⟩ := hd e
  obtain ⟨r,dr,hr⟩ := h.dρ e
  obtain ⟨s,ds,hs⟩ := h.dτ e
  have d1 := ((dc.add h.dz).mul dr).add ((dc.sub h.dz).mul ds)
  rw [(band.eval_deriv d e).unique (d1.congr_of_eventuallyEq
    (h.valid.mono fun _ hv => weight_eval hf hv.zone e))]
  simp
  apply add_le_add
  · rw [← mul_assoc, mul_right_comm _ _ r, ← add_mul]
    rcases (h.box.ρ e).eq_or_lt with he|he
    · simp [← he]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    have hl := h.box.first e he
    rarith [ca hl, hr hl*(hb e hl).1,hr hl*h.box.bot]
  · rw [← mul_assoc, mul_right_comm _ _ s, ← add_mul]
    rcases (h.box.τ e).eq_or_lt with he|he
    · simp [← he]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    have hl := h.box.second e he
    obtain ⟨hl₁,hl₂⟩ := hb e (shore_three hl)
    rarith [cb hl, hs hl*hl₁, hs hl*h.box.top,hl₁,h.box.top,h.pos*hl₂,h.pos*h.box.z_lower,h.pos]

lemma q_bound : -3*g < v := by
  by_contra! hn
  have vn : v ≤ 0 := by rarith [hn,h.pos]
  have l := h.lower stretch_coeff (fun e => stretch_bounds h.box.zone h.box.pos e.property)
    (a := v/3) (b := v/10)
    (fun e =>
      have d := (dstretch h.box.zone e.property).comp (h₂ := fun t => stretch t e) 0 h.dq
      ⟨_,d,
      fun hl => by rarith [cc_bound h.box.zone h.box.pos.le e.property (by norm_num) hl * vn],
      fun hl => by
        rarith [cc_bound h.box.zone h.box.pos.le e.property
            (by norm_num) (shore_sq hl)*vn, vn]⟩)
    ((h.dq.sub h.dP).congr_of_eventuallyEq (h.valid.mono fun _ hv => hv.weight_stretch))
  rarith [l,h.pos*h.box.z_lower,h.box.small*h.pos,h.box.small*vn,h.box.B*h.pos,
    h.box.bound*hn, hn]

lemma z_bound (hw : HasDerivAt (fun t => (F t).q*(F t).dz) (-w) 0) :
    v/8 - 10*g < w := by
  have s := h.q_bound
  have b (e : band.S) (he : 3 ≤ e.1^2) :
      -(v+3*g)/3 ≤ -bend (F 0).q e * v := by
    obtain ⟨bl,bu⟩ := bend_bounds h.box.zone h.box.pos e.property (by norm_num) he
    rarith [bu*s, bl*h.pos]
  have l := h.lower shrink_coeff (fun e => shrink_bounds h.box.zone h.box.pos e.property)
    (fun e =>
      have d := (dshrink h.box.zone e.property).comp (h₂ := fun t => shrink t e) 0 h.dq
      ⟨_,d,b e,
      fun hl => b e (shore_three hl)⟩)
    ((((hw.const_mul (-2)).add (h.dP.const_mul 3)).sub h.dq).congr_of_eventuallyEq
      (h.valid.mono fun _ hv => hv.weight_shrink))
  rarith [l,s,h.pos*h.box.z_upper,h.box.small*h.pos,h.box.small*s,h.box.B*h.pos,
    h.box.bound*s,h.pos]

lemma B_bound (hd : HasDerivAt (fun t => (F t).B) w 0) :
    (2-g/100)*(F 0).B ≤ w := by
  have d := (((τ_cd (n := 1)).differentiableAt (by simp)).comp 0 h.diff).hasDerivAt
  rw [hd.unique (band.int_deriv d),B, ← smul_eq_mul _ (band.int _), ← map_smul]
  apply band.int_mono
  intro e
  obtain ⟨b,db,hb⟩ := h.dτ e
  rw [(band.eval_deriv d e).unique db,ContinuousMap.smul_apply,smul_eq_mul]
  rcases (h.box.τ e).eq_or_lt with he|he
  · simp [← he]
  · rarith [hb (h.box.second e he)*he]

end GoodVar
end Face

/-! ## Variation calculus -/

namespace Track

abbrev Obs := Plane → ℝ → ℝ

def Smooth (f : Obs) (p : Plane) (x : ℝ) := ContDiffAt ℝ 2 (Function.uncurry f) (p,x)

def line (p : Plane) (x c t : ℝ) : Space :=
  ((p.1,p.2+t*p.2),x+t*c)

def dir (p : Plane) (c : ℝ) : Space := ((0,p.2),c)

@[simp] lemma line0 (p : Plane) (x c : ℝ) : line p x c 0 = (p,x) := by simp [line]

lemma dline (p : Plane) (x c : ℝ) : HasDerivAt (line p x c) (dir p c) 0 := by
  unfold line dir
  simpa using ((hasDerivAt_const 0 p.1).prodMk
    (((hasDerivAt_id' (0:ℝ)).mul_const p.2).const_add p.2)).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add x)

lemma tline (p : Plane) (x c : ℝ) : Tendsto (line p x c) (𝓝 0) (𝓝 (p,x)) := by
  simpa using (dline p x c).continuousAt.tendsto

def D (f : Obs) (p : Plane) (c x : ℝ) :=
  fderiv ℝ (Function.uncurry f) (p,x) (dir p c)

def Dx (f : Obs) (p : Plane) (x : ℝ) :=
  fderiv ℝ (Function.uncurry f) (p,x) (0,1)

variable {T : Track} {p : Plane} {x y : ℝ} {f : Obs}

lemma smooth (h : ContDiffAt ℝ T.n (Function.uncurry f) (p,x)) : Smooth f p x :=
  h.of_le (by exact_mod_cast T.order)

namespace Smooth

lemma cd (h : Smooth f p x) : ContDiffAt ℝ 2 (Function.uncurry f) (p,x) := h

lemma fd (h : Smooth f p x) :
    ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) (p,x) :=
  h.cd.fderiv_right le_rfl

lemma var (h : Smooth f p x) (c : ℝ) :
    HasDerivAt (fun t => f (line p x c t).1 (line p x c t).2) (D f p c x) 0 :=
  (h.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (dline p x c) (line0 ..).symm

lemma x_cd (h : Smooth f p x) : ContDiffAt ℝ 1 (f p) x :=
  (h.cd.of_le (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma dx (h : Smooth f p x) : HasDerivAt (f p) (Dx f p x) x :=
  (h.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))

lemma shift (h : Smooth f p x) (c r : ℝ) {v : ℝ} (hd : HasDerivAt (f p) v x) :
    D f p r x = D f p c x + (r-c)*v := by
  have : dir p r = dir p c + (r-c) • ((0,1):Space) := by simp [dir]
  rw [hd.unique h.dx]
  unfold D Dx
  rw [this,map_add,map_smul,smul_eq_mul]

lemma cd_D (h : Smooth f p x) {r : ℝ → ℝ} (hr : ContDiffAt ℝ 1 r x) :
    ContDiffAt ℝ 1 (fun y => D f p (r y) y) x :=
  (h.fd.comp x (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    (contDiffAt_const.prodMk hr)

lemma cd_const (h : Smooth f p x) (c : ℝ) : ContDiffAt ℝ 1 (D f p c) x :=
  h.cd_D contDiffAt_const

/-- Interchange derivatives, allowing moving variation. -/
lemma mixed (h : Smooth f p x) {r : ℝ → ℝ} {a : ℝ} (hr : HasDerivAt r a x) :
    HasDerivAt (fun t => Dx f (line p x (r x) t).1 (line p x (r x) t).2)
      (deriv (fun y => D f p (r y) y) x - a*Dx f p x) 0 := by
  have H := (h.fd.differentiableAt (by simp)).hasFDerivAt
  have d := (H.comp_hasDerivAt x ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))).clm_apply
    ((hasDerivAt_const x ((0,p.2):Plane)).prodMk hr)
  refine ((H.comp_hasDerivAt_of_eq 0 (dline p x (r x)) (line0 ..).symm).clm_apply
    (hasDerivAt_const 0 (0,1))).congr_deriv ?_
  unfold D dir Dx
  simp only [Function.comp_apply] at d
  rw [d.deriv,(h.cd.isSymmSndFDerivAt (by simp)).eq,map_zero,
    show ((0,a):Space) = a • ((0,1):Space) by simp, map_smul,smul_eq_mul]
  rarith

lemma flat (h : Smooth f p x) {b : ℝ} (he : ∀ η, f (p.1,η) x = b) :
    D f p 0 x = 0 :=
  (h.var 0).unique ((hasDerivAt_const 0 b).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [line,he]))

lemma launch (h : Smooth f p x) {b : ℝ} (he : ∀ η, Dx f (p.1,η) x = b)
    {r : ℝ → ℝ} {a : ℝ} (hc : ContDiffAt ℝ 1 r x) (hr : HasDerivAt r a x) (hz : r x = 0) :
    HasDerivAt (fun y => D f p (r y) y) (a*b) x := by
  refine ((h.cd_D hc).differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
  have := (h.mixed hr).unique ((hasDerivAt_const 0 b).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [hz,line,he]))
  rarith [this,he p.2*a]

end Smooth

/-! ## Along a free shot -/

variable (T)

abbrev Q (p : Plane) (x : ℝ) := (T.phase p x).q
abbrev Z (p : Plane) (x : ℝ) := (T.phase p x).z
abbrev K (p : Plane) (x : ℝ) := (T.phase p x).k
abbrev A (p : Plane) (x : ℝ) := (T.phase p x).A
abbrev B (p : Plane) (x : ℝ) := (T.phase p x).B

structure Nice (p : Plane) (x : ℝ) : Prop where
  cd : ContDiffAt ℝ T.n (Function.uncurry T.phase) (p,x)

def shift (p : Plane) (x : ℝ) :=
  -(T.Q p x * (1+D T.omega p 0 x) + D T.Q p 0 x / T.κ p.1)

def delta (f : Obs) (p : Plane) (x : ℝ) :=
  D f p (T.shift p x) x

def g (p : Plane) (x : ℝ) := -T.delta T.Z p x
def vq (p : Plane) (x : ℝ) := T.delta T.Q p x

def pathVar (p : Plane) (x : ℝ) := line p x (T.shift p x)

lemma pv (p : Plane) (x : ℝ) : Tendsto (T.pathVar p x) (𝓝 0) (𝓝 (p,x)) := tline ..
@[simp] lemma pv0 (p : Plane) (x : ℝ) : T.pathVar p x 0 = (p,x) := line0 ..

variable {T}

lemma delta_deriv (h : Smooth f p x) (T : Track) :
    HasDerivAt (fun t => f (T.pathVar p x t).1 (T.pathVar p x t).2)
      (T.delta f p x) 0 := h.var _

namespace Nice

lemma sQ (h : T.Nice p x) : Smooth T.Q p x := smooth (Face.q_cd.comp _ h.cd)
lemma sK (h : T.Nice p x) : Smooth T.K p x := smooth (Face.k_cd.comp _ h.cd)
lemma sZ (h : T.Nice p x) : Smooth T.Z p x := smooth (Face.z_cd.comp _ h.cd)
lemma sA (h : T.Nice p x) : Smooth T.A p x := smooth (Face.A_cd.comp _ h.cd)
lemma sB (h : T.Nice p x) : Smooth T.B p x := smooth (Face.B_cd.comp _ h.cd)

end Nice

namespace Reach

lemma nice (h : T.Reach p x) : T.Nice p x := ⟨h.phase_cd⟩

lemma so (h : T.Reach p x) : Smooth T.omega p x := smooth h.omega_cd

lemma shift_cd (h : T.Reach p x) : ContDiffAt ℝ 1 (T.shift p) x :=
  ((h.nice.sQ.x_cd.mul (contDiffAt_const.add (h.so.cd_const 0))).add
    ((h.nice.sQ.cd_const 0).div_const _)).neg

lemma ds (h : T.Reach p x) : HasDerivAt (T.shift p) (deriv (T.shift p) x) x :=
  (h.shift_cd.differentiableAt (by simp)).hasDerivAt

lemma cd_delta (h : T.Reach p x) (hf : Smooth f p x) :
    ContDiffAt ℝ 1 (T.delta f p) x := hf.cd_D h.shift_cd

lemma gv (h : T.Reach p x) : ContinuousAt (T.vq p) x :=
  (h.cd_delta h.nice.sQ).continuousAt

lemma cd_g (h : T.Reach p x) : ContDiffAt ℝ 1 (T.g p) x :=
  (h.cd_delta h.nice.sZ).neg

lemma dg (h : T.Reach p x) : HasDerivAt (T.g p) (deriv (T.g p) x) x :=
  (h.cd_g.differentiableAt (by simp)).hasDerivAt

lemma cd_g' (h : T.Reach p x) : ContinuousAt (deriv (T.g p)) x :=
  (h.cd_g.derivWithin (m := 0) (by simp)).continuousAt

/-! ### Commutation with q∂x -/

lemma sw (h : T.Reach p x) (hx : 0 < x) : Smooth T.w p x := smooth (h.w_cd hx)

lemma dxw (h : T.Reach p x) (hx : 0 < x) : T.Q p x * Dx T.w p x = 1 := by
  rw [(h.sw hx).dx.unique (h.d_w hx),← h.q_eq]
  exact mul_one_div_cancel (h.phase_pos hx).ne'

lemma δw (h : T.Reach p x) (hx : 0 < x) : T.delta T.w p x = -1 := by
  have hw := h.sw hx
  have pos : 0 < T.Q p x := h.phase_pos hx
  have dd := (((h.nice.sQ.var 0).log (by rw [line0]; exact pos.ne')).div_const
    (T.κ p.1)).add (h.so.var 0)
  simp only [line0] at dd
  have eq := (hw.var 0).unique (dd.congr_of_eventuallyEq
    (((tline p x 0).eventually h.eventually).mono fun _ hr => by
      simp only [Pi.add_apply,w,Q,q_eq hr]; rfl))
  rw [delta,hw.shift 0 _ (h.d_w hx),← h.q_eq,eq,shift]
  change _ + (_ - 0) * (1 / T.Q p x) = _
  field_simp [pos.ne', (T.κ_pos p.1).ne']
  rarith

private lemma pre (h : T.Reach p x) (hf : Smooth f p x) :
    HasDerivAt (fun t => let u := T.pathVar p x t; T.Q u.1 u.2 * Dx f u.1 u.2)
      (T.Q p x * deriv (T.delta f p) x +
        (T.vq p x - T.Q p x * deriv (T.shift p) x)*Dx f p x) 0 := by
  refine ((delta_deriv h.nice.sQ T).mul (hf.mixed h.ds)).congr_deriv ?_
  simp only [pv0,line0]
  unfold vq delta
  rarith

lemma evY (h : T.Reach p x) : ∀ᶠ y in 𝓝 x, T.Reach p y :=
  (continuousAt_const.prodMk continuousAt_id).eventually h.eventually

lemma evVar (h : T.Reach p x) (hx : 0 < x) :
    ∀ᶠ t in 𝓝 0, let u := T.pathVar p x t; T.Reach u.1 u.2 ∧ 0 < u.2 :=
  (T.pv p x).eventually (h.eventually.and (continuousAt_snd.eventually (lt_mem_nhds hx)))

lemma speed (h : T.Reach p x) (hx : 0 < x) :
    T.Q p x * deriv (T.shift p) x = T.vq p x := by
  have d0 : HasDerivAt (T.delta T.w p) 0 x :=
    (hasDerivAt_const x (-1)).congr_of_eventuallyEq
      (h.evY.mp ((eventually_gt_nhds hx).mono fun _ hp hr => hr.δw hp))
  have d := (h.pre (h.sw hx)).unique ((hasDerivAt_const 0 1).congr_of_eventuallyEq
    ((h.evVar hx).mono fun _ u => u.1.dxw u.2))
  rw [d0.deriv] at d
  have nz : Dx T.w p x ≠ 0 := right_ne_zero_of_mul (by rw [h.dxw hx]; simp)
  symm; simpa [nz,sub_eq_zero] using d

lemma commute (h : T.Reach p x) (hx : 0 < x) (hf : Smooth f p x) :
    HasDerivAt (fun t => let u := T.pathVar p x t; T.Q u.1 u.2 * Dx f u.1 u.2)
      (T.Q p x * deriv (T.delta f p) x) 0 :=
  (h.pre hf).congr_deriv (by rw [h.speed hx]; simp)

end Reach

/-! ## The invariant cone -/

structure Cone (T : Track) (p : Plane) (x : ℝ) : Prop where
  pos : 0 < T.g p x
  v : -3*T.g p x < T.vq p x
  dg : T.vq p x/8 - 10*T.g p x < T.Q p x * deriv (T.g p) x

lemma Cone.ev (h : T.Cone p x) (hr : T.Reach p x) :
    ∀ᶠ y in 𝓝 x, T.Cone p y := by
  filter_upwards [hr.dg.continuousAt.eventually (lt_mem_nhds h.pos),
    (continuousAt_const.mul hr.dg.continuousAt).eventually_lt hr.gv h.v,
    ((hr.gv.div_const 8).sub (continuousAt_const.mul hr.dg.continuousAt)).eventually_lt
      (hr.nice.sQ.dx.continuousAt.mul hr.cd_g') h.dg]
    with y a b c using ⟨a,b,c⟩

section

variable (T) (p)

lemma dxQ0 : Dx T.Q p 0 = T.κ p.1 := by
  have h := T.reach_zero p
  have d := h.dq.congr_of_eventuallyEq (f₁ := T.Q p) (h.evY.mono fun _ a => a.q_eq)
  rw [h.nice.sQ.dx.unique d,← h.k_eq,T.k_zero,neg_neg]

lemma dxZ0 : Dx T.Z p 0 = 2*T.κ p.1 * T.lI p 0 := by
  have h := T.reach_zero p
  have dl : Smooth T.lI p 0 := smooth (State.cdL h.high.cd)
  refine h.nice.sZ.dx.unique (((((h.nice.sQ.dx.const_mul 2).mul dl.dx).const_add (-1)).congr_deriv
    (by rw [dxQ0,Q,T.q_zero]; simp)).congr_of_eventuallyEq (h.evY.mono fun _ a => a.z_l))

lemma DQ0 : D T.Q p 0 0 = 0 := (T.reach_zero p).nice.sQ.flat fun _ => T.q_zero _

lemma shift0 : T.shift p 0 = 0 := by rw [shift,DQ0,Q,T.q_zero]; simp

lemma delta0 (h : Smooth f p 0) {b : ℝ} (he : ∀ η, f (p.1,η) 0 = b) :
    T.delta f p 0 = 0 := by rw [delta,shift0,h.flat he]

lemma g0 : T.g p 0 = 0 := by
  rw [g,T.delta0 p (T.reach_zero p).nice.sZ (fun _ => T.z_zero _),neg_zero]

lemma vq0 : T.vq p 0 = 0 := by rw [vq,delta,shift0,DQ0]

lemma ds0 : HasDerivAt (T.shift p) (-T.κ p.1) 0 := by
  have h := T.reach_zero p
  have do_free := ((h.so.cd_const 0).differentiableAt (by simp)).hasDerivAt
  refine ((h.nice.sQ.dx.mul (do_free.const_add 1)).add
    ((h.nice.sQ.launch (b := T.κ p.1) (fun _ => T.dxQ0 _) contDiffAt_const
      (hasDerivAt_const 0 0) rfl).div_const _)).neg.congr_deriv ?_
  simp [dxQ0,h.so.flat (fun _ => T.omega_zero _),show T.Q p 0 = 0 from T.q_zero _]

lemma dv0 : HasDerivAt (T.vq p) (-(T.κ p.1^2)) 0 :=
  ((T.reach_zero p).nice.sQ.launch (b := T.κ p.1) (fun _ => T.dxQ0 _) (T.reach_zero p).shift_cd
    (T.ds0 p) (T.shift0 p)).congr_deriv (by rarith)

lemma dg0 : HasDerivAt (T.g p) (2*T.κ p.1^2*T.lI p 0) 0 := by
  have z (η : ℝ) : Dx T.Z (p.1,η) 0 = 2*T.κ p.1*T.lI p 0 := by
    rw [dxZ0]
    simp [lI,T.crest_zero]
  exact ((T.reach_zero p).nice.sZ.launch z (T.reach_zero p).shift_cd
    (T.ds0 p) (T.shift0 p)).neg.congr_deriv (by rarith)

lemma cone_start : ∀ᶠ y in 𝓝[>] 0, T.Cone p y := by
  have hk := pow_pos (T.κ_pos p.1) 2
  have hl := T.lI_zero p
  have dv := fall_right (T.dv0 p) (neg_neg_of_pos hk)
  have dg := rise_right ((T.dv0 p).add ((T.dg0 p).const_mul 3)) (by rarith [hk*hl])
  have d : 0 < deriv (T.g p) 0 := by rw [(T.dg0 p).deriv]; rarith [hk*hl,hk]
  filter_upwards [dv,dg,((T.reach_zero p).cd_g'.eventually (lt_mem_nhds d)).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (T.last_pos p)] with y v z g hy
  change 0 < _ at g
  simp only [Pi.add_apply] at z
  exact ⟨by rarith [v,z,T.g0 p], by rarith [z,T.g0 p,T.vq0 p],
    by rarith [v,z,T.g0 p,T.vq0 p,g*(free hy).q]⟩

end

/-! ### Closing the cone -/

def packetVar (T : Track) (p : Plane) (x : ℝ) :=
  Function.uncurry T.phase ∘ T.pathVar p x

@[simp] lemma packetVar0 (T : Track) (p : Plane) (x : ℝ) :
    T.packetVar p x 0 = T.phase p x := by simp [packetVar]

namespace Reach

lemma varQ (h : T.Reach p x) :
    HasDerivAt (fun t => (T.packetVar p x t).q) (T.vq p x) 0 := delta_deriv h.nice.sQ T

lemma varZ (h : T.Reach p x) :
    HasDerivAt (fun t => (T.packetVar p x t).z) (-T.g p x) 0 :=
  (delta_deriv h.nice.sZ T).congr_deriv (by simp [g])

variable (e : band.S)

lemma sa (h : T.Reach p x) : Smooth (T.alpha e) p x := smooth (h.alpha_cd e)
lemma sb (h : T.Reach p x) : Smooth (T.beta e) p x := smooth (h.beta_cd e)

lemma varρ (h : T.Reach p x) (hx : 0 < x) :
    HasDerivAt (fun t => (T.packetVar p x t).ρ e)
      ((T.phase p x).ρ e * T.delta (T.alpha e) p x) 0 := by
  have d := (delta_deriv (h.sa e) T).exp.const_mul (dens 0 (T.peak p.1).a e)
  rw [h.ρ_eq]
  exact (d.congr_deriv (by rw [pv0,mul_assoc])).congr_of_eventuallyEq
    ((h.evVar hx).mono fun t u => u.1.ρ_eq e)

lemma varτ (h : T.Reach p x) (hx : 0 < x) :
    HasDerivAt (fun t => (T.packetVar p x t).τ e)
      ((T.phase p x).τ e * (2 + T.delta (T.beta e) p x)) 0 := by
  have dv : HasDerivAt (fun t => volumeFactor (T.pathVar p x t).1) (2*volumeFactor p) 0 :=
    (((((hasDerivAt_id' (0:ℝ)).mul_const p.2).const_add p.2).pow 2).const_mul (Real.smoothTransition (p.1 - 1))).congr_deriv
      (by simp [volumeFactor]; rarith)
  have d := ((dv.pow 2).const_mul (dens 0 sea e)).mul ((delta_deriv (h.sb e) T).add
    ((delta_deriv (h.sw hx) T).const_mul 2)).exp
  rw [h.τ_eq e hx]
  refine (d.congr_deriv ?_).congr_of_eventuallyEq
    ((h.evVar hx).mono fun t u => u.1.τ_eq e u.2)
  simp [h.δw hx]
  rarith

lemma var_shrink (h : T.Reach p x) :
    HasDerivAt (fun t => shrink (T.packetVar p x t).q e)
      (-bend (T.Q p x) e * T.vq p x) 0 :=
  (dshrink h.valid.zone e.property).comp_of_eq (h₂ := fun q => shrink q e)
    0 h.varQ (by rw [packetVar0])

lemma dx_alpha (h : T.Reach p x) :
    T.Q p x * Dx (T.alpha e) p x = -T.Z p x - shrink (T.Q p x) e := by
  rw [← (h.sa e).dx.deriv]; exact h.alpha_flow e
lemma dx_beta (h : T.Reach p x) :
    T.Q p x * Dx (T.beta e) p x = -T.Z p x + shrink (T.Q p x) e - 2 := by
  rw [← (h.sb e).dx.deriv]; exact h.beta_flow e

lemma alpha_pos (h : T.Reach p x) (hx : 0 < x) (c : T.Cone p x) (he : 3 ≤ e.1^2) :
    0 ≤ deriv (T.delta (T.alpha e) p) x := by
  have d := (h.commute hx (h.sa e)).unique ((h.varZ.neg.sub (h.var_shrink e)).congr_of_eventuallyEq
    ((h.evVar hx).mono fun _ u => u.1.dx_alpha e))
  have hp := h.phase_pos hx
  obtain ⟨b,b'⟩ := bend_bounds h.valid.zone hp e.property (by norm_num) he
  apply nonneg_of_mul_nonneg_right _ hp
  rarith [d,b*c.v,b'*c.pos]

lemma beta_pos (h : T.Reach p x) (hx : 0 < x) (c : T.Cone p x) (he : e.1 ∈ shore) :
    0 ≤ deriv (T.delta (T.beta e) p) x + deriv (T.g p) x/100 := by
  have d := (h.commute hx (h.sb e)).unique
    (((h.varZ.neg.add (h.var_shrink e)).sub_const 2).congr_of_eventuallyEq
      ((h.evVar hx).mono fun _ u => u.1.dx_beta e))
  have hp := h.phase_pos hx
  obtain ⟨b,b'⟩ := bend_bounds h.valid.zone hp e.property (by norm_num) (shore_sq he)
  apply nonneg_of_mul_nonneg_right _ hp
  rarith [d,c.dg,b'*c.v,b*c.pos,c.v,c.pos]

end Reach

namespace Free

lemma vardz (h : T.Free p x) :
    HasDerivAt (fun t => (T.packetVar p x t).q * (T.packetVar p x t).dz)
      (-(T.Q p x * deriv (T.g p) x)) 0 := by
  refine ((h.reach.commute h.pos h.reach.nice.sZ).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold g; simp
  · filter_upwards [h.reach.evVar h.pos,(T.pv p x).eventually h.e.ev] with t u a
    exact congrArg (_ * ·) (a.dz.unique u.1.nice.sZ.dx)

lemma reach_le (h : T.Free p x) (hy : y ∈ Icc 0 x) : T.Reach p y :=
  hy.1.eq_or_lt.elim (fun he => he ▸ T.reach_zero p) (fun hl => (h.le hl hy.2).reach)

section

variable (h : T.Free p x) (hc : ∀ y ∈ Ioo 0 x, T.Cone p y)
include h hc

lemma g_pos : 0 < T.g p x := by
  obtain ⟨a,ha,hl⟩ := exists_between h.pos
  have hr (y) (hy : y ∈ Icc a x) := (h.le (ha.trans_le hy.1) hy.2).reach
  have H := lower_bound (fun y => Real.exp (20*T.w p y)*T.g p y) 0 hl.le
    (fun y hy => ((continuousAt_const.mul ((hr y hy).sw
      (ha.trans_le hy.1)).dx.continuousAt).rexp.mul
        (hr y hy).dg.continuousAt).continuousWithinAt)
    (fun y hy => by
      have r := hr y ⟨hy.1.le,hy.2.le⟩
      have yp := ha.trans hy.1
      have c := hc y ⟨yp,hy.2⟩
      exact ⟨_,(((r.sw yp).dx.const_mul 20).exp.mul r.dg),by
        rw [mul_assoc,← mul_add]
        apply mul_nonneg (Real.exp_pos _).le
        apply nonneg_of_mul_nonneg_right _ (r.phase_pos yp)
        rarith [r.dxw yp*T.g p y,c.dg,c.v,c.pos]⟩)
  exact pos_of_mul_pos_right
    (by rarith [H,Real.exp_pos (20*T.w p a)*(hc a ⟨ha,hl⟩).pos]) (Real.exp_pos (20*T.w p x)).le

lemma alpha (e : band.S) (he : 3 ≤ e.1^2) : 0 ≤ T.delta (T.alpha e) p x := by
  have d (y) (hy : y ∈ Icc 0 x) :=
    ((h.reach_le hy).cd_delta ((h.reach_le hy).sa e)).differentiableAt (by simp)
  have H := lower_bound _ 0 h.pos.le
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => ⟨_,(d y ⟨hy.1.le,hy.2.le⟩).hasDerivAt,
      (h.lt hy).reach.alpha_pos e hy.1 (hc y hy) he⟩)
  have z := T.delta0 p ((T.reach_zero p).sa e) (b := 2*(T.peak p.1).o.r)
    (fun η => T.alpha_zero _ e)
  rarith [H,z]

lemma beta (e : band.S) (he : e.1 ∈ shore) :
    2 - T.g p x/100 ≤ 2 + T.delta (T.beta e) p x := by
  have d (y) (hy : y ∈ Icc 0 x) :=
    ((((h.reach_le hy).cd_delta ((h.reach_le hy).sb e)).differentiableAt (by simp)).hasDerivAt.add
      ((h.reach_le hy).dg.div_const 100))
  have H := lower_bound (fun y => T.delta (T.beta e) p y + T.g p y/100) 0 h.pos.le
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => ⟨_,d y ⟨hy.1.le,hy.2.le⟩,(h.lt hy).reach.beta_pos e hy.1 (hc y hy) he⟩)
  have z := T.delta0 p ((T.reach_zero p).sb e) (b := 2*(T.peak p.1).o.r)
    (fun η => T.beta_zero _ e)
  rarith [H,z,T.g0 p]

lemma good_pre : Face.GoodVar (T.packetVar p x) (T.g p x) (T.vq p x) where
  box := by rw [packetVar0]; exact h.box
  valid := (h.reach.evVar h.pos).mono fun _ u => u.1.valid
  diff := ((h.reach.phase_cd.differentiableAt T.n_ne).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (dline p x (T.shift p x)) (line0 ..).symm).differentiableAt
  pos := h.g_pos hc
  dq := h.reach.varQ
  dz := h.reach.varZ
  dρ e := by rw [packetVar0]; exact ⟨_,h.reach.varρ e h.pos,h.alpha hc e⟩
  dτ e := by rw [packetVar0]; exact ⟨_,h.reach.varτ e h.pos,h.beta hc e⟩

lemma cone_pre : T.Cone p x :=
  ⟨h.g_pos hc, (h.good_pre hc).q_bound, (h.good_pre hc).z_bound h.vardz⟩

end

lemma cone (h : T.Free p x) : T.Cone p x := by
  by_contra hn
  obtain ⟨z,hz,bad,pre⟩ := first_failure (P := fun y => 0 < y → T.Cone p y)
    h.pos.le (fun h0 => (lt_irrefl _ h0).elim) (fun c => hn (c h.pos))
    (fun y hy c => by
      rcases hy.1.eq_or_lt with e|e
      · subst y
        exact (eventually_nhdsWithin_iff.mp (T.cone_start p)).mono fun _ r _ => r
      · exact ((c e).ev (h.le e hy.2).reach).mono fun _ r _ _ => r)
  exact bad fun _ => (h.le hz.1 hz.2).cone_pre fun y hy => pre y ⟨hy.1.le,hy.2⟩ hy.1

lemma good (h : T.Free p x) : Face.GoodVar (T.packetVar p x) (T.g p x) (T.vq p x) :=
  h.good_pre fun _ hy => (h.lt hy).cone

lemma δB (h : T.Free p x) : (2 - T.g p x/100)*T.B p x ≤ T.delta T.B p x := by
  have H := h.good.B_bound (delta_deriv h.reach.nice.sB T)
  rwa [packetVar0] at H

end Free

/-! ## At a terminal double

Suppose for contradiction η∂η q ≤ 0 there. For D = η∂η + c∂x,
we'll have Dq ≤ 0 and Dz ≥ 0 at impact for any c. Choose c giving
DB = 1 there (B is increasing at impact). Then Dq is negative
sufficiently close before impact: even in the tie case Dq = 0 we
have Dz = 0, so Dk = -1 by the stride constraint and thus (Dq)' = 1.

Thus (r-c)/q decreases sufficiently close, giving r-c ≤ M q.
But δB ≥ (2+δz/100)B; expanding in r-c and passing to impact
gives DB ≥ 2+Dz/100, contradiction.
-/

lemma Smooth.ev (h : Smooth f p x) : ∀ᶠ u in 𝓝 (p,x), Smooth f u.1 u.2 :=
  h.cd.eventually (by simp)

lemma Smooth.dx_cont (h : Smooth f p x) : ContinuousAt (Dx f p) x :=
  (h.fd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const

namespace Critical

variable (h : T.Critical p)
include h

lemma nice : T.Nice p (T.last p) :=
  ⟨(T.hit p).phase_cd h.high⟩

lemma dq : HasDerivAt (T.Q p) 0 (T.last p) :=
  (T.hit p).dq.congr_deriv (by rw [h.k, neg_zero])

lemma DQ (c : ℝ) : D T.Q p c (T.last p) = D T.Q p 0 (T.last p) := by
  rw [h.nice.sQ.shift 0 c h.dq]
  simp

lemma l_pos : 0 < T.lE p (T.last p) := by
  rarith [h.root.floor,rim.pos (T.valid p).zone]

lemma DZ (c : ℝ) :
    D T.Z p c (T.last p) = -2 * D T.Q p 0 (T.last p) * T.lE p (T.last p) := by
  have hl : Smooth T.lE p (T.last p) := smooth (State.cdL h.high.cd)
  refine (h.nice.sZ.var c).unique (((((h.nice.sQ.var c).const_mul 2).mul
    (hl.var c)).const_sub 1).congr_deriv ?_ |>.congr_of_eventuallyEq
      (((tline ..).eventually (T.hit p).ev).mono fun _ e => e.z_l))
  simp only [line0, show T.Q p (T.last p) = 0 from h.1, h.DQ c]
  rarith

lemma dxZ : Dx T.Z p (T.last p) = 0 := by
  have j := h.nice.sZ
  rarith [j.shift 0 1 j.dx,h.DZ 0,h.DZ 1]

lemma dxB : 0 < Dx T.B p (T.last p) := by
  rw [h.nice.sB.dx.unique (T.hit p).dB]
  rarith [(T.hit p).increase (T.impact_nn p) h.root.floor.le,h.2]

lemma choose_c : ∃ c : ℝ, D T.B p c (T.last p) = 1 := by
  refine ⟨(1 - D T.B p 0 (T.last p)) / Dx T.B p (T.last p), ?_⟩
  rw [h.nice.sB.shift 0 _ h.nice.sB.dx, sub_zero, div_mul_cancel₀ _ h.dxB.ne']
  rarith

lemma DA (c : ℝ) : D T.A p c (T.last p) = 0 := by
  refine IsLocalMin.hasDerivAt_eq_zero ?_ (h.nice.sA.var c)
  refine ((tline _ _ c).eventually (T.hit p).ev).mono fun t e => ?_
  simp only [line0, A, h.root.A]
  exact e.valid.A

lemma DK (c : ℝ) :
    D T.K p c (T.last p) = D T.Z p c (T.last p) - D T.B p c (T.last p) := by
  have n := h.nice
  have d := (n.sK.var c).unique ((((n.sZ.var c).add (n.sA.var c)).sub (n.sB.var c)).congr_of_eventuallyEq
    (((tline ..).eventually (T.hit p).ev).mono fun _ e => e.valid.stride))
  rwa [h.DA,add_zero] at d

lemma dDQ (c : ℝ) : HasDerivAt (D T.Q p c) (-D T.K p c (T.last p)) (T.last p) := by
  have n := h.nice
  have d := (n.sQ.mixed (hasDerivAt_const (T.last p) c)).unique
    ((n.sK.var c).neg.congr_of_eventuallyEq
      (((tline ..).eventually ((T.hit p).ev.and n.sQ.ev)).mono fun _ e =>
        e.2.dx.unique e.1.dq))
  exact (((n.sQ.cd_const c).differentiableAt (by simp)).hasDerivAt).congr_deriv (by simpa using d)

variable {c : ℝ}

lemma DQ_before (hn : D T.Q p 0 (T.last p) ≤ 0) (hc : D T.B p c (T.last p) = 1) :
    ∀ᶠ y in 𝓝[<] (T.last p), D T.Q p c y < 0 := by
  rcases hn.lt_or_eq with hn|hn
  · exact (h.dDQ c).continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds ((h.DQ c).trans_lt hn))
  · simpa only [h.DQ c,hn] using rise_left (h.dDQ c)
      (by rw [h.DK,h.DZ,hc,hn]; norm_num)

omit h in
lemma shift_bound (hd : ∀ᶠ y in 𝓝[<] (T.last p), D T.Q p c y < 0) :
    ∃ M, ∀ᶠ y in 𝓝[<] (T.last p), T.shift p y - c ≤ M * T.Q p y := by
  obtain ⟨u,hu,pre⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ((T.before p).and hd)
  obtain ⟨a,ha,hl⟩ := exists_between (show u < T.last p from hu)
  let F (y : ℝ) := (T.shift p y-c) / T.Q p y
  refine ⟨F a, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hl, T.before p] with y hy fr
  refine (div_le_iff₀ fr.q).mp (show F y ≤ F a from ?_)
  suffices F y - F a ≤ 0*(y - a) by rarith [this]
  refine upper_slope F 0 hy.1.le ?_
  intro z hz
  obtain ⟨g,neg⟩ := pre (a := z) ⟨ha.trans_le hz.1,hz.2.trans_lt hy.2⟩
  have s := g.reach.nice.sQ
  refine ⟨_,(g.reach.ds.sub_const c).div s.dx g.q.ne',
    div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  have sp := g.reach.speed g.pos
  rw [vq,delta,s.shift c _ s.dx] at sp
  rarith [sp,neg]

theorem transverse : 0 < D T.Q p 0 (T.last p) := by
  by_contra! hn
  obtain ⟨c,hc⟩ := h.choose_c
  obtain ⟨M,hM⟩ := shift_bound (h.DQ_before hn hc)
  let coeff (y : ℝ) := Dx T.B p y - Dx T.Z p y/100*T.B p y
  have n := h.nice
  have cb := n.sB.dx.continuousAt
  have cc : ContinuousAt coeff (T.last p) :=
    n.sB.dx_cont.sub ((n.sZ.dx_cont.div_const _).mul cb)
  have cp : 0 < coeff (T.last p) := by simpa [coeff,h.dxZ] using h.dxB
  have bound : ∀ᶠ y in 𝓝[<] (T.last p),
      (2 + D T.Z p c y/100)*T.B p y ≤ D T.B p c y + M*T.Q p y * coeff y := by
    filter_upwards [T.before p, hM, (cc.eventually (lt_mem_nhds cp)).filter_mono nhdsWithin_le_nhds]
      with y f b a
    change 0 < coeff y at a
    have r := f.reach.nice
    have k := f.δB
    unfold g delta at k
    rw [r.sZ.shift c _ r.sZ.dx,r.sB.shift c _ r.sB.dx] at k
    unfold coeff at a ⊢
    rarith [k,b*a]
  have := le_left
    ((continuousAt_const.add ((n.sZ.cd_const c).continuousAt.div_const _)).mul cb)
    ((n.sB.cd_const c).continuousAt.add ((continuousAt_const.mul h.dq.continuousAt).mul cc)) bound
  simp only [Pi.add_apply, Pi.mul_apply] at this
  rw [h.DZ,show T.B p (T.last p) = 1 from h.2,hc,show T.Q p (T.last p) = 0 from h.1] at this
  rarith [this,hn*h.l_pos]

end Critical
end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
