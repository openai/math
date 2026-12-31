module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe.Operators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Probe packet: calculus of shapes

A shape is a family of waves with an exact representation on our
patch as a (standard finite) sum of atoms. We keep two free phase
translations; this is important for extracting improvements of
representation by compatibility.

An atom separates into
* a standard smooth field, supported in our desired region;
* a continuous parameter weight;
* a cosine of the carrier phase, single harmonic;
* a profile of the angular variable, which also takes care of
  small or large constant amplitudes. Either constant in this
  variable or compact with many moments killed.

Almost all the calculus is stable without quantitative jet estimates
on fields: the above structure is preserved (modulo a scalar cost).
We only need to estimate actual jets when reading out waves at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe

set_option genInjectivity false
set_option genSizeOf false
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Filter Set CEFE Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE.Wave
open scoped FastTopo

local notation "X" => V 4

open Years

section Calculus
open scoped RealArith

/-! ## Profiles -/

def Short (r : ℝ) (f : ℝ → ℝ) :=
  0 < r ∧ ∀ t, r - 1 < |t| → f t = 0

def moment (r : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ t in -r..r, t ^ n * f t

structure Profile (B : Budget) (thin : Bool) (b : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  bound (n : ℕ) (t : Hy ℝ) : iteratedDeriv n f t ≲[B] b
  flat : thin = false → Ev (∀ t, f t = f 0)
  compact : thin = true → ∃ r : Hy ℝ, r ≲[B] 1 ∧ Ev (Short r f) ∧
    ∀ n : ℕ, Ev (moment r f n = 0)

namespace Profile

open intervalIntegral

variable {B : Budget} {o : Bool} {a b : Hy ℝ} {f : Hy (ℝ → ℝ)}

lemma val (h : Profile B o b f) (t : Hy ℝ) : f t ≲[B] b := by
  simpa only [iteratedDeriv_zero] using h.bound 0 t

lemma mono (h : Profile B o a f) (c : a ≲[B] b) : Profile B o b f :=
  {h with bound := fun n t => (h.bound n t).trans c}

lemma one : Profile B false 1 (fun _ => 1) := by
  refine ⟨.of_forall contDiff_const, fun n t => ?_,
    fun _ => .of_forall fun _ => rfl, by simp⟩
  simp only [iteratedDeriv_const]; split_ifs <;> ugrow []

lemma mul (h : Profile B o b f) (a : Hy ℝ) :
    Profile B o (a * b) (fun t => a * f t) where
  smooth := filter_all _ => contDiff_const.mul (¡h.smooth)
  bound n t := by simp only [iteratedDeriv_const_mul_field]; ugrow [h.bound n t]
  flat hf := filter_all _ => fun t => congrArg (a * ·) ((¡(h.flat hf)) t)
  compact ht := by
    obtain ⟨r, c, s, m⟩ := h.compact ht
    refine ⟨r, c, ?_, fun n => ?_⟩
    · exact filter_all _ => ⟨(¡s).1, fun t e => by dsimp only; rw [(¡s).2 t e, mul_zero]⟩
    · filter_upwards [m n] with i hm
      simp only [moment, mul_left_comm _ a, integral_const_mul]
      exact (congrArg (a*·) hm).trans (mul_zero _)

lemma reflect (h : Profile B o b f) :
    Profile B o b (fun t => f (-t)) where
  smooth := filter_all _ => (¡h.smooth).comp contDiff_id.neg
  bound n t := by
    simp only [iteratedDeriv_comp_neg, smul_eq_mul]; ugrow [h.bound n (-t)]
  flat hf := filter_all _ => fun t => by rw [neg_zero]; exact (¡(h.flat hf)) _
  compact ht := by
    obtain ⟨r, c, s, m⟩ := h.compact ht
    refine ⟨r, c, ?_, fun n => ?_⟩
    · exact filter_all _ => ⟨(¡s).1, fun t e => (¡s).2 _ (by rwa [abs_neg])⟩
    · filter_upwards [m n] with i hm
      have p := integral_comp_neg (a := -r) (b := r) (fun x => x ^ n * f (-x))
      rw [neg_neg] at p
      rw [moment, ← p]
      have e (x : ℝ) : (-x) ^ n * f (- -x) = (-1) ^ n * (x ^ n * f x) := by
        rw [neg_neg, neg_pow, mul_assoc]
      simp only [e, integral_const_mul]
      exact (congrArg ((-1) ^ n*·) hm).trans (mul_zero _)

private lemma ibp {r : ℝ} {f : ℝ → ℝ} (d : ContDiff ℝ ∞ f) (s : Short r f) (n : ℕ) :
    moment r (deriv f) n = -(n * moment r f (n - 1)) := by
  obtain ⟨df, dd⟩ := contDiff_infty_iff_deriv.mp d
  have b : r - 1 < |r| := lt_of_lt_of_le (by rarith []) (le_abs_self r)
  unfold moment
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_pow n x)
    (fun x _ => (df x).hasDerivAt)
    ((continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..)
    (dd.continuous.intervalIntegrable ..)]
  rw [s.2 r b, s.2 (-r) (by rwa [abs_neg])]
  simp only [mul_zero, sub_zero, zero_sub, mul_assoc, integral_const_mul]

lemma differentiated (h : Profile B o b f) : Profile B o b (deriv f) where
  smooth := filter_all _ => (contDiff_infty_iff_deriv.mp (¡h.smooth)).2
  bound n t := by simpa only [iteratedDeriv_succ'] using h.bound (n + 1) t
  flat hf := by
    filter_upwards [h.flat hf] with _ hh
    rw [funext hh]
    simp
  compact ht := by
    obtain ⟨r, c, s, m⟩ := h.compact ht
    refine ⟨r, c, ?_, fun n => ?_⟩
    · filter_upwards [s] with _ hr
      refine ⟨hr.1, fun t e => ?_⟩
      have g : f =ᶠ[𝓝 t] (fun _ => 0) :=
        (continuous_abs.continuousAt.eventually (lt_mem_nhds e)).mono fun _ => hr.2 _
      rw [g.deriv_eq, deriv_const]
    · filter_upwards [s, h.smooth, m (n - 1)] with _ hr d hm
      rw [ibp d hr, hm, mul_zero, neg_zero]

private def prim (r : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ x in -r..t, f x

private lemma short_prim {r : ℝ} {f : ℝ → ℝ} (d : ContDiff ℝ ∞ f) (s : Short r f)
    (m : moment r f 0 = 0) :
    Short r (prim r f) := by
  simp only [moment, pow_zero, one_mul] at m
  refine ⟨s.1, fun t e => ?_⟩
  rcases lt_abs.mp e with g | g
  · unfold prim
    rw [← integral_add_adjacent_intervals (d.continuous.intervalIntegrable (-r) r)
      (d.continuous.intervalIntegrable ..), m, zero_add]
    have h (x : ℝ) (hx : x ∈ uIcc r t) : f x = 0 :=
      s.2 x (lt_abs.mpr (.inl (lt_of_lt_of_le (lt_min (by rarith []) g) hx.1)))
    rw [integral_congr h]
    simp
  · have h (x : ℝ) (hx : x ∈ uIcc (-r) t) : f x = 0 := by
      have a : x < -(r - 1) := hx.2.trans_lt (max_lt (by rarith []) (by rarith [g]))
      exact s.2 x (lt_abs.mpr (.inr (by rarith [a])))
    rw [prim, integral_congr h]; simp

lemma primitive (h : Profile B true b f) :
    ∃ g : Hy (ℝ → ℝ), Profile B true b g ∧ Ev (deriv g = f) := by
  obtain ⟨r, c, s, m⟩ := h.compact rfl
  let g : Hy (ℝ → ℝ) := prim r f
  have s' : Ev (Short r g) := filter_all _ => short_prim (¡h.smooth) (¡s) (¡(m 0))
  have d : Ev (∀ t, HasDerivAt g (f t) t) :=
    filter_all _ => fun t =>
      ((¡h.smooth).continuous.integral_hasStrictDerivAt (-r) t).hasDerivAt
  have eq : Ev (deriv g = f) := filter_all _ => funext fun t => ((¡d) t).deriv
  have cd : Ev (ContDiff ℝ ∞ g) := by
    filter_upwards [h.smooth, d, eq] with _ hf df e
    rw [contDiff_infty_iff_deriv, e]
    exact ⟨fun t => (df t).differentiableAt, hf⟩
  refine ⟨g, ⟨cd, ?_, by simp, fun _ => ⟨r, c, s', fun n => ?_⟩⟩, eq⟩
  · intro n t
    cases n with
    | succ n =>
      refine Budget.Bound.trans (Budget.Bound.of_ev_eq ?_) (h.bound n t)
      filter_upwards [eq] with _ e using by rw [iteratedDeriv_succ', e]
    | zero =>
      simp only [iteratedDeriv_zero]
      have a : Ev (∃ x, g t = 0 ∨ (|t| < r ∧ g t = f x * (t + r))) := by
        filter_upwards [s', d, cd] with _ hs hd hc
        by_cases ht : |t| < r
        · have lt := (abs_lt.mp ht).1
          obtain ⟨x, -, he⟩ := exists_hasDerivAt_eq_slope g f lt hc.continuous.continuousOn (fun x _ => hd x)
          rw [hs.2 (-r) (by rw [abs_neg, abs_of_pos hs.1]; rarith []), sub_zero] at he
          rw [eq_div_iff (sub_ne_zero.mpr lt.ne'), sub_neg_eq_add] at he
          exact ⟨x, .inr ⟨ht, he.symm⟩⟩
        exact ⟨0, .inl (hs.2 t (by rarith [ht]))⟩
      obtain ⟨x, hx⟩ := ev_exists.mp a
      ugrow [hx, c, h.val x]
  · filter_upwards [cd, eq, s', m (n + 1)] with _ hc he hs hm
    rw [← he, ibp hc hs, Nat.add_sub_cancel, neg_eq_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr n.succ_ne_zero)

lemma zero : Profile B o b (fun _ => 0) where
  smooth := .of_forall contDiff_const
  bound n t := by simp only [iteratedDeriv_const, ite_self]; ugrow []
  flat _ := .of_forall fun _ => rfl
  compact _ := ⟨1, by ugrow [], .of_forall ⟨one_pos, fun _ _ => rfl⟩, fun _ =>
    .of_forall (by simp [moment])⟩

end Profile

/-! ## Shapes -/

structure Loom where
  patch : Set X
  open_patch : IsOpen patch
  /-- Where waves must vanish (generally patch minus a closed gate). -/
  off : Set X
  open_off : IsOpen off
  off_patch : off ⊆ patch
  u : X → ℝ
  z : X → ℝ
  smooth_u {x} : x ∈ patch → Smooth u x
  smooth_z {x} : x ∈ patch → Smooth z x
  B : Budget
  l : Hy ℝ
  r : Hy ℝ
  pos : Ev (0 < l ∧ 0 < r)
  short : l ≲ r ^ 3
  narrow : r ≲ 1

structure Mode where
  m : ℝ
  thin : Bool
  mean : m = 0 → thin = true

def first (o : Bool) : Mode := ⟨1, o, by simp⟩
/-- Mean and second harmonic respectively. -/
def second (p : Bool) : Mode := ⟨if p then 2 else 0, true, fun _ => rfl⟩

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable (P : Loom)

structure Room (q : X → E) : Prop where
  smooth {x} : x ∈ P.patch → Smooth q x
  silent {x} : x ∈ P.off → q x = 0

variable {P}

lemma Room.zero : Room P (fun _ => (0 : E)) :=
  ⟨fun _ => contDiffAt_const, fun _ => rfl⟩

lemma Room.map {q : X → E} (h : Room P q) {T : X → E →L[ℝ] F}
    (ht : ∀ x ∈ P.patch, Smooth T x) :
    Room P (fun x => T x (q x)) := by
  refine ⟨fun hx => (ht _ hx).clm_apply (h.smooth hx), ?_⟩
  intro x hx; rw [h.silent hx, map_zero]

lemma Room.op {q : X → E} (h : Room P q) {D : Op E F}
    (hd : ∀ x ∈ P.patch, D.Good x) : Room P (D.act q) := by
  refine ⟨fun hx => D.smooth (hd _ hx) (h.smooth hx), ?_⟩
  intro x hx
  have a : q =ᶠ[𝓝 x] 0 :=
    (P.open_off.eventually_mem hx).mono fun _ hy => h.silent hy
  rw [D.congr a, D.zero]

variable [Dial]

structure Cue where
  p : Param
  s : ℝ
  t : ℝ

abbrev Sheet (E : Type) := Cue → X → E

variable (P) (m : Mode)

def Agree {A : Type} (y z : Hy (Sheet A)) :=
  Ev (∀ c : Cue, ∀ x ∈ P.patch, y c x = z c x)

def Loom.S [UIdx] (c : Cue) (x : X) := P.u x / P.l + c.s
def Loom.T [UIdx] (c : Cue) (x : X) := P.z x / P.r + c.t

def weight [UIdx] (f : ℝ → ℝ) (g : Param → ℝ) (φ : ℝ) : Sheet ℝ :=
  fun c x => Real.cos (m.m * P.S c x + φ) * f (P.T c x) * g c.p

def atom [UIdx] (f : ℝ → ℝ) (g : Param → ℝ) (φ : ℝ) (q : X → E) : Sheet E :=
  fun c x => weight P m f g φ c x • q x

/-- Shapes are finite (standard) sums of atoms, locally. -/
inductive Shape (b : Hy ℝ) : Hy (Sheet E) → Prop where
  | single {f : Hy (ℝ → ℝ)} {g : Param → ℝ} (φ : ℝ) {q : X → E}
      (hf : Profile P.B m.thin b f) (hg : Continuous g) (hq : Room P q) :
      Shape b (atom P m f g φ q)
  | add {y z : Hy (Sheet E)} : Shape b (@y) → Shape b (@z) → Shape b (y + z)
  | congr {y z : Hy (Sheet E)} : Shape b (@y) → Agree P y z → Shape b (@z)

variable {P m}
variable {a b : Hy ℝ} {y z : Hy (Sheet E)}

lemma Shape.zero : Shape (E:=E) P m b 0 :=
  (Shape.single 0 Profile.zero (continuous_const (y := 1)) Room.zero).congr
    (filter_all _ => fun _ _ _ => smul_zero _)

lemma Shape.mono (h : Shape P m a (@y)) (c : a ≲[P.B] b) : Shape P m b (@y) := by
  induction h with
  | single φ hf hg hq => exact .single φ (hf.mono c) hg hq
  | add _ _ u v => exact u.add v
  | congr _ he u => exact u.congr he

lemma Shape.scale (h : Shape P m b (@y)) (a : Hy ℝ) :
    Shape P m (a * b) (a • y) := by
  induction h with
  | single φ hf hg hq =>
    refine (Shape.single φ (hf.mul a) hg hq).congr (filter_all _ => ?_)
    intro c x _
    simp only [Pi.smul_apply, atom, weight]
    rw [smul_smul, mul_left_comm _ a, mul_assoc]
  | add _ _ u v =>
    exact (u.add v).congr (filter_all _ => fun _ _ _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_add])
  | congr _ he u =>
    exact u.congr (filter_all _ => fun c x hx => congrArg (a • ·) ((¡he) c x hx))

lemma Shape.map (h : Shape P m b (@y)) {T : X → E →L[ℝ] F}
    (ht : ∀ x ∈ P.patch, Smooth T x) :
    Shape P m b (fun c x => T x (y c x)) := by
  induction h with
  | single φ hf hg hq =>
    exact (Shape.single φ hf hg (hq.map ht)).congr
      (filter_all _ => fun _ _ _ => (map_smul ..).symm)
  | add _ _ u v =>
    exact (u.add v).congr (filter_all _ => fun _ _ _ => (map_add ..).symm)
  | congr _ he u =>
    exact u.congr (filter_all _ => fun c x hx => congrArg (T x) ((¡he) c x hx))

lemma Shape.lin (h : Shape P m b y) (T : E →L[ℝ] F) :
    Shape P m b (fun c x => T (y c x)) :=
  h.map (T := fun _ => T) (fun _ _ => contDiffAt_const)

lemma Shape.neg (h : Shape P m b y) : Shape P m b (-y) :=
  h.lin (-(ContinuousLinearMap.id ℝ E))

lemma Shape.sub (h : Shape P m b y) (hz : Shape P m b z) :
    Shape P m b (y - z) := by
  simpa only [sub_eq_add_neg] using h.add hz.neg

lemma Shape.pair (h : Shape P m b y) {z : Hy (Sheet F)} (hz : Shape P m b z) :
    Shape P m b (fun c x => (y c x, z c x)) := by
  have h₁ := h.lin (ContinuousLinearMap.inl ℝ E F)
  have h₂ := hz.lin (ContinuousLinearMap.inr ℝ E F)
  exact (h₁.add h₂).congr
    (filter_all _ => fun _ _ _ => Prod.ext (add_zero _) (zero_add _))

lemma nearby {A : Type} {y z : Sheet A}
    (e : ∀ c, ∀ x ∈ P.patch, y c x = z c x)
    (c : Cue) {x : X} (hx : x ∈ P.patch) : y c =ᶠ[𝓝 x] z c :=
  (P.open_patch.eventually_mem hx).mono fun _ => e c _

section
variable [UIdx] {x : X}

lemma Loom.smooth_S (c : Cue) (hx : x ∈ P.patch) : Smooth (P.S c) x :=
  ((P.smooth_u hx).div_const _).add contDiffAt_const

lemma Loom.smooth_T (c : Cue) (hx : x ∈ P.patch) : Smooth (P.T c) x :=
  ((P.smooth_z hx).div_const _).add contDiffAt_const

lemma smooth_weight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {g : Param → ℝ}
    {φ : ℝ} (c : Cue) (hx : x ∈ P.patch) : Smooth (weight P m f g φ c) x :=
  ((((contDiffAt_const.mul (P.smooth_S c hx)).add contDiffAt_const).cos).mul
    (hf.comp_contDiffAt x (P.smooth_T c hx))).mul contDiffAt_const

end

lemma Shape.room (h : Shape P m b (@y)) : Ev (∀ c, Room P (y c)) := by
  induction h with
  | single φ hf _ hq =>
    filter_upwards [hf.smooth] with _ d
    intro c
    refine ⟨fun hx => (smooth_weight d c hx).smul (hq.smooth hx), ?_⟩
    intro x hx
    rw [atom, hq.silent hx, smul_zero]
  | add _ _ u v =>
    filter_upwards [u, v] with _ hy hz
    intro c
    refine ⟨fun hx => ((hy c).smooth hx).add ((hz c).smooth hx), ?_⟩
    intro x hx
    simp only [Pi.add_apply, (hy c).silent hx, (hz c).silent hx, add_zero]
  | congr _ e u =>
    filter_upwards [e, u] with _ he hy
    intro c
    exact ⟨fun hx => ((hy c).smooth hx).congr_of_eventuallyEq (nearby he c hx).symm,
      fun hx => (he c _ (P.off_patch hx)).symm.trans ((hy c).silent hx)⟩

lemma Shape.smooth (h : Shape P m b y) : Ev (∀ c : Cue, ∀ x ∈ P.patch, Smooth (y c) x) :=
  filter_all _ => fun c _ hx => ((¡h.room) c).smooth hx

/-! ## First derivatives -/

variable (P m)

lemma parts_weight [UIdx] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (g : Param → ℝ)
    (φ : ℝ) (c : Cue) {x : X} (hx : x ∈ P.patch) :
    parts (weight P m f g φ c) x =
      (P.l⁻¹ * weight P m (fun t => m.m * f t) g (φ + Real.pi / 2) c x) • parts P.u x +
      (P.r⁻¹ * weight P m (deriv f) g φ c x) • parts P.z x := by
  have dt := (P.smooth_T c hx).diff
  have df := hf.differentiable (by decide) (P.T c x)
  have ds : DifferentiableAt ℝ (fun y => m.m * P.S c y + φ) x :=
    ((P.smooth_S c hx).diff.const_mul _).add_const _
  funext i
  unfold parts weight
  have h : DifferentiableAt ℝ (fun y => f (P.T c y)) x := df.comp x dt
  rw [pd_fun_mul (ds.cos.fun_mul h) (differentiableAt_const _), pd_const,
    pd_fun_mul ds.cos h, pd_fun_comp Real.differentiableAt_cos ds, pd_fun_comp df dt]
  have aux (a : X → ℝ) (k l : ℝ) :
      pd i (fun y => a y / k + l) x = k⁻¹ * pd i a x := by
    rw [pd_add_const]
    simp only [div_eq_inv_mul, pd_const_mul]
  have der (f : ℝ → ℝ) (x a : ℝ) :
      fderiv ℝ f x a = a * deriv f x := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [pd_add_const, pd_const_mul,
    show pd i (P.T c) x = _ from aux P.z P.r c.t,
    show pd i (P.S c) x = _ from aux P.u P.l c.s,
    der, der, Real.deriv_cos, ← add_assoc _ φ, Real.cos_add_pi_div_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rarith []

/-! ### Fast direction

The selected carrier has a speed and covector; it is the u-carrier
except for means, where it's the z-carrier instead. Derivatives not
falling on this fast carrier have cost at most the toll.

`Spin` records differentiation in the corresponding translation.
-/

def Loom.speed [UIdx] := if m.m = 0 then P.r⁻¹ else P.l⁻¹
def Loom.toll [UIdx] := if m.m = 0 then (1 : ℝ) else P.r⁻¹
def Loom.key := if m.m = 0 then parts P.z else parts P.u

omit [Dial] in
lemma Loom.smooth_key {x : X} (hx : x ∈ P.patch) : Smooth (P.key m) x := by
  unfold Loom.key
  split
  · exact (P.smooth_z hx).parts
  exact (P.smooth_u hx).parts

omit [Dial] in
lemma Loom.fees :
    1 ≲ P.toll m ∧ (P.toll m) ^ 2 ≲ P.speed m * P.r := by
  unfold Loom.speed Loom.toll
  by_cases h : m.m = 0
  · simp only [ite_eq_left h]; ugrow [P.narrow, P.pos]
  · simp only [ite_eq_right h]; ugrow [P.narrow, P.pos, P.short]

def Cue.slide (c : Cue) (v : ℝ) : Cue :=
  if m.m = 0 then {c with t := v} else {c with s := v}

def Spin (y z : Hy (Sheet E)) :=
  Ev (∀ c : Cue, ∀ x ∈ P.patch, ∀ v,
    HasDerivAt (fun t => y (c.slide m t) x) (z (c.slide m v) x) v)

variable {P m}

lemma Spin.add {u v : Hy (Sheet E)} (h : Spin P m y z) (k : Spin P m u v) :
    Spin P m (y + u) (z + v) :=
  filter_all _ => fun c x hx r => ((¡h) c x hx r).add ((¡k) c x hx r)

lemma Spin.congr_left {u : Hy (Sheet E)} (h : Spin P m y z) (k : Agree P y u) :
    Spin P m u z := by
  filter_upwards [h, k] with _ s e
  intro c x hx v
  simp_rw [← fun c => e c x hx]
  exact s c x hx v

lemma Spin.congr_right {u : Hy (Sheet E)} (h : Spin P m y z) (k : Agree P z u) :
    Spin P m y u := by
  filter_upwards [h, k] with _ s e
  intro c x hx v
  rw [← e _ _ hx]
  exact s c x hx v

lemma Cue.hit (c : Cue) (m : Mode) : ∃ v, c.slide m v = c := by
  unfold slide
  by_cases h : m.m = 0
  · exact ⟨c.t, by rw [ite_eq_left h]⟩
  exact ⟨c.s, by rw [ite_eq_right h]⟩

lemma Spin.unique {u : Hy (Sheet E)} (h : Spin P m y z) (k : Spin P m y u) :
    Agree P z u := by
  filter_upwards [h, k] with _ s t
  intro c x hx
  obtain ⟨v, e⟩ := c.hit m
  rw [← e]; exact (s c x hx v).unique (t c x hx v)

lemma Spin.map (h : Spin P m y z) (T : X → E →L[ℝ] F) :
    Spin P m (fun c x => T x (y c x)) (fun c x => T x (z c x)) :=
  filter_all _ => fun c x hx v =>
    (T x).hasFDerivAt.comp_hasDerivAt v ((¡h) c x hx v)

section

variable (P) {f : Hy (ℝ → ℝ)}
  (g : Param → ℝ) (φ : ℝ) (q : X → E)

lemma spin_s (hm : m.m ≠ 0) :
    Spin P m (atom P m f g φ q)
      (atom P m (fun t => m.m * f t) g (φ + Real.pi / 2) q) := by
  refine Ev.of_forall ?_
  intro i c x _ v
  have d : HasDerivAt (fun t => m.m * (P.u x / P.l + t) + φ) m.m v := by
    simpa only [mul_one] using ((((hasDerivAt_id' v).const_add _).const_mul m.m).add_const φ)
  simp only [Cue.slide, ite_eq_right hm, atom, weight, Loom.S, Loom.T]
  rw [← add_assoc _ φ, Real.cos_add_pi_div_two, ← mul_assoc _ m.m]
  exact ((d.cos.mul_const _).mul_const _).smul_const _

lemma spin_t (hm : m.m = 0) (hf : Ev (ContDiff ℝ ∞ f)) :
    Spin P m (atom P m f g φ q)
      (atom P m (deriv f) g φ q) := by
  filter_upwards [hf] with _ h
  intro c x _ v
  have d : HasDerivAt (fun t => f (P.z x / P.r + t)) (deriv f (P.z x / P.r + v)) v := by
    have a := (h.differentiable (by decide) (P.z x / P.r + v)).hasDerivAt
    simpa only [Function.comp_def, mul_one] using
      a.comp v ((hasDerivAt_id' v).const_add _)
  simp only [Cue.slide, ite_eq_left hm, atom, weight, Loom.S, Loom.T]
  exact ((d.const_mul _).mul_const _).smul_const _

end

/-! ### Symbol formula -/

section
variable [FiniteDimensional ℝ E] (D : Op E F)

omit [Dial] in
lemma Op.sym_two (x k k' : X) (a b : ℝ) (v : E) :
    D.sym x (a • k + b • k') v = a • D.sym x k v + b • D.sym x k' v := by
  simp only [Op.sym, map_add, map_smul, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply]

variable [UIdx]

lemma op_atom {x : X} (hx : x ∈ P.patch) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : Mode) (g : Param → ℝ) (φ : ℝ) (c : Cue) {q : X → E} (hq : Smooth q x) :
    D.act (atom P m f g φ q c) x =
      (P.l⁻¹ • D.sym x (parts P.u x)
        (atom P m (fun t => m.m * f t) g (φ + Real.pi / 2) q c x) +
      P.r⁻¹ • D.sym x (parts P.z x)
        (atom P m (deriv f) g φ q c x)) +
      atom P m f g φ (D.act q) c x := by
  unfold atom
  rw [D.weight (smooth_weight hf c hx).diff hq.diff, parts_weight _ _ hf _ _ _ hx,
    D.sym_two]
  simp only [map_smul, smul_smul]

end

section
variable [FiniteDimensional ℝ E] {D : Op E F}

lemma Shape.symbol (h : Shape P m b (@y)) (hd : ∀ x ∈ P.patch, D.Good x) :
    ∃ z : Hy (Sheet E), Shape P m b z ∧ Spin P m y z ∧
      Shape P m (P.toll m * b)
        (fun c x => D.act (y c) x - P.speed m • D.sym x (P.key m x) (z c x)) := by
  induction h with
  | @single f g φ q hf hg hq =>
    have ht := Shape.single φ hf.differentiated hg hq
    have base := (Shape.single φ hf hg (hq.op hd)).mono
      (show b ≲[P.B] P.toll m * b by ugrow [(P.fees m).1])
    by_cases hm : m.m = 0
    · refine ⟨_, ht, spin_t P g φ q hm hf.smooth, base.congr ?_⟩
      filter_upwards [hf.smooth] with _ d
      intro c x hx
      have a : atom P m (fun t => m.m * f t) g (φ + Real.pi / 2) q c x = 0 := by
        simp [atom, weight, hm]
      rw [op_atom _ hx d _ _ _ _ (hq.smooth hx), a, map_zero, smul_zero, zero_add,
        Loom.speed, Loom.key, ite_eq_left hm, ite_eq_left hm, add_sub_cancel_left]
    · have ht' := (ht.map (T := fun x => D.sym x (parts P.z x))
        (fun _ hx => D.smooth_sym (hd _ hx) (P.smooth_z hx).parts)).scale (P.toll m)
      have hs := Shape.single (φ + Real.pi / 2) ((hf.mul m.m).mono (b:=b) (by ugrow [])) hg hq
      refine ⟨_, hs, spin_s P g φ q hm, (ht'.add base).congr ?_⟩
      filter_upwards [hf.smooth] with _ d
      intro c x hx
      rw [op_atom _ hx d _ _ _ _ (hq.smooth hx)]
      simp only [Pi.add_apply, Pi.smul_apply, Loom.speed, Loom.toll, Loom.key, ite_eq_right hm]
      rw [add_assoc (_ • _), add_sub_cancel_left]
  | add hy hz u v =>
    obtain ⟨s, hs, ds, rs⟩ := u
    obtain ⟨t, ht, dt, rt⟩ := v
    refine ⟨_, hs.add ht, ds.add dt, (rs.add rt).congr ?_⟩
    filter_upwards [hy.smooth, hz.smooth] with _ dy dz
    intro c x hx
    simp only [Pi.add_apply, map_add, smul_add,
      D.add (dy c x hx).diff (dz c x hx).diff]
    rw [sub_add_sub_comm]
  | congr _ e u =>
    obtain ⟨s, hs, ds, rs⟩ := u
    refine ⟨s, hs, ds.congr_left e, rs.congr ?_⟩
    filter_upwards [e] with _ he
    intro c x hx
    rw [D.congr (nearby he c hx)]

lemma Shape.principal (h : Shape P m b y) (hd : ∀ x ∈ P.patch, D.Good x)
    (s : Spin P m y z) :
    Shape P m (P.toll m * b)
      (fun c x => D.act (y c) x - P.speed m • D.sym x (P.key m x) (z c x)) := by
  obtain ⟨_, _, s', g⟩ := h.symbol hd
  refine g.congr ?_
  filter_upwards [s'.unique s] with _ e
  intro c x hx
  rw [e c x hx]

lemma Shape.op (h : Shape P m b y) (hd : ∀ x ∈ P.patch, D.Good x) :
    Shape P m (P.speed m * b) (fun c => D.act (y c)) := by
  obtain ⟨_, k, -, g⟩ := h.symbol hd
  have v := (k.map (T:=fun x => D.sym x (P.key m x))
    (fun x hx => D.smooth_sym (hd x hx) (P.smooth_key m hx))).scale (P.speed m)
  exact ((g.mono (by ugrow [P.fees m, P.narrow])).add v).congr
    (filter_all _ => fun _ _ _ => sub_add_cancel ..)

lemma Shape.slow (h : Shape P m b y) (hd : ∀ x ∈ P.patch, D.Good x)
    (k : Agree P (fun c x => D.sym x (P.key m x) (y c x)) 0) :
    Shape P m (P.toll m * b) (fun c => D.act (y c)) := by
  obtain ⟨_, _, s, g⟩ := h.symbol hd
  have z : Spin P m (E:=F) 0 0 := filter_all _ => fun _ _ _ v => hasDerivAt_const v _
  have e := ((s.map _).congr_left k).unique z
  refine g.congr ?_
  filter_upwards [e] with _ he
  intro c x hx
  rw [he c x hx, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_zero]

end

/-! ### Inverting the fast derivative -/

lemma Shape.primitive (h : Shape P m b (@y)) :
    ∃ z : Hy (Sheet E), Shape P m b z ∧ Spin P m z y := by
  induction h with
  | @single f g φ q hf hg hq =>
    by_cases hm : m.m = 0
    · have thin := m.mean hm
      rw [thin] at hf
      obtain ⟨f', hf', d⟩ := hf.primitive
      rw [← thin] at hf'
      refine ⟨_, .single φ hf' hg hq,
        (spin_t P g φ q hm hf'.smooth).congr_right ?_⟩
      filter_upwards [d] with _ e
      intro c x _; rw [e]
    · have hf' := (hf.mul m.m⁻¹).mono (b:=b) (by ugrow [])
      refine ⟨_, .single (φ - Real.pi / 2) hf' hg hq,
        (spin_s P g (φ - Real.pi / 2) q hm).congr_right ?_⟩
      exact filter_all _ => fun _ _ _ => by simp only [mul_inv_cancel_left₀ hm, sub_add_cancel]
  | add _ _ u v =>
    obtain ⟨_, hu, su⟩ := u
    obtain ⟨_, hv, sv⟩ := v
    exact ⟨_, hu.add hv, su.add sv⟩
  | congr _ e u =>
    obtain ⟨_, h, s⟩ := u
    exact ⟨_, h, s.congr_right e⟩

private lemma Shape.vanish (h : Shape P m b (@y)) (hm : m.m = 0) :
    Ev (∀ c : Cue, ∀ x ∈ P.patch, ∀ᶠ v in atTop, y (c.slide m v) x = 0) := by
  induction h with
  | single φ hf _ _ =>
    obtain ⟨r, -, s, -⟩ := hf.compact (m.mean hm)
    filter_upwards [s] with _ hs
    intro c x _
    filter_upwards [eventually_ge_atTop (r - P.z x / P.r)] with v hv
    rw [atom, weight, hs.2, mul_zero, zero_mul, zero_smul]
    apply lt_abs.mpr
    left
    simp only [Loom.T, Cue.slide, ite_eq_left hm]
    rarith [hv]
  | add _ _ u v =>
    filter_upwards [u, v] with _ hu hv
    intro c x hx
    filter_upwards [hu c x hx, hv c x hx] with _ e f
    simp only [Pi.add_apply, e, f, add_zero]
  | congr _ g u =>
    filter_upwards [g, u] with _ e hu
    intro c x hx
    exact (hu c x hx).mono fun _ h => (e _ x hx).symm.trans h

private lemma Shape.anti (h : Shape P m b (@y)) (hm : m.m ≠ 0) :
    Ev (∀ c : Cue, ∀ x ∈ P.patch, y (c.slide m (Real.pi / m.m)) x = -y (c.slide m 0) x) := by
  induction h with
  | single φ _ _ _ =>
    refine Ev.of_forall ?_
    intro i c x _
    simp only [atom, weight, Loom.S, Loom.T, Cue.slide, ite_eq_right hm, add_zero]
    rw [mul_add, mul_div_cancel₀ _ hm, add_right_comm _ Real.pi,
      Real.cos_add_pi, neg_mul, neg_mul, neg_smul]
  | add _ _ u v =>
    filter_upwards [u, v] with _ hu hv
    intro c x hx
    simp only [Pi.add_apply, hu c x hx, hv c x hx, neg_add]
  | congr _ g u =>
    filter_upwards [g, u] with _ e hu
    intro c x hx
    rw [← e _ x hx, ← e _ x hx, hu c x hx]

/-- If the spin has an improved cost, so does the original.
This is where the free translations are exploited: take primitive
at the improved cost, then use uniqueness as a function of the
translation (all shape constraints hold simultaneously through all
translations). -/
lemma Shape.reprice (h : Shape P m a y) (s : Spin P m y z) (k : Shape P m b z) :
    Shape P m b y := by
  obtain ⟨u, g, t⟩ := k.primitive
  refine g.congr ?_
  have diff : Ev (∀ c : Cue, ∀ x ∈ P.patch, ∀ v, u c x - y c x =
      u (c.slide m v) x - y (c.slide m v) x) := by
    filter_upwards [s, t] with _ hy hu
    intro c x hx v
    have d (r : ℝ) := (hu c x hx r).sub (hy c x hx r)
    obtain ⟨r, e⟩ := c.hit m
    conv_lhs => rw [← e]
    exact is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
      (fun r => (d r).deriv.trans (sub_self _)) r v
  by_cases hm : m.m = 0
  · filter_upwards [diff, h.vanish hm, g.vanish hm] with _ d hy hu
    intro c x hx
    obtain ⟨v, vy, vu⟩ := ((hy c x hx).and (hu c x hx)).exists
    rw [← sub_eq_zero, d c x hx v, vy, vu, sub_self]
  filter_upwards [diff, h.anti hm, g.anti hm] with _ d hy hu
  intro c x hx
  have e := d c x hx (Real.pi / m.m)
  rw [hu c x hx, hy c x hx, ← neg_sub', ← d c x hx] at e
  rw [← add_eq_zero_iff_eq_neg, ← two_smul ℝ] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))

/-! ### Mixing

For a product of two linear carriers the mean and second harmonic
can be selected just by using a phase shift. Because exactly one factor
is thin, **both** outputs are again shapes.
-/

def quarter (c : Cue) : Cue := {c with s := c.s + Real.pi / 2}

def polarity (p : Bool) : ℝ := if p then -1 else 1

def mix (p : Bool) (y : Sheet E) : Sheet E :=
  fun c x => (2 : ℝ)⁻¹ • (y c x + polarity p • y (quarter c) x)

lemma mix_sum (y : Sheet E) : mix false y + mix true y = y := by
  funext c x
  rw [Pi.add_apply, Pi.add_apply, mix, mix, ← smul_add, add_add_add_comm,
    show polarity true = -1 from rfl, show polarity false = 1 from rfl,
    neg_one_smul, one_smul, add_neg_cancel, add_zero, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma mix_add (p : Bool) (y z : Sheet E) :
    mix p (y + z) = mix p y + mix p z := by
  funext c x
  unfold mix
  simp only [Pi.add_apply]
  rw [←smul_add, smul_add (polarity p), add_add_add_comm]

lemma mix_op (D : Op E F) (p : Bool) (y : Sheet E) (c : Cue) (x : X)
    (hy : ∀ c, Smooth (y c) x) :
    D.act (mix p y c) x = mix p (fun c => D.act (y c)) c x := by
  rw [show mix p y c = (2 : ℝ)⁻¹ • (y c + polarity p • y (quarter c)) from rfl,
    D.smul, D.add (hy _).diff ((hy _).diff.const_smul _), D.smul]
  rfl

open Real in
omit [Dial] in
private lemma carrier (p : Bool) (s φ ψ : ℝ) :
    cos (s + φ) * cos (s + ψ) +
      polarity p * (cos (s + π / 2 + φ) * cos (s + π / 2 + ψ)) =
    cos ((second p).m * s + (φ - polarity p * ψ)) := by
  rw [add_right_comm s _ φ, add_right_comm s _ ψ,
    cos_add_pi_div_two, cos_add_pi_div_two]
  cases p
  · rw [show (second false).m * s + (φ - polarity false * ψ) = (s + φ) - (s + ψ) by
      change 0 * s + (φ - 1 * ψ) = _; rarith [], cos_sub]
    simp [polarity]
  · rw [show (second true).m * s + (φ - polarity true * ψ) = (s + φ) + (s + ψ) by
      change 2 * s + (φ - -1 * ψ) = _; rarith [], cos_add (s + φ)]
    simp [polarity, sub_eq_add_neg]

lemma Shape.product (B : E →L[ℝ] F →L[ℝ] G)
    (hy : Shape P (first false) a (@y))
    {z : Hy (Sheet F)} (hz : Shape P (first true) b (@z))
    (p : Bool) :
    Shape P (second p) (a * b) (mix p (fun c x => B (y c x) (z c x))) := by
  induction hy with
  | add _ _ u v =>
    refine (u.add v).congr (filter_all _ => ?_)
    intro c x _
    simp only [← mix_add]
    simp only [mix, Pi.add_apply, map_add, add_apply]
  | congr _ e u =>
    refine u.congr ?_
    filter_upwards [e] with _ he
    intro c x hx
    simp only [mix, fun c => he c x hx]
  | @single f g φ q hf hg hq =>
    induction hz with
    | add _ _ u v =>
      refine (u.add v).congr (filter_all _ => ?_)
      intro c x _
      simp only [← mix_add]
      simp only [mix, Pi.add_apply, map_add]
    | congr _ e u =>
      refine u.congr ?_
      filter_upwards [e] with _ he
      intro c x hx
      simp only [mix, fun c => he c x hx]
    | @single f' g' ψ q' hf' hg' hq' =>
      have Q : Room P (fun x => B (q x) (q' x)) :=
        ⟨fun hx => (B.contDiff.comp_contDiffAt _ (hq.smooth hx)).clm_apply (hq'.smooth hx),
          by intro x hx; rw [hq'.silent hx, map_zero]⟩
      refine (Shape.single (m:=second p) (φ - polarity p * ψ)
        ((hf'.mul (f 0)).mono (by ugrow [hf.val 0]))
        (continuous_const (y := (2 : ℝ)⁻¹) |>.mul (hg.mul hg')) Q).congr ?_
      filter_upwards [hf.flat rfl] with _ he
      intro c x _
      simp only [atom, weight, mix, map_smul, smul_apply, smul_smul, ← add_smul,
        show P.T (quarter c) x = P.T c x from rfl,
        show (quarter c).p = c.p from rfl,
        show P.S (quarter c) x = P.S c x + Real.pi / 2 from (add_assoc ..).symm,
        show ∀ o, (first o).m = 1 from fun _ => rfl,
        one_mul, Pi.mul_apply, he (P.T c x), ← carrier]
      congr 1
      rarith []

end Calculus

/-! ## WKB engine

The background input is packageable independently from the
oscillating structures. It asks for carriers on a shape patch,
one null, one spacelike, both constant along the ray of the
first. Also a solver for transport there.
-/

structure Engine (P : Loom) where
  w : X → Raw
  t : X → ℝ
  n : X → V 3
  R : X → X
  smooth_w (x) : x ∈ P.patch → Smooth w x
  smooth_t (x) : x ∈ P.patch → Smooth t x
  smooth_n (x) : x ∈ P.patch → Smooth n x
  field_eq {x} : x ∈ P.patch → mismatch 0 w x = 0
  null {x} : x ∈ P.patch → Null (w x) (parts P.u x) (t x) (n x)
  ray_eq {x} : x ∈ P.patch → ray (w x).cof (t x) (n x) = R x
  nz {x} : x ∈ P.patch → parts P.z x ≠ 0
  spacelike {x} : x ∈ P.patch → quad (w x).cof (parts P.z x) ≠ 0
  along_u {x} : x ∈ P.patch → fderiv ℝ P.u x (R x) = 0
  along_z {x} : x ∈ P.patch → fderiv ℝ P.z x (R x) = 0
  solve (A : X → (Pol →L[ℝ] Pol)) {r : X → Pol} :
    (∀ x ∈ P.patch, Smooth A x) → Room P r →
    ∃ v, Room P v ∧ ∀ x ∈ P.patch, fderiv ℝ v x (R x) - A x (v x) = r x

namespace Engine

variable {P : Loom} (W : Engine P)

def pol (x : X) := polarization (W.w x) (W.t x) (W.n x)

def readout (x : X) := block (W.w x) (W.n x)

def matrix := potential W.w W.t W.n

def adv (v : X → Pol) (x : X) := fderiv ℝ v x (W.R x) - W.matrix x (v x)

def incoming (m : Mode) (x : X) := sigma (W.w x) (P.key m x)

def obs (m : Mode) := if m.m = 0 then 0 else W.readout

def out (m : Mode) (x : X) := outgoing (W.w x) (P.key m x) (W.obs m x)

def pre (m : Mode) (x : X) := Homotopy.pre (W.incoming m x) (W.out m x)

def post (m : Mode) (x : X) := Homotopy.post (W.incoming m x) (W.out m x)

lemma pol_reg (x : X) (hx : x ∈ P.patch) : Smooth W.pol x :=
  smooth_polarization (W.smooth_w _ hx) (W.smooth_t _ hx) (W.smooth_n _ hx)

lemma C_reg (x : X) (hx : x ∈ P.patch) : (C W.w).Good x :=
  good_C (W.smooth_w _ hx)

lemma L_reg (x : X) (hx : x ∈ P.patch) : (L W.w).Good x :=
  good_L (W.smooth_w _ hx)

lemma roll_reg (x : X) (hx : x ∈ P.patch) : (roll W.w).Good x :=
  good_roll (W.smooth_w _ hx)

lemma plow_reg (x : X) (hx : x ∈ P.patch) : (plow W.w).Good x :=
  good_plow (W.smooth_w _ hx)

variable {x : X} {m : Mode}

lemma adv_add {u v : X → Pol} (hu : Smooth u x) (hv : Smooth v x) :
    W.adv (u + v) x = W.adv u x + W.adv v x := by
  rw [adv, adv, adv, fderiv_add hu.diff hv.diff, add_apply, Pi.add_apply, map_add, add_sub_add_comm]

lemma adv_zero : W.adv 0 x = 0 := by simp [adv]

lemma adv_congr {u v : X → Pol} (e : u =ᶠ[𝓝 x] v) : W.adv u x = W.adv v x := by
  rw [adv, adv, e.fderiv_eq, e.eq_of_nhds]

section
variable [Dial] [UIdx]

lemma adv_atom (hx : x ∈ P.patch) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : Mode) (g : Param → ℝ) (φ : ℝ) (c : Cue) {q : X → Pol} (hq : Smooth q x) :
    W.adv (atom P m f g φ q c) x =
      atom P m f g φ (W.adv q) c x := by
  let stroke : X →L[ℝ] ℝ :=
    lin (fun k => ∑ i, W.R x i • k i) (by
      constructor
      · intros; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      · intro a k; simp only [Pi.smul_apply, Finset.mul_sum, smul_eq_mul, mul_left_comm a])
  have e (f : X → ℝ) : fderiv ℝ f x (W.R x) = stroke (parts f x) :=
    fderiv_apply_eq_sum_pd _ _ _
  have d := (smooth_weight (m:=m) (g:=g) (φ:=φ) hf c hx).diff
  have a : fderiv ℝ (weight P m f g φ c) x (W.R x) = 0 := by
    rw [e, parts_weight P m hf g φ c hx, map_add, map_smul, map_smul, ← e, ← e,
      W.along_u hx, W.along_z hx, smul_zero, smul_zero, add_zero]
  unfold atom adv
  rw [fderiv_fun_smul d hq.diff]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, a, zero_smul,
    add_zero, map_smul, smul_sub]

end

lemma kernel [LiftAPI] (hm : m.m ≠ 0) (hx : x ∈ P.patch) (v : Pol) :
    W.incoming m x (W.pol x v) = 0 := by
  rw [incoming, Loom.key, ite_eq_right hm]
  exact (W.null hx).kernel _

section Read
variable [KineticAPI]

lemma readout_reg (x : X) (hx : x ∈ P.patch) : Smooth W.readout x :=
  smooth_block (W.smooth_w _ hx) (W.null hx).det (W.smooth_n _ hx)

lemma matrix_reg (x : X) (hx : x ∈ P.patch) : Smooth W.matrix x :=
  smooth_potential (W.smooth_w _ hx) (W.smooth_t _ hx) (W.smooth_n _ hx) (W.null hx).det

lemma obs_reg (x : X) (hx : x ∈ P.patch) : Smooth (W.obs m) x := by
  unfold obs; split
  · exact contDiffAt_const
  exact W.readout_reg x hx

lemma exact (hx : x ∈ P.patch) : ExactPair (W.incoming m x) (W.out m x) := by
  unfold incoming out Loom.key obs
  split
  · exact exact_spacelike (W.null hx).det (W.nz hx) (W.spacelike hx)
  · exact (W.null hx).exact

lemma homotopy_reg (hx : x ∈ P.patch) :
    Smooth (W.pre m) x ∧ Smooth (W.post m) x := by
  have a : Smooth (W.incoming m) x :=
    smooth_sigma (W.smooth_w _ hx) (P.smooth_key m hx)
  have b : Smooth (W.out m) x :=
    smooth_outgoing (W.smooth_w _ hx) (P.smooth_key m hx) (W.obs_reg x hx)
  exact Homotopy.smooth a b (W.exact hx)

lemma homotopy (hx : x ∈ P.patch) (r : Errors) :
    r - (plow W.w).sym x (P.key m x) (W.pre m x r) = W.post m x (W.out m x r) := by
  rw [plow_sym]
  exact Homotopy.contract (W.exact hx) r

lemma read_adv (hx : x ∈ P.patch) {v : X → Pol} (hv : Smooth v x) :
    W.readout x ((plow W.w).act (fun x => W.pol x (v x)) x) =
      -tt (W.n x) (W.adv v x) := by
  unfold adv readout pol matrix
  rw [transport (W.smooth_w _ hx) (W.smooth_t _ hx) (W.smooth_n _ hx)
    (W.null hx).det (W.null hx).unit hv, W.ray_eq hx,
    (linear_tt _).map_sub, tt_potential (W.null hx).unit, neg_sub', sub_neg_eq_add]

variable [Dial] {a b : Hy ℝ}

lemma solve_adv {r : Hy (Sheet Pol)} (h : Shape P m b (@r)) :
    ∃ v : Hy (Sheet Pol), Shape P m b v ∧ Agree P (fun c => W.adv (v c)) r := by
  induction h with
  | single φ hf hg hq =>
    obtain ⟨q', h', e⟩ := W.solve W.matrix W.matrix_reg hq
    refine ⟨_, Shape.single φ hf hg h', ?_⟩
    filter_upwards [hf.smooth] with _ d
    intro c x hx
    rw [W.adv_atom hx d _ _ _ _ (h'.smooth hx)]
    unfold atom adv; rw [e x hx]
  | add _ _ u v =>
    obtain ⟨_, h, e⟩ := u
    obtain ⟨_, g, d⟩ := v
    refine ⟨_, h.add g, ?_⟩
    filter_upwards [h.smooth, g.smooth, e, d] with _ hu hv c d
    intro i x hx
    simp only [Pi.add_apply, W.adv_add (hu i x hx) (hv i x hx), c i x hx, d i x hx]
  | congr _ k u =>
    obtain ⟨v, h, e⟩ := u
    exact ⟨v, h, filter_all _ => fun i x hx => ((¡e) i x hx).trans ((¡k) i x hx)⟩

end Read

/-! ## Iteration

Treat residuals of the raw equations, allowing a small compatibility
defect. Corrections are added to the raw fields, thus adding a ripple
to the residual. A correction preserves the compatibility defect.
-/

variable [Dial]

def image (y : Sheet Raw) : Sheet Errors := fun c => (L W.w).act (y c)

def defect (r : Sheet Errors) : Sheet Checks := fun c => (C W.w).act (r c)

/-- Passing from cost b to a in residual r, with correction paid at c. -/
def Repair (m : Mode) (r : Hy (Sheet Errors)) (c a : Hy ℝ) :=
  ∃ y : Hy (Sheet Raw), Shape P m c y ∧ Shape P m a (r + W.image y)

def Clear (m : Mode) (r : Hy (Sheet Errors)) :=
  Ev (∀ c, ∀ x ∈ P.patch, W.obs m x (r c x) = 0)

variable {r : Hy (Sheet Errors)} {y : Hy (Sheet Raw)} {a b c : Hy ℝ}

lemma defect_price [DivAPI] (hr : Shape P m b r)
    (hd : Shape P m a (W.defect r)) (hy : Shape P m c y) :
    Shape P m a (W.defect (r + W.image y)) := by
  refine hd.congr ?_
  filter_upwards [hr.smooth, hy.smooth] with _ dr dy
  intro i x hx
  unfold defect image
  rw [Pi.add_apply, L_act, Op.add _ (dr i x hx).diff
    (smooth_ripple (W.smooth_w _ hx) (dy i x hx)).diff,
    compatibility (W.smooth_w _ hx) (dy i x hx), W.field_eq hx, map_zero, add_zero]

lemma combine (hy : Shape P m c y) (h : W.Repair m (r + W.image y) b a)
    (hb : b ≲[P.B] c) : W.Repair m r c a := by
  obtain ⟨z, hz, f⟩ := h
  refine ⟨_, hy.add (hz.mono hb), f.congr ?_⟩
  filter_upwards [hy.smooth, hz.smooth] with _ dy dz
  intro i x hx
  simp only [image, Pi.add_apply, Op.add _ (dy i x hx).diff (dz i x hx).diff, add_assoc]

/-- The differential compatibility principal test (on residuals
rather than on their spin) enjoys an improved cost. -/
lemma differential (hr : Shape P m b r) (hd : Shape P m a (W.defect r))
    (h : P.toll m * b ≲[P.B] P.speed m * a) :
    Shape P m a (fun i x => (C W.w).sym x (P.key m x) (r i x)) := by
  let T := fun x => (C W.w).sym x (P.key m x)
  have ht : ∀ x ∈ P.patch, Smooth T x :=
    fun x hx => Op.smooth_sym _ (W.C_reg x hx) (P.smooth_key m hx)
  obtain ⟨v, -, s, e⟩ := hr.symbol W.C_reg
  have f := P.fees m
  refine (hr.map ht).reprice (s.map T) ?_
  have d := hd.mono (show a ≲[P.B] P.speed m * a by ugrow [f, P.narrow])
  have k := (d.sub (e.mono h)).scale (P.speed m)⁻¹
  refine (k.mono (b:=a) (by ugrow [])).congr ?_
  have nz : Ev (P.speed m ≠ 0) := by ugrow [f]
  filter_upwards [nz] with _ n
  intro i x hx
  simp only [Pi.smul_apply, Pi.sub_apply, defect, sub_sub_cancel, inv_smul_smul₀ n, T]

lemma out_price (hr : Shape P m b r) (hd : Shape P m a (W.defect r))
    (h : P.toll m * b ≲[P.B] P.speed m * a) (hc : W.Clear m r) :
    Shape P m a (fun i x => W.out m x (r i x)) := by
  have t := (W.differential hr hd h).lin (ContinuousLinearMap.fst ℝ High LorAlg)
  have l := (hd.lin (ContinuousLinearMap.snd ℝ High LorAlg)).neg
  refine ((t.pair l).pair (Shape.zero (E:=Pol))).congr ?_
  filter_upwards [hc] with _ clear
  intro i x hx
  rw [out, outgoing, ContinuousLinearMap.prod_apply, tests_split, clear i x hx,
    test_low (w:=W.w) (r i)]
  rfl

/-- Adding the ripple of a rolled potential. -/
lemma ripple_roll {x : X} (hx : x ∈ P.patch) (v : Sheet Split) (i : Cue)
    (hv : Smooth (v i) x) :
    W.image (fun i => (roll W.w).act (v i)) i x =
      (plow W.w).act (v i) x :=
  L_roll (W.smooth_w x hx) hv

variable [KineticAPI]

/-- Principal adjustment on a clear residual.

If its cost is b, defect cost a and
`toll * b ≲ speed * a`, reduce the cost to a at the expense of a
correction costing b. Indeed `out_price` and the homotopy give us
the principal preimage up to cost a, then we can upgrade this
algebraic correction to a PDE correction. We take a primitive in
the fast direction, divide by the speed, and roll. -/
lemma adjust (hr : Shape P m b r) (hd : Shape P m a (W.defect r))
    (h : P.toll m * b ≲[P.B] P.speed m * a) (hc : W.Clear m r) :
    W.Repair m r b a := by
  -- Cost a modulo principal symbol range.
  have out := W.out_price hr hd h hc
  have small := out.map (T:=W.post m) (fun _ hx => (W.homotopy_reg hx).2)
  -- Primitive; cash the symbol for an actual correction.
  obtain ⟨v, hv, s⟩ := (hr.map (T:=W.pre m) (fun _ hx => (W.homotopy_reg hx).1)).primitive
  have k := (hv.principal W.plow_reg s).scale (P.speed m)⁻¹
  have hy := (hv.op W.roll_reg).scale (-(P.speed m)⁻¹)
  refine ⟨_, hy.mono (by ugrow []), (small.sub (k.mono (by ugrow [h]))).congr ?_⟩
  have nz : Ev (P.speed m ≠ 0) := by ugrow [P.fees m]
  filter_upwards [nz, hv.smooth] with _ n dv
  intro i x hx
  simp only [image, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [Op.smul, L_roll (W.smooth_w x hx) (dv i x hx),
    smul_sub, inv_smul_smul₀ n, ← W.homotopy hx (r i x), sub_sub_sub_cancel_right,
    neg_smul]
  rfl

variable [LiftAPI]

/-- For nonzero primary-frequency modes, null transport payment.
Unlike `adjust` this admits a freely added transport solution as well. -/
lemma pay (hm : m.m ≠ 0) (hr : Shape P m b r)
    {v : Hy (Sheet Pol)} (hv : Shape P m b v)
    (h : Agree P (fun i => W.adv (v i)) (fun i x => W.readout x (r i x))) :
    let u : Hy (Sheet Split) := fun i x => W.pol x (v i x)
    let y : Hy (Sheet Raw) := fun i => (roll W.w).act (u i)
    Shape P m (P.speed m * b) y ∧
    Shape P m (P.toll m * b) (r + W.image y) ∧ W.Clear m (r + W.image y) := by
  intro u y
  have hu : Shape P m b u := hv.map W.pol_reg
  refine ⟨hu.op W.roll_reg, (hr.mono (by ugrow [(P.fees m).1])).add ?_, ?_⟩
  · have k : Agree P (fun i x => (plow W.w).sym x (P.key m x) (u i x)) 0 :=
      filter_all _ => fun i x hx => by
        dsimp only
        rw [plow_sym]
        exact W.kernel hm hx (v i x)
    exact (hu.slow W.plow_reg k).congr
      (filter_all _ => fun i x hx => (W.ripple_roll hx u i ((¡hu.smooth) i x hx)).symm)
  · filter_upwards [hu.smooth, hv.smooth, h] with _ du dv e
    intro i x hx
    rw [obs, ite_eq_right hm, Pi.add_apply, Pi.add_apply, map_add]
    dsimp only [y]
    rw [W.ripple_roll hx u i (du i x hx)]
    dsimp only [u]
    rw [W.read_adv hx (dv i x hx), e i x hx, readout, tt_block _ (W.null hx).unit, add_neg_cancel]

variable [DivAPI]

-- For performance when composing iterations

attribute [local irreducible] image defect
lemma step (hr : Shape P m b r) (hd : Shape P m (P.r * b) (W.defect r)) :
    W.Repair m r (P.speed m * b) (P.r * b) := by
  have f := P.fees m
  by_cases hm : m.m = 0
  · have hc : W.Clear m r :=
      filter_all _ => fun i x _ => by rw [obs, ite_eq_left hm]; rfl
    obtain ⟨y, hy, h⟩ := W.adjust hr hd (by ugrow [f]) hc
    exact ⟨y, hy.mono (by ugrow [f, P.narrow]), h⟩
  · obtain ⟨v, hv, e⟩ := W.solve_adv (hr.map W.readout_reg)
    obtain ⟨hy, h, hc⟩ := W.pay hm hr hv e
    exact W.combine hy (W.adjust h (W.defect_price hr hd hy) (by ugrow [f]) hc)
      (by ugrow [f, P.narrow])

lemma iterate (hr : Shape P m b r) (n : ℕ)
    (hd : Shape P m (P.r ^ n * b) (W.defect r)) :
    W.Repair m r (P.speed m * b) (P.r ^ n * b) := by
  induction n generalizing r b with
  | zero =>
    simp only [pow_zero, one_mul]
    exact ⟨0, Shape.zero, hr.congr
      (filter_all _ => fun _ _ _ => by simp only [image, Pi.add_apply, Pi.zero_apply, Op.zero, add_zero])⟩
  | succ n ih =>
    simp only [pow_succ, mul_assoc] at hd ⊢
    obtain ⟨y, hy, h⟩ := W.step hr (hd.mono
      (by ugrow [show P.r ^ n ≲ 1 by simpa only [one_pow] using P.narrow.pow n]))
    exact W.combine hy (ih h (W.defect_price hr hd hy)) (by ugrow [P.narrow])

/-- Launch completion: once the null obstruction is clear, go straight
to symbol inversion and then continue the iteration. -/
private lemma finish (hr : Shape P m b r) (hc : W.Clear m r)
    (hd : ∀ a : Hy ℝ, Shape P m a (W.defect r)) (hb : b ≲[P.B] 1) (n : ℕ) :
    W.Repair m r (P.toll m * b) (P.r ^ n) := by
  let a : Hy ℝ := (P.toll m * b) / P.speed m
  have f := P.fees m
  have eq : P.speed m * a ≐ P.toll m * b := by unfold a; ugrow [f]
  obtain ⟨y, hy, h⟩ := W.adjust hr (hd a) (by ugrow [eq]) hc
  have k := W.iterate h n (W.defect_price hr (hd _) hy)
  obtain ⟨z, hz, e⟩ := W.combine (hy.mono (b:=P.toll m * b) (by ugrow [f])) k (by ugrow [eq])
  exact ⟨z, hz, e.mono (by ugrow [hb, f, eq, P.narrow])⟩

omit [DivAPI] [LiftAPI] [KineticAPI] in
lemma defect_zero : Shape P m a (W.defect 0) :=
  Shape.zero.congr
    (filter_all _ => fun _ _ _ => by simp [defect, Op.zero])

/-- A homogeneous transport solution of initial cost l in a first
harmonic mode gives a raw wave with its leading shape specified.
The remainder costs l / r². -/
lemma start {o : Bool} {v j : Hy (Sheet Pol)}
    (hv : Shape P (first o) P.l v)
    (e : Agree P (fun i => W.adv (v i)) 0)
    (s : Spin P (first o) v (P.l • j)) (n : ℕ) :
    ∃ y : Hy (Sheet Raw), Shape P (first o) 1 y ∧
      Shape P (first o) (P.l / P.r ^ 2)
        (y - fun i x =>
          (roll W.w).sym x (parts P.u x) (W.pol x (j i x))) ∧
      Shape P (first o) (P.r ^ n) (W.image y) := by
  let m := first o
  have hm : m.m ≠ 0 := one_ne_zero
  let u : Hy (Sheet Split) := fun i x => W.pol x (v i x)
  let y : Hy (Sheet Raw) := fun i => (roll W.w).act (u i)
  have eq : Agree P (fun i => W.adv (v i)) (fun _ x => W.readout x 0) :=
    filter_all _ => fun i x hx => ((¡e) i x hx).trans (map_zero _).symm
  have pay : Shape P m (P.l⁻¹ * P.l) y ∧
      Shape P m (P.r⁻¹ * P.l) (0 + W.image y) ∧ W.Clear m (0 + W.image y) := by
    have p := W.pay hm Shape.zero hv eq
    simpa only [Loom.speed, Loom.toll, ite_eq_right hm] using p
  obtain ⟨hy, h, c⟩ := pay
  have d := fun a => W.defect_price (b:=1) Shape.zero (W.defect_zero (a:=a)) hy
  obtain ⟨z, hz, g⟩ := W.finish h c d (by ugrow [P.narrow, P.short]) n
  simp only [Loom.toll, ite_eq_right hm] at hz
  simp only [zero_add] at g
  refine ⟨y + z, (hy.mono (by ugrow [])).add (hz.mono (by ugrow [P.narrow, P.short])), ?_, ?_⟩
  · have hu : Shape P m P.l u := hv.map W.pol_reg
    have p := hu.principal W.roll_reg (s.map W.pol)
    simp only [Loom.toll, Loom.speed, Loom.key, ite_eq_right hm] at p
    refine ((p.mono (by ugrow [P.narrow])).add (hz.mono (by ugrow []))).congr ?_
    filter_upwards [P.pos] with _ hl
    intro i x hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_smul, inv_smul_smul₀ hl.1.ne']
    exact sub_add_eq_add_sub ..
  · refine g.congr ?_
    filter_upwards [hy.smooth, hz.smooth] with _ dy dz
    intro i x hx
    simp only [image, Pi.add_apply, Op.add _ (dy i x hx).diff (dz i x hx).diff]

def force (p : Bool) (y z : Sheet Raw) := mix p fun i x => duet (y i x) (z i x)

/-- Mixed term correction, separately for each of mean
and second harmonic. -/
lemma cross {z : Hy (Sheet Raw)}
    (hy : Shape P (first false) 1 y) (hz : Shape P (first true) 1 z) (n : ℕ)
    (ry : Shape P (first false) (P.r ^ n) (W.image y))
    (rz : Shape P (first true) (P.r ^ n) (W.image z)) (p : Bool) :
    W.Repair (second p) (force p y z) P.l⁻¹ (P.r ^ n) := by
  have h := Shape.product duet hy hz p
  simp only [mul_one] at h
  have d : Shape P (second p) (P.r ^ n * 1) (W.defect (force p y z)) := by
    have a := Shape.product compat.flip ry hz p
    have b := Shape.product compat hy rz p
    refine (a.add (b.mono (by ugrow []))).congr ?_
    filter_upwards [hy.smooth, hz.smooth] with _ dy dz
    intro i x hx
    have dd (j) : Smooth (fun t => duet (y j t) (z j t)) x :=
      (duet.contDiff.comp_contDiffAt x (dy j x hx)).clm_apply (dz j x hx)
    have e (j) := compatibility_duet (W.smooth_w x hx) (dy j x hx) (dz j x hx)
    rw [defect, force, mix_op _ _ _ _ _ dd]
    simp only [← mix_add]
    simp only [mix, e, image, L_act, Pi.add_apply, ContinuousLinearMap.flip_apply]
  obtain ⟨u, k, e⟩ := W.iterate h n d
  simp only [mul_one] at k e
  refine ⟨u, k.mono ?_, e⟩
  unfold Loom.speed
  by_cases hm : (second p).m = 0
  · simp only [ite_eq_left hm]; ugrow [P.pos, P.short, P.narrow]
  simp only [ite_eq_right hm]; ugrow []

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe
