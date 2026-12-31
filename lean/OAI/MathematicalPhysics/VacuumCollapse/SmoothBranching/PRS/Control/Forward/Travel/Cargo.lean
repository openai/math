module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PRSControlForwardTravelJacobian
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Running the transport

Ray grid calculus; arc and its cabin; global transport profiles.
Part of PRS III.G.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

/-!
# Pricing the packet grid on a conormal patch

A criterion for the patch estimates used in the gain argument.
The ray coordinates "back" are a slight modification of true ray
coordinates ("orig"), tailored so that the phase coordinate IS the
phase. We give estimates accounting for three small variations from
the ray model: a phase change, an angular slip, and metric error.
Determinants give angular ellipticity.

Locally in ray coordinates a conormal calculus is available,
and near focus this is also the calculus of estimates in
vertex coordinates with the spatial derivatives scaled. To handle
the different localizations neatly we work with a chosen loupe
(viewing coordinates) measuring conormal regularity.
-/

section

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "M4" => Mat 4 4

structure Loupe (_ : Budget) where
  atP : Hy X
  see : Hy (X → X)
  read : Hy (X → X)

variable {b : Budget} {l : Loupe b} {ρ A : Hy ℝ} {x : Hy X}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Loupe

/-- Smooth when seen through the loupe. -/
abbrev SJ (l : Loupe b) (A : Hy ℝ) (f : Hy (X → E)) : Prop :=
  SmoothJetAt b A (fun y => f (l.see y)) l.atP

/-- Factors through the loupe at `z`. -/
def Fits (l : Loupe b) (g : Hy (F → X)) (z : Hy F) : Prop :=
  ∃ m : Hy (F → X), SmoothJetAt b 1 m z ∧ Ev (m z = l.atP) ∧ Ev (g =ᶠ[𝓝 z] l.see ∘ m)

structure Center (l : Loupe b) (ρ : Hy ℝ) (x : Hy X) : Prop where
  eq : Ev (l.see l.atP = x)
  fine : SmoothJetAt b 1 l.see l.atP
  cd : Ev (ContDiffAt ℝ ∞ l.read x)
  read_see : Ev (l.read ∘ l.see =ᶠ[𝓝 l.atP] id)
  see_read : Ev (l.see ∘ l.read =ᶠ[𝓝 x] id)
  d (i) : l.SJ ρ⁻¹ (pd i l.read)

variable {f v : Hy (X → E)} {g : Hy (F → X)} {z : Hy F}

lemma Fits.sj (e : l.Fits g z) (h : l.SJ A f) :
    SmoothJetAt b A (fun y => f (g y)) z := by
  obtain ⟨m,c,a,k⟩ := e
  apply (c.comp_left (h.congr_point (a.mono Eq.symm))).congr
  exact filter_all _ => (¡k).mono fun _ y => congrArg f y

lemma Fits.self_sj (e : l.Fits g z) (h : l.Center ρ x) :
    SmoothJetAt b 1 g z :=
  e.sj (f := id) h.fine

lemma Fits.comp (e : l.Fits g z) {u : Hy (E → F)} {p : Hy E}
    (c : SmoothJetAt b 1 u p) (a : Ev (u p = z)) : l.Fits (g ∘ u) p := by
  obtain ⟨m,d,f,k⟩ := e
  refine ⟨m ∘ u,c.comp_left (d.congr_point (a.mono Eq.symm)), ?_, ?_⟩
  · filter_upwards [a,f] with _ r t; rw [Function.comp_apply,r,t]
  · filter_upwards [c.sm,a,k] with _ s r t
    rw [← r] at t
    exact t.comp_tendsto s.continuousAt

namespace Center

variable (h : l.Center ρ x)
include h

lemma tendsto : Ev (Tendsto l.see (𝓝 l.atP) (𝓝 x)) :=
  filter_all _ => by rw [← ¡h.eq]; exact (¡h.fine.sm).continuousAt

lemma read_eq : Ev (l.read x = l.atP) :=
  filter_all _ => by rw [← ¡h.eq]; exact (¡h.read_see).eq_of_nhds

lemma val (a : l.SJ A f) : ‖f x‖ ≲[b] A :=
  viaNorm (filter_all _ => congrArg f (¡h.eq).symm) a.val

lemma congr (a : l.SJ A f) (e : Ev (v =ᶠ[𝓝 x] f)) : l.SJ A v :=
  a.congr (filter_all _ => (¡e).comp_tendsto ¡h.tendsto)

lemma lift (a : SmoothJetAt b A f x) : l.SJ A f :=
  h.fine.comp_left (a.congr_point (h.eq.mono Eq.symm))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma germ (f : Hy (X → E)) : Ev (f =ᶠ[𝓝 x] (f ∘ l.see) ∘ l.read) :=
  filter_all _ => (¡h.see_read).symm.mono fun _ e => congrArg f e

lemma sm (a : l.SJ A f) : Ev (ContDiffAt ℝ ∞ f x) := by
  filter_upwards [a.sm,h.cd,h.read_eq,h.germ f] with _ c d e k
  rw [← e] at c
  exact (c.comp x d).congr_of_eventuallyEq k

lemma der (a : l.SJ A f) (i) : l.SJ (A/ρ) (pd i f) := by
  apply ((a.fderiv.clm_apply (h.d i)).mono (show A*ρ⁻¹ ≲[b] A/ρ from by ugrow [])).congr
  filter_upwards [a.sm,h.cd,h.germ f,h.read_see,h.tendsto] with _ c d k e t
  have c' := (c.of_le (m := 1) (by decide)).eventually (by decide)
  have d' := (d.of_le (m := 1) (by decide)).eventually (by decide)
  filter_upwards [c',t.eventually d',t.eventually (k.pd i),e] with y s u v r
  change l.read (l.see y) = y at r
  rw [← r] at s
  erw [v,pd_comp (s.differentiableAt (by decide)) (u.differentiableAt (by decide)),r]

lemma grad (a : l.SJ A f) : l.SJ (A/ρ) (grad f) :=
  .pi fun i => h.der a i

lemma compose {m : Hy (X → F)} {n : Hy (F → E)} {q : Hy F}
    (a : l.SJ 1 m) (e : Ev (m x = q)) (g : SmoothJetAt b A n q) :
    l.SJ A (n ∘ m) :=
  a.comp_left (g.congr_point (filter_all _ => by rw [¡h.eq]; exact (¡e).symm))

end Center
end Loupe

def row (f : X → X) (i : Fin 4) (y : X) := f y i

def dRow (f : X → X) (i : Fin 4) := grad (row f i)

lemma dRow_apply {f : X → X} {x : X} (h : DifferentiableAt ℝ f x) (i j) :
    dRow f i x j = pd j f x i :=
  pd_apply h i

def formAt (g : X → M4) (f : X → X) (i j : Fin 4) (x : X) :=
  pairG (g x) (dRow f i x) (dRow f j x)

lemma form_carried (g : X → M4) {f : X → X} {x : X} (h : DifferentiableAt ℝ f x)
    (r : ℝ) (i j) :
    carry r (g x) (jacmat f x) i j = r * formAt g f i j x := by
  simp only [carry,formAt,pairG,dotProduct,Matrix.mulVec,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul,dRow_apply h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]; rfl

/-- Grid data. `go` is the map from grid to spacetime, `back` its inverse.
`orig` is the analogous raw labelling by rays of the baseline metric `init`.
`weight` lives in grid coordinates. -/
structure Net where
  go : X → X
  back : X → X
  weight : X → ℝ
  g : X → M4
  orig : X → X
  init : X → M4

def Net.P (n : Net) (z : X) :=
  carry ((n.weight z)^2) (n.g (n.go z)) (jacmat n.back (n.go z))

/-- Estimates in some conormal coordinates:
resolution at worst ρ, with phase derivative of size 1. -/
structure Waterline (W : Scale) (ρ : Hy ℝ) (l : Loupe W.sub)
    (orig : Hy (X → X)) (init g : Hy (X → M4)) (x : Hy X) : Prop where
  size : Ev (0 < ρ) ∧ ρ ≲[W.sub] 1 ∧ W.K⁻¹ ≲[W.sub] ρ
  center : l.Center ρ x
  labels : l.SJ 1 orig
  phase : l.SJ 1 (dRow orig 1)
  ray (j) : Ev (formAt init orig 1 (Damp.sky j) =ᶠ[𝓝 x] 0)
  raw : l.SJ 1 init
  drift : l.SJ (W.a^2) (fun y => g y - init y)
  symm : Ev (g x).IsSymm
  neg : Ev ((g x).det < 0)
  det : 1 ≲[W.sub] (g x).det

structure Grid (W : Scale) (s ρ : Hy ℝ) (l : Loupe W.sub)
    (n : Hy Net) (z x : Hy X) : Prop
    extends Waterline W ρ l n.orig n.init n.g x where
  price : Fine W s
  eq : Ev (n.go z = x)
  rev : Ev (n.back x = z)
  germ : Ev (∀ᶠ y in 𝓝 x, n.go (n.back y) = y)
  fits : l.Fits n.go z
  step (i : Fin 4) : i ≠ 1 → ‖pd i n.go z‖ ≲[W.sub] ρ
  scale : SmoothJetAt W.sub ρ n.weight z
  exact_scale : Ev (n.weight z = ρ)
  warp : l.SJ (W.a^2 / s^2) (fun y => n.back y - n.orig y)
  shift : l.SJ (ρ * W.a^2) (fun y => row n.back 1 y - row n.orig 1 y)
  eik : formAt n.g n.back 1 1 x ≲[W.sub] W.a^2 / (W.K*ρ)

namespace Grid

variable {W : Scale} {s : Hy ℝ} {l : Loupe W.sub} {n : Hy Net} {z : Hy X}
    (h : Grid W s ρ l n z x)
include h

lemma metric : l.SJ 1 n.g := by
  refine ((h.drift.mono (show W.a^2 ≲[W.sub] 1 from by ugrow [h.price.info])).add h.raw).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma back : l.SJ 1 n.back := by
  refine ((h.warp.mono (show W.a^2/s^2 ≲[W.sub] 1 from by ugrow [h.price.info])).add h.labels).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma d_orig (i) : l.SJ (pitch i ρ / ρ) (dRow n.orig i) := by
  by_cases e : i = 1
  · subst i; exact h.phase.mono (by simp only [pitch_phase]; ugrow [h.size])
  simp only [pitch,ite_eq_right e]
  exact h.center.grad (f := row n.orig i) (h.labels.apply i)

lemma d_warp (i) :
    l.SJ (pitch i ρ * (W.a^2/s^2) / ρ) (fun y => dRow n.back i y - dRow n.orig i y) := by
  have g : l.SJ (pitch i ρ * (W.a^2/s^2)) (fun y => row n.back i y - row n.orig i y) := by
    by_cases e : i = 1
    · subst i; exact h.shift.mono (by simp only [pitch_phase]; ugrow [h.price.info])
    simp only [pitch,ite_eq_right e,one_mul]
    exact h.warp.apply i
  apply h.center.congr (h.center.grad g)
  filter_upwards [h.center.sm h.back,h.center.sm h.labels] with _ a c
  filter_upwards [(a.of_le (m := 1) (by decide)).eventually (by decide),
    (c.of_le (m := 1) (by decide)).eventually (by decide)] with y b o
  exact funext fun _ => (pd_fun_sub (f := row n.back i) (g := row n.orig i)
    ((contDiffAt_pi.mp b i).differentiableAt (by decide))
    ((contDiffAt_pi.mp o i).differentiableAt (by decide))).symm

lemma d_back (i) : l.SJ (pitch i ρ / ρ) (dRow n.back i) := by
  refine (((h.d_warp i).mono ?_).add (h.d_orig i)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))
  ugrow [h.price.info]

lemma cost (i j) :
    l.SJ (pitch i ρ * pitch j ρ / ρ^2) (formAt n.g n.back i j) := by
  unfold formAt pairG
  fjgrow [h.metric,h.d_back i,h.d_back j]

lemma drift_cost (i j) :
    l.SJ ((pitch i ρ * pitch j ρ / ρ^2) * (W.a^2/s^2))
      (fun y => formAt n.g n.back i j y - formAt n.init n.orig i j y) := by
  unfold formAt pairG
  simp only [show ∀ g k : M4, ∀ a b c d : X,
    a ⬝ᵥ g *ᵥ c - b ⬝ᵥ k *ᵥ d =
    (a - b) ⬝ᵥ g *ᵥ c + b ⬝ᵥ (g-k) *ᵥ c + b ⬝ᵥ k *ᵥ (c-d) from by
      intros; rw [sub_dotProduct,Matrix.sub_mulVec,Matrix.mulVec_sub,dotProduct_sub,dotProduct_sub]
      abel]
  fjgrow [h.metric,h.raw,h.drift,h.d_warp i,h.d_orig i,h.d_warp j,h.d_back j,h.price.info]

lemma skew (j) : l.SJ (W.a^2/s^2 /ρ) (formAt n.g n.back 1 (Damp.sky j)) := by
  refine (h.center.congr (h.drift_cost 1 (Damp.sky j)) ?germ).mono ?_
  case germ =>
    filter_upwards [h.ray j] with _ e
    filter_upwards [e] with y hy
    change _ = (0:ℝ) at hy
    rw [hy,sub_zero]
  simp only [pitch_phase]
  simp only [pitch,ite_eq_right (Damp.sky_ne j)]; ugrow []

lemma go : SmoothJetAt W.sub 1 n.go z :=
  h.fits.self_sj h.center

lemma cd : Ev (ContDiffAt ℝ 2 n.go z) :=
  h.go.sm.mono fun g => g.of_le (by decide)

lemma cd' : Ev (ContDiffAt ℝ 2 n.back x) :=
  (h.center.sm h.back).mono fun g => g.of_le (by decide)

lemma go1 (i) : ‖pd i n.go z‖ ≲[W.sub] ρ / pitch i ρ := by
  by_cases e : i = 1
  · subst i; simp only [pitch_phase]; ugrow [(h.go.pd 1).val,h.size]
  · simp only [pitch,ite_eq_right e,div_one]; exact h.step i e

lemma go2 : ‖hess n.go z‖ ≲[W.sub] 1 :=
  piNorm fun i => piNorm fun j => ((h.go.pd j).pd i).val

lemma d (i k) : l.SJ (pitch k ρ / ρ) (fun y => pd i n.back y k) := by
  refine h.center.congr (f := fun y => dRow n.back k y i) ((h.d_back k).apply i) ?_
  filter_upwards [h.cd'] with _ c
  exact (c.eventually (by decide)).mono fun _ u => (dRow_apply (u.differentiableAt (by decide)) k i).symm

lemma back1 (i k) : pd i n.back x k ≲[W.sub] pitch k ρ / ρ := by
  ugrow [h.center.val (h.d i k)]

lemma back2 (i j k) : hess n.back x i j k ≲[W.sub] pitch k ρ / ρ^2 := by
  have e : Ev (hess n.back x i j k = pd i (fun y => pd j n.back y k) x) :=
    h.cd'.mono fun c => (pd_apply ((c.pd j (m := 1) le_rfl).differentiableAt (by decide)) k).symm
  ugrow [e,h.center.val (h.center.der (h.d j k) i)]

lemma jac :
    ((jacmat n.go z).det ≐[W.sub] ρ^3) ∧ ((jacmat n.back x).det ≐[W.sub] (ρ^3)⁻¹) :=
  det_both h.size.1 h.rev h.germ h.cd h.cd' h.go1 h.back1

lemma p_eq : Ev (n.P z = carry (ρ^2) (n.g x) (jacmat n.back x)) :=
  filter_all _ => by rw [Net.P, ¡h.eq, ¡h.exact_scale]

private lemma costP {i j} (c : l.SJ A (formAt n.g n.back i j)) :
    SmoothJetAt W.sub (ρ^2*A) (fun y => n.P y i j) z := by
  have g : SmoothJetAt W.sub (ρ^2*A)
      (fun y => n.weight y ^ 2 * formAt n.g n.back i j (n.go y)) z := by
    jgrow [h.scale,h.fits.sj c]
  apply g.congr
  filter_upwards [h.eq,h.cd,h.cd'] with _ e a d
  rw [← e] at d
  exact (a.continuousAt.eventually (d.eventually (by decide))).mono fun y b =>
    form_carried _ (b.differentiableAt (by decide)) _ _ _

lemma symbol : Symbol W s ρ n.P z := by
  obtain ⟨a,g⟩ := det_carry h.p_eq (by ugrow [h.size]) h.neg h.det h.jac.2.2
  refine symbol_of_det h.price h.size ?_
    (fun i j => (h.costP (h.cost i j)).mono (by ugrow []))
    (fun j => (h.costP (h.skew j)).mono (by ugrow [])) ?_ a g
  · filter_upwards [h.p_eq,h.symm] with _ e c
    rw [e, carry, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, c.eq, ← Matrix.mul_assoc]
  · have e : Ev (n.P z 1 1 = ρ^2 * formAt n.g n.back 1 1 x) :=
      filter_all _ => by rw [¡h.p_eq,form_carried _ ((¡h.cd').differentiableAt (by decide))]
    ugrow [e,h.eik]

/-- Criterion for a usable profile coordinate patch. -/
lemma patch : Patch W s ρ n.P z (n.g x) x n.go n.back :=
  ⟨h.symbol,h.center.val h.metric,h.p_eq,h.eq,h.rev,h.germ,h.cd,h.cd',
    h.go1,h.go2,h.back1,h.back2⟩

end Grid

/-! ### Pinned to an axis

Criterion for the step bound of the grid. Near focus in vertex
coordinates `loc x`, spatial coordinates are small and the time
coordinate is within ρ of the phase.
-/

namespace Loupe

/-- A loupe is pinned to the phase if phase-flat directions,
seen through it, give spacetime directions of size ρ. -/
def Pinned (l : Loupe b) (ρ : Hy ℝ) (x : Hy X) (φ : Hy (X → ℝ)) : Prop :=
  ∀ (z : Hy X) (g : Hy (X → X)), l.Fits g z → Ev (g z = x) →
    ∀ i, pd i (φ ∘ g) z ≲[b] ρ → ‖pd i g z‖ ≲[b] ρ

variable {φ ψ : Hy (X → ℝ)}

private lemma pin_diff {g : Hy (X → X)} {z : Hy X} {i}
    (h : l.Fits g z) (c : l.SJ A φ) (d : l.SJ ρ (fun y => ψ y - φ y)) :
    pd i (ψ ∘ g) z ≲[b] ρ ↔ pd i (φ ∘ g) z ≲[b] ρ := by
  let u : Hy (X → ℝ) := fun y => ψ (g y) - φ (g y)
  have j : SmoothJetAt b ρ u z := h.sj d
  have e : Ev (pd i (ψ ∘ g) z = pd i u z + pd i (φ ∘ g) z) := by
    filter_upwards [(h.sj c).sm,j.sm] with _ f p
    have q : ψ ∘ g = u + φ ∘ g := funext fun _ => (sub_add_cancel ..).symm
    rw [q]
    exact pd_add (p.differentiableAt (by decide)) (f.differentiableAt (by decide))
  constructor <;> intro k <;> ugrow [k,e,(j.pd i).val]

lemma Pinned.shift (p : l.Pinned ρ x φ) (c : l.SJ A φ)
    (d : l.SJ ρ (fun y => ψ y - φ y)) : l.Pinned ρ x ψ :=
  fun z g h e i k => p z g h e i ((pin_diff h c d).mp k)

lemma Pinned.step (p : l.Pinned ρ x φ) {g : Hy (X → X)} {z : Hy X}
    (h : l.Fits g z) (e : Ev (g z = x))
    (eq : Ev (φ ∘ g =ᶠ[𝓝 z] (fun y => y 1)))
    (i) (hi : i ≠ 1) : ‖pd i g z‖ ≲[b] ρ := by
  apply p z g h e i
  have q : Ev (pd i (φ ∘ g) z = 0) := by
    filter_upwards [eq] with _ t
    rw [t.pd_eq]
    change pd i (fun y : X => id y 1) z = _
    rw [pd_apply differentiableAt_id,pd_id,Pi.single_eq_of_ne (Ne.symm hi)]
  ugrow [q]

lemma pinned_reg (h : l.Center ρ x) (p : 1 ≲[b] ρ) : l.Pinned ρ x φ :=
  fun _ _ c _ i _ => by ugrow [p,((c.self_sj h).pd i).val]

lemma pinned_axis (h : l.Center ρ x) {loc chart : Hy (X → X)}
    (j : l.SJ 1 loc) (s : l.SJ ρ (sp ∘ loc))
    (map : SmoothJetAt b 1 chart (loc x))
    (e : Ev (chart ∘ loc =ᶠ[𝓝 x] id)) :
    l.Pinned ρ x (row loc 0) := by
  intro z g c eq i k
  have a := c.sj j
  have m : ‖pd i (loc ∘ g) z‖ ≲[b] ρ := by
    apply piNorm; intro u
    refine viaNorm (y := pd i (fun y => loc (g y) u) z)
      (filter_all _ => (pd_apply ((¡a.sm).differentiableAt (by decide)) u).symm) ?_
    cases u using Fin.cases
    · change ‖pd i (row loc 0 ∘ g) z‖ ≲[b] _
      ugrow [k]
    · rename_i u
      exact (((c.sj s).apply u).pd i).val
  have t : Ev (pd i g z = fderiv ℝ chart (loc x) (pd i (loc ∘ g) z)) := by
    filter_upwards [(c.self_sj h).sm,eq,e,map.sm,a.sm] with _ b q v r p
    have f : chart ∘ (loc ∘ g) =ᶠ[𝓝 z] g :=
      v.comp_tendsto (by rw [← q]; exact b.continuousAt)
    rw [← f.pd_eq,pd_comp]
    · rw [Function.comp_apply,q]
    · rw [Function.comp_apply,q]; exact r.differentiableAt (by decide)
    · exact p.differentiableAt (by decide)
  vgrow [t,map.fderiv.val,m]

end Loupe

/-! ### Two choices of loupe -/

namespace Loupe

lemma center_sj (eq : Ev (l.see l.atP = x)) (fine : SmoothJetAt b 1 l.see l.atP)
    (j : SmoothJetAt b ρ⁻¹ l.read x)
    (left : Ev (l.read ∘ l.see =ᶠ[𝓝 l.atP] id)) (right : Ev (l.see ∘ l.read =ᶠ[𝓝 x] id)) :
    l.Center ρ x :=
  ⟨eq,fine,j.sm,left,right,fun i => fine.comp_left ((j.pd i).congr_point (eq.mono Eq.symm))⟩

def plain (b : Budget) (x : Hy X) : Loupe b := ⟨x,id,id⟩

lemma plain_center (h : ‖x‖ ≲[b] 1) (s : ρ ≐[b] 1) : (plain b x).Center ρ x :=
  center_sj (.of_forall rfl) (.id h) ((JAt.id h).mono (by ugrow [s]))
    (.of_forall .rfl) (.of_forall .rfl)

lemma plain_fits {g : Hy (E → X)} {z : Hy E}
    (h : SmoothJetAt b 1 g z) (eq : Ev (g z = x)) : (plain b x).Fits g z :=
  ⟨g,h,eq,.of_forall .rfl⟩

def tile (b : Budget) (r : Hy ℝ) (z : Hy X) (loc chart : Hy (X → X)) : Loupe b :=
  ⟨0,chart ∘ zoom 1 r z, unzoom 1 r z ∘ loc⟩

structure Tile (b : Budget) (ρ r : Hy ℝ) (z x : Hy X) (loc chart : Hy (X → X)) : Prop where
  size : Ev (0 < r) ∧ r ≐[b] ρ ∧ r ≲[b] 1
  z_cost : ‖z‖ ≲[b] 1
  sp_cost : ‖sp z‖ ≲[b] ρ
  eq : Ev (chart z = x)
  near : SmoothJetAt b 1 chart z
  view : SmoothJetAt b 1 loc x
  left : Ev (loc ∘ chart =ᶠ[𝓝 z] id)
  right : Ev (chart ∘ loc =ᶠ[𝓝 x] id)

namespace Tile

variable {r : Hy ℝ} {z : Hy X} {loc chart : Hy (X → X)} (a : Tile b ρ r z x loc chart)
include a

lemma rev : Ev (loc x = z) :=
  filter_all _ => by rw [← ¡a.eq]; exact (¡a.left).eq_of_nhds

lemma zoom_sj : SmoothJetAt b 1 (zoom 1 r z) 0 := by
  unfold zoom; fjgrow [sj_id_zero X,a.size,a.z_cost]

lemma zoom_tendsto : Ev (Tendsto (zoom 1 r z) (𝓝 0) (𝓝 z)) := by
  filter_upwards [a.zoom_sj.sm] with _ c
  simpa only [zoom_zero] using c.continuousAt.tendsto

lemma open_tile : Ev (loc ∘ (tile b r z loc chart).see =ᶠ[𝓝 0] zoom 1 r z) :=
  filter_all _ => (¡a.left).comp_tendsto ¡a.zoom_tendsto

lemma center : (tile b r z loc chart).Center ρ x := by
  apply center_sj
  · simpa only [tile,Function.comp_apply,zoom_zero] using a.eq
  · exact a.zoom_sj.comp_left (by simpa only [zoom_zero] using a.near)
  · dsimp only [tile,Function.comp_def,unzoom]; fjgrow [a.view,a.z_cost,a.size]
  · filter_upwards [a.open_tile,a.size.1] with _ e p
    refine e.mono fun y t => (congrArg (unzoom 1 _ z) t).trans ?_
    exact unzoom_zoom one_ne_zero p.ne' ..
  · filter_upwards [a.right,a.size.1] with _ e p
    filter_upwards [e] with y t
    dsimp only [tile,Function.comp_apply]
    rw [zoom_unzoom one_ne_zero p.ne']; exact t

lemma see_loc : (tile b r z loc chart).SJ 1 loc :=
  a.center.lift a.view

lemma spatial : (tile b r z loc chart).SJ ρ (sp ∘ loc) := by
  have g : SmoothJetAt b ρ (sp ∘ zoom 1 r z) 0 := by
    simp only [Function.comp_def,sp_zoom]
    fjgrow [a.size,a.sp_cost,sj_id_zero X]
  exact g.congr (filter_all _ => (¡a.open_tile).mono fun _ e => congrArg sp e)

lemma pinned : (tile b r z loc chart).Pinned ρ x (row loc 0) :=
  pinned_axis a.center a.see_loc a.spatial
    (a.near.congr_point (a.rev.mono Eq.symm)) a.right

lemma fits_chart {g : Hy (E → X)} {p : Hy E}
    (h : SmoothJetAt b 1 g p) (s : SmoothJetAt b ρ (fun y => sp (g y)) p)
    (e : Ev (g p = z)) :
    (tile b r z loc chart).Fits (chart ∘ g) p := by
  refine ⟨unzoom 1 r z ∘ g, ?_, ?_, ?_⟩
  · unfold Function.comp unzoom
    fjgrow [h,s,a.size,a.sp_cost,a.z_cost]
  · filter_upwards [e] with _ c; rw [Function.comp_apply,c,unzoom_self]; rfl
  · filter_upwards [a.size.1] with _ u
    exact .of_forall fun y => congrArg chart (zoom_unzoom one_ne_zero u.ne' z (g y)).symm

lemma fits {g : Hy (E → X)} {p : Hy E}
    (h : SmoothJetAt b 1 g p) (e : Ev (g p = x))
    (s : SmoothJetAt b ρ (fun y => sp (loc (g y))) p) : (tile b r z loc chart).Fits g p := by
  obtain ⟨m,j,t,d⟩ := a.fits_chart (h.comp_left (a.view.congr_point (e.mono Eq.symm))) s
    (filter_all _ => (congrArg loc ¡e).trans ¡a.rev)
  refine ⟨m,j,t,?_⟩
  filter_upwards [h.sm,e,a.right,d] with _ u c k v
  exact ((k.comp_tendsto (show Tendsto g (𝓝 p) (𝓝 x) from
    c ▸ u.continuousAt))).symm.trans v

end Tile
end Loupe

end

/-!
# The stretched travel arc

One must use a ray-time coordinate that prices distance from
focus even close to the vertex, yet remains bounded up to
subpower costs. We use an arc parameter τ with hyperbolic sine
K times the elapsed time (about a suitable center). We give
estimates for this coordinate and cutoffs along it.
-/

section

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Arc

/-- Arc ↔ elapsed time, and pace. -/
def elapsed (K τ : ℝ) := Real.sinh τ / K
def toArc (K t : ℝ) := Real.arsinh (K*t)
def pace (K τ : ℝ) := Real.cosh τ / K

section
variable {K : ℝ} (p : 0 < K)
include p

lemma rev (τ : ℝ) : toArc K (elapsed K τ) = τ := by
  rw [toArc, elapsed, mul_div_cancel₀ _ p.ne', Real.arsinh_sinh]

lemma exact_time (t : ℝ) : elapsed K (toArc K t) = t := by
  rw [elapsed, toArc, Real.sinh_arsinh, mul_div_cancel_left₀ _ p.ne']

lemma pos (τ : ℝ) : 0 < pace K τ := div_pos (Real.cosh_pos _) p

lemma mono : StrictMono (elapsed K) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right p).mpr (Real.sinh_lt_sinh.mpr h)

lemma mono_to : StrictMono (toArc K) :=
  fun _ _ h => (mono p).lt_iff_lt.mp (by rwa [exact_time p,exact_time p])

end

@[simp] lemma elapsed_zero (K : ℝ) : elapsed K 0 = 0 := by simp [elapsed]

lemma der (K τ : ℝ) : HasDerivAt (elapsed K) (pace K τ) τ :=
  (Real.hasDerivAt_sinh τ).div_const _

lemma pace_sq (K τ : ℝ) : pace K τ ^ 2 = elapsed K τ ^ 2 + K⁻¹ ^ 2 := by
  rw [pace, elapsed, div_pow, div_pow, Real.cosh_sq, add_div, one_div, inv_pow]

lemma continuous (K : ℝ) : Continuous (elapsed K) := continuous_iff_continuousAt.mpr
  fun τ => (der K τ).continuousAt

lemma pace_cont (K : ℝ) : Continuous (pace K) := Real.continuous_cosh.div_const K

lemma continuous_to (K : ℝ) : Continuous (toArc K) :=
  Real.continuous_arsinh.comp (continuous_const.mul continuous_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {x : Hy E} {f : Hy (E → ℝ)} {K : Hy ℝ}

lemma size (τ : Hy ℝ) (p : Ev (0 < K)) :
    Ev (0 < pace K τ) ∧ pace K τ ≐[b] (K⁻¹ + |elapsed K τ|) := by
  have h : Ev (0 < pace K τ ∧ pace K τ ^ 2 = elapsed K τ ^ 2 + K⁻¹ ^ 2) :=
    filter_all _ => ⟨pos ¡p τ, pace_sq ..⟩
  ugrow [h,p]

private lemma std (h : SmoothJetAt b 1 f x) (u : ℝ) (e : Ev (f x = u))
    (g : ℝ → ℝ) (s : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ ∞ g z) :
    SmoothJetAt b 1 (g ∘ f) x :=
  h.comp_left (JAt.of_near s (tendsto_const_nhds.congr' (e.mono Eq.symm)))

lemma forward (p : Ev (0 < K)) (h : SmoothJetAt b 1 f x) :
    SmoothJetAt b (pace K (f x)) (elapsed K ∘ f) x ∧
    SmoothJetAt b (pace K (f x)) (pace K ∘ f) x := by
  have d := std (h.sub (.const h.val)) 0 (.of_forall (sub_self _))
  have s := d Real.sinh (.of_forall fun _ => Real.contDiff_sinh.contDiffAt)
  have c := d Real.cosh (.of_forall fun _ => Real.contDiff_cosh.contDiffAt)
  simp only [Function.comp_def] at s c ⊢
  have g := size (b := b) (f x) p
  constructor
  · refine JAt.congr (f := fun y => pace K (f x) * Real.sinh (f y - f x) +
        elapsed K (f x) * Real.cosh (f y - f x)) (by jgrow [s,c,g,p]) ?_
    exact .of_forall (.of_forall fun y => by
      dsimp only [pace, elapsed]
      nth_rw 1 [← sub_add_cancel (f y) (f x)]
      rw [Real.sinh_add]; ring)
  · refine JAt.congr (f := fun y => pace K (f x) * Real.cosh (f y - f x) +
        elapsed K (f x) * Real.sinh (f y - f x)) (by jgrow [s,c,g,p]) ?_
    exact .of_forall (.of_forall fun y => by
      dsimp only [pace, elapsed]
      nth_rw 1 [← sub_add_cancel (f y) (f x)]
      rw [Real.cosh_add]; ring)

variable {A : Hy ℝ}

private lemma relative (h : SmoothJetAt b A f x) (p : Ev (0 < f x)) (r : A ≲[b] f x)
    (g : ℝ → ℝ) (s : ∀ᶠ z in 𝓝 1, ContDiffAt ℝ ∞ g z) :
    SmoothJetAt b 1 (fun y => g (f y / f x)) x :=
  std (f := fun y => f y / f x) (by jgrow [h,r])
    1 (p.mono fun a => div_self a.ne') g s

private lemma sqrt (h : SmoothJetAt b A f x) (p : Ev (0 < f x)) (r : A ≲[b] f x) :
    SmoothJetAt b (√(f x)) (fun y => √(f y)) x := by
  have d := relative h p r Real.sqrt ((eventually_ne_nhds one_ne_zero).mono fun _ =>
    Real.contDiffAt_sqrt)
  refine JAt.congr (f := fun y => √(f y / f x) * √(f x)) (by jgrow [d]) ?_
  exact filter_all _ => .of_forall fun y => by
    dsimp; rw [← Real.sqrt_mul' _ (¡p).le,div_mul_cancel₀ _ (¡p).ne']

private lemma log (h : SmoothJetAt b A f x) (p : Ev (0 < f x)) (r : A ≲[b] f x)
    (v : Real.log (f x) ≲[b] 1) :
    SmoothJetAt b 1 (fun y => Real.log (f y)) x := by
  have d := relative h p r Real.log ((eventually_ne_nhds one_ne_zero).mono fun _ a =>
    Real.contDiffAt_log.mpr a)
  refine (d.add (.const (c := Real.log (f x)) (by ugrow [v]))).congr ?_
  filter_upwards [p,h.sm] with _ t c
  filter_upwards [c.continuousAt.eventually_ne t.ne'] with y a
  rw [Real.log_div a t.ne', sub_add_cancel]

variable {W : Scale}

private lemma log_bound (t : Hy ℝ) (p : Ev (1 ≤ t)) (r : t ≲[W.sub] W.K) :
    Real.log t ≲[W.sub] 1 := by
  have l : Ev (t ≤ W.K ^ 2) := by ugrow [r,W.K_sub]
  have h : Ev (0 ≤ Real.log t ∧ Real.log t ≤ 2 * Real.log W.K) := by
    filter_upwards [p,l] with _ a c
    exact ⟨Real.log_nonneg a, by simpa using Real.log_le_log (by linarith) c⟩
  have : Real.log W.K ≲[W.sub] 1 := W.huge.log_subpow
  ugrow [h,this]

private lemma arsinh_nonneg (h : SmoothJetAt W.sub (1 + f x) f x)
    (p : Ev (0 ≤ f x)) (r : f x ≲[W.sub] W.K) :
    SmoothJetAt W.sub 1 (Real.arsinh ∘ f) x := by
  have s := sqrt (show SmoothJetAt W.sub (1 + (f x)^2) (fun y => 1 + (f y)^2) x from by
    jgrow [p,h]) (by ugrow []) (by ugrow [])
  have t := h.add (s.mono (by ugrow [p]))
  unfold Real.arsinh
  apply log t (by ugrow [p]) (by ugrow [p])
  refine log_bound _ ?_ (by ugrow [p,r,W.K_sub])
  filter_upwards [p] with _ a
  exact le_add_of_nonneg_of_le a (Real.one_le_sqrt.mpr (by exact le_add_of_nonneg_right (sq_nonneg _)))

private lemma arsinh (h : SmoothJetAt W.sub (1 + |f x|) f x)
    (r : f x ≲[W.sub] W.K) : SmoothJetAt W.sub 1 (Real.arsinh ∘ f) x := by
  by_cases p : Ev (0 ≤ f x)
  · exact arsinh_nonneg (h.mono (by ugrow [p])) p r
  have s : Ev (0 ≤ -f x) := (ev_not.mpr p).mono fun h => by linarith
  have t := arsinh_nonneg (h.neg.mono (by ugrow [s])) s (by ugrow [r])
  simpa only [Function.comp_def, Real.arsinh_neg, neg_neg] using t.neg

lemma backward (h : SmoothJetAt W.sub A f x)
    (d : A ≲[W.sub] W.K⁻¹ + |f x|) (c : A ≲[W.sub] 1) :
    SmoothJetAt W.sub 1 (toArc W.K ∘ f) x :=
  arsinh (f := fun y => W.K*f y) (by jgrow [h,d,W.K_pos]) (by ugrow [h.val,c])

lemma cost (t : Hy ℝ) (c : t ≲[W.sub] 1) : toArc W.K t ≲[W.sub] 1 := by
  have h := backward (E := ℝ) (x := 0) (W := W) (JAt.const' t) (by ugrow [W.K_pos])
    (by ugrow [c])
  have : ‖toArc W.K t‖ ≲[W.sub] 1 := h.val
  ugrow [this]

end Arc

/-! ### Fixed smooth gates -/

/-- 1 on the left. -/
def shade (a b x : ℝ) := Real.smoothTransition ((b-x)/(b-a))

def Closed (x : ℝ) := 0 ≤ x ∧ x ≤ 1

lemma Closed.mul {x y} (hx : Closed x) (hy : Closed y) : Closed (x*y) :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma Closed.flip {x} (hx : Closed x) : Closed (1-x) :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

namespace shade
variable {a b x : ℝ}

lemma one (p : a < b) (h : x ≤ a) : shade a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr p)).mpr (by linarith))

lemma zero (p : a < b) (h : b ≤ x) : shade a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (by linarith))

lemma inside (p : a < b) (h : shade a b x ≠ 0) : x < b :=
  not_le.mp (fun e => h (zero p e))

lemma closed (a b x) : Closed (shade a b x) :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma cd (a b) : ContDiff ℝ ∞ (shade a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

variable {c : Budget} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Hy E} {f : Hy (E → ℝ)}

lemma sj (p : a < b) (h : Ev (ContinuousAt f z))
    (k : Ev (a ≤ f z ∧ f z ≤ b) → SmoothJetAt c 1 f z) :
    SmoothJetAt c 1 (fun y => shade a b (f y)) z := by
  by_cases l : Ev (f z < a)
  · refine (JAt.const (F := ℝ) (c := 1) (by ugrow [])).congr ?_
    filter_upwards [h,l] with _ t u
    exact (t.eventually (gt_mem_nhds u)).mono fun _ v => one p v.le
  by_cases r : Ev (b < f z)
  · refine JAt.zero.congr ?_
    filter_upwards [h,r] with _ t u
    exact (t.eventually (lt_mem_nhds u)).mono fun _ v => zero p v.le
  have e : Ev (a ≤ f z ∧ f z ≤ b) :=
    (ev_not.mpr l).mono not_lt.mp |>.and ((ev_not.mpr r).mono not_lt.mp)
  exact (k e).comp_left (JAt.of_compact (isCompact_Icc (a := a) (b := b))
    (fun _ _ => (cd ..).contDiffAt) e)

lemma sj_unit (p : a < b) (h : SmoothJetAt c 1 f z) :
    SmoothJetAt c 1 (fun y => shade a b (f y)) z :=
  sj p (h.sm.mono fun g => g.continuousAt) (fun _ => h)

lemma sj_relative (p : a < b) (h : SmoothJetAt c (1+|f z|) f z) :
    SmoothJetAt c 1 (fun y => shade a b (f y)) z :=
  sj p (h.sm.mono fun g => g.continuousAt)
    (fun e => h.mono (by ugrow [e]))

end shade

/-! ### Working windows

We taper profiles in four ways: across beam width in label space;
shortly after launch; beyond the age where we need them;
and (as profile sources) in a small gap at zero elapsed time.
The resulting compact workspaces are called cabins below.
-/

structure Deck where
  K : ℝ
  tw : ℝ
  w : ℝ
  lo : ℝ
  top : ℝ
  pad : ℝ
  gap : ℝ

namespace Deck

section
variable (d : Deck)

def width (z : X) :=
  (z 1 / d.tw) ^ 2 + (rad (sp (sp z)) / d.w) ^ 2

def T (z : X) := Arc.elapsed d.K (z 0)
def weight (z : X) := Arc.pace d.K (z 0)
def rise (z : X) := 8 - (d.T z - d.lo) / d.pad
def age (z : X) := 4 + 10 * (d.T z - d.top)
def gapDepth (z : X) := 9 - d.weight z / d.gap

structure Cabin (q : ℝ) (z : X) : Prop where
  width : d.width z ≤ q
  rise : d.rise z ≤ q
  age : d.age z ≤ q
  gap : d.gapDepth z ≤ q

def gate (a b : ℝ) (z : X) :=
  shade a b (d.width z) * shade a b (d.rise z) *
  shade a b (d.age z) * shade a b (d.gapDepth z)

lemma gate_closed (a b z) : Closed (d.gate a b z) :=
  (((shade.closed ..).mul (shade.closed ..)).mul (shade.closed ..)).mul (shade.closed ..)

lemma time_cont : Continuous d.T := (Arc.continuous _).comp (continuous_apply _)

lemma weight_cont : Continuous d.weight := (Arc.pace_cont _).comp (continuous_apply _)

lemma width_cont : Continuous d.width :=
  (((continuous_apply _).div_const _).pow 2).add
    (((continuous_rad.comp (continuous_sp.comp continuous_sp)).div_const _).pow 2)

lemma rise_cont : Continuous d.rise :=
  continuous_const.sub ((d.time_cont.sub continuous_const).div_const _)

lemma age_cont : Continuous d.age :=
  continuous_const.add (continuous_const.mul (d.time_cont.sub continuous_const))

lemma gap_cont : Continuous d.gapDepth :=
  continuous_const.sub (d.weight_cont.div_const _)

lemma cabin_closed (q) : IsClosed {z | d.Cabin q z} := by
  rw [show {z | d.Cabin q z} = {z | d.width z ≤ q} ∩
      {z | d.rise z ≤ q} ∩ {z | d.age z ≤ q} ∩ {z | d.gapDepth z ≤ q} from Set.ext fun _ =>
    ⟨fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩,fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩⟩]
  exact (((isClosed_le d.width_cont continuous_const).inter
    (isClosed_le d.rise_cont continuous_const)).inter
    (isClosed_le d.age_cont continuous_const)).inter
    (isClosed_le d.gap_cont continuous_const)

/-- Arc endpoints bounding work in cabin 8. -/
def left := Arc.toArc d.K d.lo
def right := Arc.toArc d.K (d.top + 0.4)
def run := 1 + |d.left| + |d.right|

variable {d} {z : X} {a b : ℝ}

lemma Cabin.mono (h : d.Cabin a z) (p : a ≤ b) : d.Cabin b z :=
  ⟨h.width.trans p,h.rise.trans p,h.age.trans p,h.gap.trans p⟩

lemma Cabin.nhds (h : d.Cabin a z) (p : a < b) : ∀ᶠ y in 𝓝 z, d.Cabin b y := by
  filter_upwards [
    d.width_cont.continuousAt.eventually (gt_mem_nhds (h.width.trans_lt p)),
    d.rise_cont.continuousAt.eventually (gt_mem_nhds (h.rise.trans_lt p)),
    d.age_cont.continuousAt.eventually (gt_mem_nhds (h.age.trans_lt p)),
    d.gap_cont.continuousAt.eventually (gt_mem_nhds (h.gap.trans_lt p))]
    with _ w r t g
  exact ⟨w.le,r.le,t.le,g.le⟩

lemma Cabin.gate (h : d.Cabin a z) (p : a < b) : d.gate a b z = 1 := by
  rw [Deck.gate,shade.one p h.width, shade.one p h.rise, shade.one p h.age, shade.one p h.gap]
  simp

lemma cabin_gate (p : a < b) (h : d.gate a b z ≠ 0) : d.Cabin b z := by
  rw [gate] at h
  simp only [ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨w,r⟩,t⟩,g⟩ := h
  exact ⟨(shade.inside p w).le, (shade.inside p r).le, (shade.inside p t).le,
    (shade.inside p g).le⟩

lemma away_gate (p : a < b) (h : ¬d.Cabin b z) : d.gate a b =ᶠ[𝓝 z] 0 := by
  filter_upwards [(d.cabin_closed b).isOpen_compl.mem_nhds h] with y e
  by_contra n
  exact e (cabin_gate p n)

structure Valid (d : Deck) : Prop where
  K : 0 < d.K
  tw : 0 < d.tw
  w : 0 < d.w
  pad : 0 < d.pad
  gap : 0 < d.gap

namespace Valid

variable (v : Valid d)
include v

lemma cabin (q) (z) : d.Cabin q z ↔ d.width z ≤ q ∧
    d.lo + (8-q)*d.pad ≤ d.T z ∧ d.T z ≤ d.top + (q-4)/10 ∧
      (9-q)*d.gap ≤ d.weight z := by
  rw [← sub_le_iff_le_add', ← le_sub_iff_add_le', ← le_div_iff₀ v.pad, ← le_div_iff₀ v.gap]
  constructor
  · rintro ⟨a,b,c,e⟩
    unfold age at c; unfold rise at b; unfold gapDepth at e
    exact ⟨a,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,e⟩
    exact ⟨a,by unfold rise; linarith,by unfold age; linarith,by unfold gapDepth; linarith⟩

lemma span (h : d.Cabin 8 z) : d.lo ≤ d.T z ∧ d.T z ≤ d.top + 0.4 ∧ d.gap ≤ d.weight z := by
  rcases (v.cabin _ _).mp h with ⟨_,a,b,c⟩
  exact ⟨by linarith,by linarith,by linarith⟩

lemma bounds (h : d.Cabin 8 z) : d.left ≤ z 0 ∧ z 0 ≤ d.right := by
  rw [← (Arc.mono v.K).le_iff_le, ← (Arc.mono v.K).le_iff_le (b := d.right)]
  rw [left, right, Arc.exact_time v.K, Arc.exact_time v.K]
  exact ⟨(v.span h).1,(v.span h).2.1⟩

lemma aperture (h : d.width z ≤ 8) :
    |z 1| ≤ 3*d.tw ∧ rad (sp (sp z)) ≤ 3*d.w := by
  unfold width at h
  constructor
  · rw [← div_le_iff₀ v.tw, ← abs_of_pos v.tw, ← abs_div]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (rad (sp (sp z)) / d.w)]
  · rw [← div_le_iff₀ v.w]
    nlinarith [sq_nonneg (z 1 / d.tw)]

lemma limit (h : d.Cabin 8 z) : ‖z‖ ≤ d.run + 3*d.tw + 3*d.w := by
  rcases v.bounds h with ⟨l,r⟩
  rcases v.aperture h.width with ⟨t,w⟩
  have m : |z 0| ≤ d.run := by
    rw [abs_le, run]
    constructor <;> linarith [abs_nonneg d.left, abs_nonneg d.right,
      le_abs_self d.right, neg_abs_le d.left]
  have p := abs_nonneg (z 0)
  have := v.tw; have := v.w
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  cases i using Fin.cases
  · exact le_trans (by simpa using m) (by linarith)
  rename_i j
  cases j using Fin.cases
  · change |z 1| ≤ _
    linarith
  rename_i j
  exact (norm_le_pi_norm (sp (sp z)) j).trans ((norm_le_rad _).trans (by linarith))

lemma compact {a} (p : a ≤ (8:ℝ)) : IsCompact {z | d.Cabin a z} :=
  (isCompact_closedBall 0 _).of_isClosed_subset (d.cabin_closed a)
    (fun _ h => mem_closedBall_zero_iff.mpr (v.limit (Cabin.mono h p)))

end Valid
end

structure Ready (W : Scale) (d : Hy Deck) : Prop where
  valid : Ev d.Valid
  freq : Ev (d.K = W.K)
  tw : d.tw ≐[W.sub] 1
  w : d.w ≐[W.sub] 1
  pad : d.pad ≐[W.sub] 1
  lo : d.lo ≲[W.sub] 1
  top : d.top ≲[W.sub] 1

variable {W : Scale} {d : Hy Deck} {z z' : Hy X}

namespace Ready

variable (h : Ready W d)
include h

lemma pos : Ev (0 < d.K) := h.valid.mono Valid.K

lemma length : d.left ≲[W.sub] 1 ∧ d.right ≲[W.sub] 1 := by
  constructor
  · exact via (filter_all _ => by rw [Deck.left,¡h.freq]) (Arc.cost d.lo h.lo)
  · exact via (filter_all _ => by rw [Deck.right,¡h.freq])
      (Arc.cost (d.top + 0.4) (by ugrow [h.top]))

lemma run : Ev (0 < d.run) ∧ d.run ≐[W.sub] 1 := by unfold Deck.run; ugrow [h.length]

lemma limit (m : Ev (d.Cabin 8 z)) : ‖z‖ ≲[W.sub] 1 := by
  have p : Ev (‖z‖ ≤ d.run + 3*d.tw + 3*d.w) := filter_all _ => (¡h.valid).limit ¡m
  ugrow [p,h.run,h.tw,h.w]

lemma weight (z : Hy X) :
    Ev (0 < d.weight z) ∧ d.weight z ≐[W.sub] (W.K⁻¹ + |d.T z|) := by
  unfold Deck.T Deck.weight
  ugrow [Arc.size (b := W.sub) (z 0) h.pos,h.freq,h.pos,W.K_pos]

lemma time (m : Ev (d.Cabin 8 z)) : d.T z ≲[W.sub] 1 := by
  have p : Ev (d.lo ≤ d.T z ∧ d.T z ≤ d.top + 0.4) :=
    filter_all _ => ⟨((¡h.valid).span ¡m).1, ((¡h.valid).span ¡m).2.1⟩
  ugrow [p,h.lo,h.top]

lemma size (m : Ev (d.Cabin 8 z)) :
    Ev (0 < d.weight z) ∧ d.weight z ≲[W.sub] 1 ∧ W.K⁻¹ ≲[W.sub] d.weight z := by
  ugrow [h.time m,h.weight z,W.K_pos,W.K_sub]

lemma forward (m : Ev (d.Cabin 8 z)) :
    SmoothJetAt W.sub (d.weight z) d.T z ∧ SmoothJetAt W.sub (d.weight z) d.weight z :=
  Arc.forward h.pos ((JAt.id (h.limit m)).apply 0)

lemma width (m : ‖z‖ ≲[W.sub] 1) : SmoothJetAt W.sub 1 d.width z := by
  unfold Deck.width
  simp only [div_pow,rad_sq]
  have j : SmoothJetAt W.sub 1 id z := .id m
  fjgrow [j,m,h.tw,h.w]

lemma gate {a c : ℝ} (p : a < c) (q : c ≤ 8) (z : Hy X) :
    SmoothJetAt W.sub 1 (d.gate a c) z := by
  by_cases m : Ev (d.Cabin 8 z)
  · have t := h.forward m
    have k := h.size m
    have r : SmoothJetAt W.sub 1 d.rise z := by
      unfold rise; jgrow [t.1,k,h.pad,h.lo]
    have u : SmoothJetAt W.sub 1 d.age z := by
      unfold age; jgrow [t.1,k,h.top]
    have v : SmoothJetAt W.sub (1+|d.gapDepth z|) d.gapDepth z := by
      unfold gapDepth; jgrow [t.2]
    unfold Deck.gate
    jgrow [shade.sj_unit p (h.width (h.limit m)), shade.sj_unit p r, shade.sj_unit p u,
      shade.sj_relative p v]
  · exact JAt.zero.congr ((ev_not.mpr m).mono fun g => away_gate p (fun e => g (e.mono q)))

end Ready
end Deck

/-! ### Estimates along short chords -/

section
variable {b : Budget} {A : Hy ℝ}
    {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : Hy (D → E)} {x : Hy D} {u : Hy (E → F)} {p q z : Hy E}

lemma sj_chord (h : SmoothJetAt b A (fun y => f y - g y) x)
    (hf : SmoothJetAt b 1 f x) (hg : SmoothJetAt b 1 g x)
    (k : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → SmoothJetAt b 1 u z) :
    SmoothJetAt b A (fun y => u (f y) - u (g y)) x := by
  have a := hf.comp_left (k _ (.of_forall (left_mem_segment ..)))
  have d := hg.comp_left (k _ (.of_forall (right_mem_segment ..)))
  refine ⟨?_,fun _ => (a.sub d).sm⟩
  simpa only [one_mul] using h.jet.comp_sub hf.jet hg.jet (fun _ s => (k _ s).jet)

lemma via_chord (h : ‖p‖ ≲[b] 1) (g : ‖q‖ ≲[b] 1)
    (k : ∀ z : Hy E, Ev (z ∈ segment ℝ p q) → SmoothJetAt b 1 u z) :
    ‖u p - u q‖ ≲[b] ‖p-q‖ :=
  (sj_chord (D := ℝ) (b := b) (x := 0) (u := u) (f := fun _ => p) (g := fun _ => q)
    (.const' _) (.const h) (.const g) k).val

lemma segment_cost (h : ‖p‖ ≲[b] A) (g : ‖q‖ ≲[b] A)
    (m : Ev (z ∈ segment ℝ p q)) : ‖z‖ ≲[b] A := by
  have a : Ev (‖z‖ ≤ ‖p‖ + ‖q‖) := by
    filter_upwards [m] with _ e
    exact mem_closedBall_zero_iff.mp ((convex_closedBall ..).segment_subset
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right (norm_nonneg q)))
      (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left (norm_nonneg p))) e)
  ugrow [a,h,g]

end

namespace Deck.Ready

variable {W : Scale} {d : Hy Deck} {z z' : Hy X}

lemma perturb (h : Ready W d) {a c : ℝ} (p : a < c) (q : a ≤ 8)
    (m : Ev (d.Cabin a z)) (e : Ev (z' 0 = z 0)) (small : ‖z' - z‖ ≺[W.sub] 1) :
    Ev (d.Cabin c z') := by
  have t := h.limit (m.mono fun v => v.mono q)
  have u : ‖z'‖ ≲[W.sub] 1 := by vgrow! [t,small]
  have k := via_chord (u := d.width) u t (fun _ g => h.width (segment_cost u t g))
  have b : Ev (d.width z' - d.width z ≤ c-a) := by ugrow [k,small,p]
  filter_upwards [m,e,b] with _ r eq g
  have s := r.mono p.le
  refine ⟨by linarith [r.width], ?_, ?_, ?_⟩
  · rw [rise,T,eq]; exact s.rise
  · rw [age,T,eq]; exact s.age
  · rw [gapDepth,Deck.weight,eq]; exact s.gap

end Deck.Ready

end

/-!
# Loading the two profiles

The transport model across the working cabin. We combine the gain argument
with the ray grid estimates; put in all cutoffs and masks, split the
source in two to use two diffraction scales, and pay the Jacobians.
-/

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- L² envelope for radial measure. -/
abbrev Manifest (R : Hy (X → ℝ)) (P : Hy X → Hy ℝ → Prop) : Prop :=
  Major volume (fun (x : Hy X) (M : Hy ℝ) => P x (M * R x * √(R x)))

inductive Leg
| near
| far

namespace Leg

/-- Smooth split at scale D. -/
def cut (j : Leg) (D r : ℝ) :=
  match j with
  | .near => shade 1 2 (r/D)
  | .far => 1 - shade 1 2 (r/D)

/-- Wider cutoff in the case where we need locality of the extended
angular operator. -/
def guard (j : Leg) (D r : ℝ) :=
  match j with
  | .near => shade 2 4 (r/D)
  | .far => 1

lemma total (D r) : near.cut D r + far.cut D r = 1 :=
  add_sub_cancel ..

lemma guard_closed (j : Leg) (D r) : Closed (j.guard D r) := by
  cases j
  · exact shade.closed ..
  · exact ⟨zero_le_one,le_rfl⟩

lemma guard_eq {j : Leg} {D r} (m : j.cut D r ≠ 0) : j.guard D r = 1 := by
  cases j
  · exact shade.one (by norm_num) (shade.inside (by norm_num) m).le
  · rfl

lemma guard_small {D r} (p : 0 < D) (m : near.guard D r ≠ 0) : r < 4*D :=
  (div_lt_iff₀ p).mp (shade.inside (by norm_num) m)

lemma far_large {D r} (p : 0 < D) (m : far.cut D r ≠ 0) : D < r := by
  by_contra! b
  exact m (sub_eq_zero.mpr (shade.one (by norm_num) ((div_le_one p).mpr b)).symm)

variable {b : Budget} {D : Hy ℝ} {r : Hy (X → ℝ)} {z : Hy X}

lemma cut_sj (j : Leg) (q : SmoothJetAt b (r z) r z) :
    SmoothJetAt b 1 (fun y => j.cut D (r y)) z := by
  have g := shade.sj_relative (c := b) (z := z) (f := fun y => r y / D)
    (by norm_num : (1:ℝ) < 2) (by jgrow [q])
  cases j
  · exact g
  · exact (JAt.const (by ugrow [])).sub g

lemma guard_sj (j : Leg) (q : SmoothJetAt b (r z) r z) :
    SmoothJetAt b 1 (fun y => j.guard D (r y)) z := by
  cases j
  · exact shade.sj_relative (f := fun y => r y / D) (by norm_num) (by jgrow [q])
  · exact .const (by ugrow [])

end Leg

/-- Splitting scale. -/
def stem (W : Scale) (s : Hy ℝ) : Hy ℝ := W.a^2 / s^2

/-- L² cost for the second angular derivative. -/
def Leg.mass (j : Leg) (W : Scale) (s : Hy ℝ) : Hy ℝ :=
  match j with
  | .near => W.a^2 / s^12
  | .far => 1

lemma Fine.budget {W : Scale} {s : Hy ℝ} (p : Fine W s) (j : Leg) :
    ProfileBudget W s (j.mass W s) :=
  ⟨p, by cases j <;> simp only [Leg.mass] <;> ugrow [p.info]⟩

structure Cargo (I : Type) where
  d : Deck
  n : Net
  D : ℝ
  coeff : X → I → ℝ
  w : X → I → ℝ
  R : X → ℝ

namespace Cargo

variable {I : Type} [Fintype I]

open Damp

section
variable (c : Cargo I) (j : Leg)

def Foot (x : X) : Prop := ∃ z, c.d.Cabin 6 z ∧ c.n.go z = x

def mask (z : X) :=
  c.d.gate 5.5 6 z * j.guard c.D (c.d.weight z)

omit [Fintype I] in
lemma mask_closed (z) : Closed (c.mask j z) :=
  (c.d.gate_closed ..).mul (Leg.guard_closed ..)

def ratio (z : X) :=
  -(c.d.gate 5 5.25 z * j.cut c.D (c.d.weight z) * (c.d.weight z)^2) /
    (2 * c.n.P z 1 0)

/-- Source on the arc. -/
def f (z : X) := c.ratio j z * (c.coeff (c.n.go z) ⬝ᵥ c.w (c.n.go z))

/-- Transport profile. -/
def Y := primitive c.d.run (c.f j)

variable {c j} {z : X}

omit [Fintype I] in
lemma mask_inside (m : z ∈ tsupport (c.mask j)) : c.d.Cabin 6 z := by
  refine closure_minimal ?_ (c.d.cabin_closed 6) m
  intro y n
  change _ * _ ≠ 0 at n
  exact Deck.cabin_gate (by norm_num) (mul_ne_zero_iff.mp n).1

omit [Fintype I] in
lemma mask_small (p : 0 < c.D) (m : z ∈ tsupport (c.mask .near)) :
    c.d.weight z ≤ 4*c.D := by
  refine closure_minimal ?_ (isClosed_le c.d.weight_cont continuous_const) m
  intro y n
  change _ * _ ≠ 0 at n
  exact (Leg.guard_small p (mul_ne_zero_iff.mp n).2).le

lemma origin (m : c.f j z ≠ 0) : c.d.Cabin 5.25 z ∧
    j.cut c.D (c.d.weight z) ≠ 0 ∧ c.w (c.n.go z) ≠ 0 := by
  unfold f ratio at m
  have e : c.w (c.n.go z) ≠ 0 := by intro e; simp [e] at m
  simp only [ne_eq,mul_eq_zero,div_eq_zero_iff,neg_eq_zero,not_or] at m
  exact ⟨Deck.cabin_gate (by norm_num) m.1.1.1.1,m.1.1.1.2,e⟩

lemma footprint (m : c.Y j z ≠ 0) :
    ∃ τ ≤ z 0, c.f j (tx τ (sp z)) ≠ 0 := by
  obtain ⟨s,p,n⟩ := CS.footprint _ _ _ m
  have : 0 ≤ c.d.run*s := mul_nonneg (by unfold Deck.run; positivity) p.1
  refine ⟨z 0 - c.d.run*s, by linarith, ?_⟩
  convert n using 2
  congr 1
  ext i
  cases i using Fin.cases <;> simp [e₀]
  rfl

lemma mask_eq (m : c.f j z ≠ 0) : c.mask j z = 1 := by
  obtain ⟨k,e,_⟩ := origin m
  rw [mask, (k.mono (by norm_num)).gate (by norm_num), Leg.guard_eq e,mul_one]

lemma porch (m : z ∈ tsupport (c.f j)) : c.d.Cabin 6 z :=
  closure_minimal (fun _ p => (origin p).1.mono (by norm_num)) (c.d.cabin_closed _) m

lemma Y_width (m : z ∈ tsupport (c.Y j)) : c.d.width z ≤ 5.25 := by
  apply closure_minimal _ (isClosed_le c.d.width_cont continuous_const) m
  intro y n
  obtain ⟨τ,_,p⟩ := footprint n
  exact (origin p).1.width

lemma transport (k : CS (c.f j)) (v : c.d.Valid) (e : z 0 ≤ c.d.right) :
    pd 0 (c.Y j) z = c.f j z := by
  rw [Y,k.primitive_source,delay]
  suffices c.f j (z - c.d.run • e₀) = 0 by rw [this,sub_zero]
  by_contra n
  have p := (v.bounds ((origin n).1.mono (by norm_num))).1
  simp [e₀,Deck.run] at p
  linarith [neg_abs_le c.d.left, le_abs_self c.d.right]

/-- Profile constant along every cylinder at small pace. -/
lemma calm (k : CS (c.f j)) (v : c.d.Valid)
    (gap : ∀ y, c.d.weight y ≤ c.d.weight z → y 0 ≤ c.d.right ∧ c.f j y = 0) :
    c.Y j z = c.Y j (tx 0 (sp z)) := by
  have h : CS (c.Y j) := k.ran ..
  have g (t) (p : t ∈ Set.uIcc 0 (z 0)) : HasDerivAt (fun t => c.Y j (tx t (sp z))) 0 t := by
    have s : HasDerivAt (fun t => tx t (sp z)) e₀ t := by
      refine ((hasDerivAt_id' t).tx (hasDerivAt_const t (sp z))).congr_deriv ?_
      ext i; cases i using Fin.cases <;> simp [e₀]
    have a : |t| ≤ |z 0| := by
      rw [abs_le]
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans p.1,
        p.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    obtain ⟨r,e⟩ := gap (tx t (sp z))
      (div_le_div_of_nonneg_right (Real.cosh_le_cosh.mpr a) v.K.le)
    exact ((h.diff _).hasFDerivAt.comp_hasDerivAt t s).congr_deriv
      ((transport k v r).trans e)
  apply sub_eq_zero.mp
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt g intervalIntegrable_const).symm

end

/-- Conditions on the working cabin. -/
structure Loaded (W : Scale) (s : Hy ℝ) (c : Hy (Cargo I)) : Prop where
  price : Fine W s
  ready : Deck.Ready W c.d
  split : Ev (c.D = stem W s)
  grid (z : Hy X) : Ev (c.d.Cabin 6 z) →
    ∃ l : Loupe W.sub, Grid W s (c.d.weight z) l c.n z (c.n.go z)
  weight (z : Hy X) : Ev (c.d.Cabin 6 z) →
    Ev (0 < c.R (c.n.go z)) ∧ c.R (c.n.go z) ≐[W.sub] c.d.weight z
  coeff (z : Hy X) : Ev (c.d.Cabin 6 z) → SmoothJetAt W.sub 1 (c.coeff ∘ c.n.go) z
  smooth : Ev (ContDiff ℝ ∞ c.w)
  level : Manifest c.R fun x => Level W s (c.R x) (c.n.g x) x c.w

namespace Loaded

variable {W : Scale} {s : Hy ℝ} {c : Hy (Cargo I)}
    (r : Loaded W s c) (j : Leg) {z : Hy X}
include r

lemma D_pos : Ev (0 < c.D) := by
  have h := r.split
  unfold stem at h
  ugrow [h,r.price.info]

private lemma mask_sj (z : Hy X) : SmoothJetAt W.sub 1 (c.mask j) z := by
  by_cases m : Ev (z ∈ tsupport (c.mask j))
  · have h := r.ready.forward (m.mono fun g => (mask_inside g).mono (by norm_num))
    unfold mask
    jgrow [r.ready.gate (by norm_num : (5.5:ℝ)<6) (by norm_num) z, j.guard_sj (D := c.D) h.2]
  · exact JAt.zero.congr ((ev_not.mpr m).mono notMem_tsupport_iff_eventuallyEq.mp)

private lemma mask_fill : Ev (∀ z ∈ tsupport (c.f j), c.mask j z = 1) := by
  have h : Ev (Continuous (c.mask j)) :=
    (ev_forall.mpr (fun z => (r.mask_sj j z).sm)).mono fun g =>
      continuous_iff_continuousAt.mpr fun z => (g z).continuousAt
  exact h.mono fun g z m =>
    closure_minimal (fun _ => mask_eq) (isClosed_eq g continuous_const) m

private lemma masked (e : Ev (z ∈ tsupport (c.f j))) : Ev (z ∈ tsupport (c.mask j)) := by
  filter_upwards [r.mask_fill j,e] with _ g m
  exact subset_tsupport _ (show c.mask j z ≠ 0 from by rw [g z m]; norm_num)

private lemma local_cost (m : Ev (z ∈ tsupport (c.mask j))) :
    c.d.weight z ≲[W.sub] j.mass W s ∧
      ((1 ≲[W.sub] j.mass W s) ∨ c.d.weight z ≲[W.sub] j.mass W s * s^8) := by
  have a := r.ready.size (m.mono fun g => (mask_inside g).mono (by norm_num))
  cases j
  · have h : Ev (c.d.weight z ≤ 4*(W.a^2/s^2)) := by
      filter_upwards [r.split,r.D_pos,m] with _ e p t
      simpa only [e,stem] using mask_small p t
    simp only [Leg.mass]
    constructor
    · ugrow [h,a,r.price.info]
    · right; ugrow [h,a,r.price.info]
  · exact ⟨a.2.1,.inl (by simp only [Leg.mass]; ugrow [])⟩

private lemma ratio_sj (m : Ev (c.d.Cabin 6 z)) :
    SmoothJetAt W.sub (c.d.weight z) (c.ratio j) z := by
  obtain ⟨_,g⟩ := r.grid z m
  have t := (r.ready.forward (m.mono fun g => g.mono (by norm_num))).2
  have co := g.symbol.cost 1 0
  simp only [pitch, ↓reduceIte, ite_eq_right (by decide : (0 : Fin 4) ≠ 1), mul_one] at co
  unfold ratio
  jgrow [t,j.cut_sj (D := c.D) t,r.ready.gate (by norm_num : (5:ℝ) < 5.25) (by norm_num) z,
    co,g.symbol.lead,g.size]

lemma cs : Ev (CS (c.f j)) := by
  have sm (z : Hy X) : Ev (ContDiffAt ℝ ∞ (c.f j) z) := by
    by_cases m : Ev (c.d.Cabin 6 z)
    · obtain ⟨_,g⟩ := r.grid z m
      filter_upwards [g.go.sm,r.smooth,(r.coeff z m).sm,(r.ratio_sj j m).sm] with _ a b k p
      exact p.mul (((FCalc.dot (i := I)).contDiff.contDiffAt.comp z k).clm_apply (b.contDiffAt.comp z a))
    · filter_upwards [ev_not.mpr m] with _ g
      have n : z ∉ tsupport (c.f j) := fun e => g (porch e)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp n)
  filter_upwards [ev_forall.mpr sm,r.ready.valid] with _ k v
  exact ⟨contDiff_iff_contDiffAt.mpr k,(v.compact (by norm_num : (6:ℝ) ≤ 8)).of_isClosed_subset
    (isClosed_tsupport _) (fun _ => porch)⟩

omit r in
private lemma det_ne {b : Budget} {r d : Hy ℝ} (p : Ev (0 < r))
    (h : r ≲[b] d) : Ev (d ≠ 0) := by ugrow [p,h]

private lemma housing :
    Ev (JacRegular c.n.go {z | c.d.Cabin 6 z} ∧
      IsCompact {x | c.Foot x} ∧ JacRegular c.n.back {x | c.Foot x}) := by
  have k : Ev (∀ z, c.d.Cabin 6 z →
      c.n.back (c.n.go z) = z ∧
      (DifferentiableAt ℝ c.n.go z ∧ (jacmat c.n.go z).det ≠ 0) ∧
      DifferentiableAt ℝ c.n.back (c.n.go z) ∧ (jacmat c.n.back (c.n.go z)).det ≠ 0) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun m => ?_
    obtain ⟨_,g⟩ := r.grid z m
    filter_upwards [g.rev,g.cd,g.cd',det_ne (by ugrow [g.size]) g.jac.1.2,
      det_ne (by ugrow [g.size]) g.jac.2.2] with _ a b k e d
    exact ⟨a,⟨b.differentiableAt (by decide),e⟩,k.differentiableAt (by decide),d⟩
  filter_upwards [k,r.ready.valid] with _ h v
  have left : Set.LeftInvOn c.n.back c.n.go {z | c.d.Cabin 6 z} :=
    fun z m => (h z m).1
  have box := v.compact (by norm_num : (6:ℝ) ≤ 8)
  have b := box.image_of_continuousOn (f := c.n.go)
    (fun z m => (h z m).2.1.1.continuousAt.continuousWithinAt)
  refine ⟨⟨box.measurableSet,left.injOn,fun z m => (h z m).2.1.1,fun z m => (h z m).2.1.2⟩,
    b,b.measurableSet,left.rightInvOn_image.injOn,?_,?_⟩
  · rintro _ ⟨z,m,rfl⟩; exact (h z m).2.2.1
  · rintro _ ⟨z,m,rfl⟩; exact (h z m).2.2.2

lemma compact : Ev (IsCompact {x | c.Foot x}) := r.housing.right.left

private lemma local_bound {M : Hy ℝ} (e : Ev (z ∈ tsupport (c.f j)))
    (q : Level W s (c.d.weight z) (c.n.g (c.n.go z)) (c.n.go z) c.w M) :
    Bound W s (j.mass W s) c.n.P (c.f j) z M := by
  have m := e.mono porch
  have a := r.local_cost j (r.masked j e)
  obtain ⟨_,g⟩ := r.grid z m
  apply g.patch.bound (c := fun z => c.ratio j z • FCalc.dot (c.coeff (c.n.go z)))
    (r.price.budget j) (r.smooth.mono fun t => (t.of_le (by decide)).contDiffAt)
    q _ (.of_forall .rfl) a.1 a.2
  exact ((r.ratio_sj j m).smul ((r.coeff z m).map (FCalc.dot (i := I)))).mono (by ugrow [])

omit r in
private lemma reset {x : Hy X} {ρ M N : Hy ℝ} (a : Level W s (c.R x) (c.n.g x) x c.w M)
    (e : ρ ≲[W.sub] c.R x) (g : M ≲[W.sub] N) :
    Level W s ρ (c.n.g x) x c.w N := by
  rcases a with ⟨b,c,d,t,u⟩
  exact ⟨by ugrow [b,g],by ugrow [c,e,g],by ugrow [d,e,g],by ugrow [t,e,g],by ugrow [u,e,g]⟩

omit r in
private lemma bound_off (M : Hy ℝ) (n : Ev (z ∉ tsupport (c.f j))) :
    Bound W s (j.mass W s) c.n.P (c.f j) z M := by
  have e := n.mono notMem_tsupport_iff_eventuallyEq.mp
  have h : Ev (hess (c.f j) z = 0) := by
    filter_upwards [e] with _ g; rw [hess_germ g]; exact congrArg Prod.snd j2_zero
  constructor
  · exact via (y := 0) (filter_all _ => (¡e).eq_of_nhds) (by ugrow [])
  · intro i
    exact via (y := 0) (filter_all _ => by rw [(¡e).pd_eq,pd_zero]) (by ugrow [])
  · intro i k
    exact via (y := 0) (filter_all _ => congrFun (congrFun ¡h i) k) (by ugrow [])
  · exact via (y := 0) (filter_all _ => by rw [¡h]; simp [boxJet]) (by ugrow [])

private lemma system : System W s (j.mass W s) c.n.P (c.f j) (c.mask j) := by
  refine ⟨r.cs j,r.mask_sj j,.of_forall (mask_closed _ _),r.mask_fill j,?_,?_⟩
  · intro z m
    obtain ⟨_,g⟩ := r.grid z (m.mono mask_inside)
    exact ⟨_,(r.local_cost j m).1,g.symbol⟩
  · majorize [Major.jacobian r.level r.housing.left] with z M h
    by_cases e : Ev (z ∈ tsupport (c.f j))
    · have m := e.mono porch
      obtain ⟨_,g⟩ := r.grid z m
      apply r.local_bound j e
      refine reset (h m) (r.weight z m).2.2 ?_
      ugrow [r.weight z m,g.size,g.jac.1]
    · exact bound_off j M (ev_not.mpr e)

/-- Profile estimates in the cabin. -/
lemma rate : Major volume (Rate W s (j.mass W s) (c.Y j)) :=
  Travel.rate (r.price.budget j)
    ((r.system j).gain (r.price.budget j) (r.ready.run.1.mono le_of_lt) r.ready.run.2)

omit r in
private lemma rate_reset {z' : Hy X} {M N : Hy ℝ} (e : Ev (z' = z))
    (a : Rate W s (j.mass W s) (c.Y j) z' M) (g : M ≲[W.sub] N) :
    Rate W s (j.mass W s) (c.Y j) z N := by
  have shift {f : Hy (X → ℝ)} {B D : Hy ℝ} (h : f z' ≲[W.sub] B) (k : B ≲[W.sub] D) :
      f z ≲[W.sub] D :=
    via (filter_all _ => congrArg f (¡e).symm) (h.trans k)
  refine ⟨shift a.val ?_,fun i w => shift (a.d i w) ?_,shift a.ph g,
    fun i k w d => shift (a.h2 i k w d) ?_,fun i w => shift (a.mixed i w) ?_,
    shift a.ph2 ?_,shift a.anchor g⟩ <;> ugrow [g]

/-- The same profile estimates landing on spacetime. -/
lemma landed : Manifest c.R fun (x : Hy X) (M : Hy ℝ) => ∀ z : Hy X,
    Ev (c.d.Cabin 6 z) → Ev (c.n.go z = x) → Rate W s (j.mass W s) (c.Y j) z M := by
  majorize [Major.jacobian (r.rate j) r.housing.right.right] with x M h
  intro z m e
  change Ev (c.n.go z = x) at e
  obtain ⟨_,g⟩ := r.grid z m
  have q : Ev (c.n.back x = z ∧ c.R x = c.R (c.n.go z) ∧
      (jacmat c.n.back x).det = (jacmat c.n.back (c.n.go z)).det) :=
    filter_all _ => by rw [← ¡e]; exact ⟨¡g.rev,rfl,rfl⟩
  refine rate_reset j q.left (h (filter_all _ => ⟨_,¡m,¡e⟩)) ?_
  ugrow [q.right,r.weight z m,g.size,g.jac.2]

end Loaded
end Cargo

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {b : Budget} {t A : Hy ℝ} {x : Hy E} {y : Hy F} {z : Hy G}

/-- Small-step composition. -/
structure Step (b : Budget) (t : Hy ℝ) (x : Hy E) (y : Hy F)
    (f : Hy (E → F)) : Prop where
  eq : Ev (f x = y)
  move : SmoothJetAt b t (fun a => f a - y) x

namespace Step

variable {f : Hy (E → F)} {g : Hy (F → G)}

lemma into (s : Step b t x y f) (r : t ≲[b] 1)
    (k : SmoothJetAt b A g y) : SmoothJetAt b A (g ∘ f) x := by
  refine (k.congr_point (s.eq.mono Eq.symm)).comp_centered ?_
  exact (s.move.mono r).congr (filter_all _ => by rw [¡s.eq])

lemma tendsto (s : Step b t x y f) : Ev (Tendsto f (𝓝 x) (𝓝 y)) := by
  filter_upwards [s.move.sm,s.eq] with _ c e
  simpa only [sub_add_cancel,e] using (c.continuousAt.add_const y).tendsto

lemma comp [CompleteSpace G] (s : Step b t x y f) (r : t ≲[b] 1)
    (k : SmoothJetAt b 1 g y) : Step b t x (g y) (g ∘ f) := by
  have m : SmoothJetAt b 1 (fun a => g (y+a)) 0 :=
    JAt.comp_add_left y (by simpa using k)
  refine ⟨filter_all _ => congrArg g ¡s.eq, ?_⟩
  have v : SmoothJetAt b t (fun a => g (y + (f a-y)) - g (y+0)) x := by
    refine sj_chord (f := fun a => f a - y) (g := fun _ => 0) (u := fun a => g (y+a))
      (by simpa using s.move) (s.move.mono r) .zero (fun _ e => m.congr_point ?_)
    filter_upwards [s.eq,e] with _ t p
    symm; simpa [t] using p
  simpa only [Function.comp_def, add_zero, add_sub_cancel] using v

lemma radial (b : Budget) (t : Hy ℝ) (y : Hy F) :
    Step b t 0 y (fun a => y + t • a) := by
  constructor
  · exact .of_forall (by intro; simp)
  · simp only [add_sub_cancel_left]
    jgrow [sj_id_zero F]

lemma via_mag {f : Hy (E → X)} {y : Hy X} {g : Hy (X → G)}
    (s : Step b t x y f) (m : Ev (t ≠ 0)) (h : Magnify b t t y A g) :
    SmoothJetAt b A (g ∘ f) x :=
  Magnify.via h m m s.eq (s.move.apply 0) (.pi fun i => s.move.apply i.succ)

lemma via_slow {f : Hy (E → X)} {y : Hy X} {g : Hy (X → ℝ)}
    (s : Step b t x y f) (m : Ev (t ≠ 0)) (h : Damp.Slow b t A g) :
    SmoothJetAt b A (g ∘ f) x := by
  have n : SmoothJetAt b 1 (fun a => t⁻¹ • (f a-y)) x := by jgrow [s.move]
  apply (n.comp_left ((h y).congr_point (filter_all _ => by rw [¡s.eq]; simp))).congr
  exact filter_all _ => .of_forall fun a => by
    dsimp only [Function.comp_apply]
    rw [smul_inv_smul₀ ¡m,add_sub_cancel]

end Step
end

namespace Cargo.Loaded
open Damp

variable {I : Type} [Fintype I] {W : Scale} {s A : Hy ℝ} {c : Hy (Cargo I)}

/-- Using also the crude estimates on w for demodulation. -/
lemma slow (r : Loaded W s c) (j : Leg)
    (k : ∀ x : Hy X, Magnify W.sub (h W) (h W) x A c.w) :
    Slow W.sub (h W) A (c.Y j) := by
  refine Slow.primitiveBound ?_ (r.cs j) r.ready.run.2.1
  intro z
  have d := Step.radial W.sub (h W) z
  have q : h W ≲[W.sub] 1 := by ugrow [r.price.info]
  by_cases m : Ev (c.d.Cabin 6 z)
  · obtain ⟨_,g⟩ := r.grid z m
    have p := (d.comp q g.go).via_mag (by ugrow [r.price.info]) (k _)
    unfold Cargo.f
    have a := d.into q (r.ratio_sj j m)
    have b := d.into q (r.coeff z m)
    simp only [Function.comp_def] at a b p
    fjgrow [a,b,p,g.size]
  · refine JAt.zero.congr ?_
    filter_upwards [d.tendsto,ev_not.mpr m] with _ t n
    exact (notMem_tsupport_iff_eventuallyEq.mp (fun k => n (Cargo.porch k))).comp_tendsto t

end Cargo.Loaded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel
