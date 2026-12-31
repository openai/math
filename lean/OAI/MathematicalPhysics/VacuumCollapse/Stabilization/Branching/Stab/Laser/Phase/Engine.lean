module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Tiling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Common setup for the phase-shift estimate

Here we put both the arena (periodic version) and chamber repair
problems into one format. Work on a cylinder, with smooth geometry
even outside the region of interest. This will be useful when
constructing the shift by a transport equation and obtaining
weighted L² bounds for it; no inner lateral boundary in conservation
arguments.

Also: `shift`, classical existence for the once-for-all damped
transport equation on a full slab, respecting support and periodicity.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open _root_.Filter _root_.Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {ι : Type} [Fintype ι]

@[expose] public section

def Zone.base : Zone → Set (V 3)
  | .torus => univ
  | .chamber R _ => Residual.ball R

def Zone.area (z : Zone) := slab z.base

lemma Zone.box_sub (z : Zone) (a b : ℝ) : z.box a b ⊆ z.area a b := by
  cases z with
  | torus => exact fun x hx => ⟨hx.1, trivial⟩
  | chamber => exact subset_rfl

/-- Require the transverse curvature bound on the torus only. -/
def Zone.strict : Zone → Prop
  | .torus => True
  | .chamber .. => False

structure Engine (ι : Type) where
  a : ℝ
  b : ℝ
  ε : ℝ
  σ : V 4 → ℝ
  meter : RayMeter
  n : V 4 → V 4
  P : Coeff ι
  g : Glass ι
  A : V 4 → Mat 4 4
  u : Field ι
  T : Set (V 4)

namespace Engine

def screen (p : V 4) : Mat 4 4 := 1 - (p ⬝ᵥ p)⁻¹ • Matrix.vecMulVec p p

/-- Torus choice. Anisotropy handles shear despite bounded transverse curvature. -/
def torusMeter (h : ℝ) (g : Glass ι) : RayMeter :=
  ⟨0, fun x => 1 + h^12 • screen (grad g.φ x)⟩

abbrev here (d : Engine ι) (z : Zone) := z.area d.a d.b
abbrev cell (d : Engine ι) (z : Zone) := z.box d.a d.b

def op (d : Engine ι) (u : Field ι) (x : V 4) : ι → ℝ :=
  boxJet (d.A x) (hess u x)

/-- Edge collar (outer wall or inner rim). -/
def edge (d : Engine ι) (z : Zone) (δ : ℝ) (x : V 4) : Prop :=
  z.collar δ x ∨ |d.σ x| ≤ 1 / 4

def dt : V 4 := Pi.single 0 1

/-- The preferred covector `n` is a blend of time and an outflowing normal. -/
def Blend (n : Hy (V 4)) (A : Hy (Mat 4 4)) : Prop :=
  Ev (n = dt) ∨ ∃ (m : Hy (V 4)) (t : Hy ℝ),
    Outflow A m ∧ (‖m‖ ≲ 1) ∧ Ev (t ∈ Icc 0 1 ∧ n = t • m + (1 - t) • dt)

/-- Conditions at one point. -/
structure Site (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι))
    (x : Hy (V 4)) : Prop where
  rim : JetAt .base 2 1 d.σ x
  helm : JetAt .base 2 1 d.n x
  cdn : Ev (ContDiffAt ℝ 5 d.n x)
  outer : Ev (z.collar δ x → d.n x = grad Phase.outer x)
  inner : Ev (|d.σ x| ≤ 1 / 4 → d.n x = grad d.σ x)
  edge : Ev (d.edge z δ x) → 1 ≲ ‖sp (d.n x)‖
  lip : JetAt .base 1 1 d.A x
  normalized : Ev (d.A x 0 0 = -1)
  geo : Geometry s (d.A x) d.g x z.strict
  blend : Ev (d.g.r x < 5) → Sound (d.A x) ∧ Blend (d.n x) (d.A x)
  torus : z = .torus → Ev (d.meter = torusMeter (H s) d.g)
  chamber : z ≠ .torus → Ev (d.g.r x < 5) → Lease s d.meter (ray d.g) d.ε x

/-- Bottom and rim conditions. -/
structure Cold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Engine ι) (D : Set (V 4)) (f : V 4 → E) : Prop where
  init : ∀ x ∈ D, x 0 = d.a → j1 f x = 0
  off : ∀ x ∈ D, d.σ x < 0 → f x = 0

/-- Conventions in the torus case. -/
structure Repeats (d : Engine ι) : Prop where
  age : d.meter.age = 0
  frame : Periodic d.meter.frame
  σ : d.σ = fun _ => 2
  n : d.n = fun _ => dt
  A : Periodic d.A
  g : d.g.Repeats
  u : Periodic d.u

structure Ready (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) : Prop where
  width : 0 < δ
  lt : Ev (d.a < d.b)
  swift : z = .torus → Swift s d.ε
  slow : z ≠ .torus → d.ε ≲ 1
  site : ∀ x : Hy (V 4), Ev (x ∈ d.here z) → Site s z δ d x
  per : z = .torus → Ev d.Repeats
  cd : Ev (∀ x ∈ d.here z, ContDiffAt ℝ 6 d.u x)
  cold : Ev (d.Cold (d.here z) d.u)
  bill : Pay d.ε (d.cell z) (j1 d.u) 1
  wave : Pay d.ε (d.cell z) (d.op d.u) 1
  compact : Ev (IsCompact d.T)
  sub : Ev (d.T ⊆ d.cell z)
  early : z ≠ .torus → Ev (∀ x ∈ d.T, x 0 ≤ d.b - 1)
  carrier : Ev (∀ x ∈ d.T, ContDiffAt ℝ 2 d.g.B x)
  powered : ∀ x : Hy (V 4), Ev (x ∈ d.T ∧ 0 ≤ d.σ x) →
    Ev (d.A x = (d.P x).a) ∧ Substrate d.P x ∧ Power s d.P d.g x

structure Output (s : Scale) (z : Zone) (d : Hy (Engine ι))
    (v : Hy (Field ι)) : Prop where
  cd : Ev (∀ x ∈ d.T, ContDiffAt ℝ 2 v x)
  per : Ev (z.repeats v)
  cold : Ev (d.Cold d.T v)
  off : Ev (∀ x ∈ d.T, d.g.B x = 0 → v x = 0)
  small : Tiny d.ε d.T v 1
  bill : Pay d.ε d.T (j1 v) s.K
  error : Tiny d.ε d.T (defect s.K d.P d.g d.u v) 1

def Works : Prop :=
  ∀ {ι : Type} [Fintype ι] {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)},
    Ready s z δ d → ∃ v : Hy (Field ι), Output s z d v

end Engine

lemma Outflow.copy {A B : Hy (Mat 4 4)} {m : Hy (V 4)}
    (o : Outflow A m) (e : Ev (B = A)) : Outflow B m :=
  ⟨(filter_all _ => ¡e ▸ ¡o.timelike),
   o.margin.congr (.of_forall rfl) (e.mono fun e => by rw [e]),
   (filter_all _ => ¡e ▸ ¡o.sign)⟩

lemma cut (a b : Hy ℝ) : Ev (a ≤ b) ∨ Ev (b < a) :=
  ev_or.mp (.of_forall (le_or_gt ..))

lemma hLarge (s : Scale) : 1 ≺ H s := by unfold H; ugrow [s.K_sub,s.K_pos]

lemma hFacts (s : Scale) :
    (1 ≺ H s) ∧ Ev (0 < H s ∧ (H s)^100000 = s.K ∧ (H s)^(-12500 : ℝ) = small s) := by
  refine ⟨hLarge s,s.K_pos.mono fun p => ?_⟩
  unfold H small
  refine ⟨Real.rpow_pos_of_pos p _,?_,?_⟩
  · rw [← Real.rpow_mul_natCast (le_of_lt p)]
    norm_num
  · rw [← Real.rpow_mul p.le]
    congr 1; norm_num

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {A : Hy ℝ} {f : Hy (V 4 → ℝ)} {g : Hy (V 4 → E)} {x : Hy (V 4)}

lemma jetK (a : E) : JetAt .base k 1 (fun _ => a) x := .const (.const _)

lemma jetS (hf : JetAt .base k 1 f x) (hg : JetAt .base k A g x) :
    JetAt .base k A (fun y => f y • g y) x :=
  (hf.smul hg (.const _)).mono (by simp only [one_mul]; exact .rfl)

end

lemma dot_split (u v : V 4) : u ⬝ᵥ v = u 0 * v 0 + sp u ⬝ᵥ sp v := Fin.sum_univ_succ _

lemma outer_grad {x : V 4} (p : 0 < outer x) :
    grad outer x = tx 0 (dir (sp x)) := by
  have h (v : V 4) : grad outer x ⬝ᵥ v = tx 0 (dir (sp x)) ⬝ᵥ v := by
    have n : spCLM 3 x ≠ 0 := rad_pos_iff.mp p
    rw [grad_dot,dot_split]
    change fderiv ℝ (rad ∘ spCLM 3) x v = _
    rw [fderiv_comp x (differentiableAt_rad n) (spCLM 3).differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, fderiv_rad n]
    simp; rfl
  funext i
  simpa only [dotProduct_single, mul_one] using h (Pi.single i 1)

lemma rad_eqv {n : ℕ} (u : Hy (V n)) : rad u ≐ ‖u‖ := by
  have h : Ev (‖u‖ ≤ rad u ∧ rad u ≤ √n * ‖u‖) :=
    .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [h]

lemma outer_grad_lower {x : Hy (V 4)} (p : Ev (0 < outer x)) :
    1 ≲ ‖sp (grad outer x)‖ := by
  have h : Ev (rad (sp (grad outer x)) = 1) := p.mono fun p => by
    rw [outer_grad p, sp_tx, rad_dir (rad_pos_iff.mp p)]
  ugrow [rad_eqv (sp (grad outer x)), h]

lemma outer_eqv (x : Hy (V 4)) : outer x ≐ ‖sp x‖ := rad_eqv _

lemma outer_jet {x : Hy (V 4)} (h : outer x ≐ 1) (m : ℕ) :
    JetAt .base m 1 outer x := by
  have b : ‖sp x‖ ≲ 1 := by ugrow [h,outer_eqv x]
  obtain ⟨y,l⟩ := has_limit b
  have n : y ≠ 0 := by
    rintro rfl
    have u : Near (𝓝 0) (outer x) := by simpa [outer] using l.map continuous_rad.continuousAt
    exact (near_zero_iff.mp u) h.2
  exact (JetAt.of_clm (L := spCLM 3) (.const _) (Budget.bound_base.mpr b)).comp_left
    (JetAt.of_near (contDiffAt_rad n) l) (.const _)

lemma jet1 (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {x : Hy (V 4)} {A : Hy ℝ}
    (h : JetAt .base (m+1) A f x) : JetAt .base m A f x :=
  h.of_le (.of_forall (Nat.le_succ m))

lemma jet_up {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {x : Hy (V 4)} {A : Hy ℝ}
    (c : Ev (ContDiffAt ℝ 2 f x)) (b : ‖f x‖ ≲ A)
    (h : JetAt .base 1 A (grad f) x) : JetAt .base 2 A f x := by
  refine jet_of_j2 c ?_
  have b1 : ‖j1 f x‖ ≲[Budget.base] A := (Budget.bound_base.mpr b).max h.val
  have b2 : JetAt .base 0 A (hess f) x :=
    JetAt.pi fun i => JetAt.pi (p := fun y => hess f y i) fun j =>
      (h.apply j).pd i
  exact Budget.bound_base.mp (b1.max b2.val)

end

open Engine

public theorem Engine.Works.amend (w : Works) : CanAmend := by
  intro ι inst s a b ε P g T u h e p j bnd
  let d : Hy (Engine ι) :=
    ⟨a,b,ε,fun _ => 2,torusMeter (H s) g,fun _ => dt,P,g, principal P,u,T⟩
  have r : Ready s .torus 1 d := {
    width := zero_lt_one
    lt := h.lt
    swift := fun _ => e
    slow := fun n => (n rfl).elim
    site := fun x hx =>
      have t := hx.mono (fun e => e.1)
      have a := h.base x t
      { rim := jetK 2
        helm := jetK dt
        cdn := .of_forall contDiffAt_const
        outer := .of_forall fun l => False.elim l
        inner := .of_forall fun l => False.elim ((by norm_num : ¬ |(2:ℝ)| ≤ 1 / 4) l)
        edge := by norm_num [edge,d,Zone.collar,ev_const]
        lip := a.first
        normalized := a.sound.good.mono fun g => g.2
        geo := h.geo x t
        blend := fun _ => ⟨a.sound,.inl (.of_forall rfl)⟩
        torus := fun _ => .of_forall rfl
        chamber := fun n => (n rfl).elim }
    per := fun _ => filter_all _ =>
      ⟨rfl,(¡h.repeats).φ.grad.comp (fun p => 1 + H s^12 • screen p),
       rfl,rfl,(¡h.per).comp LC.a, ¡h.repeats, (¡p).per⟩
    cd := p.mono fun y x hx => y.cd x hx.1
    cold := p.mono fun y =>
      ⟨fun x _ => y.init x,fun _ _ n => ((by norm_num : ¬(2:ℝ)<0) n).elim⟩
    bill := j
    wave := bnd
    compact := filter_all _ => Zone.torus.compact.of_isClosed_subset ¡h.closed ¡h.sub
    sub := h.sub
    early := fun n => (n rfl).elim
    carrier := ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (h.power x (filter_all _ => ⟨((¡h.sub) ¡hx).1, ¡hx⟩)).cd
    powered := fun x hx =>
      have t : Ev (x 0 ∈ Icc a b) := filter_all _ => ((¡h.sub) (¡hx).1).1
      ⟨.of_forall rfl,h.base x t,h.power x (filter_all _ => ⟨¡t,(¡hx).1⟩)⟩
  }
  obtain ⟨v,o⟩ := w r
  exact ⟨v,(filter_all _ => ⟨(¡o.per) rfl,¡o.cd,(¡o.cold).init⟩),o.bill,o.error⟩

/-! ## Tapering in the chamber -/

namespace Stage

open Real (smoothTransition)

abbrev Scalar := V 4 → ℝ

/-- Gate, transitioning from zero to one for `σ` near `-i/8`. -/
def gate (i : ℝ) (σ : Scalar) (x : V 4) : ℝ := smoothTransition (8 * σ x + i)

section
variable {σ : Scalar} {x : V 4} {i : ℝ}

lemma cd_gate {m : ℕ∞} (c : ContDiffAt ℝ m σ x) (i : ℝ) :
    ContDiffAt ℝ m (gate i σ) x :=
  Real.smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const.mul c).add contDiffAt_const)

lemma off (c : ContinuousAt σ x) (l : σ x < -i/8) :
    gate i σ =ᶠ[𝓝 x] 0 :=
  (c.eventually (gt_mem_nhds l)).mono fun _ l =>
    Real.smoothTransition.zero_of_nonpos (by linarith)

lemma on (c : ContinuousAt σ x) (l : (1-i)/8 < σ x) :
    gate i σ =ᶠ[𝓝 x] 1 :=
  (c.eventually (lt_mem_nhds l)).mono fun _ l =>
    Real.smoothTransition.one_of_one_le (by linarith)

end

lemma jet_gate {σ : Hy Scalar} {x : Hy (V 4)}
    (c : JetAt .base 2 1 σ x) (i : ℝ) :
    JetAt .base 2 1 (gate i σ) x :=
  jet_post (g := fun x => smoothTransition (8*x+i)) c (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joining along a cutoff. -/
def withBase (b : E) (f : V 4 → E) (g : Scalar) (x : V 4) : E :=
  g x • (f x - b) + b

variable {x : V 4} {b : E} {f : V 4 → E} {g : Scalar}

lemma splice_cd {m : ℕ∞ω} (cf : ContDiffAt ℝ m f x) (cg : ContDiffAt ℝ m g x) :
    ContDiffAt ℝ m (withBase b f g) x :=
  (cg.smul (cf.sub contDiffAt_const)).add contDiffAt_const

lemma splice_off (h : g =ᶠ[𝓝 x] 0) : withBase b f g =ᶠ[𝓝 x] fun _ => b := by
  filter_upwards [h] with y e
  simp [withBase,e]

lemma splice_on (h : g =ᶠ[𝓝 x] 1) : withBase b f g =ᶠ[𝓝 x] f := by
  filter_upwards [h] with y e
  simp [withBase,e]

lemma splice_jet {A : Hy ℝ} {f : Hy (V 4 → E)} {g : Hy Scalar} {m : ℕ} {x : Hy (V 4)}
    (j : JetAt .base m A f x) (q : JetAt .base m 1 g x) (l : 1 ≲ A) :
    JetAt .base m A (withBase b f g) x :=
  have c := (jetK (x := x) (k := m) b).mono (Budget.bound_base.mpr l)
  (jetS q (j.sub c)).add c

end

def bare : Mat 4 4 := fun _ _ => -1

def extend (σ : Scalar) (P : Coeff ι) :=
  withBase bare (principal P) (gate 6 σ)

def dull (σ : Scalar) (g : Glass ι) : Glass ι :=
  { g with
    r := withBase 6 g.r (gate 3 σ)
    B := withBase 0 g.B (gate 3 σ) }

section

variable {x : V 4} {σ : Scalar} {g : Glass ι}

lemma dull_small (h : (dull σ g).r x < 5) :
    -(1/2) ≤ σ x ∧ g.r x < 5 := by
  change gate 3 σ x * (g.r x - 6) + 6 < 5 at h
  constructor
  · by_contra! l
    have e : gate 3 σ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [e] at h; linarith
  · by_contra! l
    have e := mul_le_mul_of_nonneg_left (show -(1:ℝ) ≤ g.r x - 6 by linarith)
      (show 0 ≤ gate 3 σ x from Real.smoothTransition.nonneg _)
    have : gate 3 σ x ≤ 1 := Real.smoothTransition.le_one _
    linarith

lemma dull_copy (c : ContinuousAt σ x) (l : 0 ≤ σ x) :
    GlassCopy (dull σ g) x g x :=
  have e := on (i := 3) c (by linarith)
  ⟨⟨Copies.same.mpr (EventuallyEq.refl ..),Copies.same.mpr (EventuallyEq.refl ..),
     Copies.same.mpr (EventuallyEq.refl ..)⟩,
   Copies.same.mpr (splice_on e),Copies.same.mpr (splice_on e),
   Copies.same.mpr (EventuallyEq.refl ..)⟩

lemma dark_B (n : g.B x = 0) : (dull σ g).B x = 0 := by
  simp [dull,withBase,n]

end

/-! ### Blending the normals -/

def core (σ : Scalar) (x : V 4) := smoothTransition (2 - 4 * (σ x)^2)

def wall (R δ : ℝ) (x : V 4) := smoothTransition (2 + (outer x - R) / δ)

def bump (σ : Scalar) (g : Scalar) (x : V 4) := g x • (grad σ x - dt)

def normal (R δ : ℝ) (σ : Scalar) (x : V 4) : V 4 :=
  dt + bump σ (core σ) x + bump outer (wall R δ) x

section

variable {R δ : ℝ} (pos : 0 < δ) {x : V 4} {σ : Scalar}

lemma core_hot (l : |σ x| ≤ 1/4) : core σ x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs (σ x), abs_nonneg (σ x)])

lemma core_cold (l : 1 < |σ x|) : core σ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (σ x)])

include pos

lemma wall_hot (l : R - δ < outer x) : wall R δ x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    linarith [(le_div_iff₀ pos).mpr (show -1 * δ ≤ outer x - R by linarith)])

lemma wall_cold (l : outer x ≤ R - 2*δ) : wall R δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    linarith [(div_le_iff₀ pos).mpr (show outer x - R ≤ -2 * δ by linarith)])

lemma wall_off (l : outer x < R - 2*δ) : bump outer (wall R δ) =ᶠ[𝓝 x] 0 :=
  (continuous_outer.continuousAt.eventually (gt_mem_nhds l)).mono fun _ l => by
    simp [bump,wall_cold pos l.le]

end

/-- Local data, with room to taper at both rims. -/
structure Local (s : Scale) (R δ : ℝ) (σ : Hy Scalar)
    (P : Hy (Coeff ι)) (g : Hy (Glass ι)) (x : Hy (V 4)) : Prop where
  pos : 0 < δ
  width : 2*δ < R
  rad : Ev (outer x ≤ R)
  cd : Ev (ContDiffAt ℝ 7 σ x)
  size : ‖σ x‖ ≲ 1
  slope : ‖j2 (grad σ) x‖ ≲ 1
  inner : Ev (|σ x| ≤ 1) → Outflow (P x).a (grad σ x) ∧ 1 ≲ ‖sp (grad σ x)‖
  out : Ev (R - 2*δ ≤ outer x) →
    Ev (σ x < -1) ∨ Ev (1 < σ x) ∧ Outflow (P x).a (grad outer x)
  lit : Ev (-1 ≤ σ x) → Lit s P g x False

namespace Local

variable {s : Scale} {R δ : ℝ} {σ : Hy Scalar}
  {P : Hy (Coeff ι)} {g : Hy (Glass ι)} {x : Hy (V 4)}
  (h : Local s R δ σ P g x)

include h

lemma radius : 0 < R := by linarith [h.pos,h.width]

lemma grad_jet : JetAt .base 2 1 (grad σ) x :=
  jet_of_j2 (h.cd.mono fun c => c.grad (by decide)) h.slope

lemma jet : JetAt .base 2 1 σ x :=
  jet_up (h.cd.mono fun c => c.of_le (by decide)) h.size (jet1 1 h.grad_jet)

lemma cont : Ev (ContinuousAt σ x) := h.cd.mono ContDiffAt.continuousAt

lemma collar_pos (l : Ev (R - 2*δ ≤ outer x)) : Ev (0 < outer x) :=
  l.mono (lt_of_lt_of_le (sub_pos.mpr h.width))

lemma collar_jet (l : Ev (R - 2*δ ≤ outer x)) : JetAt .base 3 1 outer x :=
  outer_jet (by ugrow [h.rad,l,sub_pos.mpr h.width]) _

lemma wall_ok : JetAt .base 2 1 (bump outer (wall R δ)) x ∧
    Ev (ContDiffAt ℝ 5 (bump outer (wall R δ)) x) := by
  rcases cut (R-2*δ) (outer x) with l|l
  · have jo := h.collar_jet l
    have c : ContDiff ℝ 5 (fun t => smoothTransition (2 + (t-R)/δ)) :=
      Real.smoothTransition.contDiff.comp
        (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _))
    refine ⟨jetS ?_ ((jet_grad jo).sub (jetK dt)),
      (h.collar_pos l).mono fun p =>
        (c.contDiffAt.comp x (cd_outer p)).smul
          (((cd_outer (m := 6) p).grad (by decide)).sub contDiffAt_const)⟩
    exact jet_post (g := fun t => smoothTransition (2 + (t-R)/δ)) (jet1 2 jo) (c.of_le (by decide))
  · have e := l.mono (fun l => wall_off h.pos l)
    exact ⟨JetAt.zero.congr e,e.mono fun e => contDiffAt_const.congr_of_eventuallyEq e⟩

lemma normal_ok : JetAt .base 2 1 (normal R δ σ) x ∧
    Ev (ContDiffAt ℝ 5 (normal R δ σ) x) := by
  have c : ContDiff ℝ 5 (fun t => smoothTransition (2 - 4*t^2)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  obtain ⟨j,w⟩ := h.wall_ok
  refine ⟨((jetK dt).add
    (jetS (jet_post h.jet (c.of_le (by decide))) (h.grad_jet.sub (jetK dt)))).add j, ?_⟩
  exact filter_all _ =>
    (contDiffAt_const.add
      ((c.contDiffAt.comp x ((¡h.cd).of_le (by decide))).smul
        (((¡h.cd).grad (by decide)).sub contDiffAt_const))).add ¡w

lemma clear (l : Ev (R - 2*δ ≤ outer x)) : Ev (1 < |σ x|) := by
  rcases h.out l with b|b
  · exact b.mono fun u => by rw [abs_of_neg (by linarith)]; linarith
  · exact b.1.mono fun u => u.trans_le (le_abs_self _)

lemma outside (l : Ev (R - 2*δ ≤ outer x)) :
    Ev (normal R δ σ x =
      wall R δ x • grad outer x + (1 - wall R δ x) • dt) :=
  (h.clear l).mono fun u => by
    rw [normal,bump,bump,core_cold u]
    module

lemma middle (l : Ev (outer x < R - 2*δ)) :
    Ev (normal R δ σ x =
      core σ x • grad σ x + (1 - core σ x) • dt) :=
  l.mono fun l => by
    rw [normal,bump,bump,wall_cold h.pos l.le]
    module

lemma normal_blend (active : Ev (-1 ≤ σ x)) : Blend (normal R δ σ x) (P x).a := by
  rcases cut (R - 2*δ) (outer x) with l|l
  · have e := (h.out l).resolve_left (fun t => by
      obtain ⟨_, u, v⟩ := (active.and t).exists
      exact v.not_ge u)
    exact .inr ⟨_,_,e.2,
      Budget.bound_base.mp (jet_grad (m := 2) (h.collar_jet l)).val,
      (h.outside l).mono fun e =>
        ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,e⟩⟩
  rcases cut |σ x| 1 with q|q
  · exact .inr ⟨_,_,(h.inner q).1,
      Budget.bound_base.mp h.grad_jet.val,
      (h.middle l).mono fun e =>
        ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,e⟩⟩
  left
  filter_upwards [h.middle l,q] with i e q
  simpa [core_cold q] using e

lemma at_outer (l : Ev (R - δ < outer x)) :
    Ev (normal R δ σ x = grad outer x) ∧
    1 ≲ ‖sp (normal R δ σ x)‖ := by
  have l' : Ev (R - 2*δ ≤ outer x) :=
    l.mono fun l => by linarith [h.pos]
  have e : Ev (normal R δ σ x = grad outer x) := by
    filter_upwards [h.outside l',l] with i e l
    simpa [wall_hot h.pos l] using e
  exact ⟨e,(outer_grad_lower (h.collar_pos l')).congr (.of_forall rfl)
    (e.mono fun e => by rw [e])⟩

lemma at_inner (l : Ev (|σ x| ≤ 1/4)) :
    Ev (normal R δ σ x = grad σ x) ∧
    1 ≲ ‖sp (normal R δ σ x)‖ := by
  rcases cut (R - 2*δ) (outer x) with q|q
  · have u := h.clear q
    exfalso
    apply ev_const.mp
    filter_upwards [u,l] with i u l
    linarith
  have e : Ev (normal R δ σ x = grad σ x) := by
    filter_upwards [h.middle q,l] with i e l
    simpa [core_hot l] using e
  exact ⟨e,(h.inner (l.mono fun l => by linarith)).2.congr (.of_forall rfl)
    (e.mono fun e => by rw [e])⟩

lemma extend_eq (l : Ev (-(1/2) ≤ σ x)) :
    Ev (extend σ P x = (P x).a) := by
  filter_upwards [l,h.cont] with i l c
  exact (splice_on (on (i := 6) c (by linarith))).eq_of_nhds

lemma off_gate (l : Ev (σ x < -1)) (i : ℝ) (hi : i ≤ 8) :
    Ev (gate i σ =ᶠ[𝓝 x] 0) := by
  filter_upwards [l,h.cont] with j l c
  exact off c (by linarith)

lemma extend_ok : JetAt .base 1 1 (extend σ P) x ∧ Ev (extend σ P x 0 0 = -1) := by
  rcases cut (-1) (σ x) with l|l
  · exact ⟨splice_jet (h.lit l).base.first (jet1 1 (jet_gate h.jet 6)) .rfl,
      (h.lit l).base.sound.good.mono fun e => by
        simp [extend, withBase, principal, e.2, bare]⟩
  have e : Ev (extend σ P =ᶠ[𝓝 x] fun _ => bare) :=
    (h.off_gate l 6 (by norm_num)).mono fun e => splice_off e
  exact ⟨(jetK bare).congr e,e.mono fun e => by rw [e.eq_of_nhds]; rfl⟩

lemma mask_ok : Ev (ContDiffAt ℝ 6 (dull σ g).r x) ∧
    JetAt .base 2 (H s) (dull σ g).r x := by
  have b : 1 ≲ H s := by ugrow [hLarge s]
  rcases cut (-1) (σ x) with l|l
  · have j := (h.lit l).geo
    exact ⟨(filter_all _ => splice_cd ¡j.cdr (cd_gate ((¡h.cd).of_le (by decide)) 3)),
      splice_jet (jet_of_j2 (j.cdr.mono fun c => c.of_le (by decide)) j.r)
        (jet_gate h.jet 3) b⟩
  have e : Ev ((dull σ g).r =ᶠ[𝓝 x] fun _ => 6) :=
    (h.off_gate l 3 (by norm_num)).mono fun e => splice_off e
  exact ⟨e.mono (fun e => contDiffAt_const.congr_of_eventuallyEq e),
    ((jetK 6).congr e).mono (Budget.bound_base.mpr b)⟩

lemma beam (l : Ev ((dull σ g).r x < 5)) :
    Beam s (extend σ P x) (dull σ g) x False ∧
    Sound (extend σ P x) ∧ Blend (normal R δ σ x) (extend σ P x) := by
  have z := l.mono (fun l => dull_small l)
  have l' : Ev (-1 ≤ σ x) := z.mono fun e => by linarith [e.1]
  have r := z.mono And.right
  have e := h.extend_eq (z.mono And.left)
  have lit := h.lit l'
  refine ⟨(lit.geo.beam r).copy e (.of_forall ?_), lit.base.sound.copy e, ?_⟩
  · intro
    exact ⟨Copies.same.mpr (EventuallyEq.refl ..),Copies.same.mpr (EventuallyEq.refl ..),
      Copies.same.mpr (EventuallyEq.refl ..)⟩
  · rcases h.normal_blend l' with n|⟨m,t,o,b,n⟩
    · exact .inl n
    · exact .inr ⟨m,t,o.copy e,b,n⟩

lemma carrier : Ev (ContDiffAt ℝ 2 (dull σ g).B x) := by
  rcases cut (-1) (σ x) with l|l
  · exact filter_all _ =>
      splice_cd ¡(h.lit l).power.cd (cd_gate ((¡h.cd).of_le (by decide)) 3)
  exact (h.off_gate l 3 (by norm_num)).mono fun e =>
    contDiffAt_const.congr_of_eventuallyEq (splice_off e)

lemma powered (l : Ev (0 ≤ σ x)) :
    Ev (extend σ P x = (P x).a) ∧ Substrate P x ∧ Power s P (dull σ g) x :=
  have lit := h.lit (l.mono fun l => by linarith)
  ⟨h.extend_eq (l.mono fun l => by linarith),lit.base,
   lit.power.copy (.of_forall rfl) (filter_all _ => dull_copy ¡h.cont ¡l)⟩

end Local

section
variable {s : Scale} {P : Hy (Coeff ι)} {g : Hy (Glass ι)} {R δ : ℝ}
  {a b ε : Hy ℝ} {σ : Hy Scalar} {u : Hy (Field ι)}

lemma localize (h : Chamber s P g R a b σ ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy (V 4), Ev (x ∈ cylinder R a (b+1)) →
      Local s R δ σ P g x := by
  obtain ⟨r,p,w⟩ := h.outside
  let δ := min R r / 4
  have pos : 0 < δ := div_pos (lt_min h.radius.1 p) (by norm_num)
  have e₁ : 2*δ < R := by dsimp [δ]; linarith [min_le_left R r,h.radius.1]
  have e₂ : 2*δ < r := by dsimp [δ]; linarith [min_le_right R r]
  refine ⟨δ,pos, fun x hx => ?_⟩
  obtain ⟨c,d,j⟩ := h.rim x hx
  refine ⟨pos,e₁,hx.mono And.right,c,d,j,
    fun l => h.inside x (filter_all _ => ⟨¡hx,¡l⟩), ?_,
    fun l => h.lit x (filter_all _ => ⟨¡hx,¡l⟩)⟩
  intro l
  apply w
  filter_upwards [hx,l] with i hx l
  exact ⟨hx,by linarith⟩

def modified (σ : Scalar) (P : Coeff ι) (u : Field ι) (x : V 4) :=
  boxJet (extend σ P x) (hess u x)

lemma bills (p : 0 < R) (hu : Baseline P R a b σ ε u)
    (loc : ∀ x : Hy (V 4), Ev (x ∈ cylinder R a (b+1)) →
      Local s R δ σ P g x) :
    Pay ε (cylinder R a (b+1)) (j1 u) 1 ∧
    Pay ε (cylinder R a (b+1)) (modified σ P u) 1 := by
  let z := Zone.chamber R p
  let S : Hy (Set (V 4)) := Residual.core R a (b+1) σ
  have c : Ev (ContinuousOn σ (cylinder R a (b+1))) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (loc x hx).cont.mono ContinuousAt.continuousWithinAt
  have cl : Ev (IsClosed S) := c.mono Residual.core_closed
  have sub : Ev (S ⊆ active R a (b+1) σ) := .of_forall fun hx => Residual.core_sub hx
  have zero : Ev (∀ x ∈ interior (cylinder R a (b+1)), x ∉ S → u =ᶠ[𝓝 x] 0) := by
    filter_upwards [cl,hu.vanishes] with i cl v
    intro x hx n
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, cl.isOpen_compl.mem_nhds n] with y hy ny
    exact v y hy (lt_of_not_ge fun q => ny ⟨hy,q⟩)
  constructor
  · refine fill_box (z := z) cl sub hu.bound ?_
    filter_upwards [zero] with i zero
    intro x hx n
    rw [WJ.j1_congr (zero x hx n),j1_zero]
  · refine fill_box (z := z) (D := S) cl (.of_forall fun hx => hx) ?_ ?_
    · refine (GBound.lsubset hu.wave sub).lcongr ?_
      have e : Ev (∀ x ∈ S, extend σ P x = (P x).a) :=
        ev_forall.mpr fun x => ev_imp.mpr fun hx =>
          ((loc x (hx.mono And.left)).powered (hx.mono And.right)).1
      filter_upwards [cl,e] with i cl e
      filter_upwards [ae_restrict_mem cl.measurableSet] with x hx
      rw [weight,weight,principalOp,modified,e x hx]
    · filter_upwards [zero] with i zero
      intro x hx n
      rw [modified, WJ.hess_congr (zero x hx n)]
      have z' (i : Fin 4) : pd i (0 : Field ι) = 0 := by ext; simp [pd]
      simp [boxJet,hess,z']

end

end Stage

open Stage

public theorem Engine.Works.repair (w : Works)
    {s : Scale} {P : Hy (Coeff ι)} {g : Hy (Glass ι)} {R : ℝ}
    {a b ε : Hy ℝ} {σ : Hy (V 4 → ℝ)} {u : Hy (Field ι)}
    (h : Chamber s P g R a b σ ε) (hu : Baseline P R a b σ ε u) :
    ∃ v : Hy (Field ι), Repair s P g R a b σ ε u v := by
  obtain ⟨δ,p,loc⟩ := localize h
  obtain ⟨m,t⟩ := h.time
  have hr := h.radius.1
  let z := Zone.chamber R hr
  let d : Hy (Engine ι) :=
    ⟨a,b+1,ε,σ,m,normal R δ σ,P,dull σ g,extend σ P,u,cylinder R a b⟩
  have site (x : Hy (V 4)) (hx : Ev (x ∈ d.here z)) : Site s z δ d x :=
    have l := loc x hx
    { rim := l.jet
      helm := l.normal_ok.1
      cdn := l.normal_ok.2
      outer := ev_imp.mpr fun q => (l.at_outer q).1
      inner := ev_imp.mpr fun q => (l.at_inner q).1
      edge := fun q => (ev_or.mp q).elim (fun u => (l.at_outer u).2) (fun u => (l.at_inner u).2)
      lip := l.extend_ok.1
      normalized := l.extend_ok.2
      geo := ⟨l.mask_ok.1,j2_of_jet l.mask_ok.2,fun q => (l.beam q).1⟩
      blend := fun q => (l.beam q).2
      torus := fun e => by dsimp [z] at e; cases e
      chamber := fun _ mask => t x (by
        filter_upwards [hx,mask] with i hx mask
        have k := dull_small mask
        exact ⟨⟨hx,by linarith [k.1]⟩, k.2⟩) }
  obtain ⟨j,bnd⟩ := bills hr hu loc
  have r : Ready s z δ d := {
    width := p
    lt := h.lt.mono fun t => t.trans (lt_add_one _)
    swift := fun e => by dsimp [z] at e; cases e
    slow := fun _ => hu.rate
    site := site
    per := fun e => by dsimp [z] at e; cases e
    cd := hu.cd
    cold := filter_all _ => ⟨¡hu.init,¡hu.vanishes⟩
    bill := j
    wave := bnd
    compact := by apply Ev.of_forall; intro; exact compact_cylinder
    sub := .of_forall fun hx => Residual.cyl_extend hx
    early := fun _ => .of_forall fun x hx =>
      (show x 0 ≤ b + 1 - 1 by rw [add_sub_cancel_right]; exact hx.1.2)
    carrier := ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (loc x (hx.mono fun t => Residual.cyl_extend t)).carrier
    powered := fun x hx =>
      (loc x (hx.mono fun t => Residual.cyl_extend t.1)).powered (hx.mono And.right)
  }
  obtain ⟨v,o⟩ := w r
  have sub : Ev (active R a b σ ⊆ d.T) := .of_forall fun hx => hx.1
  exact ⟨v,o.cd,
    (filter_all _ => fun x hx q => q.elim ((¡o.cold).off x hx)
      (fun n => (¡o.off) x hx (dark_B n))),
    o.cold.mono Cold.init,o.small.subset sub,o.bill.subset sub,o.error.subset sub⟩

/-! ## Transport solver

Existence on a single closed finite slab, without any estimates. This
will be applied after transfer. The vector field is transverse as needed
at both walls. We return solutions of class C³, so classical second-order
differentiated equations make sense.
-/

namespace Track

open Real (smoothTransition)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cutout [FiniteDimensional ℝ E] {s u : Set E} (k : IsCompact s)
    (o : IsOpen u) (sub : s ⊆ u) :
    ∃ (χ : E → ℝ) (K : Set E), IsCompact K ∧ K ⊆ u ∧ ContDiff ℝ 3 χ ∧
      (∀ x ∈ s, χ =ᶠ[𝓝 x] 1) ∧ ∀ x, x ∉ K → χ =ᶠ[𝓝 x] 0 := by
  obtain ⟨a,r⟩ := k.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨f,e,c,b⟩ := (o.inter (isOpen_lt continuous_norm continuous_const
    (g := fun _ => a+1))).exists_contDiff_support_eq (n := 3)
  have p (x) (hx : x ∈ s) : 0 < f x :=
    lt_of_le_of_ne (b (mem_range_self x)).1 (Ne.symm (show x ∈ Function.support f from
      e.symm ▸ ⟨sub hx,(r x hx).trans_lt (lt_add_one _)⟩))
  obtain ⟨d,d0,l⟩ := k.exists_forall_le' c.continuous.continuousOn p
  let K := {x | d / 4 ≤ f x}
  have q (x) (hx : x ∈ K) : x ∈ u ∧ ‖x‖ < a + 1 :=
    have hs : x ∈ Function.support f := ((by positivity : 0 < d/4).trans_le hx).ne'
    (show x ∈ _ from e ▸ hs)
  refine ⟨fun x => smoothTransition (4*f x/d - 1), K,
    (isCompact_closedBall (0:E) (a+1)).of_isClosed_subset
      (isClosed_le continuous_const c.continuous)
      (fun x hx => mem_closedBall_zero_iff.mpr (q x hx).2.le),
    fun x hx => (q x hx).1,
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul c).div_const _).sub contDiff_const), ?_, ?_⟩
  · intro x hx
    filter_upwards [c.continuous.continuousAt.eventually
      (lt_mem_nhds ((half_lt_self d0).trans_le (l x hx)))] with y hy
    exact Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le,le_div_iff₀ d0]
      linarith)
  · intro x hx
    have l : f x < d/4 := lt_of_not_ge hx
    filter_upwards [c.continuous.continuousAt.eventually (gt_mem_nhds l)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos,div_le_iff₀ d0]
      linarith)

variable {a b : ℝ} {z : Zone}

lemma carrier {f : V 4 → E} (c : ∀ x ∈ z.area a b, ContDiffAt ℝ 3 f x) :
    ∃ (χ : V 4 → ℝ) (K : Set (V 4)), IsCompact K ∧ ContDiff ℝ 3 χ ∧ z.repeats χ ∧
      (∀ x ∈ z.area a b, χ =ᶠ[𝓝 x] 1) ∧
      (∀ x ∈ K, ContDiffAt ℝ 3 f x) ∧
      ∀ x, χ =ᶠ[𝓝 x] 0 ∨ x ∈ K ∨ (z = .torus ∧ rep center x ∈ K) := by
  classical
  have o : IsOpen {x | ContDiffAt ℝ 3 f x} :=
    isOpen_iff_mem_nhds.mpr fun x h => ContDiffAt.eventually h (by decide)
  cases z with
  | chamber R h =>
    obtain ⟨χ,K,k,s,d,e,n⟩ := cutout compact_cylinder o (fun x hx => c x hx)
    exact ⟨χ,K,k,d,(fun v => by cases v),e,fun _ hx => s hx,
      fun x => if h : x ∈ K then .inr (.inl h) else .inl (n x h)⟩
  | torus =>
    obtain ⟨u,v,w,_,t,s,q⟩ := generalized_tube_lemma
      (isCompact_Icc (a := a) (b := b)) Zone.torus.cell_compact
      (o.preimage (txCLE 3).continuous)
      (fun (r : ℝ × V 3) h => c (tx r.1 r.2) (tx_slab.mpr ⟨h.1,trivial⟩))
    obtain ⟨χ,K,k,d,m,e,n⟩ := cutout isCompact_Icc w t
    refine ⟨fun x => χ (x 0),_,(k.prod Zone.torus.cell_compact).image (txCLE 3).continuous,
      m.comp (contDiff_apply ℝ ℝ 0),
      (fun _ t y k => by simp), fun x hx =>
        (continuous_apply 0).continuousAt.eventually (e _ hx.1), ?_, ?_⟩
    · rintro x ⟨y,hy,rfl⟩
      exact q (a := y) ⟨d hy.1,s hy.2⟩
    intro x
    by_cases l : x 0 ∈ K
    · exact .inr (.inr ⟨rfl,⟨(txCLE 3).symm (rep center x),
        ⟨show rep center x 0 ∈ K from (rep_time _ _).symm ▸ l,
         mem_cell.mpr (rep_half ..)⟩,(txCLE 3).apply_symm_apply _⟩⟩)
    · exact .inl ((continuous_apply 0).continuousAt.eventually (n _ l))

lemma globalize {f : V 4 → E} (c : ∀ x ∈ z.area a b, ContDiffAt ℝ 3 f x)
    (p : z.repeats f) :
    ∃ g : V 4 → E, ContDiff ℝ 3 g ∧ (∃ C, LipschitzWith C g) ∧ z.repeats g ∧
      ∀ x ∈ z.area a b, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,K,k,d,r,e,m,t⟩ := carrier c
  let g := fun x => χ x • f x
  have rp : z.repeats g := fun l t y k => congrArg₂ _ (r l t y k) (p l t y k)
  have n (x) (q : χ =ᶠ[𝓝 x] 0) : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [q] with y hy
    simp [g,hy]
  have cd (x) (hx : x ∈ K) : ContDiffAt ℝ 3 g x := d.contDiffAt.smul (m x hx)
  have ca : ContDiff ℝ 3 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases t x with h|h|⟨l,h⟩
    · exact contDiffAt_const.congr_of_eventuallyEq (n x h)
    · exact cd x h
    · have st : Copies g x g (rep center x) :=
        .of_forall fun y => by
          simp only [rep, sub_right_comm x, sub_self, zero_sub, ← sub_eq_add_neg]
          exact ((rp l).minus ..).symm
      exact st.cd (cd _ h)
  refine ⟨g,ca,?_,rp,fun x hx => ?_⟩
  · obtain ⟨C,u⟩ := k.exists_bound_of_continuousOn (ca.continuous_fderiv (by decide)).continuousOn
    refine ⟨C.toNNReal,lipschitzWith_of_nnnorm_fderiv_le (ca.differentiable (by decide)) ?_⟩
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    rcases t x with h|h|⟨l,h⟩
    · rw [(n x h).fderiv_eq]; simp
    · exact (u x h).trans (Real.le_coe_toNNReal C)
    · rw [← (rp l).fd.rep_eq center x]
      exact (u _ h).trans (Real.le_coe_toNNReal C)
  · filter_upwards [e x hx] with y hy
    simp [g,hy]

end

structure Driver where
  v : V 4 → V 3
  cd : ContDiff ℝ 3 v
  lip : ∃ C, LipschitzWith C v

namespace Driver

variable (d : Driver)

def X (x : V 4) := tx 1 (d.v x)

def field := d.v ∘ txCLE 3

def system := ode (univ ×ˢ univ) d.field

def track (x : V 4) (t : ℝ) := tx t (d.system.flow (x 0) (sp x) t)

lemma field_cd : ContDiff ℝ 3 d.field := d.cd.comp (txCLE 3).contDiff

lemma good : d.system.Good :=
  ode_good_of_contDiff (isOpen_univ.prod isOpen_univ) (d.field_cd.of_le (by decide))

lemma lives (s t : ℝ) (x : V 3) : d.system.Lives s x t := by
  obtain ⟨C,h⟩ := d.lip
  obtain ⟨γ,m,e⟩ := ode_solvable isPreconnected_univ d.field_cd.continuous.continuousOn
    continuousOn_const (fun t _ =>
      h.comp ((txCLE 3).toContinuousLinearMap.lipschitzWith.comp (.prodMk_left t)))
      (mem_univ s) x
  rw [← e]
  exact d.good.lives_of_sol isPreconnected_univ m (mem_univ _) (mem_univ _)

lemma track_der (x : V 4) (t : ℝ) :
    HasDerivAt (d.track x) (d.X (d.track x t)) t :=
  (txCLE 3).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
    (d.good.hasDerivAt (d.lives (x 0) t (sp x))))

lemma track_cd : ContDiff ℝ 3 (Function.uncurry d.track) := by
  have c : ContDiff ℝ 3 d.system.flowMap :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      d.good.contDiffAt_flowMap (d.lives ..) (by decide) (by decide)
        (fun _ _ => d.field_cd.contDiffAt)
  have p : ContDiff ℝ 3 (fun w : V 4 × ℝ => (w.1 0, sp w.1, w.2)) :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
      ((contDiff_sp.comp contDiff_fst).prodMk contDiff_snd)
  exact (txCLE 3).contDiff.comp (contDiff_snd.prodMk (c.comp p))

lemma track_time (x : V 4) (t : ℝ) : d.track x t 0 = t := tx_zero ..

lemma track_self (x : V 4) : d.track x (x 0) = x := by
  rw [track,d.system.flow_self,tx_sp]

lemma track_track (x : V 4) (t r : ℝ) : d.track (d.track x t) r = d.track x r := by
  rw [track, track, tx_zero, sp_tx, d.good.flow_flow (d.lives ..) (d.lives ..)]
  rfl

lemma track_lattice (p : Periodic d.v) (x : V 4) (k : Micro.Λ 3) (t : ℝ) :
    d.track (x + lattice k) t = d.track x t + lattice k := by
  let γ r := d.system.flow (x 0) (sp x) r
  let β r := γ r + Micro.grid k
  have h : d.system.Sol β univ := by
    intro r _
    have e : d.field (r, β r) = d.field (r, γ r) := p r (γ r) k
    refine ⟨⟨trivial,trivial⟩, ?_⟩
    rw [e]
    exact ((d.good.hasDerivAt (d.lives ..)).add_const _).hasDerivWithinAt
  have e : x + lattice k = tx (x 0) (β (x 0)) := by
    rw [show β (x 0) = sp x + Micro.grid k from
      congrArg (· + _) (d.system.flow_self ..), tx_add_grid,tx_sp]
  rw [e, track,tx_zero,sp_tx,d.good.eq_of_sol isPreconnected_univ h
    (mem_univ (x 0)) (mem_univ t)]
  exact tx_add_grid ..

def primitive (a : ℝ) (f : Scalar) (x : V 4) :=
  ∫ t in a..x 0, f (d.track x t)

variable {f g : Scalar} (a : ℝ)

lemma primitive_cd (c : ContDiff ℝ 3 f) : ContDiff ℝ 3 (d.primitive a f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_const.integral (r₀ := f ∘ Function.uncurry d.track)
      (contDiff_apply ℝ ℝ 0).contDiffAt
      (fun _ _ => (c.comp d.track_cd).contDiffAt) (by decide)

lemma primitive_der (c : Continuous f) (x : V 4) (t : ℝ) :
    HasDerivAt (fun r => d.primitive a f (d.track x r)) (f (d.track x t)) t := by
  have q : Continuous (fun r => f (d.track x r)) :=
    c.comp (continuous_iff_continuousAt.mpr fun _ => (d.track_der ..).continuousAt)
  simp only [primitive,track_time,track_track]
  exact intervalIntegral.integral_hasDerivAt_right (q.intervalIntegrable ..)
    (q.stronglyMeasurableAtFilter ..) q.continuousAt

lemma primitive_per (p : Periodic d.v) (r : Periodic f) : Periodic (d.primitive a f) := by
  apply periodic_iff.mpr
  intro x k
  have e : (x + lattice k) 0 = x 0 := by simp [lattice]
  simp only [primitive,d.track_lattice p, periodic_iff.mp r, e]

def solve (g f : Scalar) (x : V 4) : ℝ :=
  Real.exp (-d.primitive a g x) *
    d.primitive a (fun y => Real.exp (d.primitive a g y) * f y) x

lemma solve_cd (cg : ContDiff ℝ 3 g) (cf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (d.solve a g f) :=
  have c := d.primitive_cd a cg
  c.neg.exp.mul (d.primitive_cd a (c.exp.mul cf))

lemma solve_per (p : Periodic d.v) (r : Periodic g) (s : Periodic f) :
    Periodic (d.solve a g f) :=
  have q := d.primitive_per a p r
  have m : Periodic (fun y => Real.exp (d.primitive a g y) * f y) :=
    fun t y k => congrArg₂ _ (congrArg _ (q t y k)) (s t y k)
  fun t y k => congrArg₂ (· * ·) (congrArg (fun z => Real.exp (-z)) (q t y k))
    (d.primitive_per a p m t y k)

lemma solve_eq (cg : ContDiff ℝ 3 g) (cf : ContDiff ℝ 3 f) (x : V 4) :
    fderiv ℝ (d.solve a g f) x (d.X x) = f x - g x * d.solve a g f x := by
  have h := ((d.solve_cd a cg cf).differentiable (by decide)
    (d.track x (x 0))).hasFDerivAt.comp_hasDerivAt (x 0) (d.track_der ..)
  have c := d.primitive_cd a cg
  have e := h.unique (((d.primitive_der a cg.continuous x (x 0)).neg.exp).mul
    (d.primitive_der a (c.exp.mul cf).continuous x (x 0)))
  simp only [Pi.neg_apply,d.track_self] at e
  rw [e,solve]
  have i : Real.exp (-d.primitive a g x) * Real.exp (d.primitive a g x) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linear_combination f x * i

lemma solve_zero (x : V 4) (h : ∀ r ∈ uIcc a (x 0), f (d.track x r) = 0) :
    d.solve a g f x = 0 := by
  unfold solve primitive
  apply mul_eq_zero_of_right
  rw [← intervalIntegral.integral_zero (μ := volume) (a := a) (b := x 0)]
  exact intervalIntegral.integral_congr fun r hr => by beta_reduce; rw [h r hr,mul_zero]

lemma solve_self {x : V 4} (h : x 0 = a) : d.solve a g f x = 0 := by
  simp [solve,primitive,h]

end Driver

/-- Scalar backward barrier. -/
lemma barrier {s t R : ℝ} {g : ℝ → ℝ} (c : ∀ r ∈ Icc s t, ContinuousAt g r)
    (d : ∀ r ∈ Icc s t, g r = R → ∃ v > 0, HasDerivAt g v r)
    (l : g t ≤ R) :
    ∀ r ∈ Icc s t, g r ≤ R := by
  intro r hr
  let K := (Icc r t) ∩ g ⁻¹' Iic R
  have k : IsCompact K :=
    have c' : ContinuousOn g (Icc r t) :=
      fun y hy => (c y ⟨hr.1.trans hy.1,hy.2⟩).continuousWithinAt
    isCompact_Icc.of_isClosed_subset
      (c'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨x,hx,b⟩ := k.exists_isMinOn
    ⟨t,⟨hr.2,le_rfl⟩,l⟩ continuousOn_id
  have m := hx.1
  have mx : x ∈ Icc s t := ⟨hr.1.trans m.1,m.2⟩
  rcases m.1.eq_or_lt with h|h
  · rw [h]; exact hx.2
  have u : ∀ᶠ y in 𝓝[<] x, g y < R := by
    rcases (show g x ≤ R from hx.2).eq_or_lt with e|e
    · obtain ⟨v,p,d⟩ := d x mx e
      filter_upwards [((d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually
        (lt_mem_nhds p)), self_mem_nhdsWithin] with y p hy
      rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hy), zero_mul] at p
      rw [← e]
      exact sub_neg.mp p
    · exact (c x mx).continuousWithinAt.eventually (gt_mem_nhds e)
  obtain ⟨y,q,p⟩ := (u.and (show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo r x from
    Ioo_mem_nhdsLT h)).exists
  have hy : y ∈ K := ⟨⟨p.1.le,p.2.le.trans m.2⟩,q.le⟩
  exact (not_le_of_gt p.2 (b hy)).elim

section
variable {d : Driver} {z : Zone} {a b δ : ℝ}

lemma stays (p : 0 < δ)
    (h : ∀ x ∈ z.area a b, z.collar δ x → 0 < grad outer x ⬝ᵥ d.X x)
    {x : V 4} (hx : x ∈ z.area a b) :
    MapsTo (d.track x) (Icc a (x 0)) (z.area a b) := by
  have t {r} (hr : r ∈ Icc a (x 0)) : d.track x r 0 ∈ Icc a b := by
    rw [d.track_time]
    exact ⟨hr.1,hr.2.trans hx.1.2⟩
  cases z with
  | torus => exact fun _ hr => ⟨t hr,trivial⟩
  | chamber R hr =>
    have k : ∀ r ∈ Icc a (x 0), (outer ∘ d.track x) r ≤ R := by
      apply barrier (fun r _ => continuous_outer.continuousAt.comp (d.track_der ..).continuousAt)
      · intro r l e
        change outer (d.track x r) = R at e
        refine ⟨_,?_, ((cd_outer (show 0 < outer (d.track x r) by rwa [e])).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (d.track_der ..)⟩
        rw [← grad_dot]
        apply h _ ⟨t l,e.le⟩
        show R - δ < outer (d.track x r)
        linarith
      · rw [Function.comp_apply,d.track_self]; exact hx.2
    exact fun r l => ⟨t l,k r l⟩

lemma stays_off {σ : Scalar}
    (c : ∀ x ∈ z.area a b, DifferentiableAt ℝ σ x)
    (h : ∀ x ∈ z.area a b, |σ x| ≤ 1 / 4 → 0 < grad σ x ⬝ᵥ d.X x)
    {x : V 4} (m : MapsTo (d.track x) (Icc a (x 0)) (z.area a b))
    (l : σ x < 0) :
    ∀ r ∈ Icc a (x 0), σ (d.track x r) < 0 := by
  let R := max (σ x) (-(1/4))
  have n : R < 0 := max_lt l (by norm_num)
  intro r hr
  refine lt_of_le_of_lt (barrier (g := σ ∘ d.track x) ?_ ?_ ?_ r hr) n
  · exact fun _ l => (c _ (m l)).continuousAt.comp (d.track_der ..).continuousAt
  · intro t q e
    refine ⟨_,?_,(c _ (m q)).hasFDerivAt.comp_hasDerivAt _ (d.track_der ..)⟩
    rw [← grad_dot]
    apply h _ (m q)
    rw [Function.comp_apply] at e
    rw [e]
    exact abs_le.mpr ⟨le_max_right .., n.le.trans (by norm_num)⟩
  · rw [Function.comp_apply,d.track_self]
    exact le_max_left ..

end
end Track

open Track

@[expose] public section

/-- Derivative along a vector field. -/
def along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : V 4 → V 4) (u : V 4 → E) (x : V 4) := fderiv ℝ u x (X x)

structure Shift (z : Zone) (a b : ℝ) (σ : V 4 → ℝ)
    (X : V 4 → V 4) (g f Y : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ 3 Y
  per : z.repeats Y
  eqn : ∀ x ∈ z.area a b, along X Y =ᶠ[𝓝 x] f - g * Y
  bot : ∀ x, x 0 = a → Y x = 0
  off : ∀ x ∈ z.area a b, σ x < 0 → Y x = 0

theorem shift {z : Zone} {a b δ : ℝ} {σ : V 4 → ℝ} {X : V 4 → V 4}
    {g f : V 4 → ℝ}
    (p : 0 < δ) (step : ∀ x, X x 0 = 1)
    (per : z.repeats X ∧ z.repeats g ∧ z.repeats f)
    (h : ∀ x ∈ z.area a b,
      ContDiffAt ℝ 3 X x ∧ ContDiffAt ℝ 3 g x ∧ ContDiffAt ℝ 3 f x ∧
      DifferentiableAt ℝ σ x ∧ (σ x < 0 → f x = 0) ∧
      (|σ x| ≤ 1 / 4 → 0 < grad σ x ⬝ᵥ X x) ∧
      (z.collar δ x → 0 < grad outer x ⬝ᵥ X x)) :
    ∃ Y, Shift z a b σ X g f Y := by
  obtain ⟨v,c,lip,pv,ev⟩ := globalize
    (fun x hx => contDiff_sp.contDiffAt.comp x (h x hx).1)
    (fun l => (per.1 l).comp _)
  obtain ⟨G,cG,_,pG,eG⟩ := globalize (fun x hx => (h x hx).2.1) per.2.1
  obtain ⟨F,cF,_,pF,eF⟩ := globalize (fun x hx => (h x hx).2.2.1) per.2.2
  let d : Driver := ⟨v,c,lip⟩
  have eX (x) (hx : x ∈ z.area a b) : d.X =ᶠ[𝓝 x] X := by
    filter_upwards [ev x hx] with y e
    change tx 1 (v y) = _
    rw [e, ← step y, Function.comp_apply,tx_sp]
  refine ⟨d.solve a G F, d.solve_cd a cG cF, (fun l => d.solve_per a (pv l) (pG l) (pF l)),
    ?_, (fun _ => d.solve_self a), ?_⟩
  · intro x hx
    filter_upwards [eX x hx,eG x hx,eF x hx] with y e q w
    rw [along,← e,d.solve_eq a cG cF,q,w]
    rfl
  · intro x hx l
    have site y (hy : y ∈ z.area a b) := (h y hy).2.2.2
    have m := stays (d := d) p (fun y hy q => by
      rw [(eX y hy).eq_of_nhds]; exact (site y hy).2.2.2 q) hx
    have n := stays_off (fun y hy => (site y hy).1)
      (fun y hy q => by rw [(eX y hy).eq_of_nhds]; exact (site y hy).2.2.1 q) m l
    apply d.solve_zero
    rw [uIcc_of_le hx.1.1]
    exact fun t q => ((eF _ (m q)).eq_of_nhds).trans ((site _ (m q)).2.1 (n t q))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
