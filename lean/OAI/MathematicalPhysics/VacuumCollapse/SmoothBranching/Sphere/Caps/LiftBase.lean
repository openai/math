module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Exterior
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasTransfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cartesian lift of double-null potentials

Basics for the last step of effective cap construction (SB Io1.2):

* Algebra of the spacetime metric block, time orientation, outflow vectors.
* The conformal gauge, using universal quadratic zeros.
* Definitions of the cap metric and curvature (using canonical extensions
  from a dense open set), effective gas and its square root.
* Regularity criterion; matching on seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter _root_.Set DeckStat Bichar Cartan
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

/-! ## Cartesian block algebra -/

variable {x : V 4}

def U (x : V 4) := (1/2 : ℝ) • tx 1 (-angle x)
def Vv (x : V 4) := (1/2 : ℝ) • tx 1 (angle x)
def clock : V 4 := tx 1 0
def radius (x : V 4) := rad (sp x)

lemma clock_eq (x : V 4) : clock = U x + Vv x := by
  rw [U,Vv,← smul_add,← tx_add, neg_add_cancel,← tx_smul]
  norm_num [clock]

@[simp] lemma U_time (x) : U x 0 = 1/2 := by simp [U]

@[simp] lemma Vv_time (x) : Vv x 0 = 1/2 := by simp [Vv]

@[simp] lemma clock_time : clock 0 = 1 := tx_zero ..

lemma rpos (hx : sp x ≠ 0) : 0 < radius x := rad_pos_iff.mpr hx

lemma amp (x : V 4) : radius x • angle x = sp x := rad_smul_dir _

lemma time_mid (x) : ((uv x).1 + (uv x).2) / 2 = x 0 := by rw [uv]; dsimp; ring

lemma time_diff (x) : ((uv x).2 - (uv x).1) / 2 = radius x := by
  rw [uv, radius]; dsimp; ring

lemma angle_unit (hx : sp x ≠ 0) : angle x ⬝ᵥ angle x = 1 := by
  rw [← rad_sq, radius_angle hx, one_pow]

lemma continuous_radius : Continuous radius := continuous_rad.comp continuous_sp

lemma cd_radius {k} (hx : sp x ≠ 0) : ContDiffAt ℝ k radius x :=
  (contDiffAt_rad hx).comp x contDiff_sp.contDiffAt

section

variable (hx : sp x ≠ 0)
include hx

lemma times_lt : (uv x).1 < (uv x).2 := by rarith [time_diff x,rpos hx]

lemma d_angle (w) :
    fderiv ℝ angle x w = (radius x)⁻¹ • (sp w - (angle x ⬝ᵥ sp w) • angle x) := by
  change fderiv ℝ (dir ∘ spCLM 3) x w = _
  rw [fderiv_comp x (by exact (contDiffAt_dir (k := 1) hx).differentiableAt_one)
    (spCLM 3).differentiableAt, ContinuousLinearMap.fderiv]
  exact fderiv_dir hx (sp w)

lemma d_angle_ortho (w) : angle x ⬝ᵥ fderiv ℝ angle x w = 0 := by
  simp [d_angle hx, dotProduct_smul, dotProduct_sub, angle_unit hx]

lemma radial_U : uCov x ⬝ᵥ U x = 1 ∧ vCov x ⬝ᵥ U x = 0 ∧
    fderiv ℝ angle x (U x) = 0 := by
  rw [U, dotProduct_smul, dotProduct_smul,map_smul, u_dot,v_dot,d_angle hx,
    tx_zero,sp_tx,dotProduct_neg,angle_unit hx,neg_one_smul]
  norm_num

lemma radial_Vv : uCov x ⬝ᵥ Vv x = 0 ∧ vCov x ⬝ᵥ Vv x = 1 ∧
    fderiv ℝ angle x (Vv x) = 0 := by
  rw [Vv, dotProduct_smul, dotProduct_smul,map_smul, u_dot,v_dot,d_angle hx,
    tx_zero,sp_tx,angle_unit hx,one_smul]
  norm_num

lemma polar_zero (w : V 4) (time : w 0 = 0) (radial : angle x ⬝ᵥ sp w = 0)
    (angular : fderiv ℝ angle x w = 0) : w = 0 := by
  rw [d_angle hx, radial, zero_smul, sub_zero, smul_eq_zero] at angular
  have e := angular.resolve_left (inv_ne_zero (rpos hx).ne')
  rw [← tx_sp w, time,e]
  simp

lemma polar_ext {v w : V 4} (h : fderiv ℝ uv x v = fderiv ℝ uv x w)
    (e : fderiv ℝ angle x v = fderiv ℝ angle x w) : v = w := by
  have d : fderiv ℝ uv x (v-w) = (0,0) := by rw [map_sub,h,sub_self]; rfl
  rw [d_uv hx,u_dot,v_dot,Prod.mk.injEq] at d
  exact sub_eq_zero.mp (polar_zero hx (v-w) (by rarith [d.1,d.2]) (by rarith [d.1,d.2])
    (by rw [map_sub,e,sub_self]))

end

/-- Metric in double-null block form at a point off axis. -/
structure Form (G : Mat 4 4) (x : V 4) (h a : ℝ) : Prop where
  ne : sp x ≠ 0
  pos : 0 < h
  scale : 0 < a
  eq : G = a • block x h

namespace Form

variable {G : Mat 4 4} {h a : ℝ} (f : Form G x h a)
include f

lemma symm : G.IsSymm := by
  rw [Matrix.IsSymm, f.eq, block, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm (Matrix.vecMulVec (vCov x) _),
    Matrix.transpose_mul, Matrix.transpose_transpose]

lemma bil_eq (v w) : bil G v w = a *
    (-h * ((uCov x ⬝ᵥ v)*(vCov x ⬝ᵥ w) + (vCov x ⬝ᵥ v)*(uCov x ⬝ᵥ w)) +
      (fderiv ℝ angle x v ⬝ᵥ fderiv ℝ angle x w)) := by
  rw [f.eq,smul_bil,block_bil]

lemma bil_U (v) : bil G v (U x) = -(a*h) * (vCov x ⬝ᵥ v) := by
  obtain ⟨p,q,r⟩ := radial_U f.ne
  rw [f.bil_eq,p,q,r,dotProduct_zero]
  ring

lemma bil_Vv (v) : bil G v (Vv x) = -(a*h) * (uCov x ⬝ᵥ v) := by
  obtain ⟨p,q,r⟩ := radial_Vv f.ne
  rw [f.bil_eq,p,q,r,dotProduct_zero]
  ring

lemma bil_clock (v) : bil G v clock = -(2*a*h) * v 0 := by
  rw [clock_eq x,bil_add_right,f.bil_U,f.bil_Vv,u_dot,v_dot]
  ring

lemma sliced : Sliced G := by
  refine sliced_of_pos (u := clock) f.symm ?_ ?_
  · rw [f.bil_clock,clock_time,mul_one]
    exact neg_neg_of_pos (mul_pos (mul_pos zero_lt_two f.scale) f.pos)
  intro v hv vn
  rw [f.bil_eq,u_dot,v_dot,hv,← rad_sq]
  refine mul_pos f.scale ?_
  let k := angle x ⬝ᵥ sp v
  change 0 < -h * ((0-k)*(0+k)+(0+k)*(0-k)) + _
  by_cases r : k = 0
  · have e : fderiv ℝ angle x v ≠ 0 := fun q => vn (polar_zero f.ne _ hv r q)
    rarith [pow_pos (rad_pos_iff.mpr e) 2,r * (h*k)]
  exact add_pos_of_pos_of_nonneg (by rarith [mul_pos f.pos (sq_pos_of_ne_zero r)]) (sq_nonneg _)

end Form

/-! ## Conformal gauge -/

/-- Quadratic defining function. -/
def quad (T : ℝ) (x) := (T - (uv x).1) * (T - (uv x).2)

lemma quad_eq (T x) : quad T x = (T - x 0)^2 - sp x ⬝ᵥ sp x := by
  rw [quad,uv,← rad_sq]; dsimp; ring

lemma cd_quad {k} (T) : ContDiff ℝ k (quad T) := by
  simp_rw [funext (quad_eq T)]
  exact ((contDiff_const.sub (contDiff_apply ..)).pow 2).sub (contDiff_sp.dotProduct contDiff_sp)

lemma dense_offAxis : Dense {x : V 4 | sp x ≠ 0} :=
  (dense_compl_singleton _).preimage ((spCLM 3).isOpenMap (fun y => ⟨tx 0 y,sp_tx 0 y⟩))

lemma dense_quad (T : ℝ) : Dense {x | quad T x ≠ 0} := by
  intro x
  let s : Set ℝ := ({T - radius x}ᶜ ∩ {T + radius x}ᶜ)
  have d : Dense s :=
    (dense_compl_singleton _).inter_of_isOpen_left (dense_compl_singleton _) isOpen_compl_singleton
  have : (𝓝[s] (x 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (d _)
  have h : Tendsto (fun t => tx t (sp x)) (𝓝[s] (x 0)) (𝓝 x) := by
    nth_rw 3 [← tx_sp x]
    exact (continuousAt_id.tx continuousAt_const).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quad, uv, tx_zero, sp_tx]
  change (T - (t - radius x)) * (T - (t + radius x)) ≠ 0
  exact mul_ne_zero (fun e => ht.2 (show t = _ by rarith [e]))
    (fun e => ht.1 (show t = _ by rarith [e]))

/-- Positive conformal gauge on a cap with vertex time `T`. -/
structure CapGauge where
  T : ℝ
  ψ : V 4 → ℝ
  pos (x : V 4) : 0 < ψ x

namespace CapGauge

variable (g : CapGauge)

def Ω (x) := g.ψ x * quad g.T x

lemma cd_Ω {k} (h : ContDiffAt ℝ k g.ψ x) : ContDiffAt ℝ k g.Ω x :=
  h.mul (cd_quad _).contDiffAt

lemma dense : Dense {x | g.Ω x ≠ 0} :=
  (dense_quad g.T).mono fun _ h => mul_ne_zero (g.pos _).ne' h

def region : Set (V 4) := {x | sp x ≠ 0 ∧ g.Ω x ≠ 0}

lemma dense_region : Dense g.region :=
  dense_offAxis.inter_of_isOpen_left g.dense (isOpen_ne_fun continuous_sp continuous_const)

end CapGauge

/-! ## Developing fields -/

section

variable {E : Type} [TopologicalSpace E] [T2Space E] [Nonempty E]

def continueFrom (s : Set (V 4)) (f : V 4 → E) (x : V 4) : E := limUnder (𝓝[s] x) f

lemma realize {s : Set (V 4)} (hs : Dense s) {f h : V 4 → E}
    (c : ContinuousAt h x) (eq : ∀ᶠ y in 𝓝 x, y ∈ s → f y = h y) :
    continueFrom s f x = h x := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs _)
  have e : f =ᶠ[𝓝[s] x] h := eventually_nhdsWithin_iff.mpr eq
  exact (c.continuousWithinAt.tendsto.congr' e.symm).limUnder_eq

lemma realize_germ {s : Set (V 4)} (hs : Dense s) {f h : V 4 → E}
    (c : ∀ᶠ y in 𝓝 x, ContinuousAt h y) (eq : ∀ᶠ y in 𝓝 x, y ∈ s → f y = h y) :
    continueFrom s f =ᶠ[𝓝 x] h := by
  filter_upwards [c, eventually_eventually_nhds.mpr eq] with y c' eq'
  exact realize hs c' eq'

end

/-- Evaluation of the root at a past-raising null covector, from the
double-null potential and absolute radial covector components. Angular
momentum is reconstructed from these two; we use division by zero for
radial covectors. -/
def raw (p : Pixel) (u v : ℝ) : ℝ :=
  let j := Real.sqrt (2 * u * v / p.h)
  p.φ (v/j) / j^2 / Real.sqrt Real.pi

structure CanvasCap extends CapGauge where
  F : DN

namespace CanvasCap

variable (s : CanvasCap)

/-- Unphysical metric off Scri and axis. -/
def target : Met := fun x => s.Ω x ^ 2 • s.F.metric x

def g := continueFrom s.region s.target

def physical : Met := fun x => (s.Ω x)⁻¹ ^ 2 • s.g x

def curvature (x : V 4) := s.Ω x • Coord.riemann s.physical x

def cap : Cap where
  g := s.g
  Ω := s.Ω
  d := continueFrom {x | s.Ω x ≠ 0} s.curvature

def root : Glow := fun x p =>
  if sp x = 0 then 0
  else
    let q := wav (s.g x) p
    raw (s.F (uv x)) |q ⬝ᵥ U x| |q ⬝ᵥ Vv x|

def gas : Glow := s.root ^ 2

@[simp] lemma root_zero (x : V 4) : s.root x 0 = 0 := by
  simp [root,raw]

lemma root_dark (h : s.F.φ (uv x) = 0) : s.root x = 0 := by
  rw [DN.φ] at h
  funext p
  simp [root, raw, h]

lemma gas_sq (x : V 4) (p) : s.gas x p = s.root x p ^ 2 := rfl

/-- Pointwise conclusions needed also for cap geometry and joining. -/
structure Holds (k : ℕ) (x : V 4) : Prop where
  cap : s.cap.Regular k 0 x
  radiant : Radiant k s.cap.g s.gas x
  ein : s.cap.Ω x ≠ 0 → Coord.einstein s.cap.physical x =
    s.cap.Ω x ^ 2 • Render.Gas.tensor (s.cap.g x) (s.gas x)
  cd {p : V 3} : p ≠ 0 → ContDiffAt ℝ k (Function.uncurry s.root) (x,p)
  polar : sp x ≠ 0 → ∃ a, Form (s.g x) x (s.F.h (uv x)) a
  value : sp x ≠ 0 → s.Ω x ≠ 0 → s.physical x = s.F.metric x
  temporal : ∃ a : ℝ, 0 < a ∧ ∀ v, bil (s.g x) v clock = -a * v 0

def Good (k : ℕ) (x : V 4) := ∀ᶠ y in 𝓝 x, s.Holds k y

open Render.Gas

/-- Criterion with a local curvature extension; transport and homogeneity
stated for the root. -/
structure Local (k : ℕ) (x : V 4) : Prop where
  cd_g : ContDiffAt ℝ k s.g x
  cd_Ω : ContDiffAt ℝ k s.Ω x
  sliced : Sliced (s.g x)
  cd {p : V 3} : p ≠ 0 → ContDiffAt ℝ k (Function.uncurry s.root) (x,p)
  homo : Homo (-2) (s.root x)
  transport {p : V 3} : p ≠ 0 → liouville s.g s.root x p = 0
  ein : s.Ω x ≠ 0 → Coord.einstein s.physical x = tensor (s.physical x) (s.gas x)
  extend : ∃ D, ContDiffAt ℝ k D x ∧
    ∀ᶠ y in 𝓝 x, s.Ω y ≠ 0 → D y = s.curvature y
  polar : sp x ≠ 0 → ∃ a, Form (s.g x) x (s.F.h (uv x)) a
  target : x ∈ s.region → s.g x = s.target x
  axis : sp x = 0 → ∃ a : ℝ, 0 < a ∧ ∀ v, bil (s.g x) v clock = -a * v 0

variable {s} {k : ℕ}

namespace Local
variable (l : s.Local k x)
include l

lemma temporal : ∃ a : ℝ, 0 < a ∧ ∀ v, bil (s.g x) v clock = -a * v 0 := by
  by_cases h : sp x = 0
  · exact l.axis h
  obtain ⟨_,f⟩ := l.polar h
  exact ⟨_,mul_pos (mul_pos zero_lt_two f.scale) f.pos,f.bil_clock⟩

lemma radiant (hk : 1 ≤ k) : Radiant k s.g s.gas x where
  homo c p hc hp := by
    rw [gas_sq, l.homo hc hp, mul_pow, gas_sq, sq (c ^ (-2 : ℤ)),
      ← zpow_add₀ hc.ne']
    rfl
  zero := by simp [gas_sq]
  cd hp := (l.cd hp).pow 2
  liouville {p} hp := by
    change fderiv ℝ (fun y => Function.uncurry s.root y ^ 2) (x,p) _ = 0
    have d := (l.cd hp).differentiableAt (by exact_mod_cast (show k ≠ 0 by omega))
    rw [(d.hasFDerivAt.pow 2).fderiv]
    have t := l.transport hp
    unfold Render.Gas.liouville at t
    rw [smul_apply,t,smul_zero]

lemma regular (h : ∀ᶠ y in 𝓝 x, Sliced (s.g y)) : s.cap.Regular k 0 x := by
  obtain ⟨D,c,e⟩ := l.extend
  have t : s.cap.d =ᶠ[𝓝 x] D :=
    realize_germ s.dense ((c.eventually (by simp)).mono fun _ => ContDiffAt.continuousAt)
      (e.mono fun _ d hy => (d hy).symm)
  refine ⟨l.cd_g,l.cd_Ω,c.congr_of_eventuallyEq t,h, .of_forall s.dense,?_⟩
  filter_upwards [t,e] with y d de
  intro hy
  rw [d,de hy]
  unfold curvature
  have r : defect 0 s.cap.physical y = Coord.riemann s.physical y := by
    ext
    simp only [Cartan.defect,zero_mul,add_zero]
    rfl
  rw [r]; rfl

lemma holds (hk : 1 ≤ k) (h : ∀ᶠ y in 𝓝 x, Sliced (s.g y)) : s.Holds k x where
  cap := l.regular h
  radiant := l.radiant hk
  cd := l.cd
  polar := l.polar
  temporal := l.temporal
  value hx ne := by
    rw [physical,l.target ⟨hx,ne⟩,CanvasCap.target, smul_smul, ← mul_pow,
      inv_mul_cancel₀ ne, one_pow,one_smul]
  ein hx := by
    change Coord.einstein s.physical x = _
    change s.Ω x ≠ 0 at hx
    rw [l.ein hx, physical,tensor_scale (sq_pos_of_ne_zero (inv_ne_zero hx)),
      ← inv_pow, inv_inv]
    rfl

end Local

lemma good (hk : 1 ≤ k) (h : ∀ᶠ y in 𝓝 x, s.Local k y) : s.Good k x := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y l
  exact l.self_of_nhds.holds hk (l.mono fun _ hy => hy.sliced)

end CanvasCap

/-! ## Regularity of the block -/

lemma cd_block {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {z : E → V 4} {h : E → ℝ} {k}
    (cz : ContDiffAt ℝ k z x) (ch : ContDiffAt ℝ k h x) (ne : sp (z x) ≠ 0) :
    ContDiffAt ℝ k (fun y => block (z y) (h y)) x := by
  have cu : ContDiffAt ℝ k uCov (z x) := contDiffAt_const.tx (cd_angle ne).neg
  have cv : ContDiffAt ℝ k vCov (z x) := contDiffAt_const.tx (cd_angle ne)
  have outer {f g : V 4 → V 4} (cf : ContDiffAt ℝ k f (z x)) (cg : ContDiffAt ℝ k g (z x)) :
      ContDiffAt ℝ k (fun y => Matrix.vecMulVec (f y) (g y)) (z x) :=
    contDiffAt_matrix.2 fun i j => (contDiffAt_pi.mp cf i).mul (contDiffAt_pi.mp cg j)
  have J : ContDiffAt ℝ k (jacmat angle) (z x) := (cd_angle ne).jacmat le_rfl
  exact (ch.neg.smul (((outer cu cv).add (outer cv cu)).comp x cz)).add
    ((J.matrix_transpose.matrix_mul J).comp x cz)

/-! ## Matching through the seam

Matching in the DN chart gives the same first jet of metric after time
reversal (ergo the same Cauchy data in matched orientation). Under this
reversal a past-raising covector changes spatial momentum sign, and
u and v components are interchanged; thus the scalar gas matching
condition gives equal brightness.
-/

namespace Seam

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

structure Agree (f g : E → F) (x : E) : Prop where
  eq : f x = g x
  first : ∃ D : E →L[ℝ] F, HasFDerivAt f D x ∧ HasFDerivAt g D x

variable {f g : E → F} {x : E}

namespace Agree

lemma refl (df : DifferentiableAt ℝ f x) : Agree f f x :=
  ⟨rfl,_,df.hasFDerivAt,df.hasFDerivAt⟩

lemma comp {f' g' : F → G} (h : Agree f' g' (f x)) (k : Agree f g x) :
    Agree (f' ∘ f) (g' ∘ g) x := by
  obtain ⟨D,a,b⟩ := k.first
  obtain ⟨D',c,d⟩ := h.first
  rw [k.eq] at d
  exact ⟨h.eq.trans (congrArg _ k.eq), _, c.comp x a, d.comp x b⟩

lemma pair {f' g' : E → G} (h : Agree f g x) (k : Agree f' g' x) :
    Agree (fun y => (f y, f' y)) (fun y => (g y, g' y)) x := by
  obtain ⟨D,a,b⟩ := h.first
  obtain ⟨D',c,d⟩ := k.first
  exact ⟨Prod.ext h.eq k.eq, _, a.prodMk c, b.prodMk d⟩

end Agree
end

lemma scalar {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (fixed : flip z = z)
    (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z)
    (e : f z = g z) (p : dv f z = -du g z) (q : dv g z = -du f z) :
    Agree f (g ∘ flip) z := by
  have d : DifferentiableAt ℝ g (flip z) := by rwa [fixed]
  have eq : fderiv ℝ f z = fderiv ℝ (g ∘ flip) z := by
    refine DFunLike.ext _ _ ?_
    rintro ⟨a,b⟩
    rw [show (a,b) = a • ((1,0) : ℝ × ℝ) + b • (0,1) by ext <;> simp,
      map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      ← du, ← dv, ← du, ← dv, du_flip d,dv_flip d,fixed,q,p,neg_neg]
  refine ⟨by simpa [fixed], _, df.hasFDerivAt, ?_⟩
  rw [eq]
  exact (d.comp z ((cd_flip (k := 1)).differentiable (by simp) z)).hasFDerivAt

lemma slice {g g' : Met} {t y} (h : Agree g g' (tx t y)) :
    Coord.sliceData g t y = Coord.sliceData g' t y := by
  obtain ⟨_,a,b⟩ := h.first
  have c : Coord.christ g (tx t y) = Coord.christ g' (tx t y) := by
    unfold Coord.christ pd
    rw [h.eq,a.fderiv,b.fderiv]
  unfold Coord.sliceData Coord.second Coord.acc Coord.along Coord.christApply
  rw [h.eq,c]

abbrev τ := resize (-1) 1

lemma τ_uv (x) : uv (τ x) = flip (uv x) := by
  simp [uv, τ, flip]
  constructor <;> ring

lemma τ_block (hx : sp x ≠ 0) (h) : pull (block (τ x) h) (jacmat τ x) = block x h := by
  apply bil_ext
  intro v w
  rw [bil_pull,Resize.jac_mulVec,Resize.jac_mulVec,block_bil,block_bil]
  have k : sp (τ x) ≠ 0 := by simpa [τ]
  simp only [u_dot,v_dot,d_angle k, d_angle hx]
  simp only [τ,angle,radius,Resize.time,Resize.space,neg_one_mul,one_smul]
  congr 2
  ring

lemma pullback_flip (F : DN) (hx : sp x ≠ 0) :
    Coord.pullback τ F.metric x = DN.metric (F ∘ flip) x := by
  rw [Coord.pullback, DN.metric, smul_pull, τ_block hx, τ_uv]
  rfl

lemma τ_U (x) : τ (U x) = -Vv x := by
  rw [U, Vv, map_smul, Resize.tx_eq, one_smul, mul_one, tx_neg, smul_neg]

lemma τ_Vv (x) : τ (Vv x) = -U x := by
  rw [Vv, U, map_smul, Resize.tx_eq, one_smul, mul_one, ← smul_neg, ← tx_neg, neg_neg]

lemma metric_jet {F G : DN} (hx : sp x ≠ 0) (ne : F.ρ (uv x) ≠ 0)
    (hh : Agree F.h (G.h ∘ flip) (uv x)) (hr : Agree F.ρ (G.ρ ∘ flip) (uv x)) :
    Agree F.metric (DN.metric (G ∘ flip)) x := by
  let build (z : V 4 × ℝ × ℝ) := (z.2.2 ^ 2)⁻¹ • block z.1 z.2.1
  have cd : ContDiffAt ℝ 1 build (x,F.h (uv x),F.ρ (uv x)) :=
    ((contDiffAt_snd.snd.pow 2).inv (pow_ne_zero _ ne)).smul
      (cd_block contDiffAt_fst contDiffAt_snd.fst hx)
  exact (Agree.refl cd.differentiableAt_one).comp
    (f := fun y => (y,F.h (uv y),F.ρ (uv y))) ((Agree.refl differentiableAt_id).pair
    ((hh.pair hr).comp (Agree.refl (cd_uv hx).differentiableAt_one)))

open Render.Gas

lemma raw_match {F G : DN} {z} (h : F.Match G z) (p : 0 < F.h z)
    {u v : ℝ} (pu : 0 ≤ u) (pv : 0 ≤ v) :
    raw (F z) u v = raw (G z) v u := by
  unfold raw
  have eh : (F z).h = (G z).h := h.lapse
  rw [← eh, show 2*v*u = 2*u*v by ring]
  let j := Real.sqrt (2*u*v/F.h z)
  symm
  change G.φ z (u/j) / j^2 / Real.sqrt Real.pi =
    F.φ z (v/j) / j^2 / Real.sqrt Real.pi
  rcases pv.eq_or_lt with e|vp
  · subst v
    simp [j]
  by_cases jp : j = 0
  · simp [jp]
  rw [h.gas _ (div_pos vp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm jp)))]
  have sqj : j^2 = 2*u*v/F.h z := Real.sq_sqrt (by positivity)
  have eq : F.h z / (2*(v/j)) = u/j := by
    field_simp at sqj ⊢
    rarith [sqj]
  rw [eq]

lemma wav_τ {H K : Mat 4 4} (t : Transfer K (jacmat τ x) (-1) H 1)
    (p : V 3) (w) :
    wav H p ⬝ᵥ w = -(wav K (-p) ⬝ᵥ τ w) := by
  have h := t.back_wav_cross p
  rw [Resize.cross (by simp) one_ne_zero, inv_one, one_smul,
    neg_one_smul, neg_one_smul] at h
  rw [← Resize.jac_mulVec (-1) 1 x w, ← transpose_mulVec_dot,h, neg_dotProduct, neg_neg]

end Seam

namespace CanvasCap

variable {s : CanvasCap} {k : ℕ}

lemma Good.metric_eq (h : s.Good k x) (hx : sp x ≠ 0) (p : s.Ω x ≠ 0) :
    s.physical =ᶠ[𝓝 x] s.F.metric := by
  have c : ContinuousAt s.Ω x := (h.self_of_nhds.cap.cd_Ω).continuousAt
  filter_upwards [h,off_axis hx,c.eventually_ne p] with _ h a b
  exact h.value a b

lemma physical_one (h : ∀ᶠ y in 𝓝 x, s.Ω y = 1) :
    s.physical =ᶠ[𝓝 x] s.g := by
  filter_upwards [h] with _ e
  simp [physical,e]

/-- Point on the cut in unit physical gauge. -/
structure Face (s : CanvasCap) (k n : ℕ) (x : V 4) : Prop where
  good : s.Good k x
  ne : sp x ≠ 0
  unit : ∀ᶠ y in 𝓝 x, s.Ω y = 1
  reg : s.F.Regular n (uv x)
  area : s.F.ρ (uv x) ≠ 0

namespace Face
variable {n : ℕ} (h : s.Face k n x)
include h

lemma eq_g : s.g =ᶠ[𝓝 x] s.F.metric :=
  (physical_one h.unit).symm.trans (h.good.metric_eq h.ne (by rw [h.unit.self_of_nhds]; simp))

lemma eq_physical : s.physical =ᶠ[𝓝 x] s.F.metric :=
  (physical_one h.unit).trans h.eq_g

lemma sliced : Sliced (s.g x) := h.good.self_of_nhds.cap.sliced.self_of_nhds

lemma eventually (hn : 1 ≤ n) : ∀ᶠ y in 𝓝 x, s.Face k n y := by
  have a := h.reg.cd_ρ.continuousAt.eventually_ne h.area
  filter_upwards [eventually_eventually_nhds.mpr h.good, off_axis h.ne,
    eventually_eventually_nhds.mpr h.unit,
    continuous_uv.continuousAt.eventually ((h.reg.eventually hn).and a)] with y g e u r
  exact ⟨g,e,u,r.1,r.2⟩

end Face

open Seam

lemma seam [SecondAPI] {y : V 3} {t : CanvasCap} {n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (a : s.Face k n (tx 0 y)) (b : t.Face k n (tx 0 y))
    (p : s.F.Match t.F (uv (tx 0 y))) (q : t.F.Match s.F (uv (tx 0 y))) :
    Coord.sliceData s.physical 0 y = (Coord.sliceData t.physical 0).flipK y ∧
    ∀ p, s.gas (tx 0 y) p = t.gas (tx 0 y) (-p) := by
  let x := tx 0 y
  have fixed : τ x = x := by simp [x, τ]
  have f : flip (uv x) = uv x := by rw [← τ_uv,fixed]
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have jet := metric_jet a.ne a.area
    (scalar f (a.reg.cd_h (k := 1) hn).differentiableAt_one
      (b.reg.cd_h (k := 1) hn).differentiableAt_one p.lapse p.dv_h q.dv_h)
    (scalar f (a.reg.cd_ρ.differentiableAt n0) (b.reg.cd_ρ.differentiableAt n0)
      p.area p.dv_ρ q.dv_ρ)
  have eq : DN.metric (t.F ∘ flip) =ᶠ[𝓝 x] Coord.pullback τ t.g := by
    have l : Tendsto τ (𝓝 x) (𝓝 x) := by simpa only [fixed] using τ.continuous.tendsto x
    filter_upwards [off_axis a.ne,l.eventually b.eq_g] with z nz e
    rw [← pullback_flip _ nz, Coord.pullback,Coord.pullback,e]
  constructor
  · have w : Coord.IsMetricAt 1 t.g x := by
      have h := b.good.self_of_nhds.cap
      exact ⟨h.cd_g.of_le (by exact_mod_cast hk), h.sliced.mono fun _ j => j.isSymm, b.sliced.det_ne⟩
    refine (Coord.sliceData_congr a.eq_physical).trans ((slice jet).trans
      ((Coord.sliceData_congr eq).trans ((Resize.flip w b.sliced).trans ?_)))
    simp only [Data.flipK, Data.h, Data.k]
    rw [Coord.sliceData_congr (physical_one b.unit)]
  · have e : s.g x = pull (t.g x) (jacmat τ x) := by
      refine a.eq_g.eq_of_nhds.trans (jet.eq.trans (eq.eq_of_nhds.trans ?_))
      rw [Coord.pullback,fixed]
    have tr : Render.Gas.Transfer (t.g x) (jacmat τ x) (-1) (s.g x) 1 := by
      rw [e]
      exact (Resize.slice ..).transfer b.sliced (Resize.det (by simp) one_ne_zero x)
        (by norm_num) (by rw [Resize.jac_time]; norm_num)
    intro v
    rw [gas_sq, gas_sq]
    congr 1
    change s.root x v = t.root x (-v)
    simp only [root, ite_eq_right (show sp x ≠ 0 from a.ne)]
    rw [wav_τ tr,wav_τ tr,τ_U,τ_Vv,dotProduct_neg,dotProduct_neg,neg_neg,neg_neg]
    exact raw_match p a.reg.pos (abs_nonneg _) (abs_nonneg _)

end CanvasCap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
