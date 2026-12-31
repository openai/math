module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereRigidityFinite

/-!
# A local dispersive chart

Following CLK L4a, modulo simplifications
explained there. Parts of this file:

* Vertex (polar transport normalization)
* Align (stationary tail alignment and matching; construction)
* Regular (chart properties, orientation and regularity calculus)
* Decay (conormal metric estimates)
* Assembly

Finite regularity budget for this file:
250 for leg data; 247 for k; 246 for Gram; one more derivative spent
per scalar transport solution (245 for H, 244 for w) and per division
in matching (so the model chart is of class 242). The conormal argument
itself just tracks through 65 derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Topology NP Coord
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

local notation "E" => V 4
local notation "M" => Mat 4 4
local notation "η" => eta 4

/-!
## Vertex: Transport normalization

Starting from polar variables `k` (`NP.Leg.Polar`), we transport the Gram
of `dk` and construct `w` solving the transport equations there. We give the
Gram calculation for the chart `k/Ω + v` with a general `v`, isolating terms
in `N(v−w)` and `Ω·dv`. With `v=w` the Gram error is regularly divisible by `Ω`
everywhere on the basin (`Normalized.gram_raw`).
-/

section Vertex

variable {x : E}

section
open scoped TensorRing.Gen
variable {g : E → M} {u v : E → ℝ}

def δ (u : E → ℝ) (x : E) : E := fun i => pd i u x

theorem δ_apply (u : E → ℝ) (x a : E) : δ u x ⬝ᵥ a = fderiv ℝ u x a := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]; rfl

theorem jac_apply (k : E → E) (x a : E) (i : Fin 4) :
    jacmat k x i ⬝ᵥ a = fderiv ℝ k x a i := congrFun (jacmat_mulVec k x a) i

theorem δ_row {k : E → E} (h : DifferentiableAt ℝ k x) (i : Fin 4) :
    δ (fun y => k y i) x = jacmat k x i := by
  funext
  exact pd_apply h i

theorem δ_cd (h : ContDiffAt ℝ 247 u x) : ContDiffAt ℝ 246 (δ u) x :=
  contDiffAt_pi.mpr fun _ => h.pd _ le_rfl

theorem gradUp_eq (g : E → M) (u : E → ℝ) (x : E) :
    gradUp g u x = (g x)⁻¹ *ᵥ δ u x := rfl

private theorem pairing [CurvatureAPI] (G : IsMetricAt 250 g x)
    (hu : ContDiffAt ℝ 247 u x) (hv : ContDiffAt ℝ 247 v x) (a : E) :
    fderiv ℝ (fun y => δ u y ⬝ᵥ gradUp g v y) x a =
      bil (hessian g u x) a (gradUp g v x) +
      bil (hessian g v x) a (gradUp g u x) := by
  rw [fderiv_apply_eq_sum_pd]
  have du := (δ_cd hu).differentiableAt (by decide)
  have dv := ((G.of_le (show 246 ≤ _ by decide)).gradUp_contDiffAt hv).differentiableAt (by decide)
  have pdδ (i j) : pd i (δ u) x j = hessian g u x i j +
      ∑ r, christ g x r i j * δ u x r := by
    rw [← pd_apply du]
    exact Coord.pd_pd_eq g u x i j
  simp only [pd_dotProduct du dv]
  simp only [bil, Matrix.mulVec, dotProduct, smul_eq_mul, pdδ,
    (G.of_le (by decide)).pd_gradUp (hv.of_le (by decide)), gradUp_apply g u]
  simp only [δ]
  tensor_ring! [G.isSymm.inv.apply]

end

variable {l : Leg}

/-- Polar normalization, before the second transport correction. -/
structure Seed (l : Leg) where
  good : l.Good 250
  B : Set E
  k : E → E
  polar : l.Polar 250 B k

def sym (a b : E) : M := Matrix.vecMulVec a b + Matrix.vecMulVec b a

namespace Seed
variable (s : Seed l)

theorem nb (h : x ∈ s.B) : ∀ᶠ y in 𝓝 x, y ∈ s.B := s.polar.isOpen.mem_nhds h
theorem face (h : x ∈ l.face) : x ∈ s.B := s.polar.face_sub h
theorem tip : l.v ∈ s.B := s.face s.good.vertex
theorem eqs (h : x ∈ s.B) : l.Equations 250 x := s.polar.equations x h
theorem cdk (h : x ∈ s.B) : ContDiffAt ℝ 247 s.k x := s.polar.cd x h
theorem dk (h : x ∈ s.B) : DifferentiableAt ℝ s.k x := (s.cdk h).differentiableAt (by decide)

/-- Gram matrix of dk in the unphysical metric. -/
def polarGram (x : E) : M := pull (l.g x)⁻¹ (jacmat s.k x)ᵀ

theorem polarGram_tip : s.polarGram l.v = η := by
  have hd := (s.eqs s.tip).metric.det_ne
  rw [← s.polar.basis] at hd
  rw [polarGram, pull, ← s.polar.basis, Matrix.transpose_transpose,
    push_inv_pull _ (pull_det_ne_iff.mp hd).2, inv_eta]

def u (i : Fin 4) (x : E) : ℝ := s.k x i

def C (i : Fin 4) (x : E) : ℝ := δ l.s x ⬝ᵥ gradUp l.g (s.u i) x

def source (i j : Fin 4) (x : E) : ℝ :=
  bil (schouten l.g x) (gradUp l.g (s.u j) x) (gradUp l.g (s.u i) x)

theorem cdu (h : x ∈ s.B) (i : Fin 4) : ContDiffAt ℝ 247 (s.u i) x :=
  contDiffAt_pi.mp (s.cdk h) i

theorem cdgrad (h : x ∈ s.B) (i : Fin 4) : ContDiffAt ℝ 246 (gradUp l.g (s.u i)) x :=
  ((s.eqs h).metric.of_le (by decide)).gradUp_contDiffAt (s.cdu h i)

theorem tu (h : x ∈ s.B) (i : Fin 4) :
    fderiv ℝ (s.u i) x (l.N x) = l.s x * s.u i x := by
  unfold u
  rw [← δ_apply, δ_row (s.dk h), jac_apply, s.polar.transport x h]
  rfl

private theorem hess [CurvatureAPI] (h : x ∈ s.B) (i : Fin 4) (a : E) :
    bil (hessian l.g (s.u i) x) (l.N x) a =
      s.u i x * (δ l.s x ⬝ᵥ a) +
      l.Ω x * bil (schouten l.g x) a (gradUp l.g (s.u i) x) := by
  have he : (fun y => δ (s.u i) y ⬝ᵥ gradUp l.g l.Ω y) =ᶠ[𝓝 x]
      (fun y => l.s y * s.u i y) := by
    filter_upwards [s.nb h] with y hy using (δ_apply ..).trans (s.tu hy i)
  have G := s.eqs h
  have u := s.cdu h i
  have hbil : bil (l.g x) a (gradUp l.g (s.u i) x) = fderiv ℝ (s.u i) x a :=
    (bil_raise_right G.metric.det_ne a _).trans (δ_apply ..)
  have P := pairing G.metric u (G.cdΩ.of_le (by decide)) a
  rw [he.fderiv_eq, fderiv_fun_mul (G.cds.differentiableAt (by decide))
      (u.differentiableAt (by decide)), G.hess, sub_bil, smul_bil, smul_bil, hbil,
    add_apply, smul_apply, smul_apply] at P
  have hs := (G.metric.of_le (by decide)).isSymm_hessian (u.of_le (by decide))
  rw [hs.bil_comm, δ_apply, Leg.N]
  linear_combination -P

theorem polarGram_transport [CurvatureAPI] (h : x ∈ s.B) (i j : Fin 4) :
    fderiv ℝ (fun y => s.polarGram y i j) x (l.N x) =
      s.u i x * s.C j x + s.u j x * s.C i x +
      l.Ω x * (s.source i j x + s.source j i x) := by
  have he : (fun y => s.polarGram y i j) =ᶠ[𝓝 x]
      (fun y => δ (s.u i) y ⬝ᵥ gradUp l.g (s.u j) y) := by
    filter_upwards [s.nb h] with y hy
    unfold u
    rw [polarGram, pull_apply, gradUp_eq, δ_row (s.dk hy), δ_row (s.dk hy)]
    rfl
  rw [he.fderiv_eq, pairing (s.eqs h).metric (s.cdu h i) (s.cdu h j),
    s.hess h, s.hess h]
  unfold C source
  ring

theorem cd_polarGram (h : x ∈ s.B) : ContDiffAt ℝ 246 s.polarGram x :=
  let m := (s.eqs h).metric
  ((m.contDiffAt.matrix_inv m.det_ne).of_le (by decide)).pull
    ((s.cdk h).jacmat le_rfl).matrix_transpose

include s in
theorem N_tip : l.N l.v = 0 := by
  have e : δ l.Ω l.v = 0 := by funext i; simp [δ, pd, s.good.crit]
  rw [Leg.N, gradUp_eq, e, Matrix.mulVec_zero]

theorem C_tip (i : Fin 4) : s.C i l.v = 0 := by
  rw [C, δ_apply, (s.eqs s.tip).ds, s.N_tip, bil_zero_right, neg_zero]

def CdOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ∞ω) (u : E → F) : Prop :=
  ∀ y ∈ s.B, ContDiffAt ℝ r u y

private theorem solve_pair (i : Fin 4) :
    ∃ b w : E → ℝ, s.CdOn 245 b ∧ s.CdOn 244 w ∧
      (∀ y ∈ s.B, fderiv ℝ b y (l.N y) + l.s y * b y = s.C i y) ∧
      (∀ y ∈ s.B, fderiv ℝ w y (l.N y) = b y) := by
  have cd : s.CdOn 246 (s.C i) := fun y hy =>
    (δ_cd ((s.eqs hy).cds.of_le (by decide))).dotProduct (s.cdgrad hy i)
  obtain ⟨b, c, t, -⟩ := s.polar.solve 245 (by decide) (by decide) 1 (s.C i) cd (by simp)
  simp only [Nat.cast_one, one_mul] at t
  have tv := t _ s.tip
  rw [s.N_tip, map_zero, zero_add, s.C_tip] at tv
  obtain ⟨w, cw, tw, -⟩ := s.polar.solve 244 (by decide) (by decide) 0 b c
    (fun _ => (mul_eq_zero.mp tv).resolve_left s.good.s_neg.ne)
  exact ⟨b, w, c, cw, t, by simpa using tw⟩

private theorem solve_err (i j : Fin 4) :
    ∃ h : E → ℝ, s.CdOn 245 h ∧
      ∀ y ∈ s.B, fderiv ℝ h y (l.N y) + 2*l.s y * h y =
        s.source i j y + s.source j i y := by
  have c a b : s.CdOn 246 (s.source a b) := fun y hy =>
    ((s.eqs hy).metric.schouten_contDiffAt (by decide)).bil (s.cdgrad hy b) (s.cdgrad hy a)
  obtain ⟨h, ch, t, -⟩ := s.polar.solve 245 (by decide) (by decide) 2 _
    (fun y hy => (c i j y hy).add (c j i y hy)) (by simp)
  exact ⟨h, ch, by simpa using t⟩

end Seed

/-- The correction and the transported identity. -/
structure Normalized (l : Leg) extends Seed l where
  w : E → E
  H : E → M
  sw : toSeed.CdOn 244 w
  sH : toSeed.CdOn 245 H
  transported {x : E} : x ∈ B → toSeed.polarGram x =
    η + sym (k x) (jacmat w x *ᵥ l.N x) + l.Ω x • H x

theorem normalize [CurvatureAPI] (s : Seed l) : ∃ n : Normalized l, n.toSeed = s := by
  choose b w cb cw tb tw using s.solve_pair
  choose H cH tH using s.solve_err
  let W y i := w i y
  have cW : s.CdOn 244 W := fun y hy => contDiffAt_pi.mpr (fun i => cw i y hy)
  refine ⟨⟨s, W, fun y => Matrix.of fun i j => H i j y, cW,
    fun y hy => contDiffAt_matrix.mpr (fun i j => cH i j y hy), ?_⟩, rfl⟩
  intro x hx
  ext i j
  let F y := s.polarGram y i j -
    (s.u i y * b j y + s.u j y * b i y + l.Ω y * H i j y)
  have t (y) (hy : y ∈ s.B) : DifferentiableAt ℝ F y ∧ fderiv ℝ F y (l.N y) = 0 := by
    have dm := ((s.cd_polarGram hy).matrix_elem i j).differentiableAt (by decide)
    have du a := (s.cdu hy a).differentiableAt (by decide)
    have db a := (cb a y hy).differentiableAt (by decide)
    have dΩ := (s.eqs hy).cdΩ.differentiableAt (by decide)
    have dH := (cH i j y hy).differentiableAt (by decide)
    have d1 := (du i).fun_mul (db j)
    have d2 := (du j).fun_mul (db i)
    have d3 := dΩ.fun_mul dH
    refine ⟨dm.sub ((d1.add d2).add d3), ?_⟩
    unfold F
    rw [fderiv_fun_sub dm ((d1.fun_add d2).fun_add d3),
      fderiv_fun_add (d1.fun_add d2) d3, fderiv_fun_add d1 d2,
      fderiv_fun_mul (du i) (db j), fderiv_fun_mul (du j) (db i), fderiv_fun_mul dΩ dH]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, s.polarGram_transport hy,
      s.tu hy, (s.eqs hy).norm]
    linear_combination -(s.u i y)*(tb j y hy) - s.u j y * tb i y hy - l.Ω y * tH i j y hy
  have e := s.polar.constant F (fun y hy => (t y hy).1) (fun y hy => (t y hy).2) x hx
  have fv : F l.v = η i j := by
    simp [F, s.polarGram_tip, Seed.u, s.polar.tip, show l.Ω l.v = 0 from s.good.vertex.2]
  have bw (a) : (jacmat W x *ᵥ l.N x) a = b a x := by
    change jacmat W x a ⬝ᵥ _ = _
    rw [← δ_row ((cW x hx).differentiableAt (by decide)), δ_apply]
    exact tw a x hx
  simp only [sym, Matrix.add_apply, Matrix.vecMulVec_apply, bw,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← e.trans fv]
  unfold F Seed.u
  ring

/-- Gram matrix (on covectors) of chart derivatives. -/
def gram (l : Leg) (q : E → E) (x : E) : M :=
  pull (l.g x)⁻¹ (l.Ω x • jacmat q x)ᵀ

/-- Cross terms in Gram formulas. -/
def cross (g A B : M) : M := A * g * Bᵀ

theorem dyad (a b c : E) : Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm ..

theorem jac_add {f g : E → E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacmat (fun y => f y + g y) x = jacmat f x + jacmat g x := by
  ext
  rw [jacmat_apply, pd_fun_add hf hg]
  rfl

theorem jac_smul {f : E → ℝ} {k : E → E}
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) :
    jacmat (fun y => f y • k y) x = Matrix.vecMulVec (k x) (δ f x) + f x • jacmat k x := by
  ext
  rw [jacmat_apply, pd_fun_smul hf hk]
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem jac_ratio {f : E → ℝ} {k : E → E}
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) (ne : f x ≠ 0) :
    f x • jacmat (fun y => (f y)⁻¹ • k y) x =
      jacmat k x - Matrix.vecMulVec ((f x)⁻¹ • k x) (δ f x) := by
  have eq : (fun y => f y • (f y)⁻¹ • k y) =ᶠ[𝓝 x] k :=
    (hf.continuousAt.eventually_ne ne).mono fun y hy => smul_inv_smul₀ hy _
  have d := eq.jacmat_eq
  rw [jac_smul hf ((hf.fun_inv ne).fun_smul hk)] at d
  exact eq_sub_of_add_eq' d

namespace Seed

variable (s : Seed l)

/-- The chart, with a momentarily arbitrary correction. -/
def chart (v : E → E) (x : E) : E := (l.Ω x)⁻¹ • s.k x + v x

def frame (v : E → E) (x : E) : M := jacmat s.k x + l.Ω x • jacmat v x

variable {v : E → E}

theorem cd_chart (h : x ∈ s.B) (ne : l.Ω x ≠ 0) (hv : ContDiffAt ℝ 242 v x) :
    ContDiffAt ℝ 242 (s.chart v) x :=
  ((((s.eqs h).cdΩ.of_le (by decide)).inv ne).smul ((s.cdk h).of_le (by decide))).add hv

theorem jac_chart (h : x ∈ s.B) (ne : l.Ω x ≠ 0) (hv : DifferentiableAt ℝ v x) :
    l.Ω x • jacmat (s.chart v) x = s.frame v x -
      Matrix.vecMulVec ((l.Ω x)⁻¹ • s.k x) (δ l.Ω x) := by
  have d := (s.eqs h).cdΩ.differentiableAt (by decide)
  unfold chart frame
  rw [jac_add ((d.fun_inv ne).fun_smul (s.dk h)) hv, smul_add, jac_ratio d (s.dk h) ne]
  abel

theorem frame_N (h : x ∈ s.B) (v : E → E) :
    s.frame v x *ᵥ l.N x = l.s x • s.k x + l.Ω x • (jacmat v x *ᵥ l.N x) := by
  rw [frame, Matrix.add_mulVec, Matrix.smul_mulVec, jacmat_mulVec, s.polar.transport x h]

theorem gram_frame (h : x ∈ s.B) (ne : l.Ω x ≠ 0) (hv : DifferentiableAt ℝ v x) :
    gram l (s.chart v) x = pull (l.g x)⁻¹ (s.frame v x)ᵀ -
      sym (s.k x) (jacmat v x *ᵥ l.N x) := by
  have pair (i) : bil (l.g x)⁻¹ (s.frame v x i) (δ l.Ω x) =
      l.s x * s.k x i + l.Ω x * (jacmat v x *ᵥ l.N x) i :=
    congrFun (s.frame_N h v) i
  have self : bil (l.g x)⁻¹ (δ l.Ω x) (δ l.Ω x) = 2 * l.s x * l.Ω x :=
    (δ_apply l.Ω x (l.N x)).trans (s.eqs h).norm
  rw [gram, s.jac_chart h ne hv]
  ext i j
  rw [Matrix.sub_apply, pull_apply, pull_apply]
  change bil (l.g x)⁻¹ (s.frame v x i - ((l.Ω x)⁻¹ * s.k x i) • δ l.Ω x)
    (s.frame v x j - ((l.Ω x)⁻¹ * s.k x j) • δ l.Ω x) =
      bil (l.g x)⁻¹ (s.frame v x i) (s.frame v x j) - _
  rw [bil_sub_left, bil_sub_right, bil_smul_right, pair, bil_smul_left, bil_sub_right,
    (s.eqs h).metric.isSymm.inv.bil_comm (δ l.Ω x), pair, bil_smul_right, self]
  simp only [sym, Matrix.add_apply, Matrix.vecMulVec_apply]
  field_simp
  ring

end Seed

theorem expansion (g A B : M) (t : ℝ) :
    pull g (A + t • B)ᵀ = pull g Aᵀ + t • (cross g A B + cross g B (A + t • B)) := by
  simp only [pull, Matrix.transpose_transpose, cross]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    Matrix.transpose_add, mul_add, Matrix.transpose_smul, mul_smul_comm, smul_add]
  abel

namespace Normalized

variable (s : Normalized l)

theorem gram_scaled (h : x ∈ s.B) (ne : l.Ω x ≠ 0)
    {v : E → E} (hv : DifferentiableAt ℝ v x) {t r : ℝ} {B : M} {c : E}
    (hr : l.Ω x = t * r)
    (hb : l.Ω x • jacmat v x = t • B)
    (hc : jacmat v x *ᵥ l.N x = jacmat s.w x *ᵥ l.N x + t • c) :
    gram l (s.chart v) x = η + t •
      (r • s.H x +
       (cross (l.g x)⁻¹ (jacmat s.k x) B +
        cross (l.g x)⁻¹ B (s.frame v x)) -
       sym (s.k x) c) := by
  rw [s.gram_frame h ne hv, hc, Seed.frame, hb, expansion,
    ← Seed.polarGram, s.transported h, hr]
  ext
  simp only [sym, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def raw : E → E := s.chart s.w

theorem cdw (h : x ∈ s.B) : ContDiffAt ℝ 244 s.w x := s.sw x h

theorem cd_frame (h : x ∈ s.B) : ContDiffAt ℝ 243 (s.frame s.w) x :=
  ((s.cdk h).jacmat (by decide)).add
    (((s.eqs h).cdΩ.of_le (by decide)).smul ((s.cdw h).jacmat le_rfl))

theorem gram_raw :
    ∃ D : E → M, s.CdOn 243 D ∧
      ∀ x ∈ s.B, l.Ω x ≠ 0 → gram l s.raw x = η + l.Ω x • D x := by
  refine ⟨_, ?_, fun x h ne => s.gram_scaled h ne ((s.cdw h).differentiableAt (by decide))
    (r := 1) (c := 0) (mul_one _).symm rfl (by simp)⟩
  intro x h
  have m := (s.eqs h).metric
  have G := (m.contDiffAt.of_le (show 243 ≤ _ by decide)).matrix_inv m.det_ne
  have J := (s.cdw h).jacmat (r := 243) le_rfl
  have z (a : E) : sym a 0 = 0 := by ext; simp [sym]
  simp only [z, sub_zero, one_smul]
  exact ((s.sH x h).of_le (by decide)).add
    (((((s.cdk h).jacmat (by decide)).matrix_mul G).matrix_mul J.matrix_transpose).add
     ((J.matrix_mul G).matrix_mul (s.cd_frame h).matrix_transpose))

theorem lim_raw (h : x ∈ l.face) :
    Tendsto (gram l s.raw) (𝓝[{y | l.Ω y ≠ 0}] x) (𝓝 η) := by
  have hb := s.face h
  obtain ⟨D, cd, eqn⟩ := s.gram_raw
  have hp : Tendsto (fun y => η + l.Ω y • D y) (𝓝 x) (𝓝 η) := by
    have t := (tendsto_const_nhds (x := η)).add
      ((s.eqs hb).cdΩ.continuousAt.tendsto.smul (cd x hb).continuousAt.tendsto)
    rwa [show l.Ω x = 0 from h.2, zero_smul, add_zero] at t
  refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (s.nb hb), self_mem_nhdsWithin]
    with y hy ne using (eqn y hy ne).symm

end Normalized

theorem eta_det_ne : Matrix.det η ≠ 0 := by
  intro e
  have h := congrArg Matrix.det (eta_mul_eta 4)
  simp [e] at h

theorem from_gram {q : E → E} (hg : (l.g x).det ≠ 0) (h : (gram l q x).det ≠ 0) :
    (l.Ω x • jacmat q x).det ≠ 0 ∧
    pull (gram l q x)⁻¹ (l.Ω x • jacmat q x) = l.g x := by
  rw [gram] at h ⊢
  have hd := (pull_det_ne_iff.mp h).2
  have t := push_inv_pull (l.g x)⁻¹ hd
  rw [Matrix.transpose_transpose, mat_inv_inv hg] at t
  exact ⟨by rwa [Matrix.det_transpose] at hd, t⟩

theorem Normalized.null_screen (s : Normalized l) (h : x ∈ l.face)
    {a b c : E} (ha : fderiv ℝ l.Ω x a = 0) (hb : fderiv ℝ l.Ω x b = 0)
    (hc : fderiv ℝ l.Ω x c ≠ 0) :
    bil η (fderiv ℝ s.k x a) (fderiv ℝ s.k x b) = bil (l.g x) a b := by
  let F := 𝓝[{y | l.Ω y ≠ 0}] x
  have hx := s.face h
  have G := s.eqs hx
  have : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp G.dense
  let d y := fderiv ℝ l.Ω y
  let A v y := v - (d y v / d y c) • c
  have cd : ContDiffAt ℝ 249 d x := G.cdΩ.fderiv_right le_rfl
  have td v : Tendsto (fun y => d y v) F (𝓝 (d x v)) :=
    (cd.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have ta v (hv : d x v = 0) : Tendsto (A v) F (𝓝 v) := by
    have t := (tendsto_const_nhds (x := v)).sub
      (((td v).div (td c) hc).smul (tendsto_const_nhds (x := c)))
    rwa [hv, zero_div, zero_smul, sub_zero] at t
  let J y := l.Ω y • jacmat s.raw y
  have tj v (hv : d x v = 0) :
      Tendsto (fun y => J y *ᵥ A v y) F (𝓝 (fderiv ℝ s.k x v)) := by
    have t := ((s.cd_frame hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).matrix_mulVec
      (ta v hv)
    rw [Seed.frame, show l.Ω x = 0 from h.2, zero_smul, add_zero, jacmat_mulVec] at t
    refine t.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (s.nb hx), self_mem_nhdsWithin,
      (td c).eventually_ne hc] with y hy ne ny
    have zero : d y (A v y) = 0 := by
      dsimp only [A]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ny, sub_self]
    rw [show J y = _ from s.jac_chart hy ne ((s.cdw hy).differentiableAt (by decide)),
      Matrix.sub_mulVec, dyad, δ_apply, show fderiv ℝ l.Ω y (A v y) = 0 from zero,
      zero_smul, sub_zero]
  have tr : Tendsto (gram l s.raw) F _ := s.lim_raw h
  have ti := tr.matrix_inv eta_det_ne
  rw [inv_eta] at ti
  have tg : Tendsto l.g F (𝓝 (l.g x)) := G.metric.contDiffAt.continuousAt.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq (ti.bil (tj a ha) (tj b hb))
    (tg.bil (ta a ha) (ta b hb)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (s.nb hx),
    tr.matrix_det.eventually_ne eta_det_ne] with y hy ne
  dsimp only [J]
  rw [← bil_pull, (from_gram (s.eqs hy).metric.det_ne ne).2]

theorem jac_matrix {f : E → E} (hf : DifferentiableAt ℝ f x) (A : M) :
    jacmat (fun y => A *ᵥ f y) x = A * jacmat f x := by
  ext
  rw [jacmat_apply, pd_matrix_mulVec (differentiableAt_const _) hf, pd_const,
    Matrix.zero_mulVec, zero_add]
  rfl

theorem ne_of_pos {a : E} (ha : 0 < a 0) : a ≠ 0 := by rintro rfl; exact lt_irrefl _ ha

namespace Seed
variable (s : Seed l)

theorem k_causal (h : x ∈ s.B) (hx : x ∈ l.K) (hp : 0 ≤ s.k x 0) :
    (Cone.minkowski 4).causal (s.k x) := by
  refine Cone.minkowski_causal.mpr ⟨?_, hp⟩
  rw [s.polar.length x h]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonneg_of_nonpos (by norm_num) s.good.s_neg.le) (s.good.Ω_nonneg x hx)

theorem k_face (h : x ∈ l.face) (ne : x ≠ l.v) : 0 < s.k x 0 :=
  (s.polar.sign x h).self_of_nhds h.1 ne

/-- Fix Lorentz freedom; certify orientation with a single sample. -/
theorem adjust {A : M} (iso : pull η A = η) (h : x ∈ l.face) (ne : x ≠ l.v)
    (sample : 0 < (A *ᵥ s.k x) 0) : l.Polar 250 s.B (fun y => A *ᵥ s.k y) := by
  have hd := (pull_det_ne_iff.mp (iso.symm ▸ eta_det_ne : (pull η A).det ≠ 0)).2
  have px := s.k_face h ne
  have cx := s.k_causal (s.face h) h.1 px.le
  have ori : Cone.minkowski 4 = (Cone.minkowski 4).pull A := by
    have g := Cone.good_minkowski 4
    refine g.eq_of_causal (g.pull hd) iso.symm cx ((Cone.pull_causal _ hd).mpr
      (Cone.minkowski_causal.mpr ⟨?_, sample.le⟩)) (ne_of_pos px)
    rw [← bil_pull, iso]
    exact (Cone.minkowski_causal.mp cx).1
  exact { s.polar with
    cd := fun y hy => contDiffAt_const.matrix_mulVec (s.cdk hy)
    tip := by rw [s.polar.tip, Matrix.mulVec_zero]
    basis := by rw [jac_matrix (s.dk s.tip), pull_mul, iso, s.polar.basis]
    transport := fun y hy => by
      rw [← jacmat_mulVec, jac_matrix (s.dk hy), ← Matrix.mulVec_mulVec,
        jacmat_mulVec, s.polar.transport y hy, Matrix.mulVec_smul]
    length := fun y hy => by rw [← bil_pull, iso, s.polar.length y hy]
    sign := fun y hy => by
      filter_upwards [s.polar.sign y hy, s.nb (s.face hy)] with z hz hb hzK hzv
      have p := hz hzK hzv
      have c := s.k_causal hb hzK p.le
      rw [ori, Cone.pull_causal _ hd] at c
      exact (sliced_eta _).causal_pos c
        (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) (ne_of_pos p)) }

end Seed

/-- Interpret coordinates carrying the physical metric. -/
theorem read_gram {q : E → E} {m : M} (ne : l.Ω x ≠ 0) (hg : (l.g x).det ≠ 0)
    (eqn : pull m (jacmat q x) = l.physical x) :
    gram l q x = m⁻¹ ∧ (gram l q x)⁻¹ = m := by
  have pb : pull m (l.Ω x • jacmat q x) = l.g x := by
    rw [pull_smul, eqn, Leg.physical, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ne)]
  rw [← pb] at hg
  have hd := pull_det_ne_iff.mp hg
  have h : gram l q x = m⁻¹ := by
    rw [gram, ← pb, pull, Matrix.transpose_transpose]
    exact push_inv_pull _ hd.2
  exact ⟨h, by rw [h, mat_inv_inv hd.1]⟩

theorem sym_inj {a b c : E} (p : a 0 ≠ 0) (h : sym a b = sym a c) : b = c := by
  have e i : a 0 * b i + b 0 * a i = a 0 * c i + c 0 * a i :=
    congrArg (fun g : M => g 0 i) h
  have z : b 0 = c 0 := mul_left_cancel₀ p (by linear_combination e 0 / 2)
  funext i
  exact mul_left_cancel₀ p (by simpa [z] using e i)

/-- Detect the correction's N derivative through a Gram limit. -/
theorem Normalized.match_transport (s : Normalized l) (h : x ∈ l.face) (ne : x ≠ l.v)
    {v : E → E} (hv : ContDiffAt ℝ 243 v x)
    {F : Filter E} [F.NeBot] (ht : F ≤ 𝓝 x) (hp : ∀ᶠ y in F, l.Ω y ≠ 0)
    (hg : Tendsto (gram l (s.chart v)) F (𝓝 η)) :
    jacmat v x *ᵥ l.N x = jacmat s.w x *ᵥ l.N x := by
  have hx := s.face h
  have m := s.eqs hx
  have J := hv.jacmat (r := 242) le_rfl
  have K := (s.cdk hx).continuousAt.tendsto
  have V := (J.matrix_mulVec (m.cdN.of_le (by decide))).continuousAt.tendsto
  have tf : ContDiffAt ℝ 242 (s.frame v) x :=
    ((s.cdk hx).jacmat (by decide)).add ((m.cdΩ.of_le (by decide)).smul J)
  have ts := (K.matrix_vecMulVec V).add (V.matrix_vecMulVec K)
  have tv := (((m.metric.contDiffAt.of_le (show 242 ≤ _ by decide)).matrix_inv m.metric.det_ne).pull
    tf.matrix_transpose).continuousAt.tendsto
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by decide)).mono
      fun _ a => a.differentiableAt (by decide)
  have e := tendsto_nhds_unique_of_eventuallyEq hg ((tv.sub ts).mono_left ht) (by
    filter_upwards [hp, (s.nb hx).filter_mono ht, hd.filter_mono ht] with y hy hb dv
      using s.gram_frame hb hy dv)
  have z : l.Ω x = 0 := h.2
  rw [Seed.frame, z, zero_smul, add_zero, ← Seed.polarGram,
    s.transported hx, z, zero_smul, add_zero] at e
  exact sym_inj (s.k_face h ne).ne' (add_left_cancel (eq_sub_iff_add_eq.mp e))

end Vertex

/-!
## Align: Align polar normalization with static angles

The Wedge region is packaged as a `TailPatch` with a map `e` from Wedge to the Leg.
We identify Leg's N with a radial vector field there. Thus k on the Wedge side
at Y=0 is independent of radius. On one fixed sphere there, `k/R` has
isometric angular derivatives (`null_screen`). We use `sph.rigidity_one` to align
k with the standard null sphere.

We then carry out the rest of stationary matching through construction of
the `Model` (`construct`), which leaves only the analysis (decay estimates).
-/

section Align

open Wedge

variable {l : Leg}

structure TailPatch (l : Leg) where
  good : l.Good 250
  e : E → E
  b : ℝ
  base_le : base l.m ≤ b
  germ : ∀ p, b < D p → p 0 = 0 → WedgeGerm l e p

namespace TailPatch

variable (t : TailPatch l) {p : E}

structure Rim (p : E) : Prop where
  lt : t.b < D p
  eq : p 0 = 0

structure InPatch (p : E) : Prop where
  zone : Zone l.m p
  eqs : l.Equations 250 (t.e p)
  cd : ContDiffAt ℝ ∞ t.e p
  met : Coord.pullback t.e l.g p = l.R ^ 2 • Wedge.h l.m p
  scale : l.Ω (t.e p) = l.R * Far.y p
  dscale (a : E) :
    fderiv ℝ l.Ω (t.e p) (fderiv ℝ t.e p a) = l.R * fderiv ℝ Far.y p a
  det : (jacmat t.e p).det ≠ 0

include t in theorem R : l.R ≠ 0 := t.good.R_pos.ne'

theorem b_nn : 0 ≤ t.b := (base_nonneg t.good.mass).trans t.base_le

variable {t}

namespace Rim
variable (hp : t.Rim p)
include hp

theorem zone : Zone l.m p :=
  ⟨⟨t.good.mass, t.base_le.trans_lt hp.lt⟩, by rw [hp.eq]; constructor <;> norm_num⟩

theorem data : WedgeGerm l t.e p := t.germ p hp.lt hp.eq
theorem face : t.e p ∈ l.face := hp.data.face
theorem cd : ContDiffAt ℝ ∞ t.e p := hp.data.cd.self_of_nhds

theorem near : ∀ᶠ y in 𝓝 p, t.InPatch y := by
  have d := ((hp.cd.jacmat (r := ∞) le_rfl).matrix_det.continuousAt.eventually_ne hp.data.det)
  have m := hp.cd.continuousAt.eventually (t.good.equations _ hp.face.1)
  filter_upwards [hp.zone.eventually, m, hp.data.cd, hp.data.metric, hp.data.scale.eventually_nhds,
    d] with y z g c met sc det
  refine ⟨z, g, c, met, sc.self_of_nhds, ?_, det⟩
  intro a
  have e : l.Ω ∘ t.e =ᶠ[𝓝 y] (fun x => l.R • Far.y x) := sc
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp y (g.cdΩ.differentiableAt (by decide)) (c.differentiableAt (by decide)),
    e.fderiv_eq, fderiv_fun_const_smul (Far.differentiableAt_y z.sp_ne)]
  rfl

theorem here : t.InPatch p := hp.near.self_of_nhds

theorem d0 : fderiv ℝ l.Ω (t.e p) (fderiv ℝ t.e p (Pi.single 0 1)) ≠ 0 := by
  rw [hp.here.dscale, Far.fderiv_y, Far.dy_dot hp.zone.sp_ne, hp.eq]
  simpa using mul_ne_zero t.R (Real.exp_ne_zero (Far.t p))

theorem not_tip : t.e p ≠ l.v := by
  intro e
  exact hp.d0 (by rw [e, t.good.crit]; rfl)

theorem nearby : ∀ᶠ y in 𝓝 p, y 0 = 0 → t.Rim y := by
  have hd : Continuous D := continuous_rad.comp continuous_sp
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp.lt)] with y hy using fun h => ⟨hy,h⟩

theorem neBot : (𝓝[{x : E | 0 < x 0}] p).NeBot := by
  refine Tendsto.neBot (x := 𝓝[>] (0:ℝ)) (f := fun u => p + u • Pi.single 0 1)
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h : ContinuousAt (fun u : ℝ => p + u • Pi.single 0 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simpa [hp.eq] using hu

end Rim

theorem InPatch.open_side (hp : t.InPatch p) (h : 0 < p 0) : l.Ω (t.e p) ≠ 0 := by
  rw [hp.scale]; exact mul_ne_zero t.R (Far.y_pos.mpr h).ne'

section
variable [Wedge.Chart]

theorem InPatch.push (hp : t.InPatch p) :
    fderiv ℝ t.e p (gradUp (Wedge.h l.m) Far.y p) = l.R • l.N (t.e p) := by
  have m := hp.eqs.metric
  refine ext_bil_right m.det_ne ?_
  intro u
  obtain ⟨a,rfl⟩ := mulVec_surjective_iff_det_ne.mpr hp.det u
  have pb : pull _ _ = _ := hp.met
  rw [← jacmat_mulVec, ← bil_pull, pb, smul_bil, bil_smul_right, Leg.N,
    gradUp_eq, gradUp_eq, bil_raise_right hp.zone.metricFacts.dn.det_ne,
    bil_raise_right m.det_ne, δ_apply, δ_apply, jacmat_mulVec, hp.dscale]
  ring

theorem InPatch.optical (hp : t.InPatch p) : 2 * l.s (t.e p) * l.Ω (t.e p) = 0 := by
  have h := hp.dscale (gradUp (Wedge.h l.m) Far.y p)
  have z : fderiv ℝ Far.y p (gradUp (Wedge.h l.m) Far.y p) = 0 := by
    rw [Far.fderiv_y]
    exact hp.zone.metricFacts.dn.null_y
  rw [hp.push, map_smul, hp.eqs.norm, z, mul_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left t.R

theorem Rim.s_zero (hp : t.Rim p) : l.s (t.e p) = 0 := by
  have := hp.neBot
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hp.here.eqs.cds.continuousAt.tendsto.comp hp.cd.continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {x | 0 < x 0})))
    tendsto_const_nhds ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp.near, self_mem_nhdsWithin] with y hy pos
  simpa using (mul_eq_zero.mp hy.optical).resolve_right (hy.open_side pos)

theorem Rim.radial (hp : t.Rim p) :
    ∃ c : ℝ, fderiv ℝ t.e p p = c • l.N (t.e p) := by
  have h := hp.zone.metricFacts.N
  let c := (bil (Wedge.h l.m p)⁻¹ (Far.dt p) (Far.dy p))⁻¹
  change c • gradUp _ Far.y p = -p at h
  refine ⟨-(c * l.R), ?_⟩
  rw [neg_smul, mul_smul, ← hp.here.push, ← map_smul, h, map_neg, neg_neg]

end

def pick (t : TailPatch l) (n : V 3) : E := (t.b + 1) • tx 0 n

theorem pick_time (n : V 3) : t.pick n 0 = 0 := by simp [pick]

theorem cd_pick (t : TailPatch l) : ContDiff ℝ ∞ t.pick :=
  contDiff_const.fun_smul (contDiff_const.tx contDiff_id)

theorem rim_ray {n : V 3} (hn : rad n = 1) {r : ℝ} (hr : t.b < r) :
    t.Rim (r • tx 0 n) :=
  ⟨by rwa [D, sp_smul, sp_tx, rad_smul, abs_of_pos (t.b_nn.trans_lt hr), hn, mul_one],
   by simp⟩

theorem rim_pick {n : V 3} (hn : rad n = 1) : t.Rim (t.pick n) :=
  rim_ray hn (lt_add_one _)

theorem Rim.unit (hp : t.Rim p) : rad (dir (sp p)) = 1 := rad_dir hp.zone.sp_ne

theorem Rim.from_section (hp : t.Rim p) {u : E → E}
    (hu : ∀ x, t.Rim x → DifferentiableAt ℝ u x ∧ fderiv ℝ u x x = 0) :
    u p = u (t.pick (dir (sp p))) := by
  let v := tx 0 (dir (sp p))
  let f (r : ℝ) := u (r • v)
  have d (r : ℝ) (hr : t.b < r) : HasDerivAt f 0 r := by
    obtain ⟨hd, hz⟩ := hu (r • v) (rim_ray hp.unit hr)
    have e := hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).smul_const v)
    rw [map_smul, smul_eq_zero] at hz
    rw [one_smul, hz.resolve_left (t.b_nn.trans_lt hr).ne'] at e
    exact e
  have ray : D p • v = p := by
    dsimp only [v, D]
    rw [← tx_smul, rad_smul_dir, mul_zero, ← hp.eq, tx_sp]
  have eq : f (D p) = f (t.b + 1) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (d r hr).deriv) hp.lt (lt_add_one t.b)
  exact (congrArg u ray).symm.trans eq

open Static.Raw (ang)

variable (t) {n : V 3} (hn : rad n = 1)

include hn in
theorem pick_dy (a : V 3) :
    fderiv ℝ Far.y (t.pick n) (fderiv ℝ t.pick n a) = 0 := by
  have eq : Far.y ∘ t.pick = fun _ => 0 :=
    funext fun x => Far.y_eq_zero.mpr (pick_time x)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp n
    (Far.differentiableAt_y (t.rim_pick hn).zone.sp_ne)
    (t.cd_pick.differentiable (by decide) n), eq]
  simp

include hn in
theorem pick_ang (a : V 3) (ha : n ⬝ᵥ a = 0) :
    fderiv ℝ ang (t.pick n) (fderiv ℝ t.pick n a) = a := by
  have e : ang ∘ t.pick = dir := by
    funext x
    rw [Function.comp_apply, Static.Raw.ang, pick, sp_smul, sp_tx,
      dir_smul (t.b_nn.trans_lt (lt_add_one _))]
  have d : DifferentiableAt ℝ ang (t.pick n) :=
    (differentiableAt_dir (t.rim_pick hn).zone.sp_ne).comp _ (differentiable_sp _)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp n d
    (t.cd_pick.differentiable (by decide) n), e,
    fderiv_dir (rad_pos_iff.mp (by rw [hn]; exact zero_lt_one))]
  simp [dir, hn, ha]

variable (s : Normalized l)

def sky (n : V 3) : E := l.R⁻¹ • s.k (t.e (t.pick n))

section
include hn

theorem sky_cd : ContDiffAt ℝ 1 (t.sky s) n :=
  let h := t.rim_pick hn
  contDiffAt_const.fun_smul (((s.cdk (s.face h.face)).of_le (by decide)).comp n
    ((h.cd.comp n t.cd_pick.contDiffAt).of_le (by decide)))

theorem sky_ne : t.sky s n ≠ 0 :=
  let h := t.rim_pick hn
  smul_ne_zero (inv_ne_zero t.R) (ne_of_pos (s.k_face h.face h.not_tip))

theorem sky_null : bil η (t.sky s n) (t.sky s n) = 0 := by
  have h := (t.rim_pick hn).face
  rw [sky, bil_smul_left, bil_smul_right,
    s.polar.length _ (s.face h), show l.Ω _ = 0 from h.2, mul_zero, mul_zero, mul_zero]

end

variable [Wedge.Chart]

include hn in
theorem sky_iso (a b : V 3) (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) :
    bil η (fderiv ℝ (t.sky s) n a) (fderiv ℝ (t.sky s) n b) = a ⬝ᵥ b := by
  have h := t.rim_pick hn
  have dk := s.dk (s.face h.face)
  have dp := t.cd_pick.differentiable (by decide) n
  have de := h.cd.differentiableAt (by decide)
  have ds v : fderiv ℝ (t.sky s) n v =
      l.R⁻¹ • fderiv ℝ s.k (t.e (t.pick n)) (fderiv ℝ t.e (t.pick n) (fderiv ℝ t.pick n v)) := by
    change fderiv ℝ (fun m => l.R⁻¹ • (s.k ∘ t.e ∘ t.pick) m) n v = _
    have dec := de.comp n dp
    have dk' : DifferentiableAt ℝ s.k ((t.e ∘ t.pick) n) := dk
    rw [fderiv_fun_const_smul (dk'.comp n dec), fderiv_comp n dk' dec, fderiv_comp n de dp]
    rfl
  have z (v : V 3) : fderiv ℝ l.Ω (t.e (t.pick n))
      (fderiv ℝ t.e (t.pick n) (fderiv ℝ t.pick n v)) = 0 := by
    rw [h.here.dscale, t.pick_dy hn, mul_zero]
  have pb : pull _ _ = _ := h.here.met
  have g := h.zone.metricFacts
  rw [ds, ds, bil_smul_left, bil_smul_right, s.null_screen h.face (z a) (z b) h.d0,
    ← jacmat_mulVec t.e, ← jacmat_mulVec t.e, ← bil_pull, pb, smul_bil, g.bil_h]
  simp only [t.pick_dy hn, g.L_scri h.eq, t.pick_ang hn a ha, t.pick_ang hn b hb]
  have := t.R
  field_simp
  ring

theorem k_sky (hp : t.Rim p) :
    s.k (t.e p) = l.R • t.sky s (dir (sp p)) := by
  rw [sky, smul_inv_smul₀ t.R]
  apply hp.from_section (u := s.k ∘ t.e)
  intro x hx
  have dk := s.dk (s.face hx.face)
  have de := hx.cd.differentiableAt (by decide)
  refine ⟨dk.comp x de, ?_⟩
  obtain ⟨c, e⟩ := hx.radial
  rw [fderiv_comp x dk de, ContinuousLinearMap.comp_apply, e, map_smul,
    s.polar.transport _ (s.face hx.face), hx.s_zero, zero_smul, smul_zero]

def Aligned (t : TailPatch l) (s : Normalized l) : Prop :=
  ∀ p, t.Rim p → s.k (t.e p) = l.R • tx 1 (dir (sp p))

theorem align [LegAPI] [CurvatureAPI] :
    ∃ s, t.Aligned s := by
  obtain ⟨B, k, h⟩ := LegAPI.polar t.good (by decide) (by decide)
  obtain ⟨s, -⟩ := normalize (l := l) ⟨t.good, B, k, h⟩
  obtain ⟨A, iso, e⟩ := sph.rigidity_one (U := t.sky s) (fun _ hn => t.sky_cd hn s)
    (fun _ hn => t.sky_ne hn s) (fun _ hn => t.sky_null hn s)
    (fun _ hn => t.sky_iso hn s)
  have hd : A.det ≠ 0 :=
    (pull_det_ne_iff.mp (by rw [iso]; exact eta_det_ne : (pull η A).det ≠ 0)).2
  have eq p (hp : t.Rim p) : A⁻¹ *ᵥ s.k (t.e p) = l.R • tx 1 (dir (sp p)) := by
    rw [t.k_sky s hp, e _ hp.unit, Matrix.mulVec_smul, inv_mulVec_mulVec₀ hd]
  have iso' := pull_pull_inv η hd
  rw [iso] at iso'
  have sample := t.rim_pick (n := Pi.single 0 1) (by rw [rad_eq_one]; simp)
  have hp := s.adjust iso' sample.face sample.not_tip (by
    rw [eq _ sample]; simpa using t.good.R_pos)
  obtain ⟨s', es⟩ := normalize (l := l) ⟨t.good, _, _, hp⟩
  exact ⟨s', fun p hx => by rw [es]; exact eq p hx⟩

/-! ### Read the static metric -/

variable {t}

theorem cart_pull (hp : Zone l.m p) (pos : 0 < p 0) :
    pull (exterior l.m 0 (cart l.m 0 p)) (jacmat (cart l.m 0) p) =
      Far.phys (Wedge.h l.m) p := by
  have il : Wedge.inv l.m 0 ∘ cart l.m 0 =ᶠ[𝓝 p] id := by
    filter_upwards [hp.eventually, (continuous_apply 0).continuousAt.eventually (lt_mem_nhds pos)]
      with y hy py using (hy.cartFacts py 0).inv_cart
  have c := hp.cartFacts pos 0
  rw [exterior, pullback, ← pull_mul,
    ← jacmat_comp (c.inv_cd.differentiableAt (by decide)) (c.cd.differentiableAt (by decide)),
    il.jacmat_eq, jacmat_id, pull_one, c.inv_cart]

omit [Wedge.Chart] in
theorem InPatch.pull_phys (hp : t.InPatch p) :
    pull (l.physical (t.e p)) (jacmat t.e p) = Far.phys (Wedge.h l.m) p := by
  have pb : pull _ _ = _ := hp.met
  rw [Leg.physical, smul_pull, pb, smul_smul, hp.scale, Far.phys]
  rw [mul_inv_rev, mul_pow, mul_assoc, inv_pow l.R, inv_mul_cancel₀ (pow_ne_zero _ t.R), mul_one]

theorem rim_match (hp : t.Rim p) {v : E → E} (hv : ContDiffAt ℝ 243 v (t.e p))
    (eqn : ∀ᶠ y in 𝓝 p, 0 < y 0 → s.chart v (t.e y) = cart l.m 0 y) :
    jacmat v (t.e p) *ᵥ l.N (t.e p) = jacmat s.w (t.e p) *ᵥ l.N (t.e p) := by
  let F := 𝓝[{x : E | 0 < x 0}] p
  have : F.NeBot := hp.neBot
  have te : Tendsto t.e F (𝓝 (t.e p)) := hp.cd.continuousAt.continuousWithinAt
  refine s.match_transport hp.face hp.not_tip hv te ?_ ?_
  · rw [eventually_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp.near, self_mem_nhdsWithin] with y hy pos
    exact hy.open_side pos
  rw [tendsto_map'_iff]
  have ext := (hp.zone.exterior_tends hp.eq 0).matrix_inv eta_det_ne
  rw [inv_eta] at ext
  refine ext.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hp.near, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds eqn.eventually_nhds, te.eventually (s.nb (s.face hp.face)),
    te.eventually (hv.eventually (by decide))]
    with y hy pos he hb cv
  have germ : s.chart v ∘ t.e =ᶠ[𝓝 y] cart l.m 0 := by
    filter_upwards [he, (continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (show 0 < y 0 from pos))] with z ez pz using ez pz
  have ne := hy.open_side pos
  have d : DifferentiableAt ℝ (s.chart v) (t.e y) :=
    (((hy.eqs.cdΩ.differentiableAt (by decide)).inv ne).smul (s.dk hb)).add
      (cv.differentiableAt (by decide))
  refine (read_gram ne hy.eqs.metric.det_ne ?_).1.symm
  apply (pull_eq_iff hy.det).mp
  rw [← pull_mul, ← jacmat_comp d (hy.cd.differentiableAt (by decide)), germ.jacmat_eq,
    cart_pull hy.zone pos, hy.pull_phys]

omit [Wedge.Chart] in
private theorem invert_rim (hp : t.Rim p) :
    ∃ i : E → E, ContDiffAt ℝ ∞ i (t.e p) ∧ ∀ᶠ y in 𝓝 p, i (t.e y) = y := by
  have hd := hp.here.det
  rw [jacmat_eq_jac] at hd
  obtain ⟨f, hf, e, c⟩ := (cdAt_flat_iff.mpr hp.cd).local_inverse (by decide) hd
  refine ⟨_, cdAt_flat_iff.mp c, ?_⟩
  filter_upwards [f.open_source.mem_nhds hf] with y hy
  rw [e hy, f.left_inv hy]

/-- The difference, if it extends across Y=0, is constant along rim generators. -/
theorem difference_radial (hp : t.Rim p) {d : E → E} (cd : ContDiffAt ℝ 243 d p)
    (eqn : ∀ᶠ y in 𝓝 p, 0 < y 0 → s.raw (t.e y) + d y = cart l.m 0 y) :
    fderiv ℝ d p p = 0 := by
  obtain ⟨i, ci, left⟩ := invert_rim hp
  let u := d ∘ i
  have germ : u ∘ t.e =ᶠ[𝓝 p] d :=
    left.mono fun y hy => congrArg d hy
  have cw := (s.cdw (s.face hp.face)).of_le (show 243 ≤ _ by decide)
  have cu : ContDiffAt ℝ 243 u (t.e p) :=
    ContDiffAt.comp _ (by rwa [left.self_of_nhds]) (ci.of_le (by decide))
  have m := rim_match s hp (v := fun x => s.w x + u x) (cw.add cu) (by
    filter_upwards [eqn, germ] with y ey gy
    intro pos
    rw [Seed.chart, show u (t.e y) = d y from gy, ← add_assoc]
    exact ey pos)
  have du := cu.differentiableAt (by decide)
  rw [jac_add (cw.differentiableAt (by decide)) du, Matrix.add_mulVec, add_eq_left,
    jacmat_mulVec] at m
  obtain ⟨c, r⟩ := hp.radial
  rw [← germ.fderiv_eq, fderiv_comp p du (hp.cd.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply, r, map_smul, m, smul_zero]

/-! ### Regular difference and its angular value -/

def RimCd (t : TailPatch l) (r : ℕ∞ω) (d : E → E) : Prop :=
  ∀ p, t.Rim p → ContDiffAt ℝ r d p

def divide (t : TailPatch l) (d : E → E) : E → E := Division.quot (l.Ω ∘ t.e) d

omit [Wedge.Chart] in
theorem RimCd.divide {d : E → E} {r : ℕ∞ω} (cd : t.RimCd (r + 1) d)
    (hr : r + 1 ≤ 250) (h : ∀ p, t.Rim p → d p = 0) :
    t.RimCd r (t.divide d) := by
  intro p hp
  have cg : ContDiffAt ℝ 250 (l.Ω ∘ t.e) p :=
    hp.here.eqs.cdΩ.comp p (hp.cd.of_le (by decide))
  have ne : fderiv ℝ (l.Ω ∘ t.e) p ≠ 0 := by
    rw [fderiv_comp p (hp.here.eqs.cdΩ.differentiableAt (by decide))
      (hp.cd.differentiableAt (by decide))]
    intro e
    apply hp.d0
    rw [← ContinuousLinearMap.comp_apply, e]; rfl
  have z : ∀ᶠ y in 𝓝 p, (l.Ω ∘ t.e) y = 0 → d y = 0 := by
    filter_upwards [hp.near, hp.nearby] with y hy nh
    rw [Function.comp_apply, hy.scale, mul_eq_zero]
    exact fun e => h y (nh (Far.y_eq_zero.mp (e.resolve_left t.R)))
  have hi : r ≤ ∞ := (le_self_add.trans hr).trans (by decide)
  exact Division.contDiffAt_quot hi (cg.of_le hr) (cd p hp) ne z

omit [Wedge.Chart] in
theorem divide_eq (d : E → E) (ne : l.Ω (t.e p) ≠ 0) :
    l.Ω (t.e p) • t.divide d p = d p :=
  Division.smul_quot (f := l.Ω ∘ t.e) (fun e => (ne e).elim)

variable (t)

def numerator (y : E) : E :=
  l.R • tx (1 + Far.y y * (u l.m y / 2))
    ((1 - Far.y y * (u l.m y / 2)) • dir (sp y)) -
  (s.k (t.e y) + l.Ω (t.e y) • s.w (t.e y))

def diff : E → E := t.divide (t.numerator s)

theorem numerator_cd : t.RimCd 244 (t.numerator s) := by
  intro y hy
  have hb := s.face hy.face
  have ce := hy.cd.of_le (show 244 ≤ _ by decide)
  have u := hy.zone.1.retFacts.cd.of_le (show 244 ≤ _ by decide)
  have f := (Far.contDiffAt_y hy.zone.sp_ne).mul (u.div_const 2)
  have a : ContDiffAt ℝ 244 (fun y => dir (sp y)) y :=
    (contDiffAt_dir hy.zone.sp_ne).comp y contDiff_sp.contDiffAt
  have b := ((s.cdk hb).of_le (by decide)).comp y ce
  have c := (hy.here.eqs.cdΩ.of_le (by decide)).comp y ce
  exact (contDiffAt_const.fun_smul ((contDiffAt_const.add f).tx
    ((contDiffAt_const.sub f).smul a))).sub (b.add (c.smul ((s.cdw hb).comp y ce)))

variable {s t}

theorem Aligned.diff_cd (aligned : t.Aligned s) : t.RimCd 243 (t.diff s) := by
  refine RimCd.divide (t.numerator_cd s) (by decide) ?_
  intro p hp
  simp [numerator, Far.y_eq_zero.mpr hp.eq, aligned p hp, show l.Ω _ = 0 from hp.face.2]

omit [Wedge.Chart] in
theorem Rim.diff_eq (hp : t.Rim p) (s : Normalized l) :
    ∀ᶠ y in 𝓝 p, l.Ω (t.e y) ≠ 0 → s.raw (t.e y) + t.diff s y = cart l.m 0 y := by
  have h : p 0 < 1/4 := by rw [hp.eq]; norm_num
  filter_upwards [hp.near,
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)] with y hy low
  intro ne
  apply smul_right_injective E ne
  dsimp only
  rw [smul_add, Normalized.raw, Seed.chart, smul_add, smul_inv_smul₀ ne, diff,
    divide_eq _ ne, numerator, add_sub_cancel, hy.scale, mul_smul,
    cart, zero_add, s_eq low.le, r_eq low.le]
  refine congrArg (l.R • ·) ?_
  rw [← tx_smul, smul_smul]
  have nz : Far.y y ≠ 0 := by
    rw [hy.scale] at ne; exact right_ne_zero_of_mul ne
  rw [mul_add, mul_sub, mul_one_div_cancel nz]

theorem Aligned.diff_sky (aligned : t.Aligned s) (hp : t.Rim p) :
    t.diff s p = t.diff s (t.pick (dir (sp p))) := by
  apply hp.from_section
  intro y hy
  have c := aligned.diff_cd y hy
  refine ⟨c.differentiableAt (by decide), difference_radial s hy c ?_⟩
  filter_upwards [hy.near, hy.diff_eq s] with z hz ez
  exact fun pos => ez (hz.open_side pos)

/-- Extend the angular difference to a regular function of the blown-up variable. -/
def extension (t : TailPatch l) (s : Normalized l) (z : E) : E :=
  Real.smoothTransition (2 * rad (sp z) - 1) • t.diff s (t.pick (dir (sp z)))

theorem Aligned.extension_cd (aligned : t.Aligned s) :
    ContDiff ℝ 243 (t.extension s) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : sp z = 0
  · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
    have hz : 2 * rad (sp z) - 1 < 0 := by simp [h]
    have c : ContinuousAt (fun x : E => 2 * rad (sp x) - 1) z :=
      (continuousAt_const.mul ((continuous_rad.comp continuous_sp).continuousAt)).sub
        continuousAt_const
    filter_upwards [c.eventually (gt_mem_nhds hz)] with x hx
    rw [extension, Real.smoothTransition.zero_of_nonpos hx.le, zero_smul]
  · have c := aligned.diff_cd _ (t.rim_pick (rad_dir h))
    have a : ContDiffAt ℝ 243 (fun x : E => dir (sp x)) z :=
      (contDiffAt_dir h).comp z contDiff_sp.contDiffAt
    have r : ContDiffAt ℝ 243 (fun x : E => rad (sp x)) z :=
      (contDiffAt_rad h).comp z contDiff_sp.contDiffAt
    have f : ContDiffAt ℝ 243 (fun x : E => 2 * rad (sp x) - 1) z :=
      (contDiffAt_const.mul r).sub contDiffAt_const
    exact (Real.smoothTransition.contDiff.contDiffAt.comp z f).smul
      (c.comp z ((t.cd_pick.contDiffAt.of_le (by decide)).comp z a))

theorem Aligned.extension_rim (aligned : t.Aligned s) (hp : t.Rim p) :
    t.extension s (tx 1 (dir (sp p))) = t.diff s p := by
  rw [extension, sp_tx, hp.unit, dir_dir]
  norm_num
  exact (aligned.diff_sky hp).symm

end TailPatch

/-! ### Blend -/

def Seed.time (s : Seed l) (x : E) : ℝ := s.k x 0

def Seed.z (s : Seed l) (x : E) : E := (s.time x)⁻¹ • s.k x

theorem Seed.cdtime (s : Seed l) {x} (h : x ∈ s.B) : ContDiffAt ℝ 247 s.time x :=
  s.cdu h 0

theorem Seed.cdz (s : Seed l) {x} (h : x ∈ s.B) (ne : s.time x ≠ 0) :
    ContDiffAt ℝ 247 s.z x :=
  ((s.cdtime h).inv ne).smul (s.cdk h)

/-- A chart in our final near-face form. -/
structure Model (l : Leg) extends Normalized l where
  F : E → E
  W : E → E
  q : E → E
  cdF : ContDiff ℝ 242 F
  cdW : ∀ p ∈ l.face, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 242 W x
  form : ∀ p ∈ l.face, ∀ᶠ x in 𝓝 p, l.Ω x ≠ 0 →
    q x = toNormalized.raw x + F (toSeed.z x) + l.Ω x • W x

namespace TailPatch
variable (t : TailPatch l) (s : Normalized l)

def defect (y : E) : E := t.diff s y - t.extension s (s.z (t.e y))

def remainder : E → E := t.divide (t.defect s)

def center (x : E) : E := s.raw x + t.extension s (s.z x)

variable {t s}

theorem Rim.rem_eq {p} (hp : t.Rim p) (s : Normalized l) :
    ∀ᶠ y in 𝓝 p, l.Ω (t.e y) ≠ 0 →
      cart l.m 0 y - t.center s (t.e y) = l.Ω (t.e y) • t.remainder s y := by
  filter_upwards [hp.diff_eq s] with y hy ne
  rw [← hy ne, remainder, divide_eq _ ne, center, defect]
  abel

variable [Wedge.Chart]

theorem Aligned.rem_cd (a : t.Aligned s) : t.RimCd 242 (t.remainder s) := by
  refine RimCd.divide ?_ (by decide) ?_
  · intro p hp
    have hb := s.face hp.face
    have ne := (s.k_face hp.face hp.not_tip).ne'
    have z := (s.cdz hb ne).comp p (hp.cd.of_le (by decide))
    exact (a.diff_cd p hp).sub (a.extension_cd.contDiffAt.comp p (z.of_le (by decide)))
  · intro p hp
    have ez : s.z (t.e p) = tx 1 (dir (sp p)) := by
      rw [Seed.z, Seed.time, a p hp, Pi.smul_apply, tx_zero, smul_eq_mul,
        mul_one, inv_smul_smul₀ t.R]
    rw [defect, ez, a.extension_rim hp, sub_self]

end TailPatch

/-- Construct the matched model, using one angular rigidity theorem. -/
theorem construct [Wedge.Chart] [LegAPI] [CurvatureAPI]
    (good : l.Good 250) {e f : E → E} (tail : Tail l e f) :
    ∃ (m : Model l) (b : ℝ), ∀ p, b < rad (sp p) → m.q p = cart l.m 0 (f p) := by
  obtain ⟨b,hb⟩ := tail.wedge
  let t : TailPatch l :=
    ⟨good, e, max b (base l.m), le_max_right ..,
      fun p h => hb p ((le_max_left ..).trans_lt h)⟩
  obtain ⟨s,a⟩ := t.align
  obtain ⟨c,hc⟩ := tail.leg t.b
  let d := max c 0
  let χ (x : E) := Real.smoothTransition (rad (sp x) - d - 1)
  let W (x : E) := χ x • t.remainder s (f x)
  let q (x : E) := t.center s x + χ x • (cart l.m 0 (f x) - t.center s x)
  have near p (hp : p ∈ l.face) :
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 242 W x ∧
        (l.Ω x ≠ 0 → q x = t.center s x + l.Ω x • W x) := by
    have ht := (continuous_rad.comp continuous_sp).continuousAt (x := p)
    by_cases h : d < rad (sp p)
    · obtain ⟨lt, eq, margin⟩ := hc p hp ((le_max_left ..).trans_lt h)
      have rim : t.Rim (f p) := ⟨lt,eq⟩
      have u := margin.self_of_nhds.1.continuousAt
      filter_upwards [margin, ht.eventually (lt_mem_nhds ((le_max_right ..).trans_lt h)),
        u.eventually ((a.rem_cd _ rim).eventually (by decide)), u.eventually (rim.rem_eq s)]
        with x hx pos cd he
      have cr : ContDiffAt ℝ ∞ (fun y => rad (sp y) - d - 1) x :=
        (((contDiffAt_rad (rad_pos_iff.mp pos)).comp x contDiff_sp.contDiffAt).sub
          contDiffAt_const).sub contDiffAt_const
      have ch : ContDiffAt ℝ ∞ χ x := Real.smoothTransition.contDiff.contDiffAt.comp x cr
      refine ⟨(ch.of_le (by decide)).smul (cd.comp x (hx.1.of_le (by decide))), fun ne => ?_⟩
      rw [show t.e (f x) = x from hx.2] at he
      unfold q W
      rw [he ne, smul_comm]
    · have z : ∀ᶠ x in 𝓝 p, χ x = 0 := by
        filter_upwards [ht.eventually (gt_mem_nhds ((not_lt.mp h).trans_lt (lt_add_one d)))]
          with x hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith only [show rad (sp x) < _ from hx])
      filter_upwards [z.eventually_nhds] with x zx
      refine ⟨(contDiffAt_const (c := 0)).congr_of_eventuallyEq (zx.mono ?_), ?_⟩
      · exact fun y zy => by simp [W, zy]
      · simp [W, q, zx.self_of_nhds]
  refine ⟨⟨s, _, W, q, (a.extension_cd.of_le (by decide)),
    fun p hp => (near p hp).mono (fun _ => And.left),
    fun p hp => (near p hp).mono (fun _ => And.right)⟩, d+2, ?_⟩
  intro p hp
  have z : χ p = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hp])
  change q p = _
  simp [q,z]

end Align

/-!
## Regular

Regularity up to a fixed face point, for functions of the Leg point and
the bounded additional parameters `z`. This part formalizes the first
two bullets of “Dispersive bounds”. We approach on
arbitrary ultrafilters so that those parameters converge; for differentiating,
we thicken the filter by germs.
-/

section Regular

variable {l : Leg} {m : Model l}

def region (l : Leg) : Set E := l.K ∩ {x | 0 < l.Ω x}

structure Approach (_m : Model l) where
  p : E
  hp : p ∈ l.face
  u : Ultrafilter E
  tends : u.toFilter ≤ 𝓝[region l] p

namespace Approach

variable (a : Approach m)

/-- The thickened filter. -/
def D : Filter E := a.u.toFilter.bind 𝓝

theorem le : a.u.toFilter ≤ a.D := fun _ h => (eventually_bind.mp h).mono fun _ => mem_of_mem_nhds

instance : a.D.NeBot := .mono inferInstance a.le

theorem around {P : E → Prop} (h : ∀ᶠ x in a.D, P x) :
    ∀ᶠ x in a.D, ∀ᶠ y in 𝓝 x, P y :=
  eventually_bind.mpr ((eventually_bind.mp h).mono fun _ => eventually_eventually_nhds.mpr)

theorem near : a.D ≤ 𝓝 a.p := fun _ h =>
  eventually_bind.mpr ((a.tends.trans nhdsWithin_le_nhds) (eventually_eventually_nhds.mpr h))

theorem reg : ∀ᶠ x in a.u, x ∈ region l := a.tends self_mem_nhdsWithin

theorem basin : a.p ∈ m.B := m.face a.hp

theorem eqs : l.Equations 250 a.p := m.eqs a.basin

theorem mem : ∀ᶠ x in a.D, x ∈ m.B := a.near (m.nb a.basin)

theorem Ω_pos : ∀ᶠ x in a.D, 0 < l.Ω x := by
  apply eventually_bind.mpr
  filter_upwards [a.reg, a.mem.filter_mono a.le] with x h hx
  exact (m.eqs hx).cdΩ.continuousAt.eventually_const_lt h.2

theorem pos : ∀ᶠ x in a.D, 0 < m.time x := by
  apply eventually_bind.mpr
  have h := (m.polar.sign _ a.hp).filter_mono (a.le.trans a.near)
  filter_upwards [a.reg, a.mem.filter_mono a.le, h] with x hx hb hs
  apply (m.cdtime hb).continuousAt.eventually_const_lt (hs hx.1 ?_)
  rintro rfl
  exact hx.2.ne' m.good.vertex.2

theorem converge : ∃ z, Tendsto m.z a.D (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall 0 1).ultrafilter_le_nhds' (a.u.map m.z) (by
    change ∀ᶠ x in a.u, m.z x ∈ Metric.closedBall 0 1
    filter_upwards [a.reg, a.mem.filter_mono a.le, a.pos.filter_mono a.le] with x hx hb hp
    rw [Metric.mem_closedBall, dist_zero_right, Seed.z, norm_smul, norm_inv, Real.norm_of_nonneg hp.le]
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact Cone.minkowski_speed (m.k_causal hb hx.1 hp.le))
  change Tendsto m.z a.u.toFilter (𝓝 z) at hz
  refine ⟨z, fun s h => eventually_bind.mpr ?_⟩
  change ∀ᶠ x in a.u, ∀ᶠ y in 𝓝 x, m.z y ∈ s
  filter_upwards [a.mem.filter_mono a.le, a.pos.filter_mono a.le,
    hz.eventually (eventually_eventually_nhds.mpr h)] with x hb hp h
  exact (m.cdz hb hp.ne').continuousAt h

def tip : E × E := (a.p, a.converge.choose)
def lift (_a : Approach m) (x : E) : E × E := (x, m.z x)

theorem lim : Tendsto a.lift a.D (𝓝 a.tip) :=
  tendsto_id'.mpr a.near |>.prodMk_nhds a.converge.choose_spec

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Regular (n : ℕ) (f : E → X) : Prop :=
  ∃ F : E × E → X, ContDiffAt ℝ n F a.tip ∧ f =ᶠ[a.D] F ∘ a.lift

variable {n : ℕ}

theorem of_cd {f : E → X} (h : ContDiffAt ℝ n f a.p) : a.Regular n f :=
  ⟨f ∘ Prod.fst, by apply ContDiffAt.comp; exact h; exact contDiffAt_fst, .rfl⟩

theorem const (x : X) : a.Regular n (fun _ => x) := a.of_cd contDiffAt_const

theorem z : a.Regular n m.z := ⟨_, contDiffAt_snd, .rfl⟩

namespace Regular

variable {a} {f : E → X}

theorem of_le (hf : a.Regular n f) {j} (h : j ≤ n) : a.Regular j f := by
  obtain ⟨F, c, e⟩ := hf
  exact ⟨F, c.of_le (by exact_mod_cast h), e⟩

theorem cong {g : E → X} (hf : a.Regular n f) (eqn : ∀ᶠ x in a.D, f x = g x) :
    a.Regular n g := by
  obtain ⟨F, hF, e⟩ := hf
  exact ⟨F, hF, (EventuallyEq.symm eqn).trans e⟩

theorem limit (hf : a.Regular n f) : ∃ x, Tendsto f a.D (𝓝 x) := by
  obtain ⟨_, h, e⟩ := hf
  exact ⟨_, (h.continuousAt.tendsto.comp a.lim).congr' e.symm⟩

theorem pair {g : E → Y} (hf : a.Regular n f) (hg : a.Regular n g) :
    a.Regular n (fun x => (f x, g x)) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, h.prodMk k, (e.and d).mono fun _ ⟨p,q⟩ => Prod.ext p q⟩

theorem mapAt (hf : a.Regular n f) (g : X → Y)
    (h : ∀ x, Tendsto f a.D (𝓝 x) → ContDiffAt ℝ n g x) :
    a.Regular n (fun x => g (f x)) := by
  obtain ⟨F, k, e⟩ := hf
  exact ⟨_, (h _ ((k.continuousAt.tendsto.comp a.lim).congr' e.symm)).comp _ k, e.fun_comp g⟩

theorem map (hf : a.Regular n f) (g : X → Y)
    (h : ∀ x, ContDiffAt ℝ n g x) :
    a.Regular n (fun x => g (f x)) := hf.mapAt g (fun x _ => h x)

theorem add {g : E → X} (hf : a.Regular n f) (hg : a.Regular n g) :
    a.Regular n (fun x => f x + g x) :=
  (hf.pair hg).map (fun p => p.1 + p.2) fun _ => contDiffAt_fst.add contDiffAt_snd

theorem neg (hf : a.Regular n f) : a.Regular n (fun x => -f x) :=
  hf.map _ fun _ => contDiffAt_id.neg

theorem transpose {g : E → M} (hg : a.Regular n g) : a.Regular n (fun x => (g x)ᵀ) :=
  hg.map _ fun _ => contDiffAt_id.matrix_transpose

theorem entry {g : E → E} (hg : a.Regular n g) (i : Fin 4) :
    a.Regular n (fun x => g x i) :=
  hg.map (fun x => x i) fun _ => (contDiff_apply ℝ ℝ i).contDiffAt

theorem sub {g : E → X} {h : E → X} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x - h x) :=
  (hg.pair hh).map (fun p => p.1 - p.2) fun _ => contDiffAt_fst.sub contDiffAt_snd

theorem smul {g : E → ℝ} {h : E → X} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x • h x) :=
  (hg.pair hh).map (fun p => p.1 • p.2) fun _ => contDiffAt_fst.smul contDiffAt_snd

theorem mul {g : E → ℝ} {h : E → ℝ} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x * h x) :=
  (hg.pair hh).map (fun p => p.1 * p.2) fun _ => contDiffAt_fst.mul contDiffAt_snd

theorem dot {g : E → E} {h : E → E} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x ⬝ᵥ h x) :=
  (hg.pair hh).map (fun p => p.1 ⬝ᵥ p.2) fun _ => contDiffAt_fst.dotProduct contDiffAt_snd

theorem mm {g : E → M} {h : E → M} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x * h x) :=
  (hg.pair hh).map (fun p => p.1 * p.2) fun _ => contDiffAt_fst.matrix_mul contDiffAt_snd

theorem mv {g : E → M} {h : E → E} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => g x *ᵥ h x) :=
  (hg.pair hh).map (fun p => p.1 *ᵥ p.2) fun _ => contDiffAt_fst.matrix_mulVec contDiffAt_snd

theorem matrix {g : E → M} (h : ∀ i j, a.Regular n (fun x => g x i j)) : a.Regular n g := by
  choose f cd eqn using h
  refine ⟨fun x => Matrix.of (fun i j => f i j x), contDiffAt_matrix.mpr cd, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (eqn i))] with x hx
  ext
  apply hx

theorem sym {g h : E → E} (hg : a.Regular n g) (hh : a.Regular n h) :
    a.Regular n (fun x => Scri.sym (g x) (h x)) :=
  matrix fun i j =>
    ((hg.entry i).mul (hh.entry j)).add ((hh.entry i).mul (hg.entry j))

/-- Directional derivatives preserving the calculus (with loss of one order). -/
theorem diff {V' : E → E} (hf : a.Regular (n + 1) f) (h : a.Regular n V')
    (hz : a.Regular n (fun x => fderiv ℝ m.z x (V' x))) :
    a.Regular n (fun x => fderiv ℝ f x (V' x)) := by
  obtain ⟨F, cd, e⟩ := hf
  obtain ⟨W, cw, b⟩ := h.pair hz
  refine ⟨_, (cd.fderiv_right (by simp)).clm_apply cw, ?_⟩
  filter_upwards [a.around e, b, a.mem, a.pos, a.lim.eventually
    ((cd.of_le (show 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) by simp)).eventually (by decide))]
    with x hx eqn hb hp c
  have dz := ((m.cdz hb hp.ne').differentiableAt (by decide)).hasFDerivAt
  rw [(EventuallyEq.fderiv_eq hx),
    (((c.differentiableAt (by decide)).hasFDerivAt).comp x
     (show HasFDerivAt a.lift _ x from (hasFDerivAt_id x).prodMk dz)).fderiv]
  exact congrArg (fderiv ℝ F (a.lift x)) eqn

end Regular

theorem rtime : a.Regular 65 m.time := a.of_cd ((m.cdtime a.basin).of_le (by decide))

theorem rN : a.Regular 65 l.N := a.of_cd (a.eqs.cdN.of_le (by decide))

theorem rjac : a.Regular 65 (jacmat m.k) := a.of_cd ((m.cdk a.basin).jacmat (by decide))

theorem dz {x : E} (hb : x ∈ m.B) (hp : 0 < m.time x) (b : E) :
    fderiv ℝ m.z x (m.time x • b) =
      jacmat m.k x *ᵥ b - (jacmat m.k x *ᵥ b) 0 • m.z x := by
  have r := jac_ratio ((m.cdtime hb).differentiableAt (by decide)) (m.dk hb) hp.ne'
  change _ • jacmat m.z _ = _ at r
  rw [map_smul, ← jacmat_mulVec, ← Matrix.smul_mulVec, r, Matrix.sub_mulVec, dyad]
  rw [show δ m.time x = _ from δ_row (m.dk hb) 0]
  rfl

theorem dz_N {x : E} (hb : x ∈ m.B) (hp : 0 < m.time x) :
    fderiv ℝ m.z x (l.N x) = 0 := by
  apply smul_right_injective E hp.ne'
  beta_reduce
  rw [smul_zero, ← map_smul, dz hb hp, jacmat_mulVec, m.polar.transport _ hb,
    Pi.smul_apply, smul_eq_mul, mul_smul, Seed.z, show m.k x 0 = m.time x from rfl,
    smul_inv_smul₀ hp.ne', sub_self]

theorem Regular.dN {a : Approach m} {f : E → X} (hf : a.Regular (n + 1) f) (hn : n ≤ 65) :
    a.Regular n (fun x => fderiv ℝ f x (l.N x)) := by
  refine hf.diff (a.rN.of_le hn) ((a.const 0).cong ?_)
  filter_upwards [a.mem, a.pos] with x hb hp
  exact (dz_N hb hp).symm

theorem Regular.dt {a : Approach m} {f : E → X} {b : E → E}
    (hf : a.Regular (n + 1) f) (hn : n ≤ 65) (hb : a.Regular n b) :
    a.Regular n (fun x => fderiv ℝ f x (m.time x • b x)) := by
  have h := (a.rjac.of_le hn).mv hb
  refine hf.diff ((a.rtime.of_le hn).smul hb) ((h.sub ((h.entry 0).smul a.z)).cong ?_)
  filter_upwards [a.mem, a.pos] with x hx hp
  exact (dz hx hp _).symm

theorem Regular.jac {a : Approach m} {f : E → E} (hf : a.Regular 66 f) :
    a.Regular 65 (fun x => m.time x • jacmat f x) := by
  refine matrix fun i j => ((hf.dt le_rfl (a.const (Pi.single j 1))).entry i).cong ?_
  exact Eventually.of_forall fun x => by rw [map_smul]; rfl

end Approach

namespace Model

variable (m)

/-- The small parameter. -/
def e (x : E) : ℝ := l.Ω x / m.time x

/-- The lower order correction. -/
def v (x : E) : E := m.w x + m.F (m.z x) + l.Ω x • m.W x

/-- Error coefficient for transport of the correction. -/
def transportErr (x : E) : E := (2 * l.s x) • m.W x + jacmat m.W x *ᵥ l.N x

def G : E → M := gram l m.q

structure Here (x : E) : Prop where
  basin : x ∈ m.B
  pos : 0 < m.time x
  Ω : 0 < l.Ω x
  cd : ContDiffAt ℝ 242 m.W x
  eqn : m.q =ᶠ[𝓝 x] m.chart m.v

namespace Here

variable {m} {x : E} (h : m.Here x)

include h

theorem eqs : l.Equations 250 x := m.eqs h.basin

theorem ep : 0 < m.e x := div_pos h.Ω h.pos

theorem et : l.Ω x = m.e x * m.time x := (div_mul_cancel₀ _ h.pos.ne').symm

theorem k : m.k x = m.time x • m.z x := (smul_inv_smul₀ h.pos.ne' _).symm

theorem z : m.z x 0 = 1 := inv_mul_cancel₀ h.pos.ne'

theorem ew : m.e x • ((l.Ω x)⁻¹ • m.k x) = m.z x := by
  rw [h.k, h.et, mul_inv, mul_smul, inv_smul_smul₀ h.pos.ne', smul_inv_smul₀ h.ep.ne']

theorem eq : m.e x • m.q x = m.z x + m.e x • m.v x := by
  rw [h.eqn.eq_of_nhds, Seed.chart, smul_add, h.ew]

theorem etime : m.e x * m.q x 0 = 1 + m.e x * m.v x 0 := by
  simpa [h.z] using congrFun h.eq 0

theorem null : bil η (m.k x) (m.z x) = (2 / l.s l.v) * m.e x := by
  rw [Seed.z, bil_smul_right, m.polar.length _ h.basin, e]
  ring

theorem cdv : ContDiffAt ℝ 242 m.v x :=
  ((((m.cdw h.basin).of_le (by decide)).add
    (m.cdF.contDiffAt.comp _ ((m.cdz h.basin h.pos.ne').of_le (by decide)))).add
    ((h.eqs.cdΩ.of_le (by decide)).smul h.cd))

theorem dv : DifferentiableAt ℝ m.v x := h.cdv.differentiableAt (by decide)

theorem cdq : ContDiffAt ℝ 242 m.q x :=
  (m.cd_chart h.basin h.Ω.ne' h.cdv).congr_of_eventuallyEq h.eqn

theorem jac : jacmat m.q x = jacmat (m.chart m.v) x := h.eqn.jacmat_eq

theorem frame : l.Ω x • jacmat m.q x =
    m.frame m.v x - Matrix.vecMulVec ((l.Ω x)⁻¹ • m.k x) (δ l.Ω x) := by
  rw [h.jac, m.jac_chart h.basin h.Ω.ne' h.dv]

theorem transport :
    jacmat m.v x *ᵥ l.N x = jacmat m.w x *ᵥ l.N x + l.Ω x • m.transportErr x := by
  have dz := ((m.cdz h.basin h.pos.ne').differentiableAt (by decide)).hasFDerivAt
  have d := ((((m.cdw h.basin).differentiableAt (by decide)).hasFDerivAt).add
    (((m.cdF.contDiffAt.differentiableAt (by decide)).hasFDerivAt).comp x dz)).add
     (((h.eqs.cdΩ.differentiableAt (by decide)).hasFDerivAt).smul
      ((h.cd.differentiableAt (by decide)).hasFDerivAt))
  rw [jacmat_mulVec, show fderiv ℝ m.v x = _ from d.fderiv, transportErr]
  simp [Approach.dz_N h.basin h.pos, h.eqs.norm, jacmat_mulVec, smul_add]
  rw [add_comm, ← mul_smul, mul_comm]

end Here

end Model

namespace Approach

variable (a : Approach m)

theorem here : ∀ᶠ x in a.D, m.Here x := by
  have eqn : m.q =ᶠ[a.D] m.chart m.v := by
    filter_upwards [(m.form _ a.hp).filter_mono a.near, a.Ω_pos] with x hx hp
    rw [hx hp.ne', Normalized.raw, Seed.chart, Seed.chart, Model.v]
    abel
  filter_upwards [a.mem, a.pos, a.Ω_pos, (m.cdW _ a.hp).filter_mono a.near, a.around eqn]
    using fun _ => Model.Here.mk

theorem rk : a.Regular 65 m.k := a.of_cd ((m.cdk a.basin).of_le (by decide))

theorem re : a.Regular 65 m.e := by
  refine ((a.const (2 / l.s l.v)⁻¹).mul (a.rk.dot ((a.const η).mv a.z))).cong ?_
  filter_upwards [a.here] with x h
  rw [← bil, h.null, inv_mul_cancel_left₀ (div_ne_zero (by norm_num) m.good.s_neg.ne)]

theorem e_zero : Tendsto m.e a.D (𝓝 0) := by
  by_cases h : a.p = l.v
  · have hk : Tendsto m.k a.D (𝓝 0) := by
      simpa [h, m.polar.tip] using (m.cdk a.basin).continuousAt.tendsto.mono_left a.near
    obtain ⟨z, hz⟩ := a.converge
    have b : Tendsto (fun x => bil η (m.k x) (m.z x)) a.D (𝓝 0) := by
      simpa [bil] using hk.dotProduct (tendsto_const_nhds (x := η) |>.matrix_mulVec hz)
    have c := b.const_mul (2 / l.s l.v)⁻¹
    rw [mul_zero] at c
    refine c.congr' ?_
    filter_upwards [a.here] with x hx
    rw [hx.null, inv_mul_cancel_left₀ (div_ne_zero (by norm_num) m.good.s_neg.ne)]
  · have q := a.eqs.cdΩ.continuousAt.tendsto.div
      (m.cdtime a.basin).continuousAt.tendsto (m.k_face a.hp h).ne'
    rw [show l.Ω a.p = 0 from a.hp.2, zero_div] at q
    exact q.mono_left a.near

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Regular.small {a : Approach m} {f : E → X} (hf : a.Regular 65 f) :
    Tendsto (fun x => m.e x • f x) a.D (𝓝 0) := by
  obtain ⟨_, h⟩ := hf.limit
  simpa using a.e_zero.smul h

theorem cdW : ContDiffAt ℝ 242 m.W a.p := (m.cdW _ a.hp).self_of_nhds

theorem rv' : a.Regular 66 m.v :=
  (((a.of_cd ((m.cdw a.basin).of_le (by decide))).add
    (a.z.map _ fun _ => (m.cdF.contDiffAt.of_le (by decide)))).add
   ((a.of_cd (a.eqs.cdΩ.of_le (by decide))).smul (a.of_cd (a.cdW.of_le (by decide)))))

theorem rv : a.Regular 65 m.v := a.rv'.of_le (by decide)

theorem eq : a.Regular 65 (fun x => m.e x • m.q x) :=
  (a.z.add (a.re.smul a.rv)).cong (a.here.mono fun _ h => h.eq.symm)

theorem lim_time : Tendsto (fun x => m.e x * m.q x 0) a.D (𝓝 1) := by
  have h := (a.rv.entry 0).small.const_add 1
  rw [add_zero] at h
  exact h.congr' (a.here.mono fun _ h => h.etime.symm)

theorem time : Tendsto (fun x => m.q x 0) a.D atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [a.here, (a.e_zero.mul_const b).eventually_lt a.lim_time (by simp)] with x h hx
  exact (lt_of_mul_lt_mul_left hx h.ep.le).le

theorem rframe : a.Regular 65 (m.frame m.v) := by
  refine (a.rjac.add (a.re.smul a.rv'.jac)).cong ?_
  filter_upwards [a.here] with x h
  rw [← mul_smul, ← h.et]
  rfl

theorem rgi : a.Regular 65 (fun x => (l.g x)⁻¹) :=
  a.of_cd ((a.eqs.metric.contDiffAt.of_le (by decide)).matrix_inv a.eqs.metric.det_ne)

theorem rtransport : a.Regular 65 m.transportErr :=
  ((((a.const 2).mul (a.of_cd (a.eqs.cds.of_le (by decide)))).smul
    (a.of_cd (a.cdW.of_le (by decide)))).add
   ((a.of_cd (a.cdW.jacmat (by decide))).mv a.rN))

/-- Gram expansion. -/
theorem gram : ∃ f : E → M, a.Regular 65 f ∧
    ∀ᶠ x in a.D, m.G x = η + m.e x • f x := by
  have j := a.rv'.jac
  refine ⟨_, (((a.rtime.smul (a.of_cd ((m.sH _ a.basin).of_le (by decide)))).add
     (((a.rjac.mm a.rgi).mm j.transpose).add ((j.mm a.rgi).mm a.rframe.transpose))).sub
     (a.rk.sym (a.rtime.smul a.rtransport))), ?_⟩
  filter_upwards [a.here] with x h
  rw [Model.G, Scri.gram, h.jac]
  apply m.gram_scaled h.basin h.Ω.ne' h.dv h.et
  · rw [← mul_smul, ← h.et]
  · rw [h.transport, ← mul_smul, ← h.et]

theorem gram_lim : Tendsto m.G a.D (𝓝 η) := by
  obtain ⟨_, r, eqn⟩ := a.gram
  have h := r.small.const_add η
  rw [add_zero] at h
  exact h.congr' (EventuallyEq.symm eqn)

theorem det : ∀ᶠ x in a.D, (m.G x).det ≠ 0 :=
  a.gram_lim.matrix_det.eventually_ne eta_det_ne

theorem rG : a.Regular 65 m.G := by
  obtain ⟨_, r, eqn⟩ := a.gram
  exact ((a.const η).add (a.re.smul r)).cong (EventuallyEq.symm eqn)

theorem rinv : a.Regular 65 (fun x => (m.G x)⁻¹) := by
  refine a.rG.mapAt _ fun X h => contDiffAt_id.matrix_inv ?_
  exact tendsto_nhds_unique a.gram_lim h ▸ eta_det_ne

theorem gram_inv : ∃ f : E → M, a.Regular 65 f ∧
    ∀ᶠ x in a.D, (m.G x)⁻¹ = η + m.e x • f x := by
  obtain ⟨g, r, eqn⟩ := a.gram
  refine ⟨_, (((a.const η).mm r).mm a.rinv).neg, ?_⟩
  filter_upwards [eqn, a.det] with x e d
  rw [smul_neg, ← smul_mul_assoc, ← mul_smul_comm, eq_sub_of_add_eq' e.symm, mul_sub,
    sub_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d),
    eta_mul_eta, one_mul, mul_one]
  abel

end Approach

namespace Model.Here

variable {x : E} (h : m.Here x)
include h

theorem test (b : E) :
    l.Ω x * (m.e x * (jacmat m.q x 0 ⬝ᵥ b)) =
      m.e x * (m.frame m.v x *ᵥ b) 0 - (δ l.Ω x ⬝ᵥ b) := by
  rw [mul_left_comm, ← show (jacmat m.q x *ᵥ b) 0 = jacmat m.q x 0 ⬝ᵥ b from rfl,
      ← smul_eq_mul (l.Ω x), ← Pi.smul_apply, ← Matrix.smul_mulVec,
      h.frame, Matrix.sub_mulVec, dyad, Pi.sub_apply, mul_sub]
  congr 1
  rw [← smul_eq_mul, ← Pi.smul_apply, smul_comm, h.ew, Pi.smul_apply, h.z, smul_eq_mul, mul_one]

theorem test_N :
    m.e x * (jacmat m.q x 0 ⬝ᵥ l.N x) =
       -(l.s x) + m.e x * (fderiv ℝ m.v x (l.N x)) 0 := by
  apply mul_left_cancel₀ h.Ω.ne'
  rw [h.test, δ_apply, h.eqs.norm, m.frame_N h.basin, jacmat_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h.et, show m.k x 0 = m.time x from rfl]
  ring

end Model.Here

namespace Approach

variable (a : Approach m)

theorem timelike :
    ∀ᶠ x in a.D, bil (l.g x)⁻¹ (jacmat m.q x 0) (jacmat m.q x 0) < 0 := by
  filter_upwards [(a.gram_lim.matrix_elem 0 0).eventually (gt_mem_nhds (show η 0 0 < 0 by simp [eta])),
    a.Ω_pos] with x h hp
  change m.G x 0 0 < 0 at h
  rw [Model.G, Scri.gram, pull_apply] at h
  change bil _ (l.Ω x • jacmat m.q x 0) (l.Ω x • jacmat m.q x 0) < 0 at h
  rw [bil_smul_left, bil_smul_right] at h
  by_contra! hn
  exact h.not_ge (mul_nonneg hp.le (mul_nonneg hp.le hn))

theorem temporal_off (ne : a.p ≠ l.v) :
    ∀ᶠ x in a.D, (Cone.ofSlice (l.g x)).temporal (jacmat m.q x 0) := by
  let b := fun x => -Matrix.col (l.g x)⁻¹ 0
  have r : a.Regular 65 b := (a.rgi.map (fun g => g.col 0)
    fun _ => contDiffAt_id.matrix_col 0).neg
  have hn := ((contDiffAt_pi.mp a.eqs.cdN 0).continuousAt.tendsto.mono_left a.near)
  have ht := ((a.rframe.mv r).entry 0).small.add hn
  rw [zero_add] at ht
  filter_upwards [a.here, a.timelike, ht.eventually_const_lt (m.good.outflow _ a.hp ne)] with x h hx ht
  have s := h.eqs.sliced
  refine (s.good.temporal_iff_bil s.inv_col_time).mpr ⟨hx, ?_⟩
  rw [← mul_pos_iff_of_pos_left h.ep, ← mul_pos_iff_of_pos_left h.Ω, h.test, dotProduct_neg,
    sub_neg_eq_add, dotProduct_comm]
  nth_rw 2 [show Matrix.col (l.g x)⁻¹ 0 = (l.g x)⁻¹ 0 by
      ext i; exact h.eqs.metric.isSymm.inv.apply 0 i]
  rw [Leg.N, gradUp_eq] at ht
  exact ht

theorem temporal :
    ∀ᶠ x in a.u, (Cone.ofSlice (l.g x)).temporal (jacmat m.q x 0) := by
  by_cases ne : a.p ≠ l.v
  · exact (a.temporal_off ne).filter_mono a.le
  replace ne := not_not.mp ne
  have hn := a.eqs.cds.continuousAt.tendsto.mono_left a.near
  have ht := hn.neg.add ((a.rv'.dN le_rfl).entry 0).small
  rw [add_zero] at ht
  have neg : l.s a.p < 0 := ne.symm ▸ m.good.s_neg
  have near' := a.near
  rw [ne] at near'
  filter_upwards [a.here.filter_mono a.le, a.timelike.filter_mono a.le, a.reg,
    m.good.cone_iff.filter_mono (a.le.trans near'),
    (hn.eventually_lt_const neg).filter_mono a.le,
    (ht.eventually_const_lt (neg_pos.mpr neg)).filter_mono a.le] with x h hx hr hcone hs ht
  have norm : bil (l.g x) (l.N x) (l.N x) < 0 := by
    have j : l.g x *ᵥ l.N x = δ l.Ω x := by
      rw [Leg.N, gradUp_eq, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ h.eqs.metric.isUnit_det, Matrix.one_mulVec]
    rw [bil, j, dotProduct_comm, δ_apply, h.eqs.norm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs) h.Ω
  have s := h.eqs.sliced
  have u := s.good.time_of_causal (s.causal_iff.mpr ⟨norm.le, (hcone.mp hr.1).2⟩) norm
  refine (s.good.temporal_iff_bil u).mpr ⟨hx, ?_⟩
  rw [← mul_pos_iff_of_pos_left h.ep, h.test_N]
  exact ht

end Approach

theorem Model.clock (m : Model l) {p : E} (hp : p ∈ l.face) :
    Tendsto (fun x => m.q x 0) (𝓝[region l] p) atTop := by
  apply (tendsto_iff_ultrafilter ..).mpr
  intro u hu
  let a : Approach m := ⟨p, hp, u, hu⟩
  exact a.time.mono_left a.le

theorem Model.coordinates (m : Model l) {p : E} (hp : p ∈ l.face) :
    ∀ᶠ x in 𝓝[region l] p,
      ContDiffAt ℝ 242 m.q x ∧ (jacmat m.q x).det ≠ 0 ∧
      (Cone.ofSlice (l.g x)).temporal (jacmat m.q x 0) := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let a : Approach m := ⟨p, hp, u, hu⟩
  exact (((a.here.and a.det).filter_mono a.le).and a.temporal).mono fun x ⟨⟨h,d⟩,t⟩ =>
    ⟨h.cdq, by
      have z := (from_gram h.eqs.metric.det_ne d).1
      rw [Matrix.det_smul] at z
      exact right_ne_zero_of_mul z, t⟩

end Regular

/-!
## Decay

The conormal estimates, by pulling the conormal generators back to the
Leg. We apply these fields to q₀ times metric error (which pulls back
to a regular function), recovering the estimate for the metric error
itself at the end, with Leibniz handled in the LR J-calculus.
-/

section Decay

variable {l : Leg} {m : Model l}

open Ultra
open LR (field fieldCLM Z Zpow)

def factor (i : Fin 4) : ℝ := if i = 0 then 1 else 0

theorem field_eta (i : Fin 4) (p : E) :
    bil η p (fieldCLM i p) = factor i * bil η p p := by
  change bil η p (field i p) = _
  cases i using Fin.cases with
  | zero => rw [LR.field_zero]; simp [factor]
  | succ i =>
    rw [LR.field_succ, bil_eta]
    simp [LR.t, factor]
    ring

namespace Model

variable (m)

def covector (i : Fin 4) (x : E) : E := (m.G x)⁻¹ *ᵥ fieldCLM i (m.q x)

def along (i : Fin 4) (x : E) : ℝ := m.k x ⬝ᵥ m.covector i x

def error (i : Fin 4) (x : E) : E :=
  (l.g x)⁻¹ *ᵥ ((m.frame m.v x)ᵀ *ᵥ (m.e x • m.covector i x))

/-- Pulled back commutator. -/
def lift (i : Fin 4) (x : E) : E :=
  m.time x • m.error i x - m.along i x • l.N x

namespace Here

variable {m} {x : E} (h : m.Here x) (i : Fin 4)

include h

theorem conformal :
    bil η (m.k x) (fieldCLM i (m.z x)) =
    factor i * (2 / l.s l.v) * m.e x := by
  rw [mul_assoc, ← h.null, h.k, bil_smul_left, bil_smul_left, field_eta]
  ring

theorem leading :
    bil η (m.k x) (fieldCLM i (m.q x)) =
    factor i * (2 / l.s l.v) + bil η (m.k x) (fieldCLM i (m.v x)) := by
  apply mul_left_cancel₀ h.ep.ne'
  rw [← bil_smul_right, ← map_smul, h.eq, map_add, map_smul, bil_add_right,
    bil_smul_right, h.conformal]
  ring

theorem along_eq {R : M} (exp : (m.G x)⁻¹ = η + m.e x • R) :
    m.along i x =
      factor i * (2 / l.s l.v) + bil η (m.k x) (fieldCLM i (m.v x)) +
      m.k x ⬝ᵥ (R *ᵥ fieldCLM i (m.e x • m.q x)) := by
  rw [along, covector, exp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      map_smul, Matrix.mulVec_smul, ← h.leading]
  rfl

theorem lift_eq :
    m.lift i x = l.Ω x •
      ((l.g x)⁻¹ *ᵥ ((l.Ω x • jacmat m.q x)ᵀ *ᵥ m.covector i x)) := by
  rw [h.frame, Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.sub_mulVec,
      dyad, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_dotProduct,
      smul_sub, smul_eq_mul, ← mul_smul, mul_inv_cancel_left₀ h.Ω.ne',
      lift, error, along, Leg.N, gradUp_eq,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← mul_smul,
      mul_comm (m.time x), ← h.et]

theorem lift_push (d : (m.G x).det ≠ 0) :
    fderiv ℝ m.q x (m.lift i x) = field i (m.q x) := by
  rw [h.lift_eq, map_smul, ← jacmat_mulVec, ← Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e : m.G x = l.Ω x • jacmat m.q x * (l.g x)⁻¹ * (l.Ω x • jacmat m.q x)ᵀ := by
    rw [G, gram, pull, Matrix.transpose_transpose]
  rw [← e, covector, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d), Matrix.one_mulVec]
  rfl

end Here

end Model

namespace Approach

variable (a : Approach m)

theorem Regular.field {a : Approach m} {f : E → E} (r : a.Regular 65 f) (i : Fin 4) :
    a.Regular 65 (fun x => fieldCLM i (f x)) :=
  r.map _ fun _ => (fieldCLM i).contDiff.contDiffAt

theorem along (i : Fin 4) : a.Regular 65 (m.along i) := by
  obtain ⟨_, r, eqn⟩ := a.gram_inv
  refine (((a.const (factor i * (2 / l.s l.v))).add
      (a.rk.dot ((a.const η).mv (a.rv.field i)))).add
      (a.rk.dot (r.mv (a.eq.field i)))).cong ?_
  filter_upwards [a.here, eqn] with x h hx
  exact (h.along_eq i hx).symm

theorem e_covector (i : Fin 4) :
    a.Regular 65 (fun x => m.e x • m.covector i x) :=
  (a.rinv.mv (a.eq.field i)).cong (Eventually.of_forall fun _ => by
    rw [map_smul, Matrix.mulVec_smul]
    rfl)

theorem error (i : Fin 4) : a.Regular 65 (m.error i) :=
  a.rgi.mv (a.rframe.transpose.mv (a.e_covector i))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E → X}

theorem lift_der {n} (hn : n ≤ 65) (hf : a.Regular (n + 1) f) (i : Fin 4) :
    a.Regular n (fun x => fderiv ℝ f x (m.lift i x)) :=
  ((hf.dt hn ((a.error i).of_le hn)).sub (((a.along i).of_le hn).smul (hf.dN hn))).cong
    (Eventually.of_forall fun _ => by rw [Model.lift, map_sub, map_smul _ (m.along i _)])

theorem word (hf : a.Regular 65 (f ∘ m.q))
    (cd : ∀ᶠ x in a.u, ContDiffAt ℝ 65 f (m.q x)) (I : List (Fin 4)) {n : ℕ}
    (hn : n + I.length ≤ 65) :
    a.Regular n (Zpow I f ∘ m.q) := by
  induction I generalizing n with
  | nil => exact hf.of_le hn
  | cons i I ih =>
    rw [List.length_cons] at hn
    have d : ∀ᶠ x in a.D, DifferentiableAt ℝ (Zpow I f) (m.q x) := by
      apply eventually_bind.mpr
      filter_upwards [a.here.filter_mono a.le, cd] with x h c
      apply h.cdq.continuousAt.eventually
      have k := LR.cd_Zpow (k := 65) c I (l := 1) (by omega)
      rw [Nat.cast_one] at k
      filter_upwards [k.eventually (by decide)] using fun _ hy => hy.differentiableAt (by decide)
    refine (a.lift_der (n := n) (by omega) (ih (by omega)) i).cong ?_
    filter_upwards [a.here, a.det, d] with x h ne hd
    rw [fderiv_comp x hd (h.cdq.differentiableAt (by decide)), ContinuousLinearMap.comp_apply,
      h.lift_push i ne]
    rfl

def weighted (g : E → M) (x : E) : M := LR.t x • LR.dev g x

theorem weighted_cd {g : E → M} {x : E} (cd : ContDiffAt ℝ 65 g x) :
    ContDiffAt ℝ 65 (weighted g) x :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.smul (cd.sub contDiffAt_const)

theorem weighted_regular {g : E → M}
    (hyp : pullback m.q g =ᶠ[a.D] l.physical) :
    a.Regular 65 (weighted g ∘ m.q) := by
  obtain ⟨f,r,eqn⟩ := a.gram_inv
  refine ((a.eq.entry 0).smul r).cong ?_
  filter_upwards [eqn, hyp, a.here] with x hx e h
  have b : (m.G x)⁻¹ = g (m.q x) :=
    (read_gram h.Ω.ne' h.eqs.metric.det_ne e).2
  rw [Function.comp_apply, weighted, LR.dev, ← b, hx, add_sub_cancel_left,
    ← mul_smul, LR.t, mul_comm, Pi.smul_apply, smul_eq_mul]

end Approach

open Approach

theorem Model.decay (m : Model l) (g : E → M) (x : Hy E) {p : E}
    (hp : p ∈ l.face) (near : Near (𝓝 p) x) (hr : Ev (x ∈ region l))
    (hyp : Ev (pullback m.q g =ᶠ[𝓝 x] l.physical))
    (cd : Ev (ContDiffAt ℝ 65 g (m.q x)))
    (good : LR.Good (m.q x)) :
    LR.J 65 (LR.t (m.q x))⁻¹ (LR.dev g) (m.q x) := by
  let a : Approach m :=
    ⟨p, hp, ultra.map @x,
     show Tendsto @x uf (𝓝[region l] p) from tendsto_nhdsWithin_iff.mpr ⟨near,hr⟩⟩
  have c := cd.mono fun h => weighted_cd h
  have j : LR.J 65 1 (weighted g) (m.q x) := by
    apply LR.J.of_word good c
    intro I hI
    obtain ⟨z,h⟩ := (a.word (a.weighted_regular (g := g) (eventually_bind.mpr hyp))
      c I (n := 0) (by simpa)).limit
    have b := h.norm.abs.eventually_lt_const (lt_add_one _)
    exact bound_one_iff.mpr ⟨|‖z‖| + 1, (b.mono fun _ h => h.le).filter_mono a.le⟩
  have h := good.j_t_inv.smul j
  simp only [mul_one] at h
  refine h.congr_inside good fun q h => ?_
  rw [weighted, inv_smul_smul₀ h.t_pos.ne']

def Model.shifted (m : Model l) (T : ℝ) : Model l :=
  { m with
    F := fun z => m.F z + tx T 0
    q := shift m.q T
    cdF := m.cdF.add contDiff_const
    form := by
      intro p hp
      filter_upwards [m.form _ hp] with x h
      intro ne
      rw [shift, show tx (T + m.q x 0) (sp (m.q x)) = tx T 0 + m.q x from by
        simpa using tx_add T (m.q x 0) (0 : V 3) (sp (m.q x)), h ne]
      abel }

end Decay

/-! ## Assembly -/

public theorem proof [Wedge.Chart] [LegAPI] [CurvatureAPI] : API := by
  constructor
  intro l e f good tail
  obtain ⟨m,h⟩ := construct good tail
  exact ⟨m.q, h, m.clock, m.coordinates,
    fun T g x => (m.shifted T).decay g x⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.Scri.proof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri
