module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Motion at a reflecting equator

Compare the radial parts of the Hamiltonian vector for rays with angular
momenta ±1. The shift gives an exact source independent of radial
momentum in the Hamiltonian difference. Also explicit vector formula
for the spherically symmetric models; the flat reference trajectory and
its linearization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ### For component calculations -/

def sum4 (f : Fin 4 → ℝ) := f 0 + f 1 + f 2 + f 3

lemma expand_sum (f : Fin 4 → ℝ) : ∑ i, f i = sum4 f := Fin.sum_univ_four f

def mulVec4 (A : Mat 4 4) (v : V 4) : V 4 :=
  fun i => sum4 fun j => A i j * v j

lemma expand_mv (A : Mat 4 4) (v : V 4) : A *ᵥ v = mulVec4 A v := by
  funext i; exact expand_sum (fun j => A i j * v j)

def mul4 (A B : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun i j => sum4 fun k => A i k * B k j

lemma expand_mul (A B : Mat 4 4) : A * B = mul4 A B := by
  ext
  rw [mul_apply, expand_sum]
  rfl

/-! ### Symbol for a block form -/

def block (a k b c d : ℝ) : Mat 4 4 :=
  rows4 (vec4 a k b 0) (vec4 k c 0 0) (vec4 b 0 0 0) (vec4 0 0 0 d)

def iblock (a k b c d : ℝ) : Mat 4 4 :=
  let t := -k * c⁻¹ * b⁻¹
  rows4 (vec4 0 0 b⁻¹ 0) (vec4 0 c⁻¹ t 0)
    (vec4 b⁻¹ t ((k^2 * c⁻¹ - a) * b⁻¹^2) 0) (vec4 0 0 0 d⁻¹)

lemma symm_block (a k b c d : ℝ) : (block a k b c d).IsSymm := by
  unfold Matrix.IsSymm
  vring

lemma block_formula (a k : ℝ) {b c d : ℝ} {p : V 3}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hp : 0 < p 1) :
    Allows (block a k b c d) p ∧ tone (block a k b c d, p) =
      (k^2*c⁻¹ - a) * p 1 * b⁻¹ / 2 - k*c⁻¹ * p 0 +
      ((p 0)^2*c⁻¹ + (p 2)^2*d⁻¹) * b * (p 1)⁻¹ / 2 := by
  have hi : block a k b c d * iblock a k b c d = 1 := by
    rw [expand_mul]
    vring_mod [mul_inv_cancel₀ hb.ne', mul_inv_cancel₀ hc.ne', mul_inv_cancel₀ hd.ne']
  have hm : (block a k b c d).det ≠ 0 := by
    intro e
    simpa [det_mul, e] using congrArg Matrix.det hi
  simp only [Allows, tone, co_of_symm (symm_block ..), inv_eq_right_inv hi]
  let q := poly (iblock a k b c d) p
  have hd : q.d = p 1 * b⁻¹ := by
    simp only [q, poly, bil, expand_mv, dotProduct, expand_sum]
    vring
  have pos : 0 < q.d := by rw [hd]; positivity
  have ha : q.a = 0 := by
    simp only [q, poly, bil, expand_mv, dotProduct, expand_sum]
    vring
  have disc : q.disc = q.d^2 := by simp [Quad.disc,ha]
  refine ⟨⟨hm,pos,(by rw [disc]; positivity : 0 < q.disc)⟩, ?_⟩
  change q.root = _
  rw [Quad.root, disc, Real.sqrt_sq pos.le, div_eq_iff (add_pos pos pos).ne', hd]
  simp only [q, poly, bil, expand_mv, dotProduct, expand_sum]
  vring_mod [mul_inv_cancel₀ hb.ne', mul_inv_cancel₀ hp.ne']

/-! ### Equatorial structure -/

def mirror : Mat 4 4 := diagonal (vec4 1 1 1 (-1))

lemma mirror_sq : mirror * mirror = 1 := by rw [expand_mul]; vring

lemma mirror_t : mirrorᵀ = mirror := by vring

lemma co_mirror (A : Mat 4 4) : co (pull A mirror) = pull (co A) mirror := by
  simp [pull, co, Matrix.mul_inv_rev, inv_eq_right_inv mirror_sq, mirror_t, mul_add, add_mul,
    mul_assoc]

lemma tone_mirror (A : Mat 4 4) {p p' : V 3}
    (m : mirror *ᵥ tx 0 p = tx 0 p') :
    tone (pull A mirror,p) = tone (A,p') := by
  have t : mirror *ᵥ tx 1 0 = tx 1 0 := by rw [expand_mv]; vring
  simp [tone, co_mirror, poly, bil_pull, m, t]

/-- Pointwise conditions, typically used in an open band. -/
structure SymAxis (g : Form) (q : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ g q
  axial (gains : ℝ) : g (q + vec4 0 gains 0 0) = g q
  reflect : pull (g (mirror *ᵥ q)) mirror = g q
  symm : (g q).IsSymm
  radial : ∃ b > 0, (g q) *ᵥ vec4 0 0 1 0 = vec4 b 0 0 0
  east : 0 < g q 1 1
  north : 0 < g q 3 3

variable {g : Form} {q : V 4}

lemma SymAxis.block_eq (h : SymAxis g q) (hq : q 3 = 0) :
    0 < g q 0 2 ∧
      g q = block (g q 0 0) (g q 0 1) (g q 0 2) (g q 1 1) (g q 3 3) := by
  have m : mirror *ᵥ q = q := by rw [expand_mv]; vring_mod [hq]
  obtain ⟨b,hb,e⟩ := h.radial
  rw [expand_mv] at e
  have r := h.reflect
  simp only [m, pull, expand_mul] at r
  have eb : g q 0 2 = b := by vring_mod [e]
  exact ⟨eb.symm ▸ hb, by vring_mod [e, r, h.symm.eq]⟩

abbrev Pair := ℝ × ℝ

/-- Position and momentum in the v direction. -/
def vp : State →L[ℝ] Pair :=
  let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  (e.comp (.fst ℝ _ _)).prod (e.comp (.snd ℝ _ _))

lemma vp_apply (x : State) : vp x = (x.1 1,x.2 1) := rfl

/-- Longitude momentum, latitude and latitude momentum. -/
def off : State →L[ℝ] (ℝ × ℝ × ℝ) :=
  let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
  ((e 0).comp (.snd ℝ _ _)).prod (((e 2).comp (.fst ℝ _ _)).prod
    ((e 2).comp (.snd ℝ _ _)))

lemma off_apply (x : State) : off x = (x.2 0,x.1 2,x.2 2) := rfl

/-- Equatorial state. -/
def axial (z σ : ℝ) (r : Pair) : State := (vec3 z r.1 0, vec3 σ r.2 0)

lemma vp_axial (z σ : ℝ) (r : Pair) : vp (axial z σ r) = r := rfl

lemma off_axial (z σ : ℝ) (r : Pair) : off (axial z σ r) = (σ,0,0) := rfl

def axis (u z v : ℝ) : V 4 := tx u (vec3 z v 0)

def drift (g : Form) (q : V 4) : ℝ := -g q 0 1 * (g q 1 1)⁻¹

def kick (g : Form) (u z v : ℝ) : ℝ :=
  fderiv ℝ (drift g) (axis u z v) (vec4 0 0 1 0)

def pair (X w : State) := w.2 ⬝ᵥ X.1 - w.1 ⬝ᵥ X.2

lemma pair_ext {X Y : State} (e : ∀ w, pair X w = pair Y w) : X = Y := by
  apply Prod.ext
  · funext i
    simpa [pair] using e (0,Pi.single i 1)
  · funext i
    simpa [pair] using e (Pi.single i 1,0)

lemma test {u : ℝ} {x : State} (h : Sound g (u,x)) (w : State) :
    HasDerivAt (fun t => pitch g (u,x+t • w)) (pair (vector g (u,x)) w) (0 : ℝ) := by
  simpa [total, vector, pair] using test_deriv h.diff (0,w)

lemma along_axis (u z σ : ℝ) (r : Pair) (w : State) :
    Tendsto (fun t : ℝ => site (u,axial z σ r + t • w)) (𝓝 0) (𝓝 (axis u z r.1)) := by
  have d := ((cd_site (k:=0)).continuous.continuousAt).comp
    (continuousAt_const (y:=u) |>.prodMk (test_line (axial z σ r) w).continuousAt)
  simpa using! d.tendsto

lemma SymAxis.drift_cd (h : SymAxis g q) :
    ContDiffAt ℝ ∞ (drift g) q :=
  (h.cd.matrix_elem 0 1).neg.mul ((h.cd.matrix_elem 1 1).inv h.east.ne')

variable {u z : ℝ} {r : Pair}

lemma sound_axial (h : SymAxis g (axis u z r.1)) (hr : 0 < r.2)
    (σ : ℝ) : Sound g (u,axial z σ r) := by
  refine ⟨h.cd, ?_⟩
  obtain ⟨hp,e⟩ := h.block_eq rfl
  change Allows (g (axis u z r.1)) (axial z σ r).2
  rw [e]
  exact (block_formula _ _ hp h.east h.north (p := (axial z σ r).2) hr).1

lemma sign_pitch (h : SymAxis g (axis u z r.1)) (hr : 0 < r.2) :
    pitch g (u,axial z (-1) r) =
    pitch g (u,axial z 1 r) - 2 * drift g (axis u z r.1) := by
  obtain ⟨hp,e⟩ := h.block_eq rfl
  change tone (g (axis u z r.1),(axial z (-1) r).2) =
    tone (g (axis u z r.1),(axial z 1 r).2) - _
  rw [e, (block_formula _ _ hp h.east h.north (p:=(axial z (-1) r).2) hr).2,
         (block_formula _ _ hp h.east h.north (p:=(axial z 1 r).2) hr).2]
  vring

section

variable (h : ∀ᶠ q in 𝓝 (axis u z r.1), SymAxis g q)
include h

lemma rotate_vector (σ z' : ℝ) :
    vector g (u,axial z' σ r) = vector g (u,axial z σ r) := by
  let c := vec3 (z'-z) 0 0
  have e : (fun y => pitch g (y + (0,c,0))) =ᶠ[𝓝 (u,axial z σ r)] pitch g := by
    filter_upwards [((cd_site (k:=0)).continuous.continuousAt
      (x := (u,axial z σ r))).eventually h] with y hy
    simp only [pitch, shift_site]
    rw [show @Eq (V 4) (tx 0 c) (vec4 0 (z'-z) 0 0) by vring, hy.axial]
    simp
  unfold vector field
  rw [← e.fderiv_eq, fderiv_comp_add_right,
    show (u,axial z' σ r) = (u,axial z σ r) + (0,c,0) by vring]

lemma off_vector (hr : 0 < r.2) (σ : ℝ) :
    off (vector g (u,axial z σ r)) = 0 := by
  have d := test (sound_axial h.self_of_nhds hr σ)
  have a : pair (vector g (u,axial z σ r)) (vec3 1 0 0,0) = 0 := by
    refine (d _).unique ((hasDerivAt_const _ (pitch g (u,axial z σ r))).congr_of_eventuallyEq
      (.of_forall fun t => ?_))
    simp only [pitch]
    rw [show site (u,axial z σ r + t • (vec3 1 0 0,0)) =
      axis u z r.1 + vec4 0 t 0 0 by vring, h.self_of_nhds.axial]
    simp
    rfl
  have refl (a b : ℝ) :
      let w : State := (vec3 0 0 a, vec3 0 0 b)
      pair (vector g (u,axial z σ r)) w = pair (vector g (u,axial z σ r)) (-w) := by
    intro w
    refine (d w).unique ((d (-w)).congr_of_eventuallyEq ?_)
    filter_upwards [(along_axis u z σ r w).eventually h] with t ht
    unfold pitch
    rw [← ht.reflect,
      show mirror *ᵥ site (u,axial z σ r + t • w) =
        site (u,axial z σ r + t • -w) by rw [expand_mv]; vring]
    apply tone_mirror
    rw [expand_mv]
    vring
  simp only [pair, dotProduct, Fin.sum_univ_three] at a refl
  rw [off_apply]
  change @Eq (ℝ × ℝ × ℝ) _ _
  vring_mod [a, refl 1 0, refl 0 1]

lemma sign_vector (hr : 0 < r.2) :
    vp (vector g (u,axial z (-1) r)) =
      vp (vector g (u,axial z 1 r)) + (0,2 * kick g u z r.1) := by
  have e (w : Pair) :
      pair (vector g (u,axial z (-1) r)) (axial 0 0 w) =
        pair (vector g (u,axial z 1 r)) (axial 0 0 w) - 2 * (w.1 * kick g u z r.1) := by
    have d := test_deriv (h.self_of_nhds.drift_cd.differentiableAt (by decide))
      (w.1 • vec4 0 0 1 0)
    rw [map_smul, smul_eq_mul] at d
    refine (test (sound_axial h.self_of_nhds hr _) _).unique
      (((test (sound_axial h.self_of_nhds hr _) _).sub (d.const_mul 2)).congr_of_eventuallyEq ?_)
    have p : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (r+t • w).2 :=
      (test_line r w).continuousAt.snd.eventually (lt_mem_nhds (by simpa using hr))
    filter_upwards [p,(along_axis u z 1 r (axial 0 0 w)).eventually h] with t pt ht
    have ax (σ : ℝ) : axial z σ r + t • axial 0 0 w = axial z σ (r+t • w) := by vring
    rw [ax] at ht
    simp only [Pi.sub_apply]
    rw [ax, ax, show axis u z r.1 + t • (w.1 • vec4 0 0 1 0) =
      axis u z (r+t • w).1 by vring]
    exact sign_pitch ht pt
  simp only [pair, dotProduct, Fin.sum_univ_three] at e
  change @Eq Pair _ _
  vring_mod [e (1,0), e (0,1)]

end

/-! ### Models -/

section Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {x : E}
  {a k b c d : E → ℝ}

lemma cd_block
    (ha : ContDiffAt ℝ n a x) (hk : ContDiffAt ℝ n k x)
    (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x) (hd : ContDiffAt ℝ n d x) :
    ContDiffAt ℝ n (fun y => block (a y) (k y) (b y) (c y) (d y)) x := by
  rw [contDiffAt_matrix]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block] <;> first | assumption | exact contDiffAt_const

lemma cd_vec3 (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => vec3 (a y) (b y) (c y)) x := by
  rw [contDiffAt_pi]; intro i; fin_cases i <;> assumption

lemma cd_vec4 (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hc : ContDiffAt ℝ n c x) (hd : ContDiffAt ℝ n d x) :
    ContDiffAt ℝ n (fun y => vec4 (a y) (b y) (c y) (d y)) x := by
  rw [contDiffAt_pi]; intro i; fin_cases i <;> assumption

variable {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ}

lemma deriv_vec3 (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => vec3 (a s) (b s) (c s)) (vec3 a' b' c') t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption

lemma deriv_vec4 (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => vec4 (a s) (b s) (c s) (d s)) (vec4 a' b' c' d') t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption

lemma deriv_elem {k : ℕ} {f : ℝ → V k} {f' : V k}
    (d : HasDerivAt f f' t) (i : Fin k) : HasDerivAt (fun s => f s i) (f' i) t :=
  (hasDerivAt_pi (E' := fun _ => ℝ)).mp d i

lemma deriv_sq (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => (a s)^2) (2*(a t)*a') t := by
  simpa using ha.fun_pow 2

lemma deriv_cube (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => (a s)^3) (3*(a t)^2*a') t := by
  simpa using ha.fun_pow 3

lemma deriv_inv (ha : HasDerivAt a a' t) (h : a t ≠ 0) :
    HasDerivAt (fun s => (a s)⁻¹) (-a' * (a t)⁻¹^2) t := by
  simpa [div_eq_mul_inv, inv_pow] using! ha.inv h

end Regular

open Real (sin cos)

/-- Vaidya and one linear rotation mode. -/
def model (m J : ℝ) (q : V 4) : Mat 4 4 :=
  block (-((q 2)^2 - 2*m*(q 2)^3)) (-J*(q 2)^3 * (cos (q 3))^2) 1 ((cos (q 3))^2) 1

lemma cd_model {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {x : E}
    {m J : E → ℝ} {q : E → V 4}
    (hm : ContDiffAt ℝ n m x) (hJ : ContDiffAt ℝ n J x) (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun y => model (m y) (J y) (q y)) x := by
  have v := contDiffAt_pi.mp hq 2
  have c := ((contDiffAt_pi.mp hq 3).cos.pow 2)
  exact cd_block ((v.pow 2).sub (((contDiffAt_const (c:=2)).mul hm).mul (v.pow 3))).neg
    ((hJ.neg.mul (v.pow 3)).mul c) contDiffAt_const c contDiffAt_const

section

variable (m J : ℝ)

lemma model_symAxis (hy : cos (q 3) ≠ 0) : SymAxis (model m J) q where
  cd := cd_model contDiffAt_const contDiffAt_const contDiffAt_id
  axial _ := by simp [model]
  reflect := by
    rw [show mirror *ᵥ q = vec4 (q 0) (q 1) (q 2) (-q 3) by rw [expand_mv]; vring]
    simp only [pull, model, vec4_2, vec4_3, Real.cos_neg, expand_mul]
    vring
  symm := symm_block ..
  radial := ⟨1,one_pos,by rw [expand_mv]; vring⟩
  east := sq_pos_of_ne_zero hy
  north := one_pos

lemma near_model (u z v : ℝ) : ∀ᶠ q in 𝓝 (axis u z v), SymAxis (model m J) q := by
  have c : Continuous (fun q : V 4 => cos (q 3)) := Real.continuous_cos.comp (continuous_apply _)
  exact (c.continuousAt.eventually_ne (show cos (0:ℝ) ≠ 0 by simp)).mono
    fun _ h => model_symAxis m J h

lemma model_kick (u z v : ℝ) : kick (model m J) u z v = J * (3*v^2) := by
  have d := test_deriv ((near_model m J u z v).self_of_nhds.drift_cd.differentiableAt
    (by decide)) (vec4 0 0 1 0)
  have eq (t : ℝ) : drift (model m J) (axis u z v + t • vec4 0 0 1 0) = J * (v+t)^3 := by
    simp [drift, model, block, show axis u z v = vec4 u z v 0 by vring]
  simp only [eq] at d
  refine d.unique ?_
  simpa using (deriv_cube ((hasDerivAt_id' (0:ℝ)).const_add v)).const_mul J

end

def Ready (x : State) : Prop := 0 < x.2 1 ∧ cos (x.1 2) ≠ 0

lemma isOpen_ready : IsOpen {x | Ready x} :=
  (isOpen_lt continuous_const ((continuous_apply _).comp continuous_snd)).inter
    (isOpen_ne_fun (Real.continuous_cos.comp ((continuous_apply _).comp continuous_fst))
      continuous_const)

lemma ready_axial (z σ : ℝ) (hr : 0 < r.2) : Ready (axial z σ r) :=
  ⟨hr,(by simp : cos (0:ℝ) ≠ 0)⟩

section

variable {x : State} (m : ℝ)

lemma model_sound (J u : ℝ) (hx : Ready x) : Sound (model m J) (u,x) :=
  ⟨(model_symAxis m J hx.2).cd,
    (block_formula _ _ one_pos (sq_pos_of_ne_zero hx.2) one_pos hx.1).1⟩

def energy (x : State) : ℝ :=
  ((x.1 1)^2 - 2*m*(x.1 1)^3)*(x.2 1)/2 +
    ((x.2 0)^2*(cos (x.1 2))⁻¹^2 + (x.2 2)^2)*(x.2 1)⁻¹/2

lemma model_pitch (u : ℝ) (hx : Ready x) : pitch (model m 0) (u,x) = energy m x := by
  have e := (block_formula (-((x.1 1)^2 - 2*m*(x.1 1)^3))
    (-0 * (x.1 1)^3 * (cos (x.1 2))^2)
    one_pos (sq_pos_of_ne_zero hx.2) one_pos hx.1).2
  refine e.trans ?_
  simp [energy]

def speed (x : State) : State :=
  let k := x.2 0
  let l := x.2 2
  let v := x.1 1
  let b := (x.2 1)⁻¹
  let c := (cos (x.1 2))⁻¹
  (vec3 (k*c^2*b) ((v^2 - 2*m*v^3 - (k^2*c^2+l^2)*b^2)/2) (l*b),
   vec3 0 (-((v - 3*m*v^2)*(x.2 1))) (-(k^2*sin (x.1 2)*c^3*b)))

lemma energy_test (hx : Ready x) (w : State) :
    HasDerivAt (fun t => energy m (x+t • w)) (pair (speed m x) w) (0 : ℝ) := by
  have d := test_line x w
  have v := deriv_elem (deriv_left d) 1
  have k := deriv_elem (deriv_right d) 0
  have p := deriv_elem (deriv_right d) 1
  have l := deriv_elem (deriv_right d) 2
  have b := deriv_inv p (by simpa using hx.1.ne')
  have c := deriv_inv (deriv_elem (deriv_left d) 2).cos (by simpa using hx.2)
  refine (((((deriv_sq v).fun_sub ((deriv_cube v).const_mul (2*m))).fun_mul p).div_const 2).fun_add
    (((((deriv_sq k).fun_mul (deriv_sq c)).fun_add (deriv_sq l)).fun_mul b).div_const 2)).congr_deriv ?_
  simp only [zero_smul, add_zero, pair, dotProduct, Fin.sum_univ_three]
  vring

lemma model_vector (u : ℝ) (hx : Ready x) : vector (model m 0) (u,x) = speed m x := by
  apply pair_ext
  intro w
  refine (test (model_sound m 0 u hx) w).unique ((energy_test m hx w).congr_of_eventuallyEq ?_)
  have t : Tendsto (fun t : ℝ => x+t • w) (𝓝 0) (𝓝 x) := by
    simpa using (test_line x w).continuousAt.tendsto
  filter_upwards [t.eventually (isOpen_ready.mem_nhds hx)] with _ h using model_pitch _ _ h

lemma vector_axis {σ : ℝ} (hs : σ^2 = 1) (hr : 0 < r.2) (u z : ℝ) :
    vector (model m 0) (u,axial z σ r) =
      axial (σ*r.2⁻¹) 0 ((r.1^2-2*m*r.1^3-r.2⁻¹^2)/2,-((r.1-3*m*r.1^2)*r.2)) := by
  rw [model_vector _ _ (ready_axial _ _ hr)]
  simp [speed, axial, hs]

/-- Linearization at an equatorial state. -/
def slope (σ : ℝ) (r : Pair) (w : State) : State :=
  let b := r.2⁻¹
  let a := r.1-3*m*r.1^2
  (vec3 (w.2 0*b-σ*b^2*w.2 1) (a*w.1 1+b^3*w.2 1 - σ*b^2*w.2 0) (w.2 2*b),
    vec3 0 (-((1-6*m*r.1)*r.2*w.1 1)-a*w.2 1) (-(w.1 2*b)))

lemma slope_test {σ : ℝ} (hs : σ^2 = 1) (hr : 0 < r.2) (z : ℝ) (w : State) :
    HasDerivAt (fun t => speed m (axial z σ r+t • w)) (slope m σ r w) (0 : ℝ) := by
  have hx := ready_axial z σ hr
  have d := test_line (axial z σ r) w
  have v := deriv_elem (deriv_left d) 1
  have y := deriv_elem (deriv_left d) 2
  have k := deriv_elem (deriv_right d) 0
  have p := deriv_elem (deriv_right d) 1
  have l := deriv_elem (deriv_right d) 2
  have b := deriv_inv p (by simpa using hx.1.ne')
  have c := deriv_inv y.cos (by simpa using hx.2)
  have n := ((deriv_sq k).fun_mul (deriv_sq c)).fun_add (deriv_sq l)
  have e := ((deriv_sq v).fun_sub ((deriv_cube v).const_mul (2*m))).fun_sub
    (n.fun_mul (deriv_sq b))
  refine ((deriv_vec3 ((k.fun_mul (deriv_sq c)).fun_mul b) (e.div_const 2) (l.fun_mul b)).prodMk
    (deriv_vec3 (hasDerivAt_const _ 0)
      (((v.fun_sub ((deriv_sq v).const_mul (3*m))).fun_mul p).fun_neg)
      ((((deriv_sq k).fun_mul y.sin).fun_mul (deriv_cube c)).fun_mul b).fun_neg)).congr_deriv ?_
  simp only [zero_smul, add_zero, show (axial z σ r).1 2 = 0 from rfl, Real.sin_zero,
    Real.cos_zero, inv_one]
  vring_mod [hs]

lemma deriv_axis {σ : ℝ} (hs : σ^2 = 1) (hr : 0 < r.2) (u z : ℝ) (w : State) :
    fderiv ℝ (vector (model m 0)) (u,axial z σ r) (0,w) = slope m σ r w := by
  have hx := ready_axial z σ hr
  have d := test_deriv
    ((model_sound m 0 u hx).vector_cd.differentiableAt (by decide)) (0,w)
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at d
  refine d.unique ((slope_test m hs hr z w).congr_of_eventuallyEq ?_)
  have t : Tendsto (fun t : ℝ => axial z σ r+t • w) (𝓝 0) (𝓝 (axial z σ r)) := by
    simpa using (test_line (axial z σ r) w).continuousAt.tendsto
  filter_upwards [t.eventually (isOpen_ready.mem_nhds hx)] with _ h using model_vector _ _ h

end

/-! ### The ring, flat evolution and linearization

After very rapid mass loss, use as reference trajectory the Schwarzschild
circular photon data, but propagated by the flat Hamiltonian. The
reciprocal-radius radial dynamics and its linearization can be solved
explicitly. If P is the radial momentum and v the reciprocal radius,
then v+i/P satisfies a Riccati equation; the pair (P δv, δP/P)
for a variation just rotates like the latitude pair.
-/

def P₀ : ℝ := √27

lemma P₀_mem : P₀ ∈ Ioo 5 5.2 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

lemma P₀_pos : 0 < P₀ := by unfold P₀; positivity

lemma P₀_sq : P₀^2 = 27 := Real.sq_sqrt (by norm_num)

lemma P₀_inv : P₀⁻¹ = P₀ / 27 := by
  field_simp [P₀_pos.ne']
  exact P₀_sq.symm

def ring (z σ : ℝ) := axial z σ (1/3,P₀)

lemma ring_ready (z σ : ℝ) : Ready (ring z σ) := ready_axial z σ P₀_pos

lemma ring_vector {σ : ℝ} (hs : σ^2 = 1) (u z : ℝ) :
    vector (model 1 0) (u,ring z σ) = axial (σ*P₀⁻¹) 0 (0,0) := by
  rw [ring, vector_axis _ hs (by exact P₀_pos)]
  simp only [P₀_inv]
  vring_mod [P₀_sq]

lemma ring_pitch {σ : ℝ} (hs : σ^2 = 1) (u z : ℝ) :
    pitch (model 1 0) (u,ring z σ) = P₀⁻¹ := by
  rw [model_pitch _ _ (ring_ready _ _)]
  simp [energy, ring, axial, hs, P₀_inv]
  ring

/-- Cutoff just past v=0. -/
def uEnd : ℝ := 4.50001

namespace Ref
open scoped KArith

def D (t : ℝ) := 1 - t/3 + t^2/27
def n (t : ℝ) := 1/3 - 2*t/27

def P (t : ℝ) := P₀ * D t
def v (t : ℝ) := n t * (D t)⁻¹
def c (t : ℝ) := (1 - t/3 + t^2/54) * (D t)⁻¹
def s (t : ℝ) := (P₀/27 * (t - t^2/6)) * (D t)⁻¹
def angle (t : ℝ) := ∫ u in (0:ℝ)..t, (P u)⁻¹

def ray (σ z t : ℝ) : State :=
  axial (z + σ*angle t) σ (v t,P t)

lemma Dmin (t : ℝ) : 0.25 ≤ D t := by unfold D; karith [sq_nonneg (t-4.5)]

lemma Dpos (t : ℝ) : 0 < D t := by karith [Dmin t]

lemma Ppos (t : ℝ) : 0 < P t := mul_pos P₀_pos (Dpos t)

lemma ready (σ z t : ℝ) : Ready (ray σ z t) := ready_axial _ _ (Ppos t)

lemma ini (σ z : ℝ) : ray σ z 0 = ring z σ := by simp [ray, ring, angle, v, n, D, P]

lemma v_lo {t : ℝ} (ht : t ≤ uEnd) : -0.000003 < v t := by
  rw [v, ← div_eq_mul_inv, lt_div_iff₀ (Dpos _)]
  unfold n
  unfold uEnd at ht
  karith [ht,Dmin t]

lemma v_hi (t : ℝ) : v t < 0.4 := by
  rw [v, ← div_eq_mul_inv, div_lt_iff₀ (Dpos _)]
  unfold n D
  karith [sq_nonneg (t-2)]

lemma v_end : v uEnd < -0.000002 := by norm_num [v,n,D,uEnd]

lemma s_pos {t : ℝ} (ht : t ∈ Ioc 0 uEnd) : 0 < s t := by
  have hp : t < 6 := by unfold uEnd at ht; karith [ht.2]
  exact mul_pos (mul_pos (by karith [P₀_pos]) (by karith [hp*ht.1]))
    (inv_pos.mpr (Dpos t))

lemma dD (t : ℝ) : HasDerivAt D (-n t) t := by
  refine ((((hasDerivAt_id' t).div_const 3).const_sub 1).add
    ((deriv_sq (hasDerivAt_id' t)).div_const 27)).congr_deriv ?_
  vring

lemma di (t : ℝ) : HasDerivAt (fun u => (D u)⁻¹) (n t * (D t)⁻¹^2) t := by
  simpa using deriv_inv (dD t) (Dpos t).ne'

lemma cancel (t : ℝ) : D t * (D t)⁻¹ = 1 :=
  mul_inv_cancel₀ (Dpos t).ne'

lemma Pinv (t : ℝ) : (P t)⁻¹ = P₀/27 * (D t)⁻¹ := by rw [P,mul_inv,P₀_inv]

lemma dP (t : ℝ) : HasDerivAt P (-(v t * P t)) t := by
  refine ((dD t).const_mul P₀).congr_deriv ?_
  vring_mod [cancel t]

lemma dv (t : ℝ) : HasDerivAt v (((v t)^2 - (P t)⁻¹^2)/2) t := by
  rw [Pinv]
  refine (((((hasDerivAt_id' t).const_mul 2).div_const 27).const_sub
    (1/3)).mul (di t)).congr_deriv ?_
  vring_mod [cancel t,P₀_sq]

lemma dc (t : ℝ) : HasDerivAt c (-(s t * (P t)⁻¹)) t := by
  rw [Pinv]
  refine (((((hasDerivAt_id' t).div_const 3).const_sub 1).add
    ((deriv_sq (hasDerivAt_id' t)).div_const 54)).mul (di t)).congr_deriv ?_
  vring_mod [cancel t,P₀_sq]

lemma ds (t : ℝ) : HasDerivAt s (c t * (P t)⁻¹) t := by
  rw [Pinv]
  refine ((((hasDerivAt_id' t).sub
    ((deriv_sq (hasDerivAt_id' t)).div_const 6)).const_mul (P₀/27)).mul
      (di t)).congr_deriv ?_
  vring_mod [cancel t]

lemma dangle (t : ℝ) : HasDerivAt angle (P t)⁻¹ t := by
  have h : Continuous (fun y => (P y)⁻¹) := continuous_iff_continuousAt.mpr fun y =>
    (dP y).continuousAt.inv₀ (Ppos y).ne'
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma deriv {σ : ℝ} (hs : σ^2 = 1) (z u t : ℝ) :
    HasDerivAt (ray σ z) (vector (model 0 0) (u,ray σ z t)) t := by
  unfold ray
  rw [vector_axis _ hs (by exact Ppos t)]
  refine ((deriv_vec3 (((dangle t).const_mul σ).const_add z) (dv t)
    (hasDerivAt_const t 0)).prodMk (deriv_vec3 (hasDerivAt_const t σ)
      (dP t) (hasDerivAt_const t 0))).congr_deriv ?_
  vring

/-- Oscillator. -/
def X (a b t : ℝ) := c t * a + s t * b
def Y (a b t : ℝ) := c t * b - s t * a

section

attribute [local irreducible] c s P v

lemma dX (a b t : ℝ) : HasDerivAt (X a b) (Y a b t * (P t)⁻¹) t := by
  refine (((dc t).mul_const a).add ((ds t).mul_const b)).congr_deriv ?_
  vring

lemma dY (a b t : ℝ) : HasDerivAt (Y a b) (-(X a b t * (P t)⁻¹)) t := by
  refine (((dc t).mul_const b).sub ((ds t).mul_const a)).congr_deriv ?_
  vring

end

def motion (σ z a b l m t : ℝ) : State :=
  (vec3 (z + σ*(a-X a b t)) ((P t)⁻¹ * X a b t) (X l m t),
   vec3 0 (P t * Y a b t) (Y l m t))

section

attribute [local irreducible] v P X Y

lemma dmotion (σ z a b l m t : ℝ) :
    HasDerivAt (motion σ z a b l m) (slope 0 σ (v t,P t) (motion σ z a b l m t)) t := by
  have dx := dX a b t
  refine ((deriv_vec3 (((dx.const_sub a).const_mul σ).const_add z)
    ((deriv_inv (dP t) (Ppos t).ne').mul dx) (dX l m t)).prodMk
      (deriv_vec3 (hasDerivAt_const t 0) ((dP t).mul (dY a b t)) (dY l m t))).congr_deriv ?_
  vring_mod [mul_inv_cancel₀ (Ppos t).ne']

end

/-- Variation from w with longitude momentum component zero. -/
def jac (σ : ℝ) (w : State) : ℝ → State :=
  motion σ (w.1 0) (P₀*w.1 1) (P₀⁻¹*w.2 1) (w.1 2) (w.2 2)

lemma djac {σ : ℝ} (hs : σ^2 = 1) (z u : ℝ) (w : State) (t : ℝ) :
    HasDerivAt (jac σ w)
      (fderiv ℝ (vector (model 0 0)) (u,ray σ z t) (0,jac σ w t)) t := by
  rw [ray, deriv_axis _ hs (by exact Ppos t)]
  exact dmotion ..

lemma jac_ini {w : State} (hw : w.2 0 = 0) (σ : ℝ) : jac σ w 0 = w := by
  simp [jac, motion, X, Y, P, D, c, s]
  vring_mod [mul_inv_cancel₀ P₀_pos.ne',hw]

lemma kick_radial (σ : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 uEnd) :
    0 < (jac σ (axial 0 0 (0,1)) t).1 1 := by
  simpa [jac, motion, X, axial] using
    mul_pos (inv_pos.mpr (Ppos t)) (mul_pos (s_pos ht) (inv_pos.mpr P₀_pos))

lemma longitude (σ t : ℝ) :
    jac σ (axial 1 0 (0,0)) t = axial 1 0 (0,0) := by
  simp [jac, motion, X, Y, axial]

/-- Positivity even after the sign change of c. -/
lemma pos {t : ℝ} (ht : t ∈ Icc 0 uEnd) : 0 < 27*c t + 100*s t := by
  unfold c s
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_pos ?_ (inv_pos.mpr (Dpos _))
  have hl := ht.1
  have hu : t ≤ 5 := by unfold uEnd at ht; karith [ht.2]
  have hn : 0 ≤ t-t^2/6 := by karith [hl*hu,hl]
  karith [P₀_mem.1 * hn, hl*hu,hl,hu]

lemma projects {σ t : ℝ} {w : State}
    (ht : t ∈ Icc 0 uEnd) (hw : w.2 = vec3 0 (100*w.1 1) (100*w.1 2))
    (h : (jac σ w t).1 = 0) : w = 0 := by
  have sp : 0 ≤ s t := by
    rcases ht.1.eq_or_lt with e|e
    · simp [← e,s]
    · exact (s_pos ⟨e,ht.2⟩).le
  have hp : 0 < c t + 100*s t := by karith [pos ht, sp]
  have hz := congrFun h 0
  have hx := congrFun h 1
  have hy := congrFun h 2
  simp only [jac, motion, X, hw, vec3_0, vec3_1, vec3_2, Pi.zero_apply] at hz hx hy
  replace hx := (mul_eq_zero.mp hx).resolve_left (inv_pos.mpr (Ppos t)).ne'
  have hv : w.1 1 = 0 :=
    (mul_eq_zero.mp (show (27*c t+100*s t)*w.1 1 = 0 by
      rw [P₀_inv] at hx
      exact (mul_eq_zero.mp (show P₀*((27*c t+100*s t)*w.1 1)=0 by
        karith [hx])).resolve_left P₀_pos.ne')).resolve_left (pos ht).ne'
  have hl : w.1 2 = 0 :=
    (mul_eq_zero.mp (show (c t+100*s t)*w.1 2 = 0 by karith [hy])).resolve_left hp.ne'
  simp [hv] at hz
  change @Eq State _ _
  vring_mod [hz,hv,hl,hw]

end Ref

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
