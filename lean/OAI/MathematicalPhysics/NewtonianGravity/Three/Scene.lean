module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Frames
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal

/-!
# Recovering moving sites from one plane (§2)

`Scene.data`: the moment arrays in the reconstruction theorem. We can
use arbitrary site counts here (no angular rank hypothesis).
The plane is oriented as in the normalized coordinates of the processor.
(The opposite sign convention in the plane just conjugates complex data.)

* Algebra: Prony separation.
* Gram: distances and exact reconstruction (including spatial cases with in-plane motion).
* Result: stable labeled inverse (including NC).
* Harmonic: reading the moments from the potential.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)
variable {d : ℕ}

/-- Horizontal component of a position (x + i y). -/
def plus : V d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (axis d 0)) +
    I • Complex.ofRealCLM.comp (innerSL ℝ (axis d 1))

/-- Π (negative imaginary convention). -/
def minus : V d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (axis d 0)) -
    I • Complex.ofRealCLM.comp (innerSL ℝ (axis d 1))

def height : V d →L[ℝ] ℝ := innerSL ℝ (axis d 2)

/-- Inclusion of the horizontal plane (`plus` convention). -/
def plane (d : ℕ) : ℂ →L[ℝ] V d :=
  Complex.reCLM.smulRight (axis d 0) + Complex.imCLM.smulRight (axis d 1)

theorem plus_apply (x : V d) :
    plus x = ⟪axis d 0, x⟫ + I * ⟪axis d 1, x⟫ := rfl

theorem minus_apply (x : V d) :
    minus x = ⟪axis d 0, x⟫ - I * ⟪axis d 1, x⟫ := rfl

theorem height_apply (x : V d) : height x = ⟪axis d 2, x⟫ := rfl

theorem plane_apply (d : ℕ) (z : ℂ) :
    plane d z = z.re • axis d 0 + z.im • axis d 1 := rfl

theorem minus_eq_conj_plus (x : V d) : minus x = conj (plus x) := by
  simp [minus_apply, plus_apply, sub_eq_add_neg]

theorem plus_plane (hd : 2 ≤ d) (z : ℂ) : plus (plane d z) = z := by
  rw [plane_apply, plus_apply]
  apply Complex.ext <;>
    simp [inner_add_right, real_inner_smul_right, show 1 < d from hd, show 0 < d by omega]

/-- Wirtinger derivative (z, not z-bar). -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Minus the binomial coefficient factor. -/
def damp (j : ℕ) : ℂ :=
  -∏ n ∈ Finset.range j, ((n : ℂ) + 1 / 2) / (n + 1)

lemma damp_ne (j : ℕ) : damp j ≠ 0 := by
  rw [damp, neg_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun n _ => div_ne_zero ?_ (Nat.cast_add_one_ne_zero n)
  have h : 0 < (n : ℝ) + 1 / 2 := by positivity
  have e := Complex.ofReal_ne_zero.mpr h.ne'
  push_cast at e
  exact e

end OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony

open Filter Harmonic
open scoped RealInnerProductSpace Topology

/-- One point mass `β` with position `X`, velocity `T`. -/
abbrev Site (d : ℕ) := ℝ × V d × V d

variable {d p : ℕ}

namespace Site

variable (s : Site d)

abbrev β := s.1
abbrev X := s.2.1
abbrev T := s.2.2

def node : ℂ := minus s.X / (↑(‖s.X‖ ^ 2 : ℝ) : ℂ)

def a : ℝ := ⟪s.X, s.T⟫ / ‖s.X‖ ^ 2

def transverse : V d := s.T - s.a • s.X

def weight : ℝ := s.β / ‖s.X‖

def contribution (m : ℕ) : ℂ := s.weight * s.node ^ m

/-- Vertical reflection (trivial in the plane). -/
def reflect : Site d := (s.β, flipAxis d 2 s.X, flipAxis d 2 s.T)

end Site

/-- Array of sites (same shape as the exterior data of `D.CF`). -/
abbrev Scene (p d : ℕ) :=
  (Fin p → ℝ) × (Fin p → V d) × (Fin p → V d)

/-- Array of observations (`ℓ = 0, 1, 2`, harmonic index starts at 2).
The last block will be padded with zeros in the planar case. -/
abbrev Data (p : ℕ) :=
  (Fin (2 * p) → ℂ) × (Fin (2 * p) → ℂ) × (Fin p → ℂ)

/-- Labels for site decoding. `perm i` is the site with rank `i` by increasing node
modulus. In space, `signs i = true` indicates positive vertical component of transverse
velocity at site `i` (indexed by label, **not** rank). -/
structure Labels (p : ℕ) where
  perm : Equiv.Perm (Fin p)
  signs : Fin p → Bool

instance : Finite (Labels p) :=
  Finite.of_injective (fun o => (o.perm, o.signs)) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl)

def Labels.sign (o : Labels p) (i : Fin p) : ℝ :=
  if o.signs i then 1 else -1

namespace Scene

variable (x : Scene p d)

abbrev X := x.2.1
abbrev T := x.2.2

def site (i : Fin p) : Site d := (x.1 i, x.2.1 i, x.2.2 i)

def node (i : Fin p) : ℂ := (x.site i).node

abbrev transverse (i : Fin p) := (x.site i).transverse

def vertical (o : Labels p) (i : Fin p) : ℝ :=
  o.sign i * height (x.transverse i)

def move (t : ℝ) : Scene p d :=
  (x.1, x.2.1 + t • x.2.2, x.2.2)

/-- The harmonic moments in the reconstruction theorem. -/
def moment (m : ℕ) : ℂ :=
  ∑ i, (x.site i).contribution m

def readout (m ℓ : ℕ) : ℂ :=
  iteratedDeriv ℓ (fun t => (x.move t).moment m) 0

def data : Data p :=
  (fun j => x.readout (2 + j) 0, fun j => x.readout (2 + j) 1,
   fun j => if d = 3 then x.readout (2 + j) 2 else 0)

/-- Assumptions on positions and masses for the inverse problem. -/
structure Positive : Prop where
  beta : ∀ i, 0 < x.1 i
  nz : ∀ i, x.X i ≠ 0

/-- Also no collisions between sites. -/
structure Mem : Prop extends x.Positive where
  inj : Function.Injective x.X

/-- Geometric hypotheses for stable inversion. `r` simply lower bounds the
signed vertical transverse velocity in space; in the plane one may always take `r=1`.
-/
structure Margin (o : Labels p) (C r : ℝ) : Prop where
  node : ∀ i, C⁻¹ ≤ ‖x.node i‖
  gap : ∀ i j, i < j → C⁻¹ ≤ ‖x.node (o.perm j)‖ - ‖x.node (o.perm i)‖
  vertical : d = 3 → ∀ i, r ≤ x.vertical o i
  slope : d = 3 → ∀ i, ‖x.transverse i‖ ≤ C * x.vertical o i

/--
Geometric conditions on normalized sites from §T, at constants `C ≥ 1` and transverse
margin `r > 0`, used on compact subsets of the good locus.
* In space we quantify positional rank by the area spanned by two vectors.
  In the plane we don't add a rank condition (work on scenes with nonzero radii).
* In space the transverse velocity at each site has a definite vertical component.
-/
structure Geometry (C r : ℝ) (o : Labels p) : Prop extends x.Margin o C r where
  rank : d = 3 → ∃ i j, r ≤ ‖wedge (x.X i) (x.X j)‖

/-! ## Regularity -/

variable {x}

theorem smooth_X (i : Fin p) :
    ContDiff ℝ ⊤ (fun x : Scene p d => x.X i) := by
  unfold X
  fun_prop

theorem smooth_T (i : Fin p) :
    ContDiff ℝ ⊤ (fun x : Scene p d => x.T i) := by
  unfold T
  fun_prop

theorem smooth_beta (i : Fin p) :
    ContDiff ℝ ⊤ (fun x : Scene p d => x.1 i) := by fun_prop

theorem Positive.eventually (h : x.Positive) : ∀ᶠ y in 𝓝 x, y.Positive := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, y.X i ≠ 0 :=
    eventually_all.mpr fun i => (smooth_X i).continuous.continuousAt.eventually_ne (h.nz i)
  have hb : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y.1 i :=
    eventually_all.mpr fun i =>
      (smooth_beta i).continuous.continuousAt.eventually (lt_mem_nhds (h.beta i))
  exact (hb.and hn).mono fun _ h => ⟨h.1, h.2⟩

theorem Mem.eventually (h : x.Mem) : ∀ᶠ y in 𝓝 x, y.Mem := by
  have hi : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y.X i ≠ y.X j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      (isOpen_ne_fun (smooth_X i).continuous (smooth_X j).continuous).mem_nhds (h.inj.ne hij)
  exact (h.toPositive.eventually.and hi).mono fun _ h =>
    ⟨h.1, fun _ _ e => by_contra fun hij => h.2 _ _ hij e⟩

private theorem cast_smooth {f : Scene p d → ℝ} (hf : ContDiffAt ℝ ⊤ f x) :
    ContDiffAt ℝ ⊤ (fun y => (f y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

theorem smooth_weight {i : Fin p} (h : x.X i ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => (y.site i).weight) x :=
  (smooth_beta i).contDiffAt.div ((smooth_X i).contDiffAt.norm ℝ h) (norm_ne_zero_iff.mpr h)

theorem smooth_node {i : Fin p} (h : x.X i ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => y.node i) x :=
  (minus.contDiff.contDiffAt.comp x (smooth_X i).contDiffAt).mul
    ((cast_smooth ((smooth_X i).contDiffAt.norm_sq ℝ)).inv
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h))))

theorem smooth_a {i : Fin p} (h : x.X i ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => (y.site i).a) x := by
  have hx : ContDiffAt ℝ ⊤ (fun y => y.X i) x := (smooth_X i).contDiffAt
  exact (hx.inner ℝ (smooth_T i).contDiffAt).div (hx.norm_sq ℝ)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

theorem smooth_transverse {i : Fin p} (h : x.X i ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => y.transverse i) x :=
  (smooth_T i).contDiffAt.sub ((smooth_a h).smul (smooth_X i).contDiffAt)

theorem smooth_vertical {i : Fin p} (h : x.X i ≠ 0) (o : Labels p) :
    ContDiffAt ℝ ⊤ (fun y => y.vertical o i) x :=
  contDiffAt_const.mul (height.contDiff.contDiffAt.comp x (smooth_transverse h))

theorem smooth_moment (h : ∀ i, x.X i ≠ 0) (m : ℕ) :
    ContDiffAt ℝ ⊤ (fun y => y.moment m) x :=
  ContDiffAt.sum fun i _ => (cast_smooth (smooth_weight (h i))).mul ((smooth_node (h i)).pow _)

theorem param_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → ℂ) {y : E} {t : ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) (y, t)) (ℓ : ℕ) :
    ContDiffAt ℝ ⊤ (fun z => iteratedDeriv ℓ (f z.1) z.2) (y, t) := by
  induction ℓ with
  | zero => simp only [iteratedDeriv_zero]; exact hf
  | succ ℓ ih =>
    simp only [iteratedDeriv_succ, deriv]
    refine (ContDiffAt.fderiv (f := fun z => iteratedDeriv ℓ (f z.1))
      (x₀ := (y, t)) (𝕜 := ℝ) (n := ⊤) ?_ contDiffAt_snd le_top).clm_apply contDiffAt_const
    exact ContDiffAt.comp (f := fun w : (E × ℝ) × ℝ => (w.1.1, w.2)) ((y, t), t) ih
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem move_zero (x : Scene p d) : x.move 0 = x := by
  rw [move, zero_smul, add_zero]

theorem smooth_move : ContDiff ℝ ⊤ (Function.uncurry (@move _ _ : Scene p d → _)) := by
  unfold Function.uncurry move
  fun_prop

theorem move_sample (h : x.Positive) (m : ℕ) :
    ContDiffAt ℝ ⊤ (Function.uncurry (fun y t => (y.move t).moment m)) (x, 0) := by
  exact ContDiffAt.comp (f := Function.uncurry move) (g := fun y => y.moment m) (x, 0)
    (by rw [Function.uncurry_apply_pair, move_zero]; exact smooth_moment h.nz m)
    smooth_move.contDiffAt

/-- Regularity for taking the derivatives in `readout`.
The site conditions also hold near time zero. -/
theorem moment_path (h : x.Positive) :
    (∀ m, ContDiffAt ℝ ⊤ (fun t => (x.move t).moment m) 0) ∧
      ∀ᶠ t in 𝓝 0, (x.move t).Positive := by
  refine ⟨fun m => ContDiffAt.comp (f := fun t => (x, t)) 0
    (move_sample h m) (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
  have e : Tendsto (fun t => x.move t) (𝓝 0) (𝓝 x) := by
    simpa only [Function.uncurry_apply_pair, move_zero, Function.comp_def] using
      smooth_move.continuous.continuousAt.tendsto.comp
        (show Tendsto (fun t => (x, t)) _ (𝓝 (x, (0 : ℝ))) from tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact e.eventually h.eventually

theorem readout_smooth (h : x.Positive) (m ℓ : ℕ) :
    ContDiffAt ℝ ⊤ (fun y => y.readout m ℓ) x :=
  ContDiffAt.comp (f := fun y => (y, (0 : ℝ))) x (param_deriv _ (move_sample h m) ℓ)
    (contDiffAt_id.prodMk contDiffAt_const)

theorem analytic (h : x.Positive) : AnalyticAt ℝ data x := by
  refine ContDiffAt.analyticAt (ContDiffAt.prodMk
    (contDiffAt_pi.mpr fun i => readout_smooth h _ _)
    (ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => readout_smooth h _ _) ?_))
  refine contDiffAt_pi.mpr fun i => ?_
  split
  · exact readout_smooth h _ _
  · exact contDiffAt_const

end Scene

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
