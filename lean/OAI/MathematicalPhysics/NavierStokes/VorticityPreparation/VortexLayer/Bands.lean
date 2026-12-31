module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder

/-! # Local propagation of horizontal bands

Interface at the level of the graph equation, independent of the detailed
derivation or change of variables.
Follows Paper I §43 (graph comparison). We allow a right time derivative.

We couple a *pair* of equations, i.e. control also secants with
an arbitrary magnification. This is for stability with respect to
the perturbation. A second pairing in the assumptions is used
to capture Lipschitz dependence of the coefficients on the solution.
It serves both for a parametrix iteration in spectral norms and for a
maximum principle to justify the approximation.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer

open scoped FastNormed FastVector

/-! ## Form of the graph equation

Each component has the same principal diffusion directions. Cross-component
terms may contain first derivatives in these directions only.

The equation in this form is
`∂ₜ g(t,x) = C.act σ (g t) x - damp(t) (g t x)`, where `C` may depend
nonlocally on the state near `x`. Its large part will be
vertical diffusion with directions depending only on longitude.
-/

def Frame.damp (f : Frame) (t : ℝ) := matDiag (f.damping t)

/-- Vertical differentiation scale in the equation. -/
def Frame.σ (f : Frame) (vis : Bool) (t : ℝ) := if vis then f.d t else 0

/--
Terms on the right hand side from:
zeroth order (including sources), drift, and
three scalar diffusion directions coupled with first order matrices.
All in flat coordinates, directions in units with vertical length σ.
-/
abbrev Principal := GS × R3 × (Fin 3 → R3 × (GS →L[ℝ] GS))

namespace Principal

def zeroth (c : Principal) := c.1
def drift (c : Principal) := c.2.1
def dir (c : Principal) (i : Fin 3) := (c.2.2 i).1
def cross (c : Principal) (i : Fin 3) := (c.2.2 i).2

def act (c : Principal) (σ : ℝ) (f : R3 → GS) (x : R3) : GS :=
  c.zeroth + fderiv ℝ f x (vertScale σ c.drift) +
    ∑ i : Fin 3,
      let v := vertScale σ (c.dir i)
      fderiv ℝ (fderiv ℝ f) x v v + c.cross i (fderiv ℝ f x v)

/-- Rescale the vertical slots of all directions. -/
def rescale (c : Principal) (r : ℝ) : Principal :=
  (c.zeroth, vertScale r c.drift, fun i => (vertScale r (c.dir i), c.cross i))

theorem rescale_act (c : Principal) (r d : ℝ) (f : R3 → GS) (x : R3) :
    (c.rescale r).act d f x = c.act (r * d) f x := by
  have h (v) : vertScale d (vertScale r v) = vertScale (r * d) v := by
    rw [vertScale_comp_apply, mul_comm]
  simp only [act, rescale, zeroth, drift, dir, cross, h]

end Principal

namespace Window

def leadingQ (p : Window) (vis : Bool) (t z : ℝ) (i : Fin 3) : ℝ :=
  if vis then ((p.L t (p.pole z)).inverse (unitVec i)) 2 else 0

/-- Reference vertical diffusion coefficient bundle (horizontally constant). -/
def leading (p : Window) (vis : Bool) (t : ℝ) (x : R3) : Principal :=
  (0, 0, fun i => (p.leadingQ vis t (x 2) i • ez, 0))

end Window

/-!
## Polynomial dependence on the coefficients of the principal part

`act` is the product of
* a "reader" depending quadratically on the principal coefficients, and
* the derivative "sample" to be used as input to that reader.

This description is useful both for the Lipschitz bounds in ordinary
norms and for relative estimates in spectral gauges.
-/

namespace Principal

abbrev First := R3 →L[ℝ] GS
abbrev Second := R3 →L[ℝ] First

/-- Sample space: homogenizing slot and derivatives. -/
abbrev Slot := ℝ × First × Second
abbrev Lift := ℝ × Principal

namespace Fast

fast_pair ℝ Principal
fast_pair ℝ Second
fast_pair ℝ Lift
fast_pair ℝ Slot

end Fast
open scoped Fast

abbrev Row := Slot →L[ℝ] GS

namespace Fast

fast_pair ℝ Row

end Fast

section
variable {U V W Z : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def mkLinear (f : U → Z)
    (h : ∀ x y (a : ℝ), f (x + a • y) = f x + a • f y) : U →L[ℝ] Z :=
  let h' x y : f (x + y) = f x + f y := by simpa using h x y 1
  LinearMap.toContinuousLinearMap {
    toFun := f
    map_add' := h'
    map_smul' := fun a x => add_left_cancel ((h' x _).symm.trans (h x x a))
  }

def tri (f : U → V → W → Z)
    (u : ∀ (a : ℝ) x x' y z, f (x + a • x') y z = f x y z + a • f x' y z)
    (v : ∀ (a : ℝ) x y y' z, f x (y + a • y') z = f x y z + a • f x y' z)
    (w : ∀ (a : ℝ) x y z z', f x y (z + a • z') = f x y z + a • f x y z') :
    U →L[ℝ] V →L[ℝ] W →L[ℝ] Z :=
  mkLinear (fun x =>
    mkLinear (fun y => mkLinear (f x y) (fun _ _ _ => w ..))
      (by intros; ext; exact v ..))
    (by intros; ext; exact u ..)

end

-- Elementary rules to check linearity of the polarization.
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x y z x' y' z' : E} {a : ℝ}

private theorem lin_add (h : x = y + a • z) (h' : x' = y' + a • z') :
    x + x' = y + y' + a • (z + z') := by
  rw [h, h', smul_add, add_add_add_comm]

private theorem lin_sum {x y z : Fin 3 → E} (h : ∀ i, x i = y i + a • z i) :
    ∑ i, x i = ∑ i, y i + a • (∑ i, z i) := by
  simp_rw [h, Finset.sum_add_distrib, Finset.smul_sum]

private theorem lin_const {r : ℝ} (h : x = y + a • z) :
    r • x = r • y + a • (r • z) := by rw [h, smul_add, smul_comm r a]

private theorem lin_smul {r s t : ℝ} (h : r = s + a • t) :
    r • x = s • x + a • (t • x) := by rw [h, add_smul, smul_assoc]

private theorem lin_map {L : E →L[ℝ] F} (h : x = y + a • z) :
    L x = L y + a • L z := by rw [h, map_add, map_smul]

private theorem lin_apply {L M N : E →L[ℝ] F} (h : L = M + a • N) :
    L x = M x + a • N x := by rw [h]; rfl

end

/-- Polarized reader `Lift →L[ℝ] Lift →L[ℝ] Row`. -/
def reader₂ :=
  tri (fun (c e : Lift) (z : Slot) =>
    e.1 • (z.1 • c.2.zeroth + z.2.1 c.2.drift) +
      ∑ i, (z.2.2 (c.2.dir i) (e.2.dir i) + c.2.cross i (z.2.1 (e.2.dir i))))
    (by
      intros
      exact lin_add (lin_const (lin_add (lin_const rfl) (lin_map rfl)))
        (lin_sum fun i => lin_add (lin_apply (lin_map rfl)) (lin_apply rfl)))
    (by
      intros
      exact lin_add (lin_smul rfl)
        (lin_sum fun i => lin_add (lin_map rfl) (lin_map (lin_map rfl))))
    (by
      intros
      exact lin_add (lin_const (lin_add (lin_smul rfl) (lin_apply rfl)))
        (lin_sum fun i => lin_add (lin_apply (lin_apply rfl)) (lin_map (lin_apply rfl))))

/-- The coefficients give, quadratically, a row to act on derivative samples. -/
def reader (c : Principal) : Row := reader₂ (1, c) (1, c)

/-- Augmented derivative sample: `r` is set to 1 for evaluation of the affine terms,
0 when taking differences. -/
def sample (r d : ℝ) (f : R3 → GS) (x : R3) : Slot :=
  (r,
    (fderiv ℝ f x).comp (vertScale d),
    ((((fderiv ℝ (fderiv ℝ f) x).comp (vertScale d)).flip).comp (vertScale d)).flip)

theorem reader_sample (c : Principal) (r d : ℝ) (f : R3 → GS) (x : R3) :
    c.reader (sample r d f x) =
      r • c.zeroth + fderiv ℝ f x (vertScale d c.drift) +
        ∑ i : Fin 3,
          let v := vertScale d (c.dir i)
          fderiv ℝ (fderiv ℝ f) x v v + c.cross i (fderiv ℝ f x v) := by
  rw [← one_smul ℝ (r • c.zeroth + _)]
  rfl

theorem act_eq (c : Principal) (d : ℝ) (f : R3 → GS) (x : R3) :
    c.act d f x = c.reader (sample 1 d f x) := by
  rw [reader_sample, one_smul]
  rfl

/-! ### Spectral gauge estimate for reader changes -/

open Spec

variable {D : Type} {g : Gauge D} {c e : D → Principal} {A B δ : ℝ}

private theorem lift_bounds (h : g.Bounds c A) (r : ℝ) :
    g.Bounds (fun x => (r, c x)) (‖r‖ + A) :=
  (g.const r).prod h

private theorem bilinear_sub_bounds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : D → E}
    (ha : g.Bounds a A) (hb : g.Bounds b B)
    (hab : g.Bounds (fun x => a x - b x) δ) (L : E →L[ℝ] E →L[ℝ] F) :
    g.Bounds (fun x => L (a x) (a x) - L (b x) (b x)) (g.loss * ‖L‖ * (A + B) * δ) := by
  have h := (ha.bilin hab L).add (hab.bilin hb L)
  rw [mul_add, add_mul, mul_right_comm (g.loss * ‖L‖) B]
  exact h.congr fun _ => by simp

def readerCost : ℝ := nnnorm reader₂

lemma readerCost_nonneg : 0 ≤ readerCost := NNReal.coe_nonneg _

theorem reader_sub_bounds (hc : g.Bounds c A) (he : g.Bounds e B)
    (hd : g.Bounds (fun x => c x - e x) δ) :
    g.Bounds (fun x => (c x).reader - (e x).reader)
      (g.loss * readerCost * ((1 + A) + (1 + B)) * δ) := by
  have hu := lift_bounds hc 1
  have hv := lift_bounds he 1
  rw [norm_one] at hu hv
  refine bilinear_sub_bounds hu hv ?_ reader₂
  have hw := lift_bounds hd (1 - 1)
  rw [show ‖(1 : ℝ) - 1‖ = 0 by simp, zero_add] at hw
  exact hw

/-! ### Sample changes; bounds from jets -/

variable {f : R3 → GS} {x : R3}

lemma sample_secant {g : R3 → GS} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (s r d : ℝ) :
    sample 0 d (fun y => s • (f y - g y)) x =
      s • (sample r d f x - sample r d g x) := by
  have df := hf.differentiableAt (by decide)
  have dg := hg.differentiableAt (by decide)
  refine Prod.ext ?_ (Prod.ext (ContinuousLinearMap.ext fun a => ?_)
    (ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_))
  · change 0 = s • (r - r)
    rw [sub_self, smul_zero]
  · change fderiv ℝ _ _ _ = _
    rw [fderiv_fun_const_smul (df.fun_sub dg), fderiv_fun_sub df dg]
    rfl
  · have H := DFunLike.congr_fun
      (iteratedFDeriv_const_smul_apply' (i := 2) (a := s) (hf.sub hg))
      ![vertScale d a, vertScale d b]
    rw [fun_iteratedFDeriv_sub_apply hf hg, smul_apply, sub_apply, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at H
    exact H

theorem sample_norm (r : ℝ) (hf : ContDiffAt ℝ 2 f x)
    {d : ℝ} (hj : JetBoundAt 2 1 1 (fun y => f (x + vertScale d y)) 0 A) :
    ‖sample r d f x‖ ≤ max |r| (A * 2) := by
  have h {i : ℕ} (hi : i ≤ 2) (v : Fin i → R3) :
      ‖iteratedFDeriv ℝ i f x (fun j => vertScale d (v j))‖ ≤
        A * i.factorial * ∏ j, ‖v j‖ := by
    have h := ((iteratedFDeriv ℝ i (fun y => f (x + vertScale d y)) 0).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hj.iter_unit hi) (by positivity))
    have hc : ContDiffAt ℝ i (fun y => f (x + y)) (vertScale d 0) :=
      ((show ContDiffAt ℝ 2 f (x + vertScale d 0) from by simpa).of_le
         (by exact_mod_cast hi)).comp _ (contDiffAt_const.add contDiffAt_id)
    rw [iter_precomp _ hc, iteratedFDeriv_comp_add_left, map_zero, add_zero] at h
    exact h
  have hn := hj.nonneg
  let s := sample r d f x
  suffices max |r| (max ‖s.2.1‖ ‖s.2.2‖) ≤ max |r| (A * 2) from this
  refine max_le_max le_rfl (max_le
    (s.2.1.opNorm_le_bound (by positivity) (fun a => ?_))
    (s.2.2.opNorm_le_bound₂ (by positivity) (fun a b => ?_)))
  · have h := h (i := 1) (by decide) ![a]
    rw [iteratedFDeriv_one_apply] at h
    apply h.trans
    simp
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn (by norm_num)) (norm_nonneg _)
  · have h := h (i := 2) le_rfl ![a, b]
    rw [iteratedFDeriv_two_apply] at h
    apply h.trans
    simp [Nat.factorial, Fin.prod_univ_two, ← mul_assoc]

end Principal

/-! ## Problem data and hypotheses -/

open Set Spec Graph
open scoped ContDiff Principal.Fast

/-- Geometric window with graph operator. Evolve two states by the equations
given by `rhs` (one for each face `b`); track also their magnified (by `s`) difference. -/
structure GraphOp extends Window where
  vis : Bool
  t₀ : ℝ
  t₁ : ℝ
  C : ℝ → Bool → (R3 → GS) → R3 → Principal
  s : ℝ

namespace GraphOp

variable (p : GraphOp)

def rhs (t : ℝ) (b : Bool) (f : R3 → GS) (x : R3) : GS :=
  (p.C t b f x).act (p.σ p.vis t) f x - p.damp t (f x)

def I := Icc p.t₀ p.t₁
def win (r : ℝ) := box p.w p.B r

abbrev States := ℝ → Bool → R3 → GS

abbrev vl (p : GraphOp) := p.vert p.vis
abbrev sig (p : GraphOp) := p.σ p.vis
abbrev lead (p : GraphOp) := p.leading p.vis
abbrev Q (p : GraphOp) := p.leadingQ p.vis

abbrev test (p : GraphOp) (w : Weight) (q : ℕ) (t a : ℝ) : Gauge Twice :=
  ((Vert w (p.vl t) q).pair p.s).pair a

/-- The part beyond the leading diffusion is tiny. The fields may be
independent on two outer faces and their paired-distance is tested
after amplification by `a`. -/
def Small (w : Weight) (q : ℕ) (M : ℝ) : Prop :=
  ∀ t ∈ p.I, ∀ a : ℝ,
    let g := p.test w q t a
    ∀ f : Twice → GS,
      (∀ i j, Continuous (fun x => f (i, j, x))) → g.Bounds f (M ^ 2) →
      g.Bounds (fun (i, j, x) =>
        p.C t j (fun y => f (i, j, y)) x - p.leading p.vis t x) ((M ^ 10)⁻¹)

/-- Common geometric, scaling and locality assumptions.
`E` dictates the desired exponential accuracy. `K` covers inexpensive
parameters; we require `M` larger than a sufficient fixed power of `K`. -/
structure Prep (G K M E : ℝ) : Prop extends WinBounds p.toWindow p.I G M where
  time : p.t₀ ≤ p.t₁
  G_le : G ≤ K
  E_le : E ≤ K
  E_min : 10 ≤ E
  gap : K ^ 512 ≤ M
  reader : Principal.readerCost ≤ M
  V_exp : p.V ≤ Real.exp (E / 1000)
  small_trivial : p.Small Weight.trivial 0 M
  locality : ∀ t ∈ p.I, ∀ b x, ∀ f g : R3 → GS,
    EqOn f g (box x p.B ((E ^ 10)⁻¹)) → p.C t b f x = p.C t b g x
  euler : ∀ t ∈ p.I, EulerScales p.toFrame p.vis t M

/-- Further assumptions for spectral propagation. -/
structure Good (G K M : ℝ) (w : Weight) (q : ℕ) : Prop extends p.Prep G K M w.cap where
  size : w.size ≤ K
  small : p.Small w q M
  cont : ∀ f : ℝ → R3 → GS,
    ContinuousOn (Function.uncurry f) (p.I ×ˢ univ) →
    (∀ t ∈ p.I, ∀ x, ‖f t x‖ ≤ M ^ 2) →
    ∀ t ∈ Ico p.t₀ p.t₁, ∀ b x, ContinuousWithinAt (fun t => p.C t b (f t) x) (Ici t) t

/-- Solutions, allowing value errors in the equations, on a spatial sub-box. -/
structure Actual (u : States) (r M err : ℝ) : Prop where
  smooth (b : Bool) : SpatialContDiffOn 2 (fun t => u t b) (p.I ×ˢ p.win r)
  bound : ∀ t ∈ p.I, ∀ b, ∀ x ∈ p.win r, ‖u t b x‖ ≤ M
  deriv : ∀ t ∈ Ico p.t₀ p.t₁, ∀ b, ∀ x ∈ p.win r, ∃ e : GS,
    ‖e‖ ≤ err ∧ HasDerivWithinAt (u · b x) (p.rhs t b (u t b) x + e) (Ici t) t

/-- Global and spectrally bounded. -/
structure Spectral (w : Weight) (q : ℕ) (v : States) (A : ℝ) : Prop where
  smooth (b : Bool) : SpatialContDiffOn ∞ (fun t => v t b) (p.I ×ˢ univ)
  low : ∀ t ∈ p.I, ∀ b, Low w (v t b)
  bounds : ∀ t ∈ p.I,
    ((Vert w (p.vert p.vis t) q).pair p.s).Bounds (Function.uncurry (v t)) A

/-- A pair for comparison. In addition to the supremum bound we assume
jet bounds and equation defects also on the difference. -/
structure Pair (u : States) (r M δ η : ℝ) : Prop where
  smooth (b : Bool) : SpatialContDiffOn 2 (fun t => u t b) (p.I ×ˢ p.win r)
  sig_pos : ∀ t ∈ p.I, 0 < p.sig t
  jet : ∀ t ∈ p.I, DJets 4 (p.sig t) p.s (u t) (p.win r) M
  deriv : ∀ t ∈ Ico p.t₀ p.t₁, ∀ x ∈ p.win r, ∃ e : Bool → GS, Both p.s e δ η ∧
    ∀ b, HasDerivWithinAt (u · b x) (p.rhs t b (u t b) x + e b) (Ici t) t

end GraphOp

namespace GraphOp

/-! ## Scaling facts and local geometry -/

variable {p : GraphOp} {G K M E : ℝ}

namespace Prep
variable (h : p.Prep G K M E) {t : ℝ}
include h

lemma K10 : 10 ≤ K := h.E_min.trans h.E_le

lemma cheap : 10 ≤ K ∧ K ^ 512 ≤ M := ⟨h.K10, h.gap⟩

lemma cheapG : 10 ≤ K ∧ K ^ 512 ≤ M ∧ 1 ≤ G ∧ G ≤ K :=
  ⟨h.K10, h.gap, h.one, h.G_le⟩

lemma left : p.t₀ ∈ p.I := left_mem_Icc.mpr h.time

lemma right : p.t₁ ∈ p.I := right_mem_Icc.mpr h.time

lemma cheapE : 10 ≤ E ∧ E ≤ K ∧ K ^ 512 ≤ M ∧ M ≤ Real.exp (E / 1000) :=
  ⟨h.E_min, h.E_le, h.gap, (h.scales _ h.left).M_le.trans h.V_exp⟩

lemma M_pos : 0 < M := (h.scales _ h.left).M_pos

lemma K_pos : 0 < K := (by pay [h.K10])

lemma B_pos : 0 < p.B := by pay [(h.scales _ h.left).R_pos, h.B_large _ h.left]

lemma vl_pos (ht : t ∈ p.I) : 0 < p.vl t := (h.scales _ ht).vert_pos p.vis

lemma sig_mem (ht : t ∈ p.I) : 0 ≤ p.sig t ∧ p.sig t ≤ p.vl t := by
  unfold sig vl Frame.σ Frame.vert
  split
  · exact ⟨(h.scales _ ht).d_pos.le, le_rfl⟩
  · exact ⟨le_rfl, inv_nonneg.mpr (h.scales _ ht).V_pos.le⟩

lemma vl_cube (ht : t ∈ p.I) : M ^ 100 * p.vl t ≤ (p.R t ^ 3)⁻¹ :=
  (h.scales _ ht).vert_cube (h.euler _ ht)

lemma vl_B (ht : t ∈ p.I) : M ^ 100 * p.vl t ≤ p.B :=
  (h.vl_cube ht).trans (h.B_large _ ht)

end Prep

/-- Retract for extending continuous data on a local box. -/
lemma retract_box (x : R3) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ P : R3 → R3, Continuous P ∧ (∀ y, P y ∈ box x B r) ∧ ∀ y ∈ box x B r, P y = y := by
  let d (y : R3) := max r ‖vertScale B⁻¹ (y - x)‖
  have cd : Continuous d := by unfold d; fun_prop
  have hd (y) : 0 < d y := hr.trans_le (le_max_left _ _)
  refine ⟨fun y => x + (r / d y) • (y - x), ?_, fun y => ?_, fun y hy => ?_⟩
  · exact continuous_const.add ((continuous_const.div cd (fun y => (hd y).ne')).smul
      (continuous_id.sub continuous_const))
  · rw [mem_box, add_sub_cancel_left, map_smul]
    unfold d
    pay [hr]
  · dsimp only
    rw [show d y = r from max_eq_left hy, div_self hr.ne', one_smul, add_sub_cancel]

end GraphOp

/-! ## Helpers -/

namespace Spec

variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s A d : ℝ}

lemma Gauge.Bounds.both {g : Gauge D} {f : Bool × D → E}
    (h : (g.pair s).Bounds f A) (x : D) : Both s (fun i => f (i, x)) A A :=
  ⟨fun i => (h.face i).norm_le x, h.delta.norm_le x⟩

lemma trivial_pair {f : Bool × R3 → E} (h : ∀ x, Both s (fun i => f (i, x)) A A) :
    ((Vert Weight.trivial d 0).pair s).Bounds f A :=
  Gauge.pair_iff.mpr ⟨fun i => vert_trivial.mpr fun x => (h x).1 i,
    vert_trivial.mpr fun x => (h x).2⟩

end Spec

namespace DJets
open Principal

variable {S : Set R3} {x : R3} {d s A : ℝ}

lemma state {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k} {f : Bool → R3 → E}
    (hf : DJets k d s f S A) (hx : x ∈ S) : Both s (fun i => f i x) A A :=
  ⟨fun i => (hf.1 i x hx).norm_le, (hf.2 x hx).norm_le⟩

lemma samples {f : Bool → R3 → GS} (hf : DJets 4 d s f S A)
    (hd : 0 < d) (hA : 2 ≤ A) (hx : x ∈ S) :
    Both s (fun i => sample 1 d (f i) x) (A * 2) (A * 2) := by
  have hj := (hf.2 x hx).order (j := 2) (by decide)
  refine ⟨fun i => (sample_norm _ (hf.smooth hd i hx)
    ((hf.1 i x hx).order (by decide))).trans (max_le (by rw [abs_one]; linarith) le_rfl), ?_⟩
  rw [← sample_secant (hf.smooth hd true hx) (hf.smooth hd false hx)]
  exact (sample_norm _ (hj.smooth hd.ne') hj).trans (max_le (by rw [abs_zero]; linarith) le_rfl)

end DJets

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
