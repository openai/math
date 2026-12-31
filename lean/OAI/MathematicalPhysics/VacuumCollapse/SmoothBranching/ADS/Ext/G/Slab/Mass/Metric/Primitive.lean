module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric.Metric

/-!
# Energy primitive for pure gauges

Part of the AF positivity proof (reflecting exterior).

The metric energy of a pure gauge is a divergence; more generally, if
a conformal variation is added, the energy changes by its energy alone
up to divergence. We need the precise divergence here, to match a flux
on the boundary of the artificial fill.

This file proves the identity for either flat metric in the Kelvin
argument (`primitive`). Applied to the pair of gauges—we call their
energy difference the blank sheet—the conformal energies cancel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped TensorRing.Gen

/-! ## Standard strain identities -/

section
variable (Y : X3 → X3)

def d := dvg (T₀ Y)

def w (x : X3) : X3 :=
  D (s₀ Y) x - (2:ℝ)⁻¹ • d Y x

/-- Gradient-piece contraction. -/
def nail (x : X3) : X3 :=
  fun i => mdot (D (T₀ Y) x i) (T₀ Y x)

/-- Part of the pure-gauge current calculated using
Saint-Venant compatibility. -/
def peel (x : X3) : X3 :=
  (2:ℝ)⁻¹ • nail Y x +
    (T₀ Y x).mulVec ((2:ℝ)⁻¹ • D (s₀ Y) x - d Y x)

theorem T_sym (x : X3) (i j) : T₀ Y x i j = T₀ Y x j i := (tf_symm _).apply ..

theorem T_trace (x : X3) : ∑ i, T₀ Y x i i = 0 := tf_trace _

variable {Y} {U} (k : Test U Y)
include k

theorem d_stencil : Stencil U (d Y) true
    (fun x i j => ∑ l, D (D (T₀ Y)) x i l l j) := by
  unfold d dvg
  stencil [(stencil_T₀ k).test]

theorem test_d : Test U (d Y) := (d_stencil k).test

theorem test_w : Test U (w Y) := by
  unfold w; stencil [test_d k, (stencil_s₀ k).test]

theorem test_nail : Test U (nail Y) := by
  unfold nail mdot; stencil [(stencil_T₀ k).test]

theorem test_peel : Test U (peel Y) := by
  unfold peel Matrix.mulVec dotProduct
  stencil [(stencil_T₀ k).test, test_d k, (stencil_s₀ k).test, test_nail k]

end

section
variable {Y : X3 → X3} (k : Test Set.univ Y)
include k

theorem DT_sym (x : X3) (l i j) :
    D (T₀ Y) x l i j = D (T₀ Y) x l j i := by
  rw [(stencil_T₀ k).eval trivial]
  exact (tf_symm _).apply ..

theorem DT_trace (x : X3) (l) : ∑ i, D (T₀ Y) x l i i = 0 := by
  rw [(stencil_T₀ k).eval trivial]
  exact tf_trace _

private theorem second_T (x : X3) :
    D (D (T₀ Y)) x = fun i j => tf (shear (D (D (D Y)) x i j)) := by
  rw [show D (T₀ Y) = _ from funext fun z => (stencil_T₀ k).eval (Set.mem_univ z)]
  have g : Stencil Set.univ (fun x j => tf (shear (D (D Y) x j))) true
      (fun x i j => tf (shear (D (D (D Y)) x i j))) := by
    m_simp [tf, shear]
    apply change_grad
    · stencil [k]
    intros; simp only [zero_mul, zero_add]
  exact g.eval trivial

private theorem second_s (x : X3) :
    D (D (s₀ Y)) x = fun i j => tr (shear (D (D (D Y)) x i j)) := by
  rw [show D (s₀ Y) = _ from funext fun z => (stencil_s₀ k).eval (Set.mem_univ z)]
  have g : Stencil Set.univ (fun x j => tr (shear (D (D Y) x j))) true
      (fun x i j => tr (shear (D (D (D Y)) x i j))) := by
    m_simp [tr, shear]
    stencil [k]
  exact g.eval trivial

theorem compat (x : X3) (i j) :
    ∑ l, D (D (T₀ Y)) x l l i j =
      D (d Y) x i j + D (d Y) x j i -
      D (D (s₀ Y)) x i j - (1 : M3) i j * lap (s₀ Y) x := by
  unfold lap
  rw [(d_stencil k).eval trivial, second_T k, second_s k]
  m_simp [tf, tr, shear]
  tensor_ring! [fun l m p q => congrFun (D_last k.fine x l m p) q,
    fun l m p q => congrFun (congrFun (D_comm (x:=x) k.der.smooth.contDiffAt l m) p) q]

theorem div_w (x : X3) : div3 (w Y) x = 0 := by
  apply usingStencil Set.univ (w Y)
  · unfold w; stencil [(stencil_s₀ k).test, d_stencil k]
  intro s
  rw [div3, s.eval trivial, second_T k, second_s k]
  m_simp [tf, tr, shear]
  tensor_ring! [fun l m p q => congrFun (D_last k.fine x l m p) q,
    fun l m p q => congrFun (congrFun (D_comm (x:=x) k.der.smooth.contDiffAt l m) p) q]

omit k in
theorem DT_contract (x : X3) (j) :
    ∑ i, D (T₀ Y) x i i j = d Y x j := rfl

theorem div_peel (x : X3) :
    div3 (peel Y) x = tt (D (T₀ Y) x) / 2 - vv (d Y x) +
      (d Y x ⬝ᵥ D (s₀ Y) x) / 2 := by
  apply usingStencil Set.univ (peel Y)
  · unfold peel nail mdot Matrix.mulVec dotProduct
    stencil [(stencil_s₀ k).test, (stencil_T₀ k).test, test_d k]
  intro s
  rw [div3, s.eval trivial]
  have c := compat k x
  m_simp [] at c
  m_simp [tt, td, vv]
  tensor_ring! [c, T_trace Y x, T_sym Y x, DT_contract (Y:=Y) x]

end

/-! ## Kelvin pieces

If `b` is the log derivative of the flat conformal factor, we
need some identities involving `b`. The input here is just a
pointwise equation for `Db`.
-/

section
variable (b Y : X3 → X3)

def C (x : X3) : X3 :=
  (4:ℝ) • ((s₀ Y x + drift b Y x / 2) • b x -
    vv (b x) • Y x - fun j => ∑ i, b x i * D Y x i j)

/-- Wave on a pure gauge, written without derivatives of b. -/
def wind (x : X3) : X3 :=
  w Y x + C b Y x + image b (T₀ Y) x

def flatAt (x : X3) : Prop :=
  D b x = fun i j => 2 * b x i * b x j - (1 : M3) i j * vv (b x)

variable {Y b} {U}

theorem test_C (g : Fine U b) (k : Test U Y) : Test U (C b Y) := by
  unfold C vv dotProduct
  stencil [g, k, stencil_s₀ k, test_drift g k]

theorem test_wind (g : Fine U b) (k : Test U Y) : Test U (wind b Y) := by
  unfold wind; stencil [test_w k, test_C g k, test_image g (stencil_T₀ k).test]

variable (g : Fine Set.univ b) (k : Test Set.univ Y) {x : X3} (flat : flatAt b x)
include g k flat

theorem rise :
    D (drift b Y) x = C b Y x + (4:ℝ) • image b (T₀ Y) x := by
  rw [D_drift g k.fine (Set.mem_univ x), flat]
  ext i
  m_simp [C, image, T₀, s₀, shear, tf, tr, drift, vv]
  tensor_ring!

theorem DC :
    D (C b Y) x = fun i j =>
      2 * b x i * C b Y x j +
      4 * b x j * (D (s₀ Y) x i + C b Y x i / 2 + 2 * image b (T₀ Y) x i) -
      4 * (1 : M3) i j * vv (b x) * (s₀ Y x + drift b Y x / 2) -
      4 * ∑ l, b x l * D (D Y) x i l j := by
  apply usingStencil Set.univ (C b Y)
  · unfold C vv dotProduct
    stencil [g, k, (stencil_s₀ k).test, test_drift g k]
  intro s
  rw [s.eval trivial, flat, rise g k flat]
  ext i j
  m_simp [C, vv]
  tensor_ring!

omit g k flat in
private theorem bC (b Y : X3 → X3) (x : X3) :
    (b x ⬝ᵥ C b Y x) =
      2 * vv (b x) * (s₀ Y x + drift b Y x / 2) -
      2 * (b x ⬝ᵥ image b (T₀ Y) x) := by
  m_simp [C, image, T₀, s₀, shear, tf, tr, drift, vv]
  tensor_ring!

theorem div_wind :
    div3 (wind b Y) x = -(2 * (b x ⬝ᵥ wind b Y x)) := by
  apply usingStencil Set.univ (wind b Y)
  · unfold wind image Matrix.mulVec dotProduct
    stencil [g, test_w k, test_C g k, (stencil_T₀ k).test]
  intro s
  rw [div3, s.eval trivial, DC g k flat, flat, curv_Y k]
  have dw := div_w k x
  unfold div3 at dw
  have eq := bC b Y x
  m_simp [image] at eq
  -- unfold only `w Y x` but not `D (w Y)`.
  m_simp [invert, wind, image, w, ↓reduceIte]
  tensor_ring! [dw, eq, DT_trace k x, T_trace Y x, T_sym Y x,
    DT_sym k x, DT_contract (Y:=Y) x]

private theorem stress :
    (∑ i, ∑ j, T₀ Y x i j * D (C b Y) x i j) =
      4 * (image b (T₀ Y) x ⬝ᵥ C b Y x) +
      4 * (image b (T₀ Y) x ⬝ᵥ D (s₀ Y) x) +
      8 * vv (image b (T₀ Y) x) - 2 * (b x ⬝ᵥ nail Y x) := by
  rw [DC g k flat, curv_Y k]
  m_simp [invert, image, vv, nail]
  tensor_ring! [T_trace Y x, T_sym Y x, DT_sym k x]

end

/-! ## Primitive -/

def layer (b Y : X3 → X3) (x : X3) : X3 :=
  peel Y x + (2:ℝ)⁻¹ • (T₀ Y x).mulVec (C b Y x)

/-- The flux for a pure gauge plus a conformal variation `r`. -/
def parcel (f : X3 → ℝ) (b Y : X3 → X3) (r : X3 → ℝ) (x : X3) : X3 :=
  f x ^ 2 • (layer b Y x -
    (s₀ Y x + drift b Y x + 2 * r x) • wind b Y x + r x ^ 2 • b x)

/-- Corresponding third-trace. -/
def veil (b Y : X3 → X3) (r : X3 → ℝ) (x : X3) : ℝ :=
  s₀ Y x + drift b Y x + r x

section
variable {U} {Y b : X3 → X3} {f r : X3 → ℝ}

theorem test_layer (g : Fine U b) (k : Test U Y) : Test U (layer b Y) := by
  unfold layer Matrix.mulVec dotProduct; stencil [test_peel k, (stencil_T₀ k).test, test_C g k]

theorem test_parcel (h : Fine U f) (g : Fine U b) (k : Test U Y) (l : Test U r) :
    Test U (parcel f b Y r) := by
  unfold parcel
  stencil [h, g, l, test_layer g k, stencil_s₀ k, test_drift g k, test_wind g k]

variable (g : Fine Set.univ b) (k : Test Set.univ Y) {x : X3} (flat : flatAt b x)
include g k flat

private theorem div_layer :
    div3 (layer b Y) x =
      tt (D (T₀ Y) x) / 2 + vv (image b (T₀ Y) x) -
      3 * vv (d Y x) / 4 - (d Y x ⬝ᵥ image b (T₀ Y) x) +
      (((2:ℝ)⁻¹ • d Y x + (3:ℝ) • image b (T₀ Y) x) ⬝ᵥ wind b Y x) -
      2 * (b x ⬝ᵥ layer b Y x) := by
  apply usingStencil Set.univ (layer b Y)
  · unfold layer Matrix.mulVec dotProduct
    stencil [test_peel k, (stencil_T₀ k).test, test_C g k]
  intro s
  rw [div3, s.eval trivial]
  have p := div_peel k x
  have t := stress g k flat
  m_simp [vv, div3, image] at p t
  m_simp [layer, peel, vv, image, wind, w]
  tensor_ring! [p, t, T_sym Y x, DT_contract (Y:=Y) x]

variable (l : Test Set.univ r)
include l

private theorem Dveil :
    D (veil b Y r) x = wind b Y x + (2:ℝ)⁻¹ • d Y x +
      (3:ℝ) • image b (T₀ Y) x + D r x := by
  apply usingStencil Set.univ (veil b Y r)
  · unfold veil; stencil [(stencil_s₀ k).test, test_drift g k, l]
  intro s
  rw [s.eval trivial, rise g k flat]
  ext
  m_simp [wind, w]
  ring

private theorem wave_veil :
    wave b (T₀ Y) (veil b Y r) x = wind b Y x + D r x := by
  rw [wave, Dveil g k flat l]
  unfold d
  abel

/-- Pointwise pure gauge energy identity (including a conformal variation). -/
theorem primitive (h : Fine Set.univ f) (log : D f x = f x • b x) :
    div3 (parcel f b Y r) x = energy f b (T₀ Y) (veil b Y r) x +
      vv (D (fun z => f z * r z) x) := by
  let F := fun z =>
    f z ^ 2 • (layer b Y z - (veil b Y r z + r z) • wind b Y z + r z ^ 2 • b z)
  have e : parcel f b Y r = F := by
    ext
    unfold parcel F veil
    rw [two_mul, ←add_assoc]
  have v : Test Set.univ (veil b Y r) := by
    unfold veil; stencil [(stencil_s₀ k).test, test_drift g k, l]
  apply usingStencil Set.univ F
  · unfold F; stencil [h, g, l, v, test_wind g k, test_layer g k]
  intro s
  rw [e, div3, s.eval trivial, Dveil g k flat l,
    energy, wave_veil g k flat l, ((Stencil.of_fine h).mul (.of_test l)).eval trivial,
    log, flat]
  have p := div_wind g k flat
  have q := div_layer g k flat
  m_simp [div3, vv, d] at p q
  m_simp [vv, d, ↓reduceIte]
  tensor_ring! [p, q]

end

theorem primitive_supported {U} {f r : X3 → ℝ} {b Y : X3 → X3}
    (h : Fine Set.univ f) (g : Fine Set.univ b) (k : Test U Y) (l : Test U r)
    (flat : ∀ x ∈ U, flatAt b x) (log : ∀ x ∈ U, D f x = f x • b x) (x) :
    div3 (parcel f b Y r) x = energy f b (T₀ Y) (veil b Y r) x +
      vv (D (fun z => f z * r z) x) := by
  have u := Set.subset_univ U
  by_cases hx : x ∈ U
  · exact primitive g (k.mono u) (flat x hx) (l.mono u) h (log x hx)
  have v : Test U (veil b Y r) := by
    unfold veil; stencil [(stencil_s₀ k).test, test_drift (g.mono u) k, l]
  have m : Test U (fun z => f z * r z) := by stencil [h.mono u, l]
  rw [(test_div (test_parcel (h.mono u) (g.mono u) k l)).eq_zero hx,
    (test_energy (h.mono u) (g.mono u) (stencil_T₀ k).test v).eq_zero hx,
    m.der.eq_zero hx]
  simp [vv]

/-! ## Primitive of a blank sheet -/

def paper₁ (Y : X3 → X3) := parcel 1 0 Y (-switchOn (s₀ Y))
def paper₂ (Y : X3 → X3) := parcel μ β (switchOn Y) (boost (s₀ Y))

def paper (Y : X3 → X3) := paper₁ Y - paper₂ Y

theorem flat_zero (x : X3) : flatAt 0 x := by
  unfold flatAt
  rw [D_zero]; ext; simp [vv]

theorem flat_β {x} (hx : x ∈ shell) : flatAt β x := by
  unfold flatAt
  rw [β_stencil.eval hx, show vv (β x) = ρ x ^ 2 from β_sq hx]
  ext
  ring

theorem div_sub {F G : X3 → X3} (h : Test Set.univ F) (g : Test Set.univ G) (x) :
    div3 (F-G) x = div3 F x - div3 G x := by
  unfold div3
  rw [(line_D _).sub h g]
  simp [Finset.sum_sub_distrib]

section
variable {Y : X3 → X3} (k : Test Set.univ Y)
include k

theorem test_paper₁ : Test Set.univ (paper₁ Y) :=
  test_parcel (.of contDiff_const) (.of contDiff_const) k
    (switch_stencil (stencil_s₀ k).test).test.neg

theorem test_paper₂ : Test Set.univ (paper₂ Y) :=
  test_parcel (.of smooth_μ) (.of smooth_β) (switch_stencil k).test
    ((test_boost (stencil_s₀ k).test).mono (Set.subset_univ _))

theorem test_paper : Test Set.univ (paper Y) := (test_paper₁ k).sub' (test_paper₂ k)

theorem div_paper (x : X3) : div3 (paper Y) x = blank Y x := by
  have t := (stencil_s₀ k).test
  have log : D 1 x = (1 : X3 → ℝ) x • (0 : X3 → X3) x := by
    simp; exact (Stencil.const _ (1:ℝ)).eval (Set.mem_univ x)
  have z : Fine Set.univ (0 : X3 → X3) := .of contDiff_const
  rw [paper, div_sub (test_paper₁ k) (test_paper₂ k), paper₁, paper₂,
    primitive (f:=1) z k (flat_zero _) (switch_stencil t).test.neg (.of contDiff_const) log,
    primitive_supported (.of smooth_μ) (.of smooth_β) (switch_test k)
      (test_boost t) (fun _ => flat_β) (fun _ hx => μ_stencil.eval hx)]
  have c : (fun z => μ z * boost (s₀ Y) z) = switchOn (s₀ Y) := by
    ext z; exact mul_inv_cancel_left₀ (μ_pos z).ne' _
  have e : veil 0 Y (-switchOn (s₀ Y)) = front (s₀ Y) := by
    ext; simp [veil, drift_zero, front]; rfl
  have r : rear Y (s₀ Y) = veil β (switchOn Y) (boost (s₀ Y)) := by ext; simp [rear, veil]
  have u : rearT Y (T₀ Y) = T₀ (switchOn Y) := by funext; simp [rearT]
  rw [blank, sheet, e, r, u, c,
    show (fun z => (1 : X3 → ℝ) z * (-switchOn (s₀ Y)) z) = -switchOn (s₀ Y)
      from funext fun _ => one_mul _,
    (line_D _).neg Test.zero (switch_stencil t).test]
  simp [vv]

end

/-! ## Interface calculation and the fill extension

The blank sheet is now a divergence, so we can replace its current
by anything with matching normal flux. We'll use an explicit
polynomial-coefficient extension in the fill.

For the remaining fill argument we switch to unit-ball coordinates:
the new gauge vector is Y(edge * x) / edge. Surface coefficient
`Q` is unchanged (μ at interface).
-/

namespace UnitBall
open scoped Ultra.Grow

def b (x : X3) : ℝ := 1 - vv x

def α := 2 * Q - Q^2
def κ := 4 / 5 - Q^2
def γ : ℝ := 17 / 10
def K : ℝ := 57 / 20

section
variable (Y : X3 → X3)

def H (x : X3) : X3 := (T₀ Y x).mulVec x

def Z (x : X3) : X3 := G₀ Y x - H Y x

def ell (x : X3) : ℝ := (x ⬝ᵥ Y x) - vv x * s₀ Y x / 2

theorem ell_eq (x : X3) :
    ell Y x = (x ⬝ᵥ G₀ Y x) - (x ⬝ᵥ H Y x) / 2 := by
  m_simp [ell, G₀, H, vv, s₀, T₀, shear, tf, tr]
  tensor_ring!

theorem Z_eq (x : X3) :
    Z Y x = Y x - fun j => ∑ i, x i * D Y x i j := by
  ext
  m_simp [Z, G₀, H, T₀, s₀, shear, tf, tr]
  tensor_ring!

def P (x : X3) := 1 - Q^2 + κ * b x
def r (x : X3) := α * s₀ Y x - 4 * Q^2 * ell Y x
def m (x : X3) := s₀ Y x + r Y x + b x * (s₀ Y x - 3 * r Y x)
def v (x : X3) : X3 :=
  (-(α * s₀ Y x)) • x + (2 * Q^2) • Z Y x + (γ * b x / 2) • G₀ Y x

/-- Filled-in flux. The terms divisible by `b` here are purely for
bulk positivity and leave the interface match unchanged. -/
def bridge (x : X3) : X3 :=
  P x • peel Y x + m Y x • w Y x +
  s₀ Y x ^ 2 • x + (4 * r Y x) • G₀ Y x +
  (T₀ Y x).mulVec (v Y x)

theorem b_stencil :
    Stencil Set.univ b false (fun x i => -(2 * x i)) := by
  apply change_grad
  · unfold b vv dotProduct
    stencil []
  intro x _ i
  m_simp []
  tensor_ring!

theorem fine_P : Fine Set.univ P := by unfold P; stencil [b_stencil]

variable {Y} (k : Test Set.univ Y)
include k

theorem test_Z : Test Set.univ (Z Y) := by
  unfold Z H Matrix.mulVec dotProduct; stencil [stencil_T₀ k, test_G₀ k]

theorem ell_stencil : Stencil Set.univ (ell Y) true
    (fun x i => G₀ Y x i - vv x / 2 * D (s₀ Y) x i) := by
  apply change_grad
  · unfold ell vv dotProduct; stencil [k, (stencil_s₀ k).test]
  intro x _ i
  m_simp [vv, G₀]
  tensor_ring!

theorem r_stencil : Stencil Set.univ (r Y) true
    (fun x i => (α + 2 * Q^2 * vv x) * D (s₀ Y) x i - 4 * Q^2 * G₀ Y x i) := by
  apply change_grad
  · unfold r; stencil [(stencil_s₀ k).test, ell_stencil k]
  intro x _ i
  tensor_ring!

theorem m_stencil : Stencil Set.univ (m Y) true
    (fun x i => (1 + b x) * D (s₀ Y) x i + (1 - 3 * b x) * D (r Y) x i -
      2 * x i * (s₀ Y x - 3 * r Y x)) := by
  apply change_grad
  · unfold m; stencil [(stencil_s₀ k).test, (r_stencil k).test, b_stencil]
  intro x _ i
  tensor_ring!

theorem test_v : Test Set.univ (v Y) := by
  unfold v; stencil [stencil_s₀ k, test_Z k, b_stencil, test_G₀ k]

theorem test_bridge : Test Set.univ (bridge Y) := by
  unfold bridge Matrix.mulVec dotProduct
  stencil [fine_P, test_peel k, m_stencil k, test_w k, stencil_s₀ k,
    r_stencil k, test_G₀ k, stencil_T₀ k, test_v k]

end

private theorem scale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X3 → A} (k : Test Set.univ f) {c : ℝ} (hc : c ≠ 0) :
    Stencil Set.univ (fun z => f (c • z)) true (fun z => c • D f (c • z)) := by
  have s := (Stencil.const Set.univ c).smul (Stencil.coord _)
  have h : Fine Set.univ (fun z => f (c • z)) :=
    fun z hz => k.smooth.contDiffAt.comp z (s.fine z hz)
  refine ⟨h, fun z hz i => ?_, fun _ =>
    ⟨contDiff_iff_contDiffAt.mpr (fun z => h z trivial),
     k.cpt.comp_homeomorph (Homeomorph.smulOfNeZero c hc), Set.subset_univ _⟩⟩
  refine (pd_comp (k.diff _) (s.diff hz)).trans ?_
  rw [s.pd_eq hz, zero_smul, zero_add, map_smul]
  rfl

def resize (Y : X3 → X3) (z : X3) := edge⁻¹ • Y (edge • z)

section
variable {Y : X3 → X3} (k : Test Set.univ Y)
include k

theorem resize_stencil :
    Stencil Set.univ (resize Y) true (fun z => D Y (edge • z)) := by
  apply change_grad ((Stencil.const _ _).smul (scale k edge_pos.ne'))
  intro z _ i
  rw [zero_smul, zero_add, Pi.smul_apply, inv_smul_smul₀ edge_pos.ne']

theorem T_resize : T₀ (resize Y) = fun z => T₀ Y (edge • z) := by
  funext z; rw [T₀, T₀, (resize_stencil k).eval trivial]

theorem s_resize : s₀ (resize Y) = fun z => s₀ Y (edge • z) := by
  funext z; rw [s₀, s₀, (resize_stencil k).eval trivial]

theorem G_resize : G₀ (resize Y) = resize (G₀ Y) := by
  ext z i
  rw [G₀, (resize_stencil k).eval trivial, s_resize k]
  m_simp [resize, G₀]
  tensor_ring! [mul_inv_cancel₀ edge_pos.ne']

theorem DG_resize (z) :
    D (G₀ (resize Y)) z = D (G₀ Y) (edge • z) := by
  rw [G_resize k, (resize_stencil (test_G₀ k)).eval trivial]

theorem DT_resize (z) : D (T₀ (resize Y)) z = edge • D (T₀ Y) (edge • z) := by
  rw [T_resize k, (scale (stencil_T₀ k).test edge_pos.ne').eval trivial]

theorem Ds_resize (z) : D (s₀ (resize Y)) z = edge • D (s₀ Y) (edge • z) := by
  rw [s_resize k, (scale (stencil_s₀ k).test edge_pos.ne').eval trivial]

theorem d_resize (z) : d (resize Y) z = edge • d Y (edge • z) := by
  ext
  m_simp [d, dvg, DT_resize k]
  tensor_ring!

theorem w_resize (z) : w (resize Y) z = edge • w Y (edge • z) := by
  ext
  m_simp [w, d_resize k, Ds_resize k]
  tensor_ring!

theorem peel_resize (z) : peel (resize Y) z = edge • peel Y (edge • z) := by
  ext
  m_simp [peel, nail, d_resize k, Ds_resize k, DT_resize k]
  rw [T_resize k]
  tensor_ring!

end

private theorem parcel_congr {x Y Y' r r'} {f : X3 → ℝ} {a : X3 → X3}
    (k : Y =ᶠ[𝓝 x] Y') (l : r x = r' x) :
    parcel f a Y r x = parcel f a Y' r' x := by
  have t : T₀ Y =ᶠ[𝓝 x] T₀ Y' :=
    k.eventually_nhds.mono fun z h => by rw [T₀, T₀, D_congr h]
  have s : s₀ Y =ᶠ[𝓝 x] s₀ Y' :=
    k.eventually_nhds.mono fun z h => by rw [s₀, s₀, D_congr h]
  unfold parcel layer peel nail wind w C drift image d dvg
  rw [D_congr k, D_congr t, D_congr s, t.self_of_nhds, s.self_of_nhds, k.self_of_nhds, l]

private theorem paper_far (Y : X3 → X3) {x} (hx : x ∈ far) :
    paper Y x = peel Y x + s₀ Y x • w Y x -
      parcel μ β Y (fun z => (μ z)⁻¹ * s₀ Y z) x := by
  rw [paper, Pi.sub_apply, paper₂]
  refine congrArg₂ (· - ·) ?_ (parcel_congr (switch_far _ hx) ?_)
  · have z : C 0 Y x = 0 := by simp [C, vv]; rfl
    rw [paper₁, parcel, Pi.neg_apply, (switch_far _ hx).self_of_nhds]
    ext
    m_simp [layer, wind, z, drift_zero, image_zero, Pi.one_apply]
    tensor_ring!
  · rw [boost, (switch_far _ hx).self_of_nhds]

/-- `C` in unit-ball variables on the interface. -/
private def chat (Y : X3 → X3) (z : X3) :=
  (4:ℝ) • (-Z Y z + (2 * ell Y z) • z)

private def face (Y : X3 → X3) (z : X3) : X3 :=
  (1 - Q^2) • peel Y z + (s₀ Y z + r Y z) • w Y z +
    s₀ Y z ^ 2 • z +
    r Y z • (chat Y z - H Y z) -
    (Q^2 / 2) • (T₀ Y z).mulVec (chat Y z)

section
variable {Y : X3 → X3} (k : Test Set.univ Y) {z : X3}
    (hx : rad (edge • z) = edge)
include hx

private theorem unit : ∑ i, z i * z i = 1 := by
  have h := rad_sq (edge • z)
  rw [hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ←mul_assoc, ←sq] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 edge_pos.ne') (h.symm.trans (mul_one _).symm)

private theorem beta_edge : β (edge • z) = -edge⁻¹ • z := by
  rw [β, n, ρ_edge hx, inv_smul_smul₀ edge_pos.ne']

include k

private theorem drift_edge :
    drift β Y (edge • z) = -(4 * ell (resize Y) z + 2 * s₀ (resize Y) z) := by
  rw [drift, beta_edge hx, ell, s_resize k]
  m_simp [resize, vv]
  tensor_ring! [unit hx]

private theorem C_edge :
    C β Y (edge • z) = edge⁻¹ • chat (resize Y) z := by
  ext
  rw [C, beta_edge hx, drift_edge k hx, s_resize k, chat, Z_eq,
    (resize_stencil k).eval trivial]
  m_simp [vv, resize]
  tensor_ring! [unit hx]

private theorem paper_face : edge • paper Y (edge • z) = face (resize Y) z := by
  rw [paper_far Y (outer_far hx.ge), parcel, face, w_resize k, peel_resize k]
  rw [μ_edge hx, drift_edge k hx, wind, layer, C_edge k hx, image, beta_edge hx]
  unfold r H α
  rw [s_resize k, T_resize k]
  have q : Q ≠ 0 := by linarith [Q_window.1]
  ext
  m_simp []
  tensor_ring! [mul_inv_cancel₀ edge_pos.ne', mul_inv_cancel₀ q]

omit k in
private theorem face_bridge :
    z ⬝ᵥ face Y z = z ⬝ᵥ bridge Y z := by
  have b0 : b z = 0 := sub_eq_zero.mpr (unit hx).symm
  rw [bridge, P, m, v, b0]
  m_simp [face, chat, Z, r, ell_eq, H]
  tensor_ring! [unit hx, T_sym Y z]

theorem match_flux :
    z ⬝ᵥ (edge • paper Y (edge • z)) = z ⬝ᵥ bridge (resize Y) z := by
  rw [paper_face k hx, face_bridge hx]

end

def pt (x : X3) : X3 := edge⁻¹ • x

theorem edge_pt (x) : edge • pt x = x := smul_inv_smul₀ edge_pos.ne' x

def back (Y : X3 → X3) (x : X3) :=
  edge⁻¹ • bridge (resize Y) (pt x)

/-- The density correction (flux replacement and bubble Poincaré). -/
def correction (Y : X3 → X3) (x : X3) : ℝ :=
  div3 (back Y - paper Y) x +
    edge⁻¹ ^ 4 * K * surplus (G₀ Y) x

section
variable {Y : X3 → X3} (k : Test Set.univ Y)
include k

private theorem back_stencil :
    Stencil Set.univ (back Y) true
      (fun x => (edge⁻¹ ^ 2) • D (bridge (resize Y)) (pt x)) := by
  apply change_grad ((Stencil.const _ _).smul
    (scale (test_bridge (resize_stencil k).test) (inv_ne_zero edge_pos.ne')))
  intro x _ i
  rw [zero_smul, zero_add, Pi.smul_apply, smul_smul, ←sq]
  rfl

private theorem cap_flux :
    Cap (fill.indicator (div3 (back Y - paper Y))) 0 := by
  have g := ((back_stencil k).test.sub' (test_paper k)).fine
  refine Cap.inner (div_fine g) (flux_nonpos g (fun x hx => ?_))
  have h := match_flux k (z := pt x) (by rw [edge_pt]; exact hx)
  rw [edge_pt, pt, smul_dotProduct, dotProduct_smul, inv_smul_smul₀ edge_pos.ne',
    smul_dotProduct] at h
  rw [Pi.sub_apply, dotProduct_sub, back, dotProduct_smul]
  exact sub_nonpos.mpr h.ge

end

theorem cap {a : Frame} (g : a.OK) :
    Cap (fill.indicator (correction a.Y)) 0 := by
  have s := cap_surplus (test_G₀ g.Y).fine g.mean_G
  have p := edge_pos
  have h := (cap_flux g.Y).plus (s.scale_zero (c := edge⁻¹ ^ 4 * K)
    (by unfold K; positivity))
  refine Eq.mp (congrArg (fun f => Cap f 0) ?_) h
  funext x
  by_cases hx : x ∈ fill
  · simp only [Set.indicator_of_mem hx]
    rfl
  · simp [Set.indicator_of_notMem hx]

/-- Total density in unit-ball variables. -/
def score (Y : X3 → X3) (x : X3) : ℝ :=
  div3 (bridge Y) x +
  2 / 5 * (3 * mm (T₀ Y x) + 2 * (x ⬝ᵥ nail Y x)) +
  K * (vv (G₀ Y x) - b x / 2 * mm (Matrix.of (D (G₀ Y) x)))

theorem score_resize {Y : X3 → X3} (k : Test Set.univ Y) {x} (hx : x ∈ fill) :
    blank Y x + hardy (T₀ Y) x + correction Y x =
      edge⁻¹ ^ 2 * score (resize Y) (pt x) := by
  rw [correction, div_sub (back_stencil k).test (test_paper k), div_paper k,
    hardy_in (stencil_T₀ k).test hx, div3, (back_stencil k).eval trivial]
  rw [score, DG_resize k, G_resize k]
  unfold nail
  rw [DT_resize k, T_resize k]
  simp only [resize, edge_pt]
  m_simp [pt, td, fan, mm, vv, b, surplus, bubble, div3]
  tensor_ring! [mul_inv_cancel₀ edge_pos.ne']

/-! ## Unit-ball criterion -/

def Meets (Y : Hy (X3 → X3)) (x : Hy X3) (t : Hy ℝ) : Prop :=
  (‖T₀ Y x‖ ≺₀ t) ∧ (‖D (T₀ Y) x‖ ≺₀ t) ∧
  (s₀ Y x ≺₀ t) ∧ (‖D (s₀ Y) x‖ ≺₀ t) ∧ (‖G₀ Y x‖ ≺₀ t)

structure Spot (Y : Hy (X3 → X3)) (x : Hy X3) (t : Hy ℝ) : Prop where
  test : Ev (Test Set.univ Y)
  unit : Ev (vv x ≤ 1)
  size :
    (‖T₀ Y x‖ ≲ t) ∧ (‖D (T₀ Y) x‖ ≲ t) ∧
    (s₀ Y x ≲ t) ∧ (‖D (s₀ Y) x‖ ≲ t) ∧ (‖G₀ Y x‖ ≲ t)
  div : ‖d Y x‖ ≺₀ t

private theorem pt_unit {x} (hx : x ∈ fill) : vv (pt x) ≤ 1 := by
  unfold vv pt
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp [edge_pos]
  exact sub_nonneg.mp (bubble_nonneg hx)

private theorem comparison {Y : Hy (X3 → X3)} (k : Ev (Test Set.univ Y)) (x : Hy X3) :
    (‖T₀ (resize Y) (pt x)‖ ≐ ‖T₀ Y x‖) ∧
    (‖D (T₀ (resize Y)) (pt x)‖ ≐ ‖D (T₀ Y) x‖) ∧
    (s₀ (resize Y) (pt x) ≐ s₀ Y x) ∧
    (‖D (s₀ (resize Y)) (pt x)‖ ≐ ‖D (s₀ Y) x‖) ∧
    (‖G₀ (resize Y) (pt x)‖ ≐ ‖G₀ Y x‖) ∧
    (‖d (resize Y) (pt x)‖ ≐ ‖d Y x‖) := by
  have u := k.mono fun h => congrFun (T_resize h) (pt x)
  have v := k.mono fun h => DT_resize h (pt x)
  have w := k.mono fun h => congrFun (s_resize h) (pt x)
  have z := k.mono fun h => Ds_resize h (pt x)
  have g : Ev (G₀ (resize Y) (pt x) = edge⁻¹ • G₀ Y x) := by
    filter_upwards [k] with i h
    rw [G_resize h, resize, edge_pt]
  have p := k.mono fun h => d_resize h (pt x)
  simp only [edge_pt] at u v w z p
  vgrow [u, v, w, z, g, p, edge_pos]

theorem criterion (run : ∀ {Y : Hy (X3 → X3)} {x : Hy X3} {t : Hy ℝ}, Spot Y x t →
    Yield t (score Y x) (Meets Y x t)) :
    Patch correction where
  cap := cap
  pay {a x t} m hx := by
    have k := m.ok.mono fun g => g.Y
    have c := comparison k x
    have f : Spot (resize a.Y) (pt x) t := by
      refine ⟨k.mono (fun h => (resize_stencil h).test), hx.mono pt_unit, ?_, ?_⟩
      · ugrow [c, m.pure_size, fill_bound hx, Frame.G_bound a.Y x, m.Y]
      · ugrow [c, (show ‖d a.Y x‖ ≺₀ t from m.div_pure hx)]
    have e := (k.and hx).mono fun g => score_resize g.1 g.2
    constructor
    · obtain ⟨w, p, q⟩ := (run f).lower
      refine ⟨edge⁻¹ ^ 2 * w, by ugrow [p], ?_⟩
      filter_upwards [e, q] with i h l
      rw [h]; exact mul_le_mul_of_nonneg_left l (sq_nonneg _)
    · intro h
      have y := (run f).rigid (by ugrow [e, h, edge_pos])
      unfold Meets at y
      unfold Frame.ShearOut
      ugrow [c, y]

end UnitBall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric
