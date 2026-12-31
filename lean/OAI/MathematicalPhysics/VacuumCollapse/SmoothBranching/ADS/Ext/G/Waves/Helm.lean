module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Deck

/-!
# Wave-gauge reduction: operators

Metric tensors here are **physical** and covariant, fields are those of the current
zoom. The algebra is useful because:

* The Einstein correction has to be in an algebraic slice.
* Wave gauge would instead make solving directly amenable to transport.
* The Bianchi identity's equation residual will be used to recover **all** of
  Einstein in applications; that residual should be constrained to one algebraic
  subspace per mode (the jump tensors).

We put exactly these conditions into one operator, `Aug`. Here is how to achieve
them while solving by waves. Write E for vacuum Einstein including Λ; div the
positive divergence, ℓX the deformation by covector X (Lie derivative by the
raised vector), C the divergence of trace reversal. Standard identities give

  E' = -½ rev (F - ℓ C),     div E' = B,    E' ℓ = H,    C ℓ = P.

F and P are waves with zeroth order terms; B, H first order. No assumption of
solving vacuum is needed.

Ignoring antisymmetric parts, we want to solve E'h + jump ξ = f, slice h = r.
Write w = h + ℓX, desiring Cw = 0. Then

  slice ℓX = slice w - r,    div (jump ξ) = div f - B h,
  Fw = -2 rev (f - jump ξ + HX).

Now the LHS operators are two first-order operators, to be inverted as
non-characteristic by choice of slice, and one wave operator. The troublesome
two derivatives on h are gone. Conversely, the displayed system gives PCw = 0
by divergence; so if this subsidiary wave forces Cw = 0 then h and ξ solve
the original system.

In our version operations are normalized on fast modes, with small parameter
μ; for instance we take μX in place of X. A second small parameter ρ handles
a second active phase in the mixed region. The resulting system gives
inversion also in families limiting to μ=0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc EE.Spot
open scoped Matrix

variable [Zoom]

/-- Pointwise trace reversal. -/
def rev (g h : M) : M := EE.rev g g⁻¹ h

/-- Skew part. -/
def anti (h : M) : M := h - sym h

/-! ## Normalization

For a first-order L its normalized version on amplitudes is
μ L + i symb(L)(θ), where θ is μ times the phase gradient and symb denotes
first-order coefficient contracted with a covector.
For a wave we normalize by μρ, and
also keep `d = μρ⟨phase gradient, phase gradient⟩`.
Even in parameter families in which the phase itself needn't extend, θ
and d will extend. The principal metric used for d here is the
**physical** inverse metric in the exterior problem.
-/

section

variable (g : X → M)

/-- Divergence error from linearized Bianchi. -/
def B (h : X → M) (x : X) : V := -varDivCov g h (einstein (-3) g) x

/-- Lie correction from E'(ℓX). -/
def H (v : X → V) : X → M :=
  lieCov (fun x => (g x)⁻¹ *ᵥ v x) (einstein (-3) g)

def sigB (θ : X → V) (h : X → M) (x : X) : V :=
  -EE.divCov (g x)⁻¹
    (EE.christ (g x)⁻¹ (fun i => θ x i • h x)) (einstein (-3) g x) 0

def sigH (θ : X → V) (v : X → V) (x : X) : M :=
  EE.lieCov 0 (fun i => θ x i • ((g x)⁻¹ *ᵥ v x)) (einstein (-3) g x) 0

/-- Divergence principal symbol (assuming metric symmetric). -/
def sigDiv (θ : X → V) (h : X → M) (x : X) : V :=
  ((g x)⁻¹ *ᵥ θ x) ᵥ* h x

def nB (μ : KC) (θ : X → V) (h : X → M) (x : X) : V :=
  μ • B g h x + KC.I • sigB g θ h x

def nH (μ : KC) (θ : X → V) (v : X → V) (x : X) : M :=
  μ • H g v x + KC.I • sigH g θ v x

/-- Normalized deformation. -/
def nL (μ : KC) (θ : X → V) (v : X → V) (x : X) : M :=
  μ • deform g v x + KC.I • EE.sym (θ x) (v x)

/-- Normalized divergence. -/
def nD (μ : KC) (θ : X → V) (h : X → M) (x : X) : V :=
  μ • divCov g h x + KC.I • sigDiv g θ h x

def nC (μ : KC) (θ : X → V) (h : X → M) : X → V :=
  nD g μ θ (fun x => rev (g x) (h x))

/-- Vector wave. -/
def P (v : X → V) (x : X) : V :=
  waveCov g v x + ricci g x *ᵥ ((g x)⁻¹ *ᵥ v x)

def remainder (x : X) (h : M) : M :=
  (-3 - EE.half * scalar g x) • h -
    (EE.half * EE.pair (EE.linInv (g x)⁻¹ h) (ricci g x)) • g x

def potential (x : X) (h : M) : M :=
  -EE.ricciAct (g x)⁻¹ (ricci g x) h +
    (2:KC) • EE.riemannAct (g x)⁻¹ (riemann g x) h -
    (2:KC) • rev (g x) (remainder g x h)

/-- Tensor wave, extended to all tensors by using only their symmetric
part in the zeroth order term. -/
def F (h : X → M) (x : X) : M :=
  wave g h x + potential g x (sym (h x))

def nP (μ ρ : KC) (θ : X → V) (d : X → KC) (v : X → V) (x : X) : V :=
  (μ*ρ) • P g v x + (KC.I*ρ) • trV g θ v x - d x • v x

def nF (μ ρ : KC) (θ : X → V) (d : X → KC) (h : X → M) (x : X) : M :=
  (μ*ρ) • F g h x + (KC.I*ρ) • trM g θ h x - d x • h x

variable (T : X → V)

def nRack (μ : KC) (θ : X → V) (v : X → V) : X → V :=
  nD g μ θ (jump g T v)

def nAxle (μ : KC) (θ : X → V) (v : X → V) (x : X) : V :=
  slice (T x) (nL g μ θ v x)

end

/-- Common principal symbol, i times an isomorphism when n and m
pair nontrivially. -/
def rankOne (m n v : V) : V :=
  KC.I • ((m ⬝ᵥ n) • v + (m ⬝ᵥ v) • n)

/-- Inverse, z taking the value `(m ⬝ᵥ n)⁻¹`. -/
def rankInv (m n : V) (z : KC) (v : V) : V :=
  (-KC.I * z) • (v - (EE.half * z * (m ⬝ᵥ v)) • n)

/-! ## Normalized collar wave -/

section

variable {A : Type} [Bins A] (g : X → M)
    (j : Fin 4 → Belt A → Belt A → X → KC)
    (k : Belt A → Belt A → X → KC)

open Cal (D)

/-- Principal transport (twice direction derivative) of components
along the raised θ, with g the **principal** matrix. -/
def walkY (θ : X → V) (h : X → A) (x : X) : A :=
  rebin fun i => 2 * ∑ a, ∑ b, g x a b * θ x a * D b (fun y => bin i (h y)) x

/-- Zeroth order transport term from phase Hessian. -/
def bendY (θ : X → V) (x : X) : KC :=
  ∑ a, ∑ b, g x a b * D a (fun y => θ y b) x

/-- Zeroth order transport term from first-order coefficient j. -/
def driftY (θ : X → V) (h : X → A) (x : X) : A :=
  rebin fun i => ∑ a, ∑ᶠ l, j a i l x * θ x a * bin l (h x)

variable [AddCommGroup A] [SMul KC A]

def trY (θ : X → V) (h : X → A) (x : X) : A :=
  walkY g θ h x + bendY g θ x • h x + driftY j θ h x

def nY (μ ρ : KC) (θ : X → V) (d : X → KC) (h : X → A) (x : X) : A :=
  (μ*ρ) • YY g j k h x + (KC.I*ρ) • trY g j θ h x - d x • h x

end

/-! ## Reduction facts

A theorem on any open set. `weight` is the oscillation itself, rather than
the phase. Actual (un-normalized) wave covector k.
-/

open Cal (D)

/-- We work on `u`. -/
def Room (u : Set X) : Prop :=
  ∀ x ∈ u, u ∈ nhdsZ x

/-- Local regularity on a set. -/
def Nice {A : Type} [Arcs A] (u : Set X) (h : X → A) : Prop :=
  ∀ x ∈ u, HolAt h x

/-- A genuine mode for normalization, given principal matrix `pr`. -/
structure Genuine (u : Set X) (pr : X → M)
    (μ ρ : KC) (θ : X → V) (d : X → KC) (weight : X → KC) (k : X → V) : Prop where
  mu : μ ≠ 0
  rho : ρ ≠ 0
  theta (x) : x ∈ u → θ x = μ • k x
  theta_regular : Nice u θ
  defect (x) : x ∈ u → d x = μ * ρ * (k x ⬝ᵥ (pr x *ᵥ k x))
  valid (x) : x ∈ u → weight x ≠ 0
  regular : Nice u weight
  diff (x i) : x ∈ u → D i weight x = KC.I * weight x * k x i

/-- Metric hypotheses on an open set. -/
structure Sea (u : Set X) (g : X → M) : Prop where
  nice : Nice u g
  symm (x) : x ∈ u → (g x).IsSymm
  unit (x) : x ∈ u → (g x).det ≠ 0

section

variable (u : Set X)
  (g : X → M) (T : X → V)
  (μ ρ : KC) (θ : X → V) (d : X → KC)

/-- Normalized fixed-point equations for a solution of Aug with data
(f,r). Note `h` here is the *symmetric part* of the solution tensor.
Other unknowns: `b` the gauge vector, `ξ` the solution vector,
`w` the wave-gauge solution (only its symmetric part takes part
on the RHS).
-/
structure Chain (f : X → M) (r : X → V) (w : X → M) (b : X → V) (ξ : X → V)
    (h : X → M) : Prop where
  axle (x) : x ∈ u →
    nAxle g T μ θ b x = slice (T x) (sym (w x)) - r x
  shift (x) : x ∈ u →
    h x = sym (w x) - nL g μ θ b x
  rack (x) : x ∈ u →
    nRack g T μ θ ξ x = nD g μ θ (fun y => sym (f y)) x - nB g μ θ h x
  wave (x) : x ∈ u →
    nF g μ ρ θ d w x =
      (-2*μ*ρ) • rev (g x) (sym (f x) - jump g T ξ x + nH g μ θ b x)

structure GaugeLinks (weight : X → KC) : Prop where
  /-- Transfer to the actual equation. -/
  sound {f r w b ξ h} :
    Chain u g T μ ρ θ d f r w b ξ h →
    Nice u f → Nice u w → Nice u b → Nice u ξ → Nice u h →
    let Cw := nC g μ θ (fun y => sym (w y))
    (∀ x ∈ u, nP g μ ρ θ d Cw x = 0) ∧
    ((∀ x ∈ u, Cw x = 0) →
      ∀ x ∈ u, Aug g T (fun y => weight y • (h y + anti (f y), ξ y)) x =
        weight x • (f x, r x))
  /-- Transfer any solution of the homogeneous equation *back*.
  Here the needed gauge vector is to be found using vector wave inversion. -/
  homogeneous {h : X → M} {ξ b : X → V} :
    (∀ x ∈ u, Aug g T (fun y => weight y • (h y, ξ y)) x = 0) →
    Nice u h → Nice u ξ →
    (∀ x ∈ u, μ • nP g μ ρ θ d b x = -ρ • nC g μ θ h x) →
    Nice u b →
    Chain u g T μ ρ θ d 0 0 (fun x => h x + nL g μ θ b x) b ξ h
  rack_rot {v : X → V} : Nice u v →
    ∀ x ∈ u, μ • Rack g T (fun y => weight y • v y) x =
      weight x • nRack g T μ θ v x
  axle_rot {v : X → V} : Nice u v →
    ∀ x ∈ u, μ • Axle g T (fun y => weight y • v y) x =
      weight x • nAxle g T μ θ v x

end

end

open ZoomCalc EE.Spot

/-- Identities for the wave-gauge reduction. -/
class GaugeTheory : Prop where
  links [Zoom] {u : Set X} (hu : Room u) {g : X → M} (hg : Sea u g)
      {T : X → V} (hT : Nice u T)
      {μ ρ : KC} {θ : X → V} {d w : X → KC} {k}
      (hmode : Genuine u (fun x => (g x)⁻¹) μ ρ θ d w k) :
    GaugeLinks u g T μ ρ θ d w

  y_rot [Zoom] {u : Set X} (hu : Room u) {g : X → M}
      (hg : ∀ x ∈ u, (g x).IsSymm)
      {μ ρ : KC} {θ : X → V} {d w : X → KC} {k}
      (hmode : Genuine u g μ ρ θ d w k)
      {A : Type} [Bins A] [AddCommGroup A] [SMul KC A] [Binned A]
      (j : Fin 4 → Belt A → Belt A → X → KC)
      (l : Belt A → Belt A → X → KC)
      {v : X → A} (hv : ∀ i, Nice u (fun y => bin i (v y))) :
    ∀ x ∈ u, (μ*ρ) • YY g j l (fun y => w y • v y) x =
      w x • nY g j l μ ρ θ d v x

  /-- Simpler application: cancelling Einstein error on a vacuum background.
  `l` is the initial physical-metric perturbation, `w` is found by wave
  inversion, `v` used to make a final gauge adjustment. -/
  cancel [Zoom] {u : Set X} (hu : Room u) {g : X → M} (hg : Sea u g)
      (hvac : ∀ x ∈ u, einstein (-3) g x = 0)
      {μ ρ : KC} {θ : X → V} {d e : X → KC} {k}
      (hmode : Genuine u (fun x => (g x)⁻¹) μ ρ θ d e k)
      {l w : X → M} (hl : Nice u l) (hs : ∀ x ∈ u, (l x).IsSymm) (hw : Nice u w)
      (hFw : ∀ x ∈ u, nF g μ ρ θ d w x =
        (2*μ*ρ) • rev (g x)
          ((e x)⁻¹ • linEinstein (-3) g (fun y => e y • l y) x)) :
    let Cw := nC g μ θ (fun y => sym (w y))
    (∀ x ∈ u, nP g μ ρ θ d Cw x = 0) ∧
    ((∀ x ∈ u, Cw x = 0) → ∀ {v}, Nice u v →
      ∀ x ∈ u, linEinstein (-3) g
          (fun y => e y • (l y + sym (w y) + nL g μ θ v y)) x = 0)

/-! ## The first-order principal maps -/

open scoped Matrix
variable [Zoom]

lemma rankInv_one {m n : V} {z : KC} (h : z * (m ⬝ᵥ n) = 1) (v : V) :
    rankInv m n z (rankOne m n v) = v := by
  unfold rankInv rankOne
  rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  have h2 : 2 * (EE.half : KC) = 1 := EE.two_mul_half
  have hi := KC.I_mul_I
  grind only

lemma rankOne_inv {m n : V} {z : KC} (h : z * (m ⬝ᵥ n) = 1) (v : V) :
    rankOne m n (rankInv m n z v) = v := by
  unfold rankOne rankInv
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  have h2 : 2 * (EE.half : KC) = 1 := EE.two_mul_half
  have hi := KC.I_mul_I
  grind only

/-- The scalar to invert for the rack symbol is θ(T). -/
lemma rack_dot {g : M} (hs : g.IsSymm) (hg : g.det ≠ 0) (T θ : V) :
    (g⁻¹ *ᵥ θ) ⬝ᵥ (g *ᵥ T) = θ ⬝ᵥ T := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hs.inv.eq,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), Matrix.vecMul_one]

private lemma sym_dot (m n v : V) :
    m ᵥ* EE.sym n v = (m ⬝ᵥ n) • v + (m ⬝ᵥ v) • n := by
  funext i
  simp [Matrix.vecMul, dotProduct, EE.sym, mul_add, mul_assoc, Finset.sum_mul,
    Finset.sum_add_distrib]

lemma nRack_eq (g : X → M) (T : X → V) (μ : KC) (θ v : X → V) (x : X) :
    nRack g T μ θ v x = μ • Rack g T v x +
      rankOne ((g x)⁻¹ *ᵥ θ x) (g x *ᵥ T x) (v x) := by
  rw [nRack, nD, sigDiv, jump, sym_dot]; rfl

lemma nAxle_eq (g : X → M) (T : X → V) (μ : KC) (θ v : X → V) (x : X) :
    nAxle g T μ θ v x = μ • Axle g T v x +
      rankOne (T x) (θ x) (v x) := by
  rw [nAxle, nL, slice, Matrix.vecMul_add, Matrix.vecMul_smul,
    Matrix.vecMul_smul, sym_dot]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves
