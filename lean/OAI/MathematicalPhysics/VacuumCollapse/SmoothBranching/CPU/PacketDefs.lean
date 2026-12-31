module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase

/-!
# Narrow wavefront tests, masks, and Green operators

Common vocabulary across the CPU's wave propagation and signal calculus;
see Ch7–8, Ci6, Ck.

At exponent 1 the use of boxes of width one third, with a **quadratic**
bend, lets the principal symbol be measured even on the scale of the
reciprocal box width. In coordinates adapted to this bend, narrow detection
is just ordinary scalar Fourier detection. This is important for handling
products.

Our beam frequencies and packet phases are not projectivized. A sign
matters: high-frequency masks can send or receive selectively.

The Green operators represent the retarded high wave and its demultiplexed
pieces. Their precise action outside the chamber or on bad inputs will
not matter except to give total, exactly complex-linear maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Param
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ### A global version of the quadratic coordinate change -/

namespace Bend

/-- A global chart family agreeing with the exact quadratic near the origin.
This is convenient when using changes of variables. -/
structure IsChart (e : Bend → V 4 ≃ V 4) : Prop where
  smooth : ContDiff ℝ ∞ (fun x : Bend × V 4 => e x.1 x.2)
  symm_smooth : ContDiff ℝ ∞ (fun x : Bend × V 4 => (e x.1).symm x.2)
  eq (γ : Bend) : ∀ᶠ x in 𝓝 (γ, 0), e x.1 x.2 = coord x.1 x.2
  zero (z : V 4) : e 0 z = z

def chart : Bend → V 4 ≃ V 4 := Classical.epsilon IsChart

attribute [irreducible] chart

/-- Symmetrized pairing, for writing Christoffel symbols in terms of
derivatives of the *contravariant* metric. -/
def symBil (a : Mat 4 4) (v w : V 4) : ℝ :=
  (bil a v w + bil a w v) / 2

/-- Christoffel symbols against three arguments (covector then vectors).
For contravariant metric `a` and its derivative `d`. -/
def connect (a : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) (k u v : V 4) : ℝ :=
  -(symBil (d u) k (a⁻¹ *ᵥ v) +
    symBil (d v) k (a⁻¹ *ᵥ u) -
    symBil (d (a *ᵥ k)) (a⁻¹ *ᵥ u) (a⁻¹ *ᵥ v)) / 2

def ofMetric (a : Mat 4 4) (d : V 4 →L[ℝ] Mat 4 4) : Bend :=
  fun k i j => connect a d (Pi.single k 1) (Pi.single i 1) (Pi.single j 1)

end Bend

/-! ### Narrow detection -/

section
variable [Clock] [Drum]

/-- Bend at a packet center for the principal part at displacement zero. -/
def bend : Hy (V 4 → Bend) :=
  fun x => Bend.ofMetric (lc 0 x).1 (fderiv ℝ (fun y => (lc 0 y).1) x)

attribute [irreducible] bend

/-- Box coordinates back to chamber coordinates, centered at x. -/
def fromBox : Hy (V 4 → V 4 → V 4) :=
  fun x z => x + (Bend.chart (bend x)).symm z

/-- Field in box coordinates. -/
def pulled {E : Type} : Hy (V 4 → (V 4 → E) → V 4 → E) :=
  fun x f z => f (fromBox x z)

section
variable [Scale] {E : Type} [NormedAddCommGroup E]

abbrev NarrowK (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
    (f : Hy (V 4 → E)) (b : Hy Beam) (a : Hy ℝ) : Prop :=
  FoundK 𝕜 (1/3) (pulled b.x f) 0 b.k a

/-- Narrow frequency detected by some box mask with cost no worse than a. -/
abbrev Narrow [NormedSpace ℂ E] (f : Hy (V 4 → E)) (b : Hy Beam) (a : Hy ℝ) : Prop :=
  NarrowK ℂ f b a

abbrev NarrowR [NormedSpace ℝ E] (f : Hy (V 4 → E)) (b : Hy Beam) (a : Hy ℝ) : Prop :=
  NarrowK ℝ f b a
end

/-- A wave packet test at narrow resolution. -/
def NarrowTest [Scale] (b : Hy Beam) (X : Hy CFld) : Prop :=
  Bent (bend b.x) (1/3) b X

/-- Agreement of beams to narrow resolution (for frequency exponent ≤1). -/
def BeamClose [Scale] (b c : Hy Beam) : Prop :=
  Mic (1/3) b.x c.x ∧
    ‖c.k - grad (boxPhase (bend b.x) b) c.x‖ ≲[sub] hh ^ (-(1/3 : ℝ))

/-- Principal symbol at displacement zero. -/
def beamSym : Hy (Beam → ℝ) :=
  fun b => bil (lc 0 b.x).1 b.k b.k

/-- Strong characteristic localization (vacuous below narrow resolution). -/
def NearCone [Scale] (b : Hy Beam) : Prop :=
  beamSym b ≲[sub] hh ^ (-(1/3 : ℝ)) * (b.freq + 1)

end

/-- Width exponent for a second packet frame with thin frequency windows.
We also use this one below narrow resolution. -/
@[upar_def] def thinWidth : ℝ := b / 100

def ThinTest [Scale] (b : Hy Beam) (X : Hy CFld) : Prop :=
  Bent 0 thinWidth b X

/-! ### Operators -/

class Filters where
  /-- Narrow packet analysis/synthesis restricted to beams passing a mask. -/
  scopeMask : Hy ((Beam → Prop) → CFld →ₗ[ℂ] CFld)

export Filters (scopeMask)

class GreenOps where
  /-- The full high wave inverse G, at a displacement n. -/
  green : Hy (Fld → CFld →ₗ[ℂ] CFld)
  /-- The potentially amplified part, licensed on both ends. -/
  greenA : Hy (Fld → CFld →ₗ[ℂ] CFld)
  /-- No excess amplification; no substantial drop; high frequency. -/
  green0 : Hy (Fld → CFld →ₗ[ℂ] CFld)
  /-- Remainder (including lower frequencies). -/
  greenR : Hy (Fld → CFld →ₗ[ℂ] CFld)
  /-- A further restriction of `green0`, local, elliptic. -/
  elliptic : Hy (Fld → CFld →ₗ[ℂ] CFld)

export GreenOps (green greenA green0 greenR elliptic)

/-- Generous allowance for wave and packet overhead; dwarfed by logic costs. -/
@[upar_def] def packetFee : Hy ℝ := giant 1180

/-! ### Elementary packet API for testing the retarded wave -/

open MeasureTheory

class TestAPI : Prop where
  boxPhase_typed [Scale] [Fact Scale.Ok]
      {γ : Hy Bend} {b : Hy Beam} {r : Hy ℝ} {y : Hy (V 4)} :
    Lim ‖γ‖ → Freq b.k r → Mic 0 b.x y →
    Typed 0 (-r) (boxPhase γ b) y
  grad_boxPhase [Scale] [Fact Scale.Ok]
      {γ : Hy Bend} {b : Hy Beam} {r σ : Hy ℝ} {y : Hy (V 4)} :
    Lim ‖γ‖ → Freq b.k r → Mic σ b.x y →
    ‖grad (boxPhase γ b) y - b.k‖ ≲[sub] hh ^ (σ - r)

  smooth [Scale] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → Ev (ContDiff ℝ ∞ X)

  supp [Scale] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → ∀ {y : Hy (V 4)}, Ev (X y ≠ 0) → Mic σ b.x y

  tsupp [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → ∀ {y : Hy (V 4)}, Ev (y ∈ tsupport X) → Mic σ b.x y

  hasCompactSupport [Scale] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → Ev (HasCompactSupport X)

  conj [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → BoxTest σ b.neg (star X)

  value [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} :
    BoxTest σ b X → ∀ y : Hy (V 4), ‖X y‖ ≲[sub] 1

  typed [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X : Hy CFld} {r : Hy ℝ} :
    BoxTest σ b X → Std YY σ → Ev (0 ≤ σ) → Freq b.k r →
    ∀ y : Hy (V 4), Typed (max σ r) 0 X y

  pair_congr [Scale] {σ : Hy ℝ} {b : Hy Beam} {X f g : Hy CFld} :
    BoxTest σ b X → (∀ y : Hy (V 4), Mic σ b.x y → Ev (f y = g y)) →
    Ev (pair X f = pair X g)

  pair_integrable [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X f : Hy CFld} :
    BoxTest σ b X → (∀ y : Hy (V 4), Mic σ b.x y → Ev (ContinuousAt f y)) →
    Ev (Integrable (fun y => star (X y) ⬝ᵥ f y))

  pair_bound [Scale] [Fact Scale.Ok] {σ : Hy ℝ} {b : Hy Beam} {X f : Hy CFld} {s : Hy ℝ} :
    BoxTest σ b X → (∀ y : Hy (V 4), Mic σ b.x y → Ev (ContinuousAt f y)) →
    (∀ y : Hy (V 4), Mic σ b.x y → ‖f y‖ ≲[sub] s) →
    ‖pair X f‖ ≲[sub] s

export TestAPI (boxPhase_typed grad_boxPhase)

namespace BoxTest
export TestAPI (smooth supp tsupp hasCompactSupport conj value typed
  pair_congr pair_integrable pair_bound)
end BoxTest

/-! ### Returning to real fields -/

open EAlg

def includeTen : Ten ℝ →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap (Complex.ofRealCLM.toLinearMap.compLeft _)

def realTen : Ten ℂ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reCLM.toLinearMap.compLeft _)

def toCFld : Fld →ₗ[ℝ] CFld :=
  includeTen.toLinearMap.compLeft _

def ofCFld : CFld →ₗ[ℝ] Fld :=
  realTen.toLinearMap.compLeft _

def restrictG (g : CFld →ₗ[ℂ] CFld) : Fld →ₗ[ℝ] Fld :=
  ofCFld ∘ₗ (g.restrictScalars ℝ) ∘ₗ toCFld

theorem includeTen_apply (v : Ten ℝ) (i : SymIx) :
    includeTen v i = v i := rfl

theorem realTen_apply (v : Ten ℂ) (i : SymIx) :
    realTen v i = (v i).re := rfl

theorem toCFld_apply (f : Fld) (x : V 4) :
    toCFld f x = includeTen (f x) := rfl

theorem ofCFld_apply (f : CFld) (x : V 4) :
    ofCFld f x = realTen (f x) := rfl

theorem restrictG_apply (g : CFld →ₗ[ℂ] CFld) (f : Fld) :
    restrictG g f = ofCFld (g (toCFld f)) := rfl

theorem ofCFld_toCFld (f : Fld) : ofCFld (toCFld f) = f := rfl

theorem star_toCFld (f : Fld) : star (toCFld f) = toCFld f :=
  funext fun x => funext fun i => Complex.conj_ofReal (f x i)

theorem toCFld_ofCFld (f : CFld) :
    toCFld (ofCFld f) = (2 : ℂ)⁻¹ • (f + star f) := by
  funext x i
  change ((f x i).re : ℂ) = 2⁻¹ * (f x i + star (f x i))
  rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem toCFld_ofCFld_of_star {f : CFld} (h : star f = f) : toCFld (ofCFld f) = f := by
  rw [toCFld_ofCFld, h, ← two_smul ℂ f, inv_smul_smul₀]
  norm_num

theorem toCFld_injective : Function.Injective toCFld :=
  Function.LeftInverse.injective ofCFld_toCFld

variable {g : CFld →ₗ[ℂ] CFld}

theorem toCFld_restrictG (h : ∀ f, star (g f) = g (star f)) (f : Fld) :
    toCFld (restrictG g f) = g (toCFld f) :=
  toCFld_ofCFld_of_star (f := g (toCFld f)) (by rw [h, star_toCFld])

theorem ofCFld_map (h : ∀ f, star (g f) = g (star f)) (f : CFld) :
    ofCFld (g f) = restrictG g (ofCFld f) := by
  apply toCFld_injective
  rw [toCFld_restrictG h, toCFld_ofCFld, toCFld_ofCFld, h, map_smul, map_add]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
