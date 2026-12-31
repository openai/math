module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
import OAI.Analysis.AsymptoticField.Trapezoid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Arctan
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Circular quadrature

Payout of an untilted *band* of slopes in an E reserve,
normalized to recover the circular tensor off the transported axis
(Paper III §RO). The conclusion follows one (arbitrary) price arc.
We estimate both the nearly circular error and the decay of the payout.
See `Range.error` for the circular approximation.

Compactify slopes to two edges (compare III §RO), both on [-1, 1].
Summing inverse-squared lengths is the arctangent perimeter law.
The anisotropic remainder in the matrix law is an exact derivative
around the perimeter. We use an intrinsic primitive, an outer product
of the wave and a rotated wave divided by the squared length.

We use trapezoid on one edge (the payout slopes), with a squared taper.
Pricing needs estimates on that continuous contribution and on the
amount omitted — the taper loss and the full other edge.

* Mesh: on all payout slopes the wave has cost at least r/p.
  This lower bound is critical for jet width. Squared-length
  denominator is fine on the arc; use shape on the dual vector.
* Price of the integrand W is the squared cost ratio (axis / wave).
* Payout: use the same wave lower bound.
* Omission: on contributing slopes the wave has cost at least
  B / (p r²) using the wide component instead.
* After normalization, omission is thus cheap for r³ ≤ B.
  For larger r use instead payout price + goal price.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Pulse.Circle

open AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section

/-- Taper on grid range. -/
def rim (N j : 𝓡) := ApertureScript.bell 0 (j/N)

/-- Contribution weight apart from the taper and the probe itself. -/
def rate (l : Lattice) (j : 𝓡) :=
  2 / (cpi * l.m * (l.ν j)^2)

/-- Probe quadrature sum (including weights). -/
def Q (l : Lattice) (N : 𝓡) (R : GramTriple) (F : Path) (t : 𝓡) :=
  isum (-N) N fun j => (rim N j ^ 2 * rate l j) • probe l R j 0 F t

/-- Target circular tensor. -/
def goal (v : AsymptoticVector3) : AsymptoticMatrix3 := clen v • Stroke.projector v

/-- Joint size choices for a circular sum. Scale `p`: geometry loss;
`B`: tropical radius in slope space. The shift (grid bend) must stay small
across the whole range. -/
structure Range (l : Lattice) (N : 𝓡) (B p : ℝ) : Prop where
  height : 1 ≤ p
  pos : 0 < l.m
  top : 0 < N
  mesh : p ^ 3 < ‖l.m‖
  rad : B = ‖N‖ / ‖l.m‖
  large : 1 ≤ B
  shift : ‖l.ε‖ * B < 1

/-- Arc assumptions. `r` depth factor, `p` shape loss allowed on fixed legs.
On transformed dual vectors, assume sector bounds without loss. -/
structure Shape (R : GramTriple) (F : Path) (r p : ℝ) : Prop where
  depth : 1 ≤ r
  valid : R.Valid
  det : ∀ t ∈ slit, (F t).det = 1
  x : ‖F 0 *ᵥ R.x‖ ≤ p * r^2
  y : ‖F 0 *ᵥ R.y‖ ≤ p / r
  d : Fare (fun t => F t *ᵥ R.d) (p / r)
  aim : Fare (fun t => goal (F t *ᵥ R.d)) (p / r)
  dual (v : AsymptoticVector3) : let K := fun t => (F t)⁻¹ᵀ *ᵥ v
                   Fare K ‖K 0‖ ∧ Fare (fun t => (K t ⬝ᵥ K t)⁻¹) (‖K 0‖⁻¹ ^ 2)

end

/-! ## Isotropy of the full integral -/

def W (D K : AsymptoticVector3) : AsymptoticMatrix3 :=
  (K ⬝ᵥ K)⁻¹^2 • vecMulVec (D ⨯₃ K) (D ⨯₃ K)

def ray (a b : AsymptoticVector3) (x : 𝓡) := a + x • b

section

variable {D a b : AsymptoticVector3} {t : 𝓡}

lemma ray_cross (a b x) : ray a b x ⨯₃ b = a ⨯₃ b := by simp [ray]

lemma ray_ne (h : a ⨯₃ b ≠ 0) (x) : ray a b x ≠ 0 := by
  intro e
  apply h
  rw [← ray_cross a b x, e]
  simp

lemma ni_W {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D K : X → AsymptoticVector3} {S}
    (hD : NearlyInternalOn D S) (hK : NearlyInternalOn K S) (h : ∀ x ∈ S, K x ≠ 0) :
    NearlyInternalOn (fun x => W (D x) (K x)) S :=
  let l := hD.cross hK
  (((hK.dot hK).inv (fun x hx => (asymptoticVector_dot_self_pos (h x hx)).ne')).pow 2).smul
    (l.vecMulVec l)

def T (D : AsymptoticVector3) : AsymptoticMatrix3 := (D ⬝ᵥ D) • Stroke.projector D

/-- Rotated oriented-area identity in the plane. -/
lemma area {K} (hD : D ≠ 0) (hc : K ⨯₃ b = t • D) :
    vecMulVec b (D ⨯₃ K) - vecMulVec K (D ⨯₃ b) = t • T D := by
  apply mulVec_injective
  funext v
  have cross (w) : (D ⨯₃ w) ⬝ᵥ v = w ⬝ᵥ (v ⨯₃ D) := by
    rw [dotProduct_comm, triple_product_permutation w]
  rw [sub_mulVec, GramTriple.outer_mulVec, GramTriple.outer_mulVec, cross, cross,
    ← cross_cross_eq_smul_sub_smul, hc, LinearMap.map_smul₂,
    cross_cross_eq_smul_sub_smul', T, Stroke.projector, smul_sub (D ⬝ᵥ D),
    smul_smul (D ⬝ᵥ D), mul_inv_cancel₀ (asymptoticVector_dot_self_pos hD).ne',
    one_smul, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, GramTriple.outer_mulVec,
    dotProduct_comm v]

def primitive (D K : AsymptoticVector3) : AsymptoticMatrix3 :=
  vecMulVec ((K ⬝ᵥ K)⁻¹ • K) (D ⨯₃ K)

lemma rate_vector {x K} (hk : HasRegularDerivAlongAt x (1 : 𝓡) K b)
    (hne : K x ≠ 0) (hc : K x ⨯₃ b = t • D) :
    HasRegularDerivAlongAt x 1 (fun y => (K y ⬝ᵥ K y)⁻¹ • K y)
      ((2*(K x ⬝ᵥ K x)⁻¹^2) • (t • (D ⨯₃ K x)) - (K x ⬝ᵥ K x)⁻¹ • b) := by
  have hg := (asymptoticVector_dot_self_pos hne).ne'
  refine (((hk.dot hk).inv hg).smul hk).of_eq ?_
  rw [← LinearMap.map_smul₂, ← hc, cross_cross_eq_smul_sub_smul, dotProduct_comm (K x) b]
  rw [smul_sub, smul_smul, mul_assoc, sq (K x ⬝ᵥ K x)⁻¹, inv_mul_cancel_right₀ hg]
  module

lemma primitive_rate {x K} (hk : HasRegularDerivAlongAt x (1 : 𝓡) K b)
    (hne : K x ≠ 0) (hc : K x ⨯₃ b = t • D) (hD : D ≠ 0) :
    HasRegularDerivAlongAt x 1 (fun y => primitive D (K y))
      (t • ((2 : 𝓡) • W D (K x) - (K x ⬝ᵥ K x)⁻¹ • T D)) := by
  refine ((rate_vector hk hne hc).vecMulVec ((HasRegularDerivAlongAt.const D).cross hk)).of_eq ?_
  simp only [map_zero, LinearMap.zero_apply, zero_add, sub_vecMulVec, smul_vecMulVec, W]
  rw [smul_sub t, smul_comm t (K x ⬝ᵥ K x)⁻¹, ← area hD hc]
  rw [smul_comm _ t, ← smul_smul (2 : 𝓡), smul_sub, sub_add]

def side (D a b : AsymptoticVector3) := intervalIntegral (-1) 1 (fun x => W D (ray a b x))

open Perimeter

lemma side_eval (h : a ⨯₃ b = t • D) (hD : D ≠ 0) (ht : t ≠ 0) :
    t • ((2 : 𝓡) • side D a b - edge a b • T D) =
      primitive D (ray a b 1) - primitive D (ray a b (-1)) := by
  have ne := ray_ne (h.symm ▸ smul_ne_zero ht hD : a ⨯₃ b ≠ 0)
  have k : NearlyInternalOn (ray a b) (uIcc (-1) 1) :=
    (NearlyInternalOn.const a).add (NearlyInternalOn.id.smul (.const b))
  have d := NearlyInternalOn.const D (S := uIcc (-1 : 𝓡) 1)
  have w := ni_W d k (fun x _ => ne x)
  have g := (k.dot k).inv (fun x _ => (asymptoticVector_dot_self_pos (ne x)).ne')
  have gT := g.smul (.const (T D))
  have e : intervalIntegral (-1) 1 (fun x => (ray a b x ⬝ᵥ ray a b x)⁻¹ • T D) = edge a b • T D :=
    intervalIntegral_clm g ((ContinuousLinearMap.id 𝓡 𝓡).smulRight (T D))
  have w2 := (NearlyInternalOn.const (2 : 𝓡)).smul w
  rw [side, ← e, ← intervalIntegral_smul w, ← intervalIntegral_sub
    w2 gT, ← intervalIntegral_smul (w2.sub gT)]
  have p : NearlyInternalOn (fun x => primitive D (ray a b x)) (uIcc (-1) 1) :=
    (g.smul k).vecMulVec (d.cross k)
  refine intervalIntegral_eq_sub p (fun x _ => ?_)
  have dk : HasRegularDerivAlongAt x 1 (ray a b) b :=
    ((HasRegularDerivAlongAt.const a).add (HasRegularDerivAlongAt.id.smul (.const b))).of_eq (by simp)
  have dp := primitive_rate dk (ne x) ((ray_cross a b x).trans h) hD
  exact dp.hasDerivAt.hasDerivWithinAt

lemma primitive_neg (D K : AsymptoticVector3) :
    primitive D (-K) = primitive D K := by
  simp only [primitive, neg_dotProduct, dotProduct_neg, neg_neg, map_neg,
    smul_neg, neg_vecMulVec, vecMulVec_neg]

lemma full_eval (h : a ⨯₃ b = t • D) (hD : D ≠ 0) (ht : t ≠ 0) :
    (2 : 𝓡) • (side D a b + side D b a) = (edge a b + edge b a) • T D := by
  have rev : b ⨯₃ a = -t • D := by rw [neg_smul, ← h, cross_anticomm]
  have top : ray b a 1 = ray a b 1 := by simp [ray, add_comm]
  have bot : ray b a (-1) = -ray a b (-1) := by simp [ray]
  rw [smul_add, add_smul, ← sub_eq_zero, add_sub_add_comm]
  refine (smul_eq_zero_iff_right ht).mp ?_
  rw [smul_add, ← sub_neg_eq_add, ← neg_smul, side_eval h hD ht,
    side_eval rev hD (neg_ne_zero.mpr ht), top, bot, primitive_neg, sub_self]

lemma full (h : a ⨯₃ b = t • D) (hD : D ≠ 0) (ht : t ≠ 0) :
    (2*|t|/cpi) • (side D a b + side D b a) = goal D := by
  have ne : a ⨯₃ b ≠ 0 := h.symm ▸ smul_ne_zero ht hD
  have e := area_inverse_eq ne
  rw [h, clen_smul] at e
  rw [mul_comm 2, mul_div_right_comm, ← smul_smul, full_eval h hD ht, T, goal,
    ← sq_clen, smul_smul (edge a b + _), smul_smul]
  congr 1
  have ht' := abs_ne_zero.mpr ht
  have hd := (clen_pos.mpr hD).ne'
  calc
    _ = |t| * ((edge a b + edge b a) * cpi⁻¹) * clen D ^ 2 := by ring
    _ = _ := by rw [← e]; field_simp

end

/-! ## Edge coordinates for the probe -/

structure Frame (p r B : ℝ) where
  l : Lattice
  N : 𝓡
  R : GramTriple
  F : Path
  span : Range l N B p
  shape : Shape R F r p

namespace Frame

variable {p r B : ℝ} (f : Frame p r B)

def width := f.N / f.l.m
def factor := 2 * f.width / cpi

def D (t) := f.F t *ᵥ f.R.d
def pull (v : AsymptoticVector3) (t) := (f.F t)⁻¹ᵀ *ᵥ v

def a := f.R.ky
def b := (-f.width) • (f.R.kx + f.l.ε • f.a)

/-- Transported wave on the front (paying) edge. -/
def K (x) := f.pull (ray f.a f.b x)
/-- Transported wave on the back edge. -/
def L (x) := f.pull (ray f.b f.a x)

def front (t x) := W (f.D t) (f.K x t)
def back (t x) := W (f.D t) (f.L x t)

lemma K_edge (x t) : f.K x t = ray (f.pull f.a t) (f.pull f.b t) x := by
  simp [K, ray, pull, mulVec_add, mulVec_smul]

lemma L_edge (x t) : f.L x t = ray (f.pull f.b t) (f.pull f.a t) x := by
  simp [L, ray, pull, mulVec_add, mulVec_smul]

lemma width_pos : 0 < f.width := div_pos f.span.top f.span.pos
lemma width_norm : ‖f.width‖ = B := by rw [width, norm_div, ← f.span.rad]

lemma axes {R : GramTriple} (h : R.Valid) :
    R.ky ⨯₃ R.kx = -R.Ω • R.d := by
  rw [GramTriple.ky, LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul,
    dotProduct_comm R.d, dotProduct_comm R.x, R.kx_d, h.kx_x,
    zero_smul, one_smul, zero_sub, neg_smul, smul_neg]

variable {t : 𝓡}

lemma D_ne (ht : t ∈ slit) : f.D t ≠ 0 :=
  (f.shape.valid.push (f.shape.det t ht)).d_ne

lemma axes_pull (ht : t ∈ slit) :
    f.pull f.a t ⨯₃ f.pull f.R.kx t = -f.R.Ω • f.D t := by
  have d := f.shape.det t ht
  unfold pull a
  rw [← f.shape.valid.push_ky d, ← f.shape.valid.push_kx d,
    axes (f.shape.valid.push d), GramTriple.push_Ω, d, one_mul]
  rfl

lemma area_pull (ht : t ∈ slit) :
    f.pull f.a t ⨯₃ f.pull f.b t = (f.width*f.R.Ω) • f.D t := by
  unfold pull b
  rw [mulVec_smul, mulVec_add, mulVec_smul,
      map_smul, map_add, map_smul, cross_self, smul_zero, add_zero,
      ← pull, ← pull, axes_pull f ht, smul_smul, neg_mul_neg]

lemma area_ne (ht : t ∈ slit) : f.pull f.a t ⨯₃ f.pull f.b t ≠ 0 := by
  rw [area_pull f ht]
  exact smul_ne_zero (mul_ne_zero f.width_pos.ne' f.shape.valid.Ω_ne) (D_ne f ht)

lemma K_ne (ht : t ∈ slit) (x) : f.K x t ≠ 0 := by
  rw [K_edge]
  exact ray_ne (area_ne f ht) _

lemma L_ne (ht : t ∈ slit) (x) : f.L x t ≠ 0 := by
  rw [L_edge]
  apply ray_ne
  rw [← cross_anticomm]
  exact neg_ne_zero.mpr (area_ne f ht)

lemma integral (ht : t ∈ slit) :
    f.factor • (intervalIntegral (-1) 1 (f.front t) +
      intervalIntegral (-1) 1 (f.back t)) = goal (f.D t) := by
  have h := full (area_pull f ht) (D_ne f ht)
    (mul_ne_zero f.width_pos.ne' f.shape.valid.Ω_ne)
  have s : |f.R.Ω| = 1 := by
    rcases sq_eq_one_iff.mp f.shape.valid with h|h <;> simp [h]
  rw [abs_mul, abs_of_pos f.width_pos, s, mul_one] at h
  unfold front back
  simp only [K_edge, L_edge]
  exact h

lemma wave (j) :
    ray f.a f.b (j/f.N) = f.l.wave f.R j 0 := by
  have ne := f.span.top.ne'
  rw [ray, b, smul_smul, mul_neg, width, ← mul_div_assoc, div_mul_cancel₀ _ ne,
    a, Lattice.wave, zero_mul, zero_smul, add_zero, neg_smul, sub_eq_add_neg]

lemma probe_cross (ht : t ∈ slit) (j) :
    f.K (j/f.N) t ⨯₃ f.pull f.R.kx t = (f.l.ν j * -f.R.Ω) • f.D t := by
  have dir : f.l.wave f.R j 0 = f.l.ν j • f.a - (j/f.l.m) • f.R.kx := by
    simp only [Lattice.wave, Lattice.ν, a, zero_mul, zero_smul, add_zero]
    module
  simp only [K, wave, dir, pull, mulVec_sub, mulVec_smul, LinearMap.map_sub₂,
    LinearMap.map_smul₂, cross_self, smul_zero, sub_zero]
  rw [← pull, ← pull, axes_pull f ht, smul_smul]

lemma projector {k : AsymptoticVector3} (hk : k ≠ 0) (v) :
    Stroke.projector k *ᵥ v = (k ⬝ᵥ k)⁻¹ • ((k ⨯₃ v) ⨯₃ k) := by
  rw [Stroke.projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec,
    cross_cross_eq_smul_sub_smul, smul_sub,
    inv_smul_smul₀ (asymptoticVector_dot_self_pos hk).ne', dotProduct_comm v k]

lemma normal (ht : t ∈ slit) (j) :
    (Stroke.flash f.F (f.l.wave f.R j 0) f.R.kx).N t =
      Stroke.projector (f.K (j/f.N) t) *ᵥ f.pull f.R.kx t := by
  let s := Stroke.flash f.F (f.l.wave f.R j 0) f.R.kx
  rw [show f.K (j/f.N) t = s.K t by unfold K; rw [wave]; rfl]
  exact Stroke.push_L (s := s) (f.shape.det _ ht) f.R.kx

/-- Convert the payout to the front-edge integrand: the projected
vector lies along `D ⨯ K` and we recover exactly the missing square
from the bend in `rate`. -/
lemma probe_formula (ht : t ∈ slit) (j) :
    probe f.l f.R j 0 f.F t = (f.l.ν j)^2 • f.front t (j/f.N) := by
  simp only [probe, normal f ht]
  rw [projector (f.K_ne ht _), probe_cross f ht, LinearMap.map_smul₂, smul_smul,
      smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, mul_pow, mul_pow,
      neg_sq, show f.R.Ω^2 = 1 from f.shape.valid, mul_one, mul_comm, ← smul_smul]
  rfl

end Frame

/-! ## Payout by trapezoid -/

variable {p r B : ℝ}

lemma norm_window {x : 𝓡} (hx : x ∈ Icc (-1) 1) : ‖x‖ ≤ 1 := by
  rw [← norm_abs_eq_norm]
  exact (AsymptoticField.norm_mono (abs_nonneg _) (abs_le.mpr hx)).trans_eq norm_one

lemma unit {l : Lattice} {N x} (h : Range l N B p) (hx : ‖x‖ ≤ B) :
    ‖1 - l.ε * x‖ = 1 := by trop [h.shift, hx, h.large]

public lemma rim_bound (N j) : rim N j ∈ Icc 0 1 :=
  (ApertureScript.fold_bell _ 0).bound 0 le_rfl

namespace Range
variable {l : Lattice} {N : 𝓡} (h : Range l N B p)
include h

public lemma rim_zero : rim N N = 0 := by
  apply ApertureScript.bell_zero (by decide)
  rw [div_self h.top.ne', abs_one]

public lemma rim_one {j} (hj : |j| ≤ N/4) : rim N j = 1 := by
  apply ApertureScript.bell_one
  rwa [abs_div, abs_of_pos h.top, div_le_iff₀ h.top, one_div, ← div_eq_inv_mul]

public lemma rim_ni : NearlyInternal (rim N) :=
  (ApertureScript.regular_bell 0).ni.after (NearlyInternalOn.id.div (.const N) (fun _ _ => h.top.ne'))

public lemma ν_unit : ∀ j ∈ irange (-N) N, ‖l.ν j‖ = 1 := by
  intro j hj
  apply unit h
  have : ‖j‖ ≤ ‖N‖ := by
    rw [← norm_abs_eq_norm]
    exact AsymptoticField.norm_mono (abs_nonneg _) (abs_le.mpr hj.2)
  trop [this, h.rad]

lemma ν_ne {j} (hj : j ∈ irange (-N) N) : l.ν j ≠ 0 :=
  norm_pos_iff.mp ((h.ν_unit j hj).symm ▸ zero_lt_one)

lemma pos_base {j} (hj : j ∈ irange (-N) N) : 0 < cpi*l.m*(l.ν j)^2 :=
  mul_pos (mul_pos cpi_pos h.pos) (sq_pos_of_ne_zero (h.ν_ne hj))

public lemma rate_stat : ∀ j ∈ irange (-N) N, 0 < rate l j ∧ ‖rate l j‖ = ‖l.m‖⁻¹ :=
  fun j hj => ⟨div_pos (by positivity) (h.pos_base hj), by
    unfold rate; trop [norm_cpi, h.ν_unit j hj]⟩

public lemma rate_ni : NearlyInternalOn (rate l) (irange (-N) N) :=
  let v := (NearlyInternalOn.const 1).sub ((NearlyInternalOn.const l.ε).mul
    (NearlyInternalOn.id.div (.const l.m) (fun _ _ => h.pos.ne')))
  (NearlyInternalOn.const 2).div ((NearlyInternalOn.const _).mul (v.pow 2))
    (fun _ hj => (h.pos_base hj).ne')

end Range

namespace Frame
variable (f : Frame p r B) {x t : 𝓡}

include f in
lemma base : 1 ≤ p ∧ 1 ≤ r ∧ 1 ≤ B :=
  ⟨f.span.height, f.shape.depth, f.span.large⟩

lemma factor_norm : ‖f.factor‖ = B := by
  unfold factor
  trop [norm_cpi, f.width_norm]

lemma axis : Fare f.D (p/r) := f.shape.d
lemma dual (v) : Fare (f.pull v) ‖f.pull v 0‖ := (f.shape.dual v).1
lemma recip (v) :
    Fare (fun t => (f.pull v t ⬝ᵥ f.pull v t)⁻¹) (‖f.pull v 0‖⁻¹ ^ 2) := (f.shape.dual v).2

lemma fixed_norm {v} (ht : t ∈ slit) (hne : f.pull v t ≠ 0) :
    ‖f.pull v t‖ = ‖f.pull v 0‖ := by
  have h := (f.recip v).bound ht
  rw [norm_inv, norm_dotProduct_self] at h
  trop [(f.dual v).bound ht, norm_pos_iff.mpr hne, h]

lemma floor (hx : ‖x‖ ≤ 1) : r/p ≤ ‖f.K x 0‖ := by
  have d : f.K x 0 ⬝ᵥ (f.F 0 *ᵥ f.R.y) = 1 - f.l.ε * (x * f.width) := by
    rw [K, pull, GramTriple.duality (f.shape.det _ zero_mem_slit)]
    simp only [ray, a, b, add_dotProduct, smul_dotProduct,
      GramTriple.kx_y, f.shape.valid.ky_y, smul_eq_mul]
    ring
  have k := norm_dotProduct_le (f.K x 0) (f.F 0 *ᵥ f.R.y)
  rw [d, unit f.span] at k
  · trop [k, f.shape.y, f.base]
  · trop [hx, f.width_norm]

lemma wide (v) : ‖v ⬝ᵥ f.R.x‖ / (p*r^2) ≤ ‖f.pull v 0‖ := by
  have k := norm_dotProduct_le (f.pull v 0) (f.F 0 *ᵥ f.R.x)
  rw [show f.pull v 0 ⬝ᵥ _ = v ⬝ᵥ f.R.x from GramTriple.duality
    (f.shape.det _ zero_mem_slit) v f.R.x] at k
  trop [k, f.shape.x, f.base]

lemma dot_a : f.a ⬝ᵥ f.R.x = 0 := f.R.ky_x
lemma dot_b : f.b ⬝ᵥ f.R.x = -f.width := by
  rw [b, smul_dotProduct, add_dotProduct, smul_dotProduct, f.dot_a, f.shape.valid.kx_x,
    smul_zero, add_zero, smul_eq_mul, mul_one]

lemma front_wide (hx : 1 ≤ ‖x‖) : B/(p*r^2) ≤ ‖f.K x 0‖ := by
  apply le_trans _ (f.wide (ray f.a f.b x))
  rw [ray, add_dotProduct, smul_dotProduct, f.dot_a, f.dot_b, zero_add, smul_eq_mul]
  trop [f.base, f.width_norm, hx]

lemma back_wide (x) : B/(p*r^2) ≤ ‖f.L x 0‖ := by
  apply le_trans _ (f.wide (ray f.b f.a x))
  rw [ray, add_dotProduct, smul_dotProduct, f.dot_a, f.dot_b,
    smul_zero, add_zero, norm_neg, f.width_norm]

/-- Cost of the slope derivative. -/
lemma slope (ht : t ∈ slit) : ‖f.pull f.b t‖ ≤ B*p^2*r := by
  apply ((f.dual f.b).bound ht).trans
  let S := f.R.push (f.F 0)
  have x : ‖S.x‖ ≤ p*r^2 := f.shape.x
  have y : ‖S.y‖ ≤ p/r := f.shape.y
  have d : ‖S.d‖ ≤ p/r := f.axis.bound zero_mem_slit
  have det := f.shape.det 0 zero_mem_slit
  rw [pull, b, a, mulVec_smul, mulVec_add, mulVec_smul,
    ← f.shape.valid.push_kx det, ← f.shape.valid.push_ky det]
  change ‖(-f.width) • (S.kx + f.l.ε • S.ky)‖ ≤ _
  have n : ‖S.Ω‖ = 1 := (f.shape.valid.push det).norm_Ω
  unfold GramTriple.kx GramTriple.ky
  trop [x, y, d, n, norm_crossProduct_le S.y S.d, norm_crossProduct_le S.d S.x,
    f.span.shift, f.width_norm, f.base]

lemma jet_front (ht : t ∈ slit) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ (B*p^3)⁻¹} (f.front t) x (p^4/r^4) := by
  have size : r/p ≤ ‖f.K x t‖ :=
    (f.floor hx).trans_eq (f.fixed_norm ht (f.K_ne ht x)).symm
  have k : JetBound {v | ‖v‖ ≤ (B*p^3)⁻¹} (fun y => f.K y t) x ‖f.K x t‖ := by
    conv => arg 2; ext y; rw [K_edge]
    let S : Set AsymptoticVector3 := {v | ‖v‖ ≤ ‖f.K x t‖}
    have h : JetBound S (fun v => v) (ray (f.pull f.a t) (f.pull f.b t) x) ‖f.K x t‖ :=
      .id (by rw [K_edge]) (fun _ hv => hv)
    refine h.comp_affine (f.pull f.a t)
      ((ContinuousLinearMap.id 𝓡 𝓡).smulRight (f.pull f.b t)) (fun v hv => ?_)
    change ‖v • f.pull f.b t‖ ≤ ‖f.K x t‖
    have hv' : ‖v‖ ≤ (B*p^3)⁻¹ := hv
    trop [size, hv', f.base, f.slope ht]
  have l := (JetBound.const (f.D t)).cross k
  have g := (k.dot k).inv (asymptoticVector_dot_self_pos (f.K_ne ht x)).ne'
    (by rw [norm_dotProduct_self, sq])
  exact ((g.pow 2).smul (l.vecMulVec l)).mono (by trop [size, f.axis.bound ht, f.base])

/-- Part of the front edge selected to pay out. -/
def paid (t x) := ApertureScript.bell 0 x ^ 2 • f.front t x

lemma support (t) (hx : x ∉ Icc (-1) 1) : f.paid t x = 0 := by
  have : 1 ≤ |x| := (lt_of_not_ge (fun h => hx (abs_le.mp h))).le
  rw [paid, ApertureScript.bell_zero (by decide) this, sq, zero_mul, zero_smul]

lemma jet (ht : t ∈ slit) (x) :
    JetBound {v | ‖v‖ ≤ (B*p^3)⁻¹} (f.paid t) x (p^4/r^4) := by
  by_cases hx : x ∈ Icc (-1) 1
  · have j : JetBound {v | ‖v‖ ≤ (B*p^3)⁻¹} (ApertureScript.bell 0) x 1 :=
      (ApertureScript.jet_bell 0 x).mono_set fun _ hv =>
        le_trans hv (show (B*p^3)⁻¹ ≤ 1 by trop [f.base])
    exact ((j.pow 2).smul (f.jet_front ht (norm_window hx))).mono (by rw [one_pow, one_mul])
  · exact ((JetBound.const (0 : AsymptoticMatrix3)).congr
      ((isClosed_Icc.isOpen_compl.eventually_mem hx).mono (fun y h => f.support t h))).mono (by
        rw [norm_zero]
        trop [f.base])

lemma front_regular (ht : t ∈ slit) : Regular (f.front t) := by
  have k : Regular (fun x => f.K x t) := by
    simp only [K_edge]
    exact (RegularOn.const _).add (RegularOn.id.smul (.const _))
  have l := (RegularOn.const (f.D t)).cross k
  have g := (k.dot k).inv (fun x _ => (asymptoticVector_dot_self_pos (f.K_ne ht x)).ne')
  exact (g.pow 2).smul (l.vecMulVec l)

lemma paid_regular (ht : t ∈ slit) : Regular (f.paid t) :=
  ((ApertureScript.regular_bell 0).pow 2).smul (f.front_regular ht)

lemma trap (ht : t ∈ slit) :
    f.N⁻¹ • isum (-f.N) f.N (fun j => f.paid t (j*f.N⁻¹)) = intervalIntegral (-1) 1 (f.paid t) := by
  have one := mul_inv_cancel₀ f.span.top.ne'
  have m : ‖f.N⁻¹‖ < (B*p^3)⁻¹ := by trop [f.base, f.span.mesh, f.span.rad]
  rw [trapezoid_scaled (neg_le_self f.span.top.le) (inv_pos.mpr f.span.top) m
    (f.paid_regular ht) _ (f.jet ht), neg_mul, one]
  rw [neg_mul, one]
  exact fun _ => f.support t

/-- Payout integrates *exactly* through taper, thanks to fine mesh.
This avoids needing a price estimate for a long discrete sum. -/
lemma payout (ht : t ∈ slit) :
    Q f.l f.N f.R f.F t = f.factor • intervalIntegral (-1) 1 (f.paid t) := by
  have ni : NearlyInternalOn (fun j => f.paid t (j*f.N⁻¹)) (irange (-f.N) f.N) :=
    (f.paid_regular ht).ni.after (NearlyInternalOn.id.mul (.const _))
  rw [Q, ← f.trap ht, smul_smul, ← isum_smul ni]
  refine isum_congr (fun j hj => ?_)
  rw [f.probe_formula ht, ← div_eq_mul_inv, paid, rim, smul_smul, smul_smul]
  congr 1
  have n := f.span.ν_ne hj
  unfold rate factor width
  have k := f.span.top.ne'
  field_simp

/-! ## Price of edge integrals -/

abbrev box := solo.dom ×ˢ uIcc (-1 : 𝓡) 1

lemma joint (k : 𝓡 → 𝓡 → AsymptoticVector3) (v w)
    (edge : ∀ x t, k x t = ray (f.pull v t) (f.pull w t) x)
    (ne : ∀ {t}, t ∈ slit → ∀ x, k x t ≠ 0) :
    NearlyInternalOn (fun q => W (f.D q.1) (k q.2 q.1)) box := by
  have h : NearlyInternalOn (fun q => k q.2 q.1) box := by
    simp only [edge]
    exact ((f.dual v).ni.comp NearlyInternalOn.id.fst (fun _ h => h.1)).add
      (NearlyInternalOn.id.snd.smul ((f.dual w).ni.comp NearlyInternalOn.id.fst (fun _ h => h.1)))
  exact ni_W (f.axis.ni.comp NearlyInternalOn.id.fst (fun _ h => h.1)) h (fun _ h => ne h.1 _)

lemma front_ni : NearlyInternalOn (fun q => f.front q.1 q.2) box :=
  f.joint f.K _ _ f.K_edge f.K_ne

lemma back_ni : NearlyInternalOn (fun q => f.back q.1 q.2) box :=
  f.joint f.L _ _ f.L_edge f.L_ne

lemma paid_ni : NearlyInternalOn (fun q => f.paid q.1 q.2) box :=
  (((ApertureScript.regular_bell 0).ni.after NearlyInternalOn.id.snd).pow 2).smul f.front_ni

lemma cost_W (v) :
    Fare (fun t => W (f.D t) (f.pull v t)) ((p/r/‖f.pull v 0‖)^2) :=
  let l := f.axis.cross (f.dual v)
  (((f.recip v).pow 2).smul (l.vecMulVec l)).mono (by trop [f.base])

lemma cost_front (x) : Fare (fun t => f.front t x) ((p/r/‖f.K x 0‖)^2) :=
  f.cost_W _

lemma cost_back (x) : Fare (fun t => f.back t x) (p^4*r^2/B^2) :=
  have h : Fare (fun t => f.back t x) ((p/r/‖f.L x 0‖)^2) := f.cost_W _
  h.mono (by trop [f.back_wide x, f.base])

lemma cost_paid (x) : Fare (fun t => f.paid t x) ((p/r/‖f.K x 0‖)^2) := by
  have h : ‖ApertureScript.bell 0 x‖ ≤ 1 := (ApertureScript.jet_bell 0 x).norm
  exact ((LineExtensionBound.const solo (ApertureScript.bell 0 x ^ 2)).smul
    (f.cost_front x)).mono (by trop [h, f.base])

lemma cost_taper_loss (x) :
    Fare (fun t => f.paid t x - f.front t x) (p^4*r^2/B^2) := by
  by_cases h : |x| ≤ 1/4
  · simp only [paid, ApertureScript.bell_one 0 h, one_pow, one_smul, sub_self]
    exact (LineExtensionBound.zero solo).mono (by trop [f.base])
  · have big := AsymptoticField.norm_mono (by positivity) (le_of_not_ge h)
    rw [norm_abs_eq_norm] at big
    have hx : 1 ≤ ‖x‖ := by trop [big]
    exact ((f.cost_paid x).sub (f.cost_front x)).mono (by trop [f.front_wide hx, f.base])

lemma cost_intervalIntegral (g : 𝓡 → 𝓡 → AsymptoticMatrix3) {A}
    (n : NearlyInternalOn (fun q => g q.1 q.2) box)
    (c : ∀ x ∈ Icc (-1) 1, Fare (fun t => g t x) A) :
    Fare (fun t => intervalIntegral (-1) 1 (g t)) A := by
  have eq := uIcc_of_le (neg_le_self (zero_le_one' 𝓡))
  exact (LineExtensionBound.ci (f := g) n (fun x h => c x (eq ▸ h))).mono (by
    rw [sub_neg_eq_add, one_add_one_eq_two, show ‖(2 : 𝓡)‖ = 1 by trop [], one_mul])

/-- Paid integral is itself cheap at depth. -/
lemma decay : Fare (Q f.l f.N f.R f.F) (p^8 * B / r^4) := by
  have h := cost_intervalIntegral f.paid (A := p^4/r^4) f.paid_ni (fun x hx =>
    (f.cost_paid x).mono (by trop [f.floor (norm_window hx), f.base]))
  have k := (LineExtensionBound.const solo f.factor).smul h
  exact (k.mono (by trop [f.base, f.factor_norm])).congr (fun _ ht => f.payout ht)

/-- Difference estimate, efficient at smaller depths: pay for
the omissions directly. -/
lemma error_cost :
    Fare (fun t => Q f.l f.N f.R f.F t - goal (f.D t)) (p^4*r^2/B) := by
  have loss := cost_intervalIntegral (fun t x => f.paid t x - f.front t x)
    (f.paid_ni.sub f.front_ni) (fun x _ => f.cost_taper_loss x)
  have back := cost_intervalIntegral f.back f.back_ni (fun x _ => f.cost_back x)
  have k := (LineExtensionBound.const solo f.factor).smul (loss.sub back)
  refine (k.mono (by trop [f.base, f.factor_norm])).congr (fun t ht => ?_)
  dsimp only
  rw [intervalIntegral_sub ((f.paid_regular ht).ni.mono (subset_univ _))
    ((f.front_regular ht).ni.mono (subset_univ _)),
    f.payout ht, ← f.integral ht, ← smul_sub, sub_add_eq_sub_sub]

end Frame

/-- Nearly circular arc payout from the whole grid. -/
public theorem Range.error {l N R F} (span : Range l N B p)
    (shape : Shape R F r p) {e : ℝ} (he : 0 < e) (hB : e^3 ≤ B) :
    Fare (fun t => Q l N R F t - goal (F t *ᵥ R.d)) (p^8 / e) := by
  let f : Frame p r B := ⟨l, N, R, F, span, shape⟩
  rcases le_total (r^3) B with h|h
  · exact f.error_cost.mono (by trop [f.base, h, he, hB])
  · exact (f.decay.sub f.shape.aim).mono (by trop [f.base, h, he, hB])

end PressureFeedback.Pulse.Circle

end

end OAI.MathematicalPhysics.NavierStokes
