module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Local beam symbols on cylinder phase space

See `Compression` (transport calculation),
`Press` (quantitative remainders). Here we define the local construction:

* Coefficients through order two (`s = −i ε` as formal parameter) for
  derivatives and residual on the synthesis row.
* Spin formula and algebraic correction.
* From transported inputs (`Deck`) to symbols (`reel`).

The generator is masked in use; the formulas are for points where no
mask is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open Roll Root
open scoped Accelerate

abbrev Field := Phase → Profile
abbrev Spinning := Phase → Spin
abbrev D := Fin 4

def load (r : Spin) (F : Profile) : Profile := fun i =>
  ∑ j, r i j • F j

def mm (r s : Spin) : Spin := fun i j => ∑ k, r i k * s k j

/-! ### Step coefficients D₀, D₁, D₂

Taking one more letter of the signed stamp corresponds, on a symbol,
to `D₀ + s D₁ + s² D₂` through order two. For letter 0 this includes
composition with `s` times the generator (symmetrized quantization),
using spatial calculus. `m₁`, `m₂` below are composition coefficients
when the right factor is the symmetrized quantization of a scalar.
See also `Voices`.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def px (i : Fin 3) (f : Phase → E) := pd (Sum.inl i.succ) f

def pv (i : Fin 3) (f : Phase → E) := pd (Sum.inr i) f

variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace ℝ 𝕜] [SMul 𝕜 E]

def m₁ (l : Phase → 𝕜) (f : Phase → E) (p : Phase) : E :=
  ∑ i, (px i l p • pv i f p + (px i (pv i l) p / 2) • f p)

def m₂ (l : Phase → 𝕜) (f : Phase → E) (p : Phase) : E :=
  ∑ i, ∑ j, (
    (px i (px j l) p / 2) • pv i (pv j f) p
    + (px i (px j (pv i l)) p / 4) • pv j f p
    + (px i (px j (pv j l)) p / 4) • pv i f p
    + (px i (px j (pv i (pv j l))) p / 4) • f p)

end

variable [Trial]

def drift (g : Met) (p : Phase) (a : D) : Phase :=
  (dir a p.1, fun i => -dir a p.1 0 * px i (h g) p)

def shift (g : Met) (p : Phase) : ℝ :=
  ∑ i, px i (pv i (h g)) p / 2

def D₀ (g : Met) (a : D) (f : Field) (p : Phase) : Profile :=
  rootP g p a • f p

def D₁ (g : Met) (K : Spinning) (a : D) (n : ℕ) (f : Field) (p : Phase) : Profile :=
  fderiv ℝ f p (drift g p a) +
    dir a p.1 0 • (load (K p) (f p) - (shift g p + n * C (p.1 0)) • f p)

def D₂ (g : Met) (K : Spinning) (a : D) (f : Field) (p : Phase) : Profile := fun i =>
  dir a p.1 0 •
    ((∑ j, m₁ (fun x => K x i j) (fun x => f x j) p)
      - m₂ (h g) (fun x => f x i) p)

/-! ### Signed stamp coefficients A₀, A₁, A₂

Demodulated. Here `f` is the input symbol of the synthesis row. -/

def A₀ (g : Met) (f : Field) : List D → Field
  | [] => f
  | a :: w => D₀ g a (A₀ g f w)

def A₁ (g : Met) (K : Spinning) (f : Field) : List D → Field
  | [] => 0
  | a :: w => D₀ g a (A₁ g K f w) + D₁ g K a w.length (A₀ g f w)

def A₂ (g : Met) (K : Spinning) (f : Field) : List D → Field
  | [] => 0
  | a :: w =>
    D₀ g a (A₂ g K f w) + D₁ g K a w.length (A₁ g K f w) + D₂ g K a (A₀ g f w)

/-! ### Residual coefficients R₀, R₁, R₂

For `ε² u⁻² L` on synthesis row, demodulated. The jets with
orders 2, 1, 0 contribute with explicit prefactors `1`, `s`, `s²` after
our normalization; we distribute powers accordingly.
-/

def coeff (bg g : Met) (p : Phase) :=
  Tay.l (Tay.atx bg (pun p.1)) (Tay.atx g (pun p.1))

def block (bg g : Met) (f : List D → Field) (d : Tay.Dr) (p : Phase) : Profile :=
  fun i => -(∑ a, ∑ b, (f d.word p i a b) • coeff bg g p (d, a, b))

def two (bg g : Met) (f : List D → Field) (p : Phase) : Profile :=
  ∑ a, ∑ b, block bg g f (.two a b) p

def one (bg g : Met) (f : List D → Field) (p : Phase) : Profile :=
  (u p.1)⁻¹ • ∑ a, block bg g f (.one a) p

def zero (bg g : Met) (f : List D → Field) (p : Phase) : Profile :=
  ((u p.1)⁻¹ ^ 2) • block bg g f .val p

def R₀ (bg g : Met) (f : Field) (p : Phase) : Profile :=
  two bg g (A₀ g f) p

def R₁ (bg g : Met) (K : Spinning) (f : Field) (p : Phase) : Profile :=
  two bg g (A₁ g K f) p + one bg g (A₀ g f) p

def R₂ (bg g : Met) (K : Spinning) (f : Field) (p : Phase) : Profile :=
  two bg g (A₂ g K f) p + one bg g (A₁ g K f) p + zero bg g (A₀ g f) p

/-! ### Compression and spin -/

def center (g : Met) (p : Phase) := g (pun p.1)

def F (g : Met) (p : Phase) : Profile :=
  frame (center g p) p.2

/-- Gram projection of the polarizations. -/
def proj (g : Met) (p : Phase) : Spin :=
  let e := center g p
  fun i j => fluxwt e p.2 * dw e (F g p i) (F g p j)

/-- `c` times pairing with the frame. -/
def compress (g : Met) (p : Phase) (f : Profile) : Spin :=
  fun i j => c * Tay.dot (F g p j) (f i)

def driftM (bg g : Met) (p : Phase) : Spin :=
  C (p.1 0) • proj g p - compress g p (R₁ bg g 0 (F g) p)

def skewPart (r : Spin) : Spin := fun i j => (r i j - r j i) / 2

/-- Spin formula. In column convention `skewPart (2M − MΠ)`, so `Π K = M` at good points. -/
def axle (bg g : Met) (p : Phase) : Spin :=
  let m := driftM bg g p
  skewPart (m + m - mm (proj g p) m)

/-! ### Inverting on the complement -/

/-- One column of a matrix that right-inverts `lsym` on its image
(at a temporal metric, nonzero spatial frequency). -/
def rescue (e : Mat 4) (v : X 3) (a b : D) : Mat 4 :=
  (2 * Ray.vel e 0 v 0)⁻¹ •
    pd (0 : D) (fun y => res e y (Tay.Component.unit (a, b))) (Ray.cov e 0 v)

/-- Apply **minus** that matrix. -/
def cascade (g : Met) (p : Phase) (f : Profile) : Profile :=
  fun i => -(∑ a, ∑ b, f i a b • rescue (center g p) p.2 a b)

/-! ### Main formula -/

/-- Local beam inputs.

* `bg`, `g`: gauge and geometry metric fields in punctured coordinates.
* `a`: transported scalar amplitude.
* `m`: prescribed order-two term (coefficient of `s²` for `ε² L`).
* `r`: transported matrix corrector, to be found last.

Fields need only be controlled locally (we'll use cutoffs). -/
structure Deck where
  bg : Met
  g : Met
  a : Phase → ℝ
  m : Field
  r : Spinning

namespace Deck

def K (d : Deck) := axle d.bg d.g

def B (d : Deck) := front d.g d.a

/-- The first correction is b + j. -/
def b (d : Deck) (p : Phase) : Profile :=
  cascade d.g p (R₁ d.bg d.g d.K d.B p)

def j (d : Deck) (p : Phase) : Profile :=
  load (d.r p) (F d.g p)

def drive (d : Deck) (p : Phase) : Profile :=
  R₂ d.bg d.g d.K d.B p + R₁ d.bg d.g d.K d.b p - ((u p.1)⁻¹ ^ 2) • d.m p

/-- The source in the correction equation, independent of r. -/
def source (d : Deck) (p : Phase) : Spin :=
  -compress d.g p (d.drive p)

/-- Second correction. -/
def last (d : Deck) (p : Phase) : Profile :=
  cascade d.g p (d.drive p + R₁ d.bg d.g d.K d.j p)

/-- Target error at order one. -/
def err1 (d : Deck) (p : Phase) : Profile :=
  R₁ d.bg d.g d.K d.B p +
    R₀ d.bg d.g d.b p + R₀ d.bg d.g d.j p

/-- Target error at order two. -/
def err2 (d : Deck) (p : Phase) : Profile :=
  d.drive p + R₁ d.bg d.g d.K d.j p + R₀ d.bg d.g d.last p

/-- Amplitude transport error. -/
def bad1 (d : Deck) : Phase → ℝ := transport d.g d.a

/-- Corrector transport error. -/
def bad2 (d : Deck) (p : Phase) : Spin :=
  transport d.g d.r p + Roll.commutator (d.K p) (d.r p) - d.source p

def spiral (ε : ℝ) : ℂ := -Complex.I * ε

/-- Local synthesis symbol through order two. -/
def song (d : Deck) (ε : ℝ) (p : Phase) : CProfile :=
  toCX (d.B p) + spiral ε • (toCX (d.b p) + toCX (d.j p)) +
  (spiral ε ^ 2) • toCX (d.last p)

def curtain (R : ℝ) := veil 0 (2 * R)

/-- Spool with cutoff applied. -/
def reel (d : Deck) (R ε : ℝ) : Spool := fun p =>
  curtain R p • (Roll.h d.g p, d.K p, d.song ε p)

end Deck

/-! ### Complexification -/

def promote : Mat 4 →L[ℝ] Tay.MX ℂ :=
  (Tay.cx_linear.mk' _).toContinuousLinearMap

def realPart : Tay.MX ℂ →L[ℝ] Mat 4 := LinearMap.toContinuousLinearMap
  { toFun := re
    map_add' := by intro x y; funext i j; rfl
    map_smul' := by intro t x; funext i j; simp [re] }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
