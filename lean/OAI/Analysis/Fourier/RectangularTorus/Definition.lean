module

public import OAI.Analysis.VectorCalculus.Definition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open _root_.MeasureTheory

/-! ## Definitions -/

section

variable {d : ℕ} {E : Type*}

/-- Periodic with period `L` in each coordinate. -/
def IsPer (L : ℝ) (f : V d → E) : Prop :=
  ∀ (i : Fin d) (x : V d), f (x + L • unitVec i) = f x

/-- Standard fundamental box of side L, centered at 0; half open to
make the representative unique. -/
def perBox (L : ℝ) : Set (V d) :=
  {x | ∀ i, x i ∈ Set.Ico (-L / 2) (L / 2)}

/-- Lattice displacement by k periods. -/
def perShift (L : ℝ) (k : Fin d → ℤ) : V d :=
  WithLp.toLp 2 fun i => L * k i

/-- Distance modulo the period lattice. -/
def perDist (L : ℝ) (x y : V d) : ℝ :=
  ⨅ k, dist (x + perShift L k) y

/-- Angular frequency (includes the 2π). -/
def perFreq (L : ℝ) (k : Fin d → ℤ) : V d :=
  perShift (2 * Real.pi / L) k

/-- Positive-phase Fourier mode. -/
def perChar (L : ℝ) (k : Fin d → ℤ) (x : V d) : ℂ :=
  Complex.exp ((dot (perFreq L k) x : ℝ) * Complex.I)

/-- Cosine plus sine; the real Hartley basis. -/
def perCas (L : ℝ) (k : Fin d → ℤ) (x : V d) : ℝ :=
  (perChar L k x).re + (perChar L k x).im

variable [NormedAddCommGroup E]

/-- Sum over the period lattice (totalized like `tsum`). -/
def periodize (L : ℝ) (f : V d → E) (x : V d) : E :=
  ∑' k, f (x + perShift L k)

/-- Unnormalized L² norm on one fundamental box. -/
def perL2 (L : ℝ) (f : V d → E) : ℝ :=
  Real.sqrt (∫ x in perBox L, ‖f x‖ ^ 2)

variable [NormedSpace ℝ E]

/-- Volume-normalized integral over the standard box. -/
def perAvg (L : ℝ) (f : V d → E) : E :=
  (L ^ d)⁻¹ • ∫ x in perBox L, f x

/-- Hartley coefficient, normalized to give the expansion
`f x = ∑' k, perCas L k x • perHartley L f k` for smooth periodic f
into a Banach space (L positive). -/
def perHartley (L : ℝ) (f : V d → E) (k : Fin d → ℤ) : E :=
  perAvg L fun x => perCas L k x • f x

end

/-! ## Closure properties -/

namespace IsPer

variable {d : ℕ} {L : ℝ} {E F G : Type*}
variable {f g : V d → E} {u : V d → F}

theorem const (c : E) : IsPer L (fun _ : V d => c) := fun _ _ => rfl

theorem comp (hf : IsPer L f) (p : E → F) : IsPer L (fun x => p (f x)) :=
  fun i x => congrArg p (hf i x)

theorem comp₂ (hf : IsPer L f) (hu : IsPer L u) (p : E → F → G) :
    IsPer L (fun x => p (f x) (u x)) :=
  fun i x => by dsimp only; rw [hf i x, hu i x]

theorem comp_add_left (hf : IsPer L f) (b : V d) : IsPer L (fun x => f (b + x)) :=
  fun i x => by dsimp only; rw [← add_assoc, hf i]

theorem comp_add_right (hf : IsPer L f) (b : V d) : IsPer L (fun x => f (x + b)) :=
  fun i x => by dsimp only; rw [add_right_comm, hf i]

theorem sub_period (hf : IsPer L f) (i : Fin d) (x : V d) :
    f (x - L • unitVec i) = f x := by
  rw [← hf i, sub_add_cancel]

theorem comp_neg (hf : IsPer L f) : IsPer L (fun x => f (-x)) :=
  fun i x => by dsimp only; rw [neg_add, ← sub_eq_add_neg, hf.sub_period]

theorem add [Add E] (hf : IsPer L f) (hg : IsPer L g) :
    IsPer L (fun x => f x + g x) :=
  hf.comp₂ hg (· + ·)

theorem sub [Sub E] (hf : IsPer L f) (hg : IsPer L g) :
    IsPer L (fun x => f x - g x) :=
  hf.comp₂ hg (· - ·)

theorem mul [Mul E] (hf : IsPer L f) (hg : IsPer L g) :
    IsPer L (fun x => f x * g x) :=
  hf.comp₂ hg (· * ·)

theorem div [Div E] (hf : IsPer L f) (hg : IsPer L g) :
    IsPer L (fun x => f x / g x) :=
  hf.comp₂ hg (· / ·)

theorem zero [Zero E] : IsPer L (0 : V d → E) := const 0

theorem neg [Neg E] (hf : IsPer L f) : IsPer L (fun x => -f x) :=
  hf.comp (-·)

theorem smul [SMul E F] (hf : IsPer L f) (hu : IsPer L u) :
    IsPer L (fun x => f x • u x) :=
  hf.comp₂ hu (· • ·)

theorem sum [AddCommMonoid E] {ι : Type*} {s : Finset ι} {f : ι → V d → E}
    (hf : ∀ a ∈ s, IsPer L (f a)) : IsPer L (fun x => ∑ a ∈ s, f a x) :=
  fun i x => Finset.sum_congr rfl fun a ha => hf a ha i x

theorem tsum [AddCommMonoid E] [TopologicalSpace E] {ι : Type*} {f : ι → V d → E}
    (hf : ∀ a, IsPer L (f a)) : IsPer L (fun x => ∑' a, f a x) :=
  fun i x => tsum_congr fun a => hf a i x

end IsPer

end RectangularTorus

end

end OAI.Analysis.Fourier
