module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox

/-!
# Low-frequency prescription

API for the low part of the linear parametrix. See Zb5 and V.C2.3–4;
we work in uniformly local norms and transfer from frozen to slowly
paced data.

For the high-pass problem at a frozen stationary point we ask only
for a preliminary approximate solve at a single Sobolev order. Using
also the joint density on all twists, we get a smoothing low-frequency
prescription for any desired bank of filters, to arbitrarily small
error, near the reference configurations.

The bank estimates are also collected here to help assemble the
problems of high and low frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open scoped ModuleShortcut

/-- Paired low-pass filters, in the stress and divergence slots. -/
structure Bank where
  stress : Cap.Screen (EAlg.Ten ℝ)
  div : Cap.Screen (V 4)

namespace Bank

def filter (b : Bank) : Force →ₗ[ℝ] Force :=
  LinearMap.prodMap b.stress.filter b.div.filter

structure Good (b : Bank) (c : Mode) : Prop where
  stress : b.stress.Good (-1)
  div : b.div.Good c.α

theorem Good.scroll_filter {b : Bank} {c : Mode} (h : b.Good c) (i : ℤ) (f : Force) :
    scroll i (b.filter f) = b.filter (scroll i f) := by
  apply Prod.ext
  · change scroll i (b.stress.write (b.stress.read f.1)) =
      b.stress.write (b.stress.read (scroll i f.1))
    rw [h.stress.read_scroll, h.stress.write_scroll]
  · change scroll i (b.div.write (b.div.read f.2)) =
      b.div.write (b.div.read (scroll i f.2))
    rw [h.div.read_scroll, h.div.write_scroll]

end Bank

/-- Intermediate order for a preliminary high-frequency solve. -/
def middle : ℕ := 180 + baseLevel

/-- Approximate solution on the complementary high pass,
at a single Sobolev level at a stationary reference point. -/
def PassFor (c : Mode) (p : ℕ) (L : Ctrl → Force) : Prop :=
  ∃ (b : Bank) (Q : Force →ₗ[ℝ] Ctrl),
    b.Good c ∧
    (∀ f, Q (scroll p f) = scroll p (Q f)) ∧
    ((forceH c middle).op (ctrlC c (150 + baseLevel))).mem Q ∧
    ∀ ⦃f⦄, forceH c middle f 1 →
      forceH c middle (f - b.filter f - L (Q f)) (1 / 8)

abbrev HighPass (c : Mode) (p : ℕ) (d : Data) := PassFor c p (linOp d)

/-- A low prescription for the specified bank.

Since the operator is smoothing in its input, box estimates in the
background variable need no losses. It commutes with simultaneous
echo shift of the background and forcing.
-/
structure Prescription (c : Mode) (p k : ℕ) (K : Set Data)
    (b : Bank) (s ε : ℝ) (R : Data → Force →ₗ[ℝ] Ctrl) : Prop where
  shift (d f) :
    R (scroll p d) (scroll p f) = scroll p (R d f)
  bound (m : ℕ) : ∃ C > 0, ∀ d, (forceH c s).op (ctrlC c m) (R d) C
  lip (m : ℕ) : ∃ C > 0, ∀ ⦃d d' : Data⦄ ⦃δ⦄, dataC c 0 (d - d') δ →
    (forceH c s).op (ctrlC c m) (R d - R d') (C * δ)
  boxes (m n : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ ⦃g : Box⦄, g.axes.card ≤ n → ∀ ⦃d : Cu Data⦄,
      (dataC c 0).box g d M → ∀ ⦃f : Cu Force⦄ ⦃r : ℝ⦄,
      (forceH c s).box g f r → (ctrlC c m).box g (R d f) (C * r)
  error ⦃d : Hy Data⦄ : NearData c p k K d →
    Ev (∀ f, forceH c s f 1 →
      forceC c (50 + baseLevel) (b.filter f - linOp d (R d f)) ε)

class LowAPI : Prop where
  bank {c : Mode} (hα : IsCut c.α) (levels : Finset ℝ) :
    ∃ C > 0, ∀ ε > 0, ∃ b : Bank, b.Good c ∧ ∀ s ∈ levels,
      (forceH c s).op (forceH c s) b.filter C ∧
      (forceH c s).op (forceH c (s - 1)) (fun f => f - b.filter f) ε

  filter_bound {b : Bank} {c : Mode} (hb : b.Good c) (s : ℝ) (m : ℕ) :
    ((forceH c s).op (forceC c m)).mem b.filter

  /-- Low-frequency prescription, using all twists at the frozen configurations.
  The bank selected here need not be the one used for the preliminary
  high-pass solve. `s` is any desired bottom Sobolev order on which to
  estimate the low operator error; the operator itself needs only finite
  readings of its input per cell. -/
  low {c : Mode} {p k : ℕ} {K : Set Data} (h : Setup c p k K)
      (hf : ∀ d ∈ K, HighPass c p d)
      {b : Bank} (hb : b.Good c) (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R, Prescription c p k K b s ε R

export LowAPI (bank low)
namespace Bank.Good
export LowAPI (filter_bound)
end Bank.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq
