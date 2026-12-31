module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs

/-!
# Moderateness with respect to an asymptotic scale

A calculus to help manage hierarchies of exponents such as $\eta \ll A \ll W \ll 1$
in Paper I. Works over ordinary Mathlib filters. When working uniformly over designs
(including the choice of these exponents), $L^{O(A)}$ bounds are codified using
`Moderate` with the scale $L^A$. Polynomial losses on this scale are negligible on the
next ($L^W$). On a bounded scale, `Moderate` means bounded and `Tiny` means tends to zero.

For uniformity in continuous variables one can work with the filter of admissible inputs,
or quantify over all (reindexings and) choices of an admissible input. A useful variant
is `micro`, for implicit buffers of size inverse polynomial in the current scale.
This gives a convenient way to do calculus and compose estimates (`Tame`) with
no need to keep track of the precise size of a buffer.

As scales we generally intend functions $a\ge 2$. To state the APIs without carrying
hypotheses about positivity or divergence, we use the modified scale $\max\{2,|a|\}$.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι : Type*} (l : Filter ι) (a : ι → ℝ)

/-- Adjust a scale to be at least two. -/
def scaleBar (x : ℝ) : ℝ := max |x| 2

section Orders
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Bounded by the comparison quantity times some polynomial on the given scale. -/
def ModLe (f : ι → E) (g : ι → F) : Prop :=
  ∃ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ scaleBar (a i) ^ n * ‖g i‖

/-- Smaller than the comparison quantity to every inverse-polynomial order.
As for little-o, zeros of the comparison quantity are allowed. -/
def ModLt (f : ι → E) (g : ι → F) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ (scaleBar (a i) ^ n)⁻¹ * ‖g i‖

/-- Comparable to within powers of the scale. -/
def ModBoth (f : ι → E) (g : ι → F) : Prop := ModLe l a f g ∧ ModLe l a g f

/-- At most polynomial growth on the given scale. -/
def Moderate (f : ι → E) : Prop := ModLe l a f (fun _ => (1 : ℝ))

/-- Decay to every order on the given scale. -/
def Tiny (f : ι → E) : Prop := ModLt l a f (fun _ => (1 : ℝ))

/-- Comparable to one to within powers of the scale. -/
def ModUnit (f : ι → E) : Prop := ModBoth l a f (fun _ => (1 : ℝ))

end Orders

/-- `a` is moderate w.r.t. `b`. So moderateness descends from `a` to `b`. -/
def Subscale (b : ι → ℝ) : Prop := Moderate l b a

/-- `b` dominates any polynomial in `a` and tends to `+∞` (both scales adjusted by
`scaleBar`). Stronger than `Subscale l a b`. -/
def Separated (b : ι → ℝ) : Prop := Tiny l a (fun i => (scaleBar (b i))⁻¹)

theorem one_le_scaleBar (x : ℝ) : 1 ≤ scaleBar x := one_le_two.trans (le_max_right ..)

theorem scaleBar_pos (x : ℝ) : 0 < scaleBar x := zero_lt_one.trans_le (one_le_scaleBar x)

/-! ### Implicit tubular neighborhoods -/

section Micro
variable {E : Type*} [PseudoMetricSpace E]

/-- Tube filter about a family `x`. Eventually means that we can take
a sufficiently small inverse-polynomial radius and eventually allow all variations
in the balls of that radius. The displacement variable is then tiny in this filter.
On bounded scales, equivalent to a tube of some fixed positive radius (as in `near`). -/
def micro (x : ι → E) : Filter (ι × E) where
  sets := {s | ∃ n : ℕ, ∀ᶠ i in l, ∀ y ∈ closedBall (x i) ((scaleBar (a i) ^ n)⁻¹), (i, y) ∈ s}
  univ_sets := ⟨0, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨n, h⟩ h' => ⟨n, h.mono fun _ hi y hy => h' (hi y hy)⟩
  inter_sets := by
    rintro _ _ ⟨m, h⟩ ⟨n, h'⟩
    refine ⟨max m n, (h.and h').mono ?_⟩
    rintro i ⟨hi, hi'⟩ y hy
    have step (k : ℕ) (hk : k ≤ max m n) :=
      closedBall_subset_closedBall (inv_anti₀ (pow_pos (scaleBar_pos (a i)) k)
        (pow_le_pow_right₀ (one_le_scaleBar _) hk)) hy
    exact ⟨hi y (step _ (le_max_left ..)), hi' y (step _ (le_max_right ..))⟩

theorem eventually_micro {l : Filter ι} {a : ι → ℝ} {x : ι → E} {P : ι × E → Prop} :
    (∀ᶠ p in micro l a x, P p) ↔
      ∃ n : ℕ, ∀ᶠ i in l, ∀ y ∈ closedBall (x i) ((scaleBar (a i) ^ n)⁻¹), P (i, y) := Iff.rfl

end Micro

/-! ### Smooth estimates -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
         [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial control of an isomorphism and its inverse. -/
structure ModIso (A : ι → E →L[ℝ] F) : Prop where
  moderate : Moderate l a A
  invertible : ∀ᶠ i in l, (A i).IsInvertible
  moderate_inverse : Moderate l a (fun i => (A i).inverse)

/-- Pointwise moderate $C^k$ estimate in unscaled coordinates. With optional weight
to express e.g. an error estimate. See `CBound` for the underlying $C^k$ bound at a point. -/
structure TameJet (k : ℕ) (l : Filter ι) (a : ι → ℝ) (x : ι → E)
    (f : ι → E → F) (w : ι → ℝ := fun _ => 1) : Prop where
  bound : ∃ n : ℕ, ∀ᶠ i in l, CBound k (f i) (x i) (scaleBar (a i) ^ n * |w i|)

/-- Moderate $C^k$ estimate throughout a tube (radius a small inverse power of
the scale). With optional weight as in `TameJet`. -/
structure Tame (k : ℕ) (l : Filter ι) (a : ι → ℝ) (x : ι → E)
    (f : ι → E → F) (w : ι → ℝ := fun _ => 1) : Prop where
  jet_micro : TameJet k (micro l a x) (fun p => a p.1) Prod.snd
    (fun p => f p.1) (fun p => w p.1)

end OAI.MathematicalPhysics.NewtonianGravity.One
