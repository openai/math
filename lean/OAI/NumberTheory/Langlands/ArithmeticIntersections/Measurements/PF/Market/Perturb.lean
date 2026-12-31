module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Subgradient certificate for comparisons with packet letters

A `Link` between dilation families over a measured prime set E, with
an auxiliary record extension `rec` (also a dilation family, ordinarily)
and a budget `fee`.

Basic example: a Compatible pair at #E is Linked for any record
extension with zero budget. More generally, Linked says we can
apply Compare after small "responsive" perturbations.

For N:stat the intended use is that the dilation families give
the sensors with their scores plus background (but don't include
horizontal branch tests); perturb via score motion and intercept
motion. `Calibrated` says sensitivity vectors satisfying crude
constraints admit a total cost <= fee, i.e., we can afford to
perturb to first order and compare back to the measurement.

`Link` allows a packet application with arbitrary bystander probes:
it makes no reference to *their* sensitivity. In particular it
doesn't see how far away packet signals are held, or any choices of
packet heights or rewards.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
namespace Market

open Filter
open scoped Topology

variable {N X : Type} [Finite X] {B : Samples N} (M : Market B)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Allowed slopes for budgeting. First the upper fee bound: if the
motion is free after a shift by c, we may not charge a higher fee than c.
Then a lower bound on motion of the *rec-extended* family, with a loss
tol: cf. the subgradient condition with Δ. -/
structure Slope (x : V → B.Pack X) (rec : B.Pack X) (tol : ℝ) (l : V →ₗ[ℝ] ℝ) : Prop where
  robust (v) (c : ℝ) : x v ≤ B.shift (x 0) c → l v ≤ c
  stat (v) : M.Regular (x v) →
    B.price (x 0 * rec) + l v ≤ B.price (x v * rec) + tol

structure Calibrated (E : Finset Nat.Primes) (P Q rec : B.Pack X)
    (tol fee : ℝ) (x : V → B.Pack X) : Prop where
  zero : x 0 = P
  blend (w : Weight Bool) (v : Bool → V) :
    B.Blend w (x (w.bary v)) (fun i => x (v i))
  regular (v : V) : ∀ᶠ t in 𝓝[≥] (0 : ℝ), M.Regular (x (t • v))
  calibrate : ⊥ < B.price (x 0 * rec) →
    ∀ l : V →ₗ[ℝ] ℝ, M.Slope x rec tol l →
      ∀ ε : ℝ, 0 < ε → ∃ d, M.Compare E (fun δ => x (δ • d)) Q (fee + l d + ε)

end

def flag (E : Finset Nat.Primes) (p : Nat.Primes) : ℝ :=
  if p ∈ E then 1 else 0

/-- Perturbation certificate for a stat budget `fee` with record extension
`rec` and tolerated record cost Δ, based on E. -/
structure Link (E : Finset Nat.Primes) (P Q rec : ℝ → B.Pack X) (Δ fee : ℝ) : Prop where
  left : M.Dil P
  right : M.Dil Q
  certified (E' : Finset Nat.Primes) : E.Nonempty → E ⊆ E' →
    let b : ℝ := E.card / (E'.card : ℝ)
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (x : V → B.Pack X),
      M.Calibrated E' (P b) (B.mix fun p => Q (flag E p)) (rec b) (b * Δ) fee x

lemma flag_nn (E : Finset Nat.Primes) (p) : 0 ≤ flag E p := by
  unfold flag
  split <;> norm_num

lemma sum_flag {E E' : Finset Nat.Primes} (h : E ⊆ E') : ∑ p ∈ E', flag E p = E.card := by
  unfold flag
  rw [← Finset.sum_filter]
  have he : {p ∈ E' | p ∈ E} = E := by ext p; simpa using (@h p)
  simp [he]

variable {M} [VerticalSystem] [Nontrivial N] [M.Law]
variable {E : Finset Nat.Primes}

lemma calibrated_const {P Q rec : B.Pack X} {fee tol : ℝ} (hp : M.Regular P)
    (h : M.Compare E (fun _ => P) Q fee) :
    M.Calibrated E P Q rec tol fee (fun _ : ℝ => P) where
  zero := rfl
  blend _ _ := B.blend_const _ P
  regular _ := Eventually.of_forall fun _ => hp
  calibrate _ l _ _ hε := ⟨0, h.mono .rfl (fun _ _ => le_rfl) (by simpa using hε.le)⟩

lemma Compatible.link {P Q rec : ℝ → B.Pack X} {Δ : ℝ}
    (h : M.Compatible E.card P Q) : M.Link E P Q rec Δ 0 where
  left := h.left
  right := h.right
  certified E' he hee :=
    ⟨ℝ, inferInstance, inferInstance, _, calibrated_const (h.left.regular (by positivity))
      (h.compare E' (flag E) (he.mono hee) (fun _ _ => flag_nn ..) (sum_flag hee))⟩

end Market
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
