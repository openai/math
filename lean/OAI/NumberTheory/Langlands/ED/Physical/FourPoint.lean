module

public import OAI.NumberTheory.Langlands.ED.Physical.Voyager
public import OAI.NumberTheory.Langlands.ED.Amplify.Arena
import OAI.NumberTheory.Langlands.ED.Physical.Gyro

/-!
# Voyager labels give tangent normalization on all Hermitian-width contraction data

P2 §40, fc:probes:contractions (tangent clause) / fc:probes:available.
We show that Voyager families induce Hermitian pairings, linear in the
first variable with the fixed Gaussian convention, even on arbitrary
polynomials as in fc:probes:contract (Hermitian widths). Only a couple of
splitting identities with at most three fresh tests enter.

The key step is to recover one anomalous channel by permuting fresh tests
in a fourth derivative. This repeats the swap argument of `Amplify.Minor`;
the test cycles are used via the orientation calculus of Physical.Focus etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Physical.FourPoint

open ArithmeticIntersections Amplify
open scoped ComplexConjugate

variable {d : Type} {B : Set Labels}

local notation "a₀" => axis false
local notation "b₀" => axis true

/-- In addition to the tangent law (second field) we record the complex
component, to make the agreement with the edge operator transparent. -/
structure Measures (P : MP d) (Q : B → MP (Bool ⊕ d))
    (H : (d → ℂ) → (d → ℂ) → Label) : Prop where
  add (x x' y) :
    H (x + x') y = ⟨(H x y).z + (H x' y).z, (H x y).w + (H x' y).w⟩
  smul (c : ℂ) (x y) : H (c • x) y = Label.mk c 0 * H x y
  swap (x y) : H y x = star (H x y)
  z (x y) : (H x y).z = dxy x y P 0
  read (q : B) (x y) : shot x y (Q q) = (q.val.val * H x y).halo

-- The anomalous channel of a shot.
private def ray (P : MP (Bool ⊕ d)) (x y : d → ℂ) : ℂ :=
  dxy (leftRow b₀) (rightRow y) (dxy (leftRow a₀) (rightRow x) P) 0

/-- j, the third of the four basis labels. -/
def pole : Labels := ⟨⟨0, -1⟩, by simp [Label.Unit]⟩

-- Same as Height.Minor's private dxy_flip.
private lemma twist {P : MP d} (h : Rect P) (a b c r x y z w : d → ℂ) :
    dxy a x (dxy b y (dxy c z (dxy r w P))) =
      dxy c x (dxy r y (dxy a z (dxy b w P))) := by
  rw [dxy_comm b y _ c, dxy_comm r y _ a,
    ((h.deriv _ _).deriv _ _).dxy_swap_left a, h.dxy_swap_left b,
    dxy_neg, dxy_neg, neg_neg]

variable [Fintype d] [Division] {R : Arith}

/-- Fragment of consistent extensions in complexified notation.
`P` is on the old marks; `Q q` corresponds to adjoining a fresh test from `B`
(ordered to put the test marks first). In `triple`, `W` and `W'`
correspond to adjoining three fresh tests; they are presented in two
different orders to readily say two different splits. All widths are
centered so as to evaluate at the origin.
-/
structure Stock (s : Scalar R) (t : Tests R) (P : MP d)
    (Q : B → MP (Bool ⊕ d)) : Prop where
  rect : Rect P
  real : RealPoly P
  rect₁ (q) : Rect (Q q)
  real₁ (q) : RealPoly (Q q)
  split (q : B) : PolySplit (t q).rk P (Q q)
  triple (q r p : B) : ∃ W W', Rect W ∧ Relabel Amplify.flip W W' ∧
    PolySplit (pair s (t q) (t r)).rk (Q p) W ∧
    PolySplit (pair s (t p) (t r)).rk (Q q) W'

variable {s : Scalar R} {t : Tests R} {P : MP d} {Q : B → MP (Bool ⊕ d)}

-- Split the fourth derivative two ways.
private lemma exchange (h : Stock s t P Q) (q r p : B) (x y : d → ℂ) :
    ray (pair s (t q) (t r)).rk a₀ b₀ * ray (Q p) x y =
      ray (pair s (t p) (t r)).rk a₀ b₀ * ray (Q q) x y := by
  obtain ⟨W, W', rect, relabel, left, right⟩ := h.triple q r p
  unfold ray
  rw [← ((((left.right _ _).right _ _).left _ _).left _ _).zero,
    twist rect, ((((relabel.deriv _ _).deriv _ _).deriv _ _).deriv _ _).zero]
  simp only [flip_ll, flip_lr, flip_rl, flip_rr]
  exact ((((right.right _ _).right _ _).left _ _).left _ _).zero

variable [Division.Laws] [PencilExtension.{0}] [R.Coherent] [AnomalyAPI]
variable (v : s.Valid) (a : Voyager s t)
include v a

-- Calibration on test pairs, independent of the residual phase.
private lemma calibration (q r : Labels) :
    ray (pair s (t q) (t r)).rk a₀ b₀ = -q.val.w * conj r.val.w := by
  let f := heading s t
  let T (p) := {beam t p with q := f p}
  have dir (p) : T p ∈ Directed s := ⟨a.test p, rfl⟩
  have z (p) : (f p).z = p.val.z :=
    (glance_read v (a.test p) _ _).symm.trans (a.norm p)
  let p : Labels := ⟨q.val * r.val, (unit_iff _).mpr (by
    rw [quat_mul, norm_mul, norm_label, norm_label, one_mul])⟩
  have m : f p = f q * f r := by
    have a' : Armada s t := ⟨a.test, a.cycles⟩
    obtain ⟨u, mul, map⟩ := (a'.preserves v).multiplicative
    apply quat.injective
    dsimp only [f]
    rw [quat_mul, ← map, ← map, ← map, ← mul, ← quat_mul]
  have e : (f q).z * (f r).z - (f q).w * conj (f r).w =
      q.val.z * r.val.z - q.val.w * conj r.val.w := by
    change (f q * f r).z = p.val.z
    rw [← m, z]
  rw [z, z] at e
  calc
    _ = -(f q).w * conj (f r).w :=
      (directed_burning v (fun _ => id) (dir q)).openGate (T r) (dir r)
    _ = _ := by rw [neg_mul, sub_right_inj.mp e, neg_mul]

/-- Voyager families give tangent-normalized Hermitian couplings. -/
theorem normalized (hB : pole ∈ B) (h : Stock s t P Q) : ∃ H, Measures P Q H := by
  let j : B := ⟨pole, hB⟩
  let H (x y) : Label := ⟨dxy x y P 0, -conj (ray (Q j) x y)⟩
  refine ⟨H, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro x x' y
    dsimp only [H, ray]
    rw [h.rect.dxy_add_left, rightRow_add, (h.rect₁ _).dxy_add_right, dxy_add,
      Pi.add_apply, Pi.add_apply, map_add, neg_add]
  · intro c x y
    change _ = Label.mk (c * (H x y).z - 0 * _) (c * (H x y).w + 0 * _)
    dsimp only [H, ray]
    rw [zero_mul, zero_mul, sub_zero, add_zero, h.rect.dxy_smul_left, rightRow_smul,
      (h.rect₁ _).dxy_smul_right, dxy_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, starRingEnd_self_apply, mul_neg]
  · intro x y
    change _ = Label.mk (conj (H x y).z) (-(H x y).w)
    dsimp only [H, ray]
    rw [h.real.conj_dxy (star_zero _), (h.rect₁ _).dxy_swap_right, Pi.neg_apply, map_neg]
  · intro q x y
    rw [← one_mul (((q.val.val * H x y).halo : ℝ) : ℂ), ← Complex.ofReal_one]
    apply fold_halo _ _ _ _ _ _ _ (h.real₁ q)
    · have e := (exchange h q j j x y).symm
      rw [calibration v a, calibration v a] at e
      rw [Complex.ofReal_one, one_mul]
      change ray (Q q) x y = q.val.val.w * conj (-conj _)
      apply neg_injective
      rw [map_neg, starRingEnd_self_apply, mul_neg, neg_neg]
      simpa only [j, pole, map_neg, map_one, neg_neg, mul_neg, neg_mul, one_mul, mul_one] using e
    · rw [(h.rect₁ _).dxy_swap_right, Pi.neg_apply,
        (((h.split q).right _ _).left _ _).zero, a.norm, Complex.ofReal_one, one_mul]

end OAI.NumberTheory.Langlands.ED.Physical.FourPoint
