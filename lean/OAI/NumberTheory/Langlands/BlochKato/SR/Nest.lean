module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tangent
public import OAI.Probability.Langlands.Cov.Scale

/-!
# Leakage comparison

SR §§31,45. A common comparison for boosting, probe leakage and activated
strip estimates. Use backward differences of the *joint* test along a
flat direction whose speed on one block is shifted by `-a`: the mixed
Lipschitz cost against a single out of the joint readings run at factor
`a` is controlled by exactly that speed. Compare to the supergradient,
use matrix compression along exact cancellation rows, and get an estimate
of the leakage of one tester in terms of two auxiliaries. No integration of
derivatives. All the parameter choices are explicit.

Here in units where one scalar word has squared thermal speed one.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Probability.Langlands.Cov

/-- Three groups: main block and two auxiliaries. -/
abbrev Prong (α β : Type) := α ⊕ β ⊕ β

variable {α β : Type}

def Prong.left : β → Prong α β := fun i => .inr (.inl i)
def Prong.right : β → Prong α β := fun i => .inr (.inr i)

def triad (x y z : ℝ) : Prong α β → ℝ :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun _ => z))

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Squared speed in a three-block direction. -/
def triples (α β : Type) [Fintype α] [Fintype β] (x y z : ℝ) : ℝ :=
  Fintype.card α * x ^ 2 + Fintype.card β * y ^ 2 + Fintype.card β * z ^ 2

def steer (F : Frame (Prong α β)) (x y z : ℝ) : Point (Prong α β) :=
  F • diag (triad x y z)

lemma Tangent.trident {F : Frame (Prong α β)} {W} {d J}
    (h : Tangent J d F W) {x y z : ℝ} {g : Point (Prong α β) → ℝ}
    (l : Lip (d * √(triples α β x y z)) (J-g)) {s} (hs : 0 ≤ s) :
    let E := d • 1 - W
    g (steer F (s*x) (s*y) (s*z)) - g (F • (1 : Point (Prong α β))) + s*d*
      (Fintype.card α * (x - x^2) + Fintype.card β * (y - y^2) + Fintype.card β * (z - z^2))
      ≤ s * (ink E Sum.inl * x + ink E Prong.left * y + ink E Prong.right * z) := by
  have v : ∑ i : Prong α β, triad x y z i ^ 2 = triples α β x y z := by
    simp [triad,triples,add_assoc]
  have e := h.spar g (triad x y z) (by rw [v]; exact l) hs
  rw [v, show s • (triad x y z : Prong α β → ℝ) = triad (s*x) (s*y) (s*z) by
    funext i; rcases i with _|(_|_) <;> rfl] at e

  simp [triad,triples,←Finset.sum_mul,steer,ink,Prong.left,Prong.right] at e ⊢
  linear_combination e

/-- Leakage comparison. Use with a cancellation row giving `compression`.
Below, in a displacement testing one group, the other groups may also move;
in application to split inputs their motion will not affect the reward. -/
lemma Tangent.compare {F : Frame (Prong α β)} {W} {d J}
    (h : Tangent J d F W) {a : ℝ} (ha : 1 < a)
    (compression : let E := d • 1 - W
      ink E Sum.inl ≤ (a/4 - 1) * (ink E Prong.left + ink E Prong.right))
    {g L R : Point (Prong α β) → ℝ}
    (gauge : Lip (d * √(triples α β (1/2) 1 1)) (J-g))
    (left : Lip (d * √(triples α β 1 (1-a) 1)) (J-L))
    (right : Lip (d * √(triples α β 1 1 (1-a))) (J-R))
    {u} (hu : 0 ≤ u) :
    let s := (a-1)⁻¹
    let o := F • (1 : Point (Prong α β))
    g (steer F u (2*u) (2*u)) - g o + u*d/2 * Fintype.card α ≤
      u * (a-1) * ((a*d * Fintype.card β - (L (steer F s (-1) s) - L o)) +
                   (a*d * Fintype.card β - (R (steer F s s (-1)) - R o))) := by
  intro s o
  have ap : 0 < a-1 := by linarith
  have hs : 0 ≤ s := (inv_pos.mpr ap).le
  have i : s*(a-1) = 1 := inv_mul_cancel₀ ap.ne'
  have j : s*(1-a) = -1 := by linarith
  have l := h.trident left hs
  have r := h.trident right hs

  have t := h.trident gauge (show 0 ≤ 2*u by linarith)
  have m := ink_nonneg h.room Sum.inl
  simp only [mul_one,j] at l r
  simp only [mul_one,show 2*u*(1/2) = u by ring] at t
  let I := ink (d • 1 - W) Sum.inl
  let S := ink (d • 1 - W) Prong.left + ink (d • 1 - W) Prong.right
  let C := Fintype.card β * (1-a-(1-a)^2)
  have w : 2*(I+S) ≤
      (a-1) * ((a*d * Fintype.card β - (L (steer F s (-1) s) - L o)) +
               (a*d * Fintype.card β - (R (steer F s s (-1)) - R o))) := by
    -- Two comparisons together, then compression.
    dsimp only [I,S,C,o]
    linear_combination (a-1)*l + (a-1)*r + 4*compression +
      (2*(I+S)-a*S-2*d*C)*i
  linear_combination t + u*w + u*m

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Center frames for three-way comparison

The three groups of readings use covariance frame
`exp(r)F, exp(s), exp(s)`, and the cancellation wire read off
the joint chart has complex matrix `[I, -A, -B]`.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cov

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def spread (r : ℝ) (F : Frame α) : Frame α where
  val := Real.exp r • (F : Matrix α α ℂ)
  inv := Real.exp (-r) • (F⁻¹ : Frame α).val
  val_inv := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ←Real.exp_add]; simp
  inv_val := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ←Real.exp_add]; simp

lemma spread_smul (F : Frame α) (r) (P : Point α) :
    spread r F • P = scale r (F • P) := by
  apply Point.ext
  simp only [Point.val_smul, spread, Matrix.conjTranspose_smul,
    star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, ←Real.exp_add, Cov.val_scale, two_mul]

def nest (β : Type) [Fintype β] [DecidableEq β]
    (r s : ℝ) (F : Frame α) : Frame (Prong α β) :=
  (spread r F).prod ((spread s 1).prod (spread s 1))

lemma steer_nest (r s) (F : Frame α) (x y z : ℝ) :
    steer (nest β r s F) x y z =
      (scale (r+x) (F • (1 : Point α))).prod ((scale (s+y) 1).prod (scale (s+z) 1)) := by
  have e : diag (triad x y z : Prong α β → ℝ) =
      (scale x 1).prod ((scale y 1).prod (scale z 1)) := by
    simp only [Cov.scale_one]
    apply Point.ext
    ext (i|i|i) (j|j|j) <;> simp [Point.val_prod,val_diag,Matrix.diagonal_apply,triad]
  rw [steer,nest,e,Cov.prod_smul_prod,Cov.prod_smul_prod]
  simp only [spread_smul,one_smul,←Cov.scale_smul,←Cov.scale_add,add_comm]

lemma nest_origin (r s) (F : Frame α) :
    nest β r s F • (1 : Point (Prong α β)) =
      (scale r (F • (1 : Point α))).prod ((scale s 1).prod (scale s 1)) := by
  simpa only [steer, add_zero, show triad 0 0 0 = (0 : Prong α β → ℝ) by
    funext i; rcases i with _|(_|_) <;> rfl, diag_zero] using steer_nest (β := β) r s F 0 0 0

def claws {R : Type} [Ring R] (A B : Matrix α β R) :
    Matrix α (Prong α β) R :=
  Matrix.fromCols 1 (Matrix.fromCols (-A) (-B))

def whisk (F : Frame α) (t : ℝ) (A : Matrix α β ℂ) :=
  Real.exp t • ((F⁻¹ : Frame α).val * A)

lemma whisk_eq (F : Frame α) (r s) (A B : Matrix α β ℂ) :
    sel Sum.inl =
      (spread (-r) F⁻¹).val * (claws A B * (nest β r s F).val) +
      (whisk F (s-r) A * sel Prong.left + whisk F (s-r) B * sel Prong.right) := by
  have h : (spread (-r) F⁻¹).val * (claws A B * (nest β r s F).val)
      = claws (whisk F (s-r) A) (whisk F (s-r) B) := by
    simp only [nest, Frame.coe_prod, claws, Matrix.fromCols_mul_fromBlocks,
      Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_fromCols]
    simp [spread,smul_smul,←Real.exp_add, whisk,sub_eq_add_neg]
  rw [h]
  ext i (j|j|j) <;> simp [sel,Matrix.one_apply,claws,Prong.left,Prong.right,Matrix.mul_apply]

/-- Fixed amplification for auxiliaries given bound on whisker norm. -/
def amplify (C : ℝ) : ℝ := 4*(1+2*C^2)

lemma one_lt_amplify (C : ℝ) : 1 < amplify C := by
  unfold amplify
  nlinarith [sq_nonneg C]

lemma whisk_compress {F : Frame α} {r s} {A B : Matrix α β ℂ}
    {E : Herm (Prong α β)} (h : E.val.PosSemidef)
    (c : let M := claws A B * (nest β r s F).val
      (-(M * E.val * Mᴴ)).PosSemidef)
    {C} (l : ‖whisk F (s-r) A‖ ≤ C) (r' : ‖whisk F (s-r) B‖ ≤ C) :
    ink E Sum.inl ≤ (amplify C/4 - 1) * (ink E Prong.left + ink E Prong.right) := by
  have L := ink_nonneg h Prong.left
  have R := ink_nonneg h Prong.right
  rw [amplify]
  linear_combination (pinch h c _ (whisk_eq F r s A B)) +
    2*ink E Prong.left * pow_le_pow_left₀ (norm_nonneg _) l 2 +
    2*ink E Prong.right * pow_le_pow_left₀ (norm_nonneg _) r' 2

end OAI.NumberTheory.Langlands.BlochKato.SR
