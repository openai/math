module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till.Red

/-!
# Payable cokernel and kernel criteria
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till

open Function

variable {R : Type} [Ring R]

variable {U V W : Type}
  [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
variable {I J L S : Type} [Fintype I] [Fintype J] [Fintype L] [Ring S]

private def turn (M : Matrix I J (Module.End R W)) (x : J → W) (i : I) : W :=
  ∑ j, M i j (x j)

omit [Fintype I] in
private theorem turn_sum (M : L → Matrix I J (Module.End R W)) (x : J → W) (i : I) :
    turn (∑ l, M l) x i = ∑ l, turn (M l) x i := by
  simp only [turn, Matrix.sum_apply, LinearMap.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype I] in
private theorem turn_mul (M : Matrix I J (Module.End R W)) (N : Matrix J L (Module.End R W)) (x : L → W) :
    turn (M * N) x = turn M (turn N x) := by
  funext i
  simp only [turn, Matrix.mul_apply, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  rw [Finset.sum_comm]

variable [DecidableEq I]

private theorem turn_one (x : I → W) : turn (1 : Matrix I I (Module.End R W)) x = x := by
  funext i
  unfold turn
  simp [Matrix.one_apply, apply_ite, ite_apply]


private theorem unit_turn {M : Matrix I I (Module.End R W)} (h : IsUnit M) :
    Bijective (turn M) := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨(show LeftInverse (turn m⁻¹.val) (turn m.val) from
    fun _ => by rw [← turn_mul, Units.inv_mul, turn_one]).injective,
    fun x => ⟨turn m⁻¹.val x, by rw [← turn_mul, Units.mul_inv, turn_one]⟩⟩

variable {B red : Module.End R W → Prop} (h : Till B red)
    (φ : S →+* Module.End R W) (hφ : ∀ s, B (φ s))
    (m : L → Matrix I J S) (n : L → Matrix J I S)
    (e : ∑ l, m l * n l = 1)
    (c : W ≃ₗ[R] V)

include h hφ e

/-- If the samples of a matrix are close to a generating family, then the matrix
is surjective. -/
theorem generates (p : I → J → U →ₗ[R] V)
    (feed : ∀ l, ∃ f : W →ₗ[R] U, ∀ i j, red
      (c.symm.toLinearMap ∘ₗ p i j ∘ₗ f - φ (m l i j))) (v : I → V) :
    ∃ u : J → U, ∀ i, ∑ j, p i j (u j) = v i := by
  choose f hf using feed
  let M l := Matrix.of fun i j => c.symm.toLinearMap ∘ₗ p i j ∘ₗ f l
  obtain ⟨w,hw⟩ := (unit_turn (h.perturb_left φ hφ m n e M hf)).2 (fun i => c.symm (v i))
  let y l := turn ((n l).map φ) w
  refine ⟨fun j => ∑ l, f l (y l j), fun i => ?_⟩
  apply c.symm.injective
  have hi := congrFun hw i
  rw [turn_sum] at hi
  simp_rw [turn_mul] at hi
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact hi

/-- If the samples of a matrix are close to a detecting family, then the matrix
is injective. -/
theorem detects (p : J → I → V →ₗ[R] U)
    (see : ∀ l, ∃ f : U →ₗ[R] W, ∀ j i, red
      (f ∘ₗ p j i ∘ₗ c.toLinearMap - φ (n l j i)))
    (v : I → V) (hv : ∀ j, ∑ i, p j i (v i) = 0) :
    v = 0 := by
  choose f hf using see
  let N l := Matrix.of fun j i => f l ∘ₗ p j i ∘ₗ c.toLinearMap
  let w i := c.symm (v i)
  have tz l : turn (N l) w = 0 := by
    funext j
    simpa [turn, N, w] using congrArg (f l) (hv j)
  have hw : w = 0 := by
    apply (unit_turn (h.perturb_right φ hφ m n e N hf)).1
    funext i
    rw [turn_sum]
    simp_rw [turn_mul, tz]
    simp [turn]
  funext i
  simpa [w] using congrFun hw i

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Till
