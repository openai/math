module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Ideal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Duplicate

/-!
# The linearized path-square

This operator preserves length, and has a particularly simple action on a
product of identical length-one inputs (modulo greater length). The proof
uses a two-sided variation, inserting an extra input in the middle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {a b c : X}
  {R : Type*} [CommRing R] {d e m n : ℕ}


def sandwichLoop (p : Arc a a) : P R d a a →ₗ[R] P R d a a :=
  (comp.flip (cls R d p)).comp (comp (cls R d p))

lemma sandwichLoop_apply (p : Arc a a) (x : P R d a a) :
    sandwichLoop p x = cls R d p * x * cls R d p := rfl

lemma sandwichLoop_step (g p : Arc a a) (x : P R d a a) :
    sandwichLoop (g.trans p) x - sandwichLoop p x =
      (cls R d g - 1) * sandwichLoop p (x * cls R d g)
        + sandwichLoop p (x * (cls R d g - 1)) := by
  rw [mul_sub, mul_one, map_sub, sub_mul, one_mul]
  simp only [sandwichLoop_apply, ← comp_cls, ← mul_def, mul_assoc]
  abel

private lemma sandwichLoop_diff (l : List (Arc a a)) (p : Arc a a)
    {x : P R d a a} (hx : x ∈ length m) :
    diff sandwichLoop l p x ∈ length (l.length+m) := by
  induction l generalizing x m with
  | nil =>
    simpa [diff, sandwichLoop_apply] using
      mul_length (mul_length (show cls R d p ∈ length 0 from trivial) hx)
        (show cls R d p ∈ length 0 from trivial)
  | cons g l ih =>
    rw [diff]
    let T : (P R d a a →ₗ[R] P R d a a) →ₗ[R] P R d a a :=
      (comp (cls R d g - 1)).comp (LinearMap.applyₗ (x * cls R d g)) +
        LinearMap.applyₗ (x * (cls R d g - 1))
    change LinearMap.applyₗ x (diff _ l p) ∈ _
    rw [← diff_post]
    rw [show (fun p => LinearMap.applyₗ x
      (sandwichLoop (g.trans p) - sandwichLoop p)) = fun p => T (sandwichLoop p)
      from funext fun p => sandwichLoop_step g p x, diff_post]
    dsimp [T]
    apply add_mem
    · simpa [add_comm, add_left_comm, add_assoc, mul_def] using
        mul_length (cls_sub_one g)
          (ih (mul_length hx (show cls R d g ∈ length 0 from trivial)))
    · simpa [add_right_comm, ← add_assoc] using ih (mul_length hx (cls_sub_one g))

def sandwich : P R d a a →ₗ[R] P R d a a →ₗ[R] P R d a a :=
  lift R d sandwichLoop (by
    intro l hl p
    refine LinearMap.ext fun x => ?_
    have := sandwichLoop_diff l p (show x ∈ length 0 from trivial)
    simpa [hl, length_end] using this)

lemma sandwich_cls (p : Arc a a) (x : P R d a a) :
    sandwich (cls R d p) x = cls R d p * x * cls R d p := by
  rw [sandwich, lift_cls, sandwichLoop_apply]

lemma sandwich_length {x y : P R d a a} (hx : x ∈ length m) (hy : y ∈ length n) :
    sandwich x y ∈ length (m+n) := by
  let F := (length (m+n) : Submodule R (P R d a a)).mkQ.comp (LinearMap.applyₗ y (R := R))
  let f := F.comp sandwich
  have h : f x = 0 := length_killed f (by
    intro l hl p
    simp only [f, LinearMap.comp_apply, sandwich, lift_cls]
    rw [diff_post]
    simpa [F, hl] using sandwichLoop_diff l p hy) x hx
  simpa [f,F] using h

lemma sandwich_diff (g : Arc a a) (y z : P R d a a) :
    sandwich ((cls R d g - 1) * y) z =
      (cls R d g - 1) * sandwich y (z * cls R d g)
        + sandwich y (z * (cls R d g - 1)) := by
  induction y with
  | cls p =>
    rw [sub_mul, one_mul, mul_def, comp_cls]
    simpa [sandwich] using sandwichLoop_step g p z
  | zero => simp
  | add y y' h h' =>
    rw [mul_add, map_add, LinearMap.add_apply, h, h']
    simp only [map_add, LinearMap.add_apply, mul_add]
    abel
  | smul _ _ h => simp [h, smul_add]

lemma sandwich_step {x y z : P R d a a}
    (hx : x ∈ length 1) (hy : y ∈ length m) (hz : z ∈ length n) :
    sandwich (x * y) z - (x * sandwich y z + sandwich y (z * x))
      ∈ length (m+n+2) := by
  let t : P R d a a →ₗ[R] P R d a a :=
    (sandwich.flip z).comp (comp.flip y) -
      (comp.flip (sandwich y z) + (sandwich y).comp (comp z))
  suffices h : length 1 ≤ (length (m+n+2)).comap t from h hx
  rw [span_length_one, Submodule.span_le]
  rintro _ ⟨g,rfl⟩
  let u := cls R d g - 1
  change sandwich (u * y) z - (u * sandwich y z + sandwich y (z * u)) ∈ length (m+n+2)
  have h : z * cls R d g - z = z * u := by simp [u, mul_sub]
  unfold u
  rw [sandwich_diff, add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, h]
  rw [show m+n+2 = 1+(m+(n+1)) by omega]
  exact mul_length (cls_sub_one g)
    (sandwich_length hy (mul_length hz (cls_sub_one g)))

lemma sandwich_pow {x : P R d a a} (hx : x ∈ length 1) (m n : ℕ) :
    sandwich (x^m) (x^n) - (2:R)^m • x^(m+n) ∈ length (m+n+1) := by
  induction m generalizing n with
  | zero => rw [pow_zero, ← cls_refl, sandwich_cls, cls_refl]; simp
  | succ m ih =>
    rw [pow_succ' x m]
    have h := sandwich_step hx (pow_length hx m) (pow_length hx n)
    have h₁ := mul_length hx (ih n)
    have h₂ := ih (n+1)
    rw [← pow_succ] at h
    rw [show m+n+2 = m.succ+n+1 by omega] at h
    rw [mul_sub, mul_smul_comm, ← pow_succ',
      show 1+(m+n+1) = m.succ+n+1 by omega,
      show m+n+1 = m.succ+n by omega] at h₁
    rw [show m+(n+1) = m.succ+n by omega] at h₂
    rw [pow_succ' (2:R), two_mul, add_smul]
    convert add_mem h (add_mem h₁ h₂) using 1
    abel

/-- Send a loop to its square, extended linearly. -/
def square : P R d a a →ₗ[R] P R d a a :=
  sandwich.flip 1

@[simp] lemma square_cls (g : Arc a a) :
    square (cls R d g) = cls R d (g.trans g) := by
  change sandwich _ 1 = _
  rw [sandwich_cls, mul_one, mul_def, comp_cls]

lemma square_length {x : P R d a a} (hx : x ∈ length m) :
    square x ∈ length m :=
  sandwich_length hx (show (1 : P R d a a) ∈ length 0 from trivial)

lemma square_pow {x : P R d a a} (hx : x ∈ length 1) (n : ℕ) :
    square (x^n) - (2:R)^n • x^n ∈ length (n+1) := by
  simpa [square] using sandwich_pow hx n 0

lemma square_trunc (x : P R (d+d) a a) :
    square (trunc (Nat.le_add_right d d) x) =
      TensorProduct.lift comp (duplicate d d x) := by
  induction x <;> simp_all

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
