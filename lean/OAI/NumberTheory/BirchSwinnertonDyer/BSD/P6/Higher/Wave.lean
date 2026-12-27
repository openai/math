module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Wave sums: exponential-polynomial calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Module Function

/-!
We use shift generalized eigenspaces, not explicit formulas for the polynomials.
-/

def shift : End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Single frequency with polynomial modulation. -/
def Tone (z : ℂ) (f : ℕ → ℂ) : Prop :=
  f ∈ shift.maxGenEigenspace z

variable {z w : ℂ} {f g : ℕ → ℂ}

private theorem step (h : Tone z (shift f - z • f)) : Tone z f := by
  rw [Tone, End.mem_maxGenEigenspace] at *
  obtain ⟨n,h⟩ := h
  exact ⟨n+1, by rw [pow_succ]; exact h⟩

theorem inductionTone {P : (ℕ → ℂ) → Prop} (h : Tone z f)
    (zero : P 0) (back : ∀ f, Tone z (shift f - z • f) → P (shift f - z • f) → P f) :
    P f := by
  rw [Tone, End.mem_maxGenEigenspace] at h
  obtain ⟨n,h⟩ := h
  induction n generalizing f with
  | zero => simpa [show f = 0 by simpa using h] using zero
  | succ n ih =>
    rw [pow_succ] at h
    exact back f ((shift.mem_maxGenEigenspace ..).mpr ⟨n,h⟩) (ih h)

namespace Tone

theorem zero : Tone z 0 := Submodule.zero_mem _

theorem add (h : Tone z f) (k : Tone z g) : Tone z (f+g) :=
  (shift.maxGenEigenspace z).add_mem h k

theorem smul (h : Tone z f) (a : ℂ) : Tone z (a • f) :=
  (shift.maxGenEigenspace z).smul_mem a h

theorem const (a : ℂ) : Tone 1 (fun _ => a) := by
  apply step
  change Tone 1 ((fun _ => a) - _)
  simpa using zero (z := 1)

@[simp] theorem shift_apply (f : ℕ → ℂ) (n) : shift f n = f (n+1) := rfl

theorem mul (h : Tone z f) (k : Tone w g) : Tone (z*w) (f*g) := by
  refine inductionTone (P := fun f => ∀ ⦃g⦄, Tone w g → Tone (z*w) (f*g)) h
    (fun g _ => by rw [zero_mul]; exact zero) ?_ k
  intro f _ ih g hg
  refine inductionTone (P := fun g => Tone (z*w) (f*g)) hg (by rw [mul_zero]; exact zero) ?_
  intro g hk hg
  apply step
  have he : shift (f*g) - (z*w) • (f*g) =
      (shift f - z • f) * (shift g - w • g) +
      z • (f * (shift g - w • g)) +
      w • ((shift f - z • f) * g) := by
    ext n : 1
    simp; ring
  rw [he]
  exact ((ih hk).add (hg.smul _)).add ((ih (step hk)).smul _)

theorem dilate (h : Tone z f) (d : ℕ) : Tone (z^d) (fun n => f (d*n)) := by
  suffices ∀ a, Tone (z^d) (fun n => f (d*n+a)) by simpa using this 0
  refine inductionTone (P := fun f => ∀ a, Tone (z^d) (fun n => f (d*n+a))) h
    (fun _ => zero) ?_
  intro f _ ih a
  have aux (t : ℕ) : Tone (z^d) (fun n => f (d*n+a+t) - (z^t) * f (d*n+a)) := by
    induction t with
    | zero =>
      simp; exact zero
    | succ t ht =>
      convert (ih (a+t)).add (ht.smul z) using 1
      ext n : 1
      simp [add_assoc,pow_succ]; ring
  apply step
  convert aux d using 1
  ext n : 1
  simp [mul_add,add_right_comm]

end Tone

/-- A wave sum with frequency restriction. Frequency zero (as a complex number, not weight)
is never allowed in our uses, so we define it away. -/
inductive Wave (p : ℂ → Prop) : (ℕ → ℂ) → Prop where
  | zero : Wave p (fun _ => 0)
  | tone {z : ℂ} {f : ℕ → ℂ} (hne : z ≠ 0) (hp : p z) (h : Tone z f) : Wave p f
  | add {f g : ℕ → ℂ} (h : Wave p f) (k : Wave p g) : Wave p (fun n => f n + g n)

variable {p q r : ℂ → Prop}

namespace Wave

theorem mono (h : Wave p f) (e : ∀ z, z ≠ 0 → p z → q z) : Wave q f := by
  induction h with
  | zero => exact zero
  | tone h hp ht => exact tone h (e _ h hp) ht
  | add _ _ a b => exact a.add b

theorem any (h : Wave p f) : Wave (fun _ => True) f := h.mono fun _ _ _ => trivial

theorem const (a : ℂ) (hp : p 1) : Wave p (fun _ => a) :=
  .tone one_ne_zero hp (.const a)

theorem mul (h : Wave p f) (k : Wave q g)
    (e : ∀ z w, z ≠ 0 → w ≠ 0 → p z → q w → r (z*w)) : Wave r (fun n => f n * g n) := by
  induction h with
  | zero => simp; exact zero
  | add _ _ a b => simpa only [add_mul] using a.add b
  | tone hz hp hf =>
    induction k with
    | zero => simp; exact zero
    | add _ _ a b => simpa only [mul_add] using a.add b
    | tone hw hq hg =>
      exact tone (mul_ne_zero hz hw) (e _ _ hz hw hp hq) (hf.mul hg)

theorem smul (h : Wave p f) (a : ℂ) : Wave p (fun n => a * f n) :=
  (const a (p := (· = 1)) rfl).mul h (by rintro _ _ _ _ rfl; simp)

theorem neg (h : Wave p f) : Wave p (fun n => -f n) := by simpa using h.smul (-1)

theorem sum {ι : Type*} {F : ι → ℕ → ℂ} (s : Finset ι)
    (h : ∀ i, Wave p (F i)) : Wave p (fun n => ∑ i ∈ s, F i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact zero
  | @insert i s hi ih => simpa [hi] using (h i).add ih

theorem dilate (h : Wave p f) (d : ℕ) (e : ∀ z, z ≠ 0 → p z → q (z^d)) :
    Wave q (fun n => f (d*n)) := by
  induction h with
  | zero => exact zero
  | tone hz hp hf => exact tone (pow_ne_zero d hz) (e _ hz hp) (hf.dilate d)
  | add _ _ a b => exact a.add b

end Wave

theorem exists_listener (a : ℂ → ℂ) :
    ∃ m : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ z f, Tone z f → m f = a z * f 0 := by
  let S := shift.maxGenEigenspace
  obtain ⟨r,hr⟩ := (DirectSum.coeLinearMap S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr shift.independent_maxGenEigenspace.dfinsupp_lsum_injective)
  let e (z : ℂ) : S z →ₗ[ℂ] ℂ := a z • (LinearMap.proj 0 ∘ₗ (S z).subtype)
  refine ⟨DirectSum.toModule ℂ ℂ ℂ e ∘ₗ r, fun z f h => ?_⟩
  have he : r f = DirectSum.lof ℂ ℂ (fun z => S z) z ⟨f,h⟩ := by
    simpa using DFunLike.congr_fun hr (DirectSum.lof ℂ ℂ (fun z => S z) z ⟨f,h⟩)
  rw [LinearMap.comp_apply, he, DirectSum.toModule_lof]
  rfl

/-- Linear functional on sequences: frequency multiplier, then evaluate at zero.
Arbitrarily extended from finite sums of generalized eigenvectors. -/
def listen (a : ℂ → ℂ) : (ℕ → ℂ) →ₗ[ℂ] ℂ :=
  (exists_listener a).choose

theorem Tone.listen_eq (h : Tone z f) (a) :
    listen a f = a z * f 0 :=
  (exists_listener a).choose_spec z f h

theorem listen_add (a) (f g : ℕ → ℂ) :
    listen a (fun n => f n + g n) = listen a f + listen a g :=
  map_add ..

theorem listen_mul (a) (c : ℂ) (f : ℕ → ℂ) :
    listen a (fun n => c * f n) = c * listen a f :=
  map_smul _ c _

theorem Wave.listen_eq (h : Wave p f) {a c} (e : ∀ z, z ≠ 0 → p z → a z = c) :
    listen a f = c * f 0 := by
  induction h with
  | zero =>
    rw [mul_zero]; exact map_zero _
  | tone hz hp ht => rw [ht.listen_eq,e _ hz hp]
  | add _ _ h k => rw [listen_add,h,k,mul_add]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem tone_pow (A : End ℂ M) (e : M →ₗ[ℂ] ℂ) {x} (h : x ∈ A.maxGenEigenspace z) :
    Tone z (fun n => e ((A^n) x)) := by
  rw [End.mem_maxGenEigenspace] at h
  obtain ⟨n,h⟩ := h
  induction n generalizing x with
  | zero =>
    simp [show x = 0 by simpa using h]
    exact Tone.zero
  | succ n ih =>
    apply step
    rw [pow_succ, End.mul_apply] at h
    convert ih h using 1
    ext k : 1
    simp [pow_succ]

variable [FiniteDimensional ℂ M]

@[elab_as_elim]
theorem genInduction (A : End ℂ M) {motive : M → Prop} (x : M)
    (gen : ∀ z, A.HasEigenvalue z → ∀ y ∈ A.maxGenEigenspace z, motive y)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine Submodule.iSup_induction (motive := motive) A.maxGenEigenspace
    (by rw [A.iSup_maxGenEigenspace_eq_top]; exact trivial) ?_ zero add
  intro z y h
  by_cases hy : y = 0
  · exact hy ▸ zero
  refine gen z (End.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ M) ?_) y h
  rw [A.maxGenEigenspace_eq_genEigenspace_finrank] at h
  intro hn
  rw [hn] at h
  exact hy h

omit [FiniteDimensional ℂ M] in
theorem eigen_ne_zero {A : End ℂ M} (h : Injective A) (hz : A.HasEigenvalue z) :
    z ≠ 0 := by
  rintro rfl
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  exact hx.2 (h (by rw [hx.apply_eq_smul,zero_smul,map_zero]))

theorem wave_pow {A : End ℂ M} (h : Injective A) (e : M →ₗ[ℂ] ℂ) (x : M) :
    Wave A.HasEigenvalue (fun n => e ((A^n) x)) := by
  induction x using genInduction A with
  | zero => simp; exact .zero
  | add _ _ a b => simp; exact a.add b
  | gen z hz y hy => exact .tone (eigen_ne_zero h hz) hz (tone_pow A e hy)

section
variable {N : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]

/-- Frequencies of a product of two sequences of powers. -/
theorem wave_bridge {A : End ℂ M} {B : End ℂ N}
    (ha : Injective A) (hb : Injective B)
    (e : M →ₗ[ℂ] ℂ) (T : N →ₗ[ℂ] M) (x : N)
    (h : ∀ z w, A.HasEigenvalue z → B.HasEigenvalue w → p (z*w)) :
    Wave p (fun n => e ((A^n) (T ((B^n) x)))) := by
  let b := finBasis ℂ N
  have hi (i) := (wave_pow hb (b.coord i) x).mul (wave_pow ha e (T (b i))) (r := p)
    (fun z w _ _ hz hw => mul_comm w z ▸ h w z hw hz)
  convert Wave.sum Finset.univ hi using 1
  ext n : 1
  conv => lhs; rw [←b.sum_repr ((B^n) x)]
  simp [ -Basis.sum_repr ]

end

omit [FiniteDimensional ℂ M] in
theorem eigen_inv {A B : End ℂ M}
    (eq : A * B = 1) (h : B.HasEigenvalue z) :
    z ≠ 0 ∧ A.HasEigenvalue z⁻¹ := by
  have hn := eigen_ne_zero (show Injective B from
    LeftInverse.injective (DFunLike.congr_fun eq)) h
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  refine ⟨hn, End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_,hx.2⟩⟩
  rw [End.mem_eigenspace_iff,eq_inv_smul_iff₀ hn]
  simpa [hx.apply_eq_smul] using DFunLike.congr_fun eq x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
