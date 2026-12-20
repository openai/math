module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Cycles
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sum

/-!
# Flows on convolution

Given cyclic families with degree-one operators (flows), these
induce commuting operators on convolution: hence the scalar difference
factors between successive bundles there.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open scoped Kronecker
variable {n : ℕ} [NeZero n]

abbrev Mat (X : Scheme.{0}) (i : Type) := Matrix i i X.R0

variable {A B : ZMod n → X.TB i} {f g : ZMod n → Mat X i}

def jump (s : ZMod n) (f : ZMod n → Mat X i) :
    Mat X (Σ _ : ZMod n, i) :=
  .of fun a b => if a.1 = b.1+s then f b.1 a.2 b.2 else 0

omit [DecidableEq i] in
lemma jump_mul (s t : ZMod n) (f g : ZMod n → Mat X i) :
    jump s f * jump t g = jump (t+s) (fun k => f (k+t) * g k) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single (b+t)]
  · by_cases h : a=b+t+s <;> simp [jump,←add_assoc,h,Matrix.mul_apply]
  · intro k _ ne; simp [jump,ne]
  · simp

omit [Fintype i] [NeZero n] in
lemma jump_scalar (r : X.R0) :
    jump 0 (fun _ : ZMod n => r • (1 : Mat X i)) = r • 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  obtain rfl|ne := eq_or_ne a b <;> simp [jump,Matrix.one_apply, *]

omit [Fintype i] [NeZero n] in
lemma jump_one :
    jump 0 (fun _ : ZMod n => (1 : Mat X i)) = 1 := by
  simpa using jump_scalar (i := i) (n := n) (1 : X.R0)

lemma jump_hom {s : ZMod n} (h : ∀ k, (A k).Hom (B (k+s)) (f k)) :
    (dsum A).Hom (dsum B) (jump s f) := by
  rw [hom_dsum_left]
  intro b
  rw [hom_dsum_right]
  intro a
  obtain rfl|ne := eq_or_ne a (b+s)
  · convert! h b using 1
    ext; simp [jump]
  · convert! hom_zero (A b) (B a) using 1
    ext; simp [jump,ne]

def mix (A : ZMod n → X.TB i) (B : ZMod n → X.TB j) (k : ZMod n) :=
  dsum fun a => (A a).tensor (B (k-a))

lemma Flows.mix_factor {A : ZMod n → X.TB i} {B : ZMod n → X.TB j} {r s : X.R0}
    (h : Flows A r) (e : Flows B s) (k : ZMod n) :
    Factor (mix A B k) (mix A B (k+1)) (r-s) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,e⟩ := e
  let L (_ : ZMod n) := jump 1 (fun a => f a ⊗ₖ (1 : Mat X j))
  let R (b : ZMod n) := jump 0 (fun a => (1 : Mat X i) ⊗ₖ g (b-a))
  have sld : Slide L R := by
    intro b
    simp only [L,R,jump_mul,zero_add,add_zero,←mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,add_sub_add_right_eq_sub]
  refine Flow.factor ⟨(fun b => ?_),fun b => ?_⟩ ⟨(fun b => ?_),fun b => ?_⟩ sld k
  · refine jump_hom fun a => ?_
    rw [add_sub_add_right_eq_sub]
    exact (h.1 a).tensor (hom_id _)
  · have step (m : ℕ) :
        run L m b = jump m (fun a => run f m a ⊗ₖ (1 : Mat X j)) := by
      induction m with
      | zero => simp only [run, Nat.cast_zero, one_kronecker_one, jump_one]
      | succ m ih =>
        rw [run,ih]
        simp only [L,jump_mul,←mul_kronecker_mul,Matrix.one_mul,Nat.cast_add_one,run]
    simp only [step,ZMod.natCast_self,h.2,smul_kronecker,one_kronecker_one,jump_scalar]
  · refine jump_hom fun a => ?_
    rw [add_zero,add_sub_right_comm]
    exact (hom_id _).tensor (e.1 _)
  · have step (m : ℕ) :
        run R m b = jump 0 (fun a => (1 : Mat X i) ⊗ₖ run g m (b-a)) := by
      induction m with
      | zero => simp only [run, one_kronecker_one, jump_one]
      | succ m ih =>
        rw [run,ih]
        simp only [R,jump_mul,add_zero,←mul_kronecker_mul,
          Matrix.one_mul,add_sub_right_comm,run]
    simp only [step,e.2,kronecker_smul,one_kronecker_one,jump_scalar]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
