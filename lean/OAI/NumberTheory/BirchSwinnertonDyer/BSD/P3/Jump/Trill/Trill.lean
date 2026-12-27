module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Forms

/-!
# A three-axis triangle for Frobenius graph substitution
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Marker Common.Hodge

namespace Trill
open MvPolynomial

inductive Ax where
  | χ | τ | ζ
  deriving DecidableEq, Fintype, Repr
open Ax

def vec {α : Type*} (x t z : α) : Ax → α
  | χ => x
  | τ => t
  | ζ => z

lemma every {P : Ax → Prop} : (∀ i, P i) ↔ P χ ∧ P τ ∧ P ζ :=
  ⟨fun h => ⟨h χ,h τ,h ζ⟩, fun h => fun | χ => h.1 | τ => h.2.1 | ζ => h.2.2⟩

@[simp] lemma vec_x {α : Type*} (x t z : α) : vec x t z χ = x := rfl
@[simp] lemma vec_t {α : Type*} (x t z : α) : vec x t z τ = t := rfl
@[simp] lemma vec_z {α : Type*} (x t z : α) : vec x t z ζ = z := rfl

lemma dot (a b c : ℝ) (v : Ax → ℝ) :
    vec a b c ⬝ᵥ v = a * v χ + b * v τ + c * v ζ := by
  have all : Finset.univ (α := Ax) = {χ, τ, ζ} := Finset.ext fun i => by cases i <;> simp
  simp [dotProduct, all, add_assoc]

variable {p : Nat.Primes}

/-- A graph X = μ T^Q + ν Z^Q + ρ and a line T = s Z + b. -/
structure Graph (p : Nat.Primes) where
  Q : ℕ
  μ : Center p
  ν : Center p
  ρ : Center p

namespace Graph

variable (G : Graph p) (s b : Center p) (n : ℕ)

def fn (t z : Cp p) : Cp p :=
  G.ρ.val n + G.μ.val n * t ^ G.Q + G.ν.val n * z ^ G.Q

def terms : Ax → MvPolynomial Ax (Cp p)
  | χ => C (G.ρ.val n) + C (G.μ.val n) * X τ ^ G.Q + C (G.ν.val n) * X ζ ^ G.Q
  | τ => C (b.val n) + C (s.val n) * X ζ ^ 1
  | ζ => 0

lemma coated : ∀ i, Coated (G.terms s b n i)
  | χ => ((coat_C _ _).add ((coat_C _ _).mul (coat_X _ _))).add
      ((coat_C _ _).mul (coat_X _ _))
  | τ => (coat_C _ _).add ((coat_C _ _).mul (coat_X _ _))
  | ζ => fun _ => .zero

private lemma shape {i k}
    (h : k ∈ (X i ^ 1 - G.terms s b n i - X i ^ 1).support) :
    k = 0 ∨ i = χ ∧ k = Finsupp.single τ G.Q ∨ i = χ ∧ k = Finsupp.single ζ G.Q ∨
      i = τ ∧ k = Finsupp.single ζ 1 := by
  rw [sub_sub_cancel_left, support_neg] at h
  cases i
  · rcases Finset.mem_union.mp (support_add h) with h|h
    · rcases Finset.mem_union.mp (support_add h) with h|h
      · exact .inl (const_shape h)
      exact .inr (.inl ⟨rfl, coat_shape h⟩)
    exact .inr (.inr (.inl ⟨rfl, coat_shape h⟩))
  · rcases Finset.mem_union.mp (support_add h) with h|h
    · exact .inl (const_shape h)
    exact .inr (.inr (.inr ⟨rfl, coat_shape h⟩))
  · simp [terms] at h

def tri : Tri Ax (Cp p) where
  F i := X i ^ 1 - G.terms s b n i
  d _ := 1
  height := vec 0 1 2
  pos _ := Nat.zero_lt_one
  integral i k := Bound.norm.mp ((coat_X _ _).sub (G.coated _ _ _ _) k)
  shape i _ h := by
    rcases G.shape s b n h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      <;> simp [every]

lemma valid {w : Ax → ℝ} (hw : 0 ≤ w) (hq : w τ * G.Q ≤ w χ) (hz : w ζ ≤ w τ) :
    (G.tri s b n).Valid w := by
  intro i k h
  change _ ≤ _ * (↑(1:ℕ):ℝ)
  rcases shape_lead h i 1 with rfl|h
  · rw [Tri.weight_single]
  rw [Nat.cast_one,mul_one]
  rcases G.shape s b n h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [Tri.weight] using hw i
  · rw [Tri.weight_single]; exact hq
  · rw [Tri.weight_single]
    exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans hq
  · simpa [Tri.weight_single]

lemma region (w v) : v ∈ (G.tri s b n).region w ↔
    Bound (w χ) (v χ - G.fn n (v τ) (v ζ)) ∧
    Bound (w τ) (v τ - (b.val n + s.val n * v ζ)) ∧ Bound (w ζ) (v ζ) := by
  simp [Tri.region, tri, Bound, terms, fn, every]

def blank (p : Nat.Primes) : Graph p := ⟨0,0,0,0⟩

lemma valid_blank (w) : ((blank p).tri 0 0 n).Valid w := by
  intro i k h
  have h0 : (blank p).terms 0 0 n i = 0 := by cases i <;> simp [terms,blank]
  change k ∈ (X i ^ 1 - (blank p).terms 0 0 n i).support at h
  rw [h0,sub_zero,support_X_pow,Finset.mem_singleton] at h
  rw [h,Tri.weight_single]
  exact le_rfl

lemma bound {a : ℝ} (ha : a ≤ 0) {t z : Cp p} (ht : Bound a t) (hz : Bound a z) :
    Bound (G.Q * a) (G.fn n t z) :=
  (((G.ρ.bound n).mono (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha)).add
    (by simpa using (G.μ.bound n).mul (ht.pow G.Q))).add
    (by simpa using (G.ν.bound n).mul (hz.pow G.Q))

lemma unit {t z : Cp p} (ht : Bound 0 t) (hz : Bound 0 z) : Bound 0 (G.fn n t z) := by
  simpa using G.bound n le_rfl ht hz

lemma line {a : ℝ} (ha : a ≤ 0) {z : Cp p} (hz : Bound a z) :
    Bound a (b.val n + s.val n * z) :=
  ((b.bound n).mono ha).add (by simpa using (s.bound n).mul hz)

end Graph

end Trill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
