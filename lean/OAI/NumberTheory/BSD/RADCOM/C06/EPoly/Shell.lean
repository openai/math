module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Along
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

open scoped RealInnerProductSpace

namespace Poly

/-- Depends only on projection to tint on s. -/
structure Pins (p : Poly (HMat ℕ)) (s : Finset ℕ) : Prop where
  same {W V} : (∀ X : HMat ℕ, X.Tint → X.On s → ⟪W, X⟫ = ⟪V, X⟫) → p W = p V

/-- Depends only on projection to tint on s, and affine on tinted squares. -/
structure Shell (p : Poly (HMat ℕ)) (s : Finset ℕ) : Prop extends p.Pins s where
  along {x : QRow ℕ} {c} : x.TintRay c → p.Along x.sq

/-- Nonnegative on the future PSD cone from W. -/
def Sunny (p : Poly (HMat ℕ)) (W : HMat ℕ) : Prop :=
  ∀ ⦃V⦄, W ≤ V → 0 ≤ p V

variable {p q : Poly (HMat ℕ)} {s t : Finset ℕ}

namespace Pins

lemma zero : (0 : Poly (HMat ℕ)).Pins s := ⟨fun _ => by simp⟩

lemma one : (1 : Poly (HMat ℕ)).Pins s := ⟨fun _ => by simp⟩

lemma add (hp : p.Pins s) (hq : q.Pins s) : (p+q).Pins s :=
  ⟨fun h => by rw [add_apply, add_apply, hp.same h, hq.same h]⟩

lemma sub (hp : p.Pins s) (hq : q.Pins s) : (p-q).Pins s :=
  ⟨fun h => by rw [sub_apply, sub_apply, hp.same h, hq.same h]⟩

lemma neg (hp : p.Pins s) : (-p).Pins s :=
  ⟨fun h => by rw [neg_apply, neg_apply, hp.same h]⟩

lemma mul (hp : p.Pins s) (hq : q.Pins s) : (p*q).Pins s :=
  ⟨fun h => by rw [mul_apply, mul_apply, hp.same h, hq.same h]⟩

lemma smul (hp : p.Pins s) (r : ℝ) : (r • p).Pins s :=
  ⟨fun h => by rw [smul_apply, smul_apply, hp.same h]⟩

lemma shift (hp : p.Pins s) (W : HMat ℕ) : (shift W p).Pins s :=
  ⟨fun h => by
    rw [shift_apply, shift_apply]
    exact hp.same fun X hc hs => by rw [inner_add_left, inner_add_left, h _ hc hs]⟩

lemma mono (hp : p.Pins s) (h : s ⊆ t) : p.Pins t :=
  ⟨fun hh => hp.same fun X hc hs => hh X hc (hs.mono h)⟩

lemma op (hp : p.Pins s) (A : DiffOp (HMat ℕ)) : (A • p).Pins s := by
  constructor
  intro W V h
  have he : Poly.shift W p = Poly.shift V p := by
    ext X
    rw [shift_apply, shift_apply]
    exact hp.same fun Y hc hs => by rw [inner_add_left, inner_add_left, h _ hc hs]
  have he' := congrArg (A • ·) he
  rw [smul_shift, smul_shift] at he'
  simpa using congrArg (fun q : Poly _ => q 0) he'

end Pins

namespace Shell

lemma pins (hp : p.Shell s) : p.Pins s := hp.toPins

lemma zero : (0 : Poly (HMat ℕ)).Shell s := ⟨.zero, fun _ => .zero⟩

lemma one : (1 : Poly (HMat ℕ)).Shell s :=
  ⟨.one, fun _ => by simp [Along, pow_two, mul_smul]⟩

lemma add (hp : p.Shell s) (hq : q.Shell s) : (p+q).Shell s :=
  ⟨hp.pins.add hq.pins, fun h => (hp.along h).add (hq.along h)⟩

lemma sub (hp : p.Shell s) (hq : q.Shell s) : (p-q).Shell s :=
  ⟨hp.pins.sub hq.pins, fun h => (hp.along h).sub (hq.along h)⟩

lemma neg (hp : p.Shell s) : (-p).Shell s :=
  ⟨hp.pins.neg, fun h => (hp.along h).neg⟩

lemma smul (hp : p.Shell s) (r : ℝ) : (r • p).Shell s :=
  ⟨hp.pins.smul _, fun h => (hp.along h).smul _⟩

lemma mono (hp : p.Shell s) (h : s ⊆ t) : p.Shell t :=
  ⟨hp.pins.mono h, hp.along⟩

lemma shift (hp : p.Shell s) (W : HMat ℕ) : (shift W p).Shell s :=
  ⟨hp.pins.shift W, fun h => (hp.along h).shift W⟩

lemma op (hp : p.Shell s) (A : DiffOp (HMat ℕ)) : (A • p).Shell s :=
  ⟨hp.pins.op A, fun h => (hp.along h).op A⟩

end Shell

namespace Sunny

variable {W V : HMat ℕ}

lemma here (hp : p.Sunny W) : 0 ≤ p W := hp le_rfl

lemma mono (hp : p.Sunny W) (h : W ≤ V) : p.Sunny V := fun _ h' => hp (h.trans h')

lemma zero : (0 : Poly (HMat ℕ)).Sunny W := fun _ _ => by simp

lemma one : (1 : Poly (HMat ℕ)).Sunny W := fun _ _ => by simp

lemma add (hp : p.Sunny W) (hq : q.Sunny W) : (p+q).Sunny W :=
  fun _ h => by rw [add_apply]; exact add_nonneg (hp h) (hq h)

lemma smul (hp : p.Sunny W) {r : ℝ} (hr : 0 ≤ r) : (r • p).Sunny W :=
  fun _ h => by rw [smul_apply]; exact mul_nonneg hr (hp h)

end Sunny
end Poly

/-- The finite-dimensional space of shell polynomials. -/
def subspace (s : Finset ℕ) : Submodule ℝ (Poly (HMat ℕ)) where
  carrier := {p | p.Shell s}
  zero_mem' := Poly.Shell.zero
  add_mem' := Poly.Shell.add
  smul_mem' r _ h := Poly.Shell.smul h r

@[simp] lemma mem_subspace {s p} : p ∈ subspace s ↔ p.Shell s := Iff.rfl

/-- Shell polynomial fitting prescribed values, when possible. -/
def fit (s : Finset ℕ) (D : Set (HMat ℕ)) (f : HMat ℕ → ℝ) : Poly (HMat ℕ) :=
  Classical.epsilon fun p => p.Shell s ∧ Set.EqOn p f D

namespace DiffOp

/-- Operator supported on s. -/
def On (A : DiffOp (HMat ℕ)) (s : Finset ℕ) : Prop :=
  ∀ ⦃f : HMat ℕ →L[ℝ] HMat ℕ⦄, (∀ x, x.On s → f x = x) → push f A = A

namespace On
variable {s t : Finset ℕ} {A B : DiffOp (HMat ℕ)}

lemma zero : On 0 s := fun _ _ => map_zero _
lemma one : On 1 s := fun _ _ => map_one _
lemma mono (ha : A.On s) (h : s ⊆ t) : A.On t :=
  fun _ hf => ha fun x hx => hf x (hx.mono h)

lemma d {v : HMat ℕ} (h : v.On s) : (d v).On s :=
  fun _ hf => by rw [push_d, hf v h]

lemma add (ha : A.On s) (hb : B.On s) : (A + B).On s :=
  fun _ hf => by rw [map_add, ha hf, hb hf]

lemma neg (ha : A.On s) : (-A).On s :=
  fun _ hf => by rw [map_neg, ha hf]

lemma sub (ha : A.On s) (hb : B.On s) : (A - B).On s :=
  fun _ hf => by rw [map_sub, ha hf, hb hf]

lemma mul (ha : A.On s) (hb : B.On s) : (A * B).On s :=
  fun _ hf => by rw [map_mul, ha hf, hb hf]

lemma smul (ha : A.On s) (r : ℝ) : (r • A).On s :=
  fun _ hf => by rw [map_smul, ha hf]

lemma pow (ha : A.On s) (n : ℕ) : (A ^ n).On s :=
  fun _ hf => by rw [map_pow, ha hf]

variable {ι : Type*} {I : Finset ι} {f : ι → DiffOp (HMat ℕ)}

lemma prod (hf : ∀ i ∈ I, (f i).On s) : (∏ i ∈ I, f i).On s :=
  fun _ hg => by rw [map_prod]; exact Finset.prod_congr rfl fun i hi => hf i hi hg

lemma sum (hf : ∀ i ∈ I, (f i).On s) : (∑ i ∈ I, f i).On s :=
  fun _ hg => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hf i hi hg

end On
end DiffOp

/-- Square derivative. -/
def ux (x : QRow ℕ) : DiffOp (HMat ℕ) := d x.sq

/-- Bracket on rows: negative mixed-cross derivative. -/
def bra (x y : QRow ℕ) : DiffOp (HMat ℕ) := ux (x-y) - ux x - ux y

/-- Bracket on coordinates. -/
abbrev br (i j : ℕ) : DiffOp (HMat ℕ) := bra (.unitRow i) (.unitRow j)

end OAI.NumberTheory.BSD.RADCOM.Eul
