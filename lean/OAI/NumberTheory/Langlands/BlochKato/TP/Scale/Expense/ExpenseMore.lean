module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Expense: restricting and taking products -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense

variable {E : Point} {a c : ℝ}

section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module E.R X] [Module E.R Y]
variable {P : ℝ → Set X} {Q : ℝ → Set Y} {f : X →ₗ[E.R] Y}

theorem force (hf : Expense E P Q f a c) {r : ℝ} (hr : 1 ≤ r) {x : X} (hx : x ∈ P r) :
    E.Force c (fun m => f (m • x) ∈ Q (a*r)) :=
  Point.Force.of_h hf.nonneg (hf.le _ hr) hx

theorem of_force (ha : 1 ≤ a) (hc : 0 ≤ c)
    (h : ∀ r, 1 ≤ r → ∀ x ∈ P r, E.Force c (fun m => f (m • x) ∈ Q (a*r))) :
    Expense E P Q f a c :=
  ⟨ha, hc, fun r hr => Point.Force.h_le (h r hr)⟩


theorem Ball.preimage (h : Ball E Q) (f : X →ₗ[E.R] Y) :
    Ball E (fun r => {x | f x ∈ Q r}) where
  mono hr hs _ hx := h.mono hr hs hx
  stable hr m x hx := by
    change f (m • x) ∈ Q _
    rw [E.equivar_linearMap f m]
    exact h.stable hr m hx
  zero hr := by simpa using h.zero hr
  zsmul hr z x hx := by
    change f (z • x) ∈ Q _
    rw [map_zsmul]
    exact h.zsmul hr z hx
  add hr hs x y hx hy := by
    change f (x+y) ∈ Q _
    rw [map_add]
    exact h.add hr hs hx hy

theorem Ball.restrict (h : Ball E P) (S : Submodule E.R X) :
    Ball E (fun r => {x : S | x.val ∈ P r}) :=
  h.preimage S.subtype

variable {S : Submodule E.R X} {T : Submodule E.R Y}

theorem restrict (hf : Expense E P Q f a c) (h : Set.MapsTo f S T) :
    Expense E (fun r => {x : S | x.val ∈ P r}) (fun r => {x : T | x.val ∈ Q r})
      (f.restrict (fun _ hx => h hx)) a c :=
  of_force hf.one_le hf.nonneg (fun _ hr x hx => hf.force hr (x:=x.val) hx)

theorem of_restrict (hS : ∀ r, 1 ≤ r → P r ⊆ S) {h : ∀ x ∈ S, f x ∈ T}
    (hf : Expense E (fun r => {x : S | x.val ∈ P r}) (fun r => {x : T | x.val ∈ Q r})
      (f.restrict h) a c) :
    Expense E P Q f a c :=
  of_force hf.one_le hf.nonneg (fun _ hr x hx => hf.force hr (x:=⟨x,hS _ hr hx⟩) hx)

end

variable {ι : Type} {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Module E.R (X i)] [∀ i, Module E.R (Y i)]
variable {P : ∀ i, ℝ → Set (X i)} {Q : ∀ i, ℝ → Set (Y i)}
variable {f : ∀ i, X i →ₗ[E.R] Y i}

theorem Ball.pi (h : ∀ i, Ball E (P i)) :
    Ball E (fun r => {x : ∀ i, X i | ∀ i, x i ∈ P i r}) where
  mono hr hs _ hx i := (h i).mono hr hs (hx i)
  stable hr m _ hx i := (h i).stable hr m (hx i)
  zero hr i := (h i).zero hr
  zsmul hr z _ hx i := (h i).zsmul hr z (hx i)
  add hr hs _ _ hx hy i := (h i).add hr hs (hx i) (hy i)

theorem pi [Finite ι] (ha : 1 ≤ a) {c : ι → ℝ}
    (hf : ∀ i, Expense E (P i) (Q i) (f i) a (c i)) :
    Expense E (fun r => {x | ∀ i, x i ∈ P i r}) (fun r => {y | ∀ i, y i ∈ Q i r})

      (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) a (∑ᶠ i, c i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  refine of_force ha (Finset.sum_nonneg fun i _ => (hf i).nonneg) (fun r hr x hx => ?_)
  exact Point.Force.pi (fun i => (hf i).force hr (hx i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
