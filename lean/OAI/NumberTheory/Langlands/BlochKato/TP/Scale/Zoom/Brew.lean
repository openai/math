module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Ice

/-!
# Transfer maps on tame parts to operations on ambient parts

`T.brew` is a convenience for computing the transfers even
on the ambient rather than via the tame submodules. Specify
how to evaluate it, and use linearity on tames.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

open Function

variable {E : Point} (T : Zoom E)
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ACloud E (X n))
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  (B : ∀ n, ACloud E (Y n))

def includeLin : T.Obj (fun n => (A n).tame) →ₗ[T.target.R] T.Obj X :=
  T.lin fun n => (A n).tame.subtype

theorem range_includeLin : (T.includeLin A).range = T.tame A := by
  rw [includeLin, ← T.submodule_range]
  simp only [Submodule.range_subtype]
  rfl

theorem injective_includeLin : Injective (T.includeLin A) := by
  rw [← LinearMap.ker_eq_bot, includeLin, ← T.submodule_ker]
  simp only [Submodule.ker_subtype, T.submodule_bot]

/-- Transferring tame submodules vs taking the transferred predicate. -/
def tameEquiv : T.Obj (fun n => (A n).tame) ≃ₗ[T.target.R] T.tame A :=
  (LinearEquiv.ofInjective (T.includeLin A) (T.injective_includeLin A)).trans
    (LinearEquiv.ofEq _ _ (T.range_includeLin A))

theorem rep_tameEquiv (x) :
    ∀ᶠ ω in T.env, T.rep (T.tameEquiv A x).val ω = (T.rep x ω).val :=
  T.rep_lin (fun n => (A n).tame.subtype) x

variable (f : ∀ n, (A n).tame →ₗ[E.R] (B n).tame) {x y : T.Obj X}

def brewer : T.tame A →ₗ[T.target.R] T.tame B :=
  (T.tameEquiv B).toLinearMap ∘ₗ T.lin f ∘ₗ (T.tameEquiv A).symm.toLinearMap

open Classical in
/-- Transfer a map of tames to an operation (linear on transferred tames). -/
def brew (x : T.Obj X) : T.Obj Y :=
  if h : x ∈ T.tame A then (T.brewer A B f ⟨x, h⟩).val else 0

theorem brew_eq (hx : x ∈ T.tame A) :
    T.brew A B f x = (T.brewer A B f ⟨x, hx⟩).val :=
  dite_eq_left hx

theorem rep_brew (hx : x ∈ T.tame A) :
    ∀ᶠ ω in T.env, ∃ h : T.rep x ω ∈ (A (T.idx ω)).tame,
      T.rep (T.brew A B f x) ω = (f (T.idx ω) ⟨T.rep x ω, h⟩).val := by
  let w := (T.tameEquiv A).symm ⟨x, hx⟩
  have e := T.rep_tameEquiv A w
  rw [LinearEquiv.apply_symm_apply] at e
  rw [T.brew_eq A B f hx]
  change ∀ᶠ ω in T.env, ∃ h, T.rep (T.tameEquiv B (T.lin f w)).val ω =
    (f (T.idx ω) ⟨T.rep x ω, h⟩).val
  filter_upwards [e, T.rep_lin f w, T.rep_tameEquiv B (T.lin f w)] with ω e h k
  change T.rep x ω = _ at e
  rw [e, k, h]
  exact ⟨(T.rep w ω).property, rfl⟩

theorem brew_tame (hx : x ∈ T.tame A) : T.brew A B f x ∈ T.tame B := by
  rw [T.brew_eq A B f hx]
  exact Subtype.property _

theorem brew_zero : T.brew A B f 0 = 0 := by
  rw [T.brew_eq A B f (T.tame A).zero_mem]
  exact congrArg Subtype.val (T.brewer A B f).map_zero

theorem brew_add (hx : x ∈ T.tame A) (hy : y ∈ T.tame A) :
    T.brew A B f (x+y) = T.brew A B f x + T.brew A B f y := by
  rw [T.brew_eq A B f ((T.tame A).add_mem hx hy), T.brew_eq A B f hx, T.brew_eq A B f hy]
  exact congrArg Subtype.val ((T.brewer A B f).map_add ⟨x, hx⟩ ⟨y, hy⟩)

theorem brew_sub (hx : x ∈ T.tame A) (hy : y ∈ T.tame A) :
    T.brew A B f (x-y) = T.brew A B f x - T.brew A B f y := by
  rw [T.brew_eq A B f ((T.tame A).sub_mem hx hy), T.brew_eq A B f hx, T.brew_eq A B f hy]
  exact congrArg Subtype.val ((T.brewer A B f).map_sub ⟨x, hx⟩ ⟨y, hy⟩)

theorem brew_smul (a : T.target.R) (hx : x ∈ T.tame A) :
    T.brew A B f (a • x) = a • T.brew A B f x := by
  rw [T.brew_eq A B f ((T.tame A).smul_mem a hx), T.brew_eq A B f hx]
  exact congrArg Subtype.val ((T.brewer A B f).map_smul a ⟨x, hx⟩)

theorem brew_unique {w : T.Obj Y} (hw : ∀ᶠ ω in T.env, ∃ h,
    T.rep w ω = (f (T.idx ω) ⟨T.rep x ω, h⟩).val) :
    T.brew A B f x = w := by
  have hx : x ∈ T.tame A := hw.mono fun _ ⟨h, _⟩ => h
  apply T.ext
  filter_upwards [T.rep_brew A B f hx, hw] with _ ⟨_, h⟩ ⟨_, k⟩
  exact h.trans k.symm

theorem brew_id (hx : x ∈ T.tame A) :
    T.brew A A (fun _ => LinearMap.id) x = x :=
  T.brew_unique _ _ _ (((T.mem_tame A).mp hx).mono fun _ h => ⟨h, rfl⟩)

theorem brew_comp
    {Z : ℕ → Type} [∀ n, AddCommGroup (Z n)] [∀ n, Module E.R (Z n)]
    (C : ∀ n, ACloud E (Z n)) (g : ∀ n, (B n).tame →ₗ[E.R] (C n).tame)
    (hx : x ∈ T.tame A) :
    T.brew A C (fun n => g n ∘ₗ f n) x =
    T.brew B C g (T.brew A B f x) := by
  apply T.brew_unique
  filter_upwards [T.rep_brew A B f hx, T.rep_brew B C g (T.brew_tame A B f hx)]
    with _ ⟨h, e⟩ k
  rw [e] at k
  exact ⟨h, k.choose_spec⟩

theorem brew_eq_lin (g : ∀ n, X n →ₗ[E.R] Y n)
    (h : ∀ᶠ n in uf.f, ∀ z, (f n z).val = g n z.val) (hx : x ∈ T.tame A) :
    T.brew A B f x = T.lin g x := by
  apply T.brew_unique
  filter_upwards [(T.mem_tame A).mp hx, T.rep_lin g x, T.eventually h] with _ a b c
  exact ⟨a, b.trans (c ⟨_, a⟩).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
