module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# The length filtration on paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X] {a b c : X} {R : Type*} [CommRing R] {d : ℕ}

/-- The decreasing length filtration by powers of the augmentation ideal. -/
def length : ℕ → Submodule R (P R d a b)
  | 0 => ⊤
  | n + 1 => if h : n ≤ d then LinearMap.ker (trunc h) else ⊥

@[simp] theorem length_zero : (length 0 : Submodule R (P R d a b)) = ⊤ := rfl

theorem mem_length_succ {n} (h : n ≤ d) (x : P R d a b) :
    x ∈ length (n+1) ↔ trunc h x = 0 := by simp [length, h]

@[simp]
theorem trunc_refl (x : P R d a b) : trunc (le_refl d) x = x := by
  induction x <;> simp_all

theorem trunc_trunc {e n} (h : e ≤ d) (h' : n ≤ e) (x : P R d a b) :
    trunc h' (trunc h x) = trunc (h'.trans h) x := by
  induction x <;> simp_all

theorem length_end : (length (d+1) : Submodule R (P R d a b)) = ⊥ := by
  ext; simp [mem_length_succ]

theorem length_anti : Antitone (length (R:=R) (d:=d) (a:=a) (b:=b)) := by
  rintro (_|n) (_|m) h <;> simp at h ⊢

  by_cases hm : m ≤ d
  · intro x hx; rw [mem_length_succ (h.trans hm), ← trunc_trunc hm h]
    rw [(mem_length_succ hm x).mp hx, map_zero]
  · simp [length, hm]

theorem trunc_append {e} (h : e ≤ d) (p : Arc b c) (x : P R d a b) :
    trunc h (append p x) = append p (trunc h x) := by induction x <;> simp_all

section
variable {M : Type*} [AddCommGroup M]
open Path.Homotopic.Quotient

theorem diff_append_sub (f : Arc a b → M) (p : Arc b b) (l) (q) :
    diff (fun u => f (u.trans p) - f u) l q =
      diff f (l ++ [q.trans (p.trans q.symm)]) q := by
  induction l generalizing f with
  | nil => simp [diff, trans_assoc]
  | cons g l ih =>
    rw [diff, List.cons_append, diff, ← ih]
    congr; funext t; rw [trans_assoc]; abel

theorem Order.append_sub (p : Arc b b) {n} {f : Arc a b → M} (hf : Order (n+1) f) :
    Order n (fun q => f (q.trans p) - f q) :=
  fun l hl q => (diff_append_sub ..).trans (hf _ (by simp [hl]) q)
end

theorem length_killed {M : Type*} [AddCommGroup M] [Module R M] {n}
    (f : P R d a b →ₗ[R] M) (hf : Order n (fun p => f (cls R d p)))
    (x : P R d a b) (hx : x ∈ length n) : f x = 0 := by
  cases n with
  | zero =>
    rw [order_zero] at hf
    clear hx
    induction x <;> simp_all
  | succ n =>
    by_cases h : n ≤ d
    · let g := lift R n (fun p => f (cls R d p)) hf
      have he : f = g.comp (trunc h) := by ext; simp [g]
      rw [he, LinearMap.comp_apply, (mem_length_succ h x).mp hx, map_zero]
    · simp [length,h] at hx
      rw [hx,map_zero]

theorem append_sub (p : Arc b b) (n : ℕ)
    (x : P R d a b) (hx : x ∈ length n) :
    append p x - x ∈ length (n+1) := by
  by_cases h : n ≤ d
  · rw [mem_length_succ h]
    let f : P R d a b →ₗ[R] P R n a b :=
      (trunc h).comp ((append p).toLinearMap - LinearMap.id)
    exact length_killed f (by
      simp only [f, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, append_cls, map_sub, trunc_cls]
      exact (order_cls R n).append_sub p) x hx
  · have hh : x ∈ length (d+1) := length_anti (by omega : d+1 ≤ n) hx
    rw [length_end,Submodule.mem_bot] at hh
    simp [hh]

section Flags
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


/-- Agreement of the induced subspaces on associated graded. -/
def SameGr (W : ℕ → Submodule ℂ V) (A B : Submodule ℂ V) : Prop :=
  ∀ i, (A ⊓ W i) ⊔ W (i+1) = (B ⊓ W i) ⊔ W (i+1)

/-- A nilpotent endomorphism, quantified via finite filtration. -/
def Raises (W : ℕ → Submodule ℂ V) (N : Module.End ℂ V) : Prop :=
  ∀ i, ∀ x ∈ W i, N x ∈ W (i+1)

end Flags

/-- Family of paths on a complex domain. -/
structure Family (a : X) where
  x : ℂ → X
  q : ∀ z, Arc a (x z)

/-- Horizontal on U: the family is obtained by path continuation. -/
def Family.Flat (p : Family a) (U : Set ℂ) : Prop :=
  ∃ h : ContinuousOn p.x U, ∀ (z w : U) (r : Arc z w),
    (p.q z).trans (r.map (⟨_,h.domRestrict⟩ : C(U,X))) = p.q w

/-- Filtration step on the local system. -/
abbrev Flag (d : ℕ) (a : X) := ∀ b, Submodule ℂ (P ℂ d a b)

/-- Trend seen in the fiber at the basepoint. -/
def Flag.view (F : Flag d a) (p : Arc a b) : Submodule ℂ (P ℂ d a a) :=
  (F b).comap (append p).toLinearMap

def Flag.family (F : Flag d a) (p : Family a) (z : ℂ) := F.view (p.q z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
