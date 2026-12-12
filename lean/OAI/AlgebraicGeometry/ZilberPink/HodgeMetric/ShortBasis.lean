module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Short words basis
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A]
variable {I : Type}

open Module

theorem span_short (f : I → A) (g : Algebra.adjoin K (Set.range f) = ⊤) :
    Submodule.span K {x | ∃ w : List I, w.length ≤ finrank K A ∧ (w.map f).prod = x} = ⊤ := by
  let W (d : ℕ) := Submodule.span K {x | ∃ w : List I, w.length ≤ d ∧ (w.map f).prod = x}
  have m : Monotone W := by
    intro d e de
    apply Submodule.span_mono
    rintro _ ⟨w,h,rfl⟩
    exact ⟨w,h.trans de,rfl⟩
  have eq (d) (st : W (d+1) ≤ W d) : W d = ⊤ := by
    refine top_unique fun x _ => ?_
    suffices ∀ a ∈ Algebra.adjoin K (Set.range f), ∀ y ∈ W d, a * y ∈ W d from
      mul_one x ▸ this x (by rw [g]; trivial) 1
        (Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩)
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨w,l,rfl⟩ := h
        exact st (Submodule.subset_span ⟨i::w, Nat.succ_le_succ l, rfl⟩)
      | zero => simp
      | add _ _ _ _ u v => rw [mul_add]; exact (W d).add_mem u v
      | smul c _ _ u => rw [mul_smul_comm]; exact (W d).smul_mem _ u
    | algebraMap c => intro y h; rw [← Algebra.smul_def]; exact (W d).smul_mem _ h
    | add _ _ _ _ u v => intro y h; rw [add_mul]; exact (W d).add_mem (u y h) (v y h)
    | mul _ _ _ _ u v => intro y h; rw [mul_assoc]; exact u _ (v y h)
  have rank (d) (h : W d ≠ ⊤) : d ≤ finrank K (W d) := by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have ne : W d ≠ ⊤ := fun e => h (top_unique (e.ge.trans (m d.le_succ)))
      exact lt_of_le_of_lt (ih ne) (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (m d.le_succ) (fun b => ne (eq d b))))
  by_contra v
  exact v (Submodule.eq_top_of_finrank_eq ((W _).finrank_le.antisymm (rank _ v)))

theorem basis_short {J : Type} (e : Basis J K A) (f : I → A)
    (g : Algebra.adjoin K (Set.range f) = ⊤) :
    ∃ b : Basis J K A, ∀ j, ∃ w : List I,
      w.length ≤ finrank K A ∧ (w.map f).prod = b j := by
  let s := {x | ∃ w : List I, w.length ≤ finrank K A ∧ (w.map f).prod = x}
  obtain ⟨t,p,h,l⟩ := exists_linearIndependent K s
  let c := Basis.mk l (by rw [Subtype.range_val,h,span_short f g])
  exact ⟨c.reindex (c.indexEquiv e), fun j => by
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact p (Subtype.property _)⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
