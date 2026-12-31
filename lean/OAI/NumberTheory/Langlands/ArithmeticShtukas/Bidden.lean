module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit

/-!
# Callable span
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Called or clearing. -/
def Vista.Bidden (v : Vista g K) (d : Donor K) (k : g.d.High → ℤ) : Prop :=
  v.Call d k ∨ (d = v.clear ∧ k = 0)

def Galaxy.invited (Ξ : Galaxy g K) (v : Vista g K) (d : Donor K) (hd) :
    Submodule ℂ (Ξ.orbit d hd).V :=
  Submodule.span ℂ {A | ∃ k, v.Bidden d k ∧ A = Ξ.refund d hd k}

lemma Galaxy.call_invited (Ξ : Galaxy g K) {v : Vista g K} {d : Donor K} {k}
    (h : v.Call d k) (hd) :
    Ξ.refund d hd k ∈ Ξ.invited v d hd :=
  Submodule.subset_span (by exact ⟨k,.inl h,rfl⟩)

lemma Galaxy.clear_invited (Ξ : Galaxy g K) (v : Vista g K) (hd) :
    (Ξ.orbit v.clear hd).z ∈ Ξ.invited v v.clear hd :=
  Submodule.subset_span (by exact ⟨0,.inr ⟨rfl,rfl⟩,
    ((Ξ.orbit _ hd).refund_const _ 0).symm⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
