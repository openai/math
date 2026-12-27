module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame

/-! # Common setup for the trace estimate -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian NumberField

variable {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]

namespace Template
variable (T : Template ℓ Γ E)

/-- The real-place case. -/
def real : Prop := T.star.IsReal

def d : ℝ := T.star.mult

lemma weight_nonneg : 0 ≤ T.weight := T.nonneg _

lemma A_nonneg : 0 ≤ T.A :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (T.nonneg _))

lemma Z_nonneg : 0 ≤ T.Z := mul_nonneg (Nat.cast_nonneg _) T.A_nonneg

lemma d_one (h : T.real) : T.d = 1 := by
  unfold real at h
  rw [d, InfinitePlace.mult, _root_.ite_eq_left h, Nat.cast_one]

lemma d_two (h : ¬ T.real) : T.d = 2 := by
  unfold real at h
  rw [d, InfinitePlace.mult, _root_.ite_eq_right h, Nat.cast_ofNat]

lemma d_pos : 0 < T.d :=
  Nat.cast_pos.mpr InfinitePlace.mult_pos

lemma rank_pos (h : T.c ≠ 0) : 0 < T.rank := by
  have hc : T.c ∈ translates T.c :=
    Submodule.subset_span ⟨1, funext fun g => congrArg _ (one_mul g)⟩
  let := T.rank_finite
  let : Nontrivial (translates T.c) :=
    ⟨⟨⟨_,hc⟩, 0, fun he => h (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

lemma im (h : T.real) (x : E) : (T.ι x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq]
  rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_of_mk_isReal h)]

end Template

namespace Run

variable {F : Frame ℚ} {T : Template ℓ Γ E} (r : Run F T)

/-- Cost in omitted primes. -/
def cost : ℝ := ∑ v ∈ r.bad, Real.log (F.q v)

lemma atPlace_bound (v : F.V) :
    ‖r.atPlace v‖ ≤ T.bound * (F.q v : ℝ) ^ T.weight :=
  r.growth v T.star

lemma atPlace_zero (h : T.c = 0) (v : F.V) :
    r.atPlace v = 0 := by
  have : (r.val v : E) = 0 := by
    by_cases hv : v ∈ r.bad
    · simp [r.zero v hv]
    · apply T.ιℓ.injective
      rw [r.frob v hv, h, Pi.zero_apply, map_zero]
  rw [atPlace, this, map_zero]

end Run

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
