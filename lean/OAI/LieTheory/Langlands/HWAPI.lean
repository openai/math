module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Top

/-!
# Highest weights of compact Lie groups — theorem API

Assume `[HWTheory.{u}]` with `G : Type u`, which also supplies `RootTheory`.
Instance provided by `HWClosure`.

For leading weights and tensor products see `SubTor.Chamber.Top`, imported here.
-/

@[expose] public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

universe u

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

class HWTheory.For (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  isTopWeight_highest [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) (σ : UDual G) :
    C.IsTopWeight σ.val (C.highest σ)
  highest_injective [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) :
    Injective C.highest
  exists_highest [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    {m : T.h} (hm : m ∈ T.X) (hd : C.Dominant m) :
    ∃ σ : UDual G, C.highest σ = m
  alternant_rho [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) :
    C.alternant C.rho = C.denominator
  denominator_mul_formalChar [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) (σ : UDual G) :
    C.denominator * T.formalChar σ.val = C.alternant (C.highest σ + C.rho)
  weyl_dimension [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax) (σ : UDual G) :
    (σ.dim : ℝ) = ∏ a ∈ C.pos, ⟪a, C.highest σ + C.rho⟫ / ⟪a, C.rho⟫
  coeff_highest_add_rho [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    (x : URep.Class G) (σ : UDual G) :
    (C.denominator * T.formalChar x).coeff (C.highest σ + C.rho) = x.mult σ
  mult_le_count [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    (x : URep.Class G) (σ : UDual G) :
    x.mult σ ≤ (T.weights x).count (C.highest σ)
  mult_eq_count [IsCompactLie G] [ConnectedSpace G] {T : SubTor G}
    (C : T.Chamber) (hT : T.IsMax)
    (x : URep.Class G) (σ : UDual G)
    (h : ∀ n ∈ T.weights x, C.RootLE (C.highest σ) n → C.highest σ = n) :
    x.mult σ = (T.weights x).count (C.highest σ)

class HWTheory : Prop extends RootTheory.{u} where
  instHWTheory (G : Type u) [Group G] [TopologicalSpace G] : HWTheory.For G

attribute [instance] HWTheory.instHWTheory

namespace SubTor.Chamber

export HWTheory.For
  (isTopWeight_highest highest_injective exists_highest alternant_rho
    denominator_mul_formalChar weyl_dimension coeff_highest_add_rho mult_le_count mult_eq_count)

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)

lemma eval_denominator (z : T.h) :
    T.eval z C.denominator = Complex.exp (⟪C.rho, z⟫ * I) *
      ∏ a ∈ C.pos, (1 - Complex.exp (-⟪a, z⟫ * I)) := by
  simp only [denominator, map_mul, map_prod, map_sub, map_one, eval_single, Int.cast_one,
    one_mul, inner_neg_left, Complex.ofReal_neg]

variable [IsCompactLie G]

lemma eval_alternant [TorusTheory.For G] (m z : T.h) :
    T.eval z (C.alternant m) = C.alt m z := by
  let := Fintype.ofFinite T.W
  simp only [alternant, alt, finsum_eq_sum_of_fintype, map_sum, eval_single]

variable [ConnectedSpace G] [HWTheory.{u}]

lemma alt_rho (hT : T.IsMax) (z : T.h) :
    C.alt C.rho z = Complex.exp (⟪C.rho, z⟫ * I) *
      ∏ a ∈ C.pos, (1 - Complex.exp (-⟪a, z⟫ * I)) := by
  rw [← C.eval_alternant, C.alternant_rho hT, C.eval_denominator]

lemma alt_mul_char (hT : T.IsMax) (σ : UDual G) (z : T.h) :
    C.alt C.rho z * σ.char (T.exp z).val = C.alt (C.highest σ + C.rho) z := by
  rw [← C.eval_alternant, ← C.eval_alternant, C.alternant_rho hT,
    ← C.denominator_mul_formalChar hT, map_mul, T.eval_formalChar]

variable (hT : T.IsMax) (σ : UDual G)
include hT

lemma isHighest_highest : C.IsHighest σ.val (C.highest σ) :=
  (C.isTopWeight_highest hT σ).isHighest

lemma count_highest : (T.weights σ.val).count (C.highest σ) = 1 :=
  (C.isTopWeight_highest hT σ).1

lemma highest_mem_weights : C.highest σ ∈ T.weights σ.val :=
  (C.isHighest_highest hT σ).1

lemma highest_mem_X : C.highest σ ∈ T.X :=
  (C.isHighest_highest hT σ).mem_X

lemma dominant_highest : C.Dominant (C.highest σ) :=
  (C.isHighest_highest hT σ).dominant hT

lemma rootLE_highest {n : T.h} (hn : n ∈ T.weights σ.val) : C.RootLE n (C.highest σ) :=
  (C.isHighest_highest hT σ).2 _ hn

lemma norm_le_highest {n : T.h} (hn : n ∈ T.weights σ.val) : ‖n‖ ≤ ‖C.highest σ‖ :=
  (C.isHighest_highest hT σ).norm_le hT hn

lemma strict_highest_add_rho : C.Strict (C.highest σ + C.rho) :=
  (C.strict_add_rho_iff hT (C.highest_mem_X hT σ)).mpr (C.dominant_highest hT σ)

lemma isHighest_iff {m : T.h} : C.IsHighest σ.val m ↔ C.highest σ = m :=
  ⟨(C.isHighest_highest hT σ).unique, fun he ↦ he ▸ C.isHighest_highest hT σ⟩

/-- Highest weight classification. -/
def highestEquiv (h : T.IsMax) : UDual G ≃ C.Xplus :=
  Equiv.ofBijective
    (fun τ ↦ ⟨⟨C.highest τ, C.highest_mem_X h τ⟩, C.dominant_highest h τ⟩)
    ⟨fun _ _ he ↦ C.highest_injective h (congrArg (fun a : C.Xplus ↦ a.val.val) he),
      fun m ↦ by
        obtain ⟨τ, hτ⟩ := C.exists_highest h m.val.property m.property
        exact ⟨τ, Subtype.ext (Subtype.ext hτ)⟩⟩

lemma highestEquiv_apply : (C.highestEquiv hT σ).val.val = C.highest σ := rfl

@[simp]
lemma highest_symm (m : C.Xplus) : C.highest ((C.highestEquiv hT).symm m) = m.val.val :=
  congrArg (fun a : C.Xplus ↦ a.val.val) ((C.highestEquiv hT).apply_symm_apply m)

lemma highest_mem_of_mult_pos {x : URep.Class G} (h : 0 < x.mult σ) :
    C.highest σ ∈ T.weights x :=
  Multiset.count_pos.mp (h.trans_le (C.mult_le_count hT x σ))

omit hT

variable {C} {x : URep.Class G} {m : T.h}

lemma IsHighest.highest_le (h : C.IsHighest x m) (hT : T.IsMax) (τ : UDual G)
    (hm : 0 < x.mult τ) : C.RootLE (C.highest τ) m :=
  h.2 _ (C.highest_mem_of_mult_pos hT τ hm)

lemma IsHighest.exists_highest (h : C.IsHighest x m) (hT : T.IsMax) :
    ∃ τ : UDual G, C.highest τ = m :=
  C.exists_highest hT h.mem_X (h.dominant hT)

lemma IsHighest.mult_eq (h : C.IsHighest x m) (hT : T.IsMax)
    {τ : UDual G} (he : C.highest τ = m) : x.mult τ = (T.weights x).count m := by
  subst m
  exact C.mult_eq_count hT x τ fun n hn hle ↦ hle.antisymm (h.2 n hn)

lemma IsTopWeight.mult_eq (h : C.IsTopWeight x m) (hT : T.IsMax)
    {τ : UDual G} (he : C.highest τ = m) : x.mult τ = 1 :=
  (h.isHighest.mult_eq hT he).trans h.1

variable (C)
include hT

lemma isTopWeight_mul (τ : UDual G) :
    C.IsTopWeight (σ.val * τ.val) (C.highest σ + C.highest τ) :=
  (C.isTopWeight_highest hT σ).mul (C.isTopWeight_highest hT τ)

end SubTor.Chamber

end OAI.LieTheory.Langlands
