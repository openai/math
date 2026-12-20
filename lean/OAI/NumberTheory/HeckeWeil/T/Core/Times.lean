module
public import OAI.NumberTheory.HeckeWeil.T.Core.View
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# Many products

Many-factor multiplicativity (adapting `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [Field K] {p : Book E K} {I X : Type}
variable [Finite X]

/-- Multiplicativity and local reindexing invariance. -/
structure Times (p : Book E K) : Prop where
  val_iso {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {T : X → K} {U : Y → K} (f : X ≃ Y)
      (r : ∀ a x y, L.rel a x y ↔ M.rel a (f x) (f y))
      (hm : ∀ x, T x = U (f x)) : p.val L T = p.val M U
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  one {X : Type} [Finite X] [Unique X] (L : Layout E X) : p.val L 1 = 0

namespace Times

variable (h : Times p)
include h

-- As in OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout E (A i)) (T) :
    p.val (Layout.pi L) (tpi T) = ∑ i, p.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty, show tpi T = 1 by ext; simp]
    exact h.one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← h.val_tmul]
  refine h.val_iso (Equiv.piSplitAt i A) ?_
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
  refine fun a x y => ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
  by_cases e : j = i
  · subst j; exact r.1
  · exact r.2 ⟨j, e⟩
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow (L : Layout E X) (T) (n : ℕ) :
    p.val (L.pow n) (tpow T n) = n • p.val L T := by
  simp [Layout.pow, tpow, h.val_tpi]

end Times

variable [NormedAddCommGroup E] {C : Tariff K}
variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)]

namespace Rules

variable (h : Rules C p)
include h

lemma times : Times p where
  val_iso := h.val_iso
  val_tmul := h.val_tmul
  one _ := by rw [← h.vval_view, h.vval_subsingleton, Pi.one_apply, C.scalar_one]

lemma val_tpi (L : ∀ i, Layout E (A i)) (T) :
    p.val (Layout.pi L) (tpi T) = ∑ i, p.val (L i) (T i) :=
  h.times.val_tpi ..

lemma val_tpow (L : Layout E X) (T) (n : ℕ) :
    p.val (L.pow n) (tpow T n) = n • p.val L T :=
  h.times.val_tpow ..

lemma vval_pi (V : ∀ i, View E (A i)) (T) :
    p.vval (View.pi V) (tpi T) = ∑ i, p.vval (V i) (T i) := by
  rw [h.vval_encode (M := Layout.pi fun i => (V i).layout)
      (fun x i => (V i).encode (x i)) (by simp),
    View.push_tpi (fun i => (V i).encode), h.val_tpi]
  rfl

lemma vval_pow (V : View E X) (T) (n : ℕ) :
    p.vval (V.pow n) (tpow T n) = n • p.vval V T := by
  simp [View.pow, tpow, h.vval_pi]

lemma real_tmul {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    p.real (L.prod M) (tmul T U) = p.real L T + p.real M U := by
  apply WithBot.coe_injective
  rw [WithBot.coe_add, h.coe_real _ (OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero hT hU),
    h.coe_real _ hT, h.coe_real _ hU, h.val_tmul]

lemma real_tpi (L : ∀ i, Layout E (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    p.real (Layout.pi L) (tpi T) = ∑ i, p.real (L i) (T i) := by
  apply WithBot.coe_injective
  rw [WithBot.coe_sum, h.coe_real _ (OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero hT), h.val_tpi]
  exact Finset.sum_congr rfl fun i _ => (h.coe_real _ (hT i)).symm

end Rules

lemma Tariff.mass_pi (C : Tariff K) (T : ∀ i, A i → K) :
    C.mass (tpi T) = ∑ i, C.mass (T i) :=
  (C.massRules ℝ).val_tpi (fun _ => Layout.atom 0 _) T

lemma Tariff.mass_pow (C : Tariff K) (T : X → K) (n : ℕ) :
    C.mass (tpow T n) = n • C.mass T :=
  (C.massRules ℝ).val_tpow (Layout.atom 0 _) T n

end OAI.NumberTheory.HeckeWeil.T
