module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Block
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Splitting a block jet into ordinary jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial
open scoped Polynomial
open MPoly (slice)

variable {μ K : Type*} [Field K] (i : μ) {m : ℕ} {p q : MvPolynomial μ K}

def Branches (x : K) (f : Fin m → K) : Prop :=
  Function.Injective f ∧ Polynomial.X^m - Polynomial.C x =
    ∏ j, (Polynomial.X - Polynomial.C (f j))

theorem Branches.dvd {x : K} {f : Fin m → K} (hf : Branches x f) (k) :
    factor i m x k ∣ p ↔ ∀ j, (X i - C (f j))^k ∣ p := by
  have h : (X i ^ m - C x) = (∏ j, (X i - C (f j)) : MvPolynomial μ K) := by
    have := congrArg (Polynomial.aeval (X i : MvPolynomial μ K)) hf.2
    simpa using this
  rw [factor, h, ← Finset.prod_pow]
  refine ⟨fun hp j => dvd_trans (Finset.dvd_prod_of_mem (fun j => (X i - C (f j))^k) (Finset.mem_univ j)) hp,
    Fintype.prod_dvd_of_coprime ?_⟩
  intro j k ne
  apply IsCoprime.pow
  have := (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hf.1.ne ne)).isUnit).map
    (Polynomial.aeval (X i : MvPolynomial μ K)).toRingHom
  simpa using this

theorem Branches.of_map {L : Type*} [Field L] (u : K →+* L) (x : K) (f : Fin m → K)
    (h : Branches (u x) (u ∘ f)) : Branches x f := by
  refine ⟨h.1.of_comp, Polynomial.map_injective u u.injective ?_⟩
  simpa [Polynomial.map_prod] using h.2

theorem exists_branches [CharZero K] [IsAlgClosed K] (hm : 0 < m) (x : K) (hx : x ≠ 0) :
    ∃ f : Fin m → K, Branches x f := by
  let g := Polynomial.X^m - Polynomial.C x
  let s : Finset K := ⟨g.roots,Polynomial.nodup_roots <|
    Polynomial.separable_X_pow_sub_C x (by exact_mod_cast hm.ne') hx⟩
  have hs : s.card = m :=
    ((IsAlgClosed.splits g).natDegree_eq_card_roots.symm).trans (Polynomial.natDegree_X_pow_sub_C ..)
  let e := (s.equivFinOfCardEq hs).symm
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
  trans ∏ y ∈ s, (Polynomial.X - Polynomial.C y)
  · exact (IsAlgClosed.splits g).eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C _ hm.ne')
  · rw [← Finset.prod_attach]
    exact (e.prod_comp (fun y => Polynomial.X - Polynomial.C y.val)).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
