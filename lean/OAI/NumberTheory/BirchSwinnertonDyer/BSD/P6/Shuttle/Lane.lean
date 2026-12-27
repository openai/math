module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Branches of the given parity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Brand

abbrev Lane (p : Nat.Primes) (e : ℤ) := {τ : Branch p // sign τ = e}

open Module

private lemma card_half {ι : Type} [Fintype ι] (P : ι → Prop) (f : Equiv.Perm ι)
    (h : ∀ i, P i ↔ ¬ P (f i)) :
    Nat.card (Subtype P) * 2 = Nat.card ι := by
  classical
  let iso : Subtype P ≃ {i // ¬ P i} := f.subtypeEquiv h
  have c := Fintype.card_congr iso
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_two, c]
  nth_rw 1 [← c]
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl P)

variable (p : Nat.Primes)

private lemma lane_card {e : ℤ} (he : e = 1 ∨ e = -1) :
    Nat.card (Lane p e) * 2 = period p := by
  have c : Nat.card (Branch p) = period p := by
    simp [Branch, Nat.card_eq_fintype_card, ZMod.card]
  refine (card_half (fun τ : Branch p => sign τ = e) (Equiv.addRight 1) ?_).trans c
  intro τ
  change sign τ = e ↔ ¬ sign (τ + 1) = e
  have h := sign_nat p (τ.val + 1)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, pow_succ, mul_neg_one] at h
  change sign (τ + 1) = -sign τ at h
  rcases sign_cases τ with h' | h' <;> omega

/-- Representatives modulo ±1. -/
abbrev Dent := {x : Δ p // x.val.val < (-x).val.val}

private lemma dent_lt (x : Δ p) : x.val.val ≠ (-x).val.val := by
  intro h
  have eq : x = -x := Units.ext (ZMod.val_injective _ h)
  apply Δ_neg_ne p
  exact mul_right_cancel (show -1 * x = 1 * x by rw [neg_one_mul, one_mul]; exact eq.symm)

private lemma dent_card :
    Nat.card (Dent p) * 2 = period p := by
  refine (card_half (fun x : Δ p => x.val.val < (-x).val.val)
    (Equiv.mulLeft (-1)) ?_).trans (card_Δ p)
  intro x
  simp only [Equiv.coe_mulLeft, neg_one_mul, neg_neg]
  have := dent_lt p x
  omega

lemma exists_dent (x : Δ p) : ∃ i : Dent p, x = i.val ∨ x = -i.val := by
  rcases lt_or_gt_of_ne (dent_lt p x) with h | h
  · exact ⟨⟨x,h⟩, Or.inl rfl⟩
  · exact ⟨⟨-x, by rwa [neg_neg]⟩, Or.inr (neg_neg x).symm⟩

variable (e : ℤ) (F : Type) [CommRing F] [Algebra ℤ_[p.val] F]

/-- Monomials in the tame factor over F. -/
def teeth : Δ p →* (Lane p e → F) where
  toFun x τ := algebraMap ℤ_[p.val] F (turn τ.val x)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

lemma teeth_apply (x) (τ) :
    teeth p e F x τ = algebraMap ℤ_[p.val] F (turn τ.val x) := rfl

lemma teeth_neg (x) : teeth p e F (-x) = e • teeth p e F x := by
  ext τ
  rw [← neg_one_mul x, map_mul, Pi.mul_apply, teeth_apply, turn_neg_val, τ.property, map_intCast]
  simp

private lemma teeth_span :
    ⊤ ≤ Submodule.span F (Set.range (fun i : Dent p => teeth p e F i.val)) := by
  classical
  let V := Submodule.span F (Set.range (fun i : Dent p => teeth p e F i.val))
  have mem (x) : teeth p e F x ∈ V := by
    obtain ⟨i,rfl|rfl⟩ := exists_dent p x
    · exact Submodule.subset_span ⟨i,rfl⟩
    · rw [teeth_neg]
      exact zsmul_mem (show teeth p e F i.val ∈ V from Submodule.subset_span ⟨i,rfl⟩) _
  have closed (x) (v) (hv : v ∈ V) : teeth p e F x * v ∈ V := by
    refine Submodule.span_induction (p := fun v _ => teeth p e F x * v ∈ V) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i,rfl⟩
      rw [← map_mul]
      exact mem _
    · rw [mul_zero]; exact V.zero_mem
    · intro a b _ _ ha hb
      rw [mul_add]; exact V.add_mem ha hb
    · intro c a _ ha
      rw [mul_smul_comm]; exact V.smul_mem _ ha
  have lag (τ : Lane p e) (s : Finset (Lane p e)) (h : τ ∉ s) :
      ∃ v ∈ V, v τ = 1 ∧ ∀ σ ∈ s, v σ = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, mem 1, by simp⟩
    | @insert σ s _ ih =>
      simp only [Finset.mem_insert, not_or] at h
      obtain ⟨v,hv,hτ,hrest⟩ := ih h.2
      obtain ⟨x,hx⟩ := signed_sep p (τ.property.trans σ.property.symm) (Subtype.coe_injective.ne h.1)
      have hx' := hx.map (algebraMap ℤ_[p.val] F)
      rw [map_sub, ← teeth_apply, ← teeth_apply] at hx'
      obtain ⟨c,hc⟩ := hx'.exists_left_inv
      refine ⟨_, V.smul_mem c (V.sub_mem (closed x v hv) (V.smul_mem (teeth p e F x σ) hv)), ?_, ?_⟩
      · simpa [hτ]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp
        · simp [hrest i hi]
  have single (τ) : Pi.single τ 1 ∈ V := by
    obtain ⟨v,hv,hτ,hrest⟩ := lag τ (Finset.univ.erase τ) (by simp)
    suffices v = Pi.single τ 1 by rwa [← this]
    ext σ
    by_cases h : σ = τ
    · simp [h,hτ]
    · simp [h, hrest σ (by simp [h])]
  rw [← (Pi.basisFun F (Lane p e)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨τ,rfl⟩
  rw [Pi.basisFun_apply]
  exact single τ

/-- Tame monomials are a basis on the parity quotient. -/
theorem teeth_basis [Nontrivial F] (he : e = 1 ∨ e = -1) :
    ∃ b : Basis (Dent p) F (Lane p e → F), ∀ i, b i = teeth p e F i.val := by
  have card : Fintype.card (Dent p) = finrank F (Lane p e → F) := by
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have := dent_card p
    have := lane_card p he
    omega
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ (teeth_span p e F) card, ?_⟩
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
