module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion

/-!
# Codimensions and jump sums

Thanks to `OAI/NumberTheory/BirchSwinnertonDyer/BSD/ArtinTrace.lean` (this project) for the global version; here
we pair in local layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Herbrand
open scoped Classical

variable {G G' : Type} [Group G] [Group G'] (V : FiniteRep ℂ G)

def fee (S : Subgroup G) : ℝ :=
  V.dim - (V.pull S.subtype).invDim

theorem fee_int (S : Subgroup G) : ∃ z : ℤ, fee V S = z :=
  ⟨V.dim - ((V.pull S.subtype).invDim : ℤ), by simp [fee]⟩

theorem fee_nonneg (S : Subgroup G) : 0 ≤ fee V S :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))

theorem fee_map (S : Subgroup G') (φ : G' →* G) :
    fee (V.pull φ) S = fee V (S.map φ) := by
  have e : (V.ρ.pull ((S.map φ).subtype)).invariants =
      ((V.ρ.pull φ).pull S.subtype).invariants := by
    ext x
    exact ⟨fun h g ↦ h ⟨φ g.1, g.1, g.2, rfl⟩,
      by rintro h ⟨_, g, hg, rfl⟩; exact h ⟨g, hg⟩⟩
  unfold fee FiniteRep.invDim
  change _ = (V.dim : ℝ) - Module.finrank ℂ (V.ρ.pull (S.map φ).subtype).invariants
  rw [e]

private theorem inv_iff (S : Subgroup G) :
    (V.pull S.subtype).invDim = V.dim ↔ S ≤ V.ρ.ker := by
  constructor
  · intro h g hg
    rw [MonoidHom.mem_ker]
    ext x
    have e : (V.pull S.subtype).ρ.invariants = ⊤ := Submodule.eq_top_of_finrank_eq h
    exact (show x ∈ (V.pull S.subtype).ρ.invariants from e.symm ▸ trivial) ⟨g,hg⟩
  · intro h
    have e : (V.pull S.subtype).ρ.invariants = ⊤ := by
      apply eq_top_iff.mpr
      intro x _ g
      change V.ρ g x = x
      rw [show V.ρ g = 1 from h g.property]
      rfl
    unfold FiniteRep.invDim
    rw [e, finrank_top]

theorem fee_line (S : Subgroup G) (hd : V.dim = 1) :
    fee V S = if S ≤ V.ρ.ker then 0 else 1 := by
  split
  · exact sub_eq_zero.mpr (Nat.cast_inj.mpr ((inv_iff ..).mpr ‹_›).symm)
  · have m : (V.pull S.subtype).invDim < V.dim := lt_of_le_of_ne
      (Submodule.finrank_le _) (mt (inv_iff ..).mp ‹_›)
    have e : (V.pull S.subtype).invDim = 0 := by omega
    simp [fee, hd, e]

theorem fee_bot : fee V ⊥ = 0 := by
  rw [fee, (inv_iff ..).mpr bot_le, sub_self]

variable [Fintype G]

theorem fee_expect (S : Subgroup G) :
    (fee V S : ℂ) =
      (Law.subgroup S).expect (fun σ ↦ V.character 1 - V.character σ) := by
  rw [fee, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
  suffices (Law.subgroup S).expect V.character = (V.pull S.subtype).invDim by
    rw [← this, ← show V.character 1 = (V.dim : ℂ) from V.ρ.char_one]
    conv_lhs => lhs; rw [← Law.expect_const (Law.subgroup S) (V.character 1)]
    simp only [Law.expect, smul_sub, Finset.sum_sub_distrib]
  rw [Law.expect_subgroup, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    FiniteRep.invDim, ← Representation.character_invariants_dim]
  rfl

theorem jump_fee {D : ℕ → Subgroup G} (h : IsLower D) :
    ∑ σ, jump D σ * (V.character 1 - V.character σ) =
      Nat.card (D 0) * ((∫ r in Set.Ioi (-1 : ℝ), fee V (upper D r) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp_rw [fee_expect]
  rw [h.isUpper.integral_expect (fun σ ↦ V.character 1 - V.character σ) (sub_self _), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  by_cases hs : σ = 1
  · simp [hs]
  rw [h.mass_eq hs, Complex.real_smul]
  push_cast
  have : (Nat.card (D 0) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty
