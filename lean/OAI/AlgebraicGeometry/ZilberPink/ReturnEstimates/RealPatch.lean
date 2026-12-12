module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Gap
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlgebraicLoad
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.SamplePoints

/-!
# Real CAD patch

Extract explicit exponent dependence in `ReturnBounds.Heights.SamplingProof`.
Includes copied and modified code;
-/
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.IteratedPeriods PeriodBounds.ReturnBounds.Heights.Bit Topology

variable {ι : Type}

def RealCover (ι : Type) : Prop :=
  ∃ N : ℕ, N = 7056^(Nat.card ι) ∧ N ≠ 0 ∧ ∀ q : ℝ, Nat.card ι + (4:ℝ) ≤ q →
    ∀ x : ι → ℝ, Patch x q (q^N)

lemma RealCover.equiv {κ : Type} (e : ι ≃ κ) (h : RealCover ι) : RealCover κ := by
  obtain ⟨N,he,hN,H⟩ := h
  refine ⟨N,by rwa [← Nat.card_congr e],hN, fun q hq x => ?_⟩
  obtain ⟨B,_,_,a,calm,b,c,hb,cheap⟩ := H q (by rwa [Nat.card_congr e]) (x ∘ e)
  refine ⟨B,inferInstance,inferInstance, fun u => a u ∘ e.symm, ?_, b,c,
    by ext; simp [hb], cheap.comp e.symm⟩
  refine ⟨continuous_pi (fun i => (continuous_apply _).comp calm.continuous), fun u => ?_⟩
  obtain ⟨M,hM,loc⟩ := calm.locally u
  exact ⟨M,hM,loc.mono fun _ h => h.comp e.symm.injective⟩

lemma realCover (ι : Type) [Finite ι] : RealCover ι := by
  refine Finite.induction_empty_option (P := RealCover) RealCover.equiv ?_ ?_ ι
  · refine ⟨1,by simp,one_ne_zero,fun q hq x => ?_⟩
    refine ⟨Unit,inferInstance,inferInstance,fun _ => x,
      calm_of_int (by scl only [hq]) continuous_const (fun _ _ _ _ => id), (),(),rfl,?_⟩
    rw [Subsingleton.elim (up x) 0]
    exact OAI.NumberTheory.Transcendence.Arith.HasBoundedHeightCost.zero.mono (by scl only [hq])
  · rintro ι _ ⟨N,he,hN,H⟩
    refine ⟨7*(36*(7*(N*4))), ?_, by simp [hN], fun q hq x => ?_⟩
    · rw [he, show Nat.card (Option ι) = Nat.card ι + 1 by
        simp [Nat.card_eq_fintype_card], pow_succ]
      ring
    have h : Nat.card ι + (4:ℝ) ≤ q := by
      rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at hq
      scl only [hq]
    rw [pow_mul,pow_mul,pow_mul,pow_mul]
    have one : 1 ≤ q := by scl only [h]
    have hd : q ≤ ((q^7)^36)^7 :=
      ((le_self_pow₀ one (by decide : 7 ≠ 0)).trans (le_self_pow₀
        (one_le_pow₀ one) (by decide : 36 ≠ 0))).trans
        (le_self_pow₀ (one_le_pow₀ (one_le_pow₀ one)) (by decide : 7 ≠ 0))
    exact extend x hq le_rfl (le_self_pow₀ (one.trans hd) hN) (H _ (h.trans hd) _)

public theorem realPatch [Finite ι] {q : ℝ} (hq : Nat.card ι + (4:ℝ) ≤ q)
    (x : ι → ℝ) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : PreconnectedSpace B)
      (a : B → ι → ℝ) (b c : B),
      a b = x ∧ Continuous a ∧
      (∀ z, SignEq q x (a z)) ∧
      (∀ z, GapControlled q q (𝓝 z) (fun t i => (a t i : ℂ))) ∧
      Load (fun i => (a c i : ℂ))
        (q^(7056^Nat.card ι : ℕ)) (q^(7056^Nat.card ι : ℕ)) := by
  obtain ⟨_,rfl,-,H⟩ := realCover ι
  obtain ⟨B,_,_,a,calm,b,c,rfl,h⟩ := H q hq x
  refine ⟨B, inferInstance, inferInstance, a, b, c, rfl, calm.continuous, ?_, calm.locally,
    h.finite, h.pos, h.degree, h.height⟩
  exact fun z _ hp => (calm.intSign (by linarith) hp).apply_eq_of_preconnectedSpace b z

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
