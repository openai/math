module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract.Harness

/-! # Picking active pins -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract

open Entangle Matrix Gap

def checkbook {I σ : Type} (M : Match I σ) (s : σ)
    (u v : Fin 2 → I → ℝ) (z : Port I → ℝ) : ℝ :=
  ∑ d, M.paid s (u d) (v d) (fun i => z (d,0,i)) (fun i => z (d,1,i))

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {α I σ : Type} [Fintype α] [Fintype I] [Fintype σ]
  [DecidableEq α] [DecidableEq I] {X : σ → C}
variable {M : Match I σ} {P : Placard X (Socket α I)} {h : Harness α I} {ε : ℝ}

variable (M P h ε) in
structure Paired : Prop where
  A s : ∃ u v : Fin 2 → I → ℝ,
    (∀ d i, i ∈ M.A → |u d i| ≤ ε) ∧
    (∀ d i, i ∈ M.A → |v d i - pm d| ≤ ε) ∧
    ∀ z, P.slope s (probe 0 (h.wire 0 *ᵥ z)) = checkbook M s u v z
  B s z : P.slope s (probe 1 (h.wire 1 *ᵥ z)) =
      checkbook M s 0 (fun d _ => pm d) z

theorem Paired.cal (p : Paired M P h ε) : (base M P h.wire).Calibrated ε where
  A s _ := p.A s
  B s _ := p.B s

omit [Fintype σ] in
lemma checkbook_sum (s) (u v : Fin 2 → I → ℝ) :
    ∑ k, checkbook M s u v (Pi.single k 1) = 0 := by
  simp only [checkbook, Match.paid]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp [Pi.single_apply, apply_ite (· ^ 2),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

theorem Paired.trace (p : Paired M P h ε) (s) : P.slope s (rawTrace h.wire) = 0 := by
  obtain ⟨u,v,-,-,hpa⟩ := p.A s
  have col (a k) : (fun i => h.wire a i k) = h.wire a *ᵥ Pi.single k 1 := by
    ext; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [rawTrace, Fin.sum_univ_two, col, map_add, map_sum, hpa, p.B, checkbook_sum, add_zero]

variable {sc : α → ℝ} {b : Knob I → Bool} {c : ℝ}

lemma Feed.pickB (p : Feed M P sc b c ε) (hL : h.L = M.A)
    (hR : ∀ s i, i ∈ M.A ↔ M.p s i ∈ h.R)
    (s z) :
    P.slope s (probe 1 (h.wire 1 *ᵥ z)) = checkbook M s 0 (fun d _ => pm d) z := by
  rw [p.paysB]
  simp only [Fintype.sum_prod_type, h.b_wire, Harness.b, posB, hL, ← hR]
  rw [Finset.sum_comm, checkbook]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_subset (Finset.subset_univ M.A)]
  · rw [Match.paid]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [hi, p.bits i hi]
    ring
  · intro i _ hi
    simp [hi]

theorem Feed.pick (p : Feed M P sc b c ε) :
    ∃ h : Harness α I, h.sc = sc ∧ Function.Injective h.tag ∧ Paired M P h ε := by
  obtain ⟨R,hR⟩ := p.right
  obtain ⟨A₀, tag, sub, inj, bh⟩ := p.paysA
  let h : Harness α I := ⟨M.A,R,sc,tag⟩
  refine ⟨h, rfl, inj, ?_, p.pickB rfl hR⟩
  intro s
  obtain ⟨u,v,hu,hv,ha⟩ := bh s
  refine ⟨fun d i => u (i,d), fun d i => v (i,d) * pm d, fun _ _ _ => hu _, ?_, ?_⟩
  · intro d i _
    rw [← sub_one_mul, abs_mul, show |pm d| = 1 by unfold pm; split <;> simp, mul_one]
    exact hv _
  intro z
  rw [ha (fun k => h.a k * z (posA k)) _ (fun i => h.a_wire z i)]
  simp only [Harness.a, h, posA, ← hR]
  rw [Finset.sum_comm, checkbook]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_subset sub]
  · rw [Match.paid]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [ite_eq_left hi, pm]
    split <;> ring
  · intro i _ hi
    simp [hi]

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract
