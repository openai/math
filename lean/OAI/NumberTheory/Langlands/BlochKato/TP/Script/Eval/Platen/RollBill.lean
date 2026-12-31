module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Rolling
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Paired bleach budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] [OpenSea C]
variable {d e : Type} [Fintype d] [Fintype e] {Y Z : C}
variable [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]

namespace Platen

variable (p : Platen d Y) (q : Platen e Z)

variable [Division.Laws] [Abel C] [Measured C] [TensorMeasured C]

omit [TensorMeasured C] [Division.Laws] [OpenSea C] [Framed.FlatProductLaw] in
lemma billed_via (z : Still (d ⊕ d) Y) (u : Vect d) (A : Sb Y) (δ : ℝ)
    (t : IsoA Y Z)
    (h : ∀ c f, f ∈ unary 2 → ∃ S : Sb Z, rk S ≤ rk (t.hom.push A) + δ ∧
      (z.bleach u c f ≫ₐ t.hom).push A ≤ S ∧
      ∀ i, (z.bleach u c (Pattern.col i) ≫ₐ t.hom).push A ≤ S) :
    z.Billed u A δ := by
  intro c f hf
  obtain ⟨S,r,a,b⟩ := h c f hf
  have sent (v : Mor Y Y) (hv : (v ≫ₐ t.hom).push A ≤ S) : v.Sends A (t.inv.push S) := by
    change A ≤ v.pull (t.inv.push S)
    apply Mor.push_le_iff.mp
    simpa only [← Mor.seq_push,Mor.seq_assoc,t.hom_inv,Mor.seq_aid] using t.inv.push_mono hv
  exact ⟨t.inv.push S, le_trans ((len C).sb_push_le ..) (r.trans
    (add_le_add_left ((len C).sb_push_le ..) _)),sent _ a,fun i => sent _ (b i)⟩

omit [Scalar C] [Sea C] [OpenSea C] [Division] [TorsionData] [TorsionLaws]
  [Division.Laws] [Framed.FlatProductLaw] in
private lemma slim {M N : C} {A S : Sb (M ⊗ₒ Y)} (B : Sb (N ⊗ₒ Z))
    {δ ε : ℝ} (h : RollSmall Y Z δ ε) (r : rk S ≤ rk A + δ * len C M) :
    rk S * rk B ≤ rk A * rk B + ε * (len C M * len C N) := by
  apply (mul_le_mul_of_nonneg_right r ((len C).sb_nonneg B)).trans
  rw [add_mul]
  apply add_le_add_right
  calc
    _ ≤ (δ * len C M) * (len C N * len C Z) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.1 ((len C).nonneg M))
      rw [← len_tObj, ← Sb.rk_top]
      exact rk_mono (show B ≤ ⊤ from le_top)
    _ = (δ * len C Z) * (len C M * len C N) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.2)
        (mul_nonneg ((len C).nonneg M) ((len C).nonneg N))
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((len C).nonneg Y)) h.1

lemma Focused.duo {δ ε : ℝ} (h : RollSmall Y Z δ ε)
    {m : ℕ} {A U B : Sb Y} {A' U' B' : Sb Z}
    (hp : p.Focused m A U B δ) (hq : q.Focused m A' U' B' δ) :
    (p.duo q).Focused m (A.tensor A') (U.tensor U') (B.tensor B') ε where
  merge := p.merge_pair q h hp hq
  billed i := by
    change Still.Billed _ _ ((tLeft (p.D ⊗ₒ q.D)).sub _) (ε * len C (p.D ⊗ₒ q.D))
    apply billed_via _ _ _ _ (tInterchange ..)
    intro c f hf
    rw [tray,len_tObj]
    cases i with
    | inl i =>
      obtain ⟨S,r,a,b⟩ := hp.billed i c f hf
      refine ⟨S.tensor ((tLeft q.D).sub B'), ?_, ?_, fun j => ?_⟩
      · rw [rk_pair,rk_pair]; exact slim _ h r
      · rw [bleach_left _ _ _ _ _ hf,Mor.seq_push,tray,Sb.push_tensor,Mor.aid_push]
        exact Sb.tensor_mono (Mor.push_le_iff.mpr a) le_rfl
      · rw [bleach_left _ _ _ _ _ (col_mem j),Mor.seq_push,tray,Sb.push_tensor,Mor.aid_push]
        exact Sb.tensor_mono (Mor.push_le_iff.mpr (b j)) le_rfl
    | inr i =>
      obtain ⟨S,r,a,b⟩ := hq.billed i c f hf
      refine ⟨((tLeft p.D).sub B).tensor S, ?_, ?_, fun j => ?_⟩
      · have h' : RollSmall Z Y δ ε := ⟨h.1,by rw [add_comm]; exact h.2⟩
        rw [rk_pair,rk_pair,mul_comm _ (rk S), mul_comm (rk ((tLeft p.D).sub B)),
          mul_comm (len C p.D)]
        exact slim _ h' r
      · rw [bleach_right _ _ _ _ _ hf,Mor.seq_push,tray,Sb.push_tensor,Mor.aid_push]
        exact Sb.tensor_mono le_rfl (Mor.push_le_iff.mpr a)
      · rw [bleach_right _ _ _ _ _ (col_mem j),Mor.seq_push,tray,Sb.push_tensor,Mor.aid_push]
        exact Sb.tensor_mono le_rfl (Mor.push_le_iff.mpr (b j))

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
