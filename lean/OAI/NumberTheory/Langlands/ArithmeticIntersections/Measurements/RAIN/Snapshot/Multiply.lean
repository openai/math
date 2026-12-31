module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Reprice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitOrder

/-!
# Amplifying both prices at once
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

omit [Fintype J] in
lemma fresh (x y : Snapshot c B τ L) :
    ∃ e, Disjoint x.osc.dom (y.rename e).osc.dom := by
  let K : Kit c.s p N L := ⟨y.osc, ∅⟩
  obtain ⟨e, _, h⟩ := Kit.exists_apart .empty K ⟨x.osc, ∅⟩
  exact ⟨e, (Kit.empty_apart.mp h).symm⟩

lemma amplify [Process] [Helpers] {x : Snapshot c B τ L} (hx : x.WF)
    (n : ℕ) (hn : 0 < n) :
    ∃ (M : Type) (_ : Finite M) (z : Snapshot c B τ M),
      Replica x n z ∧
      (∀ b, (z.fund b).price = n • (x.fund b).price) ∧
      (∀ b, (z.target b).price = n • (x.target b).price) := by
  induction n,hn using Nat.le_induction with
  | base =>
    exact ⟨_, _, x, .single, fun _ => (one_smul ..).symm, fun _ => (one_smul ..).symm⟩
  | succ n _ ih =>
    obtain ⟨M, _, z, h, hf, ht⟩ := ih
    have hz := h.wf hx
    let f : M × L → M := Prod.fst
    let g : M × L → L := Prod.snd
    obtain ⟨e,hd⟩ := (z.pull f).fresh (x.pull g)
    refine ⟨_, _, _, .blend (h.pull f) (.rename e (.pull g .single)) hd, fun b => ?_,
      fun b => ?_⟩
    · rw [fund_blend (hz.pull _) ((hx.pull _).rename _) hd, fund_rename (hx.pull _),
        fund_pull hz, fund_pull hx, Probe.price_prod, hf, succ_nsmul]
    · rw [target_blend (hz.pull _) ((hx.pull _).rename _) hd, target_rename (hx.pull _),
        target_pull hz, target_pull hx, Probe.price_prod, ht, succ_nsmul]

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
