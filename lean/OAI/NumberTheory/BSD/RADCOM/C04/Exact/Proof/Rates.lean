module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Vertex degrees proportional to multiplier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Table OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet}

def SD (W : Coh) [W.Here] (P : GoodSet) : Prop :=
  ∀ ⦃F G : W.C.RF⦄, F.IsRF P → G.IsRF P → ∀ i,
    W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ

structure Rates (W : Coh) [W.Here] (P : GoodSet) (σ : SlotV → ℝ) : Prop where
  tape (w) : σ (.tape w) = 0
  eq {F : W.C.RF} (hf : F.IsRF P) (i) : W.d (F.obj i) = F.ρ * σ i

lemma Rates.exists_of_SD (s : W.SD P) : ∃ σ, W.Rates P σ := by
  by_cases e : ∃ G : W.C.RF, G.IsRF P ∧ G.ρ ≠ 0
  · obtain ⟨G,hg,p⟩ := e
    refine ⟨fun i => W.d (G.obj i) / G.ρ, ?_, ?_⟩
    · intro w
      have z : W.d (G.obj (.tape w)) = 0 := (hg.tape.neutral w).eq
      rw [z, zero_div]
    · intro F hf i
      rw [← mul_div_assoc, eq_div_iff p, s hf hg, mul_comm]
  · refine ⟨fun _ => 0, fun _ => rfl, ?_⟩
    intro F hf i
    have hz : F.ρ = 0 := by_contra fun h => e ⟨_,hf,h⟩
    rw [mul_zero, hf.ρ_eq_zero_iff.mp hz]
    simp

lemma SD.deg_eq (s : W.SD P) {F G : W.C.RF}
    (hf : F.IsRF P) (hg : G.IsRF P) (e : F.ρ = G.ρ) (i) :
    W.d (F.obj i) = W.d (G.obj i) := by
  obtain ⟨_,h⟩ := Rates.exists_of_SD s
  rw [h.eq hf, h.eq hg, e]

end OAI.NumberTheory.BSD.RADCOM.Coh
