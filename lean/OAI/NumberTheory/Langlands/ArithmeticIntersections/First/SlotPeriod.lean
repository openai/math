module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BinSlit
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# Periodicity of digit slots
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open Digit OrdFrame _root_.NumberField

variable {p : ℕ} [Fact p.Prime]

section

variable (p) (K : Type) [Field K] (ι : Type) [Fintype ι] (l : ℕ+)
  [PeriodFacts p (ι → OKMod K l)]

lemma frob_page (j : ℤ) (x : ι → AinfOrder p K) :
    DA.frob p _ j (page p K ι l x) = page p K ι l (AinfOrder.phi p K j ∘ x) := by
  induction x using orderPage_induction with
  | coe x =>
    rw [page_coe, frob_ι, ← page_coe]
    congr 1
    ext i
    exact (AinfOrder.phi_right ..).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    congr 1
    ext i
    exact (map_add ..).symm
  | smul a x hx =>
    rw [map_smul, frob_smul, hx, ← map_smul]
    congr 1
    ext i
    simp [Algebra.smul_def, AinfOrder.phi_left]

lemma frobRaw_ink (j : ℤ) (I : Ideal (AinfOrder p K)) :
    frobRaw j (ink p K ι l I) = ink p K ι l (I.map (AinfOrder.phi p K j)) := by
  have send (j : ℤ) (I) {y} (hy : y ∈ ink p K ι l I) :
      locFrob j y ∈ ink p K ι l (I.map (AinfOrder.phi p K j)) := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [LinearMap.comp_apply, locFrob_inc, frob_page]
    exact ⟨_, (mem_plate ..).mpr (fun i ↦ Ideal.mem_map_of_mem _ ((mem_plate ..).mp hx i)), rfl⟩
  ext y
  rw [show y = locFrob j (locFrob (-j) y) by rw [← locFrob_add, add_neg_cancel, locFrob_zero],
    locFrob_mem]
  refine ⟨send _ _, fun hy ↦ ?_⟩
  have h := send (-j) _ hy
  rw [← locFrob_add, neg_add_cancel, locFrob_zero, AinfOrder.phi_neg,
    Ideal.map_symm, Ideal.comap_map_of_bijective _ (AinfOrder.phi p K j).bijective] at h
  exact h

end

variable [PeriodAPI] [BoxBranchAPI] {o : OrdFrame} {F : GField}
  (ι : F →+* Cp p) (m : Axes o) {W : Width o}
  (hp : W.Pure p) (X : Profile F.G)

include hp

theorem slotV_period (v : ℕ → ℕ) (H : ℝ) (n : ℕ) :
    FPeriodic (slotV ι m W X v H n) := by
  have : PPower p (m.ι n → OKMod F (W.L n)) := hp.vec F m n
  intro j u
  unfold slotV readInk
  rw [frobRaw_ink, map_slotIdeal]

theorem slot_period (H : ℝ) (n : ℕ) : FPeriodic (slot ι m W X H n) :=
  slotV_period ι m hp X 0 H n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
