module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Asymptotic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Asymptotic for one jet in the reference law
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

variable {ι : Type} [Finite ι] (u : Factorial)
  (P : ι → Pencil) [∀ i, (P i).IsArith] {a : ι → ℚ}

theorem reference_jet_range (ha : ∀ j, 0 < a j) (i : ι) (x : (P i).Point) :
    ∃ B : ℝ, ∀ w t : ℝ, max 0 (1 - max t 0 / (a i : ℝ)) * w⁺ -
      reference u P a w (.atom (.jet i x)) t ∈ Set.Icc 0 B := by
  classical
  cases nonempty_fintype ι
  obtain ⟨F,hx⟩ := Pencil.IsArith.goodPoint x
  let C : Canvas := ⟨u,F,Canvas.volume a,Canvas.volume_pos ha⟩
  have hv : Canvas.volume a / C.c = 1 := div_self C.c_pos.ne'
  obtain ⟨B,-,h⟩ := Canvas.jet_length_bound (C := C) ha hx
  refine ⟨B, fun w t => ?_⟩
  have hp : (w • Pole.H).Valid C.F := Pole.Valid.H.smul _
  have he : ∀ m ∈ (Term.atom (Marker.jet i x)).vars, m.AtLevel C.F := by
    simpa [Marker.AtLevel] using hx
  have hh := Canvas.size_eval a hp he t
  rw [Term.eval,Canvas.mark,hv,one_mul,Pole.width_smul,Pole.width_H,mul_one] at hh
  have hh' := h _ hp t
  rwa [Canvas.len_obj,posPart_of_nonneg (show 0 ≤ a from fun j => (ha j).le),
    hv,one_mul,Pole.width_smul,Pole.width_H,mul_one,hh] at hh'

theorem reference_jet_bound (ha : ∀ j, 0 < a j) (i : ι) (x : (P i).Point) :
    ∃ B : ℝ, ∀ w t : ℝ, |reference u P a w (.atom (.jet i x)) t -
      max 0 (1 - max t 0 / (a i : ℝ)) * w⁺| ≤ B := by
  obtain ⟨B,h⟩ := reference_jet_range u P ha i x
  refine ⟨B, fun w t => ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (h w t).1]
  exact (h w t).2


theorem reference_jet_exact (ha : ∀ j, 0 < a j) (i : ι) (x : (P i).Point)
    (hbin : ∀ m r, PowerSeries.coeff r ((P i).term x m) ∈ ({0,1} : Set Qbar))
    (w t : ℝ) :
    reference u P a w (.atom (.jet i x)) t =
      max 0 (1 - max t 0 / (a i : ℝ)) * w⁺ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨F,hx⟩ := Pencil.IsArith.goodPoint x
  let C : Canvas := ⟨u,F,Canvas.volume a,Canvas.volume_pos ha⟩
  have hv : Canvas.volume a / C.c = 1 := div_self C.c_pos.ne'
  have hp : (w • Pole.H).Valid C.F := Pole.Valid.H.smul _
  have he : ∀ m ∈ (Term.atom (Marker.jet i x)).vars, m.AtLevel C.F := by
    simpa [Marker.AtLevel] using hx
  have hh := (Canvas.size_eval a hp he t).symm
  rwa [Term.eval,Canvas.mark,Canvas.jet_length_exact ha hx hbin hp,Canvas.len_obj,
    posPart_of_nonneg (show 0 ≤ a from fun j => (ha j).le),hv,one_mul,one_mul,
    Pole.width_smul,Pole.width_H,mul_one] at hh

namespace Pencil

lemma line_binary {x : line.Point} (hx : x = some 0 ∨ x = none) (m r) :
    PowerSeries.coeff r (line.term x m) ∈ ({0,1} : Set Qbar) := by
  rcases hx with rfl|rfl <;> simp [PencilData.term, PowerSeries.coeff_X_pow] <;> tauto

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
