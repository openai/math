module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition

/-!
# Derivatives of album tapers
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case

set_option autoImplicit false

open Gauge

variable {G : Gauge} {p : ℋ (X 4)} {c : ℋ (X 4)} {f : ℋ (X 4 → ℝ)}

lemma sym_rise (h : G.Drift ⊤ f p c 1) : G.Sym ⊤ (fun x => rise (f x)) p c 1 :=
  ((h.clm ((8 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).sub (.const _)).smoothTransition

private lemma mul {g : ℋ (X 4 → ℝ)} (hf : G.Sym ⊤ f p c 1) (hg : G.Sym ⊤ g p c 1) :
    G.Sym ⊤ (fun x => f x * g x) p c 1 := by simpa using hf.mul hg

lemma sym_stamp (h : G.Drift ⊤ f p c 1) : G.Sym ⊤ (fun x => stamp (f x)) p c 1 :=
  mul (sym_rise ((Drift.const _).sub h)) (sym_rise ((Drift.const _).add h))

private lemma slot (i : Fin 4) {a : ℋ ℝ} (h : G.Dom a⁻¹ (c i)) :
    G.Drift ⊤ (fun x => x i / a) p c 1 := by
  simp only [div_eq_inv_mul]
  refine Drift.of_linear (a⁻¹ • Axes.coord i) ?_
  intro j
  by_cases hi : i = j
  · simpa [← hi] using h
  · simpa [hi] using Dom.zero

variable {b : ℋ Case}

/-- Slot costs pay inverse label and width. -/
lemma sym_openTape' (hr : G.Dom b.s.r⁻¹ (c 0))
    (hw : ∀ i, i ≠ 0 → G.Dom b.s.width⁻¹ (c i)) :
    G.Sym ⊤ b.openTape p c 1 := by
  refine mul (mul (sym_stamp (slot 0 ?_))
    (mul (sym_stamp (slot 1 (hw 1 (by decide)))) (sym_stamp (slot 2 (hw 2 (by decide))))))
    (sym_rise ?_)
  · simpa using hr.mul (Dom.const (8 : ℝ)⁻¹)
  · simp only [sub_div]
    exact (slot 3 (hw 3 (by decide))).sub (.const _)

lemma sym_tape' (hr : G.Dom b.s.r⁻¹ (c 0))
    (hw : ∀ i, i ≠ 0 → G.Dom b.s.width⁻¹ (c i)) :
    G.Sym ⊤ b.tape p c 1 := by
  refine mul (sym_openTape' hr hw) (sym_rise ?_)
  simp only [sub_div]
  exact (Drift.const _).sub (slot 3 (hw 3 (by decide)))

variable {z : ℋ ℝ}

lemma sym_openTape (hr : G.Dom b.s.r⁻¹ z) (hw : G.Dom b.s.width⁻¹ z) :
    G.Sym ⊤ b.openTape p (fun _ => z) 1 :=
  sym_openTape' hr fun _ _ => hw

lemma sym_tape (hr : G.Dom b.s.r⁻¹ z) (hw : G.Dom b.s.width⁻¹ z) :
    G.Sym ⊤ b.tape p (fun _ => z) 1 :=
  sym_tape' hr fun _ _ => hw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
