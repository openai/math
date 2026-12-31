module

public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Axis potentials with symmetry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet Mark

namespace Fam

variable {D : DivSys} (F : Fam D) [F.Sound]

theorem total_free [AxisAPI] (i) : (F.free.axis i).total = 0 := by
  rw [F.ax.axis_total, F.ax.charges_free]
  rfl

theorem neutral [AxisAPI] (i) : (F.free.axis i).Neutral := by
  refine ⟨fun x => ?_,?_⟩
  · have e := F.ax.axis_upper (show F.free ≤ F.line 0 from le_rfl) i x
    simpa using e
  · rw [← Degree.coe_total, F.total_free, EReal.coe_zero]

variable {F}
variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

/-- Convenience around the potential API. -/
theorem Model.potentialFacts (M : F.Model) (i) : (M.axis i).PotentialFacts :=
  (M.axis i).pf (M.axis_l2 i)

theorem Model.slopeFacts (M : F.Model) (i) : (M.axis i).SlopeFacts :=
  (M.axis i).sf (M.axis_l2 i)

theorem Model.dilate_mem (M : F.Model) (i) {x} (hx : x ∈ (M.pot i).dom) {r} (hr : 0 ≤ r) :
    dilate r x ∈ (M.pot i).dom := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [zero_dilate]; exact Degree.zero_mem_dom _
  rw [Score2.dilate_eq]
  exact ((M.potentialFacts i).dilate_mem x hr).mpr hx

theorem Model.pot_dilate (M : F.Model) (i) (x) {r} (hr : 0 ≤ r) :
    M.pot i (dilate r x) = r * M.pot i x := by
  rw [Score2.dilate_eq]
  exact (M.potentialFacts i).dilate_val x hr

variable [AxisAPI]

variable (F) in
theorem free_nonpos (i) {x} (hx : x ∈ (F.free.pot i).dom) :
    F.free.pot i x ≤ 0 := by
  rw [← EReal.coe_le_coe_iff, ← (F.free.potentialFacts i).lovasz_eq hx, EReal.coe_zero]
  exact (F.neutral i).lovasz_nonpos _

variable (F) in
theorem free_addConst (i) {x} (hx : x ∈ (F.free.pot i).dom) (s) :
    F.free.pot i (x.addConst s) = F.free.pot i x := by
  rw [(F.free.potentialFacts i).addConst_val hx, F.total_free, mul_zero, add_zero]

omit [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] in
private theorem lz (σ : F.Aut) (M : F.Model) (i) (x y : Score2 F.Generic)
    (hy : ∀ t, y.ge t = σ.generic (x.ge t)) :
    ((σ.model M).axis i).lovasz y = (M.axis i).lovasz x := by
  unfold Degree.lovasz
  have e : (σ.model M).axis i ⊤ = M.axis i ⊤ := by simpa using σ.axis M i ⊤
  refine congrArg _ (funext fun t => ?_)
  simp [Degree.layer, hy, σ.axis, e]

private theorem pot_eq (σ : F.Aut) (M : F.Model) (i) (x y : Score2 F.Generic)
    (hy : ∀ t, y.ge t = σ.generic (x.ge t)) :
    (σ.model M).pot i y = M.pot i x := by
  rw [((σ.model M).potentialFacts i).val,(M.potentialFacts i).val,lz σ M i x y hy]

private theorem mem_eqv (σ : F.Aut) (M : F.Model) (i) (x y : Score2 F.Generic)
    (hy : ∀ t, y.ge t = σ.generic (x.ge t)) :
    y ∈ ((σ.model M).pot i).dom ↔ x ∈ (M.pot i).dom := by
  rw [((σ.model M).potentialFacts i).mem_dom,(M.potentialFacts i).mem_dom,lz σ M i x y hy]

variable [Scene F]

section

variable (M : F.Model) (i : Bool) (g : Sym) (x : Score2 F.Generic)

theorem pot_sym :
    (g • M).pot i (g • x) = M.pot i x :=
  pot_eq (F.ren g) _ _ _ _ (fun _ => rfl)

theorem pot_sym_mem :
    g • x ∈ ((g • M).pot i).dom ↔ x ∈ (M.pot i).dom :=
  mem_eqv (F.ren g) _ _ _ _ (fun _ => rfl)

variable (F)

theorem free_sym : F.free.pot i (g • x) = F.free.pot i x := by
  simpa using pot_sym F.free i g x

theorem free_sym_mem : g • x ∈ (F.free.pot i).dom ↔ x ∈ (F.free.pot i).dom := by
  simpa using pot_sym_mem F.free i g x

end

variable [Gates F]

section

variable (M : F.Model) (i : Bool) (g : Circuit) (x : Score2 F.Generic)

theorem pot_circuit :
    (g • M).pot i (g • x) = M.pot i x :=
  pot_eq (F.gate g) _ _ _ _ (fun _ => rfl)

theorem pot_circuit_mem :
    g • x ∈ ((g • M).pot i).dom ↔ x ∈ (M.pot i).dom :=
  mem_eqv (F.gate g) _ _ _ _ (fun _ => rfl)

variable (F)

theorem free_circuit : F.free.pot i (g • x) = F.free.pot i x := by
  simpa using pot_circuit F.free i g x

theorem free_circuit_mem : g • x ∈ (F.free.pot i).dom ↔ x ∈ (F.free.pot i).dom := by
  simpa using pot_circuit_mem F.free i g x

end

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
