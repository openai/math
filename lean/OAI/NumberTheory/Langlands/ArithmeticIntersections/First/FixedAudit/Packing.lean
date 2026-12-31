module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CoreCrop

/-!
# Audit marker: generic emitter reading on the input to fixed restriction
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit

open Geometry.Langlands
open EN OrdFrame

section
variable [Fire] [RecognitionAPI.{0}]
  {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
  {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
  (P : Plate N T C)
  (k : ℕ) (m : o.Axes) (W : o.Width)

local notation "L" => vecLab (T.K k) m W
local notation "S" => P.machine.Slab (T.K k) m W
local notation "f" => First.wire (T.K k) m W

theorem packing :
    ∃ F : Em N.gen L → Score2 S,
      (∀ u, F (P.console.rated.indicators.lens.readWire f u) = .ind u) ∧
      (∀ x, (F x).Bounded) ∧
      (∀ y : Score2 S, y.Bounded → ∃ x, F x = y) ∧
      (∀ x y, F x ≤ F y ↔ x ≤ y) ∧
      (∀ t, F (Em.c N.gen L t) = .constant t) ∧
      (∀ x y, dist (F x) (F y) = dist x.state y.state) ∧
      (∀ x, (F x).mean = lon x.state) ∧
      (∀ x t, F (shift x t) = (F x).addConst t) ∧
      (∀ x t, F (dilate t x) = (F x).scale t) ∧
      (∀ x, push (f).gate (First.face P (F x)) = x.state) := by
  let I := P.console.rated.indicators
  exact ⟨I.packWire f, I.packWire_readWire f, I.bounded_packWire f,
    fun _ => I.exists_packWire f, fun _ _ => I.packWire_le_packWire f,
    I.packWire_c f, I.dist_packWire f, I.mean_packWire f, I.packWire_shift f,
    I.packWire_dilate f, (I.chartWire f).decode_apply⟩

end

theorem dockCountable : Countable DockIndex := inferInstance
theorem dockCI : dockU.CI := inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit
