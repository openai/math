module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ArmTip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated.DressFrame

/-!
# Loading a displayed family of wire data

Gauge and frame selection scoped to this family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}


open Ribbon.Basecamp

lemma Display.exists_fine {X : I → TreeWireData} (h : Display C u X)
    (mc : Moderate u (fun i => (X i).ceil))
    (mf : Moderate u (fun i => (X i).floor))
    (sub : ∀ i, (X i).support ⊆ s i) :
    ∃ c : Carrier C I, (∀ i, (c.wire i).toTreeWireData = X i) ∧
      Coated u c.wire ∧ Fine u s c.caster := by
  obtain ⟨wire,data,g⟩ := h.exists_coated
  obtain rfl := funext data
  obtain ⟨F,t,o⟩ := g.exists_frame mc mf
  exact ⟨⟨wire,F⟩, data, g, t, fun i => (o i).mono (C.inBlock_mono (sub i))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart
