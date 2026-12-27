module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Display.LoadCore

/-!
# A temporary fine wire from a sharp presentation

For one family recognized in a light budget. Can then take any step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}


/-- Choose gauges and frame with estimates. -/
theorem WX.WireBox.Shows.exists_fine
    {W : WX C} {x : W.WireBox} {X : W.α → TreeWireData}
    (h : x.Shows X) (st : x.Stable) (light : W.b.Light)
    (val : ∀ i, (X i).Valid C)
    (range : ∀ i, W.range i = (X i).support)
    (support : ∀ i, W.support i = C.model.spread (X i).support) :
    ∃ (c : Dart.Carrier C W.α) (r : x.Records c.wire),
      (∀ i, (c.wire i).toTreeWireData = X i) ∧
      r.Polished ∧
      Ribbon.Basecamp.Fine W.b.u (fun i => (X i).support) c.caster := by
  have mc : ExpLin W.b.u x.ceil := x.ceil.2
  have mf : ExpLin W.b.u x.floor := x.floor.2
  obtain ⟨c,data,g,f⟩ := (Dart.display_show h st val range support).exists_fine
    (mc.moderate.congr h.ceil) (mf.moderate.congr h.floor) (fun _ => le_rfl)
  obtain rfl := funext data
  refine ⟨c, ⟨h,st.valid,g.valid⟩, data, ⟨st,?_⟩, f⟩
  intro V s _
  exact g.strict s.r (light.reindex s.linLe.le) s.linLe.lin (st.step (s.match_wireBox x)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
