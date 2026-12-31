module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

/-!
# Binding the book

Make all the choices of plans. Manifestly these can be made before
the slot choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

section

open Wave.Mem

variable [Horizontal] [Blue] [AlgebraBase] [ff : Factory]
include ff

private theorem can_bind :
    ∃ _book : Book, GaugeBook ∧ BookWidths ∧ BookHorizontal ∧ BookBlue := by
  choose n p hp using Factory.build squeeze squeeze_pos squeeze_lt_one.ne
  let : Book := ⟨n, p, fun k => (hp k).2.1⟩
  exact ⟨inferInstance, ⟨fun k => (hp k).1⟩,
    ⟨fun k => (hp k).2.2.1⟩, ⟨fun k => (hp k).2.2.2.1⟩, ⟨fun k => (hp k).2.2.2.2⟩⟩

@[instance_reducible] def bind : Book := can_bind.choose

attribute [local instance] bind

theorem bind_gauge : GaugeBook := can_bind.choose_spec.1

theorem bind_widths : BookWidths := can_bind.choose_spec.2.1

theorem bind_horizontal : BookHorizontal := can_bind.choose_spec.2.2.1

theorem bind_blue : BookBlue := can_bind.choose_spec.2.2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.bind
  SmoothBranching.ADS.WGeo.bind_gauge
  SmoothBranching.ADS.WGeo.bind_widths
  SmoothBranching.ADS.WGeo.bind_horizontal
  SmoothBranching.ADS.WGeo.bind_blue

end

open scoped DesignGate

@[design_gate] theorem bind_sized [Request] [Book] : DesignGate BookSized :=
  DesignGate.mono (DesignGate.gap (p := 9) (q := 10)
    (by decide) (by decide) (by decide) Book.n)
    (fun h => ⟨h⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
