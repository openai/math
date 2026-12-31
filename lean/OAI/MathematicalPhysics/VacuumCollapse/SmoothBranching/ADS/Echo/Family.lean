module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Extra parameters in an echo palette

`F.over V` adds an auxiliary parameter on `V`. Motion is at fixed
parameter; lifting is joint in all parameters. Useful in integration
arguments, e.g., for wall division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Family

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]
variable {X R Y S : Type}

def over (F : Family X) (V : Set Y) : Family (X × Y) where
  k := F.k
  plan a := F.plan a.1
  dom := F.dom ×ˢ V
  paths μ f := ∃ ν, F.paths ν f ∧ ∃ b ∈ V, μ = fun t => (ν t, b)

variable [Reps X R] [Reps Y S] {F : Family X} {V : Set Y} {w : ℝ}

theorem Valid.over (h : F.Valid) (V : Set Y) : (F.over V).Valid where
  lower := h.lower
  plan _ ha := h.plan _ ha.1
  joint := {
    L := h.joint.L.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ ha => ha.1)
    r := h.joint.r.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ ha => ha.1)
  }
  mapsTo := by
    rintro _ _ ⟨ν, hp, b, hb, rfl⟩
    exact fun _ ht => ⟨h.mapsTo hp ht, hb⟩
  slide := by
    rintro _ _ ⟨ν, hp, b, _, rfl⟩
    exact h.slide hp

section

variable {B T : Type} [Prices B] [Arcs B] [Reps B T]

theorem Item.over {u : X → B} (h : F.Item w u) (V : Set Y) :
    (F.over V).Item w (fun a => u a.1) where
  price _ ha := h.price _ ha.1
  lifts := h.lifts.comp LiftsOn.id.fst (fun _ ha => ha.1)
  arc := by
    rintro _ _ ⟨ν, hp, b, _, rfl⟩
    exact h.arc hp

theorem Item.fiber {u : X × Y → B} (h : (F.over V).Item w u) {b} (hb : b ∈ V) :
    F.Item w (fun a => u (a, b)) where
  price _ ha := h.price _ ⟨ha, hb⟩
  lifts := h.lifts.comp (LiftsOn.id.pair (.const b)) (fun _ ha => ⟨ha, hb⟩)
  arc {μ _} hp := h.arc (μ := fun t => (μ t, b)) ⟨μ, hp, b, hb, rfl⟩

theorem Item.of_fiber {u : X × Y → B}
    (h : ∀ b ∈ V, F.Item w (fun a => u (a, b)))
    (hj : LiftsOn u (F.dom ×ˢ V)) :
    (F.over V).Item w u where
  price a ha := (h a.2 ha.2).price _ ha.1
  lifts := hj
  arc := by
    rintro _ _ ⟨ν, hp, b, hb, rfl⟩
    exact (h b hb).arc hp

end

theorem Item.parameter [Prices Y] [Arcs Y] (hp : ∀ b ∈ V, Price w b) :
    (F.over V).Item w Prod.snd where
  price _ ha := hp _ ha.2
  lifts := LiftsOn.id.snd
  arc := by
    rintro _ _ ⟨ν, _, b, _, rfl⟩
    exact .const b

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Bulk.over {u : X → TField A} (h : F.Bulk w u) (V : Set Y) :
    (F.over V).Bulk w (fun a => u a.1) :=
  fun i => {
    bulk := fun _ ha => (h i).bulk _ ha.1
    price := fun _ ha => (h i).price _ ha.1
    joint := (h i).joint.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ ha => ⟨ha.1.1, ha.2⟩)
    arc := by
      rintro _ _ ⟨ν, hp, b, _, rfl⟩
      exact (h i).arc hp
  }

theorem Bulk.fiber {u : X × Y → TField A} (h : (F.over V).Bulk w u) {b} (hb : b ∈ V) :
    F.Bulk w (fun a => u (a, b)) :=
  fun i => {
    bulk := fun a ha => (h i).bulk (a, b) ⟨ha, hb⟩
    price := fun a ha => (h i).price (a, b) ⟨ha, hb⟩
    joint := (h i).joint.comp ((LiftsOn.id.fst.pair (.const b)).pair LiftsOn.id.snd)
      (fun _ ha => ⟨⟨ha.1, hb⟩, ha.2⟩)
    arc := fun {μ _} hp => (h i).arc (μ := fun t => (μ t, b)) ⟨μ, hp, b, hb, rfl⟩
  }

theorem Face.over {u : X → WField A} (h : F.Face w u) (V : Set Y) :
    (F.over V).Face w (fun a => u a.1) :=
  fun i => {
    face := fun _ ha => (h i).face _ ha.1
    price := fun _ ha => (h i).price _ ha.1
    joint := (h i).joint.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ ha => ⟨ha.1.1, ha.2⟩)
    arc := by
      rintro _ _ ⟨ν, hp, b, _, rfl⟩
      exact (h i).arc hp
  }

theorem Face.fiber {u : X × Y → WField A} (h : (F.over V).Face w u) {b} (hb : b ∈ V) :
    F.Face w (fun a => u (a, b)) :=
  fun i => {
    face := fun a ha => (h i).face (a, b) ⟨ha, hb⟩
    price := fun a ha => (h i).price (a, b) ⟨ha, hb⟩
    joint := (h i).joint.comp ((LiftsOn.id.fst.pair (.const b)).pair LiftsOn.id.snd)
      (fun _ ha => ⟨⟨ha.1, hb⟩, ha.2⟩)
    arc := fun {μ _} hp => (h i).arc (μ := fun t => (μ t, b)) ⟨μ, hp, b, hb, rfl⟩
  }

variable [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem Bulk.of_fiber {u : X × Y → TField A}
    (h : ∀ b ∈ V, F.Bulk w (fun a => u (a, b)))
    (hj : JointT u (F.dom ×ˢ V) kTube) :
    (F.over V).Bulk w u := by
  refine .mk (fun a ha => (h a.2 ha.2).bulk _ ha.1)
    (fun a ha => (h a.2 ha.2).price _ ha.1) hj ?_
  rintro _ _ ⟨ν, hp, b, hb, rfl⟩
  exact (h b hb).arc hp

theorem Face.of_fiber {u : X × Y → WField A}
    (h : ∀ b ∈ V, F.Face w (fun a => u (a, b)))
    (hj : JointW u (F.dom ×ˢ V)) :
    (F.over V).Face w u := by
  refine .mk (fun a ha => (h a.2 ha.2).face _ ha.1)
    (fun a ha => (h a.2 ha.2).price _ ha.1) hj ?_
  rintro _ _ ⟨ν, hp, b, hb, rfl⟩
  exact (h b hb).arc hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Family
