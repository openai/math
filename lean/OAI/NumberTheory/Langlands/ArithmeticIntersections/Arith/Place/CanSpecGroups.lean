module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique

/-!
# Grouping canonical specializations on a dense complete arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} [GroupingSpec R] [IsDense R] {ι : Type} {u : R.Place} {v : ι → R.Place}

theorem Place.Groups.any_spec (h : u.Groups v)
    {s : Specialization u} {t : ∀ i, Specialization (v i)}
    (hs : s.Good) (ht : ∀ i, (t i).Good) :
    s.Groups t := by
  obtain ⟨s', hs', e⟩ := h.exists_spec t ht
  rwa [hs.unique hs']

theorem Place.Groups.canSpec [HaveCanSpec] [Complete R] (h : u.Groups v) :
    u.canSpec.Groups (fun i => (v i).canSpec) :=
  h.any_spec (HaveCanSpec.good u) (fun i => HaveCanSpec.good (v i))

theorem Place.SectorOf.canSpec [HaveCanSpec] [Complete R] {w : R.Place}
    (h : w.SectorOf u) : u.canSpec.Subsector w.canSpec := by
  obtain ⟨_, _, g, i, rfl⟩ := h
  exact g.canSpec.2 i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
