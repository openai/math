module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFun

/-!
# Relabelling axes

Notably `Basin.axes_eq` for use with `FaceLimit.rename`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3.Stars

/-- Live uncolored star axes. -/
@[instance_reducible] def Context.stars (C : Context) : Base ℝ Unit :=
  ⟨C.model.axes, .mono Unit⟩

lemma Context.stars_valid (C : Context) (a : Aster ℝ Unit) :
    C.stars.Valid a ↔ ↑a.face ⊆ C.model.axes :=
  ⟨fun h => h.1, fun h => ⟨h, fun i => ⟨a.wind i (),rfl⟩⟩⟩

namespace Basin

variable (B : Basin)

lemma axes_eq :
    Rope.base.axes = B.axis ⁻¹' B.stars.axes :=
  Set.ext fun i => ⟨fun _ => B.live i, fun _ => Set.mem_univ i⟩

lemma pull_stars :
    B.stars.pull B.axis = Rope.base :=
  congrArg (fun axes : Set ℕ => (⟨axes,.mono Unit⟩ : Base ℕ Unit)) B.axes_eq.symm



lemma valid_axis (a : Aster ℕ Unit) : B.stars.Valid (a.rename B.axis) := by
  rw [B.stars_valid]
  intro i hi
  obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
  exact B.live j

lemma short_axis (a : Aster ℕ Unit) (ℓ : ℝ) :
    B.stars.Short ℓ (a.rename B.axis) ↔ Rope.base.Short ℓ a := by
  rw [B.stars.short_rename, B.pull_stars]

/-- With a short span and any available larger predicate. -/
@[instance_reducible] def route {ℓ : ℝ} {q : Aster ℝ Unit → Prop}
    (h : B.stars.Short ℓ ≤ q) :
    Renaming (Rope.base.Short ℓ) q :=
  ⟨B.axis, fun _ ha => h _ ((B.short_axis ..).mpr ha)⟩

/-- To the full domain of stars (no span bound). -/
@[instance_reducible] def toStars (p : Aster ℕ Unit → Prop) :
    Renaming p B.stars.Valid :=
  ⟨B.axis, fun a _ => B.valid_axis a⟩

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
