module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Info
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

abbrev BlockPerm (Ω : Type) := Option Ω → Equiv.Perm ℝ

structure Realization where
  b : ℝ
  b_pos : 0 < b
  P : Probe.{0}
  B : P.Stone
  q : B.Privacy
  Ω : Type
  symm : BlockPerm Ω →* B.Sym
  rect : Box ℝ (b • Pole.H) → B.Privacy
  jetFilter : Ultrafilter ℕ
  /-- Arguments: rectangle, axis, pencil, tag, aperture, point, threshold.
  Only meaningful for suitable pencils, apertures etc. -/
  jet : Box ℝ (b • Pole.H) → ℝ → (p : Pencil) → ℕ → ℚ → p.Point → ℝ → B.Privacy
  symm_maps_q (g) : (symm g).Maps q q
  symm_scale (g) : (symm g).relabel.scale = 1
  q_le_rect (D) : q ≤ rect D
  rect_inf (D E) : rect (D ⊓ E) = rect D ⊓ rect E
  symm_maps_rect (g D) :
    (symm g).Maps (rect D) (rect (Box.reindex (g none) D))
  rect_width (D) : (rect D).Width q (∏ᶠ i, (max (D i).width 0 / b))
  q_le_jet (D i p tag a x t) : q ≤ jet D i p tag a x t
  jet_le_rect (D i p tag a x t) : jet D i p tag a x t ≤ rect D

namespace Realization

variable (R : Realization)

abbrev ref : Pole := R.b • Pole.H
abbrev Rect := Box ℝ R.ref
abbrev Γ := BlockPerm R.Ω

/-- The action on probes. -/
@[instance_reducible] def ρ : R.Γ →* R.P.Relabel where
  toFun g := (R.symm g).relabel
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

theorem symm_relabel (g : R.Γ) : (R.symm g).relabel = R.ρ g := rfl

@[simp]
theorem ρ_scale (g : R.Γ) : (R.ρ g).scale = 1 := R.symm_scale g

theorem rect_mono : Monotone R.rect :=
  fun _ _ h => inf_eq_left.mp (by rw [← R.rect_inf, inf_eq_left.mpr h])

end Realization
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
