module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Part

/-!
# Canonical fiber blades

Flat-coordinate covectors and the reference Eisenstein volume blade
`dzw`. Used to phrase the symbol interface; rest of blade algebra
later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Plate

variable {t : ℕ}

/-- Vertical covector with coefficients `u`. -/
def rib (u : ℂ × ℂ) (i : Fin t) : Cov (Plane t) where
  toFun x := u.1 * x.2.1 i + u.2 * x.2.2 i
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp [Complex.real_smul]; ring

@[simp]
theorem rib_apply (u : ℂ × ℂ) (i : Fin t) (x : Plane t) :
    rib u i x = u.1 * x.2.1 i + u.2 * x.2.2 i := rfl

theorem rib_add (u v : ℂ × ℂ) (i : Fin t) :
    rib (u+v) i = rib u i + rib v i := by
  apply LinearMap.ext; intro; simp; ring

theorem rib_smul (c : ℂ) (u : ℂ × ℂ) (i : Fin t) :
    rib (c • u) i = c • rib u i := by
  apply LinearMap.ext; intro; simp; ring

/-- Horizontal differential `dz`. -/
def dz (t : ℕ) : Cov (Plane t) := LinearMap.fst ℝ ℂ (Fiber t)

@[simp] theorem dz_apply (x : Plane t) : dz t x = x.1 := rfl

/-- Vertical blade of a column `u`. -/
def mast (t : ℕ) (u : ℂ × ℂ) : Blade (Plane t) :=
  Blade.wedge t (rib u)

/-- Reference holomorphic blade in flat coordinates. -/
def dzw (t : ℕ) (z : ℂ) : Blade (Plane t) :=
  Blade.of (dz t) * mast t (z, 1)

theorem dzw_wedge (t : ℕ) (z : ℂ) :
    dzw t z = Blade.wedge (t+1) (Fin.cons (dz t) (rib (z, 1))) := by
  rw [Blade.wedge_succ]
  simp [Function.comp_def, dzw, mast]

@[simp] theorem dzw_zero (z : ℂ) : dzw 0 z = Blade.of (dz 0) := by
  simp [dzw, mast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
