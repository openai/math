module

public import OAI.NumberTheory.Langlands.AG.SleepBare
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Euler
public import OAI.NumberTheory.Langlands.AG.Dormant.CladAPI

/-!
# Dressing API
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

variable (k : Type) [Field k] [AtlasInput k] [ChartedAPI k] [ChartedExtra k] [MeshAPI k]

theorem cladAPI : CladAPI k where
  tailor X := {
    van := clad_van
    line := clad_line
    slice := fun h hd hs => slice_clad h hd hs
    iso := clad_iso
    extension := clad_extension
    kernel := clad_kernel
    kernel_coat := coat_kernel
    mkKer := mkKer (can X)
    liftKer := liftKer (can X)
    last_of_flat := last_of_flat (can X)
    eq_of_flat := eq_of_flat (can X)
  }
  pull u := clad_pull u
  pull_short u := short_pull u

theorem dressAPI : DressAPI k where
  rep := rep
  bound _ := bound
  coat := coat
  pull u := iso_pull u

theorem eulerAPI : EulerAPI k where
  record := recordEuler
  line _ := line
  slice _ := slice

theorem triangleAPI : TriangleAPI k where
  triangle := triangle

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
