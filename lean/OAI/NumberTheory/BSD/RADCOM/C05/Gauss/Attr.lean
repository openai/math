module

public import Mathlib.Init

public section

/-- Linearity of averages: move sums, linear maps, constant factors,
etc. through averages, and simplify averages of constants
(for probability measures). -/
register_simp_attr avg_pull
