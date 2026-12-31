module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs

/-!
# Vacuum constraint equations in Cauchy coordinates
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

abbrev ham (d : Data) (x : V 3) : ℝ := Coord.ham d.h d.k x
abbrev mom (d : Data) (x : V 3) : V 3 := Coord.mom d.h d.k x

/-- Riemannian data satisfying the vacuum constraints at a point. As for
`ValidAt`, use on domains with sufficient regularity. -/
structure VacAt (d : Data) (x : V 3) : Prop extends d.ValidAt x where
  ham : d.ham x = 0
  mom : d.mom x = 0

structure SmoothVac (d : Data) : Prop where
  cd : ContDiff ℝ ∞ d
  vac : ∀ x, d.VacAt x

lemma SmoothVac.contDiff {d : Data} (hd : d.SmoothVac) (j : ℕ) :
    ContDiff ℝ j d :=
  hd.cd.of_le (WithTop.coe_le_coe.mpr le_top)

open Filter Topology in
lemma VacAt.congr [SecondAPI] {d e : Data} {x : V 3} (hd : d.VacAt x)
    (he : e =ᶠ[𝓝 x] d) : e.VacAt x := by
  have hh : e.h =ᶠ[𝓝 x] d.h := he.mono (fun _ hy => congrArg Prod.fst hy)
  have hk : e.k =ᶠ[𝓝 x] d.k := he.mono (fun _ hy => congrArg Prod.snd hy)
  exact ⟨hd.toValidAt.congr he.eq_of_nhds,
    (Coord.ham_congr hh hk).trans hd.ham, (Coord.mom_congr hh hk).trans hd.mom⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data
