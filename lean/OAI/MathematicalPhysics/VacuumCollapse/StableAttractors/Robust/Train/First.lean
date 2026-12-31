module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary

-- internal

/-!
# Basic jet estimates

* Working with `first` for the supported problem
* Using the `Jets` and `MapJets` bounds as symbol bounds

`Train.first` fixes `TenF` for convenience; it agrees by definition
with `Robust.first` in `Para`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train

set_option autoImplicit false

open Set Wave ER Filter
open scoped Topology

variable {R T : ℝ} {u : TenF}

public theorem first_continuousOn {S} (h : COn 1 u S) : ContinuousOn (first u) S := /-impl-/
  fun x hx => ((h x hx).jet (n := 0) ((h x hx).pd 0 le_rfl)).continuousAt.continuousWithinAt

/-- Exterior vanishing, including derivatives on the early and late slices. -/
public theorem first_off (ht : 0 < T) (hu : ∀ y ∈ slab T, y ∉ Cyl.tube R → u y = 0)
    {x} (hx : x ∈ slab T) (ho : x ∉ Cyl.tube R) (hs : CAt 2 u x) (g : TenF) :
    first u x = 0 ∧ princ g u x = 0 := /-impl-/ by
  have shut : x ∈ closure (interior (slab T)) := slab_Icc_thick ht hx
  have zero : u =ᶠ[𝓝[slab T] x] 0 := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [(Cyl.tube_closed R).isOpen_compl.mem_nhds ho] with y hy h using hu y h hy
  constructor
  · funext i
    cases i with
    | none => exact hu x hx ho
    | some i =>
      exact (jet_pd ..).trans ((pds_eq_boundary shut zero [i] (hs.lower (by norm_num))
        contDiffAt_const).trans (pds_zero _))
  have vanish (i j) : pd i (pd j u) x = 0 :=
    (pds_eq_boundary shut zero [i, j] hs contDiffAt_const).trans (pds_zero _)
  simp [princ, WP.acc, WP.vel, pds, vanish]

namespace Proof

variable {K : Scale}

/-- Using a nonnegative majorant. -/
public theorem dom_norm_le {E : Type} [NormedAddCommGroup E] {u : ℋ E} {d : ℋ ℝ}
    (h : Ev (‖u‖ ≤ d)) : K.g.Dom u d := /-impl-/
  .of_le (h.mono fun h => h.trans (le_abs_self _))

public theorem dom_abs_le {a d : ℋ ℝ} (h : Ev (|a| ≤ d)) : K.g.Dom a d := /-impl-/
  dom_norm_le h

variable {H : ℋ ℝ}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Axes E ι]
  {f : ℋ (E → F)} {x : ℋ E} {d : ℋ ℝ}

public theorem jet_sym {n : ℕ} (h : Ev (Jets n f x H)) (h' : K.g.Dom H d) :
    K.g.Sym n f x 1 d := /-impl-/ by
  refine ⟨fun l hl => h.mono fun h => h.smooth.lower hl, fun w hw _ => ?_⟩
  simp only [Pi.one_def, List.prod_map_one, mul_one]
  exact (dom_norm_le (h.mono fun h => h.bound w (by exact_mod_cast hw))).trans h'

end

variable {x : ℋ (X 4)}

public theorem map_drift {P : ℋ (X 4 → X 4)}
    (h : Ev (MapJets P x H)) (hb : K.g.Dom H 1) :
    K.g.Drift 5 P x 1 1 := /-impl-/ by
  refine ⟨fun l hl => h.mono fun h => h.smooth.lower hl, fun w hn hw _ => ?_⟩
  simp only [Pi.one_def, List.prod_map_one, mul_one]
  exact (dom_norm_le (h.mono fun h => h.bound w hn (by exact_mod_cast hw))).trans hb

end Proof

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train
