module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs

/-!
# Basic through-ray facts for starting arenas

These will be used early in checking a course by symmetry on spherical models.
We work in shrinking convention here. The away branch starts at `seat`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
@[expose] public section

section
namespace Flight
open Cyl Stab.Port Set
open scoped Matrix

/-- Existence and finite regularity of a flight. -/
structure ExistsRay (g : Fabric) (b : Bool) (u : Sky) : Prop where
  lt_enter : u.t < pass g b u enter
  home_enter : Bichar.Through (shrink b g) {z | rad (sp z) ≤ radius} u.t u.phase
    (pass g b u enter)
  home_rad : rad (sp (home g b u (pass g b u enter)).1) = enter
  seat_rad : rad (sp (seat g b u).1) = radius
  seat_ne : (seat g b u).2 ≠ 0
  cd_seat : ContDiffAt ℝ 2 (seat g b) u
  away_through {t} : t ≤ (seat g b u).t →
    Bichar.Through (shrink (!b) g) {z | rad (sp z) ≤ radius}
      (seat g b u).t (seat g b u).phase t
  cd_away {t} : t ≤ (seat g b u).t →
    ContDiffAt ℝ 2 (fun w : Sky × ℝ => away g b w.1 w.2) (u, t)
  cd_label (t : ℝ) :
    ContDiffAt ℝ 1 (fun w : Sky × ℝ => awayLabel g b w.1 w.2) (u, t)

structure AcrossLaw (g : Fabric) (b : Bool) (u : Sky) : Prop where
  at_swap : swap.At (shrink b g) (shrink (!b) g) u.1
  cov : (swap.jac u.1)ᵀ *ᵥ (acrossSky g b u).cov (shrink (!b) g) = -u.cov (shrink b g)
  cov_time : (acrossSky g b u).cov (shrink (!b) g) 0 = -u.cov (shrink b g) 0
  jac_angular (s : ℝ) {v : V 3} : sp u.1 ⬝ᵥ v = 0 →
    swap.jac u.1 *ᵥ tx s v = tx s ((invR (rad (sp u.1)) / rad (sp u.1)) • v)
  rad_eq : rad (sp (acrossSky g b u).1) = invR (rad (sp u.1))
  dir_eq : dir (sp (acrossSky g b u).1) = dir (sp u.1)

class BasicAPI : Prop where
  existsRay {g : Fabric} {n p : ℕ} (H : Course.Basic n p g) {b : Bool} {u : Sky} :
    (sheet g b).gap u.1 < 0 → u.2 ≠ 0 → ExistsRay g b u

  acrossLaw {g : Fabric} {n p : ℕ} (H : Course.Basic n p g) {b : Bool} {u : Sky} :
    rad (sp u.1) ∈ Icc enter radius → AcrossLaw g b u

end Flight
end

namespace Course.Basic

export Flight.BasicAPI (existsRay acrossLaw)

end Course.Basic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
