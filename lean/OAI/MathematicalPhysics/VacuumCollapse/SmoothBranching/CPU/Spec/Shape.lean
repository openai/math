module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# Two-chart moments of the lens

Cn, Co2–3. This is the interface both to oscillatory integrals (here
defined via contour rotation) producing a mask for every pair of side
moment and frequency jet, and to their use as a leading spectral shape
and dark gain constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Code Feas
open scoped ContDiff Topology

/-- Shape auxiliary data and dark ratio are computable on both charts. -/
class ShapesExec [Shapes] : Prop where
  mask [Session] (ap : Hy Aperture) {p : Precision} {W : Work}
    {v : Var ℝ} : Comp (plan p) W v → Here W (|v| ≤ 2) →
    Comp (plan p) W ((shape ap).1 v) ∧ Comp (plan p) W ((shape ap).2 v)
  comp_ratio [Session] {p : Precision} {W : Work} : Comp (plan p) W ratio

/-! ## Raw moments -/

/-- Family of lens masks indexed by aperture, (normalized) tilt,
side moment (unnormalized power), ordinary Taylor order in q−1. -/
class Pulp where
  body : Hy (Aperture → ℝ × ℝ → Multiset (Fin 2) → ℕ → Mask)

variable [Pulp]

namespace Pulp

/-- Controllable mass at aperture center. -/
def mass : Hy (ℝ × ℝ → ℂ) :=
  fun t => (body .W t 0 0).1 0

def seed : Hy ℂ := mass 0

/-- First side moment at aperture center. -/
def lever : Hy (ℝ × ℝ → ℂ) :=
  fun t => (body .W t {0} 0).1 0

def well [UIdx] (ap : Aperture) (t : ℝ × ℝ) (h u : ℝ) (y : V 2) : ℝ :=
  focusBase D y +
    ((u ^ (2 * apM ap) + h ^ (1 - 2*ι)*t.2) * rad2 y + h ^ (1 - ι)*t.1*y 0)

def spin [UIdx] (χ : V 2 → ℝ) (ap : Aperture) (t : ℝ × ℝ)
    (s : Multiset (Fin 2)) (h u q : ℝ) : ℂ :=
  ↑(h ^ (-2*ι)) * ∫ y : V 2,
    (χ ((h ^ (0.2*ι))⁻¹ • y) : ℂ) * Taylor.powMon s y * Micro.cis (q * well ap t h u y / h)

def series [UIdx] (ap : Aperture) (t : ℝ × ℝ) (s : Multiset (Fin 2)) (n : ℕ)
    (h u q : ℝ) : ℂ :=
  ↑(h ^ (ι*s.card)) * ∑ j ∈ Finset.range n,
    (↑q - 1)^j * (body ap t s j).1 (u / h ^ apσ ap)

end Pulp

open Pulp

class PulpOK [Shapes] : Prop where
  std : Std 1231 body
  seed_ne : Ev (seed ≠ 0)
  shape_eq : Ev (∀ ap, body ap 0 0 0 = seed • shape ap)
  center : Ev (∀ ap t s j, (body ap t s j).1 0 = (body .W t s j).1 0)
  odd : Ev (∀ ap t j v, (body ap t {1} j).1 v = 0)
  mass_bound {t : Hy (ℝ × ℝ)} : ‖t‖ ≲[Budget.level YY] 1 → ‖mass t‖ ≲[Budget.level YY] 1
  lever_bound {t : Hy (ℝ × ℝ)} : ‖t‖ ≲[Budget.level YY] 1 → ‖lever t‖ ≲[Budget.level YY] 1
  shell [Scale] (ap : Hy Aperture) {t : Hy (ℝ × ℝ)} {s : Hy (Multiset (Fin 2))} {j : Hy ℕ} :
    Scale.Ok → ‖t‖ ≲[Budget.level YY] 1 → Std YY s → Std YY j →
      Shell (2 * apM ap) 0 (body ap t s j)
  spin_series [Scale] {χ : V 2 → ℝ} (ap : Hy Aperture)
    {t : Hy (ℝ × ℝ)} {s : Hy (Multiset (Fin 2))} {n : Hy ℕ} {h : Hy ℝ} (u : Hy ℝ) {q : Hy ℝ} :
    Scale.Ok → ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ᶠ y in 𝓝 0, χ y = 1) →
    ‖t‖ ≲[Budget.level YY] 1 → Std YY s → Std YY n → WaveOK h → q - 1 ≲[sub] hh ^ e →
      ‖spin χ ap t s h u q - series ap t s n h u q‖ ≲[sub] hh ^ (e*n + ι*s.card)

/-- Computation of both chart values (bounded chart argument). -/
class PulpExec : Prop where
  mask [Session] (ap : Hy Aperture) {p : Precision} {W : Work} {t : Var (ℝ × ℝ)}
    {s : Hy (Multiset (Fin 2))} {j : Hy ℕ} {v : Var ℝ} :
    Comp (plan p) W t → (∀ [Point], Active W → ‖t‖ ≲[Budget.level YY] 1) →
    Std YY s → Std YY j → Comp (plan p) W v → Here W (|v| ≤ 2) →
      Comp (plan p) W ((body ap t s j).1 v) ∧ Comp (plan p) W ((body ap t s j).2 v)

/-! ## Interface to lens programming -/

class Wind where
  disk : ℚ
  pick : Hy (ℂ → ℝ × ℝ)

open Wind

class WindOK [Wind] [Shapes] : Prop where
  disk_pos : (0:ℝ) < disk
  hit : Ev (∀ z, ‖z‖ ≤ (disk:ℝ) → mass (pick z) = z)
  bound {z : Hy ℂ} :
    Ev (‖z‖ ≤ (disk:ℝ)) → ‖pick z‖ ≲[Budget.level YY] 1
  dark {z : Hy ℂ} :
    Ev (‖z‖ ≤ (disk:ℝ)) → ‖lever (pick z) - ratio*seed‖ ≲[Budget.level YY] ‖z‖

class WindExec [Wind] : Prop where
  solve [Session] {p : Precision} {W : Work} {z : Var ℂ} :
    Here W (‖z‖ ≤ (disk:ℝ)) → Comp (plan p) W z → Comp (plan p) W (pick z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
