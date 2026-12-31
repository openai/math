module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Afterimage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.OnFiber

/-!
# Pin endpoint geometry

An interface to incidence exclusion, describing possible traces
relative to one target (Ce, Cj):

* An exposed beam can be reached at the target event by a sufficiently
  accurate string from a pin, with low enough pin voltage (in particular
  less than the target's pin voltage if targeting higher voltage).
* A view contains a limiting scene with a target ray and exposed rays.
  This is after shifting to a suitable echo in the station.
* Each cluster of exposed beams with common limiting ray has one
  image description at a seam. The common-cut property for samples
  affords graph corrections if desired to test proximity to a single
  perturbed film.
* If a limiting gate event, we have phase cost estimates using the
  actual faces (without echo shifts).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Generic Filter Ultra Param Bichar
open Hb (Wing BP)

local notation "ly" => Budget.level YY

section
variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons] [Scale]

def Exposed (x : Hy (V 4)) (a u : Hy ℝ) (ξ : Hy (V 4)) : Prop :=
  ∃ v : Hy ℝ, Fire a v ⟨x, ξ⟩ ∧ Ev (v ≤ 0.6 * Splan ∧ v < u)

def photo (w : Wing) : BP := ((w.1, 0), w.2)

def directionCov (d : Scene) (shot : Shot) : V 4 :=
  cov d.g shot.time (d.dir .unstable shot)

/-- At one limiting shot there is a map F from seam coordinates
to endpoint images, with limiting restriction the reference film.
Each exposed beam in that direction has a seam sample. -/
structure Lantern (x : Hy (V 4)) (a u : Hy ℝ) (d : Hy Scene) (shot : Hy Shot)
    (F : Hy (BP → V 3 × V 4)) (W : Hy BP → Prop) : Prop where
  film : ∃ (F₀ : Hy (BP → V 3 × V 4)) (r : Hy ℝ), Std YY F₀ ∧ Std YY r ∧ Ev (0 < r) ∧
    Ev (F₀ ∘ photo = d.film shot) ∧
    Ev (TendsCOn 3 (onFiber YY) @F F₀ (Metric.ball (photo shot.wing) r))
  sample (ξ : Hy (V 4)) : Exposed x a u ξ → axisErr ξ (directionCov d shot) ≺[ly] 1 →
    ∃ w : Hy BP, W w ∧ ‖(F w).1 - sp x‖ ≲[sub] hh ^ a ∧ axisErr ξ (F w).2 ≲[sub] hh ^ a
  near (w : Hy BP) : W w → ‖w - photo shot.wing‖ ≺[ly] 1
  negative : Negative a shot.wing.2 W

/-- The phase estimate from pin to gate, with direction accuracy. -/
def Framed (x ξ : Hy (V 4)) (f : Hy Face) : Prop :=
  ‖x - f.center‖ ≺[ly] 1 ∧
  f.phase x ≲[sub] hh ^ (0.7 * σpin) ∧
  ‖f.slope x‖ ≐[ly] 1 ∧ axisErr ξ (f.slope x) ≲[sub] hh ^ (0.001 : ℝ)

/-- Limiting scene with target. -/
structure Album (x k : Hy (V 4)) (a u : Hy ℝ) (d : Hy Scene)
    (t : Hy ℝ) (q : Hy Phase) (z : Hy (Option Node)) : Prop where
  std : Std YY (d, t, q, z)
  clear : Ev d.Clear
  target : Ev (d.Target t q z ∧ cov d.g t q ≠ 0)
  aligned : axisErr k (cov d.g t q) ≺[ly] 1
  red : Horizon ⟨x, k⟩ ↔ Ev (z = none)
  input (ξ : Hy (V 4)) : Exposed x a u ξ →
    ∃ shot : Hy Shot, Std YY shot ∧
      Ev (d.Launched .unstable shot ∧ shot.time = t ∧ (d.dir .unstable shot).1 = q.1 ∧
        directionCov d shot ≠ 0 ∧
        ∀ n, z = some n → ¬ d.c.Reaches shot.node n) ∧
      axisErr ξ (directionCov d shot) ≺[ly] 1 ∧
      ∃ (F : Hy (BP → V 3 × V 4)) (W : Hy BP → Prop), Lantern x a u d shot F W
  gate (g : Hy Gate) (i : Hy ℤ) :
    Ev (g ∈ d.c.gates ∧ t = d.p.gateTime g + i * d.P) →
      ∃ j : Hy ℤ, Stamp g j ∧
        (Ev (g.Emits ∧ z ≠ none ∧ q = d.p.ray (.arm (.away g))) →
          Framed x k (outFace g j)) ∧
        ∀ (l : Hy (Fin 4)) (ξ : Hy (V 4)), Exposed x a u ξ →
          let p : Hy Phase := d.p.ray (.arm (.into ⟨g, l⟩))
          Ev (p.1 = q.1) → axisErr ξ (cov d.g t p) ≺[ly] 1 →
            Framed x ξ (inFace g j l)

end

variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons]

/-- Pin-to-gate geometry. -/
class AlbumAPI : Prop where
  in_price [Scale] {g : Hy Gate} {j : Hy ℤ} {i : Hy (Fin 4)} {b : Hy Beam} {v : Hy ℝ} :
    Stamp g j → Fire 0.001 v b → b.gap (inFace g j i).stamp ≺[ly] 1 →
      Ev (volts.target ⟨g, i⟩ ≤ v)
  out_nonred [Scale] {g : Hy Gate} {j : Hy ℤ} {b : Hy Beam} :
    StampOn .logic g j → b.gap (outFace g j).stamp ≺[ly] 1 → ¬ Horizon b
  view [Scale] {x k : Hy (V 4)} {a u : Hy ℝ} :
    Alive (x 0) → Std YY a → Ev (0.09 ≤ a ∧ a ≤ 0.32) →
      (Horizon ⟨x, k⟩ ∨ Catch 0.001 u ⟨x, k⟩) →
        ∃ (d : Hy Scene) (t : Hy ℝ) (q : Hy Phase) (z : Hy (Option Node)),
          Album x k a u d t q z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
