module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlPayloadChannel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Soft response interface

The last output needed from geometric optics before passing to the exact
solver of PRS IV. In both kinds of linear test we allow arbitrarily large
polynomial losses. What has to be small is the residual. These are scaled
actual variations (not formal ansatz coefficients). All the Cart fields
are in the radius normalizations used for the rendering construction. A
request is specified there, even for the spectral pins — the caller is
responsible for expressing slow chamber forces as valid requests.

This is the input on the soft side of the linear estimate step; see
PRS IV.D (“The expansion and its linear responses”), III.F, III.I.
See also `Beacon.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
namespace Control.Job
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl House Optic Matrix Set
open Render (VField gravLin)
open scoped Matrix.Norms.Elementwise ContDiff

sb_fix_matrix

variable (j : Job) (w : Theater)

/-- Floquet condition (off the puncture). -/
def Winds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Hy (Duo (V 4 → E))) : Prop :=
  Ev (Optic.Twist w.site j.z Cyl.X h)

/-- Output for the auxiliary control job. Here `G` is the candidate
metric used *for this job*. The stress may err in conversion between
chamber normalizations: `via` here uses the mint (raw) metric rather
than the candidate, while `outM` uses the candidate. -/
structure Turn (G : Hy Fabric) (h : Hy (Duo Fabric)) (c : Hy (Duo VField))
    (p : Hy (Duo Fabric)) : Prop where
  winds_h : j.Winds w h
  winds_c : j.Winds w c
  winds_p : j.Winds w p
  poly_h (i : Bool) : CdPoly w.site.K (h i)
  poly_c (i : Bool) : CdPoly w.site.K (c i)
  poly_p (i : Bool) : CdPoly w.site.K (p i)
  supp (i : Bool) : Ev (Function.support (p i) ⊆ zone j.side 0.13)
  err (i : Bool) :
    CdNegl w.site.K (gravLin G (h i) + w.box.addCut w.site.T G (c i) - p i)
  rim (i : Bool) : Brick.RimNegl w.site.K j.side 0.13 (c i)
  feed (i : Bool) (y : Hy (V 4)) :
    Ev (rad (sp y) ≤ 0.13) →
      ‖w.site.mint.via j.side y *ᵥ (outM j.side G y *ᵥ p i (putAt j.side y)) -
        j.f i (putAt j.side y)‖ ≺[w.scale.sub] 1

/-- Output for the spectral (single chamber) test. Again, `G` is a
per-job candidate. Growth bounds and residual estimates only on an
initial slab; here the multiplier need not be unitary. In this core,
unlike in `Turn`, the conversion exactly uses the mint. Thus we get a
negligible chamber forcing discrepancy, which is important in preserving
the sign of the scalar defect in a transition. -/
structure Won (G : Hy Fabric) (h : Hy (Duo Fabric)) (a : Hy ℂ) : Prop where
  winds : j.Winds w h
  supp (i : Bool) : Ev (Function.support (h i) ⊆ zone j.side 0.12)
  cd (i : Bool) (k : ℕ) : Ev (∀ x ∈ X, ContDiffAt ℝ k (h i) x)
  size : ‖a‖ ≲[w.scale.poly] 1
  poly (i : Bool) (k : ℕ) (y : Hy (V 4)) :
    Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 w.site.period) →
      jnorm k (h i ∘ putAt j.side) y ≲[w.scale.poly] 1
  err (i : Bool) (y : Hy (V 4)) :
    Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 w.site.period) →
      ‖outM j.side G y *ᵥ House.band w.site.T G (h i) (putAt j.side y) -
        w.site.ch j.side (j.f i + w.site.post j.side j.z j.band a i) y‖ ≺[w.scale.poly] 1
  peek (i : Bool) :
    j.band.peek (fun y => outL j.side G y *ᵥ h i (putAt j.side y)) -
      (Replay.probe i * j.goal).re ≺[w.scale.poly] 1
  special : j.Special → ‖a - j.defect‖ ≺[w.scale.sub] 1

/-- Candidate metric `G` allows a reply, after negligible adjustment.
This permits using different compactness choices for each job. -/
def Dealt (G : Hy Fabric) : Prop :=
  ∃ H : Hy Fabric, Ev (Echo w.site.ticks H) ∧ CdNegl w.site.K (H - G) ∧
    if j.pin then ∃ (h : Hy (Duo Fabric)) (a : Hy ℂ), j.Won w H h a
    else ∃ (h : Hy (Duo Fabric)) (c : Hy (Duo VField)) (p : Hy (Duo Fabric)), j.Turn w H h c p

end Control.Job
end

/-! ## Identifying the pair conventions -/

section
namespace Beacon

open Cyl Control.Optic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem rotate_eq (z : ℂ) (f : Duo E) (i : Fin 2) :
    rotate z f (finTwoEquiv i) = cscale z (fun j => f (finTwoEquiv j)) i := by
  fin_cases i <;> simp [finTwoEquiv, rotate, Replay.probe, cscale_fst, cscale_snd]

variable {s : Site} {z : Circle} {f : Duo (V 4 → E)}

theorem twist_of (h : Twists s.ticks z (fun i => f (finTwoEquiv i))) :
    Twist s z X f := by
  intro x _ b
  obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
  rw [rotate_eq]
  exact twists_iff.mp h i x

theorem twists_of (h : Twist s z X f) (h0 : ∀ b, f b 0 = 0) :
    Twists s.ticks z (fun i => f (finTwoEquiv i)) := by
  refine twists_iff.mpr fun i x => ?_
  rw [← rotate_eq z (fun b => f b x)]
  by_cases hx : x = 0
  · simp [hx, rotate, h0]
  · exact h x hx _

end Beacon
end

/-! ## Residual estimate helpers -/

namespace Beacon
open scoped Ultra.Grow

open Ultra

variable {E : Type*} [NormedAddCommGroup E] {x y : Hy E} {b : Budget}

theorem strict_congr (h : ‖x‖ ≺[b] 1) (he : Ev (y = x)) : ‖y‖ ≺[b] 1 := by
  ugrow [h, he.mono (congrArg norm)]

theorem strict_zero (h : Ev (x = 0)) : ‖x‖ ≺[b] 1 := by
  ugrow [h.mono (fun h => (congrArg norm h).trans norm_zero)]

theorem strict_add (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) : ‖x + y‖ ≺[b] 1 := by
  ugrow [hx, hy, Ev.of_forall (norm_add_le x y)]

theorem strict_sub (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) : ‖x - y‖ ≺[b] 1 := by
  ugrow [hx, hy, Ev.of_forall (norm_sub_le x y)]

theorem strict_smul [NormedSpace ℝ E] {a : Hy ℝ} (ha : a ≲[b] 1)
    (hx : ‖x‖ ≺[b] 1) : ‖a • x‖ ≺[b] 1 := by
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [ha, hx]

end Beacon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
