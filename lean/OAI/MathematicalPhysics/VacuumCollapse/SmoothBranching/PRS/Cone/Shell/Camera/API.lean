module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Silence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI

/-!
# Raw wave with a quiet hole

Produces the hard-wave map at the **actual** background for the
quiet-hole construction (adapting PRS I.H.8, I.I.4). It will enter the growing vacuum
iteration. In the application this background has a hole on the left
(small log radius) and converges to a prescribed station on the right. The difficulty
is that the statistical wave construction is for periodic
backgrounds, and moreover requires damping — problematic at the
regular core.

So we work also with an auxiliary background `f` (same outside
the hole), and two periodic experiments `p` (proxy) and `s`
(station). `Layout` specifies how they fit. In particular:

* A depth `H` for the quiet hole, long compared with chart aperture
  but short compared with `L` (a length to fit the seam).
* Agreement on long regions up to negligible errors. This is for
  the estimates, notably payment of residuals with gas terms.
* **Exact** agreement for the proxy-station seam, and exact absence
  of launch on the proxy side for a long region of the hole. This is
  so the hard-wave formulas literally glue.

The hard wave is also required to agree literally on the right tail
with the formula used in imprinting at the station. We work in the
same probability space, so this is meaningful.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 40000

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stat Stat.D Cyl Render Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra Vacuum Vacuum.Studio Carve

/-- Exact agreement on an annulus specified by log radius. -/
structure EqualOn (d d' : Core) (I : Set ℝ) : Prop where
  g (x) : x ≠ 0 → ell x ∈ I → d.g x = d'.g x
  launch (y) : y ≠ 0 → ell y ∈ I → d.launch y = d'.launch y
  block (x) : x ≠ 0 → ell x ∈ I → d.block x = d'.block x
  stress (x) : x ≠ 0 → ell x ∈ I → d.stress x = d'.stress x

/-- Negligible difference on an annulus specified by log radius. -/
structure TinyOn [Freq] (d d' : Hy Core) (I : Hy (Set ℝ)) : Prop where
  g (x : Hy (V 4)) : Ev (x ≠ 0) → Ev (ell x ∈ I) → Tiny ‖d.g x - d'.g x‖
  launch (y p : Hy (V 3)) :
    Ev (y ≠ 0) → Ev (ell y ∈ I) → Tiny (d.launch y p - d'.launch y p)
  block (x : Hy (V 4)) : Ev (x ≠ 0) → Ev (ell x ∈ I) → Tiny ‖d.block x - d'.block x‖
  stress (x : Hy (V 4)) : Ev (x ≠ 0) → Ev (ell x ∈ I) → Tiny ‖d.stress x - d'.stress x‖

structure Layout [Freq] (d f p s : Hy Core) (c : Hy Chart) (P : Hy ℕ) (L H : Hy ℝ) : Prop where
  proxy : Guard {p} c P
  station : Guard {s} c P
  pos : Ev (0 < H ∧ 0 < L)
  old : Std 2 H
  deep : c.B ≺₀ H
  wide : ↑P ≲ L
  reef : ∃ S : Hy (Set Seed), Std 2 S ∧ Ev (f.1 ∈ S ∧ p.1 ∈ S ∧ s.1 ∈ S) ∧
    ∀ j : ℕ, Ev (Reef j S)
  haven : Ev (Haven 20 20 d.1 f.1)
  shoal : Ev (∃ b R, Shoal b R d.1 f.1 ∧
    ∀ x, rad x ≤ Real.exp (-H) → Carve.radius b x ≤ R / 4)
  outside : Ev (EqualOn d f (Ici (-8*H)))
  near : TinyOn f p (Icc (-L) (12*L))
  far : TinyOn f s (Ici L)
  seam : Ev (EqualOn p s (Icc L (12*L)))
  hole : Ev (∀ y, y ≠ 0 → ell y ∈ Icc (-L) (-H) → p.launch y = 0)

/-- Surface wave estimates and exact agreement at the station
(agreement at large radius whenever the inputs to the recipe agree
at large radius). As in `Surface`, we ask for Yield estimates
input-by-input; in particular, the comparison argument A₀ there
is free (we don't need the jump comparison as we have line fade
separately). -/
class PhotoAPI [Tape] : Prop where
  shoot [Freq] [Later] {d f p s : Hy Core} {c : Hy Chart} {P : Hy ℕ} {L H : Hy ℝ}
      {l : Hy ℕ} {t : Stat.D.Tune} :
    Layout d f p s c P L H →
    Calendar.Good (Calendar.one l d) → t.Good → t.ag = Tape.ag → t.δ = Tape.δ →
    ∀ᶠ ω : Family Dice in odds, ∃ X : Hy (Y → Tensor), Surface l t d X (Real.exp (-5*H)/2) ∧
      Ev (∀ y yS : Y, Silent (y.v - yS.v) → Silent (y.H - yS.H) →
        Silent (X y - poster Freq.N t c s P ω yS))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera
