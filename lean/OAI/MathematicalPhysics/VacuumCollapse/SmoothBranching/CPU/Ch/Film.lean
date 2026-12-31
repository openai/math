module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoRun

/-!
# Wave sketches on the actual drum

An exact propagation step is replaced at high frequencies by a kernel
step of a `Sketch`. We collect here the contracts on the sketches not
involving the exact propagator. In particular:

* the reference phase is fixed irrespective of the perturbation;
* the scaled amplitude is a symbol through the large finite orders we
  need, and of mild type through all YY orders;
* the engine hypotheses (including the sharp hypothesis) hold, so that
  the *chain* of kernel steps has good estimates even through
  logarithmic times;
* the walks tested by the engine are also strings in the sense used in
  ray geometry (`Interpolates`).

These apply to the trimmed frequency band needed by the CPU, not to all
kernels which may be used internally to prove the wave estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff
open Set

/-- String interpolating a walk. The estimates scale with the local
frequency to the power −0.45; in particular they remain good at the
high-frequency end of a string of large redshift. -/
structure Interpolates [Scale] (g : Hy Met) (G : Hy Grid) (r : Hy Walk)
    (f : Hy Track) : Prop where
  travels : Travels g G.start G.stop f
  radius {u : Hy ℝ} :
    Ev (u ∈ Icc G.start G.stop) → Ev (rad (f u).1 ≤ 0.13261)
  band {u : Hy ℝ} :
    Ev (u ∈ Icc G.start G.stop) →
      ∃ e : Hy ℝ, Freq (f.freq u) e ∧ Ev (b/10 ≤ e ∧ e ≤ 1.6)
  err {u v : Hy ℝ} :
    Ev (u ∈ Icc G.start G.stop) → Ev (v ∈ Icc G.start G.stop) → Lim (v - u) →
      f.err g u v ≲[sub] f.freq u ^ (-0.45 : ℝ)
  first {i : Hy ℕ} :
    Ev (i ∈ G.steps) →
      phaseErr (f.freq (G.time i)) (r i) (f (G.time i)) ≲[sub]
        f.freq (G.time i) ^ (-0.45 : ℝ)
  last {i : Hy ℕ} :
    Ev (i ∈ G.steps) →
      phaseErr (f.freq (G.time (i+1))) (r.arrival g G i) (f (G.time (i+1))) ≲[sub]
        f.freq (G.time (i+1)) ^ (-0.45 : ℝ)

/-- Comparison of the scaled amplitude to the leading symbol at an
individual test. The frequency cut is on a plateau in the central
band; elsewhere we allow a fade multiplier. -/
structure Tinted [Scale] [Master] (c : Hy Coeff) (F : Hy Sym)
    (K e s t : Hy ℝ) (x k : Hy (V 3)) (imp : Hy Bool) : Prop where
  value :
    ∃ r : Hy ℝ, Ev (r ∈ Icc 0 1) ∧
      ‖aScale K F.a imp (s,t,x,k) - r • lead c imp (s,t,x,k)‖ ≲[sub] hh ^ (0.9 * e)
  center :
    Ev (0.12*b ≤ e ∧ e ≤ 1.4) →
      Jet penOrd 0 (0.9 * e) (aScale K F.a imp - lead c imp) (s,t,x,k)

variable [Gait] [Master] [Clock] [Drum]

/-- The reference coefficient used in all sketches. -/
class Soundstage : Prop where
  art_lc [Scale] {o : Hy ℝ} : Alive o → Art o (lc 0)
  recess_g₀ [Scale] {o : Hy ℝ} : Alive o → Recess o g₀
  phase_typed [Scale] {s t : Hy ℝ} {x k : Hy (V 3)} :
    Alive s → Asking s t x k → Typed penFee 0 (front (lc 0)).all (s,t,x,k)
  phase_smooth [Scale] {s t : Hy ℝ} {x k : Hy (V 3)} :
    Alive s → Ev (|t - s| ≤ step) → Ev (k ≠ 0) →
      Ev (ContDiffAt ℝ ∞ (front (lc 0)).all (s,t,x,k))

export Soundstage (art_lc recess_g₀ phase_typed phase_smooth)

/-- Amplitude estimates in one frequency band. -/
structure Render [Scale] (F : Hy Sym)
    (K e s t : Hy ℝ) (x k : Hy (V 3)) (imp : Hy Bool) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ (aScale K F.a imp) (s,t,x,k))
  jet : Jet penOrd 0 0 (aScale K F.a imp) (s,t,x,k)
  typed : Typed penFee 0 (aScale K F.a imp) (s,t,x,k)
  lim : ‖k‖ ≐[Budget.level YY] 1 → Lim ‖aScale K F.a imp (s,t,x,k)‖
  tinted : Tinted (lc 0) F K e s t x k imp

variable [Graphite]

class SketchAPI : Prop where
  exists_sketch [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} :
    Showing n l r → Border r1 r2 → ∃ F : Hy Sym, Sketch n l r r1 r2 F
  showing [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Showing n l r
  border [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Border r1 r2
  engine [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Engine (stage l r) g₀ F
  sharp [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Sharp (stage l r) g₀ F (1 + 1 / Splan)
  S [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Ev (F.S = front (lc 0))
  χ [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F → Ev (F.χ = PDE.cutRad r1 r2)
  render [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F →
      ∀ {K e s t : Hy ℝ} {x k : Hy (V 3)}, Studio.Range (stage l r) K e →
        Ev ((stage l r).Slot s t) → Asking s t x k →
        ∀ imp : Hy Bool, Render F K e s t x k imp
  interpolates [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F →
      ∀ {G : Hy Grid} {M : Hy Masks} {imp : Hy Bool} {w : Hy Walk},
        Grid.Good G (stage l r) → Ev (WalkOK g₀ F M imp G w) →
          ∃ f : Hy Track, Interpolates g₀ G w f

export SketchAPI (exists_sketch)

namespace Sketch

export SketchAPI (showing border engine sharp S χ render interpolates)

end Sketch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
