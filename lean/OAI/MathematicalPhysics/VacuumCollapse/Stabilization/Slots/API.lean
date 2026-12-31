module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial.MixedShot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.Incident
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# From packet quartets to rectangular wave tests

This is the passage from a wave-optics calculation for shifted waves to
an actual family to use in the Mc proof. The interface deliberately
retains the real shift parameter of that calculation. The family
(`Trial.Shot` with `Trial.Turn`) is made of chamber fields.

* At base: its mixed derivatives give the requested incoming probes,
  and mixed derivatives of its equation are small at orders
  two and three (at four we still have a useful bound).
* With shift: mixed derivatives of its equation give known actor
  coefficients modulo terms constant in the shift. **Shift derivatives
  of these coefficients** have the desired diagonal leading test.

The shift derivatives in the second conclusion are the key here. We
do not have to differentiate the wave-optics calculation at all. We
interpolate, using a separate argument for uniform polynomial bounds
on all shift derivatives, based on a sharp estimate for the
periodic bordered problem.

## Guide

Here are the internal steps (the provider theorem `Slots.api` is in
Ensemble). This part plays the role of extracting coefficients in
`iv:Mc-bordered` of the manuscript. It computes readouts *before* vacuum repair,
and works with actual quartets instead of angled averages.
We give informal formulas. Estimates are asymptotic in the zoom
regime with wavelength `b` (here also `r`); think of a fixed chamber
setup and frequencies $K=1/b$ going to infinity. Macroscopic data
are standard by level 2. Except on the final macroscopic comparison,
O-estimates below allow sub-power losses, and a negligible quantity
is one smaller than all powers of $b$. Regularity or estimates to
"every order" allow a separate eventual statement at each standard
finite order. Use one scaled center-shift parameter $x$ in $(-2,2)$
and one direction $v$.

* In Station, start with macroscopic chamber and border data under
  `Station`. Vary the base field along a quadratic axis at parameter
  $bx$, with coefficients given by the base trimmed responses.
  The border stays good along these small moves. Write $L_x$ for the
  clipped linearized wave operator there; it includes feedback but
  we keep the Scene fixed.
* In Track, take four incident probes $P_i$. Use the exact periodic
  solver successively on nonempty slots $S$ among the four. Write
  $w_S$ for the resulting field (`track`), $d_S$ for the actor or
  obstruction coefficients (`voice`). The equation (`Exact`) is

  $L_x w_S + F_S = I_S + B d_S$,

  with $B$ the emit columns and $F_S$ the nonlinear source `src`
  from proper slots. The only incoming term is $I_{\{i\}}=L_0 P_i$,
  independent of $x$. We correct $P_i$ at singleton slots and zero at
  higher slots; corrections are supported as required by the trimmed
  solver and have reading zero. In particular $w_{\{i\}}(0)=P_i$.
* The fields have `Rhythm` where needed: regularity to every order
  costing $O(K^{C+k})$ at space-time order $k$, simultaneously at
  **all** orders in $x$. For $d_S$, `Tempo` means $O(K^C)$ at every
  order in $x$. The sources preserve rhythm, as do the solves
  (`Station.carry`, using `propagate` in Rhythm).
  The idea is that each time we have to differentiate the operator,
  we lose two space-time orders to $L$ but gain one from the solve
  and a factor $b$ since the coefficients vary slowly. We do this
  with parameter boxes, controlling normalized mixed differences at
  a box provided we have controlled them on lower-dimensional faces
  (at one order higher in space-time). Freeze $L$ at one vertex: the
  difference of operators vanishes at that vertex, so in applying
  the difference, we can replace the solution there so its top mixed
  difference vanishes. This closes the induction without assuming
  any parametric regularity. We use the anisotropic Sobolev ladder
  (`Rung`) for the sharp gain of one space-time order.
* In Concert we apply `Cross.API` at each point of the shift, for
  each quartet in the array of probes (`Choir`). The equations,
  adjoint testing and stability under comparison (`Sound`) are
  just what the wave-optics calculation consumes. Consequently
  the actors are negligible except on the full diagonal, where
  $b d_{[4]}$ has a sinusoidal leading term with $O(b^{0.2})$
  error, in terms of actual ray readings.
* In Ensemble, by interpolation with our coarse polynomial bounds,
  the first two derivatives agree with the derivatives of this
  model to leading order. Only on the model side do we use that the
  phase and stress readings approximate their targets macroscopically
  (up to two normalizations, see `Echo`), so this last approximation
  does not need to be good on a wavelength scale.
  This gives `Trial.Aim`: for one choice of pitch we test the
  first derivative and for another the second. We get the respective
  diagonal tensor patterns $Y Z$, $Y^2 Z$ in terms of target readings
  by accounting for a nuisance gain and the normalizations.
  Finally we realize overlapping field slots
  as a family polynomial in all probe amplitudes (`band`); verifying
  `Shot` includes converting our slot equations into statements
  about mixed derivatives via the Taylor API. On the base slice,
  at order four the actor can cost $O(K)$, not small but distinguishable
  from the $K^2$ and $K^3$ signal scales of derivatives (when the
  center-shift scaling is undone). Vacuum repair and drilling through
  to actual defect variations are downstream.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Beam SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Cross
open scoped Stabilization.Fixed
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

class API : Prop where
  play [Zoom] [Early] {m d : ℕ}
      {γ : Hy ℕ} {P : Hy ℝ} {h : Hy Cell} {t : Hy (Trim d)} {o : Hy Shop}
      {B : Hy BackgroundE} {c : Hy (Choir m)}
      {Y Z : Hy (V d)}
      {tests : Hy (Fin d × Fin d → V d)} {quad : Bool}
      (hm : 0 < m)
      (sγ : Std 2 γ) (sP : Std 2 P) (sh : Std 2 h) (st : Std 2 t) (so : Std 2 o)
      (shop : Ev (h.shop = shopE 0.196))
      (station : ∀ k : ℕ, 600000 ≤ k → Ev (t.Backed γ P h k o ∧ Strong γ P h k))
      (bu : Ev (B.u = h.u.uncurry)) (bp : Ev (B.p = (h.scene.env h.u).uncurry))
      (sy : Std 2 Y) (sz : Std 2 Z) (tests_std : Std 2 tests)
      (sound : Sounding B P c)
      (echo : Echo B c (fun p => t.Y γ P h (Pi.single p 1))
        (fun p => t.Z γ P h o (Pi.single p 1)) Y Z quad) :
    McRepair.Quiet γ h.scene h.u c.w ∧
      ∃ F : Hy (Trial.Space m → U),
        Trial.Shot γ P h c.w F
          (fun u => t.read P u) (fun a => t.emit a) (fun v => t.Y γ P h v)
          (fun v => t.Y₂ γ P h v v) (dotProduct Y) Z tests quad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
