module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualFacing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualLace
public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Opposite perfect poles

Given a perfect shrinking pole (West), transfer it to a semisimple pole
at 1 in the expanding station (East). The spectral gap transfers with
shift -2. The two stations may use completely independent gauges and
stabilizers; vacuum and metric agreement are needed only on the shared
chamber.

Given control data on the shrinking side, and an invertible periodic
border on the expanding side, we also match the mode bases with opposite
adjoint testers. This matching (`Laced`) carries a gauge identity for use
in the four-wave illumination test. No continuity of any basis is needed.

See proof guide below.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "U" => Ground (Ten ℝ)

structure Match (θ : Turf) (P : ℝ) (u : U) (γ : ℕ) (s : Setup) (v : U) : Prop where
  stable : East.Stable θ γ P 600000 s v
  gauge : (s.expand 0).C v = 0
  vacuum : EqOn (weft .e v) 0 (sp ⁻¹' East.core)
  metric : EqOn (Ha.met v) (revMet (Ha.met u)) (sp ⁻¹' East.core)

/-- West tester with extra properties for domain-of-dependence arguments. -/
structure Supported (P : ℝ) {d : ℕ} (b : West.Beam d) (z : Fin d → U) : Prop where
  test : b.Tester P z
  raw (i) : (b.x P).m.dual.raw (z i).rev = 0
  inside (i) : Inside (z i)

class BridgeAPI : Prop where
  transfer {d : ℕ} {θ P g} {w : West.Witness d} (hw : w.Perfect θ P g)
      {γ s v} (hm : Match θ P w.u γ s v) :
    ∃ R : East.Reader d, East.Frame θ γ P 600000 s v (West.cut - 2) R ∧
      ∀ x, (East.ret γ P (West.cut - 2) s v).action R x = x
  testers {d : ℕ} {θ P g} {b : West.Beam d} (hw : b.Valid θ P g)
      {γ s v} (hm : Match θ P b.u γ s v) {t : Trim d}
      (ht : t.Backed γ P (East.cell s v) 600000 East.opp)
      (hd : t.D1 γ P (East.cell s v) = 0) :
    ∃ z : Fin d → U, Supported P b z ∧
      Laced P b.u v (b.incoming P) z
        (fun i => t.Y γ P (East.cell s v) (Pi.single i 1))
        (fun i => t.Z γ P (East.cell s v) East.opp (Pi.single i 1))

/-!
## Proof guide: reflecting a perfect pole

This specializes the argument of Paper IV (labels `iv:Ha6`, `iv:Hp1`).
The main uses:

* A perfect-pole station from the reverse construction should give
  the centered spectrum required in forward time, on **that very
  chamber**. In the notation here, West (`w`) is the shrinking side,
  East (`e`) the expanding; `Match` supplies the expanding problem,
  with its own stable gauge settings, on a vacuum background matching
  West under clock reversal. We ask for vacuum and matching on
  `East.core`, which is a bit bigger than necessary.
* On illuminated successes of the gain disk we also need a gauge
  identification. Quartet readings in the surgery should be
  testable using information from West: modes in one orientation
  should correspond to spacetime solvability tests in the other.
  (Cf. also Paper IV `iv:sky-tests`.)

What matters is the pointwise perfect-pole case: **no** need to
derive a differential identity by varying these settings or
identifications. Also we don't seek here e.g. the result for general
multipliers, or the full strip in the manuscript's conventions;
and we work with **real** linear spaces.

Entry point: class `BridgeAPI`, provider `crossing` (`Dual.Crossing`).
The rest of this note is intuition/map to that proof.

### Four returns

Compare

```text
      W E
      W* E*
```

where W, E are West and East returns; the stars denote their literal
duals. Vertical comparisons use ordinary Green pairing
(`Dual.Seam`); diagonal arrows come from Einstein structure (chief
result: `Shuttle`). More precisely:

* **Vertically:** we transpose in *acceleration* variables — i.e.,
  just pair against the machine residual in coordinate measure — then
  reverse the clock for the dual machine. No weight shift here! Readings
  in feedback become sources, and vice versa, still properly
  sequenced in each delay pane. See `Dual.Basic`, `Dual.Machine` for
  definitions. The dual runs in the complementary chamber condition:
  supported ↔ restricted. At a relevant spectral rate cut, gap transfers
  from W to `W*` or E to `E*` and conversely; at gap we get perfect
  pairing (transposition) on outer (`past`) spectrum. This uses
  **positive-level** estimates in both directions: it's the *finite
  past parts* for which we need perfect pairing, not low-regularity duality.
* **Diagonally:** `W → E*, E → W*`, on entire sufficiently regular
  solution families twisting by an invertible matrix each period P.
  (Suitable growth condition; allows whole outer spectral groups.)
  We convert through physical metric variations, as the paper's
  argument with physical pairings suggests; **here** we incur the
  weight shift. Multiply the twist by exp(2σP), σ = -1 for source
  West, +1 for source East. See below.
* Calculating the spectrum: use corresponding rate cuts β (West)
  and β - 2 (East). Suppose temporarily both gaps are known. Then use
  diagonal arrows to embed each outer group into the opposite
  *dual* outer group, intertwining with the shifted action. Thus by
  both vertical correspondences all dimensions agree; and a scalar
  action on West transfers (shifted) to East.
* In fact we start with a West gap at 1.95 and scalar action exp(2P).
  Do the calculation **just below** this: common gaps can be found,
  and it's still the same West outer group. So get the identity on an
  equal-dimensional East outer group there. Thus can raise back to the
  desired East cut, still a gap with the same past (it's a negative cut).
  See `Summit`, `summit_shift` in `Dual.Measure`.

### Heart of the diagonal argument

`Dual.Shuttle` for the statement, `Dual.Both`/`Dual.Flight` for the
proof. Now work on the open disk
(`lens`, through all time), the active region of the expanding shop.
No seam return needed in this argument. Write M for the linearized
reduced metric operator (machine), N for the invertible factor
(`normE`) putting the residual back in stress variables. We have

```text
  N M h = L H + B C h
```

Here:

* H is the **physical** metric variation for h (`dGland`).
* L is linearized Einstein, output a stress **density**, dual
  to physical metric variations. L has the symmetry of second
  variation.
* C is the linearized gauge; B the correction; these can involve
  nonlocal feedback (sensing/sending localized to the lens).

We have auxiliary stability for

* `D B` with D the stress divergence (`rip`);
* `C J` with J the gauge variation by a vector field.

Up to invertible factors as above these are wave machines too.

#### At the source

Input: (sufficiently regular, suitably growing twist S) solutions
of `M h = 0` on lens.

1. C h solves the first homogeneous auxiliary equation, by
   Bianchi, with same twist. So C h vanishes. Thus L H vanishes:
   see `Tailored.physical`.
2. Pure gauges (with appropriate twist and support) can be removed:
   if h is J of such a vector, use the second homogeneous equation
   to see that vector is zero on lens.

H has twist T = exp(2σP) S, by restoring physical scale. Pull H
into target coordinates (reverse time), obtaining k.

#### At the target

Use the target version of the operator identity. By covariance `L k = 0`
and k has twist `T⁻¹`. We want to modify k by Lie derivative so

```text
  B* k' = 0
```

(on probes, star here meaning formal transpose). To do so, solve

```text
  (D B)* v = B* k
```

i.e., up to the residual normalization, solve the literal dual
auxiliary equation, available for the twist T in its clock. Take

```text
  k' = k - D* v.
```

This adds a Lie derivative: `v` is twice the lowering of the gauge
vector field (hence the gauge vector is back at twist `S⁻¹`). Thus
still `L k' = 0`. Put

```text
  w = Nᵀ k'.
```

So `M* w` vanishes on lens: pairing w against M on probes gives
zero by L symmetry and `B* k' = 0`. Thus w (run backwards) solves
the literal dual with **twist T**, as desired.

The probes here can live away from delay pane boundaries; and
the gauge takes probes to probes, thanks to the strict sensor and
sender supports. For completeness of testing we can conclude right
across those pane boundaries by continuity.

Everything is linear in the mode-family parameter. The appropriate
disk support condition persists throughout: fields are represented
on a spatial torus; when source is East we keep them supported on
the closed disk.

#### Injectivity

`ThreadEq` records the gauge relation: after undoing Nᵀ and pulling
back to the source, w gives H plus a pure gauge (gauge vector
twisting by S in our construction), even on the disk edge. The
kernel of the family of w's on lens is invariant under S, so by
step 2 at source, h vanishes on lens throughout this kernel. See
`Tailored.reflects`.

### Getting to/from this lens calculation

* `Dual.Shiny` (`DualAPI`, provider in `Dual.Luster`):
  dual machine coefficients including regularity under perturbations;
  fit to complementary shops including causal propagation geometry.
  And `Dual.Access`: half-transport rate for primal also works for the
  dual (transpose along reversed light rays). Thus can use return
  theory for both machines vertically. See `Gold` for a bundle
  including spectral hypotheses (also `Dual.Facing`, `FacingAPI`
  also provided in `Dual.Access`, lets us use even the dual estimates without any
  matching).
* Two radii! West starts on a slightly larger disk than lens.
  `Dual.Access`: can run the problems also at lens radius, with
  spectral estimates for both primal and dual, for the metric and
  auxiliary machines (so, for the West machine: either restriction
  disk size for primal; either support disk size for dual). Also
  get injectivity for West restriction of modes to lens — propagate
  across the collar by finite propagation with strict outflow.
* `Dual.Spiral`: work with literal equations on twisted modes,
  passing to canonical torus extensions as needed for return
  theory; and identify twisted solutions with modes.
* `Dual.Crossing`, `Gold.tailored`: auxiliary spectra depleted
  for dual too (vertical comparison), thus for both problems also
  at lens radius (smaller support disk for dual can only reduce its
  past, then vertical comparison again). Thus twisted solve and
  uniqueness properties for the auxiliary machines there.
  `weave`: apply diagonal argument to sufficiently regular twisted
  solutions. Output fits even if we have to go back to the bigger
  disk: it's a supported solution in that case.

### Bases

For illumination we want the thread identities in particular bases
(`Dual.Lace`). Do the diagonal comparisons on the basis families
(`Dual.Crossing`). West basis yields a full East tester family, thus
an invertible combination of the border testers; East border-mode
basis yields a full West tester family. Finally normalize West
testers (as in Paper IV `iv:dual-actuators`): their evaluations on
actuator columns are nonsingular by seam pairing and actuator
control, so by basis change arrange the tester property for
illumination (`Dual.Measure`, `tune`). Note also their support in
the smaller disk (further consequence: see `Dual.Dark`).
-/

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
