module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.CompareDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Post.ImplSections

-- internal

/-!
# Post-superposition comparison

Short public API file.
Definitions: `Geometry` (reduction fields and infinitesimal chart),
`Contract` (cleanliness and force certificate),
`CompareDefs` (comparison target and conventions).
Implementation files in `Canon.Impl` let this API stay small.

Besides `post`, provide estimates for the wave coefficients that go
into Ret estimates: `Base` API on nominal operator `p`, then `Clean`
API on trimming and corresponding variation `dp`.

## Proof guide

`post`: full-degree chart comparison (Canon.4), at the field
level, before taking the physical quotient. Starting with certified
forcing sources and their conormal synthesis, propagate constraints
and compare in the presence of first variations. The covariance
target is for linearized **Einstein tensor** sources. Vacuum
equations, scale compatibility, and the seal are needed only through
the indicated tolerances, not exactly.

Here are details of how the implementation is split up.

* `Impl.Wave`, `Nil.LiftAPI`: formulas for the short-wave coefficients,
  and passing reduced operators from fields to the differential algebra
  of complex asymptotic jets. E.g. `Lift.linFℂ` transfers the wave
  operator F' on metric perturbations. The same coefficient formulas
  make sense on an abstract sheet.
* `Impl.Patch` and the `Patch` facade: transfer clean low backgrounds.
  For example, scale compatibility is exact in the jet algebra
  (interpolation from negligible field-level errors), so is the
  infinitesimal chart rule. Trim the varied auxiliary data so the
  varied constraint on the canonical sheet vanishes.
* `Impl.Operator`: `Base.p`, `Base.dp` estimates using the wave
  formulas and arc rate link. In particular `Base.variation_wave`
  identifies the short-wave variation operator in the jet algebra.
  Also transfer physical Ricci to show low vacuum in unrescaled units.
* `Impl.Covariance`: the PDE calculation on an **abstract**
  differential algebra with prices. Besides prices we encode
  admissible classes by a self-link: slow coefficients (grade 0)
  and retarded waves (grade 1). Closed under differentiation and
  applicable sheet operations by the rate calculus. Assume retarded
  wave estimates on the nominal sheet. Work through first variation
  by passing to dual numbers, so the combination of equations and
  estimates only needs to be done once. The comparison argument:

    - (`Pair` vacuum lemmas.) Both sheets are vacuum through tolerance,
      using chart covariance and gauge trimming for the canonical one.
    - (`Sol.control`.) Solve `F'u = f` through variation, on each sheet
      with the certified source. Let `gap = C'u − g` and `debt = E'u − p`
      be the discrepancies from the gauge and stress targets.
      From the seal and reduced equation, B(gap) + debt is small;
      from conservation, div(debt) also. Thus the auxiliary wave
      applied to the gap is small. Energy gives small gap (hence small
      gauge constraint where the source vanishes); then small debt too.
      To handle off-shell errors in identities needed here,
      `Vacuum.errors` cuts the rate filtration where vacuum is exact.
    - (`Sources.conjugate`.) Subtract the two stress conclusions, using
      the exact chart repositioning and the seal's covariance bound. Thus
      `E'r` is small, for residual r = canonical δu minus the sum of
      actual δu, chart action, and source lift.
    - (`pure_gauge`.) Solve vector wave for V s.t. `C'JV = C'r`. Then
      `F'(r − JV)` is small by vacuum, finishing by energy.
* `Impl.Sections`: realization on jet sections on the print slab.
  The admissible waves have CM representatives, so we can apply Ret
  energy and solve vector and canonical waves in this class, and the
  V found above has outgoing WKB estimates. Two transfer tasks:
    - (`Mesh.grades`, `backed`.) Pass the seal through synthesis with a
      link from families of sections indexed by mesh points to
      single sections. At grade 0 a constant family with admissible
      slow section. At grade 1 the family is related to its weighted
      sum; formulated via internal representatives to take the
      hyperfinite sum. This too is a rate link so we needn't hand
      propagate additive operations through the nonlinear formulas.
      Pricing the sum in the end loses the cost of weights and cardinality.
    - (`twin_eq`, `twin_identified`.) Transfer the actual solution
      along its arc, obtaining a dual solution with the actual synthesized
      source. This is the same as the solution on the actual sheet in
      the algebraic comparison, by uniqueness on the nominal sheet.

  In the end (`finish`), translate to estimates on Out where sources
  vanish, with ordinary field-level retarded solutions for further use.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Accelerate

open ER Wave Ret
open Ep (K)

variable [Epoch] [ladder : Ladder]
include ladder

-- uniform API signatures

set_option linter.unusedSectionVars false

variable {b δ : ℋ Base} {c : ℋ GFix}

theorem Base.Regular.good (h : Base.Regular b) : Good b.p := /-impl-/
  h.good_e

theorem Base.p_close {b c : ℋ Base}
    (hb : Base.Regular b) (hc : Base.Regular c)
    {x : ℋ (X 4)} (hx : World x)
    {m : ℝ} (h : K.Bd m (b.g x - c.g x)) :
    K.Bd m (b.p.prin x - c.p.prin x) := /-impl-/
  (hb.sound hx).wp_close (hc.sound hx) h

theorem Base.p_congr {b c : ℋ Base}
    (hb : Base.Regular b) (hc : Base.Regular c)
    (h : ∀ x : ℋ (X 4), World x → K.Negl (b.pack x - c.pack x))
    {x : ℋ (X 4)} (hx : World x) :
    K.Negl (b.p x - c.p x) := /-impl-/
  Base.congr_p hb.toOk hc.toOk h hx

theorem Base.p_plot {b : ℋ (ℝ → Base)}
    (reg : ∀ t : ℋ ℝ, K.Bd 0 t → Base.Regular (b t))
    (close : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 4), World x →
      K.Bd (-0.1) ((b t).g x - (b 0).g x))
    (arc : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => (b t).pack x))
    {x : ℋ (X 4)} (hx : World x) :
    K.Plot .arc (fun t => (b t).p x) := /-impl-/
  Base.plot_p (fun t ht => (reg t ht).toOk) close arc hx

theorem Clean.trim_sized (h : Clean b δ c) :
    Base.Sized (c.trim b δ) 0.002 := /-impl-/
  h.trim_size

theorem Clean.dp (h : Clean b δ c) {x : ℋ (X 4)} (hx : World x) :
    K.Sym Ep.z 0.003 (b.dp (c.trim b δ)) x := /-impl-/
  h.dp' hx

/-- Localized estimate in terms of the repositioned metric variation. -/
theorem Clean.tight (h : Clean b δ c) {x : ℋ (X 4)} (hx : World x)
    {d a : ℝ} (hd : Ep.z ≤ d)
    (met : K.Sym d a (c.metric b δ) x) :
    K.Sym d (a + d) (c.trim b δ).pack x ∧
    K.Sym d (a + 2*d) (b.dp (c.trim b δ)) x := /-impl-/
  h.tight' hx hd met

/-- Varied principal symbol at null k, in terms of the repositioned metric variation. -/
theorem Clean.dp_quad (h : Clean b δ c) {x : ℋ (X 4)} (hx : World x)
    (k : ℋ (X 4)) (modt : K.Modt k)
    (null : K.Negl ((tensor b.g x).inv.bil k k)) :
    let v : ℋ (X 4) := (tensor b.g x).inv.mv k
    K.Negl ((varied ((b.dp (c.trim b δ)).prin x)).bil k k +
      (tensor (c.metric b δ) x).bil v v / ((tensor b.g x).inv 0 0)) := /-impl-/
  h.dp_quad' hx k modt null

/-- Low metric and variation are vacuum to high precision,
also in unrescaled physical units. -/
theorem Clean.ric (h : Clean b δ c) {x : ℋ (X 4)} (hx : World x) :
    K.Bd (-1000) (ric b.phys x) ∧
    K.Bd (-1000) (dRic b.phys (b.dPhys δ) x) := /-impl-/
  h.ric' hx

variable {e d : ℝ} {g : ℋ Front} {S : ℋ Plate} {t : ℋ Track}

/-- Synthesize the actual and canonical retarded solutions after mesh
superposition, and compare them. See `Compared` for conventions. -/
theorem post (clean : Clean b δ c)
    (setup : Setup e d b.p g)
    (density : Density d 200000 g S)
    {ι : Type}
    {mesh : ℋ (Finset ι)} {w : ℋ (ι → ℂ)} {s : ℋ (ι → WaveField Ink)}
    (mesh_ok : Backs b δ c g S mesh w s)
    (arc : Track.Ok e t b δ)
    (actual : Tracks g S t) :
    ∃ (u : ℋ (WaveField IdS)) (V : ℋ (WaveField (Fin 4))),
      Compared e d b δ c g S t u V := /-impl-/
  Post.finish clean setup density arc mesh_ok actual

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
