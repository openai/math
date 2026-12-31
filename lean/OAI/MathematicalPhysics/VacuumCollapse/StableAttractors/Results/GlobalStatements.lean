module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalROfLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityVisibility
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRReceiver
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IntrinsicCertificate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MaximalDefs

/-!
# Statements of Theorems A–C

Revised for Paper V: `ABC` now covers its Theorems A–C jointly,
in particular including intrinsic recovery and maximizing
inequivalent continuations (`AFConclusion`). For the interval and
basins of Paper V Theorems A/B see `B`; `C` uses the same
interval as required.

Here we keep the **old theorem numbering** in names and comments.

Our target is `Results.ABC` (last declaration here). We include the metric convergence and emitter
profile of Theorem B already in A, and assert existence of MG as
well as the conclusions for every MG.

* `M` — auxiliary high regularity (for horizon geometry), as in
  Ch. “Local attraction”. Can fix any sufficiently large `M`.
* `J` — level in the main results, sufficiently large given M.
* `ST` — spacetime; `base` — marked image of the initial surface.
* `Λ` — cosmological constant (0 in A, B).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter

/-! ## Common features -/

/-- The model and curvature profile, common to the open set (one
per region in Theorem C). -/
structure Pattern where
  model : Cyl.Model
  record : Record

/-- In particular, `model` is discretely self-similar and vacuum
through its future similarity horizon (`Cyl.DSS`). We include the
horizon geometry, marked-ray and other tests of the “Local attraction”
chapter. And the exponent formula in terms of the marked rate.
Here `model.c` converts cylinder times into normalized log times. -/
structure Pattern.Good (σ : Pattern) (M J : ℕ) : Prop where
  profile : σ.record.Good
  model :
    ∃ p : Cyl.Orbit, ∃ κ ∈ Ioo (0:ℝ) 0.001, ∃ δ ∈ Ioo 0 κ,
      Cyl.LocalModel σ.model p M J κ δ ∧ σ.record.ν = 4 / (2 - p.κ / σ.model.c) ∧
      Function.Periodic σ.record.F ((2 * σ.model.c - p.κ) * σ.model.L)

/-- Interior patch coordinates give local level charts (thus with
level transitions to all other level charts). -/
def LevelCoords (J : ℕ) {S : ST} (patch : CollapsePatch S) : Prop :=
  ∀ x ∈ interior patch.domain, ∃ c, S.LevelChart J c ∧ patch.place x ∈ c.dom ∧
    c.coord ∘ patch.place =ᶠ[nhds x] id

/-- Conclusions about one collapse region.

* The embedded patch and tracking launch formalize B(1). We exhibit
  physical metrics on both cylinders of the early slab. They are the
  `launch.phys` metrics times `s^2`, and converge after rescaling,
  exponentially in spacetime H^J, to the model up to a constant.
  See `Cyl.Tracks`, in particular `Cyl.Converges`. No particular
  tracking tolerance ε is needed in the statement.
  The patch embeds the portion strictly before the horizon into
  spacetime. See `CollapsePatch` and `EarlySlab.domain` (we can take
  the exterior-time face at .459 for the full slab with corner).
* The emitters are geodesics from `base` to the strong singularity
  as in A(2): a null emitter and an arc of timelike ones.
* They have the periodic curvature profile B(2).
-/
structure Collapse (M J : ℕ) (Λ : ℝ) (σ : Pattern) (S : ST) (base : Set S)
    (patch : CollapsePatch S) (es : Emitters S) : Prop where
  embedded : patch.Embedded base
  boundary : patch.FutureBoundary
  tracking : ∃ launch : Cyl.Launch, ∃ s > 0,
    patch.early = EarlySlab.ofLaunch launch s ∧
    ∃ ε, Cyl.Tracks σ.model launch M J (s ^ 2 * Λ) ε
  emitters : es.Good patch base
  profile : σ.record.Fits es
  levelCoords : LevelCoords J patch

/-- Existence and conclusions in the maximal globally hyperbolic
development, following exactly the convention [V] A6.3: universality
in a common classical category. In addition we assert level-J
regularity, upgraded to smooth for smooth data.

`A` is the initial manifold (`Atlas`); `D` a marked spacetime.
-/
structure InMG (J : ℕ) (A : Atlas 3) (Λ : ℝ) (data : CData A) (smooth : Prop)
    (claim : (S : ST) → Set S → Prop) : Prop where
  exists_mg : ∃ D : Dev A, D.MG Λ data
  conclusion : ∀ D : Dev A, D.MG Λ data →
    D.AtLevel J ∧ (smooth → D.AtLevel ⊤) ∧ claim D.toST D.base

/-! ## Theorem A -/

/-- The spacetime conclusions of A. `es.Event p τ` means an emitter
event with interior time τ (normalized log time `σ.model.c * τ`).
`U` is the common open set of full measure of observer launches,
for a continuum of distinguishable vacuum continuations. -/
def AFConclusion (M J : ℕ) (σ : Pattern) (S : ST) (base : Set S) : Prop :=
  -- A(4), all timelike geodesics future incomplete
  (∀ p ∈ S.pts, ∀ v, S.Timelike p v → BddAbove (S.times p v)) ∧
  ∃ (patch : CollapsePatch S) (es : Emitters S) (I : Scri S),
    -- A(2) and B(1),(2)
    Collapse M J 0 σ S base patch es ∧
    -- Paper V: intrinsic recovery
    S.Intrinsic σ.record es.ray ∧
    -- A(1),(3), infinity and visibility
    I.Visible es.Event ∧
    -- A(4),(5), reception before crossing, passage through
    -- regular horizon and distinguishable futures
    (∃ U, RelOpen (S.launch base) U ∧ U.Nonempty ∧
      S.tan.Null 6 (S.launch base \ U) ∧
      (∀ u ∈ U, S.Receives S.pts es.Event u) ∧
      ∃ e, S.Departs base 0 J S.pts U e ∧ CanRetainMaximal 0 J e) ∧
    -- A(6), across the last cut
    ∃ e : Continuation S, e.Good base 0 J ∧ I.Beyond es.Event base e.T e.incl

/-- ℝ³. -/
abbrev space : Atlas 3 := Atlas.euclid univ

/-- A basin as in A. `Basin` includes nonemptiness and openness
relative to all level-J constraint data, positive ADM mass, every
positive mass attained, and density of smooth members even within
each fixed mass section. -/
structure ASet (M J : ℕ) (σ : Pattern) (basin : Set AFData) : Prop where
  pattern : σ.Good M J
  data : AFData.Basin J basin
  spacetimes : ∀ d ∈ basin, InMG J space 0 d.data d.Smooth (AFConclusion M J σ)

/-- **Visible collapse and continuation.** -/
def A (M J : ℕ) : Prop := ∃ σ basin, ASet M J σ basin

/-! ## Theorem B -/

/-- **Distinct basins at fixed regularity.**
For a given target interval `I` (the `I_J` in the manuscript).
In fact we needn't require that the open subsets be intervals. -/
structure B (M J : ℕ) (I : Set ℝ) : Prop where
  invariant : ∀ (S T : ST), S.Regular 2 → S.Open → T.Regular 2 → T.Open →
    ∀ c f, S.Homothety T c f → S.W = T.W
  basins : ∀ O ⊆ I, IsOpen O → O.Nonempty →
    ∃ σ basin, ASet M J σ basin ∧ σ.record.ν ∈ O ∧
      ∀ d ∈ basin, ∀ D : Dev space, D.MG 0 d.data → D.diamondPowers.Nonempty ∧ D.W ∈ O

/-! ## Theorem C -/

/-- The spacetime conclusions of C. Same local collapse profile and
emitters, here for n causally unrelated regions in one spacetime.
Local observers in each region receive late signals and pass into
distinguishable futures. They approach the horizon graph of their
collapse patch (`Last`). A common continuum of continuations (and maximal selection) works
across all regions. -/
def ClosedConclusion (M J : ℕ) (Λ : ℝ) {n : ℕ} (σ : Fin n → Pattern)
    (S : ST) (base : Set S) : Prop :=
  ∃ (patch : Fin n → CollapsePatch S)
    (es : Fin n → Emitters S)
    (U : Fin n → Set S.TanPt),
    (∀ i, Collapse M J Λ (σ i) S base (patch i) (es i)) ∧
    (∀ i j, i ≠ j → ∀ p ∈ (patch i).region, ∀ q ∈ (patch j).region, ¬ S.Le p q) ∧
    (∀ i, RelOpen (S.launch base) (U i) ∧ (U i).Nonempty ∧
      ∀ u ∈ U i, S.Receives (patch i).region (es i).Event u ∧ (patch i).Last u) ∧
    ∃ e, (∀ i, S.Departs base Λ J (patch i).region (U i) e) ∧ CanRetainMaximal Λ J e

/-- **Local collapse on closed Cauchy surfaces.** Here `N` is the
closed connected smooth three-manifold with its full atlas.
Again `Basin` includes the density of smooth members. -/
def C (M J : ℕ) (I : Set ℝ) : Prop :=
  ∀ N : Atlas 3, N.ClosedConn →
    ∀ (Λ : ℝ) (n : ℕ), 0 < n →
      ∀ O : Fin n → Set ℝ, (∀ i, O i ⊆ I ∧ IsOpen (O i) ∧ (O i).Nonempty) →
        ∃ σ : Fin n → Pattern, (∀ i, (σ i).Good M J ∧ (σ i).record.ν ∈ O i) ∧
          ∃ basin, CData.Basin N Λ J basin ∧
            ∀ d ∈ basin, InMG J N Λ d (CData.Valid N Λ ⊤ d) (ClosedConclusion M J Λ σ)

/-- Theorems A, B and C together. -/
def ABC : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ J in atTop,
    A M J ∧
    ∃ x y : ℝ, 2 < x ∧ x < y ∧ y ≤ 2 + 4 / J ∧
      B M J (Ioo x y) ∧ C M J (Ioo x y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results
