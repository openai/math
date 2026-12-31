module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Chamber geometry

Access to stencils, the past condition, outflow and radial dependence.
We also record basic properties of the canonical representatives.
For quantitative bounds, see `Ground.Iso_extendPhys`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.EAlg SmoothBranching.EAlg

local notation "Met" => V 4 → Mat 4 4
local notation "U" => Ground (Ten ℝ)

/-- Same as the metric of `Scene.realMach` (or `mach`). -/
abbrev panelMet (γ : ℕ) (u : U) : Met :=
  fun z => (Reduced.psym (clipValue γ (u.uncurry z)))⁻¹

/-- Signed radial flux condition (taking the minus sign for inflow). -/
structure EffluxWith (ρ : V 3 → ℝ) (g : Met) (σ : ℝ) (J : Set ℝ) : Prop where
  sliced : ∀ z, ρ (sp z) ∈ J → Sliced (g z)
  temporal : ∀ z, ρ (sp z) ∈ J →
    (Cone.ofSlice (g z)).temporal (σ • grad (fun y => ρ (sp y)) z)

abbrev Efflux := EffluxWith rad
abbrev EffluxE := EffluxWith radF

def radialZone (T : Set ℝ) (a b : ℝ) (σ : ℝ := 1) : Set (V 4) :=
  {z | z 0 ∈ T ∧ σ * rad (sp z) ∈ Icc a b}

def radialZoneE (T : Set ℝ) (a b : ℝ) (σ : ℝ := 1) : Set (V 4) :=
  {z | z 0 ∈ T ∧ σ * radF (sp z) ∈ Icc a b}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A restriction/extension operator for a closed chamber in the central cube. -/
structure Projects (K : Set (V 3)) (cut : (V 3 → E) →ₗ[ℝ] (V 3 → E)) : Prop where
  agree {f : V 3 → E} :
    (torGauge (sob 5)).mem f → EqOn (cut f) f K
  idem {f : V 3 → E} :
    (torGauge (sob 5)).mem f → cut (cut f) = cut f
  ext {f g : V 3 → E} :
    TPer f → Continuous f → TPer g → Continuous g → EqOn f g K → cut f = cut g
  iso {k : ℕ} {u : Ground E} {T : Set ℝ} :
    (Iso (k+6) T).mem u → u.Per T →
    let v : Ground E := fun t => cut (u t)
    (Iso k T).mem v ∧ v.Per T ∧
      (∀ t ∈ T, EqOn (v t) (u t) K) ∧ ∀ t ∈ T, cut (v t) = v t

end

class PanelAPI : Prop where
  -- Stencils
  forBall : ForBall ballStencil
  forOuter : ForOuter outerStencil
  forBand : ForBand bandStencil

  goodI : shopI.Good
  acceptsI : shopI.Accepts ballStencil
  goodE {r : ℝ} : r ∈ Icc 0.18 0.25 → (shopE r).Good
  acceptsE {r : ℝ} : r ∈ Icc 0.18 0.25 → (shopE r).Accepts outerStencil

  projects_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {r : ℝ} :
    r ∈ Icc 0.05 0.25 →
    Projects (E := E) {x | rad x ≤ r} (ballStencil.extendPhys (ball r))

  projectsI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] :
    Projects (E := E) ki canonI

  projectsE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {r : ℝ} :
    r ∈ Icc 0.18 0.25 → Projects (E := E) (ke r) (canonE r)

  fitsI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {f : V 3 → E} :
    (torGauge (sob 5)).mem f →
    (∀ x ∈ cube, 0.132 < rad x → f x = 0) → shopI.Canon f

  fitsOnI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {T : Set ℝ} {u : Ground E} :
    Span T → (Iso 8 T).mem u → u.Per T → u.Class 1 T →
    (∀ t ∈ T, ∀ x ∈ cube, 0.132 < rad x → u t x = 0) →
    shopI.FitsOn T u

  -- Past geometry
  past_ball {g : Met} {T : Set ℝ} {r : ℝ} :
    0 < r → r < 1/2 →
    (∀ t, TPer (fun x => g (tx t x))) →
    Efflux g 1 {r} → Shop.Past g T (fun _ => ball r)

  past_outer {g : Met} {T : Set ℝ} {r : ℝ} :
    0 < r → r < 1/2 →
    (∀ t, TPer (fun x => g (tx t x))) →
    Efflux g (-1) {r} → Shop.Past g T (fun _ => outer r)

  efflux_panel {γ : ℕ} {u : U} {σ : ℝ} {J : Set ℝ} :
    Ready γ {x | rad x ∈ J} u →
    Efflux (met u) σ J → Efflux (panelMet γ u) σ J

  efflux_open {u : U} {σ P : ℝ} {J : Set ℝ} :
    IsCompact J → J ⊆ Ioi 0 →
    Continuous u.uncurry → 0 < P → Function.Periodic u P →
    Efflux (met u) σ J →
    ∃ ε > 0, ∀ v : U, (∀ t x, rad x ∈ J → ‖v t x - u t x‖ < ε) →
      Efflux (met v) σ J

  pastI {γ : ℕ} {u : U} {T : Set ℝ} :
    Outflow (met u) (Icc 0.112 0.133) → Ready γ ki u → u.Per univ →
    Shop.Past (panelMet γ u) T (fun _ => shopI.out)

  outflow_open {u : U} {P : ℝ} {J : Set ℝ} :
    IsCompact J → J ⊆ Ioi 0 →
    Continuous u.uncurry → 0 < P → Function.Periodic u P →
    (∀ t x, rad x ∈ J → Reduced.Good (u t x)) → Outflow (met u) J →
    ∃ ε > 0, ∀ v : U, (∀ t x, rad x ∈ J → ‖v t x - u t x‖ < ε) → Outflow (met v) J

  depends_radial {g : Met} {T : Set ℝ} {a b σ P : ℝ} :
    IsLowerSet T → 0 < P → Function.Periodic g (tx P 0) →
    σ ≠ 0 → 0 ∉ Icc a b →
    ContinuousOn g (radialZone univ a b σ) →
    Efflux g σ {r | σ*r ∈ Icc a b} →
    PDE.Depends g (radialZone T a b σ) {z | σ * rad (sp z) = a}

  -- Counterparts for the expanding depth
  past_ballE {g : Met} {T : Set ℝ} {r : ℝ} :
    0.1 ≤ r → r ≤ 0.175 →
    (∀ t, TPer (fun x => g (tx t x))) →
    EffluxE g 1 {r} → Shop.Past g T (fun _ => ballE r)

  efflux_panelE {γ : ℕ} {u : U} {σ : ℝ} {J : Set ℝ} :
    Ready γ {x | radF x ∈ J} u →
    EffluxE (met u) σ J → EffluxE (panelMet γ u) σ J

  efflux_openE {u : U} {σ P : ℝ} {J : Set ℝ} :
    IsCompact J → J ⊆ Ioi 0 →
    Continuous u.uncurry → 0 < P → Function.Periodic u P →
    EffluxE (met u) σ J →
    ∃ ε > 0, ∀ v : U, (∀ t x, radF x ∈ J → ‖v t x - u t x‖ < ε) →
      EffluxE (met v) σ J

  outflow_openE {u : U} {P : ℝ} {J : Set ℝ} :
    IsCompact J → J ⊆ Ioi 0 →
    Continuous u.uncurry → 0 < P → Function.Periodic u P →
    (∀ t x, radF x ∈ J → Reduced.Good (u t x)) → OutflowE (met u) J →
    ∃ ε > 0, ∀ v : U, (∀ t x, radF x ∈ J → ‖v t x - u t x‖ < ε) → OutflowE (met v) J

  depends_radialE {g : Met} {T : Set ℝ} {a b σ P : ℝ} :
    IsLowerSet T → 0 < P → Function.Periodic g (tx P 0) →
    σ ≠ 0 → 0 ∉ Icc a b →
    ContinuousOn g (radialZoneE univ a b σ) →
    EffluxE g σ {r | σ*r ∈ Icc a b} →
    PDE.Depends g (radialZoneE T a b σ) {z | σ * radF (sp z) = a}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
