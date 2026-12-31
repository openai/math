module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global

open scoped Names

open_stabilization_methods

/-!
# PDE part of wedge regularity

Contract splitting global estimates (here) from local cusp decomposition and
indicial inversion. See `Rider`: it also reports some of the finite-order estimates
and chamber PDEs used to justify the local constructions.

There are two main global steps:

* Smoothing on dips shrinking towards the past, down to a barrier
  just above the lower edge of the wedge band. This uses direct spatial estimates
  for the cusp (`Feather`).
* Smoothing of the difference from a model on the whole wedge. This uses
  properties of the model below the band, its cusp decomposition and
  smoothness of its PDE residual (`Model`).

All external estimates here use ordinary (limited) constants.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Set Filter Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}

local notation "U" => Ground (Ten ℝ)

/-- Full wedge. -/
abbrev full (τ : Take θ) (M : Mold) := M.D τ.view 2 2

/-- Dips used in Step I. -/
abbrev high (τ : Take θ) (M : Mold) :=
  M.dip τ.view 2 2 (M.lo + 1) .tip

/-- Dips used in Step II. -/
abbrev low (τ : Take θ) (M : Mold) :=
  M.dip τ.view 2 2 (M.lo - 1) .tip

/-- Regularity floor for claims here. -/
def floor (θ : Turf) := θ.S * 9 / 10

/-- Clipped PDE residual at `u` with the actual environment. -/
def residual (τ : Take θ) (γ : ℕ) (u : U) : U := fun t x =>
  (Ha.clip γ).form.resid (τ.scene.env τ.u t x, u.j2 t x)

/-- Clipped linearized PDE, at the actual base with the actual environment
and variation of the environment. -/
def dresidual (τ : Take θ) (γ : ℕ) (w : Song θ) (u : U) : U := fun t x =>
  fderiv ℝ (Ha.clip γ).form.resid (τ.scene.state τ.u t x)
    (τ.scene.denv τ.u w.u t x, u.j2 t x)

/-- Some low global estimates. -/
structure Background (τ : Hy (Take θ)) (γ : ℕ) : Prop where
  env : WSmooth .base univ 1 (τ.scene.env τ.u).uncurry
  settings : WSmooth .base univ 1 τ.tip.s.uncurry
  fieldJets (x : Hy (V 4)) : JetAt .base (floor θ) 1 τ.u.uncurry x
  slotJets (t : Hy ℝ) : JetAt .base (floor θ) 1 τ.slots t
  footprint : Ev (∀ z : V 4, sp z ∈ τ.tip.footprint τ.cut (z 0) →
    (τ.scene.env τ.u).uncurry z = τ.tip.env z)
  safe : 0 < γ ∧ Ev (Ha.Ready (γ - 1) Ha.ki τ.u)
  equation : Ev (∀ t, EqOn (residual τ γ τ.u t) 0 Ha.ki)

/-- Likewise on a song. -/
structure SongBackground [Cusp.Engine] (τ : Hy (Take θ)) (γ : ℕ)
    (A : Hy (ℝ → ℝ)) (w : Hy (Song θ)) : Prop where
  denv : WSmooth .base univ A (τ.scene.denv τ.u w.u).uncurry
  fieldJets (x : Hy (V 4)) : JetAt .base (floor θ) (A (x 0)) w.u.uncurry x
  slotJets (t : Hy ℝ) : JetAt .base (floor θ) (A t) w.slots t
  law : Ev (τ.tip.DLaw (songTip w) univ)
  footprint : Ev (∀ z : V 4, sp z ∈ τ.tip.footprint τ.cut (z 0) →
    (τ.scene.denv τ.u w.u).uncurry z = 0)
  equation : Ev (∀ t, EqOn (dresidual τ γ w w.u t) (w.force t) Ha.ki)

/-- Cusp estimates needed in Step I. -/
structure Feather (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (c : Hy U) : Prop where
  first : Ev (c.Class 1 univ)
  spatial (j : ℕ) (d : Hy ℝ) (hd : Ev (d ∈ Ioc 0 M.d₀)) (t : Hy ℝ) (x : Hy (V 3))
      (hx : Ev (tx t x ∈ high τ M d)) :
    JetAt .base j (A t / d ^ (j - floor θ)) (c t) x ∧
    JetAt .base j (A t / d ^ (j - floor θ)) (c.dt t) x

/-- Conclusion of Step I at ordinary dips. -/
def First (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (u : Hy U) : Prop :=
  ∀ d ∈ Ioc (0:ℝ) M.d₀, WSmooth .base (high τ M d) A u.uncurry

/-- Model estimates needed in Step II. -/
structure Model (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ))
    (u c : Hy U) (F : Hy (U → U)) (b : Hy U) : Prop where
  defect : WSmooth .base (full τ M) A (F b).uncurry
  agree : ∃ d ∈ Ioc (0:ℝ) M.d₀, Ev (EqOn u.uncurry b.uncurry (low τ M d))
  crude (j : ℕ) (d : Hy ℝ) (hd : Ev (d ∈ Ioc 0 M.d₀)) (x : Hy (V 4))
      (hx : Ev (x ∈ low τ M d)) :
    JetAt .base j (A (x 0) / d ^ (j - floor θ)) b.uncurry x
  remainder (x : Hy (V 4)) (hx : Ev (x ∈ full τ M)) :
    JetAt .base (θ.S + 100) (A (x 0)) (b - c).uncurry x

/-- Conditional global steps. -/
structure Steps (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ))
    (u c : Hy U) (F : Hy (U → U)) : Prop where
  first : First τ M A u
  second {b : Hy U} : Model τ M A u c F b →
    WSmooth .base (full τ M) A (u - b).uncurry

structure Rider [Cusp.Engine] [Tracks] (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop where
  background : Background τ γ
  songBackground {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)} :
    WInput .base τ M.lo w A → SongBackground τ γ A w
  base (hf : Feather τ M 1 τ.cusp) :
    Steps τ M 1 τ.u τ.cusp (residual τ γ)
  song (hf : Feather τ M 1 τ.cusp) {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)}
      (hw : WInput .base τ M.lo w A) (hf' : Feather τ M A (songCusp τ w)) :
    Steps τ M A w.u (songCusp τ w) (dresidual τ γ w)

class BaseAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  rider {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold} (h : Vocal s τ M) :
    ∃ γ, Rider τ M γ
  shift_slice {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold}
      (h : Vocal s τ M) {w : Hy (Song θ)} (hf : Ev (τ.Flows w))
      {B : Budget} {A : Hy (ℝ → ℝ)}
      (ht : Taped B τ.rates M.lo (tab θ τ.P τ.rates A) w.tape)
      (ha : Breath τ.rates.κ A) (n : Hy ℤ) :
    Ev (τ.slice 0 (Song.shift τ.P n w) = τ.slice (n * τ.P) w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global
