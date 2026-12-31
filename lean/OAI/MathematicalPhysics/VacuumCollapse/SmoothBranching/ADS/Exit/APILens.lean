module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Ray conditions on the reference geometry at exit

To also handle the ray markers for the singular experiment (ADk, ADl)
we will use the following features of the models. These can be checked
before any perturbation; they are then used for stability.

The quiet one asks that all launch rays from the disk reach the
scri track transversely by a fixed retarded time bound.

The fold one marks an optical horizon extending from a bottom
section to the scri track (at a retarded time function 'last').
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

structure QuietLens (m : Model) (c : ℝ) : Prop where
  quiet : m.quiet = true
  bottom (x : V 3) (hx : rad x ≤ 1) : tx 0 x ∈ m.K
  follow (x : V 3) (hx : rad x ≤ 1) (v : V 4) (hv : v 0 = 1)
      (null : bil (m.f.g (tx 0 x)) v v = 0) :
    ∃ q : V 4, m.sl.early < q 0 ∧ |q 0| < c ∧ rad (sp q) = 1 ∧
      ∃ γ t, 0 < t ∧ (Lor.ofSlice m.f.g).GeoOn γ (Icc 0 t) ∧ γ 0 = ⟨tx 0 x, v⟩ ∧
        (∀ s ∈ Icc (0 : ℝ) t, (γ s).base ∈ m.K) ∧
        (γ t).base = m.track q ∧
        bil (m.f.g (m.track q)) (γ t).vec (pd 0 m.track q) < 0 ∧
        /- Columns: the three directions along the track,
        plus arrival velocity to give full rank. -/
        Function.Injective (fun y => fderiv ℝ m.track q y - (sp q ⬝ᵥ sp y) • (γ t).vec)
  radius : 1 < m.R

/-- The zero sheet of h within K. -/
def skin (m : Model) (h : V 4 → ℝ) := {p ∈ m.K | h p = 0}

structure Blade (m : Model) (k : ℕ∞ω) (sec last : sph 2 → ℝ) (h : V 4 → ℝ) : Prop where
  compact : IsCompact (skin m h)
  optical {p} : p ∈ skin m h → ∀ᶠ q in 𝓝 p,
    let d := Coord.gradUp m.f.g h q
    ContDiffAt ℝ k h q ∧ 0 < d 0 ∧ bil (m.f.g q) d d = 0
  scri {p} : p ∈ skin m h → m.f.Ω p = 0 →
    0 < p 0 ∧ fderiv ℝ m.f.Ω p (Coord.gradUp m.f.g h p) < 0
  before {p} : p ∈ skin m h → 0 < m.w p
  bottom (θ : sph 2) (r : ℝ) : 0 ≤ r →
    (tx 0 (r • θ.1) ∈ skin m h ↔ r = sec θ)
  radial (θ : sph 2) :
    0 < fderiv ℝ h (tx 0 (sec θ • θ.1)) (tx 0 θ.1)
  arrive (x : V 3) : x ≠ 0 →
    let θ := sph.toSph x
    let q := tx (last θ) x
    let p := m.track q
    0 < p 0 ∧ p ∈ skin m h ∧ fderiv ℝ h p (pd 0 m.track q) < 0

structure FoldLens (m : Model) (k : ℕ∞ω) (sec last : sph 2 → ℝ) : Prop where
  window : m.quiet = false
  sec_pos (θ) : 0 < sec θ
  early_lt (θ) : m.sl.early < last θ
  last_lt (x) : x ≠ 0 → last (sph.toSph x) < m.late x
  sec_cd : Cd (sph 2) line k sec
  last_cd : Cd (sph 2) line k last
  horizon : ∃ h, Blade m k sec last h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
