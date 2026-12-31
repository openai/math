module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross

/-!
# Crossing tests at laser station

At non-node points in the reference wedge, or hits on the marked ray.
Claims are for the actual equation, on any (possibly narrower) region
where the coefficients are those given by the laser approximation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Cross

open Filter Topology SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior SmoothBranching.Stab.Port.HJ
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "∞" => (WithTop.some (⊤ : ℕ∞))

variable {θ : Turf}

namespace Passport

def real (τ : Take θ) : V 4 → LC SymIx ℝ := (τ.scene.lc τ.u).uncurry

def eqn (τ : Take θ) : V 4 → LC SymIx ℂ := fun x => (real τ x).toComplex

def Z (τ : Take θ) : V 4 → V 4 := Frame.unchart (fun t => (τ.slots t).frame)

def symbol (B : Board θ) : Principal := Reduced.psym ∘ B.τ.u.uncurry

def Applies (τ : Hy (Take θ)) (e : Hy (V 4 → LC SymIx ℂ)) (y : V 4) : Prop :=
  ∀ x : Hy (V 4), Near (𝓝 y) x → Ev (e =ᶠ[𝓝 x] eqn τ)

end Passport

open Passport

structure Passport (B : Board θ) (τ : Hy (Take θ)) (c : Hy Wedge.View) : Prop where
  regular {y} (hd : y ∈ B.D) (hn : y ∉ B.fleet.vertices)
      {e : Hy (V 4 → LC SymIx ℂ)} (he : Applies τ e y)
      {A} (ha : A =ᶠ[𝓝 y] symbol B)
      {dirty} (h : ∀ᶠ z in 𝓝 y, z ∈ Far.spine B.key → z ∈ dirty) (n : ℕ) :
    RegularCriterion B.ω A dirty B.fleet.k n e y
  jets {y} (hd : y ∈ B.D) (hn : y ∉ B.fleet.vertices)
      {e : Hy (V 4 → LC SymIx ℂ)} (he : Applies τ e y) :
    ∀ x : Hy (V 4), Near (𝓝 y) x →
      AllJetAt B.ω.poly 1 e x ∧ Near (𝓝 (symbol B y)) (e x).a
  clean {y} (hd : y ∈ B.D) (hn : y ∉ B.fleet.vertices) (hc : y ∉ Far.spine B.key)
      {e : Hy (V 4 → LC SymIx ℂ)} (he : Applies τ e y) :
    TendsCAt ∞ uf (@e) (eqn B.τ) y
  clean_real {y} (hd : y ∈ B.D) (hn : y ∉ B.fleet.vertices) (hc : y ∉ Far.spine B.key)
      {e : Hy (V 4 → LC SymIx ℝ)}
      (he : ∀ x : Hy (V 4), Near (𝓝 y) x → Ev (e =ᶠ[𝓝 x] real τ)) :
    TendsCAt ∞ uf (@e) (real B.τ) y
  red {t : ℝ} {y : V 4} (hy : y = B.X (tx t 0))
      {A} (ha : A =ᶠ[𝓝 y] symbol B)
      {D : Hy (Set (V 4))} {e : Hy (V 4 → LC SymIx ℂ)}
      (he : ∀ x : Hy (V 4), Near (𝓝 y) x → Ev (x ∈ D) →
        Ev (x ∈ B.M.D c 1 0 ∧ e =ᶠ[𝓝 x] eqn τ))
      {Z' : Hy (V 4 → V 4)} (hz : Ev (Z' = Z τ)) :
    RedCriterion B.ω A (θ.S / 10) D e y B.unX Z' B.S false

class PassportAPI [Requested] [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
    [Plan] [Mount] [Aperture.Data] : Prop where
  passport {e} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 6)) :
    Passport (board e) (((Aperture.band e).fn p).take (board e).τ) (Aperture.view e p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross
