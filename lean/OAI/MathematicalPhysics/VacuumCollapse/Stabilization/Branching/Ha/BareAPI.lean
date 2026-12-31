module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Local settings without feedback

Preparation of reduced equations: stage of Ha2–3 with no channels. The gauge
and damping conditions alone do not require the fields to be vacuum.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Ha

open Branching.EAlg SmoothBranching.EAlg Set
open scoped Matrix Matrix.Norms.Elementwise

local notation "G" => Ten ℝ

def Setup.bare (P : ℝ) (s : Ground PDE.Ein.Settings) : Setup :=
  ⟨P, 0, 0, 0, s, 0, 0, 0, 0, 0, 0⟩

class BareAPI : Prop where
  reverse {u : Ground G} {P : ℝ} (k : ℕ)
    (hu : Profile (k+2) u)
    (pu : Function.Periodic u P)
    (gu : ∀ t x, x ∈ ki → Reduced.Good (u t x))
    (hp : 0 < P) :
    ∃ s,
      let i := Setup.bare P s
      i.RightI k P ∧ (i.expand 0).Damped P u ki ∧
        ∀ t x, x ∈ ki → (i.expand 0).C u t x = 0
  pair {u v : Ground G} {P r : ℝ} (k : ℕ)
    (hu : Profile (k+2) u)
    (hv : Profile (k+2) v)
    (pu : Function.Periodic u P)
    (pv : Function.Periodic v P)
    (gu : ∀ t x, x ∈ ki → Reduced.Good (u t x))
    (gv : ∀ t x, x ∈ ke r → Reduced.Good (v t x))
    (hp : 0 < P) (hr : r ∈ Icc 0.18 0.203)
    (oi : Outflow (met u) (Icc 0.123 0.133))
    (oe : OutflowE (met v) (Icc 0.123 0.133))
    (h : ∀ z, radF (sp z) ∈ Icc 0.123 0.133 →
      Reduced.phys (2 * z 0) (v.uncurry z) =
        pullMat (jacmat World.switchF z) *ᵥ
          Reduced.phys (2 * -(World.switchF z 0)) (u.uncurry (World.switchF z))) :
    ∃ s s',
      let i := Setup.bare P s
      let e := Setup.bare P s'
      Cipher i e k P ∧ i.shrink.Damped P u ki ∧ (e.expand 0).Damped P v (ke r) ∧
        (∀ t x, x ∈ ki → i.shrink.C u t x = 0) ∧
        (∀ t x, x ∈ ke r → (e.expand 0).C v t x = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
