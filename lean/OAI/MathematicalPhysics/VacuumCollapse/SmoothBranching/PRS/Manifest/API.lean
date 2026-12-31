module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.Edges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.OutwardManifestExtra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.Cert

/-!
# Preparation contract

Ordinary data along the whole route, robust enough to equip stations even
on late legs `n` in a hyper-scale construction.

Taking the pitch and both smooth backgrounds as additional inputs is
convenient for changing periods and scales when joining consecutive legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest

set_option autoImplicit false

@[expose] public section

open Ultra Cyl House
open Render (VField)
open scoped unitInterval ContDiff FastInstances FastInstances.Normed

structure OK (k : ℕ) (a : Road) (M : Manifest) (box : ℕ → I → House.Box) : Prop
    extends Edges k a M where
  δ_le (n t) : M.δ n ≤ (box n t).δ
  loaded (n : Hy ℕ) (K : Hy ℝ) (t t₀ : Hy I)
      (p : Hy ℕ) (base : Hy Fabric) (d : Hy VField) :
    ¬ Std 0 n → Std 1 n → Huge 1 K →
    Std 1 t₀ → dist t t₀ ≺[Budget.level 1] 1 →
    Ev (p = a.pitch n) →
    Ev (Echo p base) → Ev (Echo p d) →
    Ev (IsCd ∞ base) → Ev (IsCd ∞ d) →
    CdNegl K (base - a.raw n t) → CdNegl K (d - M.d n t) →
    let D : Desk := ⟨K, p, a.raw n t₀, a.raw n t, base, M.d n t₀, d, M.toll n⟩
    D.Cert (box n t) ∧ D.Extra

class API : Prop where
  ok : ∃ k₀, ∀ k ≥ k₀, ∀ a, Road.Ready k a → ∃ M box, OK k a M box

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest
