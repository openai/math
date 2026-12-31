module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Rect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Propagation

-- internal

/-!
# Characteristic and Cauchy transport of constraints

Propagation of Perfect in Sat solutions. Initial data either
characteristic on two faces, or Cauchy data at a spacelike gate.
Direct method replacing [V, Q2.3, Q3.3].

Also re-export characteristic data construction
(`extendOut`, `extendScri`; see FaceExtension).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

public section
noncomputable section

open Set

theorem contDiff_coeff : ContDiff ℝ (⊤ : ℕ∞) coeff := /-impl-/
  coeff_reg _

/-- Perfect is independent of ambient extension in a region with dense interior. -/
theorem perfect_congr {s : Set Plane} (hs : s ⊆ closure (interior s))
    {v w : Field} (hv : COn 1 v (tube s)) (hw : COn 1 w (tube s))
    (h : EqOn v w (tube s)) {x : Shell} (hx : x ∈ tube s) :
    Perfect v x ↔ Perfect w x := /-impl-/
  perfect_tangent (tangent_all hs) (hv _ hx) (hw _ hx) h hx

/-- Outgoing conditions only use tangential derivatives on an outgoing face. -/
theorem outAt_congr {u y₀ y₁ : ℝ} (hs : y₀ ≠ y₁)
    {v w : Field} {x : Shell} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube ({u} ×ˢ uIcc y₀ y₁))) (hx : x ∈ tube ({u} ×ˢ uIcc y₀ y₁)) :
    OutAt v x ↔ OutAt w x := /-impl-/
  out_congr (tangent_L_line hs) hv hw h hx

/-- Incoming conditions only use tangential derivatives on an incoming face. -/
theorem inAt_congr {u₀ u₁ y : ℝ} (hs : u₀ ≠ u₁)
    {v w : Field} {x : Shell} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube (uIcc u₀ u₁ ×ˢ {y}))) (hx : x ∈ tube (uIcc u₀ u₁ ×ˢ {y})) :
    InAt v x ↔ InAt w x := /-impl-/
  in_congr (tangent_N_line hs) hv hw h hx

/-- Corner conditions only use angular derivatives. -/
theorem cornerAt_congr
    {v w : Field} {x : Shell} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube {x.1})) (hx : ‖x.2‖ = 1) :
    CornerAt v x ↔ CornerAt w x := /-impl-/
  corner_congr hv hw h ⟨rfl, hx⟩

/-- Propagation from two null faces. -/
theorem perfect_rect {R : Rect} (hR : R.Ok) {v : Field}
    (hv : COn 3 v (tube R.region))
    (hs : ∀ x ∈ tube R.region, Sat v x)
    (ho : ∀ x ∈ tube R.onOut, OutAt v x)
    (hi : ∀ x ∈ tube R.onIn, InAt v x)
    (hc : ∀ x ∈ tube {R.corner}, CornerAt v x) :
    ∀ x ∈ tube R.region, Perfect v x := /-impl-/
  Formal.rectangle hR (hv.lower (by decide)) hs ho hi hc

/-- Propagation from spacelike data at the gate. v agrees with some
Perfect field w there; the u,y derivatives of duplicated
components within w should also match (angular derivatives
along the sphere automatically do). -/
theorem perfect_wedge {c g : ℝ} (hc : c < 0) (hg : 0 < g)
    {s : Set Plane} (hs : s = {p | p.1 ≤ c ∧ 0 < p.2 ∧ (-p.1)*p.2 ≤ g})
    {s₀ : Set Plane} (hs₀ : s₀ = {p | p.1 ≤ c ∧ (-p.1)*p.2 = g})
    {v : Field} (hv : COn 3 v (tube s))
    (hpde : ∀ x ∈ tube s, Sat v x) {w : Field} (hw : COn 1 w (tube s₀))
    (hw' : ∀ x ∈ tube s₀, Perfect w x ∧ agree (du w x) ∧ agree (dy w x))
    (agreeGate : EqOn v w (tube s₀)) :
    ∀ x ∈ tube s, Perfect v x := /-impl-/
  Formal.spacelike hc hg hs hs₀ (hv.lower (by decide)) hpde hw hw' agreeGate

/-- For the gate hypothesis. -/
theorem Sol.jet_agree {k : ℕ} {s : Set Plane} {v : Field} (hv : Sol k v s)
    (hk : 1 ≤ k) (hs : s ⊆ closure (interior s))
    {x : Shell} (hx : x ∈ tube s) :
    agree (du v x) ∧ agree (dy v x) := /-impl-/ by
  apply agree_planar hs _ hx (fun z hz => (hv.perfect z hz).out.dup)
  exact (hv.smooth _ hx).of_le (by exact_mod_cast hk)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
