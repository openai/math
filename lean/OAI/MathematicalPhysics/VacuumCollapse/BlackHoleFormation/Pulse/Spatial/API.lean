module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attachment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wings
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.RefMap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Echo

/-!
# Spatial end attached to an AP slab

A smooth late Chest region near linear Kerr is continued over two overlapping
AP wedges. The estimates here are phrased directly at arbitrary zooms in
AP coordinates; the comparison uses physical scaling to keep the PDE regular.
We only need finite differentiability in estimates (smoothness is used by the
AP continuation theory). Finite differentiability constructions can thus
be obtained by approximation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open AP Set Filter AP.Scri SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Wings

structure Fits (A : ℝ) (c : Chest) (W : Wings) : Prop extends W.Ok A where
  collar (p) : Wing.past.band A p →
    W.raw .past p.ap = c.u (toChest A p.ap)
  scri (v q) : A ≤ v → q ≠ 0 →
    W.raw .past ((v, 0), q) = resumed A c (v + 4 * A, q)

theorem Fits.encodes {A : ℝ} {c : Chest} {W : Wings} (h : Fits A c W)
    (v : ℝ) (q : Q) (hv : A ≤ v) (hq : q ≠ 0) :
    Encodes 1 level c.S (v + 4 * A, q) (W.raw .past ((v, 0), q)) :=
  ⟨_, h.scri v q hv hq⟩

end Wings

structure Leave (k : ℕ) (A : ℝ) (a : Hy (V 3)) (d α : Hy ℝ)
    (c : Hy (Bool → Chest)) (W : Hy (Bool → Wings)) : Prop where
  fits : Ev (∀ i, Wings.Fits A (c i) (W i))
  past : FocusNear k .past A a d α (fun i => (W i).raw .past)
  future : FocusNear k .future A (-a) d α (fun i => (W i).raw .future)
  seam (p : Hy Pt) : Ev (Wing.future.band A p) → Ev p.Regular →
    Twin d k (α * σ p.t ^ 15)
      (fun i y => (W i).seam y - Seam.reference a y) p

/-- Control for reading ADM. Reverting the origin of advanced time, the
connection has controlled leading term in the remote past-wing patch. -/
def GoodAF (E : ADM.Echo) (A : ℝ) (c : Chest) (W : Wings) : Prop :=
  (c.finalCharge A).Smooth ∧
  ∀ j, E.Hears j (c.finalCharge A) (W.raw .past ∘ AP.Pt.shift (-(4 * A)))

/-- Spatial continuation with any finite number of derivatives in the
comparison, at all sufficiently large **standard** apertures A. Once A is
chosen, all comparison estimates are in the ultrapower to keep track
of arbitrary zooms and small parameters. -/
class API : Prop where
  solve : ∃ E : ADM.Echo, ∀ k : ℕ, ∀ᶠ A : ℝ in atTop,
    ∃ (n : ℕ) (F : V 3 → Chest → Wings), k ≤ n ∧
      (∀ {a : Hy (V 3)} {d α : Hy ℝ}, BaseRegime a d α → ∀ {c : Hy (Bool → Chest)},
        Ev (Enter n A a d α c) → Leave k A a d α c (fun i => F a (c i))) ∧
      Nice n A F ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : V 3, ‖a‖ ^ 2 ≤ δ → ∀ c : Chest,
        c.Late ∞ (7 * A) → Chest.Near n (7 * A) c (Chest.target a) δ →
        GoodAF E A c (F a c)
  thin {A : ℝ} {c c' : Chest} {W W' : Wings} (hA : 3 ≤ A)
      (h : Wings.Fits A c W) (h' : Wings.Fits A c' W') (hs : c.S = c'.S)
      {b : ℝ} (hb : 0 ≤ b)
      (he : ∀ p ∈ (Chest.late (7 * A)).set, p.w ≤ b → c.u p = c'.u p)
      (p : Pt) (hp : Wing.past.domain A p) (hx : p.x ≤ b * Real.exp (p.t / 8)) :
      W.raw .past p.ap = W'.raw .past p.ap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
