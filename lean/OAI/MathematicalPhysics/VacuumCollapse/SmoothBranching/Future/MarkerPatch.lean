module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels

/-!
# Auxiliary interior marker patch

Variant of the experiment of "Smooth futures" used in the wall record
construction. On a small patch about a horizon point, produce new metrics,
marked by the same argument as for the simultaneous family.

Here we also arrange an invariant bound on the marked point by prescribing
curvature at one post-crossing event on a single observer. Thus even if adding
another patch dependent on the label (to realize wall record conclusions), as
long as the added patch avoids such curvature, we retain germ separation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false
@[expose] public section

open Set
open scoped ContDiff Topology

variable {N : Mfd 4}

structure MarkerPatch (Λ : ℝ) (g : Lor N) (M : Set N) (t : N → ℝ) where
  O : Set N
  h : ℝ → Lor N
  p : N
  ε : ℝ
  isOpen : IsOpen O
  connected : IsConnected O
  meet : (M ∩ O).Nonempty
  einstein : ∀ i, (h i).Einstein Λ ∞ (M ∪ O)
  agree : ∀ i, EqOn (h i).cone g.cone M
  temporal : ∀ i, (h i).TemporalOn t O
  past : ∀ i, (h i).PastSet (M ∪ O) M
  mem : p ∈ O \ closure M
  pos : 0 < ε
  high : ∀ i, ε < |(h i).kretsch p - 8 * Λ ^ 2 / 3|
  sep : ∀ i j A f c, A ⊆ M ∪ O → p ∈ A →
    Homothety N N (h i).mat (h j).mat A (M ∪ O) f c → i = j

class MarkerPatchAPI : Prop where
  get {N : Mfd 4} {Λ : ℝ} {g : Lor N} {M P H U : Set N} {t : N → ℝ} {x : N} :
    IsOpen M → M ⊆ P → g.Einstein Λ ∞ P → g.Panels M H →
    x ∈ P → x ∈ H → g.TemporalAt t x → U ∈ 𝓝 x →
    ∃ w : MarkerPatch Λ g M t, x ∈ w.O ∧ w.O ⊆ U
  separated {N : Mfd 4} {Λ : ℝ} {g : Lor N} {M : Set N} {t : N → ℝ}
      (w : MarkerPatch Λ g M t)
      {α : Type} {D : α → Set N} {h : α → Lor N} {e : α → ℝ} :
    Λ ≠ 0 → Function.Injective e →
    (∀ i, IsConnected (D i)) →
    (∀ i, (h i).Einstein Λ ∞ (D i)) →
    (∀ i, (h i).StronglyCausal (D i)) →
    (∀ i, M ∪ w.O ⊆ D i) →
    (∀ i, EqOn (h i).mat (w.h (e i)).mat (M ∪ w.O)) →
    (∀ i, ∀ y ∈ D i \ (M ∪ w.O), |(h i).kretsch y - 8 * Λ ^ 2 / 3| ≤ w.ε) →
    Separated Λ (fun i => ⟨N, h i, D i⟩)

namespace MarkerPatch
export MarkerPatchAPI (separated)

end MarkerPatch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
