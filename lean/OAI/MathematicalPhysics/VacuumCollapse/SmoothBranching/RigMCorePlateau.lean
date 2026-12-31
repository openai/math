module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom

/-!
# Subpower loss bounds are plateaux

Some helpful rules for the `plateau` tactic. We will use this in
choosing constructions/parameters to satisfy all-standard-orders
bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section
open scoped Ultra.Plateau.Tac

section
namespace Ultra.Plateau

variable {α : Type*}

lemma bound_subpow (H f g : Hy (α → ℝ)) (hu : ∀ x : Hy α, Huge 0 (H x)) :
    Plateau (fun x : Hy α => f x ≲[Budget.subpow 0 (H x)] g x) := by
  have h : Plateau (fun x : Hy α => ∀ q : ℚ, 0 < (q:ℝ) →
      Ev (|f x| ≤ H x ^ (q : ℝ) * |g x|)) := by plateau
  apply h.congr
  intro x
  rw [(hu x).bound_subpow_iff]
  refine ⟨fun b ε hε hp => ?_, fun c q hq => c q (.const _) (.of_forall hq)⟩
  obtain ⟨e,he⟩ := std_zero_iff.mp hε
  have pe : 0 < e := by
    obtain ⟨_,p,h⟩ := (hp.and he).exists_point
    exact h ▸ p
  obtain ⟨q,hq,k⟩ := exists_rat_btwn pe
  filter_upwards [b q hq, he, (hu x).one_lt] with _ l eq pos
  rw [eq]
  exact l.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le pos.le k.le) (abs_nonneg _))

end Ultra.Plateau
end

namespace Rig.Zoom

open Ultra

variable {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [Zoom] [Early]

lemma plat_subp (f g : Hy (α → ℝ)) :
    Plateau (fun x : Hy α => f x ≲[subp] g x) :=
  Plateau.bound_subpow (fun _ => b⁻¹) f g (fun _ => b_huge)

lemma plat_jet (k : Hy (α → ℕ)) (A : Hy (α → ℝ))
    (f : Hy (α → E → F)) (z : Hy (α → E)) :
    Plateau (fun x : Hy α => JetAt subp (k x) (A x) (f x) (z x)) := by plateau [plat_subp]

lemma plat_allJet (A : Hy (α → ℝ)) (f : Hy (α → E → F)) (z : Hy (α → E)) :
    Plateau (fun x : Hy α => AllJetAt subp (A x) (f x) (z x)) := by plateau [plat_jet]

end Rig.Zoom

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
